import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2376020 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326269) (lf 286725) (lf 286725)) (node (lf 8265006124671624773776) (lf 15033172047) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 15772442787)) (node (node (lf 95118293049477) (lf 3285391) (lf 95118293049477) (lf 95118293049477)) (lf 127005875314855) (lf 1794255) (lf 139104127590573)) (node (node (lf 117110136283283) (lf 10201096216) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 121510599237781) (lf 17114816747)) (node (node (lf 102814874558611) (lf 13893009460) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 123709890977949) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 565315) (lf 1062977070778040484)) (node (node (lf 927837191354318982) (lf 3416479) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678565896) (lf 14832738501) (lf 1076488969238724782)) (node (node (lf 17044108140563) (lf 105563585773596) (lf 17044108140563) (lf 17044108140563)) (lf 4362477613) (lf 122609976533143) (lf 69826975096895)) (node (node (lf 990878240020267148) (lf 123157516910646) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015911211163) (lf 9298167940976811278492) (lf 3490073))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (lf 99517145063587) (lf 15369674949) (lf 197919140249640)) (node (node (lf 11879587985) (lf 12080021511) (lf 11879587985) (lf 11879587985)) (lf 129204227498147) (lf 5436448785) (lf 974947)) (node (node (lf 118209782210711) (lf 105564391079976) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912512144) (lf 14564384921) (lf 1148555359906676926)) (node (node (lf 14966579351) (lf 139650460008506) (lf 14966579351) (lf 14966579351)) (lf 3557138461) (lf 140202699579551) (lf 3408169))) (node (node (node (lf 9731907717) (lf 3440993) (lf 9731907717) (lf 9731907717)) (lf 8412526040113757855906) (lf 15637995657) (lf 15906726059)) (node (node (lf 46732801122323) (lf 15033491552) (lf 46732801122323) (lf 46732801122323)) (lf 130303739076749) (lf 14698569875) (lf 7986667575)) (node (node (lf 84628054252200188107210760) (lf 13087637548) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1482900) (lf 16846135515) (lf 3260675)) (node (node (lf 106113677910173) (lf 14362001475) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705567) (lf 12986944728738332016672) (lf 3473717)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408193) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 1884367) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 59930162520101)) (node (node (lf 253969) (lf 3457393) (lf 253969) (lf 253969)) (lf 6715398561535624495238) (lf 1925339) (lf 1067481769849749676)) (node (node (lf 99516071190661) (lf 116558433779736) (lf 99516071190661) (lf 99516071190661)) (lf 12819226795) (lf 972894631594852500) (lf 16846119099)) (node (node (lf 981886983952621714) (lf 125356405981236) (lf 981886983952621714) (lf 981886983952621714)) (lf 31339772813337) (lf 123709890928845) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 125359358771296) (lf 55528894275619) (lf 55528894275619)) (lf 1614019) (lf 131407277777095)) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (lf 1044931881915957412) (lf 15906480269) (lf 7449976881)) (node (node (lf 47830836387863) (lf 13892812828) (lf 47830836387863) (lf 47830836387863)) (lf 3288670225) (lf 999917878962077846) (lf 14093884496544902398014)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (lf 137451705688218) (lf 69825498701915) (lf 3391773))) (node (node (node (lf 1237127) (lf 3490135) (lf 1237127) (lf 1237127)) (lf 125906229436579) (lf 117111747289221) (lf 15638257833)) (node (node (lf 1204243) (lf 12482723847) (lf 1204243) (lf 1204243)) (lf 129205167022243) (lf 14027432081) (lf 1007699)) (node (node (lf 1253401) (lf 116559507521576) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 14564368537) (lf 17249067201)) (node (node (lf 35736342749209) (lf 13893107776) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 9371950412022486253726) (lf 3522857))) (node (node (node (lf 10268844169) (lf 3539297) (lf 10268844169) (lf 10268844169)) (lf 8412526040113757855876) (lf 1044949476048404616) (lf 9224444023324234498218)) (node (node (lf 29138736029701) (lf 1884295) (lf 29138736029701) (lf 29138736029701)) (lf 1062944631225090188) (lf 51132995624981) (lf 2097368)) (node (node (lf 88520954912905) (lf 117659287601196) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 14698569883) (lf 3350935)) (node (node (lf 88521223381137) (lf 15301640259) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405495) (lf 8302034753247350751392) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 17047347326) (lf 11208532131) (lf 11208532131)) (lf 4362477601) (lf 59930162274341)) (node (node (lf 1302673) (lf 3359091) (lf 1302673) (lf 1302673)) (lf 26940786663461) (lf 6241755205) (lf 7449960495)) (node (node (lf 117108525670533) (lf 15436283928) (lf 117108525670533) (lf 117108525670533)) (lf 16040583343) (lf 103367511432038939215151174) (lf 141304224653533)) (node (node (lf 121506840682651) (lf 102266795671606) (lf 121506840682651) (lf 121506840682651)) (lf 35737953542185) (lf 139103322218653) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3457357) (lf 10000375941) (lf 10000375941)) (node (lf 29139809902597) (lf 15436906596) (lf 29139809902597) (lf 29139809902597)) (lf 1613893) (lf 127008828350631)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (lf 1044931881915941000) (lf 778319) (lf 7315529777)) (node (node (lf 84022336846697872777953286) (lf 125354795368476) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751783085) (lf 48934106603545) (lf 141304358887647)) (node (node (lf 10805829787) (lf 12482895930) (lf 10805829787) (lf 10805829787)) (lf 4362559533) (lf 69825364451415) (lf 3178789))) (node (node (node (lf 13745036271621) (lf 3244381) (lf 13745036271621) (lf 13745036271621)) (lf 99517145063557) (lf 12027664488512300269574) (lf 1908905)) (node (node (lf 14161191059) (lf 1597575) (lf 14161191059) (lf 14161191059)) (lf 3288703013) (lf 6107603027) (lf 679987)) (node (node (lf 18143619768329) (lf 15436415016) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 15101272217) (lf 141304224555201)) (node (node (lf 35736342732825) (lf 125357211287616) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211743) (lf 53332690018385) (lf 3309867))) (node (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (lf 30239724216359) (lf 745549) (lf 7315693645)) (node (node (lf 46732801187861) (lf 17046757502) (lf 46732801187861) (lf 46732801187861)) (lf 4228259887) (lf 12544200349672429731908) (lf 2056315)) (node (node (lf 972865490711134356) (lf 16912842796) (lf 972865490711134356) (lf 972865490711134356)) (lf 93696104730989123407855638) (lf 53332555816989) (lf 3514795)) (node (node (lf 123705863938193) (lf 2064451) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 1859683) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 15436775508) (lf 15235080355) (lf 15235080355)) (lf 106115624206496) (lf 13134568224772871192612)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (lf 57727112224777) (lf 100344827939109294114897932) (lf 140203773485287)) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3288719401) (lf 119311441748167) (lf 139105000063196)) (node (node (lf 121506572181645) (lf 12214460470) (lf 121506572181645) (lf 121506572181645)) (lf 1531963) (lf 139103053652125) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 17047535742) (lf 55528894275589) (lf 55528894275589)) (lf 11953940561512599404548) (lf 1071984270166769830)) (node (node (lf 11879456909) (lf 11274616839) (lf 11879456909) (lf 11879456909)) (lf 10994736874783114616866) (lf 1827023) (lf 1657385143260282928)) (node (node (lf 100615985504407) (lf 94569274638376) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 14564384981) (lf 1153061709118554334)) (node (node (lf 10671579287) (lf 123157785346106) (lf 10671579287) (lf 10671579287)) (lf 3959791645) (lf 105785658223678075989245982) (lf 3227943))) (node (node (node (lf 9739988966106397196292) (lf 3277151) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 125906229502117) (lf 14564253893) (lf 7449960547)) (node (node (lf 945840594210685075) (lf 14228185172) (lf 945840594210685075) (lf 945840594210685075)) (lf 130303739125925) (lf 14698586323) (lf 1859795)) (node (node (lf 48930482233353) (lf 100067101294636) (lf 48930482233353) (lf 48930482233353)) (lf 3825639445) (lf 6376087579) (lf 3187075)) (node (node (lf 53328528744465) (lf 1695811) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148527) (lf 53332287299617) (lf 3244337))) (node (node (node (lf 95117487743109) (lf 3359083) (lf 95117487743109) (lf 95117487743109)) (lf 100616656707747) (lf 1695949) (lf 139104127639781)) (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 12544200349672429617172) (lf 17114833147)) (node (node (lf 1269787) (lf 105565196386356) (lf 1269787) (lf 1269787)) (lf 104465886920854) (lf 12839366271999406604316) (lf 3227913)) (node (node (lf 123708011454617) (lf 14227767375) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 15772459235) (lf 3195197))))) (node (node (node (node (node (lf 548869) (lf 3277119) (lf 548869) (lf 548869)) (node (lf 8265006124671624741008) (lf 15034081376) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9371810785588751483038) (lf 8634112179769926238370)) (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 100617059360931) (lf 1925327) (lf 130307497500845)) (node (node (lf 86321931657349) (lf 13087473688) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 121510330671253) (lf 17114816731)) (node (node (lf 120409073885339) (lf 116560312827956) (lf 120409073885339) (lf 120409073885339)) (lf 104465886920854) (lf 139103053766869) (lf 3211535))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 29139809902627) (lf 15436791894) (lf 29139809902627) (lf 29139809902627)) (lf 581699) (lf 1044961022799544484)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 15906480325) (lf 1144045712696787118)) (node (node (lf 30238247673875) (lf 10469531676) (lf 30238247673875) (lf 30238247673875)) (lf 3288702993) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 990879889489035404) (lf 125356540198966) (lf 990879889489035404) (lf 990879889489035404)) (lf 138001528610971) (lf 9298167940976408625308) (lf 3522841))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (lf 125905424130211) (lf 14295801989) (lf 15638257893)) (node (node (lf 14027071633) (lf 12080701492) (lf 14027071633) (lf 14027071633)) (lf 129205167038635) (lf 6510223377) (lf 974931)) (node (node (lf 6715326495144419672198) (lf 11274838056) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691421747) (lf 15101272277) (lf 17249067261)) (node (node (lf 14966841503) (lf 12885450816) (lf 14966841503) (lf 14966841503)) (lf 1423172670513840156) (lf 8265145767599913156766) (lf 3424553))) (node (node (node (lf 92919001325701) (lf 3473761) (lf 92919001325701) (lf 92919001325701)) (lf 8412490009117514285188) (lf 14564237449) (lf 16846282987)) (node (node (lf 15944596496389) (lf 15301640199) (lf 15944596496389) (lf 15944596496389)) (lf 792728653582860428) (lf 8043744303020015894674) (lf 17248887001)) (node (node (lf 84628054252200188107194376) (lf 11543371820) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148048020) (lf 14832853147) (lf 3285391)) (node (node (lf 123705863954589) (lf 14362894422) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672815) (lf 12986944727638820388896) (lf 3506485)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 2064463) (lf 2885984291) (lf 2885984291)) (lf 4362592313) (lf 55531981545509)) (node (node (lf 385041) (lf 3482023) (lf 385041) (lf 385041)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 1135037413930401964)) (node (node (lf 117108257235077) (lf 117657945423896) (lf 117108257235077) (lf 117108257235077)) (lf 16040452267) (lf 990909030104334484) (lf 141304224768237)) (node (node (lf 1286173) (lf 15436513332) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 123709890928797) (lf 3326223))) (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 15436873824) (lf 29140078370853) (lf 29140078370853)) (lf 1630403) (lf 131407277777063)) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 7449944145)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 4362477585) (lf 999917328870719638) (lf 14093884496544365527102)) (node (node (lf 4228112407) (lf 105565599039546) (lf 4228112407) (lf 4228112407)) (lf 137451504222362) (lf 69825498701911) (lf 3522845))) (node (node (node (lf 1368199) (lf 3539287) (lf 1368199) (lf 1368199)) (lf 99517413531813) (lf 125908377182341) (lf 15638257833)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 1053937981860438178) (lf 1008921229322190992) (lf 1007667)) (node (node (lf 18143619768341) (lf 117659019165736) (lf 18143619768341) (lf 18143619768341)) (lf 3959873587) (lf 14564368537) (lf 141304358772929)) (node (node (lf 53328528793625) (lf 116561118134336) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244535) (lf 1843297) (lf 3195179))) (node (node (node (lf 11342585993) (lf 3375461) (lf 11342585993) (lf 11342585993)) (lf 1368103) (lf 1044953874094915720) (lf 1941613)) (node (node (lf 46730922074117) (lf 2064391) (lf 46730922074117) (lf 46730922074117)) (lf 1062946280693858444) (lf 46734814781461) (lf 1900760)) (node (node (lf 119307817394325) (lf 123156845821996) (lf 119307817394325) (lf 119307817394325)) (lf 34638307581975) (lf 9224371956933029675162) (lf 3416479)) (node (node (lf 106113677893785) (lf 15302418532) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405487) (lf 9445746397716005191840) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 11806208975238511067168) (lf 13134568226422340206660)) (node (node (lf 1433745) (lf 3391859) (lf 1433745) (lf 1433745)) (lf 22542605918217) (lf 7315497029) (lf 8523735087)) (node (node (lf 117110136348821) (lf 16912678936) (lf 117110136348821) (lf 117110136348821)) (lf 8781505959783715651750) (lf 103367511432038939215151126) (lf 1153060609606910172)) (node (node (lf 121506572230805) (lf 105565330604086) (lf 121506572230805) (lf 121506572230805)) (lf 35737953542169) (lf 139103053717709) (lf 3211543))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 16913301604) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 1071984270166999238)) (node (node (lf 82209907429036952849055752) (lf 10201653272) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1400875) (lf 909391) (lf 7047094321)) (node (node (lf 84023517438318590189256710) (lf 15436316700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783081) (lf 53332287348761) (lf 141304358887615)) (node (node (lf 10805829783) (lf 13893058618) (lf 10805829783) (lf 10805829783)) (lf 4362559517) (lf 69825364451359) (lf 3309861))) (node (node (node (lf 22541129293829) (lf 3277149) (lf 22541129293829) (lf 22541129293829)) (lf 125906229469349) (lf 1468216364241534982) (lf 1925227)) (node (node (lf 10403111059) (lf 1695751) (lf 10403111059) (lf 10403111059)) (lf 90673421184014633310388236) (lf 5704933395) (lf 13651140118577370775602)) (node (node (lf 48930482233367) (lf 16912810024) (lf 48930482233367) (lf 48930482233367)) (lf 3959840787) (lf 1777817) (lf 17248821441)) (node (node (lf 53328528777241) (lf 15436611648) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956087) (lf 53332690018337) (lf 3391789))) (node (node (node (lf 15944059559941) (lf 3506533) (lf 15944059559941) (lf 15944059559941)) (lf 10846892702916925472774) (lf 745539) (lf 7315693613)) (node (node (lf 46732801122309) (lf 85772107743256) (lf 46732801122309) (lf 46732801122309)) (lf 7449485359) (lf 12544200349672429731860) (lf 8523833451)) (node (node (lf 972861642219094152) (lf 139649520484396) (lf 972861642219094152) (lf 972861642219094152)) (lf 93696104703966975552176150) (lf 53332555767885) (lf 3547567)) (node (node (lf 123708011454621) (lf 2064579) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 7181475939) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3342661) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 16913170516) (lf 15235113123) (lf 15235113123)) (lf 140750441922736) (lf 13134568226422339960868)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 89462576903014139050622984) (lf 14027432133) (lf 131407411994799)) (node (node (lf 7822230218758660702340) (lf 98966515908636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4362477615) (lf 122610110881943) (lf 140754468831452)) (node (node (lf 720662262378037388) (lf 13893025846) (lf 720662262378037388) (lf 720662262378037388)) (lf 4228341803) (lf 9298167940976811344076) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 17047715966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14295867589) (lf 1071983720075411622)) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (lf 10994736881380318609451) (lf 1958095) (lf 1657385142991847472)) (node (node (lf 118209782161559) (lf 98967321215016) (lf 118209782161559) (lf 118209782161559)) (lf 106114751733905) (lf 119311441764505) (lf 1153061709118554302)) (node (node (lf 12819095707) (lf 125356808634426) (lf 12819095707) (lf 12819095707)) (lf 4362510381) (lf 140202833862871) (lf 3309863))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 125905692565637) (lf 15637995717) (lf 109412288176133265261609002)) (node (node (lf 1220629) (lf 14362001415) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 14295916691) (lf 16779067602)) (node (node (lf 84626873552489231146975240) (lf 102266124582956) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3557072917) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 53330676293657) (lf 1695939) (lf 53330676293657) (lf 53330676293657)) (lf 34638576148511) (lf 12986944728738600517712) (lf 3375413))) (node (node (node (lf 95118293082253) (lf 3391851) (lf 95118293082253) (lf 95118293082253)) (lf 127004935774371) (lf 1679555) (lf 130307900350637)) (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 121510330785989) (lf 16980599019)) (node (node (lf 10404368998033204142098) (lf 12080144436) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12752183462) (lf 12839352759550854397980) (lf 3326217)) (node (node (lf 123708011454609) (lf 14228774996) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 15369789603) (lf 3244349))))) (node (node (node (node (node (lf 286739) (lf 3350935) (lf 286739) (lf 286739)) (node (lf 8265006124671490523280) (lf 15302516836) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588483047582) (lf 1876069)) (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (lf 127005875298467) (lf 1794243) (lf 139104127393965)) (node (node (lf 99516339658901) (lf 10201194520) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 990910679573217476) (lf 17114816699)) (node (node (lf 120409073868947) (lf 117659824472116) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 121510733455517) (lf 3244303))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 55528088969251) (lf 16913186902) (lf 55528088969251) (lf 55528088969251)) (lf 680003) (lf 1062977070777794724)) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (lf 128104984289445) (lf 15906611405) (lf 1144045712428351662)) (node (node (lf 47830433718291) (lf 13087506460) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 999917878962176150) (lf 14093884496544902529118)) (node (node (lf 1302559) (lf 15436529718) (lf 1302559) (lf 1302559)) (lf 104466155389082) (lf 1826911) (lf 3195163))) (node (node (node (lf 581639) (lf 3424599) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 15369543813) (lf 15638257893)) (node (node (lf 14027202705) (lf 12214255623) (lf 14027202705) (lf 14027202705)) (lf 102816082649251) (lf 12396644407632502292496) (lf 974899)) (node (node (lf 7895918115861830975622) (lf 13087604776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 15101272277) (lf 141304359002337)) (node (node (lf 8191210140627843104918) (lf 13087801408) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1423169371576303644) (lf 9371954918371161129118) (lf 3457321))) (node (node (node (lf 10268778629) (lf 3490145) (lf 10268778629) (lf 10268778629)) (lf 8412526037914533249156) (lf 1044953874766020804) (lf 16040943787)) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693907620) (lf 1744981) (lf 17181769944)) (node (node (lf 88520954929301) (lf 13892943916) (lf 88520954929301) (lf 88520954929301)) (lf 12148048020) (lf 14967070931) (lf 3293443)) (node (node (lf 106113677910169) (lf 15033172035) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672799) (lf 141302345490653) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 2064591) (lf 2886000675) (lf 2886000675)) (lf 4362592305) (lf 59930430971973)) (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8486322024707295297670) (lf 5436448837) (lf 1957999)) (node (node (lf 117110136316053) (lf 123155503644696) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 990910679573102740) (lf 141304224768221)) (node (node (lf 85837127537679366701088780) (lf 16912908340) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953558553) (lf 139103322218701) (lf 3457297))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (node (lf 24741763391493) (lf 16913268832) (lf 24741763391493) (lf 24741763391493)) (lf 1728707) (lf 128108608413863)) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (lf 1044928033423917192) (lf 663631) (lf 7449944113)) (node (node (lf 47832446984211) (lf 117658213859356) (lf 47832446984211) (lf 47832446984211)) (lf 91880723694654925561987088) (lf 1777753) (lf 14093884494345342271550)) (node (node (lf 6375596055) (lf 12482797626) (lf 6375596055) (lf 6375596055)) (lf 1126004372998013082) (lf 53332690001951) (lf 3359011))) (node (node (node (lf 1630343) (lf 3359067) (lf 1630343) (lf 1630343)) (lf 95119098552453) (lf 8412670172895966150788) (lf 1908965)) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (lf 1053944579064422562) (lf 1728595) (lf 811091)) (node (node (lf 13745439023113) (lf 123156577386536) (lf 13745439023113) (lf 13745439023113)) (lf 3691405347) (lf 1843417) (lf 17249050849)) (node (node (lf 53330676293663) (lf 117660629778496) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 11342651529) (lf 3391845) (lf 11342651529) (lf 11342651529)) (lf 25841275035683) (lf 1044953874766020744) (lf 7315742821)) (node (node (lf 46732801155093) (lf 2064519) (lf 46732801155093) (lf 46732801155093)) (lf 1433647) (lf 48933972254741) (lf 17181769944)) (node (node (lf 720660063086346376) (lf 125355869110316) (lf 720660063086346376) (lf 720660063086346376)) (lf 93694038668630720082395158) (lf 1810525) (lf 3449251)) (node (node (lf 123705863938201) (lf 1884227) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 123159530176596) (lf 15235063971) (lf 15235063971)) (lf 141300197744801) (lf 13134568226422340206628)) (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (lf 57727112241161) (lf 5167947789) (lf 69826438324271)) (node (node (lf 117110136283269) (lf 139648178307096) (lf 117110136283269) (lf 117110136283269)) (lf 1450033) (lf 103367511405016791359471638) (lf 140754468946156)) (node (node (lf 88521223348365) (lf 12214362166) (lf 88521223348365) (lf 88521223348365)) (lf 31339638497305) (lf 121510330736797) (lf 3227927))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 139653278580836) (lf 55528088969221) (lf 55528088969221)) (lf 55531042021381) (lf 1071984270166999206)) (node (node (lf 9731940489) (lf 10469212167) (lf 9731940489) (lf 9731940489)) (lf 58827831894059) (lf 1712335) (lf 1657385143260479568)) (node (node (lf 84023517546408279781031942) (lf 16912711708) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751766697) (lf 53332287332377) (lf 141304358756543)) (node (node (lf 12819112095) (lf 116560715481146) (lf 12819112095) (lf 12819112095)) (lf 3959857197) (lf 69825364418591) (lf 3162407))) (node (node (node (lf 22541666164741) (lf 3342685) (lf 22541666164741) (lf 22541666164741)) (lf 125905424130181) (lf 15503909063) (lf 7449976939)) (node (node (lf 14161207443) (lf 1695879) (lf 14161207443) (lf 14161207443)) (lf 97318390292645) (lf 6107619411) (lf 2056419)) (node (node (lf 48929945346057) (lf 139649252048936) (lf 48929945346057) (lf 48929945346057)) (lf 1482805) (lf 1794139) (lf 1157564759124213952)) (node (node (lf 53330676293661) (lf 16913006656) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956079) (lf 53332689952801) (lf 3457327))) (node (node (node (lf 9887652997286160605188) (lf 3539301) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 10846928735012479320070) (lf 876635) (lf 7315497005)) (node (node (lf 83418980732527781374738436) (lf 92369177608216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228243499) (lf 12544182333624451366932) (lf 8523833435)) (node (node (lf 972865490711134344) (lf 100067638165556) (lf 972865490711134344) (lf 972865490711134344)) (lf 93696104730989123407757334) (lf 53332555767837) (lf 3178761)) (node (node (lf 106113677861009) (lf 17046683715) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 6778806307) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3211591) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1017906985415508131) (lf 139652204838996) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 140750441922720) (lf 130307766132901)) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (lf 89464347826477860678582308) (lf 14832771277) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416605737) (lf 119311441649815) (lf 2089087)) (node (node (lf 990879889489084564) (lf 116560447045686) (lf 990879889489084564) (lf 990879889489084564)) (lf 4228341787) (lf 8265136760400524181660) (lf 3424537))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 15369609413) (lf 1908841)) (node (node (lf 11879456905) (lf 11543085063) (lf 11879456905) (lf 11879456905)) (lf 102816082665643) (lf 1712209) (lf 1657384043480219696)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (lf 797232803100295312) (lf 15101272279) (lf 1153061709118423230)) (node (node (lf 14966579355) (lf 15436562490) (lf 14966579355) (lf 14966579355)) (lf 4362510365) (lf 140202833862815) (lf 3326247))) (node (node (node (lf 84122371432581) (lf 3375457) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 15638143175) (lf 16040960235)) (node (node (lf 29138736029715) (lf 14362402902) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577765) (lf 14698602707) (lf 8523800663)) (node (node (lf 84628054252200188107210772) (lf 105564659515436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11363446580124630417428) (lf 14967087323) (lf 3227907)) (node (node (lf 53330676293649) (lf 14227767363) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705591) (lf 12986944728738600517664) (lf 3391797))) (node (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (lf 100617059377319) (lf 1794253) (lf 139104127639725)) (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 91277957943850287122169894) (lf 121510330785941) (lf 16980599003)) (node (node (lf 102815008792731) (lf 13087703092) (lf 102815008792731) (lf 102815008792731)) (lf 12752183446) (lf 123709890978005) (lf 3195149)) (node (node (lf 8264866511433774596240) (lf 14362001487) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 15772475619) (lf 3277117))))) (node (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1884239) (lf 1335331) (lf 1335331)) (lf 9371806279240076607646) (lf 57731139264549)) (node (node (lf 918828891648401540) (lf 3441009) (lf 918828891648401540) (lf 918828891648401540)) (lf 127005875364007) (lf 1925315) (lf 1135037413930598604)) (node (node (lf 117108525703317) (lf 13892780056) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 990910679573217428) (lf 16846250171)) (node (node (lf 981871590655615122) (lf 123157382692916) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813353) (lf 139103053766813) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 55528357404707) (lf 139652339056726) (lf 55528357404707) (lf 55528357404707)) (lf 811075) (lf 128108608643239)) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (lf 792726454291169416) (lf 14832738445) (lf 7449976913)) (node (node (lf 30238650343447) (lf 10469629980) (lf 30238650343447) (lf 30238650343447)) (lf 4362477609) (lf 972895731106496662) (lf 14093884496544902529086)) (node (node (lf 2214846487) (lf 16912924726) (lf 2214846487) (lf 2214846487)) (lf 137451705688234) (lf 53332690034775) (lf 3277083))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (lf 125905692565667) (lf 125908377247941) (lf 1908967)) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167055019) (lf 15101206733) (lf 1007715)) (node (node (lf 7896026205551422750854) (lf 13892911144) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187619) (lf 1777877) (lf 17249067233)) (node (node (lf 1318945) (lf 12885549120) (lf 1318945) (lf 1318945)) (lf 1423172670111186972) (lf 9371954918370892693662) (lf 3506473))) (node (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (lf 8412526040113556504708) (lf 972891882010476680) (lf 15772442795)) (node (node (lf 46731190542357) (lf 1884167) (lf 46731190542357) (lf 46731190542357)) (lf 1062946280693907596) (lf 51132995625029) (lf 2097384)) (node (node (lf 119307280507029) (lf 116559775957036) (lf 119307280507029) (lf 119307280507029)) (lf 12148048020) (lf 14967070875) (lf 3326211)) (node (node (lf 123708011454623) (lf 15033983072) (lf 123708011454623) (lf 123708011454623)) (lf 96111964126363120197550110) (lf 141302345474257) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 87650737709102135901454371) (lf 17046683727) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592289) (lf 57731139018789)) (node (node (lf 1187975) (lf 3539313) (lf 1187975) (lf 1187975)) (lf 1384489) (lf 6241787981) (lf 8523735147)) (node (node (lf 99516339626117) (lf 125354526933016) (lf 99516339626117) (lf 99516339626117)) (lf 16040452263) (lf 1761367) (lf 139105067180253)) (node (node (lf 88521223397525) (lf 139650057355316) (lf 88521223397525) (lf 88521223397525)) (lf 31339772715033) (lf 123709890863261) (lf 3490065))) (node (node (node (lf 13221568645) (lf 3342667) (lf 13221568645) (lf 13221568645)) (node (lf 55528357437477) (lf 139653010145376) (lf 55528357437477) (lf 55528357437477)) (lf 1859779) (lf 131407143526599)) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (lf 1044931881915957384) (lf 647239) (lf 7449747505)) (node (node (lf 47832447049751) (lf 123155772080156) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 53332287348821) (lf 141304358985919)) (node (node (lf 6375858207) (lf 13087752250) (lf 6375858207) (lf 6375858207)) (lf 4362559541) (lf 69825498701855) (lf 3391779))) (node (node (node (lf 1122313) (lf 3490139) (lf 1122313) (lf 1122313)) (lf 125905692598437) (lf 1630279) (lf 15638241449)) (node (node (lf 10403094675) (lf 12886007872) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 5839167571) (lf 811059)) (node (node (lf 31337759301653) (lf 125355600674856) (lf 31337759301653) (lf 31337759301653)) (lf 3691405331) (lf 15101272217) (lf 17249050817)) (node (node (lf 18143888220177) (lf 123158187999296) (lf 18143888220177) (lf 18143888220177)) (lf 35738356211759) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 6198790635083801870468) (lf 3424613) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 30239321546787) (lf 1044953874766004360) (lf 59930565189677)) (node (node (lf 46731190509573) (lf 17046683655) (lf 46731190509573) (lf 46731190509573)) (lf 3288719399) (lf 51132995510293) (lf 17181769944)) (node (node (lf 7969714099905612644488) (lf 15436447788) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730989123407855654) (lf 53332555817045) (lf 3482023)) (node (node (lf 106113677893777) (lf 1884355) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117051) (lf 9445746397715736690848) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 125358553464916) (lf 11476983971) (lf 11476983971)) (lf 141300197630113) (lf 13134550210374361710628)) (node (node (lf 1302663) (lf 3539315) (lf 1302663) (lf 1302663)) (lf 26940786647049) (lf 7315628109) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 92369446043676) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737416622121) (lf 103367511432038939215052822) (lf 140754468946140)) (node (node (lf 121506840682645) (lf 13087719478) (lf 121506840682645) (lf 121506840682645)) (lf 35737953443865) (lf 139103053717661) (lf 3277079))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 2064614) (lf 55528894341157) (lf 55528894341157)) (lf 11953868503918561476612) (lf 1044962122311188646)) (node (node (lf 10805715085) (lf 10470088732) (lf 10805715085) (lf 10805715085)) (lf 10994520702001000833058) (lf 1695943) (lf 1657385143260479536)) (node (node (lf 118207768879251) (lf 139648446742556) (lf 118207768879251) (lf 118207768879251)) (lf 97318390276241) (lf 14564384981) (lf 140203773386943)) (node (node (lf 14966595743) (lf 117660227125306) (lf 14966595743) (lf 14966595743)) (lf 3959857181) (lf 105784551419033653416149022) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 3244383) (lf 22541666230281) (lf 22541666230281)) (lf 99517413499013) (lf 8486466157489704943750) (lf 7315742763)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 130304007577771) (lf 14430150867) (lf 2056403)) (node (node (lf 18143619751945) (lf 98967589650476) (lf 18143619751945) (lf 18143619751945)) (lf 3557187621) (lf 6376104027) (lf 3162371)) (node (node (lf 35736342700049) (lf 139650862661696) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956063) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 9887797121270329483268) (lf 3228009) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 96218610196643) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (node (lf 86321931657363) (lf 94568200896536) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 972865490711117960) (lf 102266661453876) (lf 972865490711117960) (lf 972865490711117960)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 3211529)) (node (node (lf 123705863905425) (lf 17047249022) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 15504023779) (lf 3506491)))) (node (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 140750441808032) (lf 1062977070778040516)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (lf 89464347826477860678582280) (lf 15906513101) (lf 1144045712696983758)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 118211661586583) (lf 69826975227967)) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (lf 94905178124557991190806554) (lf 9298167940976811344028) (lf 3473689))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (lf 95119098552483) (lf 13758931077) (lf 7047258153)) (node (node (lf 14026940553) (lf 11543830572) (lf 14026940553) (lf 14026940553)) (lf 102815948431523) (lf 6510223437) (lf 1007735)) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912544912) (lf 1777879) (lf 1153061708313116862)) (node (node (lf 12819095703) (lf 16912957498) (lf 12819095703) (lf 12819095703)) (lf 4362444829) (lf 122610245099679) (lf 3375401))) (node (node (node (lf 92918464454789) (lf 3408225) (lf 92918464454789) (lf 92918464454789)) (lf 6641602578041397330052) (lf 14564253833) (lf 15906726115)) (node (node (lf 46730922074131) (lf 15033171975) (lf 46730922074131) (lf 46730922074131)) (lf 130304007577741) (lf 14430134419) (lf 8523800631)) (node (node (lf 84628054252196339615170568) (lf 11543273516) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1482916) (lf 14832853203) (lf 3252619)) (node (node (lf 88521357631641) (lf 14228676692) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3424565))) (node (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (lf 127005338443943) (lf 1925325) (lf 139104127590605)) (node (node (lf 117108525670547) (lf 105563317338136) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 117112149942421) (lf 16980598971)) (node (node (lf 120407194837147) (lf 12080242740) (lf 120407194837147) (lf 120407194837147)) (lf 12282282134) (lf 139103322218715) (lf 3260685)) (node (node (lf 8265006124671624773784) (lf 14362992726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866543) (lf 15504007331) (lf 3309885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f61c2838d11f1 0x28fe25f85770bc5 0x290628986d106e1 0x290e09785ad07a2) (w 0x29162c385990915 0x1b8409585330a29 0x121e243801c948f 0x72524c2130596)) (q (w 0x282525c24104a2 0xd7a0f1c1f103c6 0x22743eb4a4d8496 0x22843ee47d78f02) (w 0x29460c183aa949f 0x20aa3efc76d0fbd 0x2423b875d1132 0x2956450883694a7))) (q (q (w 0x21c252bc7731021 0x1d7c3ae48719116 0x227c3c1475d8012 0x1d7e004808d0eb6) (w 0x98a52cc89b1015 0x1f9a52dc00d002e 0x297e4038a5d914a 0x1ba2530c4e10db5)) (q (w 0x13c0634a638a96 0x7dc2a885ee94cb 0x17be3b8883c83ef 0x2823b8c0db06c1) (w 0x1e2a0fdc1e703f6 0x20943b4c08d0ed2 0x20f603d82ea8f17 0x16c3c0889d0ee9)))) (q (q (q (w 0x22443694a67811a 0x29a62f787e29123 0x1f74535c8a10f35 0x29b626b85228fbb) (w 0x1b6a3f2c7730fc9 0x226c4224a6f89b2 0x144c539c8a914e3 0x17f418886a294eb)) (q (w 0xa041bd86370c72 0x1fae44d87ea94ef 0x165c38c4a799152 0x29f63b988ae94f7) (w 0x50a53fc5ab0bb9 0x1b6a540c1b901a6 0xe5c2094a838dfe 0x2a1e45288a2950b))) (q (q (w 0x2a262ba81d50bb9 0x1fc2545c64f0c41 0x29f439447f18ee6 0x4041b048119022) (w 0x2a36543888294fb 0x217a547c4d70a4d 0x219c4324a919142 0x1c5a549c80f10cb)) (q (w 0x162c2834a958b2e 0xdfc0df8144952f 0x227c4144a9986f6 0x2a6e04684770f06) (w 0x1f9e3f388a50f31 0xf743944a9d82ba 0x2a8629c86e8953f 0x2172551ca5d0f7d))))) (q (q (q (q (w 0x190c3724aa5950e 0x2aa63a7898c954f 0x7e40ba4aab92f2 0x22043e741f98a9e) (w 0x1f3e32686ee8a9f 0x26be4d788cb0039 0x282437c89b10dd 0x1bba556c8d913f6)) (q (w 0x1d343774aaf8e9e 0x72558c54d0ddf 0x227c3e549df93be 0x2ace52788088f97) (w 0x1c5255ac64d0dd5 0x3e41b04ab78d02 0x2a4654888369573 0x22843e94abb8bc6))) (q (q (w 0x1e9644f87a48fa7 0x13d255ec4550c6d 0x154c3754abf899e 0x1db63b688609583) (w 0x11b4235849b0899 0x2b0e32886ea8937 0x9041af4ac58aa6 0x21b6450886c958f)) (q (w 0x1eaa564c3330141 0x154c55747ab8ee6 0x12d425b846c955f 0x2b363b787e09597) (w 0xc0c567c1b50141 0x2b4e1f680a095a3 0x2b56214842b08d5 0x10ec2654ad7803a)))) (q (q (q (w 0xa9a56cc46d08d6 0x1f941ae427784ee 0x2b6e2208622854f 0x244c56ec74f0dcd) (w 0x2b8632888ff15bf 0x1944571c5470dd5 0x2b9e571890895cb 0x149a56ccad90935)) (q (w 0x22044104ae988aa 0x11b421e84ca9043 0x1bba575cacb08d6 0x2aec27c46ef8aa2) (w 0x14b42a6890d0aea 0x1ea255dc9090dd6 0x9141af47a99142 0x964340862095db))) (q (q (w 0x2bc6122836495df 0x1ba2579c5f70c3d 0x191c4a84af58e9e 0x2be618480a095ef) (w 0x242a57dc3bb12e1 0x14b429f84f5099e 0x2ace559841295fb 0x13d257fc7430dc9)) (q (w 0xfa41be4b0194d2 0xabc10882b09607 0xfd41fb80a0960b 0x2b7e3288ade960f) (w 0x2c261dd83af12b5 0x2c2e37d86fd0915 0x1944586c54d0dd5 0xd7c07e8a4a961f)))))) (q (q (q (q (q (w 0x1b642834a4b86c2 0x2c4e1fc83789623 0x28258ac3fd06f9 0x6d457c4b17865e) (w 0x1ca257cc3a90756 0xfac5694b198b56 0x1bfc3828a3a87d7 0x165c26b850695a7)) (q (w 0xeaa58ec1071637 0xf744eb4b1f857e 0x1d142dd873c9643 0xffc20080a09647) (w 0x26441da8958964b 0x2ca61d889be964f 0x2454595c7430e2d 0x17842f185ab0ada))) (q (q (w 0x20dc485876b10be 0x153457e853f121a 0x1dae32886eb0a5a 0xeac57c82db033d) (w 0x19f4342848b0306 0x1dac48485970e32 0x244c47e88f70dfe 0xef447983af0776)) (q (w 0x241c459890311f2 0x2aec52588f28ed7 0x22cc481865109ca 0x1dae328876b15ce) (w 0x11da525c3f9074d 0x17ec31048299052 0x84012876a9577 0x2b1405680a90146)))) (q (q (q (w 0x1154295402180a2 0x2b9e220861e8ed7 0x144562802115c1 0x2b8657b86ea8043) (w 0x14401088f50aa6 0xaf4525402180a6 0x5f41fd83a880a3 0x2bf602880a11497)) (q (w 0x2cb636f83dd06e1 0xaba41cc89b1071 0x1ca2597c30f060a 0x1caa598c6c50d96) (w 0x144a35fc72d0d7e 0x159c2e2472b899e 0x2a4209472d837a 0x2441024b338156))) (q (q (w 0x1b6431b41ff83fe 0xe9a102c45515d2 0x197435183110616 0xcac26186bc966b) (w 0x2ce644f875a966f 0x2cee3ac882708ed 0x10e4413889d1029 0x30418280a0904f)) (q (w 0x2cfe21d8504967b 0x1f6a5a0c6630db5 0x282451c8a3114a 0x22743c84b438272) (w 0x3d600480f50eae 0x6dc3c8c0c10141 0x1e1c4408802968b 0x1d6441984c49007))))) (q (q (q (q (w 0x61a262c08d0f02 0x122a3acc0cf0ac6 0x9a2419c4a50cc2 0xea2130c261001e) (w 0x2294420426987d2 0x10402183729083 0x8163238204968f 0x17dc22a86450c6d)) (q (w 0x2d2e09d837e9693 0x18ea5a6c2c305d1 0x1e725a7c68d089e 0x11143114b5194b2) (w 0x1e8643387a096a7 0xdba5aac1b90311 0xbaa5abc27107b2 0x1d8c4164b598106))) (q (q (w 0x8b4150476388ee 0x20b613c837a845b 0xc621f80310955 0x29145adc6850e35) (w 0xedc1da893712e6 0x13d2522ca1113ee 0xc3c3514b5d81da 0x2d8610f835c96bf)) (q (w 0x2a2a5b1c13b06f9 0x1d3c38d4a8b8daa 0x2d9e2a886e896cb 0x1f3a5b4c64d0c41) (w 0xf241bd4b6b8a9a 0x2dbe32786e696db 0x275a5b8c74d16cd 0x29161d78a450e9e)))) (q (q (q (w 0x1ba25b9c5530dd1 0x2dde5138b758a7e 0x2de630b86cd09e9 0x1baa5bdc6471471) (w 0x34c5aa4b7d8a82 0x14d40ed815c96ab 0x2c2c522898e96ff 0x1bfc4e089f71422)) (q (w 0x572522c6f90df6 0x4ec2934b0b8b9e 0x18cc5af86369703 0x2d7e37d86f90daa) (w 0x1e7a41bca6b106d 0x58c535c7c51116 0x20ae41584769707 0x104c52cca590f85))) (q (q (w 0x1d345174b858542 0x2a4e54985e2970f 0x1f0a5c4c3c906f9 0x3341b047c39136) (w 0x193430f4b8b86fe 0x1b5433f843d171b 0x1d3c5bd86e6971f 0x84454c4b918df2)) (q (w 0x2e56140837a9727 0x1ba25cbc3b3126d 0x1dbc3e24b998e9a 0x1bfc5cb89c08edf) (w 0x2e5e37c8b9113ae 0x25ca5cdc54d0dd1 0x43c00e82450762 0x2704478836101fa))))))) (q (q (q (q (q (q (w 0x2e444eb89f70dfe 0x2e465228b970df2 0x1b925cbc08305d1 0x2e441af4b9d8c8e) (w 0x33c0c44a45948a 0x2e7e08983609723 0x14125d0c10d06c1 0x1e0c0464ba38a8e)) (q (w 0x2e961c989d68f07 0x14123b9c7730f45 0x226c3ce47a38a8a 0x15143a986e88f3b) (w 0x2e9e0e985e29137 0x1f5e19687d70119 0x2ea619c83310141 0xe925d5c64f0c45))) (q (q (w 0xfb61f68bad82fa 0x2ebe09586e106e1 0xa7a13cc2791531 0x14f43744bb184d6) (w 0x1f125dac7531767 0x1b4427947c5959a 0xd725dbc35d159b 0x2eee1198bb98686)) (q (w 0x2ef609381230ebd 0x2ec25dfc6c909e5 0x11b431c8bc1809e 0x2f1643085e29787) (w 0xdfc1be830d159d 0x2f1e2cb8506959f 0x1c625e4c34306e5 0x18fc1504bcb8cd6)))) (q (q (q (w 0x1d543744bcd8466 0x20be4178476979f 0x2f4651386e11351 0x149c29484dd0b89) (w 0x1c542af883297a7 0x20ce36b842d0e2e 0x144c2ee876d1089 0x11ba3b6c12b03a6)) (q (w 0x1b62a9865100da 0x14523bcc8990ef1 0xdba422c11f089e 0x226440c4bd585de) (w 0x22743ab80089033 0x1ec0f481a28eaf 0x2f6603582ae97af 0xb8a5edc2bf0439))) (q (q (w 0x18825eec23f057e 0x1994165425584aa 0x47c2d2852497bf 0x2f8e46580a097c3) (w 0x167e2d1847d0b3d 0x18d22d1c5f70c65 0x145213fc27f0d3a 0x1b0c2794be5899e)) (q (w 0x4e609c837c97cf 0x198c1bd82810d41 0x198e39f873d0976 0x18e2564c33b1591) (w 0x253a5f4c04b009a 0x11925f5c2370456 0xfc40504bed8862 0x12dc31c4bef87e6))))) (q (q (q (q (w 0x133c2794bf18976 0x2fd609b852497e7 0x13ae36684eb0c2d 0x2fde040824d05d1) (w 0x1f161ae87c50539 0x11325fcc4550a45 0x1ec0cd444d8852 0x27042d589b697f7)) (q (w 0x158c1d44bfd9372 0x8cc4b64bff8ac2 0x1e1e44087869803 0x2052401c8030119) (w 0x209c23b4c039676 0x209e22a852888ef 0x30160498091080d 0x243a603c24f0c49))) (q (q (w 0xe9a604c8f50466 0x30363838c0b8586 0xde25f1c9b317c5 0x2841bcc0490096) (w 0x129425382e6981f 0x15842ae873c9823 0x304e0a0837c8ac3 0xe9a60ac2c10439)) (q (w 0xafc1d34c178e0e 0x306e070875e9833 0x282448c8a51121 0x1b3c1ae4c1d866e) (w 0x3045684c1f8c2a 0x1fce45287f295a3 0xf9a3adc75b0011 0x6bc19483e79006)))) (q (q (q (w 0x1adc18c87250d6e 0x2ce43c941af8e4e 0x1e1c04648038012 0x133c09585128f0f) (w 0x308622a86329673 0x1d2e3a585bb0bd5 0x2a02611c52b13fd 0x12e43964a818092)) (q (w 0x1d660c987588e5b 0x115a185c30b17bd 0x12e42e344578856 0x170e25c85c28b8f) (w 0x180a2e4c4b90b91 0x12ec3524603885e 0x1a8e25d86a28d4b 0x138a34fc4bb0d3d))) (q (q (w 0x12e42e244e3885a 0xa36025828c8b8b 0x1a82144c04b0511 0x12c14546a18976) (w 0x50e02481428517 0x5120a3c049028d 0x12d426541458092 0x1be023806e8997)) (q (w 0x2cf25a2c4b91689 0x1040994b3d8976 0x4d602081348267 0x114a228c04508a1) (w 0xfc02c4453808a 0x16e01f805a80b3 0x16da21bc421086d 0x12c42dc45b78962)))))) (q (q (q (q (q (w 0x1a5e25986968b73 0x9ca21cc4210871 0x10409842738086 0x9d602182748263) (w 0x2d32596c34b1659 0x14fc1024b4d8cfa 0x2ce62988b38840b 0x126a533c03f14cd)) (q (w 0x12ec59a449b95aa 0x290e3708a42966b 0x2b625dec0411779 0x19743514ad595aa) (w 0x1d9c0044ad98e66 0x1d863b080088ecf 0x232004c7650011 0x1e0404647658f0a))) (q (q (w 0x2363c4808c8f03 0x2ca3c2c78f0165 0x1ebc10740b38f1a 0x83e3d6820e8f13) (w 0x126217ec7d505f9 0x213c2ad44999062 0x156e426855a8f1b 0x196a3c7c87b0cb5)) (q (w 0x224c369465b90f2 0x1ebe44b86d28f5b 0x83a369c8950da5 0x22942ad420f914a) (w 0x196e452865a8ab7 0x2ca3eac88b1111 0x222c17e40b39116 0x1266445849885fb)))) (q (q (q (w 0x1e12418c8671091 0x219c3c6478590ce 0x1fd645087f48f1b 0x1e3a3c4c8a10f11) (w 0x22843d6478f9142 0x1f2640987c88f5b 0x1e023dac89d0f69 0x227c3be4781913a)) (q (w 0x1fe644f87f88efb 0x1d6a409c89f102d 0x227c414475b913e 0x207e44c881e902f) (w 0x1ee23cac8990f29 0x226443b47b99132 0x1dfe440877e9053 0x208a3b0c8810ec1))) (q (q (w 0x216c004482390b6 0x23642d808c8013 0x1ef23bdc8050ef5 0x201440047bd900a) (w 0x1d9e40287669003 0x72217c42f0039 0x11ec00e44298852 0x10b6216801c88f7)) (q (w 0x72215c42b0039 0x276c00e4485890a 0x21264b0801c900b 0x72426c9450039) (w 0x27ac00e484f93ee 0x219e492801c90b7 0x7243bc9ef0039 0x25f400e487993c6))))) (q (q (q (q (w 0x22064e2801c90f7 0x72444c9970039 0x27cc00e488b9206 0x764f3801c9127) (w 0x122a00cc0190915 0x6c24540118022 0x122e468848a8037 0x114a228c42308a1)) (q (w 0x12bc22844538846 0x114e257845288a3 0x115a402c8d51009 0xc4456c4457896e) (w 0x10ae026842a912b 0x2122245c8d50915 0x22ec4264849917e 0x213e478884e909b))) (q (q (w 0x219a42dc8e510b5 0x23a443b4867916e 0x21e646e887890ef 0x21ea44bc8d913bd) (w 0x233c440487b9186 0x222646388889103 0x224a445c8b31115 0x238400e489391da)) (q (w 0x22663708b38803b 0x220244ecaeb15a9 0xafc161889f8032 0x272416180111392) (w 0x229600c88969143 0x27ec15f82c30022 0x22fe0c28484916f 0xdc2468c34306dd)))) (q (q (q (w 0x8cc49848d58686 0x1c241d548d9922e 0x2eb405048e58ac6 0xce4492c3eb1207) (w 0x17c06349458662 0x25f638283a692c3 0x22fc1d4499787fa 0xd243ae48bf8e12)) (q (w 0x1c242b549c5868e 0x277e52787e893b7 0x6a4f1cc0d0031 0xbaa4f3c2bf182e) (w 0x1a1e225803b0d0e 0xfa420c81391751 0xcdc1978c0e8273 0x280446f875e93d7))) (q (q (w 0x28a411489ef93ca 0x27de36b850693e7 0x2b560dc80d3028d 0x81256cc6df06dd) (w 0x2eb608f8b3984d6 0x101c5efc0910679 0x107c37c84078606 0x1d3c607c717083a)) (q (w 0xecc1df895a984b 0x24641d8891e984f 0xe3447a4c27984e 0x191c4994c298716) (w 0x30b63e188869857 0x1452617c79d1789 0x2cb2618c7ef1062 0x274a619c15f0fce)))))))) (q (q (q (q (q (q (q (w 0x29741b78b399672 0x30cc0b1811f0f32 0x30d61ee86df0696 0x11ba61bc26f1779) (w 0x13e42f18431097a 0x273261cc83510ba 0x30ce6198c350256 0x30d63a7874d139d)) (q (w 0x30d44ea87531459 0x30944df4c3b8dd2 0x303c4904c3d9356 0x133c2d5876c981f) (w 0x1d3c6074c3f939a 0x30f41dc8921126a 0x30de1388c36981f 0x256a620cc27181d))) (q (q (w 0x2572621c9190766 0x31044b88c43184a 0x310e29f894a9883 0x1a14452c01b1149) (w 0x1c5c38d86fb0dfa 0x26d41d9892a988b 0x28bc61b8ad8988f 0xdba624c9e51402)) (q (w 0x12b42108c3717ce 0x31242ba85e309f2 0x58c0ae805500ae 0x133427a4be781ce) (w 0x47c2358ae90862 0x11540b1815d009e 0x6c00c88669893 0x1bec37e86851897)))) (q (q (q (w 0x24ca626c7170e36 0x2cb41b7892d175a 0x104c4038a5d175e 0x24dc0ed86df064e) (w 0x1d343a18c4f925e 0xf2c1d98935189a 0x26ba628cc290696 0x1a14629c01b0032)) (q (w 0x1c5c38d86fb0dfa 0x315e22a846698ab 0x10c402784bd17fa 0x58c2f185dd137a) (w 0x29543ce886509f2 0x104c404880b101e 0x14d42ba83d3064e 0x1d343a189b91382))) (q (q (w 0x26fc07381d118aa 0x31466148c51123e 0x1a1400d80191115 0x1c5c38d86fb0dfa) (w 0x316e1d988f298b3 0x311c6288c5d91fa 0x31361d98c4c98a3 0x29745d7853f1259)) (q (w 0x76c1938413100e 0x31343a683b3125e 0x2ff2626c34b0796 0x21942ee8c5f8a7e) (w 0xf4c1938413101e 0x1d0c4dc89c10aea 0x247c0e88c550e9a 0x26fa626c52d189a))))) (q (q (q (q (w 0x311c62689350766 0x311e6148c5118ba 0xe3c5968c3706dd 0x31361ee86df0696) (w 0x15d4296853f187d 0x1d0c4eb86df186a 0xda46204c3f8e9e 0x76c19384129883)) (q (w 0x31761d8896b18a3 0x31864b4820512dd 0xdbc08f826b0762 0xd2c5d786df165a) (w 0x1cb42944c638796 0x312406d819d1502 0x76c29a84550c8e 0x28745138a2f1472))) (q (q (w 0x29543ce8baf18c6 0x201c404880b14ba 0xda41a583cb18ba 0xdc45d689b69893) (w 0x148a632cbaf06de 0x31a63198c678db2 0x2ff43468c6b88aa 0x1b2c59887270b4a)) (q (w 0x2a1c4de864718ca 0xf4c209880714ba 0x270418e81db0dbe 0x255a636c95b1372) (w 0x31246364c6f8762 0x30a4374874d0e86 0x23dc1d888fc9893 0x31c610f835e98db)))) (q (q (q (w 0x25a2624cc4918d9 0xd2c5d783b10a7e 0x6c4244c6d8796 0x17b462e4c738032) (w 0x1ca42d28c73093e 0x1fac40388a90762 0x291436f8c6d14ba 0x1c6c37886fb0dfa)) (q (w 0x289a636c3cb0e2e 0x29745d78c630a7e 0x1d343a18c5d100e 0x30a41e5834b18da) (w 0xec447b4c639892 0x2ff43944c6398c6 0x104c403853f150e 0x6f42f689b903b6))) (q (q (w 0x68c0cf80fd0312 0x1b7c629849f0952 0x1be437d86fd148a 0xc7438b871b0de2) (w 0x31945fe8b30837b 0x297454389bd0a7e 0x76c36f8413100e 0x1d343a189b91382)) (q (w 0x2caa0dec31d037a 0x6f41e989c1148a 0x318c4ad88fd12ee 0x6220decc291892) (w 0x21c0d1819f01fa 0x25404e84811302 0x6f662081bd08f2 0x43c0d1803306cd)))))) (q (q (q (q (q (w 0x31261d889571883 0x309c6248c4112ed 0x1a1400841bd837a 0x1c5c38d86fb0dfa) (w 0x31261d989289883 0x6f46248c41188d 0x30a41d98c4e9893 0x1d0c3a683cb0696)) (q (w 0x2f9a624cc5b1892 0x29543ce8865159a 0x2024405880f14ba 0xf4c1938413100e) (w 0x26e44e085750a6a 0x311c620874d0e86 0x26d447e81d101ce 0x30a4624891f1366))) (q (q (w 0x17b400e4acd837a 0x1ca425e81db0b4a 0x201c45486bd0826 0x1fb452e87eb0faa) (w 0x171404d86a2988f 0x9ac29e852b0c76 0xdbc08f887910ee 0x1b7c1a58b2d175e)) (q (w 0xc9c31f8c470856 0xf2c00c801b10b6 0x47c6114c478dbe 0x201c52e8b2d175e) (w 0xc9c50181db0826 0x12e425a84b70bda 0x1ba22f6c3cb0696 0x1a042f68c41188e)))) (q (q (q (w 0x1bf4522866b0d0a 0x1b5c37886f90df6 0x30a438b871b0daa 0x137c576842c8bdb) (w 0x23844c38a1f0a4a 0x6c2164c238e9a 0x149402684dd09be 0x12fc54d4c478a52)) (q (w 0x18fc35e8b371893 0x1a3c62389e11442 0x19f43428681064e 0x18d2623c4b30cd6) (w 0x14945118c4f8c8e 0x311c38c86d50dae 0x1a342d28c230b52 0x2a1c3ea87270e52))) (q (q (w 0x28aa611c807101a 0x316e50f8c47840a 0x9ac596811f175e 0xd2c1e586df06de) (w 0x9ac1388c2318a2 0xdbc5a3811f024e 0x1d3436f86f7165a 0x308e1e5834b175e)) (q (w 0x12f422a86471785 0x18fc35b86bd0d1a 0x203451a87c30faa 0x104c33586811016) (w 0x29140ed83270e32 0x308c5138a2f1472 0x1d341e5834b175e 0x314450a4c238e86))))) (q (q (q (q (w 0x18fc21c84f898c7 0xa6c14e815902ae 0xae4000826f0416 0x11c42ab8559073e) (w 0x114c28a40018696 0x16dc29884cf0256 0x1f4442c88250002 0x2343c38769102a)) (q (w 0x104c0e481d70f02 0x237c19386930d1e 0x12cc37b86df0796 0x1bdc393872918a2) (w 0x28ba000c3cb0dbe 0x22a4631800118a2 0x29543b78831100e 0x1fbc52e87eb0fea))) (q (q (w 0x61e587e90fda 0x14a4238c11f1659 0x27fc25c84b71422 0xb3c0008baf1846) (w 0x1d0c3a683cb0696 0x156607e83608003 0x16de4c38aed003a 0x2614576855910f1)) (q (w 0xf2c1a58baf0a7e 0xc9c209880714ba 0xf2c00085b703b6 0x15c0b140018e9a) (w 0x202c52e879d189a 0x14d41938413100e 0x260c4c3898f03b6 0x36c087897b12fe)))) (q (q (q (w 0x400f80810346 0x30a42f6874d0e86 0x310462c40018796 0x308e22985108bdb) (w 0x314657685591115 0x3166040810f0345 0x600088f918a2 0x31aa628c6d90c65)) (q (w 0x16945fe868d0a7e 0x191c3658b310e4e 0x297454389bd18ca 0xf4c1938413100e) (w 0x26e44e081db0dbe 0x3152631c74d0e86 0x23f46318c559882 0x6f456680011366))) (q (q (w 0x2bb444940019852 0x6f662c836101fa 0x6f60de83b31269 0x191c566c53f0dc9) (w 0x2894632ca3718b3 0x1cc46284c6b975e 0x25c2398c5290a4e 0x26fc4c681bd0762)) (q (w 0x26cc62a40018002 0x318c628cb09037b 0x30a661483af11fa 0x26fa62ac53d0dd9) (w 0x60008c29075e 0x313a2f6c9070bd9 0x3092614c68d04d6 0xda447f874f0bda))))))) (q (q (q (q (q (q (w 0xdbc53c872698c7 0x31b636f82710d26 0x31d61e387f90f05 0x31de0e981cb03b2) (w 0x130c63cc5730bc5 0x16a434787870ec6 0x22a439487270b5e 0x31ee3f787eb10ca)) (q (w 0xdbc4e68bad13a5 0x31ec63ecbaf165a 0x271c4e188cd0ffa 0x1bdc63686df0a6a) (w 0x274a63dc34b071e 0x297461c8c7f8c8e 0x13c02a8057189a 0x39c61f85751866))) (q (q (w 0x233463b8c7b078e 0x30d429a89c71386 0x1d0c4eb86f718da 0xf1e1a5838f0e9e) (w 0x2724620801b113d 0x1bf438d86850cfa 0xb741af4c338e2e 0x30e638d8c33083e)) (q (w 0x30e43a783c71395 0x6443d43c7859e 0x1a1437e8c3f8036 0x2d9438b8c410cfa) (w 0x31de4bc8aab1302 0xf1c3a787431641 0x31a21e3cc771872 0x274c29f84550c8e)))) (q (q (q (w 0x16942d5868d139a 0x22a43948b218e4e 0x1bdc634cc7d0fd6 0x30d43a189d70dbe) (w 0x31de1c7834b0e9e 0x6c00c80111101 0xe3c1a58c6898f7 0x2732634c6f70dbe)) (q (w 0x291438b4c7d96ea 0x31a663b8c691903 0x1ca42d2854d0bd5 0x320e36f87eb1152) (w 0xe3c6418baf18f9 0x273c63b834b0dee 0x31a663b8c8118d2 0x6c00c801110f5))) (q (q (w 0x31a41b48c2498fb 0x1d0c4eb43c7878e 0xf746408c698e9e 0x13ca1e3c3c71907) (w 0xed44ae4c8589a6 0x322663b8c33190f 0x310400d801910b5 0x322e38b86fd140a)) (q (w 0x313402b83290541 0x18fc30d8421086a 0x21c439484b1071e 0x1f8452e8a870ede) (w 0x322c119835d0fb6 0x19ac33e86850d02 0x1b7c1c7834b16ca 0x31ca5b2c0ed0dee))))) (q (q (q (q (w 0x1bf433f8c4d8022 0x1c6c38b896d0df6 0xed41ae89650466 0x74c5f34c7381da) (w 0x2f9e29a85cb071e 0x47c5d783b518c1 0x2974468826b165a 0xd2c1c78c730fb6)) (q (w 0x31125b2cb650dbe 0x259a622c9fb1882 0x2d94630cc45076a 0x1d2e29e874a96cb) (w 0x3202639c53f143d 0x320c63b8c8916ca 0xf1e0008c63078e 0x58c0ae80571779))) (q (q (w 0x130c54d4b65871e 0x22a4393868f0b5e 0x17742f187eb0b52 0x20d442e8be7147e) (w 0x31b429a86df0f32 0x2f9e2ba81d3071e 0x318e02b81d902c5 0x31de2d485af1535)) (q (w 0x1e9c15c817b073d 0xae604687870fa2 0x1adc3d3c68d189d 0x314e0088c529903) (w 0x26ac3a781bd1879 0xf1e0008369078e 0x318c39485af18e9 0x1fac3d08be71152)))) (q (q (q (w 0x14d436f87ef14ba 0xe3c1ee86f718da 0x2eb451b4c3d8696 0x2ebc596836f144a) (w 0x27c44758c3d18eb 0x1b7c1a5838f1416 0x28b43a48a3b07ba 0x1baa641c9d50ea6)) (q (w 0x1af431e8c898a7e 0x289463b8675097e 0x1ca439385ab0d1e 0x1f543d088a918c6) (w 0x23ac3f687ef0fd6 0x31d418f8a0b13e2 0x28b429a86df1906 0xf7437b8c6d0ea6))) (q (q (w 0xd2c1c787491476 0xcc0d1467593aa 0x2aac3b886749907 0xae42e78c848ceb) (w 0x16bc2d4868f16ca 0x1ca439382230462 0x2f9c454835d18c6 0x293c3fa8a550f42)) (q (w 0x1fa43f78a5d0fd6 0x1bdc63685350dbe 0x3b41a5838f07ba 0xd2c1c78c7497cf) (w 0x2f9a636c3dd0dbe 0x27c44758c6d076a 0x19d45f3ca3b1416 0x27543a48753145a)))))) (q (q (q (q (q (w 0x23ac61e8c6a8ceb 0xd2c1c78a0b13e2 0x107261ec3dd0e3a 0x30f4167841f080e) (w 0x26fc38e89d506d2 0x1b6a203cb9b145a 0x1c0c2b4835f042a 0x43c07e88930312)) (q (w 0x25c460781a3033e 0x2c1c1fb83390172 0x28341b4841f083a 0x1dc42038a3b11da) (w 0x28ca203c9d5131a 0xd7451b8233154e 0x169439488af0fca 0xd2c1c7854d0bd6))) (q (q (w 0x17ae1ee86f70dbe 0x1c742f58be71459 0x14fc3e745eb81da 0x226458584f297cf) (w 0x2894267812b1617 0xd741198a3317ce 0x293c52a87a11062 0x3b41c787e90fde)) (q (w 0x17bc5854c0f8a6a 0x1f6c3f188410f42 0x2c2e09584cf0a6a 0x17dc31184590c6d) (w 0x8cc5198aa70c86 0x28dc585835d043e 0x1b84095837304d6 0xe3c6078c65144a)))) (q (q (q (w 0x244c50d80ed0696 0x207c2294c0f937e 0xf6402b8c3d8eca 0x2ebc28a815f07b6) (w 0x1f8c52e88410f42 0x1b841a5838f0fb6 0x153455343d98256 0xd741198a33146e)) (q (w 0x289429884cf07b2 0x28ec6078a2d0e96 0x19d420380ed0bd6 0x244c4df838f0696) (w 0x286c4758a0b13aa 0x1baa000c001078e 0xf6629f83c78c8e 0x205a1edc6dd1631))) (q (q (w 0xf6448844078d1e 0xd7c12b88f68bd7 0x19d6064888b0762 0x4c43cb882108a5) (w 0x23ec48882850cea 0xdfc1868403034a 0x1cac288811f06fa 0x16ac39488ad1062)) (q (w 0x242c26786dd0a5e 0x245437b83cd0bd6 0x1d343a188ff121a 0x19d647d88fd0e9e) (w 0x1d2e37386471221 0x187413180171725 0xd8438d835f006e 0x23e433a874a9043))))) (q (q (q (q (w 0x1d3c1d788fe8ceb 0x15bc2b9882e9633 0x303e53985109727 0x19343734c6b8e4a) (w 0x17b41da88f698db 0x17b647e86751632 0xa2432e82110c41 0x2d24319830f0d46)) (q (w 0x2f0a33ac4550bee 0x1adc35e868d097a 0x18dc18786a29633 0x1b5437d8bc38c66) (w 0x18fc58c866b0e32 0x14fc22a86751346 0x267a58cc6470e86 0x1f544d28b1907b6))) (q (q (w 0x202c4068a870f86 0x1bdc1e68413100e 0x1d344d089a903b6 0x2c661cb83270e86) (w 0xd8263ac4450c3d 0x261c49785b7021e 0x317420983b303b6 0x3222646c3970e9a)) (q (w 0x1dc45bf4c8f8c9a 0xdfc08f8a2b1923 0x1e743e1829d04d6 0xc9c3a68c8d1016) (w 0x2dea649c98b072e 0x18f43a18c93079a 0x262c29f86eb18e2 0x20446464b7b87b2)))) (q (q (q (w 0x1bdc1e686dd0b56 0x1d344c3898f130a 0x11ec04348118e86 0x187a043c0fd033e) (w 0x1c2c5af8c9388b2 0x464385c0d10db6 0x27404881bb010e 0xdfc186804b0806)) (q (w 0x36c5bf811f06fa 0xd84124825904ba 0x190c37585f706be 0x72043c7430e9e) (w 0x92412e8a030e16 0x17dc1af8361010e 0x1e743a686430dd6 0x20441cb8c8d1016))) (q (q (w 0x10b412e8b52810f 0x23c414286db01aa 0xf341be837b148a 0x17dc32180870792) (w 0x2a62043c8110e86 0xa74135870b9716 0x23745108b5f8c7e 0xdfc4228638992b)) (q (w 0x1a3431f829d04d6 0x1b741ed87271452 0x2d7c51a48458dee 0x3254267884511e2) (w 0x202c4208a870f86 0x14b41cb8c8d100e 0x1d0c3a686470dd6 0x3242422c3271022))))))))) (q (q (q (q (q (q (q (q (w 0x18fc14e87c70f42 0x28bc51a811f04d6 0xf241e6837d06f6 0x1d0c3a68087108a) (w 0xc9c5bd8811072e 0x17dc3218620810f 0x2d7e37b83da908b 0x2dec4088c71010d)) (q (w 0x2d7c51c4087864e 0x201c5438a2b1446 0xc9c3a1874d191a 0x20441e68a389023) (w 0xc3414548118e86 0x2042646c37d06fe 0x17b458c8b7b010e 0x39c2ba84f2810f))) (q (q (w 0x3f444048118a6a 0xd7c1b080331633 0x6ec4088921033e 0xdfc1868403050a) (w 0x20c4395811f06fa 0x1d3c45388ad14aa 0x1b7426785350e86 0x2dee6348c350b56)) (q (w 0xd8401b80cd1101 0xdf41bd828506be 0x27345bd83db0792 0x30d4634874f07b2) (w 0x5042e2852296f7 0x1bdc5bd89d28283 0x21c4c98c691556 0x21e3a780010bda)))) (q (q (q (w 0xc345bdc2110515 0x26f2648c37d06fe 0x3f46134c9587b2 0x92412c825d135e) (w 0x1d3c4d5835f06c2 0x325e4208798935f 0x133c29a8b7f0a26 0x104c52c829c9933)) (q (w 0xdfc1e4826b14b3 0x36c64c811f06fa 0xe5c1af8361043e 0x29544084c9b83b6) (w 0xc9c31f8c9a993b 0x326c4d789ba9937 0x32544db8bfd0dba 0x26ac4bb89b91382))) (q (q (w 0x42f680871322 0x21e3a1874d0e9e 0x6c00880191111 0xec44ac49af9336) (w 0x1bec37e89af0d0a 0x24ba64ac71b0e2e 0xecc62e81db0b6e 0x30fa2dbc3970826)) (q (w 0x1bec38d8c410d0a 0x30fe4c087170dfa 0x31760ed81d1125d 0xf34193854d0b6d) (w 0x5122dbc717148a 0xdfc0df8c9b819a 0xa741358c9f86f6 0xdc2db880b0f86))))) (q (q (q (q (w 0x1b9c1b0821f0c7a 0xe5c193835f0dd2 0x16dc61f8c6e8b6f 0x30fe32e86a08b6f) (w 0x191c51183db1455 0x328e11786149943 0xf6a63ec98118f9 0x1af2652c6f7079a)) (q (w 0x19e463e4ca78ce2 0x2dd42db4ca98cfe 0x20822dbc5ed192a 0x2dd437388cb037a) (w 0x16de2db899112ee 0x264c410cc391849 0x2d540cf48cb92ea 0x5c108811906fe))) (q (q (w 0xdc34482630952 0xd8437d86fd0c3a 0x1b9c38d871706be 0x232c612cc3916ab) (w 0x191c4c545b78b6e 0x16dc61cc6e71197 0x314a043c0870002 0x1bec37e861f087a)) (q (w 0x26cc34087190daa 0xe545c18bcc8b6f 0x47c10289bc9707 0x1f8c13587a116fe) (w 0x18fc1ca835d0f8a 0x314e07683270466 0x32561ea83d70ec9 0x1ca45bf85af0269)))) (q (q (q (w 0x201c4058a870f3a 0x1d843cb8c950826 0x1b2c1a38349138a 0x15402b8c530d8a) (w 0xc9c07683951706 0x76c4d889ad1192 0x26ea3b0c50f0a6a 0x1d8658487610b6e)) (q (w 0x1d84629c6471379 0x1f6c4208c228ec3 0x308e40f89c506ba 0x1a4c4038a870d7d) (w 0x308c64a87650826 0x8cc5c1805500ae 0x1b740ed8327072a 0x26ec32685b69847))) (q (q (w 0x326426781291846 0x1d845fe89b70dba 0x26e44e085351612 0xebc46489ad1362) (w 0x1d0c3a680ed072a 0x10f4123889e8b6f 0x1bf430f86210076 0x272438c86d50df6)) (q (w 0x321c3b0c6810e9e 0x1a34319489f8e9e 0x11544e94c23889e 0x32ae29f846b190f) (w 0xf842f9856f1535 0x2d7c44884f307be 0x32ac4e684cf0dba 0x2de402784310866)))))) (q (q (q (q (q (w 0x1dbc4388c63179a 0x1f8454387a10bde 0x18fc1ae87db0fc6 0xe5444f89d10466) (w 0x271c4e188cd01da 0x1bdc61a85350e9e 0x1d3c63f834518d2 0x4942fa875e913f)) (q (w 0x2d7c289889107c2 0x273426786dd0b56 0x21c45bc84351912 0x1f844208a870bde) (w 0x18fc1ae87db0fc6 0xe543b089d10466 0x271c4e188cd01da 0x31a437b8c350a6a))) (q (q (w 0x25741948319068a 0x1d863a7889f063e 0x1d820a0c1410a4d 0x1d3c2db89ab18fe) (w 0x16dc1d78c508b6f 0x10401f815e8ec3 0x30061158c00913f 0x2042625c0111895)) (q (w 0x2b746194c51899e 0x12dc31d8a08995b 0x1f143518bef04d6 0x107418a83310672) (w 0x26bc2458233083e 0x1be437e83451916 0x6f433e86850daa 0x193438d8c330e2e)))) (q (q (q (w 0x3b41ca8cad0c7a 0x272463d4c8b8b6e 0x32b608f838298f7 0x67a657c5b718d9) (w 0x12a41f981a31722 0xf04344841d123e 0x26ac4ad86fb0dfa 0x2c9c1a2871b0e2e)) (q (w 0xf246504b2786ba 0x1ba420e854d0a7e 0x2e4638b86f1148a 0x31465158c511445) (w 0x1b9c5438b9118fd 0x32bc6008b270fb6 0x3b42db87611916 0x2ea22dbc5ed072a))) (q (q (w 0x107c20e85ed87e6 0x2c9e0e5815c8ec3 0x17bc1ae86d116b9 0x185c43a88730fca) (w 0x42db80869723 0x16de1ec8a18810f 0x2a1c6528c8b9426 0xf341938413100e)) (q (w 0x285450e839703b6 0x1d3c3a687431396 0x300e60184369943 0x24246508c4516a9) (w 0xebc4e54b55936a 0x444524ca18e9e 0x260c6508c60914b 0x21c4da899d16aa))))) (q (q (q (q (w 0x19e438c40878002 0x2441a04b558df6 0x9ac31a4c618136 0x328630a829d0be2) (w 0x32be21e86450c3d 0x1ca2658c2f904e9 0x19b435b4cb387c2 0x175435f4cb58d1e)) (q (w 0x15bc2794cb78d76 0x17cc30a4cb989a2 0x1abc35f4cbb8cda 0x9d265fc5e1197b) (w 0x20ac2fa86930f72 0x32ec30a86b70866 0x21c43ea8cb916f2 0x1f143f187e10bde))) (q (q (w 0x3306119863f06ba 0xf7c2b986591535 0x13cc3d7872507c2 0x133c36e8b5f0b56) (w 0x289232cccb90dee 0x318c3d7c659191e 0x1f9454387a10bde 0x27c447587db0fc6)) (q (w 0xd1407683951416 0x4408d4cc38a6a 0x68c0cf80cf02fe 0x46a0bfc2df1752) (w 0xb7e16680cf001e 0x1ec17181a3033e 0x5fc20c83f117de 0x87c49a86830cf6)))) (q (q (q (w 0xed41ae83b712e2 0x19ac6608a331986 0x23b45068a0b13e2 0x26341a280ed072a) (w 0x244c29a89a7137e 0xf1c51b417f9436 0x33165128cc18a7e 0x1e842f78c630cb2)) (q (w 0x1f6c3f187e5150e 0x27c4475823306ba 0xd1407683951416 0x331e3a98a2d0a6a) (w 0xd7410f8845146d 0x5fc6638a331986 0x244c50d80ed072a 0x28b44df898d068a))) (q (q (w 0x47c5e9417f8ea6 0x6940e5845502ba 0x20bc29f8769146e 0x2de465d8a250866) (w 0x17bc43886591972 0x1f843f28a870f42 0x18fc1ae87db0fc6 0x282c4f888eb0466)) (q (w 0xd140768395141a 0x196651685350e3a 0x1f9454385ef0f5d 0x27c447587db0fc6) (w 0x14d41a280ed1416 0x67c33d82de8f5f 0x1ec17582e30346 0x106449a83f117de))))))) (q (q (q (q (q (q (w 0x1ebc1ae83b7043e 0xca44b886591466 0x5fc18a831f0632 0x23b45068753145a) (w 0x286c0768395134e 0x26fc4c683451226 0xb7e1d789d482ff 0x5fe4c689bf02fe)) (q (w 0x5fc51d874905bd 0x25c20bfc98d137e 0x23b450683b50ec2 0x26fc4c6817f05be) (w 0xf64512417f934e 0x1bdc1ed8cc48cb3 0x1ebc08f8b888f5f 0x1b744208a870e56))) (q (q (w 0x3f444947af8b56 0x330e3238a369713 0xd8410880371711 0x204449a8cc786be) (w 0x1c2c26787af106a 0x14d44768cc1144a 0x1c2e4898753145a 0x1ebe12b82451711)) (q (w 0xd7c1b08971126a 0xf1a5c4c3b10766 0x332e51b8cc98a9a 0x1c2c666cb8913a9) (w 0x28ec3a48ccc8e17 0x330c373470b8e16 0xa2c00b8144999b 0x286c3858ccc999f)))) (q (q (q (w 0x21c4d389bf02fe 0x17b449c40018002 0x22ec1da841d083e 0x2502043c74f128e) (w 0x2132043c087075e 0x440bfc01b0032 0xdc07e884c8bdb 0x245c1af83610422)) (q (w 0x177408f857506fe 0x22b441888650a26 0x133c65285ab0dba 0x3336338882a8e17) (w 0x252c668c3d912a1 0x3f4576884c99a7 0xd8449c8917006e 0xec41d98cd586be))) (q (q (w 0x14d43858cd299af 0x25044a6895503b6 0x24fc3a7874d0e86 0x334e66b893a8e17) (w 0x23d43858c25010e 0x24fc043893b1292 0x4ac2d58c98810f 0x95c1b3470b8dbe)) (q (w 0x18d266cc10f184b 0xebc6694cdb8d1a 0x5fa669c74f1282 0xed449c8c410d0a) (w 0x1c6c38b86fb0dfa 0x2084669893b128e 0x24fc0438cd31282 0x5fe4a385ec810f))))) (q (q (q (q (w 0x5fc34283b11271 0x1c6c38b86fb0dfa 0x24fc4a9808719a6 0x10cc40b40018002) (w 0x1d6a043ccbb0c36 0x1a4c39345ed886a 0x310637b83df1043 0x1af435b84bf080d)) (q (w 0x1bdc2d78cb2880f 0xca426187849967 0x12c4392478580ae 0x124421c4cd38966) (w 0x1d6c26984f309ea 0x33763c08783102a 0x133c26988030269 0x15bc2d4855a9007))) (q (q (w 0x7643c2455b89a2 0x337e2d581348f0b 0x3386268855709e5 0x28d4671c6810e31) (w 0x191433a4ce592e6 0x109421084f48ceb 0x1d8c429857899cf 0x13cc24884f499d3)) (q (w 0x12fc2b985da8923 0x15401482a099d7 0x12b425885e099db 0x1ffe00487fe99df) (w 0x1af417c86110539 0x1ada678c3190d76 0xbdc17d829d0c22 0x10bc36d4cf38632)))) (q (q (q (w 0x123427c4cf5885a 0x12cc35d4cf7891e 0xfc0b04cf9895a 0x15bc2ee4cfb8082) (w 0x25ac12c8a2899fb 0x1e0c348882a99ff 0x222a680c75b0eba 0x33a2681c0fd021e)) (q (w 0x33a667084f30922 0x1af420384c30f05 0x15c0eb8162880f 0x341e11286149a0b) (w 0x34261f283e30f05 0x342e18f832712b9 0x3436342867d18f9 0x2572687c11f06f9))) (q (q (w 0x73c0b14c339866 0x1bf463d41cf80ae 0x27ec4524d118df6 0x344e2d28728914b) (w 0x6c00880191125 0xbe42624d15941a 0x13d2262c6b70d7a 0x20bc3b384d301be)) (q (w 0x345e338866d0c22 0x32ec0438671102d 0x1a4634886b6810f 0xa7a68cc275053d) (w 0xf268dc2a10412 0x8d41504d1d8102 0x17ec2174d1f80aa 0xdbc61b83708bf7)))))) (q (q (q (q (q (w 0x884137829c986f 0x8b602a822c8443 0xdea690c2210eba 0x339c54d4d238422) (w 0x17d46834d25913e 0x12b425986b49a0f 0x33b667684389a4f 0x34a6212842109e1)) (q (w 0x24bc07e810f0039 0x10d411a8b789a57 0x11425bcc86d14aa 0x20ac40f8a9b0b6a) (w 0x34244108a9a88a3 0x17d43ae4d2d902e 0xc643484d2f9056 0x2d5e1a58b568d23))) (q (q (w 0x1eb234bc6970d75 0x1eb21a9c35309a6 0x225a698c3510bea 0x1772699c10f01fa) (w 0x328a0d3c1a7035a 0x134c27a41ad8be6 0x24cc07e88769a6b 0x34e622a8a1e9a6f)) (q (w 0xd8401b82451631 0x1d243734d3b86be 0x2d7c53c8bae9a7b 0x2fca53cc3dd0696) (w 0xe5c4c94d3f8a62 0x3f41b24d41871e 0x35163a38b6a9a87 0x2ba255fc531157d)))) (q (q (q (w 0x22226a3c13f09be 0x34da6a4c91d021e 0x21226a5c933021e 0x288a6a6c9190ab2) (w 0x35326a7ca2b176a 0x354612c825d0492 0x2daa546ca8d0d75 0x20c43f74d538ea6)) (q (w 0x18cc18782889aab 0x308c3924d578c6e 0x1b744208a870a22 0x1b742d587249847) (w 0x356e3ce88609ab3 0x188c6aec6d90a11 0xd3c3ad4d5f8882 0x4943af4d61869a))) (q (q (w 0x19bc0d64d638252 0xdf41438b42835b 0x1c9a337cbef06f6 0x38c0b14b438d96) (w 0x6cc0a140e380aa 0x5745f085dc9acb 0x2e425f0c7a110ca 0x2c041ae4b918466)) (q (w 0x2e4436786cd1603 0x26325c8c3950466 0xf4c1b84d67877a 0x356c2f04d698686) (w 0x35b610b82ca9ad7 0x35565d78d551131 0x224a6b7c1810751 0x2c026b8cd6f1832))))) (q (q (q (q (w 0xd72580c023004a 0xa45ae4d738472 0x1e6c5278a5506ba 0x35d60748b0102c6) (w 0x1cea6b6c3071ad9 0x29b26bbc30d061e 0x29741b74d798a72 0x34ee69d895c9af7)) (q (w 0x2e265c483af1319 0x4726bec7d51019 0x4760ba817303d2 0x121a6bfc5f71aad) (w 0x1ba26c0c24704b6 0x151c3744d838e86 0x361e2a3850c9b0b 0x29ae1508a6b02c1))) (q (q (w 0x2e8a6c4c7430dcd 0x74c0ae4ba38882 0x363637c86da9b17 0x363e2898c9702b9) (w 0x2e6a6c8cd7d0d6d 0x3b45c84d938e9a 0x36563a68a629723 0x2eea6cbc8310fc5)) (q (w 0x23f26ccc0ed1616 0x36764da8d9b8a96 0x367e1b987e702bd 0x18523ffc7ff0785) (w 0x1d3c5ba4da18d52 0x369637d87149b47 0x369e076836112ed 0x36a60f7833b083d)))) (q (q (q (w 0x2bd21fac3f50d41 0x314c56e4dab8aa6 0x36be2a38af49b5b 0x1b9a542c1db1509) (w 0x14fc5f04db198a6 0x36d652a84f29b67 0x2e720dec1bd12b5 0x160c38b495b8a8e)) (q (w 0x19cc35b4db78dfa 0x10e43b3881a9b73 0x104c52f88d49037 0x36f632486e69b77) (w 0x355a6dfc6510dcd 0x1b241ed4dc18422 0x1b3430c4dc38a26 0x2ebc36885128c33))) (q (q (w 0x31226e2c12b0a66 0x110c2824c498986 0x37262c185069b8f 0x14b4629cc530dd5) (w 0x37362fe86da9b97 0xd826e7c6711535 0x1fe41e24dd1820a 0x1bd454d4dd38f06)) (q (w 0x375e26b85049bab 0x104a666c66d1999 0x21126ecc3d50636 0x1d0c62f4ddb849e) (w 0x37766d88c531b26 0x377e15782811379 0x154c47e8d0f02c1 0x264449f8ddf009e)))))))) (q (q (q (q (q (q (q (w 0xf241e98315064e 0x217454386bf0d76 0x21a443187d50ee6 0x2cc41b74ddf8bc2) (w 0xa044c886df07a6 0x133c2884de184d6 0x26dc4da86dd1bc7 0x113c6f2c53f0a8e)) (q (w 0x8cc4dd4de78c72 0x19ac1af884512ee 0xc9c14e86bd043e 0x379c1358de1127e) (w 0x1f546ef868d137a 0x29744208a870f92 0x178442e886910c6 0x325434986be9bbf))) (q (q (w 0x3786412881f0ed2 0x114a6eac6f31ba9 0x379439581291bc2 0x23244d88841150e) (w 0x26d42a988fd0986 0x14fc4db86dd0a8e 0x114c094878a9bcf 0x23244d88de50e56)) (q (w 0x151c4da855311fa 0x1e2e29f89b70dba 0x114c379868f18d5 0x378636e8de11536) (w 0x37841eb8cbd0825 0x15bc3c58a711152 0x201c42e8dd90bba 0x26dc4da84cf1bce)))) (q (q (q (w 0x130c25f853f0a8e 0x23244d689b11bbe 0xc6c54686be8f17 0x23f2546c3d50d26) (w 0x37743c581db0aa6 0x26ac3a189c11372 0x1b8c6e58d931b5a 0x1ae23c5cdb118a6)) (q (w 0x376a65ec4131afa 0x130c3b24ddb8d02 0x219440f8dd90bc2 0x22bc456845314ae) (w 0x1bcc3478d5918d6 0x31242f04c6b8dba 0x210452b885d1bb2 0x207c2298de51096))) (q (q (w 0x26b44d88c6b1056 0x154c47e81db1192 0x26d429f89b7099e 0x26e429f8bfd0a8e) (w 0x26ac6d887431382 0x314c6e58d931b5a 0x26d40ed8cfc9193 0x21742a9854711fa)) (q (w 0x26424d6c5a91bce 0x47c1e483d306fa 0x2104543851307b6 0x135436e85a90dea) (w 0x76c2b78d9c89ab 0x187a4d8c5e10bb6 0x14fc4db4bfd8862 0x26b44d8885d09aa))))) (q (q (q (q (w 0x1d0c4e089b90b52 0x372c6c98dad1356 0x23f226acdb118a6 0x124406d85531b4e) (w 0x372c29f89b7099e 0x26b642f8a5518a6 0x314c4d685471369 0x26d40ed8d9a935b)) (q (w 0x26ac4d68ceb0bc2 0x12fc6298dcb1b5a 0x1d0c62f8d931372 0x26b66d88c531b26) (w 0x295c35f86ad0825 0x26c642e8869150e 0x1acc6f388070825 0x16bc0e689b10bc2))) (q (q (w 0x13544d688c907ae 0x26e46e58c530f16 0x27046d689ab1b26 0x264226acdb10e86) (w 0xe5c1c6893f14ee 0x6fc201478b9366 0xabc1bd837f0606 0x24fc4c8845f0502)) (q (w 0x23f41cb838d0f16 0x26ac32386eb0aa6 0x13546d887431b5a 0x1e2e29f845689ab) (w 0xf2408f8a750d7d 0x1772464c37b06fe 0x13544de48fd9522 0x2f4c0e18c1289ab)))) (q (q (q (w 0x22a46e149ad8a52 0x26de3f787eb1062 0x101c62484970bb5 0x1a4c34786f51536) (w 0x1afc1ed81cd03ba 0x218444388a90826 0x165c5e544979016 0x3124379872694eb)) (q (w 0x175435d4a918d5e 0x704066814297a7 0x2352629c5270a46 0x1b543104a9d953a) (w 0xa141c14c5f8e32 0x33ae3a486e898d7 0x26fa6ccc38f1b31 0x32c09844d589aa))) (q (q (w 0x366e29f8ac28263 0x18e26cecdb510bd 0x1a3c54d4da78c92 0x8cc14e4dad8d26) (w 0x30bc0b14db18c7e 0x370e08f837e9b6b 0x372e2d685a71535 0x2d9a6eec6430dd5)) (q (w 0x41c2864b678e8e 0x37c075875a9bbf 0x37963a386ec9bc3 0xa7e14f8aa306e9) (w 0x171254bc113152d 0x7042838de78aba 0x14e46bc8a8f18a6 0x2a942ee4de989ae)))))) (q (q (q (q (q (w 0x15346f24aa58e52 0x314c2f285069bcb 0x37ae22a87308bcb 0x137c0a181bf0e79) (w 0x16ec29185290dae 0x10c4027846a9bdb 0x37c6149815e9bdf 0x37ce138826f0ebd)) (q (w 0x58435e87d50f3d 0x1bb26fac1d90652 0x1d1c37446ed8ea6 0x1c046de86a09bef) (w 0x10745a2873d0e7e 0xcec1998749160e 0x19442a686ec8e03 0x135c29c8506960f))) (q (q (w 0x37e632882b0968b 0x17826fdc02514cd 0x1ce26fec0ad0152 0xfd62ae856107ea) (w 0x37fe05580ad0d79 0x38060f781e10141 0x5ca701c2290eb9 0x2a3a702c1770366)) (q (w 0x34ba29dc13b0a76 0x16a42ee4d2f8be6 0x134427a45718ae2 0x184a703c6111a2e) (w 0xd72704c4f50d9a 0x382e119834901ba 0x33d26f8cdf106e5 0x383600c80110916)))) (q (q (q (w 0x383e27080cf0ad5 0xd7a708c01b1c19 0x161c08c4e138492 0x5c37e87170b06) (w 0xc3410e4e15801e 0x1c2468a4e178612 0x344c2b54e198dfe 0x18e22b5c4cd0d92)) (q (w 0x6c43c84e1b88aa 0x387632486ea8f23 0xeb406b803b0859 0x199436d88450c3e) (w 0x18cc14287070cba 0x17dc32186371786 0x24a64948c4a9c3f 0x2a625c5c2811715))) (q (q (w 0xdfc02486491582 0x29da710c2811897 0x388428e8da70e66 0x2fc41bf837b1716) (w 0x19243758dbd0502 0xc4402f80a094ef 0xdfc1bd8cf5037e 0x369c31b86d50bfe)) (q (w 0x11c140864917e2 0x369c28e837e9717 0x1ccc3514e218502 0x1a8a711c5fd06f6) (w 0xdfc06a8e231682 0x3561bd83110e66 0x36f25a0c3bd13a9 0x3072711c28101aa))))) (q (q (q (q (w 0xab415782670606 0x369c31a845f0bee 0xdfc1bd81bf1c46 0x2fc40068013002e) (w 0x29dc32486eb0502 0x2fa42a98a98983b 0x312a5f4c2810c92 0x307614083d9183a)) (q (w 0x3400b833704cd 0x117c54c82ad055e 0x99e026837f0a3a 0xab615480bd0559) (w 0x1476006801704c9 0x18dc31a88951925 0xbc2264c4b8bee 0xe441c389929927))) (q (q (w 0x25041c2893c9c47 0xe5447f4e259c46 0xe4c47a4e278722 0x5d2713ce271282) (w 0xdfa714c1710056 0x117431d4e2b850a 0x6e40a2445d8c6a 0x3124357865a8373)) (q (w 0x1abe2968ac28cb7 0x1192716ca3d12e9 0x11e425a84b71926 0x25e41c488fe9927) (w 0x2434297890a9c5f 0x14c450f4e319212 0x14cc5094e338a6a 0x38c67188e33142a)))) (q (q (q (w 0x23fc71ac5311399 0x14b471886ed1396 0xd2c1ee83768ddb 0x1db62ba876c86ef) (w 0x264a716c3931c59 0x2722716ce2d1c5e 0x261271bc9810726 0x274a71cc9cd0726)) (q (w 0x263a71dc98b0726 0x366c4854ba5974a 0x38fe34086249c7b 0x1ca26cecd9d0bb9) (w 0x34243c18e418b5e 0x156449a4e438dbe 0x94452a88931022 0x22644c688430482))) (q (q (w 0x269c26785ab0712 0x28ec5128a1b145a 0x94458c83609c8b 0x272a58cce2d0482) (w 0x21043954e478726 0x11c02582ae9c93 0xd8407e89209c97 0x393e18482ca9c9b)) (q (w 0x30d45164e518cce 0x2c643b68920986b 0x31a44c985ab0dba 0x39123b6c4cf0e9e) (w 0x273258cc9d50e92 0x30d458c874f0eda 0x1d3c50d476d89ca 0x261261ac9cb1633))))))) (q (q (q (q (q (q (w 0x366c71c4e459b36 0x1ac5f7837a9ca7 0x28dc1408e55855e 0x1944725874f141a) (w 0x18e406a8b8a9caf 0x1bac14082af08be 0x395c4e980d58ca2 0x1d3c51b4b8b8726)) (q (w 0x25c43a189729caf 0x396e251844c9cb3 0x2954395814f1a7d 0x177442e885f1082) (w 0x39766cd899e829f 0x3f408782791125 0x15d40a7427991da 0x39862b687169cbf))) (q (q (w 0xd7c1b082411a91 0xd9a731c91d0ab2 0x1bfc1d44e6584a2 0xe3472f8e629ccf) (w 0x1b742d581db0a62 0x1b742988e5e9cd3 0x3f44984e5f8b56 0x307469b4e6b90b6)) (q (w 0xd8412082511cbe 0x76c7348d3786be 0x3f41df89369cbf 0x944125884f12e6) (w 0x39a61af83610482 0xefc4b54e5f9cbe 0x9041258d2b1cdb 0x2b0c2a6835f06c2)))) (q (q (q (w 0x9046a64e5f9cbe 0x29341b0835f006e 0x39c652689709cdf 0x9e4739c3bf1269) (w 0x1b9c3a18d9b06c2 0x1d0c4d38e710ca2 0xe343288e5f0dce 0x15641df892c84f3)) (q (w 0x904125887912d2 0x9e41b0835f006e 0xc2c3a042799b36 0x267453b8a189cbf) (w 0x9e61c6827915ca 0xd7a53bcadd134d 0x1bb461a854d0eda 0x194457286e71586))) (q (q (w 0x3992376c2791b36 0x29344b5476d821e 0x1db4563801c986b 0x36244ea4e658ab2) (w 0x2b7451d4e7193ae 0x395a73bcd3d1ceb 0x194437686e7183a 0x74c72688809cf3)) (q (w 0xd7c69b824104a2 0x39e44e689cb139e 0x153457282791b36 0x1bb632886ed0dd6) (w 0x31a47388d3d1475 0x194413c86e70dda 0x1b9c3a1891284f3 0x34de13c86ed8ca2))))) (q (q (q (q (w 0x36760ea85751b39 0x242471888ff099e 0x340c4798ae515ba 0x16ac1b080db158e) (w 0x24544898ab1121a 0x9e448586511a6e 0x127c26542799b36 0x28f456f8e2e9563)) (q (w 0x1ae256fc279147b 0x312c1bd4d378cd6 0x1bac5b789110502 0x2b7e3288adf11f6) (w 0x28f613c8a3d11f5 0x282464c6dd1191 0xdfc1bd813d0606 0x1a345f4863904ce))) (q (q (w 0x38c42d584cf1192 0x1b9c37580d51216 0x241c45986511b36 0xa0457289090b96) (w 0x245456f8a3d1222 0x2432376c2790dda 0x1bb632886ed161a 0xe4c4e78add1459)) (q (w 0x9e43288b0f130e 0x392c72a4a3d8dda 0x312e723898295bf 0x2632069c0d30371) (w 0x6e63288add1716 0xa043288add146d 0x13545c5c3e906f6 0x391e5728a1a9c5f)))) (q (q (q (w 0xcd44c683b512e1 0x38bc0dc865115ba 0x6e66df86ed04f2 0x2322717c0d51c75) (w 0x274c1408be90d1a 0x1bac71c85ab099e 0x312c29a86511b36 0xdfa725c39315ca)) (q (w 0x4f44e98e4d8502 0xcbc19b80a11c96 0x233c71b83b512ba 0x232209ece2f0726) (w 0x38ec14085f719b6 0x38e426785ab0a6a 0x18e413380a099b7 0xdec34683fb07f2))) (q (q (w 0x336c4e982811192 0x16ac267813d09aa 0x233c6cd86eb1c72 0x14d471b86510726) (w 0x36fc0dc8ae51896 0x4f613c86ed147a 0x2b4406980cd0339 0x1a345f4837b06fe)) (q (w 0x38ec28782811192 0x53c2b685751236 0x76c4618e2f1c6e 0x133c2d586dd12f2) (w 0x312c29a86510dd6 0x1bb451e8ae50372 0x394c09e82791b7e 0x4f637682790372)))))) (q (q (q (q (w 0x38b43288add1319 0x53e3768279027a 0x53c1c4865114ed 0x1bb413c813d1c5a) (w 0xdf406983a8827b 0x6e61658a50829f 0x2752133c2791319 0x99c1c98dbf0e92)) (q (w 0x99e09e8a3b0dda 0x2b7437387431749 0x9e4376813d04ce 0x934158413d8ca2) (w 0xcfa133c33700be 0xdfa13cc2a9055a 0x1c5219fc0490096 0x1bb618886a10cba))) (q (q (w 0x232637c873d0e72 0x6fe1bf81bf06f5 0x16ac1ed86c90a21 0x29de0c081a0947b) (w 0x14aa5f4ce210dd5 0x24f266dc4df027e 0x24ea710c389072a 0x38867108975071e)) (q (w 0x106c20e83331c01 0x388609e8e209c5b 0x254a717c1490279 0x38de4a8864715ba) (w 0x38e60a48e27072a 0xe5c61ccaab1871 0x38e67178e391276 0x38ee13480d306f9)))) (q (q (q (w 0x141c01c80cd085d 0xfe41bd4e4b8a0a 0x304c050427d84fa 0xcfc54c4c1397de) (w 0xfa437f8e3a9533 0x381e1148e069c77 0x2b7a729c6790e29 0x304a56fc2810c96)) (q (w 0x2b7e56f833b0666 0xeaa609c3e906f5 0x3424488bf1c9e 0x35520c2c185002e) (w 0x15942e248bf8b56 0x6440c345658386 0xb641d480c70956 0x3401d802d05aa))) (q (q (w 0x1db4427407980f2 0x104a16ac559158e 0x1e7418a8d559016 0x1ac0ed8b7f055e) (w 0x28408f89d70792 0x6fc1bf8c1306f6 0x1ae13e88f11422 0x1ac727c2811471)) (w 0x19440a4813d01da 0xd7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257819062239384),(4,14942159955973048942596),(8,1053962173398220933),(12,1053962173398220947),(13,1053962173398220963),(14,1008895386771816544),(16,1140924421),(24,8707854109071897698437),(40,1126002723462176941),(44,1188963496839159812),(45,1188972292932182020),(53,5152195084216808834278497737678873),(54,114362364010649),(55,756688309946753156),(60,2787889910604369205882404728529762579614146693),(67,7971868418978875625020946746196004),(70,14942214005766452543494),(89,128451320029296518781566984),(105,117658147291287),(106,1157552110109589673),(113,693273020434064477219677478917),(122,1703885825068828578298268649308164),(142,4381525415372725074774249677324420),(152,10256632915856673923093),(153,10256777031044749778962),(154,10256777044239291965458),(156,510089633756279616533794332806),(158,11342643257),(160,628941247846624910751009652919),(161,819742003801809042),(162,963857191877664914),(163,963870386419851410),(167,9224335911641188589720),(191,1053962173263708200),(194,9224358427989051072646),(211,12986944727638819987479),(214,13134563722822712401961),(215,285879952189649324631164436841216453757681493283774470),(220,619040749883653766340439982237),(222,9445872497403776942124),(223,12282282143),(231,693273020434064475570141560849),(241,8301962670360853979270),(251,9445746397715199369361),(252,1013416029299327112),(253,8301962680807086891142),(255,1008911880453062808),(258,127008022773910),(263,124825206662251983023669283),(272,732891937394538163725098360867),(278,732891937394506636878170759173),(298,8707908163813707686021),(304,1026919682631073957),(307,1044930232648343685),(308,1126006022265561242),(313,1324083581899038754),(314,1324087980348203042),(315,6494042136800291741832),(316,70124781871093701105991844),(318,102816619552937),(319,9408884439714182324393),(324,819750800968704162),(325,1035923583082487970),(326,1035927981531652258),(335,19608222461947780761275046981909266440),(339,15975132598552018321428),(342,1044928033423917201),(348,15768827496442123310264593983873584913044992463107832351424518),(362,1144013822497103998),(367,138551350485045),(382,128452426897000134244384806),(389,131403183644834),(415,1499271),(425,126035018231857714397929491),(443,93696437024585678579875862),(444,12752183431),(483,1892568),(492,1892567),(493,14093884496543493054526),(499,1582186424452580546205703156662278),(501,7600927858112328761478),(502,869297543829512349),(506,633902378359541138984489672897),(515,4103509997918718048664726944687801635594027014),(532,887298196832829572),(533,109412279795844),(534,950348591616016516),(535,1022406185653944452),(539,1459212463857246212),(540,1459221259950268420),(550,1026937276964839556),(552,172881056593832654705548042119690953293830),(553,2670663),(555,126458200121478),(558,1071983720075567270),(568,11437661439066603192375),(571,262473514794756239832709087236),(573,923326993851793540),(578,986377388634980484),(579,1058434982672908420),(581,128657491853447),(584,12544182333624451440660),(587,314292913920654473074605373602376503587357789203595270),(588,128452353245149422426816524),(589,70126110225840184721735812),(610,500913590795172821426545744416868720050182),(613,123159329734800),(618,1523770),(625,981902380739747986),(629,107598235323379625314517013),(654,1026919682362613907),(669,968391031162069145),(679,3285291),(684,12147990675),(685,124826276897697671475273754),(688,1153061707172241598),(690,1144037465621422271),(693,7748499505113581238418358468763710),(696,106390158035981287140098077),(719,1135030266232471708),(721,1071984270167023814),(731,14430142548),(732,12913288357382577635358),(737,1008928926708973726),(738,1144037465621479582),(739,1144037465621446814),(740,1144036915530088606),(754,42706013458937791491478316401236033688),(757,14429650968),(758,973051399391511442648450875398),(759,3514709),(765,1031449119036588164),(769,1053968771944571042),(780,13134568224771864559652),(812,16913326166),(813,309054435377801703133631406930606695633339586823045126),(817,77380661294717442215755945),(823,69823067010598546839830662),(826,9371986446866886082728),(835,5111746640441433558170332390588549),(840,13577290085840837795881),(843,911234490275591566210523070510),(847,139654017663206),(848,131407344877742),(849,139654017663150),(850,139654017630382),(855,1384537),(863,1720444884026638398),(873,15790962431127678763058),(886,9445872513900009537727),(887,139103792013465),(896,9408767325229861380230),(901,2576106206328656323490112312909844),(917,103367511432038939215175702),(918,139653010940059),(920,636378257774015594384877731990),(933,17181114392),(939,14351864145614343290884),(940,121506639339669),(941,14499438098204019703812),(942,14647012050793696116740),(943,1582191371073917402547305542893572),(944,77378853383189980524052614),(945,14794766178158820032578),(946,14610172612439680614406),(947,15089733908562725355524),(948,15089787958356128956422),(949,1040453574143393942),(950,99517144998021),(951,3481897),(952,1482773),(953,3547417),(956,3252489),(957,3350793),(958,3219725),(959,3285261),(960,14351918195407746891782),(961,14462598659850004201478),(962,15827743286948316454924),(963,14794640053176776130566),(964,126034132481866612198375459),(965,126458401448070),(966,129661795582611912733114394),(967,126035018195834416413818922),(968,7600855791170697257094),(970,3252503),(974,3449113),(976,3514649),(977,1013430876733325508),(978,3219739),(979,127008760971375),(980,3416349),(981,3547421),(982,15385134061506068627506),(983,9297974259800998125717),(986,3186983),(988,3252519),(990,3350823),(993,3449129),(994,2109509264084285687177835008262164),(996,3547433),(997,3219755),(999,17181745368),(1001,3416365),(1002,3481969),(1003,1582186420220897410657437207363590),(1006,2531609),(1007,3449141),(1010,3547445),(1011,2547993),(1013,3449143),(1016,3547447),(1017,3383611),(1018,3416379),(1020,3219773),(1023,1338797507697086627684096847953924),(1024,3350845),(1025,1724210334306181784301373176725508),(1026,113810326306948),(1032,12544222866021097381913),(1033,3219781),(1035,14499618272979467206722),(1036,3252549),(1037,247610979993596671374374518788),(1039,3252551),(1040,14093884496544902135855),(1041,3318087),(1043,1040453574210543766),(1044,3252585),(1045,14610298737421724516418),(1046,104465886945443),(1047,15053020595190753755202),(1048,3514711),(1049,1153060606989418667),(1051,2793753),(1052,3449173),(1054,8707655931444088512657),(1056,3383639),(1058,129757876101284),(1060,774708206148550700),(1062,756693807639068712),(1063,1144003375592931454),(1069,1026909785281298532),(1074,3514721),(1075,729668911339962396),(1078,3416421),(1079,3449189),(1080,3481957),(1083,126454710026372),(1084,963859390498111574),(1085,810737003167514676),(1088,864780198695960640),(1092,819744202422255670),(1093,729666712316706840),(1096,15237560108916392214578),(1097,138549337931908),(1098,141303285129407),(1099,954852191243370580),(1100,12617996332616766644249),(1101,15101239489),(1102,574471886044236157014057746564),(1103,10330573028832560971783),(1104,65893984305373307922112576),(1105,3137845),(1106,1053962173800874068),(1115,65894279507321682803384404),(1119,2576106206328656309979313431003161),(1124,1153061709319815390),(1125,15637839924),(1128,93696104730989123407880230),(1130,93696104730989123407880214),(1132,8412471988114417819676),(1138,121510733242538),(1150,12581116359116990382112),(1153,510088727061874371515798126726),(1170,510089633756239082487679156358),(1172,1053962173263609884),(1186,510089633756252594936701231238),(1197,17181761749),(1200,62870636635070970534658181),(1214,140200484757674),(1227,140200283398314),(1238,628941247772833425907936321686),(1239,1053962173263822902),(1240,874024055004490868137346400288),(1243,6308143859172538758806029157777430),(1250,14647012061241271173124),(1261,8191345281055680061594),(1263,2548021),(1265,65894058146394448495747219),(1267,65894058146394448495747235),(1269,62266690297157462326059166),(1271,554626153516774707917492453380),(1273,37887541377321827859103476480848560132),(1275,1130524467246309524),(1310,7748727257969557943319300948934718),(1311,12986944725439058542621),(1312,56830784658964547859598668365763633174),(1313,6937351636592926365221033232228383),(1314,16980598910),(1315,103366736637259346346434585),(1316,52594619603403980974112900),(1317,1126002723462045853),(1318,12148121769),(1319,3416373),(1320,1126020315916615837),(1321,2150158270771006118228631549427716),(1322,3416405),(1323,3547457),(1324,2109531549725297279084583350206496),(1325,1026915284316102803),(1326,3383607),(1327,2629943),(1328,137454121869459),(1329,17181614233),(1330,7674638256168252833801),(1331,23575750763100529028571140),(1332,2793781),(1333,17281748935912820717339926705188552712),(1334,999917878962200774),(1335,137454121869525),(1336,3449175),(1337,3137879),(1338,1139548158973681773),(1339,8117409651884117090444),(1340,38386973832960382882734105),(1341,1139548160517644445),(1342,14295670931),(1343,106390158035981836896362528),(1344,100065961246871),(1345,139103389237435),(1346,96717644530288697490612249),(1347,3383679),(1348,106389051217824416216391709),(1349,1130533264211386532),(1350,4685941420765888389167),(1351,972895731307823254),(1352,34894767849224809768431743950386645346544374759430),(1353,11843246595068828188704),(1354,1153060609606721693),(1355,8302007727800892956829),(1356,963870936712544402),(1357,2150158270771006118235229424582662),(1358,19607897943394122334570776875350802452),(1359,115457101795695840444506167),(1360,17181630677),(1361,2548009),(1362,2576168112700238546999185020272672),(1363,140752992379096),(1364,141300197654580),(1365,141299324289076),(1366,954858789118541908),(1367,139103791751321),(1368,130307161989264),(1369,11400380605616900931616),(1370,1876184),(1371,1153060609606852781),(1372,12147957907),(1373,1062977070777532579),(1374,1044962122311327910),(1375,12544177830023884120084),(1376,1900697),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,7600927850414539522182),(1381,127557846032520),(1382,17181769943),(1383,7600882805620897611910),(1384,927846538478362758),(1385,16845856894),(1386,117659959255191),(1387,70125667260751747770007684),(1388,93696436772382450179784742),(1389,1044961022799683748),(1390,16980443329),(1391,69823399110544168339185798),(1392,14496890920),(1393,1900757),(1394,1745065),(1395,1062977070778040533),(1396,1040450275608510614),(1397,70126147155359328183124104),(1398,12148121763),(1399,9335097462319832539309),(1400,99517413482644),(1401,1062977070912282820),(1402,16980312257),(1403,15637741608),(1404,75565464626734343094665350),(1405,138550008356917),(1406,619032286222306828269533659270),(1407,140204712984792),(1408,1785062519713071088108513899126789),(1409,106115422937238),(1410,1044931881915932808),(1411,15101075625),(1412,102266124640309),(1413,765076263939606970228950638612),(1414,1900769),(1415,1843369),(1416,1022438076189417620),(1417,842273747377635478),(1418,140200283398294),(1419,62266210636771150550663302),(1420,141301472829524),(1421,9335025397028340605076),(1422,9335025397028340605081),(1423,1126002722790989978),(1424,7748355875957919997769961402007614),(1425,9408979025751650787518),(1426,9408767324131020636294),(1427,693275741697817784297118154772),(1428,138550947881005),(1429,140204713132252),(1430,11437553315291949621270),(1431,1076487866035806344),(1432,1720444882952634419),(1433,11806208975238510813193),(1434,1144051760346538171),(1435,13577290084191100739601),(1436,968379483067777063),(1437,14352044320389790793794),(1438,1076457628526428294),(1439,990910679573217485),(1440,138551350435869),(1441,14093884494345342009395),(1442,120960709206164),(1443,11437512781245968695303),(1444,127008962699430),(1445,118209782268057),(1446,9335110950025413558412),(1447,1040455769877504071),(1448,2629913),(1449,1044961022799282309),(1450,139103993372892),(1451,93696104717478324525719593),(1452,8707786537483153735837),(1453,1153060607593390253),(1454,102761941677051505598177305),(1455,14093884482798926413883),(1456,11363937474133482684436),(1457,118210252169369),(1458,3122224120148755144278218918196238449356472324),(1459,17114603673),(1460,129757741858980),(1461,17181745377),(1462,12282282047),(1463,17181745321),(1464,16980385945),(1465,2097305),(1466,2097367),(1467,140754535039062),(1468,1032473428561955796012945801221),(1469,1035923583082487973),(1470,15571017881),(1471,693275741587177865995402526740),(1472,7969961829224420925593),(1473,2048741263435771121737145893683208),(1474,2109531549725297279084583215955976),(1475,1157564759190519904),(1476,16911966267),(1477,106115422937257),(1478,129757741859012),(1479,139105067114701),(1480,257522056795314166893839196185),(1481,123314344747336099095494722),(1482,127006345191593),(1483,8707786535833684967581),(1484,16980386008),(1485,2097377),(1486,17181761752),(1487,14295670941),(1488,14295670937),(1489,125908847075538),(1490,9371810779537410039833),(1491,106389051208817216625811481),(1492,7600927850414807957638),(1493,1031448572636504228),(1494,127008021733399),(1495,93694961032856553415655449),(1496,89466672332408328712167432),(1497,17181712599),(1498,15101255873),(1499,6896781864114308599321605406228500),(1500,11363446581224343371796),(1501,93091014604861155041419284),(1502,1582191373794443236556237485244420),(1503,12544339963460102823956),(1504,89466672481053505231388713),(1505,9371999959316109738182),(1506,15495701921663319408672),(1507,9335025395928627650708),(1508,93696104703966975753502742),(1509,139104999932013),(1510,89464237146016167670128648),(1511,1144052858851360960),(1512,1144031965311123575),(1513,111225234156669794110537761),(1514,767558489956262898957153607727),(1515,8117346601489669456017),(1516,1044931881915957393),(1517,8338770589565932830883),(1518,6899875012220888047756),(1519,797232803100295327),(1520,583960435153454624953173952919534204821524),(1521,837765198806908986),(1522,103367511405016791560798230),(1523,17181745367),(1524,8781695141207319437481),(1525,1026913077574344741),(1526,1044953874766020677),(1527,7600927858112060326022),(1528,127558852665510),(1529,12544200349672563974164),(1530,8191327264458147045523),(1531,8707642418996274503813),(1532,1040453574210543826),(1533,6383294111765882896529),(1534,1062977070778040389),(1535,121510733267131),(1536,1026915276597567525),(1537,262470492258846274375257702404),(1538,1144019321196298385),(1539,8707908163811694452905),(1540,8412471985915394564120),(1541,1126029112211103917),(1542,129205368479917),(1543,115759001083088888255889478),(1544,995408229403304106),(1545,106115422937254),(1546,8670987623278172209315),(1547,129205368479914),(1548,1126004372998037667),(1549,115708966064848249896384116220079342927876),(1550,15503646889),(1551,7221300422609028972431230869209108),(1552,1071984270166999255),(1553,68626101373420936270873794360755544146),(1554,99517413359749),(1555,102266125385793),(1556,127008760520743),(1557,15637643292),(1558,3023145),(1559,10367507069172064059424),(1560,93998336303003415255498774),(1561,9445872497404179644460),(1562,1008905833675489324),(1563,3456776132010745021351053678364112711363723268),(1564,12080119860),(1565,14496301120),(1566,2878011856363014193158),(1567,131407546204334),(1568,1720444884563222575),(1569,119308286607400),(1570,9445872497405522714708),(1571,1008924525172277344),(1572,2150175605558518093897894350536710),(1573,7822284277342989131801),(1574,8634058124478226202668),(1575,130857387704486),(1576,102767181178441356223422489),(1577,65289927305006456155340949),(1578,140753059455191),(1579,8523368657784785109128),(1580,17181761751),(1581,1008897586063212630),(1582,1008892082800304153),(1583,9335115478367811109028),(1584,105564995911839),(1585,693275741697817789794676277265),(1586,17181933783),(1587,1022439175701061830),(1588,141304223744064),(1589,1040435979809480854),(1590,2097381),(1591,810742495289237556),(1592,1482789),(1593,123159865720918),(1594,1062977070778040453),(1595,21103644608692609047026881621257224198),(1596,106389051190801168849281056),(1597,1053962173263904832),(1598,1053962173263806516),(1599,15637938240),(1600,111229698818212720385261616),(1601,8117310574342186369157),(1602,12544200349672429223955),(1603,118210856222784),(1604,1900759),(1605,14227783764),(1606,1035928530884771990),(1607,1876183),(1608,1035928530884796566),(1609,8560316189677756997769),(1610,119688341966159519812812806),(1611,2810137),(1612,19608080564318087995829644182501376020),(1613,963857191877664917),(1614,15385021453372368330777),(1615,963870936712544405),(1616,3969935579210124275924335878846167041876238372),(1617,107598382910851810972770345),(1618,14093884482798926438459),(1619,13577272068142183063600),(1620,9335119980317432512564),(1621,8560257631886142144576),(1622,104465886920727),(1623,1062976521022226637),(1624,1324119316966465570),(1625,14093884494344469569567),(1626,13577375654233758277680),(1627,7748791630851305666718559866585121),(1628,12544222869320035377172),(1629,1603340298196131876),(1630,272379452591685075323450687520),(1631,7748752016769568874162902570246176),(1632,2064599),(1633,2064617),(1634,2064470),(1635,138550613172381),(1636,1892577),(1637,2064609),(1638,14610312254268725903426),(1639,569517102022847943322591494295),(1640,14429782056),(1641,1720444884832141391),(1642,815243894483910684),(1643,815243895893352488),(1644,99517413433477),(1645,999917328065290387),(1646,31058024950335131328802304425309513900166809174020),(1647,688333048816540419273290604562),(1648,12544213862120780636180),(1649,1139548160047939757),(1650,76776124724051111205175340),(1651,1531272257522393108),(1652,462801633230767017603034371854347733794836),(1653,17114529985),(1654,53839737680053527868115015603807658009),(1655,1585320401054588960),(1656,7464659626082869573744483725860905),(1657,7464659626082869524201589289902121),(1658,1125988977083465860),(1659,12544182333624384331796),(1660,202317119479856),(1661,10330573028833030774791),(1662,106389051217826065685323808),(1663,8264956587270854148140),(1664,151100326310065394000640701755082638671876),(1665,6678451024144356253720),(1666,693273020766173429488393814033),(1667,13134568226422339739683),(1668,118479416146543790589607942),(1669,105564659392553),(1670,9335119974267568365620),(1671,12752183319),(1672,1139548708125802560),(1673,14094316844858177667134),(1674,138554170360012),(1675,31058125321384038766863754439154514044222273798148),(1676,49187399129973816013843761743979102216),(1677,89464347826477860678557704),(1678,59243748473242993550229637),(1679,732891939054749633958316810245),(1680,4427100833512065807639236971725778815597821958),(1681,104465886912675),(1682,254443782487278882599412736104065745586019662980874256),(1683,202317388120143),(1684,1531274456747122755),(1685,8264956585624875040796),(1686,34894767854672817187196531349469828086260268400646),(1687,2048768509300306193827614299308036),(1688,126035018231859363464044579),(1689,7822234727856383107156),(1690,12544182333623511449619),(1691,1657454962382864432),(1692,1040454672580345942),(1693,864790644794064940),(1694,17114661057),(1695,12544200349122673451028),(1696,864791187838803993),(1697,99516809453715),(1698,17114636513),(1699,1040450275608289427),(1700,55012803243485373355442204),(1701,1035927430970384412),(1702,6678496062888065990684),(1703,126456789991510),(1704,1031423831543480348),(1705,15369773249),(1706,15495557789980421390368),(1707,70126220951332925597876386),(1708,14093884496544365551703),(1709,2892057),(1710,1022435876964696212),(1711,8560320693277451124884),(1712,14499438109751106387972),(1713,14456936645532034035208933836733857796),(1714,819743653069250706),(1715,138550545227805),(1716,767561212105432901075004203030),(1717,10367507070271575687200),(1718,128654404575399),(1719,1126004372997906579),(1720,76171550863545237931008132),(1721,93091014604860055328292869),(1722,1785062519713071088108514704564229),(1723,1153061709118038183),(1724,122060220833990),(1725,124825944586065824656539686),(1726,3023169),(1727,70126220964843724479987874),(1728,8671001134076987064454),(1729,17114833112),(1730,2097365),(1731,120960574849172),(1732,17114833128),(1733,693275741697817783197606526996),(1734,140204712935634),(1735,19608019702233996458672799008914849812),(1736,1445715960774066224),(1737,2072801),(1738,139103322153113),(1739,2810165),(1740,250093207596888775321025060889),(1741,1761449),(1742,240188780625134525141582323732),(1743,19607897928538539447156311339269521416),(1744,107598493591316253230112804),(1745,16980304065),(1746,140754468831467),(1747,1071983718196125862),(1748,1153027618821611665),(1749,16980123801),(1750,2576140869556192473976841217114118),(1751,16980287681),(1752,89464237146016167670128678),(1753,71284212511995035139190429599918137364),(1754,1967621539120760303886273182072840),(1755,140754468692181),(1756,13577299091390623776813),(1757,2393485284176420696551640000626710),(1758,17181761705),(1759,2097321),(1760,574474002033319326497803395237),(1761,12282282007),(1762,56830784658965454775324308222159282201),(1763,990910679573217413),(1764,9335038908376978964628),(1765,17614238573116594006839822204813836294),(1766,137454725947602),(1767,18112881628078557489956792655887335430),(1768,12147990681),(1769,1582171565847120350799612606545926),(1770,2576170576490284032236265043787782),(1771,990910679707459780),(1772,11806488200064675471392),(1773,1139537714687090857),(1774,15504023768),(1775,8117540287062857719961),(1776,118780098020886115820675078),(1777,103367511432038939215175750),(1778,17114661089),(1779,1144037465621504158),(1780,76775054655265005635027096),(1781,77682892794679637986435222),(1782,633902377437122862257838407832),(1783,1044953874093875209),(1784,3456996641631095966555654758990648349246537748),(1785,12961311734122568021084135179107221508),(1786,147019264441402253304234450243742190411784),(1787,17114603736),(1788,96768365985928),(1789,23576599340355015929888777),(1790,12986944728738331500553),(1791,1657384043479703561),(1792,7600927848764735201414),(1793,982954919004746136508650536964),(1794,972864940955304072),(1795,31058125321383706399000244611424207302014751784964),(1796,7221379650771543236786418746949652),(1797,93091014604860054724354067),(1798,9224425999028174028962),(1799,9224371956933029175443),(1800,1126028564334493900),(1801,15369412771),(1802,9445872496852478394517),(1803,1017918530891579555),(1804,138004414431419),(1805,1071984270166909094),(1806,15503917225),(1807,628943363872556527434943881350),(1808,819754098428944409),(1809,864791187838902313),(1810,864791195288018997),(1811,864783497632882741),(1812,972865490711134341),(1813,127005875265686),(1814,77378853383193828546289798),(1815,11341864985),(1816,1008923978503487577),(1817,1008923970248548377),(1818,7896071203610115440665),(1819,12953387048),(1820,12080062489),(1821,9335016377732713341080),(1822,92918933798936),(1823,9335097462317819207844),(1824,115457101795695840645857311),(1825,65139919988403118505392991128179048454),(1826,98967388602420),(1827,16912818260),(1828,124825944730198607066210326),(1829,562091276725594271431561240710),(1830,127005875314838),(1831,1144014922008813694),(1832,1022422130317680802),(1833,1153060609606901989),(1835,17248862401),(1836,141298787926060),(1837,1067478470241067140),(1838,100066900230198),(1839,77078245372373047088341154),(1840,140754468946013),(1841,819754649325584412),(1842,1008905833675989088),(1843,139100973129882),(1844,1144013822496849985),(1845,68915450169053607925415964),(1846,1008900880973963293),(1847,99517144072220),(1849,138548934615085),(1850,139653547565182),(1851,15570837630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376020,get4 s2376020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275a72ac6511ce9 0x1ac26a8e55075e 0xcbc16b890280d7 0x15b415482ad0e32) (w 0x29541b98d3f04d6 0x1e643cd821f14ba 0x2a745bf835d0792 0x289c370812b1616)) (q (w 0x13544b98a451b36 0xebc1dd8a3b126e 0x19444eb81db077a 0x14d40768149027a) (w 0x26a41a188f11422 0x196a035ce5500d6 0x64427465b8d62 0x6a358ca110036))) (q (q (w 0xd922bec57d0b12 0x2d440ae458984c6 0x4ac2998d8a9207 0x395633e871496a3) (w 0x185a738c2c30755 0x85c1454e7590d6 0xeec6728a3a9cf3 0x284400886b099cb)) (q (w 0x115e02684568d63 0x38623c5c04d0f15 0x25946264e198e0e 0x31360828d0292cb) (w 0x32ba681c1131a65 0x1bd42ad4caf8bee 0xdde36f83768ab7 0x612649cc931595)))) (q (q (q (w 0xe5c68241858e12 0x2eee1c38bba9a0b 0x2b3a699c3951c15 0xe343854acf867e) (w 0x382e14780008e17 0x392a401c0411005 0x2b2c44e4e4b8db2 0x31de2588c76913b)) (q (w 0x358a580c0f31601 0xe146dd4d638082 0x37163708dc49b77 0x29026f9c0431be5) (w 0x12c46e54a418dc2 0x2a761c48a9c9b97 0x36b2624c4ad1891 0x12241fa4dad8966))) (q (q (w 0x28f636e8a3c87eb 0x1a1a2b5c6c30ad5 0x18fc6794687806a 0x33c631f8cf099e7) (w 0x340261bc38f186d 0xe3c6904d018966 0x114625884509a43 0x33a26f8c38f1be1)) (q (w 0x130c6fa4ce98962 0x131667c84c49beb 0x34b232dc4ad0cb5 0x339c66e4d2d99a6) (w 0x6be66981ae99bb 0x61224bc5ab092d 0x19245f441858026 0x200e212880297d3))))) (q (q (q (q (w 0x1a1a1fac70307e9 0x108c22846878892 0x1c0e6738ce888a3 0x1312674c0571be9) (w 0x1b7c69644c58086 0x12b62568a909a5b 0x2b9c22085491ab9 0x2a460c189da8a93)) (q (w 0x35a26aec1830341 0x2ec1554d698dbe 0x5843f383749beb 0x17fc11f8bda9cf7) (w 0x39f638284d497b7 0x39fe12282571125 0x1564563876d1125 0x1e1c3cb81349d03))) (q (q (w 0x184430682a08f2f 0x34fc39584f1029a 0x137c5fa414d899e 0x18463308c168c1b) (w 0x1c245fac1830751 0x3a0e15e82e2982f 0x3a1607e82451111 0x2eda743c7070755)) (q (w 0x15c0b04e8994aa 0xbec3924e8b83b2 0x2041754e8d8e52 0x3a460c1819e9d1f) (w 0x269a749c2c91d0d 0x14fc2714e958e9e 0x33ac2728e151b1a 0x3a540c58d49134e)))) (q (q (q (w 0xcf46028e97820a 0x85420f841d0606 0x43c7428d491d2a 0x15641af83611cc6) (w 0x303c1ed4c058316 0x113c26785ab0dba 0x26943b5863b133e 0x1ba2742c3c90622)) (q (w 0x106c59e89a508ba 0x385436b85c51d0a 0x26a44d386f70e2e 0x50c4d085351d2e) (w 0x7840f98e01032e 0x266c4c88e95180a 0x85408288fb118e 0xd846a4835f0422))) (q (q (w 0x269a22ec18b0ab2 0x1d3c38b4b3d8dfe 0xeac3ac89a7180b 0x25f259ec3ed167a) (w 0x2cf422e43ef87de 0xd7c1b08d490426 0x1a8a22ec18b0ab2 0xaa431a83330cca)) (q (w 0x25f613d864b043a 0x117622e8b9f1339 0x26ba59ec7b704e9 0x1bfc5aa87190cfe) (w 0x1c9435385da9c2b 0x32122edc6f50b52 0x3ac5bc46a781be 0x3a1607684f296f3)))))) (q (q (q (q (q (w 0x3b46b98e0706b9 0x60c3848b1e9c0f 0x1a0437e8718963f 0x3a5e1ee8ad89d2b) (w 0x3a6638a84a50e2d 0x142274dc7430df2 0x141274ec4430222 0x101274fc43b0b2a)) (q (w 0x18fc5184ea1928a 0xc0c7504ea392a2 0x180438386da9d43 0x3a9658f8e9f0036) (w 0x6a753c6830035 0x1c64754c6850cfa 0x3aae58f86ff0b2e 0x385c18882e10cd1))) (q (q (w 0x1c1c0dd8afd080a 0xfac59286011d0e 0x2c7c041807b0036 0x32f2170c2bf002a) (w 0x76c4894311864e 0x3abe1a18bae9d5b 0x104a753c67b1d4d 0x14e47524ead9d5a)) (q (w 0xc9c4a64eb189ae 0x3ad6193893a9d67 0xba275bc5451bed 0x68a75cc2471d4e) (w 0x115c23384ff09f6 0x2f40628ae30c8e 0x385c56884fb8142 0x6ec758801505c6)))) (q (q (q (w 0x1b5c1d382e10756 0x151c75286d9057e 0x119c32384569c2f 0xc0c27d4ebb88de) (w 0x28da27dc54715a2 0x225431a4eab9d56 0xb9c755864712b6 0x3ac41d581bb09f6)) (q (w 0x1b641708e170422 0x151c75286d7074e 0x2a5227dc015057e 0x16542554e178dfe) (w 0x2f7419b8b168957 0x9ec5ed4b17802a 0x20c17089e697b7 0x12f453242e1963e))) (q (q (w 0x19ac10f86bd0542 0x104a4f3c2e705c6 0x29964058887196e 0x315a65bc7570ee9) (w 0x1b6c2718c578a7e 0x19a438a87330d4a 0x5c2cc844d0036 0x13ec0078b1f1d72)) (q (w 0xd0406280bd042a 0xba411f83a70606 0xb8417389450dfe 0x1bfc38c82bf002a) (w 0x3a9618286a28d4b 0x3aae38387050d45 0x113423785531531 0x5c7508ea508fe))))) (q (q (q (q (w 0x3c58f82e11d72 0x3aac1d384fb002a 0x28b2237c2bf060a 0x254c6f289131b32) (w 0x29a45dd4ea5934e 0x36c218852f09ea 0x7dc0b78ebb145a 0x269c56a8ea50aa6)) (q (w 0x11bc4cb87330e6e 0x133c75583a70756 0x24406080bd018a 0xc1422a8341144a) (w 0x84432386350c6e 0x286c1738945042a 0x2c7c75c8a3309f6 0x254c122898d002a))) (q (q (w 0xafc174823f0d4a 0x3163528a3705c2 0xf4c4d38285146d 0x306436a8ad3043a) (w 0x269a0fbc2bf0792 0x874135828511a2 0x185451b85f10d82 0x1efc3e08a5d10da)) (q (w 0x17fc51b423f8466 0x8fc14e826b043a 0xafc119839103ee 0x4ac28a41f78c7e) (w 0x2b4c60c421d899e 0x263211fc3c907a6 0xc5451981f706be 0x12940cf41f793aa)))) (q (q (q (w 0xe941d58ad11c32 0x7dc4a98b1702fa 0x3aa4335894505ba 0xafc1708eb9018a) (w 0x2f3a0fbc015163e 0x68408d81ed02d6 0xb760078017033e 0xa743db83d304e9)) (q (w 0x1f2443680870826 0x223c442855b14ae 0xc4c34686b71106 0x7b40508a2d05da) (w 0x282c103801517ae 0x71c193863f13e2 0x14566278a3688df 0x1a9610180931d56))) (q (q (w 0x119c75d84550d3d 0x7c42a6831300de 0x63c23786a503c6 0x396c5198a1b0cd6) (w 0x854108821f1d72 0x254c4c689d50722 0x127c569870717ba 0xb741d1817d02f2)) (q (w 0x9143828e191822 0x3aa415f81f705c6 0x540078b1f018a 0x1ca20f8c2e109f6) (w 0x8fc36f8bbb1146 0x16942e48b4b134e 0xc4e2a885e8847f 0xc4c1d1c75516e5))))))) (q (q (q (q (q (q (w 0x68c06d811b047e 0x127c16e817d03e2 0x1c1470c8ad31822 0x84427d80170de2) (w 0x3ae45198bdd12a6 0x7dc1718245131a 0x3aa44ea82bf05c2 0x7c60078b1f018a)) (q (w 0x279a11fcb350a29 0x2eec3f0876f0faa 0x8fc4cb8b25134e 0xe441938a330c7e) (w 0xe9c4a9898d13aa 0x3aa475c81a301b6 0x2f7400a8b1f018a 0xb8c12282150422))) (q (q (w 0xafc0f882e103ee 0x6c32e8514847f 0x854108823f1822 0x3aa417081f705c6) (w 0x8fe15f8b1f018a 0x244c6cc8c571449 0x127c0f480bb145a 0x1a7400d8b2503c6)) (q (w 0x269c28a865d166a 0x13ec72d8a331436 0x8445ee89531d72 0xb8c122898d042a) (w 0x31475482e103ee 0xe9c00a800f163e 0x78e15f81f1047e 0x78c4cb8b35189d)))) (q (q (q (w 0x7dc17182150422 0x7c406282bf05c2 0x2c7c0628ea9146e 0x113c298821c83c7) (w 0x191c1028637144a 0x2eec3ed8841146e 0x269c489814301da 0x107c44a851483e3)) (q (w 0x1b7c0f881eb0832 0xfb451d8c13134e 0x9144c681e307de 0xb8c4a98211042a) (w 0x286c51981f717ba 0x3ae400b80c51d52 0x13ec58f82bf05c2 0x25e41c5897483c7))) (q (q (w 0x1b744c241f19c46 0x8fe453872683ef 0x2a1216eccbb0ec5 0x1b141b642e194ae) (w 0x8cc4c5431386ea 0x1b2c1b7436d9462 0x104c2ec86bc86eb 0x285c076890e87db)) (q (w 0x11be0d5815c87df 0x101228ac6471841 0x19a434d83a702fa 0x166400d82c91d0e) (w 0x17fc36b87190abe 0x84c19d89248593 0x117c4be8b05165e 0x18dc31a8bf1002a))))) (q (q (q (q (w 0x34f437585ff04f6 0xeec4c6433b8c92 0x9ec32482ad0482 0x84c1d642ad93aa) (w 0x2c94050827902fa 0x17fc00a870504fe 0x9fe13d8bf117b6 0xab413f87551b79)) (q (w 0xcec5ed89710c92 0xb2213fc649161a 0x1d0c54c82ad966a 0x1b6c6de85530a32) (w 0x5c13f86ff0dd6 0x192431b863517e2 0x9ee19d85ff04f6 0x6a13fc6ff0559))) (q (q (w 0x1a6438b883311ca 0x1b6c13f87431d36 0x289213fc5ff0dfe 0xfac71642ad9b36) (w 0x193c13c42c99b52 0x9ec51b42438486 0xeb61dd89728677 0x1ce222fc7431b7d)) (q (w 0x12ec25c8a110e86 0xb1412186888a33 0x161c1d58719042e 0x78c37f801b0306) (w 0x2b946cd84e28487 0x2b446fa42c5802e 0x1b408d81a30406 0x5400780170ca2)))) (q (q (q (w 0x1b8c571406d8812 0xeac0be806d0a0a 0x86410a821b074e 0x128c24f82c50db6) (w 0x16643a687190952 0x1bfc563847d1d32 0x1b6c24482c480db 0x1b412186ff0c02)) (q (w 0x164438b406d8812 0x282403642198e9a 0x90e2c38a9080db 0x1b619d827b00d9) (w 0x544e9874f0591 0xeac0c8841e858b 0x2dbc34482bf066a 0x27243a787150e2e))) (q (q (w 0x1b416284790906 0x1b613d833b0dfe 0x9ee2cc85870035 0xe141a183d315b1) (w 0x12dc25d85a2858b 0x168e21884688677 0x1194565844300dd 0x12dc04a84b50a8e)) (q (w 0x2fc42ff82888b93 0x12dc04f84bb0c66 0x91412b88048bd3 0x1a761a58e968d33) (w 0x1da234fc24d1d1d 0x319c31d46a583ba 0x1643bc87648de3 0xd9239bc0a9039a)))))) (q (q (q (q (q (w 0xea416587590426 0x27c04e8483074e 0x1bfc1d789b2900b 0x1194017806e9067) (w 0x282432385e8912b 0x228e32386e68bd3 0xcea492c671105d 0x228c504433b8c86)) (q (w 0x25f66be86ba928b 0x28224f3ce7906f5 0x85c1444ad98c8e 0x2b2c222806e8513) (w 0x17d41074acb88ca 0x2c1614785e8841f 0x2c36108853f1531 0x201c52e88411b89))) (q (q (w 0x191c5bd4b17950a 0x2cbe0848366963f 0x2dee4a2874f1419 0x2f6e26785ab1b39) (w 0x27ec4ff8e311252 0x40466d80f901fa 0xd7c1b0869901b6 0x1d0c5018a11160a)) (q (w 0x12e423c8a0d0e9a 0x251425b84810906 0x1c6225ccb7b1392 0x100c37f83ab0eb2) (w 0x98c109821106f6 0x2741af8361006e 0x120c23c8689013e 0x12e45bd828f0bd2)))) (q (q (q (w 0x282225cc9450e86 0xcee50684b90676 0x25143a783bd1391 0x120c494833b1302) (w 0x12e650684790902 0x9d234cc06502ed 0x27ea3accdb11a0e 0x2b643754a7594ea)) (q (w 0x2f763a18a0c960b 0x37f454d4c119422 0x2c162a98b0499b7 0x27226becbdd1289) (w 0x177450681db0e9e 0x133c742883910c2 0x28442d5854713f6 0xcec4c089451afa))) (q (q (w 0x36a62968b05120e 0x37d6501874d1419 0x2b2a6d4c9451b52 0x12d4565cda90c9a) (w 0x2c1414784b7012a 0x20cc0a68a749b53 0x217c42087c914aa 0x16ac2ee885d10d2)) (q (w 0x14cc19381db0dba 0x1d0c50189c91422 0x2814506874d0e9e 0xe5425c89451b52) (w 0xcec4c08b05120e 0x21b456c8ca0829b 0x2824434885f0f92 0x272419381db0bba))))) (q (q (q (q (w 0xe544a284bb0e9e 0x28442d58533029a 0x18fc58289071afa 0x283419d89810466) (w 0x5345658a04829b 0xa3c25b8095096a 0x5364a28df5160a 0x36b225ccdf51289)) (q (w 0x2a1c3ce86bf1a0a 0xf2454288071016 0x326408f812906fa 0x28343a789c9064e) (w 0x27ec076856f0ae6 0xe544a289d911a6 0x14cc0a6833b1302 0x16ac36e8b05120e))) (q (q (w 0xa3c37185c90972 0x324a0a6cb05128a 0x2254575433b8b92 0x12dc04a84b50c9a) (w 0x2b6419d40958b96 0x12e4147814d012a 0x251460889ff160a 0x1b6428a8a08812b)) (q (w 0x120425d853f0282 0x12dc2e5894517ba 0x17a44a28df5012a 0x19ac1694095851e) (w 0xcee26086bc829b 0x2fc2240c0810341 0x2544a382810c92 0x251a260c99b096b)))) (q (q (q (w 0x118c1584095812a 0x243d9823a88c7 0x8ee6cd80948013 0x20922e4c251165d) (w 0x8c53345e98ece 0xd7c12986888f67 0x2542418479149a 0x284437c85188907)) (q (w 0x1d3c38a4519941a 0x120c4028718904b 0x10141628981149a 0x25404f809d1392) (w 0x386428c871d141a 0x104a04ec99b08f2 0x8ec4ff409f92fa 0x11e62d589b68477))) (q (q (w 0x11e404e83771365 0x12ec6d3826b0476 0x266c1e98095096e 0x272428c8a09096a) (w 0x8ec299812b16f6 0x25650484b51336 0x12e404a8b05120d 0x1b7c2608a08812b)) (q (w 0x392a04ac0950a32 0x29b40a080490aba 0x1b6422a853715d2 0x19dc35b409d8bfe) (w 0x10dc3c482950c2e 0x11cc23a875b0576 0x1f4409a857b02c2 0x20643ca885310fa)))))))) (q (q (q (q (q (q (q (w 0x1e1c3c0808d0f06 0x1b7c36086c5192a 0x76c67d886d0dba 0x123c1eb83d50e3e) (w 0x28945a28a1a8477 0x160c2c98928852b 0x161468a43778b2e 0x10de50d89350b2a)) (q (w 0x209a239c6ff0e31 0x123c2f044758a7e 0x1f741ae44838bba 0x1b1402a80e902c6) (w 0x1a044b4448f872a 0x1c6464484b59442 0x36c431e8cc50dfe 0x4d40028275053a))) (q (q (w 0x17743ca87b90ada 0xf541eb8721192a 0x5746318cef0826 0x21943b7880b19f6) (w 0x1f843ef83bb0f42 0xebc1ae84d50fc6 0xe5436e86df0d8a 0x1432002c1db064e)) (q (w 0x284c51085470882 0x1784261823a84eb 0x33bc20987210bba 0x21944058887075e) (w 0x1f043e387c30f42 0x76c2478327072a 0x1406e80e501da 0x9d45a285b681bb)))) (q (q (q (w 0x148c2b381a08477 0x126c36c80350282 0x14fc22a863708d6 0x2864495899d0c8e) (w 0x13456b4035968a 0x1c6431b84431d52 0x2c4428684d909b6 0x151c283875513ee)) (q (w 0x284c4b4864712b6 0x9ac04a80351446 0x18145e68db1009e 0x1b7436f871d0476) (w 0xd62e58409072a 0x177411dc7210825 0x123e3238ae284eb 0x331464585971266))) (q (q (w 0x1b7406e8035096f 0x1407280ed01b6 0x165c48e4005864e 0x1201ac9a7133a) (w 0x1b7425b40058776 0x177414b823a81bb 0x295c3b9886102c6 0x3b4742883f1072)) (q (w 0x1b0c2b683bd01ba 0x37600281db072a 0x20e452b886104e9 0x76c3618e85107e) (w 0x19ac2398cc48477 0x76c0b182990d6e 0x239c1ec88da84eb 0x3b436e84c319ba))))) (q (q (q (q (w 0x1dcc3ea8274852f 0x178414b883f1076 0x8c411986dd19de 0x3b406e80050446) (w 0xf5438f83af09aa 0x76c209872107ae 0x33e466e4275872a 0x33ec0b18c630532)) (q (w 0x218c3b98a550faa 0xf5c13a886910be 0x8c4119841307aa 0xe5407680050446) (w 0x195c348427583b6 0x48466e869505fa 0x206459d8757192a 0x10e414c8293102a))) (q (q (w 0x5740b18c6319de 0x21946738b5d19f6 0x203c52a879d0faa 0x9d4404880b101a) (w 0x1b0c11d85730ade 0x1411182310466 0xc9c0ed839501da 0x288c5a28a188477)) (q (w 0x259437e8a6e84eb 0x3314340867912ce 0x17dc42286230946 0xa5e115821f0c86) (w 0x135437f809d0db5 0x288450b84d7075e 0x1c7414b89a31466 0x8cc2e586dd0dbe)))) (q (q (q (w 0x2e8a04ec23b000a 0xdb45118a1909ae 0x1436e8355013a 0x185a002c23b01ba) (w 0xd743f088710c7e 0x1b141b68a31013b 0x27206ec3550d82 0x3741ec8a210466)) (q (w 0x1414283843101b6 0x1b7436086c51746 0x78c0088878813b 0x13544b486850cfa) (w 0xebc1dd8719125a 0x135c04a8a25077a 0x1b7436b84d909b6 0x142968395013a))) (q (q (w 0x37622a8140813b 0x50601a8933125a 0x165c51280dd146d 0x10da06ec0350282) (w 0x24b20a0c4890b06 0x37426b8a250b2e 0x1c7404e83bd0282 0x14b42e586dd0dbe)) (q (w 0x286204ec0050a6a 0x14d404e80dd878e 0x28aa002c0050a5a 0x1436e8a1f07b2) (w 0x1b941de8c2a813b 0x2af20a0c5910e9a 0x18fc3e2826b0c8e 0x3b41ca86c50466)))))) (q (q (q (q (q (w 0xa5e6ee8a328477 0x286c68a85fd0476 0x24d42c5858f0b02 0x289451b8327077a) (w 0x27636e809d0282 0x506516853d1449 0x14f42c883bd1259 0x50400286dd18e6)) (q (w 0x27600286dd013a 0x2e7211dc74d18b1 0x1b741ec8a1f0e9a 0x153450f44b7800a) (w 0x1425b853f0dba 0x36c0768274896f 0x12e61d784d484eb 0x185433587130dfe))) (q (q (w 0x8cc1ae87e110e2 0x18f41ca86c10d8a 0x28ac511874d18aa 0x1b7425b8275000a) (w 0x9d45b58a3084eb 0x1425b8a2b0e9a 0x1a346c84275813a 0xa5e1198296896f)) (q (w 0xa5606d80ed0529 0x18fc5e68def0c2d 0x11546ee86471466 0xd743f0876f10e2) (w 0x5041938297052a 0x27413a8a25146e 0xe5436e86c10d8a 0x32409a4005800a)))) (q (q (q (w 0x18fc651409d8f2a 0x18fc30a41418ce6 0x506360814084eb 0xd7214ac74f1145) (w 0x1374548429794d2 0x274c1ec89cc8977 0x1600286dd0983 0x1436e82950cb1)) (q (w 0x14666d18a36852b 0x1b7400282951446 0xa5620a837c800b 0xf644a58e1d1445) (w 0x288a20ac6dd000a 0x254436e85679b36 0x105620a8581800a 0x163e2fb8b551785))) (q (q (w 0x105400286dd1885 0xcfc0df80a0800b 0x13544b4827d066e 0x273406a83af0776) (w 0x192456e82810dce 0x14fc04a86dd000a 0x1b745124005882a 0x1420a853f01ab)) (q (w 0x14fc4cf40058b02 0x1436f84150dba 0x6fe015850c800b 0x1056076839316fd) (w 0x165c1bb82c31231 0x24dc0c186b08b03 0x1d0c72c867d0d0a 0x16de56987170e32))))) (q (q (q (q (w 0x195e74d8599126d 0x30344f1801119e9 0x1cec4b94677812a 0x195c33b8e590616) (w 0xea41d385b717fe 0xef41d784d515a6 0x2b4c1bc8c190776 0x2d822dbc3af09aa)) (q (w 0x1ac441f8b4d0fca 0x15b432b85871d0a 0x1449b86c30d8a 0xedc26a465781da) (w 0x2462389c9210d23 0x8642bf89290cfa 0x1c7e38b8e990e2a 0x1e2604a8bff1c19))) (q (q (w 0x13523dccb411269 0x2bec4ea42df85be 0x269c3708a248fbb 0x20ce3968524900b) (w 0x161c43ec67d0d61 0x264c37089cc912b 0x1be438282de91a7 0x28604a80a0920f)) (q (w 0x2bf21f5c09507d5 0x25457c4945812a 0x7ee04a81fa928f 0x2c924bec095159d) (w 0x2545684981812a 0x26ce04a8bee9337 0x6a09cc0950271 0x2544f5401b812a)))) (q (q (q (w 0x272604a8ba8936f 0x624ecc09513c5 0x2540084019812a 0x1d8604a87608023) (w 0x3802337c0950cdd 0x2544d649e3812a 0x1c0604a8700935b 0x38b24f5c0951c21)) (q (w 0x2543c849fb812a 0x13ee04a84fa8f23 0x3120f1c09503c5 0x2542be40c5812a) (w 0x27fe04a8ea08afb 0x3aa2501c0951d4d 0x2545644a05812a 0x283604a8ade9413))) (q (q (w 0xb2213fc09504fd 0x25413d42c9812a 0x2fac6008938812b 0x26943708a2284f7) (w 0x29b62c98c7a9423 0x3aea53ac67f18f5 0x1d0c50d4abd8862 0x1451c4ac9943a)) (q (w 0x2b2c3a18a369597 0x2b24565cae30c8e 0x293c1ae4acf800a 0x2a1467288090466) (w 0x16dc03d83c90cae 0xebc4b984d5128a 0xef419383bb126e 0x28ec1ca8c69148a))))))) (q (q (q (q (q (q (w 0x1436288f112aa 0x53a2dbc53501da 0x34f416f890707fa 0x53e0a486eb0a7e) (w 0xff44cb805113cd 0x191c16f890715f6 0x1d0c0a7874913aa 0x28b20a7cacf0b6e)) (q (w 0x28ea2dbc7430e8e 0x241e2db8657970e 0x289a0a7c005029e 0x26a43708a3907b2) (w 0x20124cbc005029e 0x53c4cb87431982 0x140358906829f 0x28dc60e814e932f))) (q (q (w 0x2b240a789970e86 0x53a4cbc0051596 0x241c5658ac900d6 0x366c402406b800a) (w 0x53c4cb806b0e86 0x161c33e817e80d7 0x201603588a2829f 0x228e5178591126d)) (q (w 0x36124cbca451529 0x8cc14b49e780d6 0x28c44a880ed09e6 0x14b436186c51432) (w 0x291438b856d0dd2 0x31b4328806b000a 0x1ac40286e713ce 0x1ae3288954800b)))) (q (q (q (w 0xa5e1ca813d12a1 0x164028149000a 0x160028805146d 0x149e024804d0a4d) (w 0x24fa362c13d1c4d 0x1c1436d4805875e 0x279e671895c927f 0x10a254ac2851531)) (q (w 0x4443b4acb8886 0x10a2567c0190036 0x111c24580190036 0x4412f44478896) (w 0x4400d801c95a3 0x137c36d4ad78032 0x164c2c186b095b3 0x135c29b8e9e95bf))) (q (q (w 0x6cc05b82028a6f 0xe0a571c19d0342 0x16644d74aeb87fa 0xebc4da4af98b0e) (w 0x2c43b49b59396 0xebc48f4afd8026 0x1ce2389c713077a 0x242a48fc6f90e8a)) (q (w 0x2c1648a86dd07b2 0x1b745114b25800a 0xcfc4a24b2f9472 0x14ec3168b4a9683) (w 0x2d862a983c68a77 0x1bfc4a24b25964a 0x24cc4b784d503d2 0x274c1de83bb075e))))) (q (q (q (q (w 0x1340ba80051222 0x4ec37589ad08c2 0x2c944888b2f0a82 0x242a592c755000a) (w 0x2c9448a86dd18b2 0x25ca5bdc0051222 0x3a6438a8937112a 0x2d8459748958e2e)) (q (w 0x2c943748b7b0a82 0x245436e890a964b 0x1d345d98b990aa2 0x244a5bdcb25000a) (w 0x3dc4494b87800a 0x289409d81711c52 0x1f7436e81ed03c6 0x154451d82df0f72))) (q (q (w 0x14ee29d8c8883db 0x2c945bd81ed170d 0x2d2c3168b8083db 0x2d2e2a98e1c964b) (w 0x23ea5bdc5411c39 0x267a5c0c9150dbe 0x2ea65e886df0dba 0x191c0028b8116fa)) (q (w 0x28e436f89a496fb 0x7b60f68b7d1703 0x7b46c48ac1170d 0x2e1e0f4817696fb) (w 0x2e1a5d9c0690141 0x191c5be406980d2 0x2e1e2a98d8296fb 0x2f4651b80051222)))) (q (q (q (w 0x2f42100c0930401 0x2b320f6c1ed16fa 0xa1431b4b7d8ca2 0x2f462cb8dde850b) (w 0x2f764b5867d15ad 0x53e48b814f1271 0x216a5f5c67d13d5 0x2fbe00880190036)) (q (w 0x222a5f8c1e90141 0x40c68e4c118032 0x35606a8a3a9857 0x287a621c7490e9e) (w 0x310a639ca2f0dba 0x1d3c51b81ed07b2 0x143a541ed83da 0x282002c1ed16e6))) (q (q (w 0x35ba0f6c1f503ca 0x14843a0474b8e0a 0x19de24586769887 0x40c02e81e902dd) (w 0x4400d8c109927 0x166403e81a29823 0x33060788d9c80fb 0x263a672c18101b1)) (q (w 0x21e20fbc00503ee 0x252a67cc84f0dba 0x33e2682c9cd072e 0x7dc2ac8361021e) (w 0x24dc36e892c9a3b 0x2a5600b8a949afb 0x364650e86dd1425 0xa1258dc1131635)))))) (q (q (q (q (q (w 0x1bec6e642858bfe 0x20e425e8bc49b47 0x10c401784f108da 0x20cc06c402f8d86) (w 0x2c4a419c4df027e 0x6040cd4b13850e 0x3dc0818896978b 0x3dc08188789b4f)) (q (w 0x373608f8e489b53 0x1caa6eec68f1725 0x377e2d58b5f14e6 0x33d26f7c6ff0e29) (w 0x28402e80b5178a 0x24ea02ec3fb0dfe 0xb7c4c640b5900a 0x2f160e685dc900b))) (q (q (w 0x31be5848c6f12ed 0x225a57dcafb1319 0x2f9446d4df58102 0x2782700c041008a) (w 0x2a1c4208423147a 0x30f62578c3c947b 0x30f46f1c5ab1bc5 0x1eee41187ba9c1b)) (q (w 0x208e1408b6d07b5 0x144a065c0cb01e9 0x2a1c41186c91b86 0x27342d582811082) (w 0x15d40788bf29047 0x2fce2d58a2496db 0x42467a4e118d7e 0x387637f836101f2)))) (q (q (q (w 0x95c00e4e23867e 0xe9c183828a9c53 0x161c0ce4e2d8706 0xeec1de89189c93) (w 0x255c1df891a9c97 0xe0c10b83a69cb7 0x6045fd80a09d0f 0x11c5d94bfb8026)) (q (w 0x10402285169767 0x38b67438e2c8a2f 0x66a743c5990d61 0x16ac2884e8f83be) (w 0x3a5e211842513c2 0x28274fc40f0bb9 0xc1c73c4bd797ae 0x8fa183c3a706f6))) (q (q (w 0x844711423f8f5a 0xd841af816706fe 0x1b24689852a9cf3 0x77c5f84d13899a) (w 0x40c07b801c97e3 0xecc1d7891a9d43 0x6d410084029d4b 0x100e70c89468403)) (q (w 0x24aa67ec5a919f9 0x27dc38c4ea786ee 0x16ac2894ea98b2e 0x5c405d897c9d57) (w 0x4724bec13b02e6 0xfec0508bb306be 0x5c00782830422 0xcfc646837f06fa))))) (q (q (q (q (w 0x5f4747411d8276 0x15962b283a88507 0x2ece6d18ea70a0d 0x2eca646c0a31289) (w 0x32944c24bb389ca 0x38ac2154ca592ee 0x138a747c13b135a 0x1b6c1d585698ad2)) (q (w 0x17fc1098e8f1d4f 0x1bfc1af8017001e 0x4242154e8f9c46 0x25f44d68e2b01f2) (w 0x160c5364eb18276 0x3ae66d1850714db 0x2840f4805d02ed 0x292c028833f060e))) (q (q (w 0x33d202ec6ff03c6 0x3af637f81e3067e 0x3afe26a83af1315 0x1a40504ec1823a) (w 0x1a6525830707f2 0x5d2761c3bd1255 0x1cac08f837f1782 0x2843e18a7103d2)) (q (w 0xc1c1e483f9092e 0x1bfc499833f1496 0xc9c2d584d51982 0x288c1d7852f099e) (w 0x27b4503898b1432 0x1bac31e8ec111ce 0x2f041c8898a9783 0x2bdc2a986eb0c8e)))) (q (q (q (w 0x154c5e785530dd6 0x2bde0838ea88723 0xcfc37f810700d1 0x1a41de893280d3) (w 0x154c323898b0972 0x2af2034c3911582 0xef448b4abd897a 0x298c03487549783)) (q (w 0x31fc37540698722 0x1a603483918aa6 0x3a9a660c75514c5 0x5c1af82150426) (w 0x3a3c71186ff023a 0x11841008174823b 0x8062978a8882eb 0x135432383b31265))) (q (q (w 0x1a46e886eb023a 0x1bac5d08c7f0aa6 0x1ba43aa855300d2 0x78c75040698aa6) (w 0xeec4dc896b00ba 0x191c1de892f075e 0x273c2a986eb130e 0xecc4dc405d80d2)) (q (w 0x37445d0892f023a 0x1a44e7855300ba 0x41c5e3405d8746 0x154c561805c80d3) (w 0x111412d8c2a80bb 0x13c455e85e288c3 0x210c4208a5510ba 0x27040f183ac9513))))))))) (q (q (q (q (q (q (q (q (w 0x27021d6c84f075e 0x17451c4abd875e 0x28202ec553078e 0x137c6724bc785da) (w 0xf4c1e689909857 0x339612e88889323 0x37ca711c4350c2d 0x3a3e1b78371025a)) (q (w 0x39226e0cdc10c6d 0x6d42024e498306 0x17a62f484529d43 0x2d1a09bc1371855) (w 0x33925a3c04108f2 0x10c1894ce58492 0x7343524ea78082 0x3aa63b88d9c8d4b))) (q (q (w 0x2bbe32285f715dd 0x178a09bc0f7026d 0x1942304ec1815a 0x2d3e1358b4e88c3) (w 0x1592240c1030901 0x15964138ae90e5a 0x1c9c2d2868d0de1 0xdc413586cb1662)) (q (w 0x13b430b46f18626 0x378c5a786be9d8b 0x29744208a8711a2 0x21da5a7c52f0b56) (w 0x21da763c24904ba 0x47c3784ec984ae 0x297422a88271d97 0x8d47114ecd950e)))) (q (q (q (w 0x1a96352882e846b 0x802029c0530165 0x2d0c1b740b38b56 0x13bc69786168403) (w 0x8cc5dd80e101e6 0x388e0408b4c89df 0x2224767caf904b6 0x1bfc0f181370e32)) (q (w 0x2ff42784ed18d02 0x1afc4538a550c9a 0x17e416186690d1a 0x267c2b68af9099e) (w 0x135437f8ed10e32 0xeec4ac8681075e 0xd9c2ac8ce48cd3 0x19a44ba4bfd820a))) (q (q (w 0x2562334c9a717fa 0x2ff44ba8ed10776 0x3b3c6714ce59322 0x81c44483bb12b2) (w 0x3cc09887930eb6 0x295439584f301c2 0x3a7c42e885f1082 0x35bc1eb8995118a)) (q (w 0x133c4c883c90dfe 0x15b45fa8e148263 0x25d4672899f0262 0xf240a48bfd0dfe) (w 0x37444ba41319322 0x19a409889a6840f 0x71c34c413180ba 0x1e0a334c1030bba))))) (q (q (q (q (w 0x1a4c0ee8087039a 0x1ca435f84130dea 0x217c5438a5710da 0x2be234cc85d10d2) (w 0x6041d5819d0586 0x19a40e3888901ee 0x1cae37f81e30bba 0xeac0ce83091d41)) (q (w 0x120444480f71ade 0x1a1433e89af0306 0x1a64395856d0e32 0x78c37f83270c7e) (w 0x8cc1d7895909aa 0x26644ca88c50776 0x1d62395c9a7040e 0x1c623acc63f0ce6))) (q (q (w 0x1bfc16182d915f2 0x10c4040803d074e 0x13c0f184f11112 0x2f344ac80db09d6) (w 0xeec52a886d176e 0x21a442f87e50f92 0xc9c1e48d6f1d3e 0x8cc4c886ff0c7e)) (q (w 0x2f3465d8cda89d7 0x22343e4886d10ca 0x19ac203888f110a 0x15b42b9856f0e32) (w 0x2654462823309d6 0xc9c1ea83d71332 0x81c4c886ff0c7e 0x4c44d1872b134e)))) (q (q (q (w 0x2f32098c55300ba 0x295c3e484130e6e 0x3b141ae4207864e 0x293c3948b310d8e) (w 0x176454644eb90da 0xc9c52b82070826 0x10cc352472b8c7e 0x1a4c40486170826)) (q (w 0x1afc27586c70dea 0x21d44578cbb0e52 0x7c193863f0e56 0x268c44482330d4b) (w 0x135476881e3026e 0x5241dd83af12b2 0x267c4cc8995118a 0x2be45eb47378a5e))) (q (q (w 0xea416182bd02fa 0x40c37f88c7074e 0xeec4ac81e31112 0x1cdc1e48991026e) (w 0x14bc4cf8dd112ea 0x154c02e8131179e 0x4c46e881f08263 0xf644d2413180ba)) (q (w 0x4c402e85ab133e 0x4c602e899d123a 0x1cde1dd867512dd 0x20412d8b4d0021) (w 0x1bfc67185870b32 0x223433a8876911b 0x25ba39bc73703c6 0xe9a546c3bb07b2)))))) (q (q (q (q (q (w 0x19f416182e713fe 0x16642c3817d0022 0x20437f81a30336 0x2be61ec8a3093ff) (w 0x1a1433e81830021 0x19a42b687190902 0xf6443b44818dfe 0x81c13888d08cd3)) (q (w 0x120442e886914ba 0x4dc57c8669003e 0xf4c1c5814903c6 0x2ff61ec8a0697af) (w 0x10c471863f053d 0x2f5c14fc041007e 0xe2c1e9832717fa 0x238e09b8737151a))) (q (q (w 0x1fa43f588a909d5 0x159408f863f11aa 0x1bfc13d896d12de 0x7340ee8dac951b) (w 0x185c20984210866 0x13ac36386f51012 0x21d445787290d7e 0x8cc31f801f0e56)) (q (w 0x4dc0a48af90cd2 0xe2c5fe832703c6 0xf4c193829f07a6 0x1cdc4718a8d0716) (w 0xe2c1e983bb026e 0x5bc08f8478853f 0x7c08180651d1e 0x138c10b8a508cd3)))) (q (q (q (w 0x1cde13f86db189e 0x2112471c6ff1092 0x60412f819d0e22 0x19a4471801701ee) (w 0x104c0e381cd03ba 0x2a9c2fb8b4f100e 0x258c4b4832712de 0xeec1a1835512be)) (q (w 0x21da334c38b07a6 0x62471c42b1afe 0x238a546c1811ce2 0x16642c38a8d0c9a) (w 0x19a40f18ce3111a 0x161c54646698dfe 0x31423988790b32 0x14bc25a896908c2))) (q (q (w 0xeec37f86050cd2 0x31602e8553053e 0x9bc5808dfd1835 0x2f345dd8a4304e2) (w 0x1f7c3f58a711b62 0x18fc34c84970f86 0xd0c1c583d3064e 0x25b44b48461899e)) (q (w 0x9ec4af88bd12c6 0x1a6424044b58776 0x288443c82330c7e 0x78c1c583d313c2) (w 0x7747474669864e 0x210452b8a430826 0x120442e886914ba 0xe2c4f4885b003e))))) (q (q (q (q (w 0x28f473a485b83c6 0x18fc2308421084e 0xf4c334885b0466 0x236a230c3270686) (w 0x29cc35f4669968e 0x12bc25989fd1bc6 0x20c2c38018895f 0xaf4750819b033a)) (q (w 0x6046b783ab0586 0x118442dc6ff01ee 0xf4c25a8669095e 0x21e2230c3430716) (w 0x78c42d82330d4a 0x236c4f089691442 0x314230852f13fa 0x1740a483bb053e))) (q (q (w 0x3161c583d30aa6 0x320a14fc3d91315 0x188c3888ab10186 0x11140328af31d76) (w 0x190c2fb8aa70206 0x1bfc39b887a88c3 0x97c6548844895f 0x12bc42d8017030a)) (q (w 0x12be6e885f708c2 0x19cc11085ed0c35 0x1fe41e2863f045e 0x378c0968453103a) (w 0x1fac538886f1482 0x262431f84970f86 0xa7c4c2852f095e 0x25ec4bf8eb51316)))) (q (q (q (w 0xe640628dd11182 0xe2c1e9855300ba 0x8144c540c58262 0x5c60828170840b) (w 0x8144c2852f1c19 0x71c0e681dd02e2 0x295c19383af0826 0x2d5c75388ad1062)) (q (w 0x1a741358b2d023e 0x1bdc39488af0fe2 0x31426a838b07a6 0x21da062c1310aa6) (w 0x5c64b781e3111a 0x12be0f1888d0855 0x101a25ac67502e1 0x251c44781911796))) (q (q (w 0x9c4649816f040e 0x5246b488d1023e 0x16a4258838b07a6 0x7c19386ff0b5e) (w 0x2ccc3c141918206 0x29940438bcd0d26 0x21b43b788071152 0x1fa43f68a5d0fd6)) (q (w 0x2bf403281910bdb 0x27b41b681e310ee 0x3a8c4b78a3111ce 0xd542d785a90962) (w 0xc9c1c583d30776 0x4dc25a83d9026e 0x6461dd855300ba 0x293c09980e11775))))))) (q (q (q (q (q (q (w 0x104c04388090f26 0x5bc10381c710ea 0x35a4468811f04e2 0x8cc1c583d30292) (w 0x1942f683270c7e 0x223451082330c7e 0x216c6d48879003e 0x236c4f0896903c6)) (q (w 0x154c02e83270322 0x16ac2d785a90962 0x4ce1c583d30776 0x12e20c8c6d91aad) (w 0x4ce06281310266 0x16ac6e8829f1309 0x32a062c133018a 0x293c4688bbb04de))) (q (q (w 0x104c403880914ba 0x7c4ff81c71b76 0x78c6d388970016 0x19d450b83bb12ce) (w 0x277446b8149026e 0x37444c18a19064e 0x259a065c3d30716 0x9fc1dd889710b6)) (q (w 0x12ba099cdd11306 0x18cc1dd896710b6 0x17dc32184610266 0x2eea099cdd11306) (w 0x5bc07a81c71566 0x234408f812d04de 0xe2c1e981491ad2 0x1bd46e786bc81eb)))) (q (q (q (w 0x17641388b33039a 0x36c415084130e52 0x201c45484971976 0x1fac436876f0faa) (w 0x3d43f487ed14ba 0x369c44b801f00ca 0xeec4b381e310b6 0x4cc50b82330c7e)) (q (w 0xc9c50c80cb1426 0xe2c1e9855300ba 0x260c4fc89dd11ae 0x32e09880c51ba2) (w 0x115432381910a45 0x28641dd896703c6 0x16ac5098dd11306 0x154c02e80cb0b4a))) (q (q (w 0x37444c140cb818a 0x3b3440340f5875e 0x32c07a84d48263 0x24ca062c3a3018a) (w 0x3160628553078e 0x3872065c1091849 0xefc26a895915da 0x222207ac8c70766)) (q (w 0x3d44ba41338426 0x1742a98bcf077a 0x4de0dd818681eb 0x1b6c1d383ab09ba) (w 0x38741af82150426 0x3d406241918dfe 0x816102898481eb 0x94417877b00b1))))) (q (q (q (q (w 0x87c27b82a10842 0x8141b0835f01b6 0x130c25f811f04d6 0x1a3c35586c90dea) (w 0x177c1b8836f0966 0x2cc435f87290166 0x2a1c52a87c310ca 0x2024405880f14ba)) (q (w 0x5241938413100e 0x15d41c583d303aa 0x104a102c0dd077a 0x262c4c28eb50262) (w 0x9c41ba413187a6 0x178c2618c491a5a 0x3a9c2d785a9147e 0x2bb4764835e840f))) (q (q (w 0x1af4339896f04ff 0x28c465a82070ba2 0x183432389ed191e 0x2974375863d0b4a) (w 0x20343ea8807150e 0xc9c209880f10ca 0x81e0ea838b07a6 0x15d410386471445)) (q (w 0xef409885ab0dd6 0x16ac2d2838b03aa 0x31407a80dd040a 0x38464240c58aa6) (w 0x3d665f841281bb 0x4c66b48bad0589 0x1afc39486f51b59 0x36b46ea8726840b)))) (q (q (q (w 0xb161dd8938840f 0x75455286c91d51 0x31457043758aea 0x11e446a40c58aa6) (w 0x113c60786be8747 0x191c62786370d1a 0x64400b8e1c88c3 0x31606283908323)) (q (w 0x37045e186791089 0x37ca257c6430bee 0x115476544b5869e 0x11c429245d195d2) (w 0x17b61de891c88e3 0x2eca306c5ff1505 0x42c433466989ae 0x24cc306866901f6))) (q (q (w 0xef43898b1d09ae 0x19a62a980c5163a 0x246c0ea8eb50825 0x2a1c2e8898a8d4b) (w 0xf4c352880714ba 0x135c02e866912ea 0x7c40628553163a 0x1746062805d1742)) (q (w 0x13ec42d84430859 0x2faa27dc06917a2 0x2bdc4fb84d90d0a 0x247401a810700d2) (w 0x13941dd8959077a 0xd6062855300ba 0x295c44383ed092d 0x18fc30d887510de)))))) (q (q (q (q (q (w 0xc9c5aa827b12da 0x22f44af896312ca 0x19f4245427b92d2 0x128c03484d909f6) (w 0x2f4437f85970e32 0xfb41dd827a87db 0x10c438c866b0946 0x1a45e8859709b2)) (q (w 0xeaa13dc6ff07a6 0x24a209bc3a7026e 0x160416187190d0a 0x1bfc26c84db026e) (w 0x122c6d183768917 0x371c07d886686ef 0x122c30683770a0e 0xeec72583bd1266))) (q (q (w 0x17401a84b904f6 0xd62e880c50aa6 0x6ec202830d189d 0x262c30886610756) (w 0x32a459a84a30d12 0xfb436c84d90e32 0x1bfc0348bd10b2e 0x1cc029427b9742)) (q (w 0x15dc6d6882b0eba 0x4b40978c490bbe 0x1bd4349832704de 0x1afc1b783710de6) (w 0x2a1c4328b3107b6 0x203440781d514ba 0x9ec352891b100e 0x25ec4bf85ab07a6)))) (q (q (q (w 0x2e844c289751182 0x255c6868af680a7 0x1a426c8dd10762 0x2d84511407389aa) (w 0xecc1d88918825f 0x29f412b886683ab 0x246c0868af106ce 0x135403981d50766)) (q (w 0x154c02e803500a6 0x7c201ac5d1018a 0x31402e80351742 0x2d41f682c4806b) (w 0x24ea029cbc106aa 0x3142a980531742 0x154c5e7805d006a 0x14e66080c4806b))) (q (q (w 0x2a0a039ceb913a5 0x135c03940b58c02 0x75601a8553018a 0x1c4c26b860d13a5) (w 0x75407d810b1102 0x3145d08979163a 0x1afa0eac0350aa6 0x297454388d11852)) (q (w 0x228409b41f18db2 0x164c49083c112ba 0x136c26c86d70b2e 0x10c4335861a84f7) (w 0x9ec2868473058b 0x274c31f81f110d6 0x1c44286427b8466 0x2a9c32184410a92))))) (q (q (q (q (w 0x18fc162437793a6 0x21b43898bd115ee 0x9ec4d58b5f114e 0x154c1bb89d10466) (w 0x16ac4a08993018a 0x389401a81d5139a 0x19e453a427b80ba 0xb164e9864315e6)) (q (w 0x2eec3ed81f113a5 0x36c27f82c513a2 0x16ac4a0899304f6 0x136401a81d5139a) (w 0x75602e8e25018a 0x199416382890c69 0x164c63d8647074e 0x7c626c86d70db2))) (q (q (w 0x1c64251861118f5 0x1b5c4e981f10a1a 0xf744d583c909b2 0x85c62741f19326) (w 0x274c1d38719166a 0x7c408584fd1102 0x7541e483dd1356 0xd402e89930aa6)) (q (w 0x31426d86d70db2 0x7c65d0897883ab 0x75601a80c503aa 0x42c440860d0e25) (w 0x1a44e9807301f6 0xd42a980c503aa 0x14c062803503e2 0x15647148366806b)))) (q (q (q (w 0x28aa029c92f1a56 0xd601a8553078e 0xd2034c32f1d05 0x366c0a340739586) (w 0x18c0818e0502e6 0x1ce2a9807280c7 0x31625984b10d7d 0x35ca07dc0e11a69)) (q (w 0xbbc256410b81e6 0x42c53484f882e7 0x12b20eac0f3086a 0x7c620985e305e6) (w 0x178a13dc5af1789 0x9ca0b9c41302e6 0x19e431042898412 0x366c49642c58bf2))) (q (q (w 0x122e6cd89cc86ef 0x21e2258c1bb0809 0x261456385c91572 0x20e430c84f08967) (w 0x6dc2e244b990de 0x13ee26c8dc8836f 0x9562fc867904a9 0xdac13785e917c9)) (q (w 0x7340ee8df289ff 0x295c3f8841311a2 0x15bc2774549870a 0x15de1ec8a3889df) (w 0x2841768c490d2d 0x47c0b78c9303be 0x207443f845317ca 0x12042d685a7010e)))))))) (q (q (q (q (q (q (w 0x21d44478cbb00ca 0x3842a4884b10d2 0x283c4fa88ef1776 0x18fc081801f11e2) (w 0x28d419382330a5e 0x2ccc6f941df911a 0x234452182a1025a 0x21043b7880b11aa)) (q (w 0x1f6c3f087df14ba 0xe1450789f503be 0x8cc31f8327003e 0x4b6297888d146a) (w 0x2a24436857309dd 0x21fc34b41df9086 0x13be2d380871892 0x21944438cbb0902))) (q (q (w 0x1f043e387c310da 0x13fc14e44818a5e 0x38403281df0902 0x283c4fa88ef1776) (w 0x28d4119863f003e 0x289c267852f111a 0xdac277851280cb 0x21c43ea829d1976)) (q (w 0x1f6c3f088410ede 0xf441e7840f00ca 0x289c29784cf025a 0xc9c31f82330aee) (w 0x28d42a9806312aa 0x78c42d884f111a 0xebc49b89731382 0x27d447783bd0776)))) (q (q (q (w 0x275c1c28a2f141e 0x1cc50e805d1352 0x25cc1f689c080c7 0xef41dd83af126e) (w 0x1cc031854b13ae 0xefc4b9405d80ba 0xd84084884f15da 0x263c55c8dd1126e)) (q (w 0x17603989d700ba 0x189431084450bf5 0x17451d40638c9a 0x76c2f1405d80e6) (w 0x196219848d1212 0x1bd42d48e9f0e51 0x235c20a88b080e7 0x2d74480412d8082))) (q (q (w 0x77e212842113ba 0xdae37a85a90e51 0x222c33e82c317ed 0x16642c38a8d1822) (w 0x222a1f6c1e30dfe 0x10965fd81a30102 0xb9a240c8130871 0x161c45288b70cfa)) (q (w 0x9ec0b9448d8b32 0x22466f8dfc82e7 0x1d6c3bb879300b6 0xd1c1a48b5d086a) (w 0x1bcc40b40898da2 0x16c30587771122 0x9440d44ef96ba 0x1b441a3834916ba))))) (q (q (q (q (w 0x152e1048bbc89ff 0x1a543c345818046 0x1bcc39487270b5e 0xdac2bd88530ec6) (w 0x22604484fe8af7 0x32542bc85570e51 0x28c21a89c510a2 0x1b444a2849116ba)) (q (w 0x2ee41ae89a10d96 0x238446f89e51402 0x24bc1d789b901da 0x1b24379870289ff) (w 0x7c60f887268aaf 0x17263ad877700b5 0x32da2e8c3470692 0x3764533805b0242))) (q (q (w 0x58c5bf82390452 0x76c29a839301da 0x2a1c2b584ee8bf7 0xe4c0b185fb100e) (w 0x8e429a80ed03b6 0x202c43080f489df 0x3d63cc879d150e 0x104a2fdcdad0e4d)) (q (w 0x22bc52b87f117aa 0x1bcc1e986950e4e 0x2974139836e8c03 0x186659981628c1b) (w 0x3a1413d86c903e1 0x3b465c81db0726 0x2b41118a668c6b 0x8c74285e31006)))) (q (q (q (w 0x19961118cdc8c87 0x8c076823300ae 0x1645e684388cd3 0x205c41587771032) (w 0x1c9c36486f309e2 0x9ec2f184bf1b5a 0x29543e1886500e6 0x2024405880f150e)) (q (w 0x1a5e1938413100e 0x80c608807b1ab9 0x1c6421286850cfa 0x1bfc0288a4b03c6) (w 0x1a5c0058c8c884b 0xfb454688f51116 0x3cc21285990b0e 0x22c4480890501b6))) (q (q (w 0x23cc1dd88f703c6 0x3a22352c6ff077a 0x12b42f14737949e 0x104c67e877b84f6) (w 0x202442f88a71bb2 0x22c448086a50e6e 0x293c4368c1e8d4b 0xc9c31f84131012)) (q (w 0x1e4c6fc88f48f27 0xb6c0cf82030176 0x60c1d582d905ae 0x1a1433e80db1822) (w 0x1c64212890f0cd6 0x292c352856d19c6 0x135437f83bd11e6 0x1741dd88f7075e)))))) (q (q (q (q (q (w 0x130c43485e2884b 0x3cc19386970a92 0x6d41d2454981c2 0x68403d82db0406) (w 0x30440dac1831c92 0x1bfc38c86850cfa 0xfb42a488f48d2f 0x241406d86970ada)) (q (w 0xef447988b11202 0x81a2a4c3bb11ee 0x5cc2d786a58ae6 0x3764209832b197e) (w 0x2194405836f1972 0x1f7c52e8a870bde 0x15245dc87db0fc6 0x241421288fb0686))) (q (q (w 0xebc26a88b11202 0x16468d417380ba 0x29943bb87670f86 0x18fc6d68817105e) (w 0x1af425c888680b3 0x19603284bf0ce2 0x22bc13687c91b61 0x2a6c41780590ece)) (q (w 0x13443c688ac80b3 0x16437a85a900e6 0x22c4480890500ca 0x329c02c426d8c7e) (w 0x1a642ad87d50baa 0x5e4136885d10c6 0x204487819b0c7e 0x23d4329888b111a)))) (q (q (q (w 0x16641f68c11151a 0x38434b8e490ada 0x240448280db01e6 0xeec47b81e31162) (w 0x71c37f83bd11e6 0x16620881dd039a 0x16642c38a8d1115 0x1bfc0f18ce3111a)) (q (w 0x16a43388d2e84db 0x21b4275861b0c2e 0x13b44038809150e 0x240448281730826) (w 0x38407983591162 0xfb447a863f064e 0x9b448780db0d2e 0xeec47b83af09aa))) (q (q (w 0x38602e83bd11e6 0x186c212c6710409 0x174c3958875115e 0x7340ee805909da) (w 0xfb447a863f01c2 0x36c1ac80f30d2e 0x243c4588901120a 0x23dc1d784d504da)) (q (w 0x1741de88f30776 0x20bc11a876680b3 0x16a436783470692 0x293c43684eb06ba) (w 0x19b44038809150e 0x18fc3c984130ce2 0x2b0c47a40e1864e 0x24140b9852d01c2))))) (q (q (q (w 0x9b448788b11202 0xeec47b83af09aa 0x16402e83bd11e6 0x8146d68bd281c3) (w 0x2214453806500e6 0x22c4480873710be 0x19620881dd039a 0x67c039c2db0755)) (q (w 0x1a1433e8c110306 0x1af2079c6ff0e32 0x1cac44788af084a 0x7c03285d30bb2) (w 0x2a3447a888b0c7e 0x15b42cc858707da 0x7340ee841101e6 0x240448280e1038e))) (w 0x243c37f81e31162 0x23dc1d784d504da 0x1741de88f30776 0x5980b2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257819062239384),(2,974901),(4,1338767792904755849467804898082820),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,1140924421),(23,315817929674921976922263486432884707467296),(24,8707854109071897698437),(26,76775054551657472173531254),(40,1126002723462176941),(41,8264956591673061408796),(44,1557204807059223438914139796286140081103279138724118822936),(45,1188972292932182020),(46,1144037463540572278),(49,1062975417147867270),(52,6899870508621260685452),(53,139653614125096),(54,102815679930525),(55,756688309946753156),(57,9224439492782410907789),(60,2787889910604369205882404728529762579614146693),(62,9334975827192111595665),(67,7971868418978875625020946746196004),(68,17678402775826014440638397689032995459311229828949985934254086),(70,14942214005766452543494),(74,1139539363417579677),(78,14647376870953231564823),(79,272378243665865460694275981344),(80,95668115996806),(89,106390158035979087915786269),(90,1139539912435392675),(98,210015244378174),(101,99517413400709),(105,117658147291287),(106,139654889914487),(110,12544200349672429494291),(113,693273020434064477219677478917),(121,626464157698342717977940656152),(122,5699671564716017385612122368966688),(125,12544182333623511719955),(133,93091014735466093991051269),(142,42208120870463230253684446949348278425),(150,84632629477111769116090375),(151,14362550358),(152,767592647755690459857965998133),(153,6715385049086065410102),(154,10256777044239291965458),(155,9224353924389289558162),(156,58337570702943275355152518),(158,11342643257),(160,1603346895064113193),(161,819742003801809042),(162,963857191877664914),(163,963870386419851410),(166,90678180443985650374705164),(167,626469296887594293143093444636),(184,76473044624326331236237356),(186,345765603100845316019676319616147666444438),(191,1053962173263708200),(194,120409074008211),(200,76472491032849636998193286),(211,12986944727638819987479),(214,13134563722822712401961),(215,34897455101275552323140190044093742336648392548358),(218,344405138247169364188702636183750532333716),(219,1144037465621479585),(220,619040749883653766340439982237),(222,9445872497403776942124),(223,8117540287062857556101),(231,693273020434064475570141560849),(234,250091696476507745731731668997),(239,12544740816812287483957),(241,102815948365981),(246,869290396399902854),(248,157163363504351362054899922506974568148296856426425122912150470662),(251,139652339499127),(252,1013416029299327112),(253,1013416030708703366),(255,1008911880453062808),(256,7748648029807043737514206829142054),(258,63473212956931658525613687957230845958),(259,4259615215969683404606217514387188813565919238),(263,124825317342716425280978979),(268,139104999973021),(270,846786653429897556466059370521),(272,732891937394538163725098360867),(278,732891937394506636878170759173),(282,107598235323386772274356229),(285,139103724904663),(287,314473646569911887250244223026),(289,9335052420824927002781),(298,9335110974768183320709),(304,1026919682631073957),(307,1044930232648343685),(308,1126006022265561242),(310,76473007541679302886227992),(313,1324083581899038754),(314,13134568224772870971428),(315,6494042136800291741832),(316,70124781871093701105991844),(317,106390158035981836896182303),(318,102816619552937),(319,126455985315986),(321,6899798442230055862412),(322,1044962120432017571),(324,1324083581899038757),(325,1035923583082487970),(326,1035927981531652258),(330,1157531219388539030),(331,1035911481004564505),(335,14429880372),(339,15975132598552018321428),(342,16912818262),(348,15768827496442123310264593983873584913044992463107832351424518),(354,1139539913912131748),(356,9445602263283052814470),(362,1144013822497103998),(366,8134127695808088988408676331569188),(367,138551351525429),(368,130869798934401971676061721),(382,128452426897000134244384806),(387,9224407969235226517672),(389,131403183644834),(392,272379452591685075323450630176),(393,11437260579666835849238),(413,13577290084189758423057),(415,1499271),(425,126035018231857714397929491),(437,14093884494344469831742),(438,1035953270700711973),(442,30076359562836554577452125031647133725),(443,92919202234396),(444,12752183431),(456,12886155328),(465,21103887997605737578865980822251806742),(470,76772582480766219212824629),(483,1892568),(492,1892567),(493,14093884496543493054526),(499,1582186424452580546205703156662278),(501,869299743993495686),(502,626464459929797626583036657688),(503,8412670144302153113621),(506,9445881510102939951297),(513,7527113843724837322886),(515,4103509997918718048664726944687801635594027014),(522,84628386424216047893815318),(532,887298196832829572),(533,109412279795844),(534,950348591616016516),(535,1022406185653944452),(539,1135035763789561884),(540,1459221259950268420),(547,1053968221517553861),(550,1026937276964839556),(552,2576128491667399616552897576304646),(553,2670663),(555,15436792007),(558,869294795788623926),(559,17114833065),(560,38386042613894351898987244831969525822),(561,8560266639634079228068),(567,693273020692386448246155976724),(568,6288096687799387845233118347198519),(569,139104060407995),(570,127008492937366),(571,262473514794756239832709087236),(572,770037092184147794407211909142),(573,923326993851793540),(576,1769969634238832644),(577,12986944728738331992096),(578,986377388634980484),(579,1058434982672908420),(581,105564458369088),(582,5131996863301205069927726330249300),(583,1892565),(584,12544182333624451440660),(587,38365834218829891611042977547306936735398860554246),(588,128452353245149422426816524),(589,70126110225840184721735812),(597,71334482607099957166186636),(598,4259615215969825411185515176203802978713583622),(599,76776124638487670919970984),(600,9371810785588483047579),(601,963863239258193972),(602,1582191373794627735529869023510532),(603,1445786879274057776),(605,8191345281056015605917),(608,12885606464),(610,7464194160627913785294440037072912),(613,123159329734800),(618,1523770),(625,981902380739747986),(631,346330932398094137545587912089422883591788089899017470702249895155992931888156020128906084358),(637,1139531116745236628),(639,10547014342345741859840689100010558778157152716690356335774594474669473817),(650,130857387704535),(651,12618104422856315822087),(652,15436800193),(654,1026919682362613907),(659,118761685926023),(667,118211795853469),(669,1040449725718257817),(677,12961311734124079178390182511727738884),(679,3285291),(683,6896333739189557586634237987225620),(684,12147990675),(685,15237582615369187237914),(688,1153061707172241598),(690,628949106344103781104203817110),(691,15436423254),(692,963886882651070610),(693,945861755995310209767865737278),(696,106390158035981287140098077),(699,17047412862),(701,34894767849224809829286400401946321803053841383430),(702,1053966022695624867),(704,12961311734124079178390182511727738889),(708,68915450214100051573244036),(711,76776124642992372139655366),(719,1135030266232471708),(721,1044949476047913029),(731,17249067104),(732,12913288357382577635358),(737,1008928926708973726),(738,1144037465621479582),(739,1144037465621446814),(740,163420175698326013180670689284),(744,163424105334528138423415390212),(749,7748752016770343704972942597906520),(754,42706013458937791491478316401236033688),(756,2619734914735068463108),(757,14429650968),(758,819740898450915381),(759,3514709),(765,519972560624373210409929033259287190831110),(768,2576158205854197497238908830081056),(769,1053968771944571042),(774,68627358602992345217600513333105328162),(776,130307900031163),(780,53174799123982751630315138060889784337),(794,19184980911510672061362888591835286499896966067331529024151558),(801,17678402753376892571974063290326065330267831689509354822885385),(811,141304290852960),(812,16913326166),(813,4605269957576641661647759859619637851299495942),(817,77380661294717442215755945),(818,254427340393145395845284806529403944638436015444377604),(820,3791246477267991718799575518083596439070515206),(823,8523265057397478129798),(826,9371986446866886082728),(827,619040749846836848183785922722),(835,76170960671323168414474373),(840,12482682909),(843,42041379171200835079528178246426460184),(846,11437553315291949621286),(847,8707655931444424056965),(848,131407344877742),(849,139654017663150),(850,285857938220849642121635903882131191138301811840122886),(851,12544200349672429264915),(855,1384537),(856,1144042962843959422),(863,1720444884026638398),(866,105563317280821),(873,15790962431127678763058),(886,9445872513900009537727),(887,139103792013465),(888,4259864321440170894865914772286949829743403030),(896,1148524019731210374),(897,6896281737547621393248951015276564),(901,314466089639728555113471746068),(905,105565599793205),(911,9445872513899068489756),(918,139653010940059),(920,636378257774015594384877731990),(923,1032469801304868079467978063892),(933,1148522371134759059),(939,14351864145614343290884),(940,484611277894538918147623594982030501584937),(941,14499438098204019703812),(942,14647012050793696116740),(943,1582191371073917402547305542893572),(944,9445602261084298018950),(945,14794766178158820032578),(946,14610172612439680614406),(947,15089733908562725355524),(948,15089787958356128956422),(949,1040453574143393942),(950,99517144998021),(951,3481897),(952,1482773),(953,3547417),(956,3252489),(957,2341916595716149622544686131298474940590636740766781931526),(958,3219725),(959,3285261),(960,14351918195407746891782),(961,14462598659850004201478),(962,15827743286948316454924),(963,14794640053176776130566),(964,75566497797548500076421282),(965,15436816583),(967,126035018195834416413818922),(968,797232802361991302),(969,17946626627417278626491726053383602196),(970,3252503),(971,1744480360882367976155257424183302),(974,3449113),(976,3514649),(977,1013430876733325508),(978,3219739),(979,127008760971375),(980,3416349),(981,3547421),(982,15385134061506068627506),(983,9297974259800998125717),(985,23575750763104378258849801),(986,3186983),(988,138551351279669),(989,2679079),(990,3350823),(993,3449129),(994,2109509264084285687177835008262164),(996,3547433),(997,3219755),(999,17181745368),(1001,3416365),(1002,3481969),(1003,1582186420220897410657437207363590),(1006,138551351410741),(1010,3547445),(1011,2547993),(1016,3547447),(1017,3383611),(1018,3416379),(1023,1338797507697086627684096847953924),(1024,3350845),(1025,25692736069540179337207812),(1026,138551351525556),(1032,12544222866021097381913),(1035,14499618272979467206722),(1036,3252549),(1039,3252551),(1040,14093884496544902135855),(1041,562184855952679710558459824544648662810688),(1042,139105000063169),(1043,1040453574210543766),(1044,3252585),(1045,14610298737421724516418),(1046,104465886945443),(1047,15053020595190753755202),(1049,76775054659769703767113875),(1051,2793753),(1052,3449173),(1054,8707655931444088512657),(1056,3383639),(1058,129757876101284),(1060,774708206148550700),(1062,756693807639068712),(1063,1144003375592931454),(1074,3514721),(1078,3416421),(1079,3449189),(1080,3481957),(1083,126454710026372),(1084,963859390498111574),(1085,810737003167514676),(1086,76776124665503221772820606),(1088,864780198695960640),(1093,729666712316706840),(1094,9335083928427649278085),(1096,15237560108916392214578),(1097,138549337931908),(1098,77380624540873864767701020),(1099,954852191243370580),(1100,12617996332616766644249),(1101,15101239489),(1102,70125962651879894840049796),(1103,10330573028832560971783),(1104,65893984305373307922112576),(1105,9372085521654668328988),(1106,1053962173800874068),(1119,2576106206328656309979313431003161),(1124,1153061709319815390),(1125,15637839924),(1128,93696104730989123407880230),(1129,963875885588340800),(1130,93696104730989123407880214),(1132,8412471988114417819676),(1138,121510733242538),(1150,12581116359116990382112),(1153,97019543903250137147949076),(1155,17248010336),(1167,1148557009174143198),(1170,123314455468337336381194306),(1172,1053962173263609884),(1183,140202900865211),(1186,75564763632451740893315206),(1187,9224214298506116071558),(1197,17181761749),(1200,62870636635070970534658181),(1202,1053962173263740972),(1214,972895729294188692),(1216,1148522920890466438),(1224,837769594772398143),(1227,1153060607123234942),(1229,105015240040582),(1238,76775054659769704774033558),(1239,1053962173263822902),(1240,874024055004490868137346400288),(1241,869299743725060230),(1242,954868686601748533),(1243,7010587004059828691102),(1250,14647012061241271173124),(1252,869292046472691846),(1260,8043699254927503499411),(1261,8191345281055680061594),(1263,2548021),(1265,869290396399935622),(1267,76473782494107423908298796),(1269,137454658732236),(1271,554626153516774707917492453380),(1273,37887541377321827859103476480848560132),(1275,1130524467246309524),(1277,9445602264932320256134),(1281,1067479020399337635),(1282,1139541012483776675),(1284,869292046204256390),(1286,8523364142088851890310),(1288,126458199982199),(1311,12986944725439058542621),(1313,6937351636592926365221033232228383),(1314,16980598910),(1315,103366736637259346346434585),(1316,52594619603403980974112900),(1317,1126002723462045853),(1318,12148121769),(1319,3416373),(1320,1126020315916615837),(1321,2150158270771006118228631549427716),(1322,3416405),(1323,3547457),(1324,2109531549725297279084583350206496),(1325,1026915284316102803),(1326,3383607),(1327,2629943),(1328,137454121869459),(1329,17181614233),(1331,23575750763100529028571140),(1333,17281748935912820717339926705188552712),(1334,9335106465120168443968),(1335,137454121869525),(1336,3449175),(1337,3137879),(1339,8117409651884117090444),(1340,38386973832960382882734105),(1341,1139548160517644445),(1342,14295670931),(1343,106390158035981836896362528),(1344,100065961246871),(1345,139103389237435),(1346,96717644530288697490612249),(1347,3383679),(1349,1130533264211386532),(1350,75565907425167600715538579),(1351,972895731307823254),(1352,8191345281055680061597),(1353,11843246595068828188704),(1354,1040449173949014168),(1355,8302007727800892956829),(1356,963870936712544402),(1357,2150158270771006118235229424582662),(1358,2393542229418190921537392270819348),(1359,115457101795695840444506167),(1360,17181630677),(1361,2548009),(1362,2576168112700238546999185020272672),(1364,141300197654580),(1365,141299324289076),(1366,954858789118541908),(1367,139103791751321),(1370,1876184),(1371,1153060609606852781),(1372,12147957907),(1373,1062977070777532579),(1374,1144016568389738549),(1375,12544177830023884120084),(1376,1900697),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,141301472280660),(1381,959375033398083718),(1382,17181769943),(1383,128658297274572),(1384,579421832369809290518511001762),(1385,16845856894),(1386,117659959255191),(1387,1053965472738410592),(1388,137454121836691),(1389,1044961022799683748),(1390,16980443329),(1391,9372085528807870210174),(1393,554663635604186041877978603668),(1394,1745065),(1395,1062977070778040533),(1396,1040450275608510614),(1397,1148520721598955670),(1398,12148121763),(1399,1139537714687156397),(1401,1062977070912282820),(1402,16980312257),(1405,138550546104385),(1407,140204712984792),(1408,217903139613411998060121235461),(1409,106115422937238),(1410,1144041309146636312),(1411,15101075625),(1412,102266124640309),(1413,765076263939606970228950638612),(1414,8006711177442403483794),(1415,1843369),(1416,1022438076189417620),(1417,1040434330542137494),(1418,140200283398294),(1419,16118796210816062383851914162965127193),(1420,141301472829524),(1421,9335025397028340801693),(1423,1049434381964599461),(1424,7748355875957919997769961402007614),(1425,9408979025751650787518),(1426,70428452361209934345855129),(1427,693275741697817784297118154772),(1428,138550947881005),(1429,140204713132252),(1430,11437553315291949621270),(1431,139653413519479),(1432,1720444882952634419),(1434,1144051760346538171),(1435,13577290084191100739601),(1436,968379483067777063),(1437,14352044320389790793794),(1438,1765440743830511650),(1439,990910679573217485),(1440,9224214310602019152016),(1441,14093884494345342009395),(1442,120960709206164),(1444,127008962699430),(1445,15503532185),(1446,9335110950025413558412),(1448,693275741660924309344107044884),(1449,1044961022799282309),(1450,139103993372892),(1452,8707786537483153735837),(1453,1153060607593390253),(1454,102761941677051505598177305),(1455,14093884482798926413883),(1456,1892505),(1457,118210252169369),(1458,3122224120148755144278218918196238449356472324),(1459,17114603673),(1460,129757741858980),(1461,17181745377),(1462,102762273731958381172138013),(1463,17181745321),(1464,16980385945),(1465,2097305),(1466,2097367),(1467,140754535039062),(1468,1032473428561955796012945842181),(1469,127008022798489),(1470,17181630633),(1471,693275741587177865995402526740),(1472,139653413257335),(1473,2048741263435771121737145893683208),(1474,2109531549725297279084583215955976),(1475,17114833049),(1476,16911966267),(1477,106115422937257),(1478,129757741859012),(1479,139105067114701),(1480,257522056795314166893839196185),(1481,123314344747336099095494722),(1482,127006345191593),(1483,8707786535833684967581),(1484,16980386008),(1485,2097377),(1486,17181761752),(1487,14295670941),(1488,14295670937),(1489,125908847075538),(1490,9371810779537410039833),(1491,106389051208817216625811481),(1492,139652339515511),(1493,1031448572636504228),(1495,93694961032856553415655449),(1496,89466672332408328712167432),(1498,15101255873),(1499,6896781864114308599321605406228500),(1500,11363446581224343371796),(1501,11363649243207575085076),(1502,1582191373794443236556237485244420),(1503,12544339963460102823956),(1505,9371999959316109738182),(1507,86871083368495),(1508,93696104703966975753502742),(1510,89464237146016167670128648),(1511,1144052858851360960),(1516,1044931881915957393),(1517,314466089676631061455932989460),(1518,76473302856242410617045036),(1519,797232803100295327),(1520,583960435153454624953173952919534204821524),(1521,837765198806908986),(1522,103367511405016791560798230),(1523,17181745367),(1524,1071983719337091241),(1526,1044953874766020677),(1527,1053967671761666148),(1528,783714856385847430),(1529,1135024762365157471),(1530,1126020316118081693),(1532,1040453574210543826),(1533,463042169349179571497212215443),(1535,121510733267131),(1536,1026915276597567525),(1537,262470492258846274375257702404),(1538,139104999932097),(1539,8707908163811694452905),(1540,8412471985915394564120),(1541,1126029112211103917),(1542,129205368479917),(1544,1053962173263577112),(1545,106115422937254),(1546,8670987623278172209315),(1547,120409275457693),(1548,1126004372998037667),(1550,15503646889),(1552,1071984270166999255),(1553,68626101373420936270873794360755544146),(1554,99517413359749),(1555,102266125385793),(1557,7932942211147155800211),(1558,3023145),(1559,10367507069172064059424),(1560,93998336303003415255498774),(1561,9445872497404179644460),(1562,1008905833675489324),(1563,421969742677092898114105378711087295365124),(1564,12080119860),(1565,14496301120),(1566,319780864324141062),(1567,131407546204334),(1568,1720444884563222575),(1569,77078245444444386833711255),(1570,9445872497405522714708),(1571,1008924525172277344),(1572,262472608100405034160608231430),(1573,7822284277342989131801),(1574,815240603533221912),(1575,130857387704486),(1576,102767181178441356223422489),(1577,65289927305006456155340949),(1578,140753059455191),(1579,1040449725382819976),(1580,17181761751),(1581,1008897586063212630),(1582,1008892082800304153),(1583,9335115478367811109028),(1584,105564995911839),(1585,693275741697817789794676277265),(1586,17181933783),(1587,1022439175701061830),(1588,141304223744064),(1589,1040435979809480854),(1590,2097381),(1591,102266662387777),(1592,1482789),(1593,1144037465016688736),(1594,1062977070778040453),(1595,2576128492272046993798200480104454),(1596,106389051190801168849281056),(1597,1053962173263904832),(1598,1053962173263806516),(1599,15637938240),(1600,111229698818212720385261616),(1603,118210856222784),(1604,1900759),(1605,14227783764),(1607,1876183),(1608,1035928530884796566),(1610,119688341966159519812812806),(1611,2810137),(1612,19608080564318087995829644182501376020),(1613,963857191877664917),(1614,15385021453372368330777),(1615,963870936712544405),(1616,3969935579210124275924335878846167041876238372),(1617,107598382910851810972770345),(1618,945850874408379425862156034100),(1620,9335119980317432512564),(1621,8560257631886142144576),(1622,104465886920727),(1623,129757876101325),(1624,1324119316966465570),(1625,14093884494344469569567),(1626,13577375654233758277680),(1628,12544222869320035377172),(1629,1603340298196131876),(1630,272379452591685075323450687520),(1631,7748752016769568874162902570246176),(1633,2064617),(1634,2064470),(1635,138550613172381),(1636,1892577),(1637,2064609),(1638,14610312254268725903426),(1639,569517102022847943322591494295),(1640,14429782056),(1641,1720444884832141391),(1642,815243894483910684),(1643,815243895893352488),(1644,99517413433477),(1648,12544213862120780636180),(1649,1139548160047939757),(1651,1531272257522393108),(1652,2190757758042249769719333323456529),(1653,17114529985),(1654,53839737680053527868115015603807658009),(1655,1585320401054588960),(1656,911213333151293993681112391721),(1657,911213333151244450786676432937),(1658,1125988977083465860),(1659,12544182333624384331796),(1660,9371909848834950332535),(1661,10330573028833030774791),(1662,106390158035981287140532256),(1663,8264956587270854148140),(1664,18444864046566870888793636277804122116),(1665,815240603533221972),(1666,7896071247040891789337),(1667,13134568226422339739683),(1668,118479416146543790589607942),(1669,105564659392553),(1671,12752183319),(1672,1139548708125802560),(1673,945851177082421079301067268158),(1674,138554170360012),(1675,31058125321384038766863754439154514044222273798148),(1676,49187399129973816013843761743979102216),(1677,89464347826477860678557704),(1678,1144031963969200247),(1679,732891939054749633958316810245),(1680,540417582215828345356596821566431277760518),(1681,104465886912675),(1682,254443782487278882599412736104065745586019662980874256),(1683,202317388120143),(1684,1531274456747122755),(1685,8264956585624875040796),(1687,2048768509300306193827614299308036),(1688,126035018231859363464044579),(1689,11363649242107258019859),(1691,1657454962382864432),(1692,1040454672580345942),(1693,864790644794064940),(1694,17114661057),(1695,12544200349122673451028),(1696,864791187838803993),(1697,99516809453715),(1698,17114636513),(1699,1040450275608289427),(1700,55012803243485373355442204),(1701,1035927430970384412),(1702,6678496062888065990684),(1703,126456789991510),(1704,1031423831543480348),(1705,15369773249),(1706,15495557789980421390368),(1707,70126220951332925597876386),(1708,14093884496544365551703),(1709,2892057),(1710,8117553783565471350924),(1711,8560320693277451124884),(1712,14499438109751106387972),(1713,1764762774112797123438590556241924),(1714,819743653069250706),(1715,138550545227805),(1716,93696436785893249061920790),(1717,10367507070271575687200),(1718,128654404575399),(1719,1126004372997906579),(1720,76171550863545237931008132),(1722,1785062519713071088108514704564229),(1723,1153061709118038183),(1724,122060220833990),(1725,124825944586065824656539686),(1726,1144031963566235676),(1728,8671001134076987064454),(1729,17114833112),(1730,2097365),(1731,120960574849172),(1732,17114833128),(1733,693275741697817783197606526996),(1734,140204712935634),(1735,19608019702233996458672799008914849812),(1736,1144031967324332116),(1737,2072801),(1738,139103322153113),(1739,2810165),(1740,250093207596888775321025060889),(1741,1761449),(1742,240188780625134525141582323732),(1743,19607897928538539447156311339269521416),(1744,107598493591316253230112804),(1745,139103993389266),(1746,140754468831467),(1749,16980123801),(1750,314470320990737138909272211462),(1751,16980287681),(1752,89464237146016167670128678),(1753,71284212511995035139190429599918137364),(1754,1967621539120760303886273182072840),(1755,140754468692181),(1756,13577299091390623776813),(1757,292173496603562474860051693590),(1758,17181761705),(1759,2097321),(1760,70126220951332925597876389),(1761,12282282007),(1762,6937351636593147726148268479406105),(1763,990910679573217413),(1765,2150175607069896720337866078683142),(1766,124827162323397161555517525),(1768,12147990681),(1769,1582171565847120350799612606545926),(1770,2576170576490284032236265043787782),(1771,990910679707459780),(1772,11806488200064675471392),(1773,1139537714687090857),(1774,1010197459547257153454353268802),(1775,2576158202832731638057808460996630),(1776,118780098020886115820675078),(1777,846789374619841371450957799494),(1778,17114661089),(1779,1144037465621504158),(1780,76775054655265005635027096),(1781,77682892794679637986435222),(1782,633902377437122862257838407832),(1783,140754468831419),(1784,421996660355358394052522362193109764456468),(1785,1582191373794258791636246970105860),(1786,64079451742694310860136532),(1787,17114603736),(1788,96768365985928),(1789,23576599340355015929888777),(1790,12986944728738331500553),(1791,1657384043479703561),(1792,12618536781614682906631),(1793,982954919004746136508650536964),(1795,31060344256422155993830572333275958307556545470470),(1796,7221379650771543236786418746949652),(1797,8117522257818525302825),(1799,9224371956933029175443),(1800,115461713896050382426873918),(1801,15369412771),(1803,1153060607123480733),(1804,16845996219),(1805,1071984270166909094),(1807,628943363872556527434943881350),(1808,819754098428944409),(1809,76473228902608187870650501),(1811,864783497632882741),(1813,127005875265686),(1814,75566350083974975632769174),(1815,11341864985),(1816,1008923978503487577),(1817,1008923970248548377),(1818,7896071203610115440665),(1819,12953387048),(1820,12080062489),(1821,9335016377732713341080),(1822,92918933798936),(1823,9335097462317819207844),(1824,115457101795695840645857311),(1825,65139919988403118505392991128179048454),(1826,98967388602420),(1827,16912818260),(1828,9335038892430503157908),(1830,127005875314838),(1831,1144014922008813694),(1832,1022422130317680802),(1833,1153060609606901989),(1834,1153060609606901933),(1835,17248862401),(1836,141298787926060),(1837,810742501396193332),(1838,100066900230198),(1839,77078245372373047088341154),(1840,140754468946013),(1841,819754649325584412),(1842,1008905833675989088),(1843,139100973129882),(1844,1144013822496849985),(1845,68915450169053607925415964),(1846,1008900880973963293),(1847,99517144072220),(1848,1126029112009662618),(1849,138548934615085),(1851,15570837630),(1852,9335029885232792117401),(1853,19607897943394122334503222880940245000),(1854,17114816570),(1855,1135006623510864018),(1856,138550613188765),(1858,102762089264516544363667481),(1859,76776124651994073097543806),(1861,693275741697817789794676293649),(1862,14093884496544902397999),(1864,8117553783565672751244),(1865,129205166956698),(1866,1139536614571860141),(1867,103371053355536372497842243),(1868,140754468946125),(1869,17114833101),(1870,972894631594532997),(1872,9371810785588483047585),(1873,126459139391593),(1874,98966516015163),(1877,846789374619841371450957774870),(1878,792357793077526180883293732912),(1879,93694961032856553415680025),(1880,628943363688170165234767929497),(1881,1008898681950707761),(1882,810740296265924657),(1883,17114603733),(1886,76471457997162712774361220),(1887,126456320917569),(1888,106389051208817213404487689),(1889,954848888547188789),(1891,1035953820524650642),(1894,68626081068725392844166977055795642423)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2376020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1664032c6850e31 0x29542b584f281c3 0x5ce4038809150e 0x13cc41c88610ef5) (w 0x1d7a0e6c5550ad6 0x295443280dd04f6 0xcac0e688a7115a 0x5ce0b98dd90826)) (q (w 0x378c05d8c571215 0x69448884530406 0x205c25e8dad103a 0x2cdc65a86bd0d6e) (w 0x15ac27a84310c1e 0x21045438a550faa 0x104c4038809101a 0x71c4588901120a))) (q (q (w 0x2ec15841cd8aaa 0x192410381a50406 0x22c448089051222 0xac618d832b062a) (w 0x2a6c6d685f30f1d 0x2ec6fc42db9baa 0xb6c0d2820306b3 0xb8c15982b1114e)) (q (w 0x73418a832b0636 0x240448281730ae6 0x8a410f88f71162 0x1abc2aa81c70472) (w 0x19f40ca818f1822 0x1c6434b80f30cd6 0x1641ad8c0907da 0x384362826d121e)))) (q (q (q (w 0x23dc1d784d50dfe 0x1741de88f30776 0x30345fa801080b3 0x1641e48d6f1116) (w 0x13540f186ff01c2 0xeec1d788f311ee 0x377202cc05d077a 0x16bc6d640f38ece)) (q (w 0x2cc42b9872702e7 0x32e41ae8bb70d96 0x9ec40184f2832b 0x5c41ec8968839b) (w 0x259434981851ac6 0x2d54335867f0d6e 0xda40e6856d08e6 0x5c64b1895f0a6a))) (q (q (w 0xa640b88c3712b1 0x6541ab8c010446 0x2dfc0b18c6300aa 0x29543ce87d510ca) (w 0x203c52e8a87149e 0x201c404880b101a 0x3b41c98327150a 0x76c1d784d50a6a)) (q (w 0xeec4b188bd12be 0x2dfc044816282e3 0x22bc456877310ca 0x1cdc1ae81950ae6) (w 0x3b41c98a4f14aa 0x31e2044c1db0a6a 0x32fc2d78207095a 0x9b66ec841319fa))))) (q (q (q (q (w 0x257c404885f114e 0x32fa158c963117a 0x376420982070b5e 0xc6c2e68cbc87db) (w 0x19241408278884b 0xac4044821f12de 0xcfc13e80a10146 0x14d41c983691496)) (q (w 0x76c1d784d50dfe 0x9e649c88bd12be 0x13cc689845512dd 0x109410244b98a6a) (w 0xa22212cdad040e 0x29745c9836f0f7a 0x104c65e88070d1e 0x1094045832b0986))) (q (q (w 0x15b42b984730cd6 0x29541ae8cb90972 0x258c45e895f149e 0xd0c45f8969024e) (w 0x76c54e811f0726 0xac225cc0ed0a6a 0x14d4404879b0c32 0x2ac2c042b183b6)) (q (w 0x3764209816306de 0x22bc52b87730fe2 0xac452784b906ba 0x9e44ac8343153a) (w 0x14d4076839302e2 0x257c0ed83af09aa 0x3ca0b8c3bb12c6 0x19ac21286b70242)))) (q (q (q (w 0xa642b6857308e6 0x21945bf8163039a 0x2034407879d0faa 0x8c41118a851016) (w 0x3140ed8393064e 0x3ce29a80ed1972 0x17dc63b8433129d 0x1ca44a886930d1e)) (q (w 0x133436486db0e4e 0x13ba13cc4f309f2 0x16bc158c18301ea 0x19ac33e842502fe) (w 0x15cc6718473129e 0x76c1c982790ada 0x32e406286ff01c2 0xaa213cc53501da))) (q (q (w 0x159a154c6490502 0x16bc07a8b7f0252 0x13347428491084a 0x1a0415486030db6) (w 0xcdc41e8b4d0cd6 0x9e419f894500f6 0x65410f835701e6 0x5c40f186ff0726)) (q (w 0x76c1d784d506d2 0x14d40768cb9018a 0xc9c6cd88b881eb 0x21044058e010826) (w 0x4b609687990f3a 0x3d65278a5501e9 0x9e62b984bf0bc5 0x217c13642a987da)))))) (q (q (q (q (q (w 0xe4c07a826d9012 0x3d606281db0a6a 0x2dfc65f85af0f2d 0x21846f18dd90826) (w 0x20e44208a570ee6 0x1c6738835107e 0x3b41c980f50846 0x3141b481db0a6a)) (q (w 0x3d60518b40800f 0x14d4677827b0c85 0x60c277442383b6 0x32e44a7817f0973) (w 0x19f46fc853501da 0x15b42b98ce308e6 0x22410f83570846 0x33bc18a8327009e))) (q (q (w 0x104c5bf816303be 0x1dcc52a88651bb2 0x22bc45388ad14ae 0xda409680f5000e) (w 0x14d4076839300ba 0x135437f817101c2 0x1e02c81db075e 0x3cc5428a5f186d)) (q (w 0x3d606283270462 0x1ca40b185af14cd 0x21a436480290ee6 0x3b431a84f309f2) (w 0xe4c6ec80c50a6a 0xac44d7412d83b6 0x81c4d1867d0b5e 0x15b42b98ce308e6)))) (q (q (q (w 0x76c1c98dd9025a 0x3b465c80c50dfe 0xbf2158c0f50a6a 0x82c104831b0d26) (w 0x14d407681cd0846 0x12e44d741cd8046 0x338c23989a30cfa 0x7360e6856d0ae6)) (q (w 0x1e744328b7f02c6 0xac4405880d101e 0x31437f81db0726 0x3d429a80ed1972) (w 0x3764352812c8563 0x32e406281db0726 0x1722096c53501da 0xdbc0b182090046))) (q (q (w 0x201c4058a5d0f3a 0x2a740918127025a 0x6541ab80f50562 0x3b41c98a4f14aa) (w 0xe4c13681db0a6a 0x9b606281db0a6a 0x2ee40b1829114cd 0x1dcc1b78dd90826)) (q (w 0x20fc52e8a570fca 0xd0c54e8127106a 0xe4c001899519ce 0xe0ed853501da) (w 0xa460208a9d1189 0x76c148800304d9 0xe06280ed0a6a 0x8a430780fb0eb9))))) (q (q (q (q (w 0x20a44e2864106ba 0x32f435e868f1056 0x15b42b984730cd6 0x58c63185e30042) (w 0x1f5443281df1972 0x203c5278a550f3a 0x104c404880b101a 0x314001832b0986)) (q (w 0x5c4070839300ba 0xa441d784d50dfe 0x3b429a81db000e 0x2ee4044400380b2) (w 0x732044c0ed0726 0x32e45bf82910dfe 0xe4c076816319de 0xdba0e6c1db0a6a))) (q (q (w 0x8c0e6826d8a96 0xc9c055808906ae 0x2dfc0b181df19de 0x29544328dd90826) (w 0x295c3f287730fe2 0x22bc45388ad1156 0x17400382910006 0x38429a80ed0726)) (q (w 0xebc26a86ff02e2 0x13e2001c05903b6 0x307449940078866 0x6540798171922e) (w 0x22d41d784d50726 0x3b452a8a4f1246 0xdda079c3690a6a 0x318c2f089170b56)))) (q (q (q (w 0x202c407879d10ca 0x3cc19584c30826 0x76c29a80ed0726 0x2e4c003823c81e7) (w 0x1d5c30087b11056 0x8c3ae8767177a 0x1e741b781630412 0x4b4403880b14ba)) (q (w 0xd0c65c839301ea 0x76c54e81270246 0x183207ac0ed0a6a 0x824010875b0f6e) (w 0x1e741b7816318c6 0x104c403880b14ba 0x2ee407a808b0656 0x24741a18a9d0246))) (q (q (w 0xe4c5278a5501e6 0x249c45a853501da 0x76c1d784d51246 0x33f419582a88043) (w 0x84404885f0826 0x249c45a85350726 0x5c2010c1db1246 0x2472045c413064e)) (q (w 0xd5c011808b04da 0x58c193832b0112 0x1fc46ec841316fe 0x229c52b87e50ee6) (w 0x249c4918021115e 0xef41dd8003116a 0x76c29a80ed0726 0x19ac3c7400380b2))))))) (q (q (q (q (q (q (w 0x1b2c36787191b5a 0xd742b685731726 0x295465c8a4f0e6e 0x8cc11886648043) (w 0x512044c53501da 0x22449c837d1b36 0xe9c52582b30042 0xe4c4b189590ed2)) (q (w 0x35bc52a853501da 0x861d784d50dfe 0x19ac159878f1535 0x1c646d683a719a6) (w 0x15b42b986cb0d9e 0x293c37f873706ba 0x19da045ca551972 0x78c60683a90306))) (q (q (w 0x84079c6ff01c2 0xf241ea83d707a6 0xdea010c3af09aa 0x15b438c86111ada) (w 0x2dfc6b68cac81eb 0x21a436d87730cce 0x14d427985e3099a 0x25641d380f503b6)) (q (w 0x295437f80ed0726 0x4b6347878e81eb 0xe9c415866b0566 0x1b2c36789c50e32) (w 0x1cdc1ae856d0ae6 0x295465c8a4f0dfe 0x130c07980f482e3 0x29540ef83d30042)))) (q (q (q (w 0xc1e4805d0a6a 0x8602c83af09aa 0x135401080f31179 0x8600183c9075e) (w 0x245c1be8d9b01a5 0x3b41c9808b0112 0x249c45a8a550a6a 0xebc26a86ff0752)) (q (w 0x22e6878b7e8113 0x15b43918d370e31 0x1f5443085e30bc2 0x130c045879f0f3a) (w 0x77c010891d0112 0x3b41c9805d14aa 0xebc26a86ff0a6a 0xf4c1e4805903b6))) (q (q (w 0xeec1de83d507ae 0x2562010c003081a 0x18fc533408986fa 0x101c65a89248117) (w 0x222045c7690116 0x2261e483d301e6 0x247207acbff0b39 0x47c044c08906fa)) (q (w 0xe4c010879b16fe 0x1641d784d501da 0xeec1de83d30792 0x4b441540218006) (w 0xef41dd8088825b 0xf4c1e483af09aa 0x22bc3b98b7f023e 0x16407683930042))))) (q (q (q (q (w 0x169412140038006 0x1b245a6872915ae 0x1cdc279821f099a 0x266c1ac402194aa) (w 0x87c119819f129a 0x28a456b84ff0306 0x15b438c8ce30cfa 0x38407683930042)) (q (w 0x1ec0798a55149e 0xebc26a86ff128a 0x25ac1de892f11c2 0xa0451540598776) (w 0x574759811f06fe 0x161c74840898826 0x90e2b68736839b 0x19f45a68473043e))) (q (q (w 0x2240e381cd15ae 0x1644578a570ee6 0xe4c470894500f6 0x38402e890d01da) (w 0x24bc1d784d50dfe 0xc1dd896b077a 0x30ac2c38e0e80b3 0x1ca400e85a5151a)) (q (w 0x13cc01086c90102 0x8652a86ff03c6 0x15e411c876710a9 0x15540c1856b0922) (w 0x19f45148ad70452 0x842b6871919c6 0x47c0958123143e 0x1bfc07088df13ca)))) (q (q (q (w 0x293c5dc8a55125e 0x19a4533402181da 0x13cc36487270d26 0x732136c02301da) (w 0x19f456b818300e6 0x57c136856d0e32 0x75c0e487ef0f42 0x8454e8d69038e)) (q (w 0x1bfc07088df1402 0x293c5dc8a55125e 0x2ef2010c39301da 0x104c0b1832b0046) (w 0x183c35b426d9bb2 0x1ec4349823d1a2e 0xa461b875713de 0x280427984f909a2))) (q (q (w 0x2f1a11ec8df13ca 0x2a444f7807b0b7e 0x2b5c11c81cd09ba 0x1c64671867d1452) (w 0x75c208823d0ada 0x49c104826d038e 0x35a41b78a1f0246 0x1dcc3f887d5175e)) (q (w 0x8445788ab14ae 0x1644d083431772 0xe4c47089e51402 0x38402e890d01da) (w 0x24bc1d784d50dfe 0xc1dd896b077a 0x11aa010ca55149e 0x28ac2188d390c8e)))))) (q (q (q (q (q (w 0x315a02cc6d109ee 0x1b6c27b86030862 0x1374671856b0186 0x2b5c2c38183039a) (w 0x1641ae821f169a 0x251403d80e103c6 0x11b202cc8e10dfe 0x1b6c3018d390c8e)) (q (w 0x2b5c0e684dd0186 0x15b438c8ce30cfa 0x1ec07081e300b2 0x16647086ff128a) (w 0x2ec00e81cd1519 0x1ec37f81e300c2 0x9b64468486847b 0x2f3456b8a8d1452))) (q (q (w 0x104c0e38159039a 0x2b0c148c94d1d66 0x1644578a570f92 0x23844a2807b047a) (w 0x3840f180ed0726 0x24bc1d784d50dfe 0x14b41dd896b077a 0xb0c17240598a62)) (q (w 0x50c2b2423d8cfa 0x8a43ad8a2b0192 0x2b5c2c38ce31452 0x299c3bb81a5047a) (w 0xc6c195802300b6 0x36ec0ad8315064e 0xe4c46f89e51402 0x87c4d086ff121a)))) (q (q (q (w 0x10b47118ad68287 0x78c47084dd09be 0x35a43f3814282b7 0x50e4d0890d0726) (w 0x121a154c5651455 0x2b5c5468b4d0102 0xac637f81e311c2 0x71c724852118a5)) (q (w 0x161c548811f0286 0xaa410f815b0562 0x38c402c89a11772 0x293c52a80210a5a) (w 0x17448680ed0726 0xebc26a86ff01c2 0xeec4b583bd125e 0x1a4c4f740218006))) (q (q (w 0x34cc36583470e4e 0x1b242fd405986ba 0x1f8c2f7870319c2 0x2e44219820500b2) (w 0x934514894d0c7e 0x121c10f825b003e 0x2b5c54682b10ca6 0x2240e381c9039a)) (q (w 0x27944a280a300f6 0x3b41c988e111be 0x24bc37f80e103c6 0xac4126848680b3) (w 0x78c4708ad7151a 0x1f945dc40898dfe 0x35d44f98143907e 0x15ac1038ce30922))))) (q (q (q (q (w 0x2242aa85870306 0x37642098eb30656 0xe4c46f89e51402 0x56e1a186ff01da) (w 0x121c4a6801f186d 0x280456b8a8d0112 0x1bfc0f188e113ca 0x73403987188113)) (q (w 0x75c04485870306 0x48c093815b038e 0x1644d083431ad2 0x24bc37f80e10726) (w 0x2b0c03d829080b3 0x78c1c988e1128a 0x1ce29686ff01c2 0x26846b4811f0551))) (q (q (w 0x1642968e3100e6 0x1fa43cd87c1114e 0x135437f80211012 0xeec1d7892f12d6) (w 0xc4868393077a 0x3cc4b5402180ba 0x13541de83bb125e 0xc01083c9079a)) (q (w 0xc1dd89668007 0x18543388c028043 0x16636386f50c2e 0x286434686471c35) (w 0x32d413580590e4e 0x223450b863f1b62 0x277429f8833112e 0x1772039c1e313f2)))) (q (q (q (w 0x201c54384830af6 0x1ca044c80f10ca 0x2a1c06d835b01d2 0x1f0c404886d100e) (w 0x2a1440687d51016 0x2862039c327142a 0x57408f853f0aca 0x2242d58a1300e6)) (q (w 0x76c4fc89dd11ae 0x14455680a30316 0x202c3ce86ff1496 0x1ce1938a15150a) (w 0x312c03985331915 0x285402e890906aa 0x37e2039c0210006 0x7341d580bb05b2))) (q (q (w 0x1c6433e88a50306 0x1cc4a48337091a 0x1445258aad00f6 0x8437f80e10006) (w 0x29740988a1880e7 0x28540ed8413100e 0x12345468df48113 0x4c60f186ff0b0e)) (q (w 0x39240d0807b0405 0x115450c415b8306 0x276c2df815b18a6 0x19f4452818309ba) (w 0xc5429f81310e32 0x24241aa8c4b0112 0x1bfc039899d01c2 0x22602e80030042)))))))) (q (q (q (q (q (q (q (w 0x38c4509812b0745 0x312c039899d0112 0x285402e890906aa 0x1ce00189b50006) (w 0xf241e680f309a9 0xc761802100e6 0x38443498d628007 0x8cc5198be7144a)) (q (w 0x318c02a81950446 0x29543ce8b7f02c6 0x20244058a87149e 0x3b41938ead100e) (w 0x23ac4f881db0a6a 0x28da010c3931416 0x844a980739b7a 0xc02e87551226))) (q (q (w 0x244a010c003145a 0x38641d3408980ba 0x2bcc311868305b2 0x28dc2fb8e1f08b2) (w 0x21a098c64d0f9e 0x1f842f788711972 0x1d944e2835d0fc6 0x2e0c02a80570f06)) (q (w 0x3b40988a330c7e 0x23ac4f881db0a6a 0x318a098c3931416 0x32646b184c31ad6) (w 0x28cc5f38a250b56 0x4c411182330462 0x76c29a80ed12a6 0x1cc1c98a0b13e2)))) (q (q (q (w 0x23b43aa87dd081a 0xf5c1ea8089134e 0x841e980030792 0xc16f8003145a) (w 0x58c41b8b5c8043 0x1b444e28055086a 0x1540b1407381da 0x4c634a882a8113)) (q (w 0xe01080031435 0x1c9c02a84bf1a01 0x16a42d781630bc6 0x2a943cd885f114e) (w 0x1b2c29a80ed0e6e 0x1fea010c349068e 0x338c1e189d100e6 0x270c010856d0aea))) (q (q (w 0xe644ae8535119a 0x7c67a40218dfe 0x1fec0e689c5151a 0xf0c07081e300f6) (w 0x840e381d31242 0x233c46689c30146 0x1ce37f839912ba 0x8439b879b039d)) (q (w 0x251449081d30aea 0x14d407688cf00e6 0xb72010c6ff12ba 0xf0c4e887fd0c7e) (w 0x15b42ba857319c6 0x1ce4ae89c3138e 0x34942fb843313a1 0x1a4c34785af13a6))))) (q (q (q (q (w 0x1b2436d87270e52 0x1cc27984f9099a 0x17bc4388c631972 0x1f8c3f08a870f42) (w 0x1bfc010835d0fb6 0x14d407689c70732 0x2a1c5af84c08043 0x26ac1a2835d0fb6)) (q (w 0x23fc4e780ed0042 0x22fc260402180ba 0x23fc4e789930686 0x2c84598419580ba) (w 0x6820e6c6cb114e 0xb4c00780710236 0xeac1fc82b30596 0x31ec0c181850752))) (q (q (w 0x9d44e88b550cfe 0x1cdc2b684730cd6 0x1b3c0e687d310da 0x273c29a80ed06aa) (w 0xc7c167805d11fe 0xc4e581950dfe 0x16945fc89d2839b 0x1b244e687290a7e)) (q (w 0x88e2798d3f099a 0x1bcc13a847716b9 0x1ca2118c6c70d92 0x8120b9c72702e6) (w 0x8c46ba81cb0b9e 0x11cc33581730d92 0x32e4111856d0ae6 0x1e842f7887118c6)))) (q (q (q (w 0x1f6c3f187e1150e 0x24844d581cd06ba 0x65401083c1076a 0x3b446689c3138e) (w 0x23fc4e789cb0a6a 0x274a010c00300ba 0x1c9c4e6868d17d2 0x10d44e2419587b6)) (q (w 0xf0c67187fb13a2 0x1bfc46689c312ba 0x31ea0e6c3451356 0x1bfc5aa867f0372) (w 0x57c1408dc28373 0x274421a85d113a6 0x28c0e682cf0372 0x11cc525806d0142))) (q (q (w 0x20445ae856d1242 0x229c3b98a550e6e 0x1bfc13e8195115e 0x1b441a289931356) (w 0x270c1ae8bb90d96 0x14d407688cf119a 0x250402e88ff139e 0x88e29a8222839b)) (q (w 0x8c64e98d9b1045 0x2ce44e642918a6a 0x47c4e788bf06de 0xd0c02e88ff11aa) (w 0x1f6c52e82911326 0x17447f89cf039a 0xc4e580211282 0x7360e98db28043)))))) (q (q (q (q (q (w 0x31ea148c6ff0e2d 0x274a154c5990b0e 0x27444ae8681108a 0xac610f82330456) (w 0x193c31185f713a5 0x8dc3ff42dd843e 0x62c16e89d10452 0xb761cc88cd1386)) (q (w 0x22b416e81cd1241 0x10c401489cd0446 0x13e43538d3f099a 0x250429a80ed09e6) (w 0x23fc4e786c50562 0x193c16241cd80ba 0x2a340408880858b 0x274411b895d169a))) (q (q (w 0x16642c382a9058a 0xea216ec6ff043e 0x338c1d581b90612 0x19fc63d81830dfe) (w 0x76403a41b98cf2 0x12fc21985e30932 0x20e4430883b0a6a 0x1bcc2f986d280eb)) (q (w 0x1d42aa84d3105e 0x200463d875d0efe 0x38433e87fb0ffa 0x8e411b895d0786) (w 0x19ac0dc89d10452 0x62c03682dd08e6 0x270c4e3805d11fe 0xe641ab89cf119a)))) (q (q (q (w 0x1dd203ac5ef0dfe 0x5cc02d86f31676 0x28fc01184c305fb 0x74c2b881630bc6) (w 0x1dcc43080751242 0x20d441f8839150e 0x23344e189c7039a 0xac44a0853501da)) (q (w 0x17447f89cf0d8a 0x7363278e3e80eb 0x2f8415a81d90659 0x14fc347878f196a) (w 0x1d9c3ae882f0fb2 0x8a468b84330c1e 0x22ac3ea81cd13a2 0xa44e688a7115a))) (q (q (w 0x88c26686cd0862 0x13cc27c86a71a7e 0x23344e189c71972 0x250410f853501da) (w 0xae2014c95d0dee 0x48c2f1820903b2 0x16a46248b2d06de 0x654394868f1326)) (q (w 0x21846598c410e4e 0x20e452e87f3150e 0xed41db8029106a 0x250403a89ab0dee) (w 0x23344e189c70562 0x17436288ff0a6a 0xd02014c357139e 0x2e5c5ac82ff0182))))) (q (q (q (q (w 0x3a5437f8c7b1c16 0x2574671868116aa 0xa3c119822b13a2 0x1a3c11f4075843e) (w 0x1d8c26986f30be6 0xf0c3fd87fd0eba 0x27441148239046e 0xe64239806d0372)) (q (w 0xd5c46689c3138e 0x24842b785730ada 0x88e4e780290aea 0x8fe327868118bd) (w 0x46c0d187910341 0xbfc1668017001e 0x31ec0418b9716b2 0x233c38c86fd0df6))) (q (q (w 0x2a7409187668237 0x1a3c4c985cf1726 0x271c39381950e52 0x14d407688cd1386) (w 0xd4c30580fa832b 0x1eb4267848a81f7 0x270c4e380fb1a5e 0x15bc2b98535119a)) (q (w 0x8a411c8195114e 0x229c52a89410dee 0x27441148239032a 0x1bdc1da895d047e) (w 0x1d44a082231356 0xa42b685751242 0x87c4e588ff06ae 0x273c02e86c50042)))) (q (q (q (w 0x17e45c640218006 0x27320cac6790053 0xec5244223991e 0x19e40ca82c700c6) (w 0x19fc38c4195919e 0x60c0ca82a918f6 0x35bc1d383a901e6 0xa415441958dfe)) (q (w 0x4d40ae81c71c16 0x13e43538d3f0862 0x1f8c34087950bde 0xf841ae895d0eca) (w 0xd141ee83b51882 0x23344e381951356 0x1cdc453879b0792 0xa64e588ff01da))) (q (q (w 0x21c5f081cb0f05 0x13344e688710a7e 0x13cc69f87e30fc2 0x270c4e38cb9176e) (w 0x4d629a80ed119a 0x271413a85db1055 0x21c41ae8cbb0d9e 0x4d441f883b0fca)) (q (w 0x2e4421a843319e6 0x23344e189c70c7e 0x229c442885f0f82 0x14d439b879b18c6) (w 0x16ac111413581da 0xa449081d30bba 0x1e6c631813513a2 0x14d4362873710be))))))) (q (q (q (q (q (q (w 0x272c47f80ed139e 0xaa40dc87188053 0x35bc036888104aa 0xaa209ac64f0dfe) (w 0x2574127823f058a 0x65609a89ab076a 0x273432880671955 0x14d427c8d3f0862)) (q (w 0x88e14089d28373 0x1f945dc899306f6 0x1b444081b9107e 0x23fc07686ff1ade) (w 0x34fc24541b98d8a 0xd743f185ef0563 0x3b40dc89ab068a 0x6e636288ff0792))) (q (q (w 0xad62ee85ab0915 0x25040dc892103a6 0x14d439b885f0052 0x1b144e588ff01da) (w 0xc010805d139e 0x6e65fa8c7a8053 0xf2437f84730cfe 0x356404e42b996aa)) (q (w 0x91c6d687651102 0x46c631815d04b6 0x1f8c3408a870f42 0x71c1ae895d0fb6) (w 0xf741da83df07c2 0x26ac70586f7068a 0x270c4e383550572 0x23fc29a80ed119a)))) (q (q (q (w 0x15bc2b9856d0042 0x1b1401485751242 0xc4e5805d139e 0x6bc347882a813b) (w 0xd745dc86cb138a 0x1edc68487588573 0x21c40398087063e 0x318c67982b90fc2)) (q (w 0x1e6c3e08885114e 0x1bfc23981710cd6 0x23344e189c70732 0x15cc2b683c901da) (w 0x2e4421a86c50ade 0x23fc4e785350c7e 0x318c692407380ba 0x22443d085ef0be6))) (q (q (w 0xf841ae87db0fc6 0x26ac37b834507be 0x18fc5c884e700e6 0x3b44e3809d13a2) (w 0x17436288ff0a6a 0xa42b785730042 0x1ce00189cb139e 0x1844079827d0595)) (q (w 0x2ee44c9809d874e 0x1bfc04e41718dfe 0x2a0401c8ae2813b 0x14fc22a856508d6) (w 0x2744c98b0b139a 0x5c44e9864900ce 0x35bc03684731102 0x23fc07689cf0dfe))))) (q (q (q (q (w 0x264c11887da813b 0x26ac1a283dd06ba 0x3b40398941013a 0x841e488ff0a6a) (w 0xa42ba89210ada 0x272c02e89cf0d8a 0x1a1463d40298006 0xaa40f1826c80e7)) (q (w 0x8ac03a89d112ba 0x6e204ec8cf0466 0x11cc4ae867d0d0a 0x1b44e882dd046e) (w 0x35bc04e8941026a 0x3d204ec6ff0792 0x338c3268625087a 0x8ac4e8895d0d02))) (q (q (w 0x3d637f821f0466 0x73460c84a10f11 0xb1437f83c112ba 0x87c1e483c113ce) (w 0xada09ac9410dfe 0x20ac347878f05ea 0x1b34219875d0f9a 0x13e43538e070d92)) (q (w 0x3b452a8cb909e6 0x217c15a41718a6a 0xd5c0b841b99282 0x8e411b81b9149e) (w 0x3d409a89d10452 0x27449081d30aea 0x23344e189c70732 0x1b1447f89cb0a6a)))) (q (q (q (w 0x2da204ec9cf0792 0x1a0403a82a90bf2 0x274410f822b12ba 0x65203ac7130466) (w 0x156c20340f58792 0x22443038609073a 0x1e0c3eb875b09a6 0x29543ea81b903b2)) (q (w 0x271c15888351076 0x14d407688cd1386 0xf841ef83450dee 0x8dc11c82291282) (w 0x1d74697812c826b 0x8a437b8a5501f6 0x36b439240fb8472 0xe02096c1d90b9e))) (q (q (w 0x4b40ae811f0446 0x23344e1879b114e 0x25044c9853501da 0x3ea096c56f0ae6) (w 0x46c335812d0736 0x4d42b685730ade 0x3d44e8823712ba 0x23344e189c706aa)) (q (w 0xf2447f89cb0a6a 0x1d44a086f7043e 0x26ac1ee86c507c2 0xc4e7809d0e26) (w 0x86014802100ba 0x2a6c1f381431971 0xc01089d48053 0x1741b088f88007)))))) (q (q (q (q (q (w 0x2fc23240218006 0x1d624d844d00de 0xdd42d585eb1215 0x24341248c4d11e6) (w 0xc47c835f00ba 0x20e4279409d80ba 0x17aa07ac4cf092e 0x3d448580fb80ba)) (q (w 0xc9c04e890f0c7e 0x24344588901120a 0x27601080db00ba 0x38f207acac71899) (w 0x3d447983750b56 0x23e4010809d11ea 0x276001805d121a 0x17404e80fb1c61))) (q (q (w 0x84401b888a813b 0xdec1b0835f019a 0xf241e988fb06fa 0x133c230891081eb) (w 0x84410a890b0b56 0xd7c02e890d01f6 0x15d44798021189a 0x23e448680f5013a)) (q (w 0x38c2010c05d0006 0x174010809d8bd6 0x3ee37f84d48043 0x2a6208dc13d11e9) (w 0x313407e82110bd6 0x1c34705412d86be 0x18b454186db0dce 0xc34295828b0c62)))) (q (q (q (w 0x16ac1be837f1216 0x5c06680d10b4a 0x7fc479811906ea 0x24341af8037025a) (w 0x23ec147836101ea 0xc47c80210716 0x46c02e809d00ba 0x80a010c05d0042)) (q (w 0x2fb4278409d8126 0x232c364853f08aa 0x16ac0b989851316 0x177425e84bf0986) (w 0x29544328cfd0bc6 0x201c404880f150e 0x14d44bd88c1150a 0x3d61478eb503b6))) (q (q (w 0x31f443d866718e9 0x1c6403185990426 0x18e461864d1952 0x368c6358b130595) (w 0x262c1ec84e301a6 0xea407983a70306 0x25d426a86ff1ade 0x3d41e483d3079a)) (q (w 0x17400189870042 0x18e0c180628237 0x113c22a8de31309 0x27c2e686be825b) (w 0xa7413586390d1a 0x4b42c789890c7e 0x2a1c3e1898b1196 0x2a14403880b1082))))) (q (q (q (q (w 0x3ad41cb81db0a6a 0x221204fc56d051e 0x18fc674840705b6 0x32a41c18989023e) (w 0xe9c0c182b31ada 0x11cc33586110752 0x25d426a86ff01e6 0xf4c1e683d707aa)) (q (w 0x15cc2b7809f0792 0x230475a811b0ada 0x261c29a897f12f6 0x841cb828f0006) (w 0xc07a8986813f 0xa7c5ed898481eb 0x14d404f891b01ce 0x27e0108003130e))) (q (q (w 0x115461085a518cd 0x262c39488cb0d1a 0x1bdc1e6853f0e4e 0x12ea08dc4d5194a) (w 0xcac1f641358b0e 0x2b6443d41438826 0x166463e85f904aa 0x5c637f8ca90e32)) (q (w 0x104c6ec83211ba5 0x16ac722419583b6 0x14d40e6c5dd0373 0x376c4c4422383b6) (w 0x1aa4363898b0c2a 0x16bc35f8aa51362 0x255c08d8399032a 0x21b420983210656)))) (q (q (q (w 0x21a442f8a8714ae 0x25fc460822310ba 0x62c71c81db0a6a 0x1b409a81708447) (w 0x93c11f41358c9e 0x24ec09a8c6f02e3 0x261c2d589850b4a 0x229c4368cba826b)) (q (w 0x37640a1832b1536 0x4b42c742318826 0x104c40388411316 0x14d40b889570642) (w 0x19444c38e3903b6 0x1acc65d423f9276 0x1ff42d787630bc2 0x229c1e2819510da))) (q (q (w 0x104c0a183210656 0x1a4c624425583b6 0x178435f81290de6 0x16ac267851307b6) (w 0x21045438d9b130a 0x23041cc8255100e 0x76c29a897f12f6 0x8c212ac9871c72)) (q (w 0x178409482318d66 0x366c4c285ab1bbe 0x46c4578a570826 0x8fc4c4825509aa) (w 0x14d44bf897b1182 0x15b40c58e3903b6 0x24ec111856f0ae6 0xc4c38021013e))))))))) (q (q (q (q (q (q (q (w 0x1afc6d0898884ab 0x16bc0b886c71362 0xcac103895702e6 0x21b42098dd90642) (w 0x21a442f8a8714ae 0x15cc2b7825510ba 0x25ec46082230ada 0x24ec71c81db12fe)) (q (w 0xc4c38021013e 0x88e0598e44840f 0x9563278681180d 0x32e421986c902e5) (w 0x10c412a89891022 0x104c72d84f90656 0x217c5438a5714aa 0x15d4111885d10d2))) (q (q (w 0x2304103891b01ce 0x38e40ed853512f6 0x261c010809f1276 0x143c72242078006) (w 0x1bfc1be83a901a6 0xf344ba84d504ab 0x17410383c907a6 0x27e001809f1276)) (q (w 0x1bd41e28801105d 0x20d2103c6f70de6 0x1dc0c6426d9af6 0x9f63b987ab01c6) (w 0x6f638b86ff0379 0xe9c38c82b30299 0x358461b414d8dfe 0x33dc2108172853f)))) (q (q (q (w 0x14d467d84f9177e 0x178c67e87710553 0x1dc40b142b18a6a 0x21942f182b1015a) (w 0x203c5438a550f3a 0x104c40388091016 0x24f2056c1db0a6a 0x10c73d42b1864e)) (q (w 0xaa201fc041007e 0x202c5438a550f3a 0x178c67e88071012 0x9e411842a98a6a) (w 0x24e44a18259129e 0x33f42f182a9064e 0x1dc40ed853519de 0xbcc533423186be))) (q (q (w 0x2efc0128727064e 0x2954062816309f2 0x21a442f8a870ee6 0x76c29a823110ba) (w 0x199c6b642318ee2 0x3441bf83ab1506 0x293467a80cd019e 0xcfc01b8231158e)) (q (w 0x2b437f836106be 0x1de414f805a8463 0x1c9c17987650f06 0x37ec27c4259804a) (w 0x229c3b98a5502c6 0x250c18d84ad115e 0x33bc67e85e3064e 0x96215ac1db0a6a))))) (q (q (q (q (w 0x58c27c8bbf0842 0x2a1c3b98a55018a 0x2174434885f14ba 0x76c29a82b1056a) (w 0xeac7288a8284b3 0x212406780d11cce 0x2b1c526835f006e 0x1bfc118836104b2)) (q (w 0x2efa118c0ad0ee2 0x2a9442f825994aa 0x22e2158c5af04f6 0xad645e8a4d064e) (w 0x8c405880ab1b69 0x2b43b882b1056a 0x5ca055c1db0a6a 0x2a942d482791a52))) (q (q (w 0x219467d80ad8dee 0x203c5438a550f3a 0x14d440388091016 0x104c1938cd68163) (w 0x2ac26a81db0162 0x293401b8d4c8163 0x14a2118cac706be 0x156421588790a7e)) (q (w 0xad656383770eda 0x13541d98e6f0161 0xc9c02d40ab8156 0x2a4c20940b1804a) (w 0x76c15cc32b0986 0x3b040b142c58a6a 0x202c407879d10ca 0x2ae16280aa858f)))) (q (q (q (w 0x3af2162c771013d 0xb3648b893901fa 0x84414e863f1cd5 0x57408f837f04d6) (w 0x104c405879d0f86 0xdc6a882cd064e 0xb361b0835f1cde 0x78c07e810f1099)) (q (w 0x8c416dc9171272 0x13542ba8361064e 0xb760878cf48463 0x247446381e301fa) (w 0x14fc2b242f592b2 0x10944f689e105ff 0x76c17a870b024e 0x3142b785730aea))) (q (q (w 0x33ec0ae8361023e 0x201c4058a870f3a 0x14d416682310826 0x1c64335857503b6) (w 0x8c62b684d50dfe 0x104c1938e6f19ad 0x1a3c69242f583b6 0x31465987271882)) (q (w 0x202c5438a550f3a 0x14d417a88071012 0x15d416282310dee 0x27c055856f0ae6) (w 0x14fc76642318042 0xad44a8893d1296 0xb340ae8c63023e 0x17842d285ab0ee2)))))) (q (q (q (q (q (w 0x202c407879d10ca 0xcac2618413100e 0x13542ba81db0a6a 0x254423a894a858b) (w 0x574631811f056a 0x2d7c39485a50ee2 0x201c4058a870f3a 0x76c29a832b0826)) (q (w 0x355215ac6f70aea 0x318c19282cd8f3a 0xad416242f583b6 0x8404f80ab0462) (w 0xdc1098cf48157 0x3522118c35f067e 0x33c11889591832 0x1bfc1d38e6706c2))) (q (q (w 0x256412b835e856b 0xd8406782310232 0x399c1d382b50316 0xf4c1e684d50dfe) (w 0x27c02e80ab0792 0xa7c3658e428157 0xaa215ac0c5186e 0xaa6407886503b6)) (q (w 0x19e433f81850031 0xdc108826319ea 0x1bfc1af837f067e 0x4a417f899e830b) (w 0x6144ca8425134a 0x19ac08f80c503b6 0xb1637f856d0e32 0x398c1bf82811a95)))) (q (q (q (w 0x2a1c15482c5158e 0x9e467e8cfb100e 0x57408f880f10ca 0x14d406d880b0f3a) (w 0x61449e42c583b6 0x352c7268d48830b 0xeac0678185158e 0x1c6433582d30566)) (q (w 0xae417a80a50ada 0x58c0ae811f058a 0x202440587d30f3a 0x76c29a83210826) (w 0xd8406d86ff059e 0x19ac6738424830b 0x1bfc154856d0e32 0x3144048a55007e))) (q (q (w 0x9e467e8807150e 0x574093880f10ca 0x14d406d880b0f3a 0xbfc4a8403f83b6) (w 0xc3418182af1296 0xacc1d581bb080a 0x19ac59b82d30c7a 0x2942b6814d0e32)) (q (w 0x47c01f82b905ea 0x1f540b1815d009e 0x202c40687d30f3a 0x14d419084131012) (w 0x1c2c1b486ff03b6 0xfe1b080db030a 0xfc052c3b109a9 0x53616382a8807f))))) (q (q (q (q (w 0xd7a01fc3bf007d 0x33c1188d490426 0x1bfc1d38e6706c2 0xd840678230830b) (w 0x13541df81848377 0xfc1e483d3079a 0xfe010809f0156 0x2a62055ce6f19a9)) (q (w 0x3f4426821119a2 0x4f41b08037122e 0x38bc49e42af86be 0xe341cb82af0567) (w 0xa2c1ec8d04855f 0xdd42d58017027a 0xdf41bf83c9061a 0xabc0c58119019a))) (q (q (w 0xacc1b0835f006e 0x17401f838d072e 0xfe0108535013e 0x20aa029caed00a5) (w 0x16cc13a86170926 0x1e0c3678b310eba 0x2d946f08c3701be 0x32ec138826f00ae)) (q (w 0x18fc5bc829d0542 0x1e743e18aef1452 0x202c52e8a8710da 0x280420988071012) (w 0xabe51588df13ca 0x37cc1898aa30535 0x3ac06f81570296 0x14e029896a8297)))) (q (q (q (w 0x18ea0abc9030825 0x147c38c8a2b166a 0x1bfc1d58a830326 0xb141d889b8858b) (w 0x84410a837f1532 0xd7c2ac8d2b0426 0x1bc2162c92f06c2 0x287c5158d390a7e)) (q (w 0xd343c18bbd0b6a 0x280461b829f1662 0x2a1c52e88df13ca 0x9ac62d42c7900e) (w 0x58414d811f0256 0xb1c365882085a7 0xb4c02b8055186e 0x2974543879d0f86))) (q (q (w 0x280420988071016 0x325c0af42c793ca 0xcb609582d397ca 0x15442587f1053d) (w 0x287c095832d17ca 0x2804257844f0cea 0x26844a688df13ca 0x29745bc829e80ab)) (q (w 0x1312196c7bf0f82 0x1fb452a87d50922 0x348414f84d30fd2 0x19cc1968d1f053a) (w 0x1e0c02a8a290c7e 0x237c4f28a010eca 0x155a02ac9a1129a 0x1c9c35f86cb04da))))))) (q (q (q (q (q (q (w 0xc4c0a8829a84db 0x9b445787f10f92 0x28ac02a82710d26 0xb1c0eb81c90296) (w 0x27944a6831d1342 0x34e437840559402 0x52e5438a5d1456 0x55414d826b188d)) (q (w 0x202c3e1814b023e 0x28a20a8c52d100e 0xa84515863f0cea 0x54c0ac814b0f7e) (w 0x38c429881510826 0x253418e80550a5a 0x17402982c51342 0x14e01f809f0042))) (q (q (w 0x1bfc6b78231074d 0xf344d084d506c2 0x14a02ac3c907a6 0x154732894d072e) (w 0xfc04f8021125e 0x3acc31f8a5880a7 0x464066837f04d6 0xd7c1b08cff006e)) (q (w 0x1c340004055929a 0x1b9c2fb8a830db6 0xdfc326830d0516 0x334068826306fa) (w 0xd7c01b8119002e 0x1540c582cf06c2 0x54202ac1d10316 0x104c1578e310a62)))) (q (q (q (w 0x39b44a681d11d66 0xe9a02ac0551342 0x52e37f8e670376 0xf344d0815189aa) (w 0x30d20a9c3c907a6 0x15602a8155877e 0x1541cb81551299 0x14c0c581ff02a6)) (q (w 0x174010809f007e 0xfe13d81f08043 0x1492029c10f1125 0x24ea02ac4df027e) (w 0x4c204fc397027a 0xd3c1a687270eba 0x297461b82b50d96 0x3ac0444131950e))) (q (q (w 0xc9418b82b48113 0x4c43ce808882ab 0x4c629a88071016 0x1dcc542808902a9) (w 0x21a452e8a8714ae 0x5560ed853510ba 0x20fa0acca731661 0x14fc5e741bb85c2)) (q (w 0x75e02087968393 0xe5c0f8c13d12a5 0x72451241ff9226 0x1024118c5dd0b56) (w 0x356c29a81db0e3a 0x24d4073857516fe 0xdf41bd811f198e 0x9b61e483d3134e))))) (q (q (q (q (w 0x244c29a81db0461 0x1024272802100ba 0xf6c0eb42318e3a 0xac45bf8bbf0192) (w 0xdc12280db1126 0xc5c1af836112e2 0x29542098325063a 0x5545438a570ee6)) (q (w 0x8c442e886910be 0x76c50589f111d6 0x244c0ff826d0a6a 0xc010898d00ba) (w 0x32638e840909ca 0x4c408f837f134d 0x25c418e8a8502ae 0x36c44982f503c6))) (q (q (w 0x15641af8361006e 0x15bc2b98935198e 0x27c447580c90aea 0x9b429a81db1416) (w 0x263402e891303fe 0x102427280210006 0x1ebc1b040c98e3a 0x24d4052897106be)) (q (w 0x263406484d50766 0x102427280210006 0x3a0473940a58e3a 0x2634064ca4d12e2) (w 0x8405289530006 0x29638e840909ca 0x27c47c413198e2 0x14e0298934813f)))) (q (q (q (w 0x24d46a18367158e 0x281416082e882ab 0x2560cc8587012a 0x22bc3b987b302c5) (w 0xaa46ec82790286 0x6660ed85350572 0x29540b180b109f1 0x664434885f0ee6)) (q (w 0x1dd42098aa50b52 0xae41548dd90f02 0x104a058c53503b6 0x5320ccc1db05a2) (w 0x32d20a6c53503b6 0x223c27c84390c7e 0x21ec13e801f107e 0x1e0c02a88190efa))) (q (q (w 0x130c624853f192a 0x2cc13c85e3130a 0x25fc4bd88c119fa 0xf5c1ea853503b6) (w 0x39c2ba83d312ea 0x125440c8cec803f 0x13e464a82990116 0x2246318163031a)) (q (w 0x1eac3e48a550faa 0x217c431855b0ee6 0x15d400f885d10d2 0x306448d8eb501ce) (w 0x25ec460895701e6 0xf5429a81db12fe 0xea40bc828f07ae 0xf241e689770dfe)))))) (q (q (q (q (q (w 0x246c6b78062803f 0x7c1178989077e 0x1c741d483a70e5a 0xf344bb86ff0792) (w 0x25dc1e48254803f 0xf4c4ba893b079a 0x7e04f88f9003e 0x1d9c06f812102ad)) (q (w 0x32d459b8b93084a 0x19ac4c482250c7e 0x46c04484730b1e 0x15b42b78573025a) (w 0x2104543879d0faa 0x201c405880d01ea 0x3ad4542898b1196 0x76c4bf897b1182))) (q (q (w 0x29400f828f0a6a 0x263402e88f9013e 0x1c7420484e50006 0x2a1c08d40558262) (w 0x9640584063900e 0x15d411182b110be 0x25fc4bd88c101ce 0x22e49d853503b6)) (q (w 0x8f463e858702b5 0x104c0ca8315034a 0x25fc460898d0812 0x246c04f88f903b6) (w 0x21940e640b38732 0x87c15c80b3101e 0x1bfc070853503b6 0x15449d808b1236)))) (q (q (q (w 0x17447c809f003e 0xc098898d014a 0x2ce38e840909ca 0x11cc33e81b518f9) (w 0x1bfc07080b30ada 0x7c02a808b1236 0x17447c809f131a 0x10242728003014a)) (q (w 0xfa059c1310e3a 0x1fdc3fa8865114e 0x5ec1a8820b073e 0x37643c187a51bc2) (w 0x16a42d782b901be 0x1bdc29a81db154a 0x295443280ac807f 0x201c404880f150e))) (q (q (w 0x14d40ed82b9007e 0x217c4538142807f 0x26240048d311012 0x15bc2b984e902e2) (w 0x135437b803f0ada 0x36c06f80eb0166 0x76c4bf897b1182 0x15449d808b0a6a)) (q (w 0x23e404f898d003e 0xc4ab80a500ba 0x4c438e840909ca 0x53415c81948013) (w 0xfe29a81db0562 0x17cc3c7820b056d 0x153c3b188a70d1e 0x81c19587fd02e6))))) (q (q (q (w 0x76c2098dd9078a 0x183c59b82fc815b 0x15ac0b184f50046 0x2a1c52a879d0faa) (w 0x201c404880b101a 0x262463e8183015a 0x11cc0b8866b0cfa 0xfc2b6856f0ae6)) (q (w 0x23041cc86ff01c2 0x14d40ed897f12f6 0x15449d808b1236 0x23e404f898d003e) (w 0xc4ab80a500ba 0x4c438e840909ca 0xac4058403f8012 0x3912056c53503b6))) (q (q (w 0x58c0118a670252 0x5cc457877302ba 0x23042098dd90656 0x24ec0ed897f12f6) (w 0x15bc2b980630dee 0xfc26a86f7015a 0x25fc4bd88c10012 0x29400f809f0a6a)) (w 0x1744c688f900aa 0x1c7420484e50006 0x98262 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257819062239384),(1,76775054641742657115570229),(2,974901),(3,102762421323925919114043412),(4,67704531902892044058107948),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(15,344402977359081803485593665189194477502501),(16,42208120870462020589724817653578080292),(20,357259201244861745095450125093899750636000385168761055266709266628614),(23,315817929674921976922263486432884707467296),(24,8707854109071897698437),(26,76775054551657472173531254),(40,1126002723462176941),(41,9297974253752610340892),(42,67704531902892044058107945),(44,484583194484848313484609682312212359970820),(45,1188972292932182020),(46,1144037463540572278),(50,1139548159443837101),(52,6899870508621260685452),(53,139653614125096),(54,102815679930525),(55,756688309946753156),(57,76473302901278406086074432),(58,4706083593994918269281531493286020),(60,2787889910604369205882404728529762579614146693),(62,9334975827192111595665),(67,7971868418978875625020946746196004),(68,693273021504043192437245681669),(69,16443309677922160324658556001755829553919628124185),(70,14942214005766452543494),(74,76472712330718781350584469),(78,8265006132368407511192),(79,810731500172943412),(80,95668115996806),(82,67704531902892044058107940),(85,99508755431452),(90,1139539912435392675),(98,210015244378174),(100,138550613188673),(101,99517413400709),(105,117658147291287),(106,139654889914487),(110,12544200349672429494291),(112,1139548158436941981),(113,693273020434064477219677478917),(121,1139515171880149149),(125,16980598842),(133,93091014735466093991051269),(142,42208120870463230253684446949348278425),(151,14362550358),(152,67706524191795947013578817),(153,6715385049086065410102),(154,344403809019173567484511448790031359442984),(155,9224353924389289558162),(156,58337570702943275355152518),(158,11342643257),(160,1603346895064113193),(162,963857191877664914),(163,963870386419851410),(165,1139515171880231093),(167,626469296887594293143093444636),(168,1139515171611779130),(169,76472823047191675164696639),(170,1135006623242420252),(171,1785012996066870552296478654775316),(172,1544804497485185075),(185,519972560624373212526065771457149558456326),(186,345765603100845316019676319616147666444438),(191,1053962173263708200),(194,9334908288042717855772),(200,76472491032849636998193286),(204,792310943992125014241410588697),(211,12986944727638819987479),(214,13134563722822712401961),(215,34897455101275552323140190044093742336648392548358),(219,1144037465621479585),(220,6641589044697962897460),(221,103064505083265500657819673),(222,1153060607592185900),(223,8117540287062857556101),(228,1144052858851352768),(230,7139853889981332514740948290666528),(231,693273020434064475570141560849),(234,250091696476507745731731668997),(239,12544740816812287483957),(241,102815948365981),(246,869290396399902854),(248,138548666114088),(251,139652339499127),(252,1013416029299327112),(253,1013416030708703366),(256,7748648029807043737514206829142054),(258,63473212956931658525613687957230845958),(263,124825317342716425280978979),(268,139104999973021),(270,846786653429897556466059370521),(272,732891937394538163725098360867),(278,732891937394506636878170759173),(282,107598235323386772274356229),(285,139103724904663),(286,9335110950025614958756),(287,190088477479989812398885443746887658167445924260151321),(289,1032508789162550651258862338068),(304,1026919682631073957),(307,1044930232648343685),(308,1126006022265561242),(313,1324083581899038754),(314,13134568224772870971428),(315,6494042136800291741832),(316,12986944725439595782176),(319,126455985315986),(321,6899798442230055862412),(322,1044962120432017571),(324,1324083581899038757),(326,1035927981531652258),(328,140754468700347),(330,1157531219388539030),(331,1035911481004564505),(339,15975132598552018321428),(342,16912818262),(345,819686471887028249),(346,285874654246208552100099184605023467126382968501747716),(356,9445602263283052814470),(358,10367362937489166041120),(361,19607898005299889564447825843500253192),(362,1144013822497103998),(365,56523960545025250742829084),(366,75564542176938467574038662),(367,138551351525429),(368,130869798934401971676061721),(378,1967611628648458475278250492985361),(382,285857938220849641622931994260996286485549685948858372),(383,76776013958020481024483478),(387,9224407969235226517672),(389,131403183644834),(392,272379452591685075323450630176),(393,11437260579666835849238),(413,13577290084189758423057),(415,1499271),(437,14093884494344469831742),(438,1035953270700711973),(444,12752183431),(456,12886155328),(470,76772582480766219212824629),(483,1892568),(492,1892567),(493,14093884496543493054526),(499,1582186424452580546205703156662278),(501,869299743993495686),(503,8412670144302153113621),(506,9445881510102939951297),(513,7527113843724837322886),(522,84628386424216047893815318),(532,887298196832829572),(533,109412279795844),(534,950348591616016516),(535,1022406185653944452),(539,1135035763789561884),(540,1459221259950268420),(547,1053968221517553861),(550,1026937276964839556),(552,2576128491667399616552897576304646),(553,2670663),(555,15436792007),(558,869294795788623926),(559,17114833065),(561,8560266639634079228068),(567,693273020692386448246155976724),(568,6288096687799387845233118347198519),(569,139104060407995),(572,770037092184147794407211909142),(573,923326993851793540),(576,1769969634238832644),(578,986377388634980484),(579,1058434982672908420),(583,1892565),(584,12544182333624451440660),(589,70126110225840184721735812),(597,71334482607099957166186636),(598,4259615215969825411185515176203802978713583622),(600,9371810785588483047579),(601,963863239258193972),(602,1582191373794627735529869023510532),(603,1445786879274057776),(608,12885606464),(613,123159329734800),(618,1523770),(625,981902380739747986),(637,1139531116745236628),(650,130857387704535),(651,12618104422856315822087),(652,15436800193),(654,1026919682362613907),(659,118761685926023),(667,118211795853469),(669,1040449725718257817),(684,12147990675),(688,1153061707172241598),(690,628949106344103781104203817110),(692,963886882651070610),(696,106390158035981287140098077),(699,17047412862),(702,1053966022695624867),(708,68915450214100051573244036),(719,1135030266232471708),(721,1044949476047913029),(731,17249067104),(732,12913288357382577635358),(737,1008928926708973726),(738,1144037465621479582),(739,1144037465621446814),(754,42706013458937791491478316401236033688),(756,2619734914735068463108),(758,819740898450915381),(759,3514709),(769,1053968771944571042),(811,141304290852960),(812,16913326166),(813,4605269957576641661647759859619637851299495942),(817,77380661294717442215755945),(823,8523265057397478129798),(826,9371986446866886082728),(835,76170960671323168414474373),(840,12482682909),(846,11437553315291949621286),(847,8707655931444424056965),(848,131407344877742),(849,139654017663150),(851,12544200349672429264915),(856,1144042962843959422),(863,1720444884026638398),(866,105563317280821),(886,9445872513900009537727),(887,139103792013465),(896,1148524019731210374),(905,105565599793205),(911,9445872513899068489756),(918,139653010940059),(920,636378257774015594384877731990),(923,1032469801304868079467978063892),(933,1148522371134759059),(939,14351864145614343290884),(941,14499438098204019703812),(942,14647012050793696116740),(944,9445602261084298018950),(946,14610172612439680614406),(947,15089733908562725355524),(948,15089787958356128956422),(949,1040453574143393942),(950,99517144998021),(951,3481897),(953,3547417),(958,3219725),(961,14462598659850004201478),(962,15827743286948316454924),(963,14794640053176776130566),(965,15436816583),(969,17946626627417278626491726053383602196),(974,3449113),(976,3514649),(977,1013430876733325508),(979,127008760971375),(980,3416349),(986,3186983),(988,138551351279669),(989,2679079),(993,3449129),(994,2109509264084285687177835008262164),(996,3547433),(997,3219755),(1002,3481969),(1006,138551351410741),(1010,3547445),(1016,3547447),(1026,138551351525556),(1032,12544222866021097381913),(1035,14499618272979467206722),(1039,3252551),(1042,139105000063169),(1043,1040453574210543766),(1045,14610298737421724516418),(1046,104465886945443),(1049,76775054659769703767113875),(1051,2793753),(1052,3449173),(1056,3383639),(1058,129757876101284),(1060,774708206148550700),(1062,756693807639068712),(1063,1144003375592931454),(1074,3514721),(1078,3416421),(1079,3449189),(1080,3481957),(1083,126454710026372),(1086,76776124665503221772820606),(1088,864780198695960640),(1093,729666712316706840),(1094,9335083928427649278085),(1096,15237560108916392214578),(1097,138549337931908),(1098,77380624540873864767701020),(1099,954852191243370580),(1100,12617996332616766644249),(1101,15101239489),(1102,70125962651879894840049796),(1103,10330573028832560971783),(1104,65893984305373307922112576),(1105,9372085521654668328988),(1106,1053962173800874068),(1119,2576106206328656309979313431003161),(1124,1153061709319815390),(1125,15637839924),(1128,93696104730989123407880230),(1129,963875885588340800),(1132,8412471988114417819676),(1138,121510733242538),(1150,12581116359116990382112),(1155,17248010336),(1167,1148557009174143198),(1172,1053962173263609884),(1183,140202900865211),(1186,75564763632451740893315206),(1187,9224214298506116071558),(1197,17181761749),(1200,62870636635070970534658181),(1214,972895729294188692),(1216,1148522920890466438),(1224,837769594772398143),(1227,1153060607123234942),(1238,76775054659769704774033558),(1241,869299743725060230),(1243,7010587004059828691102),(1250,14647012061241271173124),(1252,869292046472691846),(1260,8043699254927503499411),(1263,2548021),(1265,869290396399935622),(1269,137454658732236),(1275,1130524467246309524),(1277,9445602264932320256134),(1281,1067479020399337635),(1282,1139541012483776675),(1284,869292046204256390),(1286,8523364142088851890310),(1288,126458199982199),(1311,12986944725439058542621),(1313,6937351636592926365221033232228383),(1314,16980598910),(1315,103366736637259346346434585),(1317,1126002723462045853),(1318,12148121769),(1319,3416373),(1320,1126020315916615837),(1321,2150158270771006118228631549427716),(1322,3416405),(1323,3547457),(1325,1026915284316102803),(1326,3383607),(1328,137454121869459),(1329,17181614233),(1331,23575750763100529028571140),(1333,17281748935912820717339926705188552712),(1334,9335106465120168443968),(1335,137454121869525),(1336,3449175),(1339,8117409651884117090444),(1340,38386973832960382882734105),(1341,1139548160517644445),(1342,14295670931),(1343,106390158035981836896362528),(1344,100065961246871),(1345,139103389237435),(1346,96717644530288697490612249),(1347,3383679),(1349,1130533264211386532),(1350,75565907425167600715538579),(1351,972895731307823254),(1354,1040449173949014168),(1355,8302007727800892956829),(1356,963870936712544402),(1357,2150158270771006118235229424582662),(1358,2393542229418190921537392270819348),(1359,115457101795695840444506167),(1360,17181630677),(1361,2548009),(1364,141300197654580),(1365,141299324289076),(1366,954858789118541908),(1367,139103791751321),(1370,1876184),(1371,1153060609606852781),(1372,12147957907),(1373,1062977070777532579),(1374,1144016568389738549),(1375,12544177830023884120084),(1376,1900697),(1377,1769641),(1378,1384601),(1379,12148088995),(1380,141301472280660),(1381,959375033398083718),(1382,17181769943),(1383,128658297274572),(1384,579421832369809290518511001762),(1385,16845856894),(1386,117659959255191),(1389,1044961022799683748),(1390,16980443329),(1391,9372085528807870210174),(1393,554663635604186041877978603668),(1394,1745065),(1395,1062977070778040533),(1396,1040450275608510614),(1397,1148520721598955670),(1398,12148121763),(1402,16980312257),(1405,138550546104385),(1407,140204712984792),(1408,217903139613411998060121235461),(1409,106115422937238),(1410,1144041309146636312),(1411,15101075625),(1412,102266124640309),(1413,765076263939606970228950638612),(1414,8006711177442403483794),(1415,1843369),(1416,1022438076189417620),(1418,140200283398294),(1419,16118796210816062383851914162965127193),(1420,141301472829524),(1421,9335025397028340801693),(1423,1049434381964599461),(1425,9408979025751650787518),(1426,70428452361209934345855129),(1427,693275741697817784297118154772),(1428,138550947881005),(1429,140204713132252),(1430,11437553315291949621270),(1431,139653413519479),(1432,1720444882952634419),(1435,13577290084191100739601),(1438,1765440743830511650),(1439,990910679573217485),(1440,9224214310602019152016),(1441,14093884494345342009395),(1442,120960709206164),(1444,127008962699430),(1445,15503532185),(1446,9335110950025413558412),(1448,693275741660924309344107044884),(1449,1044961022799282309),(1450,139103993372892),(1452,8707786537483153735837),(1453,1153060607593390253),(1454,102761941677051505598177305),(1456,1892505),(1457,118210252169369),(1458,3122224120148755144278218918196238449356472324),(1459,17114603673),(1460,129757741858980),(1461,17181745377),(1462,102762273731958381172138013),(1463,17181745321),(1464,16980385945),(1465,2097305),(1466,2097367),(1467,140754535039062),(1469,127008022798489),(1470,17181630633),(1471,693275741587177865995402526740),(1472,139653413257335),(1474,2109531549725297279084583215955976),(1475,17114833049),(1476,16911966267),(1477,106115422937257),(1479,139105067114701),(1480,257522056795314166893839196185),(1481,123314344747336099095494722),(1482,127006345191593),(1483,8707786535833684967581),(1484,16980386008),(1485,2097377),(1486,17181761752),(1487,14295670941),(1488,14295670937),(1489,125908847075538),(1490,9371810779537410039833),(1491,106389051208817216625811481),(1492,139652339515511),(1493,1031448572636504228),(1495,93694961032856553415655449),(1496,89466672332408328712167432),(1498,15101255873),(1499,6896781864114308599321605406228500),(1500,11363446581224343371796),(1501,11363649243207575085076),(1502,1582191373794443236556237485244420),(1505,9371999959316109738182),(1508,93696104703966975753502742),(1511,1144052858851360960),(1516,1044931881915957393),(1518,76473302856242410617045036),(1519,797232803100295327),(1521,837765198806908986),(1522,103367511405016791560798230),(1527,1053967671761666148),(1528,783714856385847430),(1529,1135024762365157471),(1533,463042169349179571497212215443),(1535,121510733267131),(1538,139104999932097),(1540,8412471985915394564120),(1541,1126029112211103917),(1542,129205368479917),(1545,106115422937254),(1546,8670987623278172209315),(1547,120409275457693),(1548,1126004372998037667),(1550,15503646889),(1552,1071984270166999255),(1553,68626101373420936270873794360755544146),(1554,99517413359749),(1555,102266125385793),(1558,3023145),(1559,10367507069172064059424),(1560,93998336303003415255498774),(1561,9445872497404179644460),(1563,421969742677092898114105378711087295365124),(1564,12080119860),(1565,14496301120),(1566,319780864324141062),(1567,131407546204334),(1568,1720444884563222575),(1569,77078245444444386833711255),(1570,9445872497405522714708),(1572,262472608100405034160608231430),(1575,130857387704486),(1576,102767181178441356223422489),(1577,65289927305006456155340949),(1578,140753059455191),(1579,1040449725382819976),(1580,17181761751),(1582,1008892082800304153),(1584,105564995911839),(1585,693275741697817789794676277265),(1586,17181933783),(1587,1022439175701061830),(1588,141304223744064),(1590,2097381),(1592,1482789),(1593,1144037465016688736),(1597,1053962173263904832),(1599,15637938240),(1600,111229698818212720385261616),(1603,118210856222784),(1604,1900759),(1607,1876183),(1608,1035928530884796566),(1613,963857191877664917),(1614,15385021453372368330777),(1615,963870936712544405),(1616,3969935579210124275924335878846167041876238372),(1617,107598382910851810972770345),(1623,129757876101325),(1624,1324119316966465570),(1625,14093884494344469569567),(1626,13577375654233758277680),(1628,12544222869320035377172),(1629,1603340298196131876),(1633,2064617),(1634,2064470),(1636,1892577),(1637,2064609),(1638,14610312254268725903426),(1639,569517102022847943322591494295),(1644,99517413433477),(1648,12544213862120780636180),(1649,1139548160047939757),(1651,1531272257522393108),(1652,2190757758042249769719333323456529),(1653,17114529985),(1656,911213333151293993681112391721),(1658,1125988977083465860),(1660,9371909848834950332535),(1662,106390158035981287140532256),(1665,815240603533221972),(1667,13134568226422339739683),(1669,105564659392553),(1672,1139548708125802560),(1674,138554170360012),(1675,31058125321384038766863754439154514044222273798148),(1676,49187399129973816013843761743979102216),(1677,89464347826477860678557704),(1678,1144031963969200247),(1679,732891939054749633958316810245),(1681,104465886912675),(1682,254443782487278882599412736104065745586019662980874256),(1683,202317388120143),(1687,2048768509300306193827614299308036),(1689,11363649242107258019859),(1693,864790644794064940),(1694,17114661057),(1695,12544200349122673451028),(1696,864791187838803993),(1698,17114636513),(1699,1040450275608289427),(1700,55012803243485373355442204),(1701,1035927430970384412),(1703,126456789991510),(1705,15369773249),(1707,70126220951332925597876386),(1709,2892057),(1710,8117553783565471350924),(1711,8560320693277451124884),(1714,819743653069250706),(1715,138550545227805),(1718,128654404575399),(1719,1126004372997906579),(1720,76171550863545237931008132),(1723,1153061709118038183),(1724,122060220833990),(1726,1144031963566235676),(1728,8671001134076987064454),(1729,17114833112),(1730,2097365),(1731,120960574849172),(1732,17114833128),(1733,693275741697817783197606526996),(1734,140204712935634),(1735,19608019702233996458672799008914849812),(1736,1144031967324332116),(1737,2072801),(1738,139103322153113),(1739,2810165),(1740,250093207596888775321025060889),(1741,1761449),(1742,240188780625134525141582323732),(1743,19607897928538539447156311339269521416),(1746,140754468831467),(1749,16980123801),(1750,314470320990737138909272211462),(1751,16980287681),(1752,89464237146016167670128678),(1755,140754468692181),(1756,13577299091390623776813),(1759,2097321),(1760,70126220951332925597876389),(1762,6937351636593147726148268479406105),(1763,990910679573217413),(1765,2150175607069896720337866078683142),(1766,124827162323397161555517525),(1768,12147990681),(1770,2576170576490284032236265043787782),(1771,990910679707459780),(1777,846789374619841371450957799494),(1778,17114661089),(1779,1144037465621504158),(1780,76775054655265005635027096),(1781,77682892794679637986435222),(1782,633902377437122862257838407832),(1783,140754468831419),(1784,421996660355358394052522362193109764456468),(1785,1582191373794258791636246970105860),(1787,17114603736),(1790,12986944728738331500553),(1791,1657384043479703561),(1793,982954919004746136508650536964),(1795,31060344256422155993830572333275958307556545470470),(1796,7221379650771543236786418746949652),(1799,9224371956933029175443),(1801,15369412771),(1803,1153060607123480733),(1804,16845996219),(1808,819754098428944409),(1811,864783497632882741),(1813,127005875265686),(1814,75566350083974975632769174),(1815,11341864985),(1816,1008923978503487577),(1817,1008923970248548377),(1818,7896071203610115440665),(1819,12953387048),(1820,12080062489),(1821,9335016377732713341080),(1824,115457101795695840645857311),(1825,65139919988403118505392991128179048454),(1827,16912818260),(1830,127005875314838),(1831,1144014922008813694),(1833,1153060609606901989),(1834,1153060609606901933),(1835,17248862401),(1836,141298787926060),(1838,100066900230198),(1839,77078245372373047088341154),(1840,140754468946013),(1843,139100973129882),(1844,1144013822496849985),(1847,99517144072220),(1848,1126029112009662618),(1851,15570837630),(1852,9335029885232792117401),(1854,17114816570),(1855,1135006623510864018),(1859,76776124651994073097543806),(1861,693275741697817789794676293649),(1862,14093884496544902397999),(1865,129205166956698),(1866,1139536614571860141),(1867,103371053355536372497842243),(1868,140754468946125),(1869,17114833101),(1870,972894631594532997),(1872,9371810785588483047585),(1873,126459139391593),(1874,98966516015163),(1877,846789374619841371450957774870),(1879,93694961032856553415680025),(1880,628943363688170165234767929497),(1881,1008898681950707761),(1883,17114603733),(1887,126456320917569),(1891,1035953820524650642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2376020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c113823f1311 0x23040b986f31726 0x33f4543897f12f6 0x21940e6856d04f2) (w 0x240cc8807101e 0x263400f80551276 0x76c29a809f014a 0x4c447c80eb01be)) (q (w 0x1c7402e84e50006 0x89c3b3403f8812 0x1a3c09a8b931312 0xfc26186b90bc2) (w 0x246c4bf897b1182 0x20343ea83210116 0x203c43281cd0ada 0x15449d80090332))) (q (q (w 0x27c052898d003e 0x3ac06f81db0a6a 0x1394001813111f2 0xfe204871d00ba) (w 0x19cc38c8a8b1311 0x6e46fe40638cd6 0xfc0b1802305fa 0x9e40e6856d00c6)) (q (w 0x2a1c3ce886519fa 0x664403880b101e 0x7c02a893b0012 0x23044c680a5043e) (w 0x14d40ed897f12f6 0xc098809f11f2 0x102438e805d09ca 0x1b5c2708a8c8013)))) (q (q (q (w 0x2b8c53b80d90106 0x92455d401f8302 0x156251803c807f 0x261c5168c710041) (w 0x1c7420484e50006 0x91442640098012 0x2122010c93904ae 0x84125824104a2)) (q (w 0x34401b842c8043 0x18e541835f06c2 0x25c41af8ab91cfd 0x42407c842c8117) (w 0x2b66648008814b 0x62058c44d08cd 0xd02059ca8d0e0e 0xbac17480d9857a))) (q (q (w 0x2b60568a3681bf 0x14a075c2db06c9 0x3462029c93501fa 0x20c05940f59a36) (w 0x15fc494411b94ee 0xeec38f41218cfa 0xebc07d874d077a 0x4b62c68b5a81f7)) (q (w 0x48638b81210e29 0xd840318627193d 0x33c2c44063952a 0xeac09b800d002e) (w 0xd7a098c6890cc2 0x6409b813585b2 0x22098c1310cfa 0x572056c0ad1b26))))) (q (q (q (q (w 0x1da0a1c1d101ce 0x1b3427b4027804e 0x53637f882480ef 0x23420adc4091009) (w 0x161c74a4171800a 0x5ee0228c3c82e7 0x53a0cacd410565 0x1b746f1414f894a)) (q (w 0x6960028a9c8333 0x34ba0dac5411649 0x11422841b9884e 0x54e0a98a2e808b) (w 0x2c5a0e6c39705e9 0x24403c41d7871a 0x666297819880f3 0x1e20ffc52f16d9))) (q (q (w 0x9c4100407988fa 0x8065438a5d0d26 0x2b438e8b051221 0x22e1df808a840f) (w 0x1bac4be80a50369 0x24cc09d85411c56 0xcfc6e8808b1afa 0x2e041ec8ba88117)) (q (w 0x144c6808b014b 0x22e10380ad0e3a 0x24f20dacd9b12a1 0x82e5c08ba916f6) (w 0x24ec4c58b7b03ed 0x14f45cc4223800a 0x39e45cc811c844f 0x2ea44638190823b)))) (q (q (q (w 0x26b2118cdd1023a 0x15045b186eb02ea 0x10246e8812f0276 0x8c4052812f96e2) (w 0x7da052c28f09ca 0x29409dc98b07b2 0x64425940a5800a 0xcfc0978dd1023a)) (q (w 0x88c105800509ca 0x1c740458207014a 0x22e05686df0dba 0x28dc05686dd0cb1) (w 0x55c08f8c90814b 0xf2451581db0a6a 0x1bfc5978307044e 0x20441e481ba823b))) (q (q (w 0x1d346be837d143e 0x33e43738d1d019a 0x1b0c0a48063152a 0xd7c1b08037067e) (w 0xd8406d811d07b2 0xe5c193828f06be 0x25bc2ac827e80c7 0x28c440881411266)) (q (w 0x20246478a5510da 0x2cbc1138a2b150a 0x35f208ec6c3064e 0x52454a8d1d0766) (w 0x18c26a83cd023a 0x22c05280ad0dba 0xf3408e83d90e3a 0x2b436e806309aa)))))) (q (q (q (q (q (w 0x18e04580a50e3a 0x2ea206bc0d70ad1 0x1c740568b810476 0xb8208ec063014a) (w 0x20446ce883f0e42 0x14d4361832701ce 0x6144c8412f8116 0x1b7c4d0812f0792)) (q (w 0x294031811d0012 0x12f467880f4814b 0x10c42358465009e 0x89468b40f58c7e) (w 0x1edc07a86130c2e 0x33f431f8cb5102e 0x21944d1808904f2 0x21b43ce87c30faa))) (q (q (w 0x19d429f845514aa 0x202c406880f0c8e 0x14d40528a851012 0x23144cc89a103b6) (w 0x1b7c5c08ba9132a 0x1c7408e80090d82 0x22c1cb8327051e 0x33c099400980c6)) (q (w 0xd7c1b083a7006e 0xf4c4c88e670dfe 0xf340a840638792 0x3074597408b8792) (w 0xf640da40a59296 0x25445638d4a81eb 0x1b7407a80a4823b 0x296004871d015a)))) (q (q (q (w 0x1b7436f8e5d1279 0x2eba004c009015a 0x1b7c52e8a871686 0x26052800881eb) (w 0x24ea052c03719e9 0x4ea097c3970726 0x2438e80ad000a 0x454080888a8267)) (q (w 0x24441ec8a9506c2 0x28da09dc1331212 0x3ac20a0c13b16c2 0x2e8450c8d910a82) (w 0x10240a08b71006a 0x4ec14781330e3a 0x25245a58a18806b 0x4ec01a81331742))) (q (q (w 0x24242478910806b 0x2dc450d413b8266 0x267436f814180ba 0x4ec01a871d0812) (w 0xd609d8ba10266 0x5462ca85850165 0x281438c4175803e 0x15440fb805c830b)) (q (w 0x4cc4c141918a82 0x1c740a041b5806a 0x6d400280ad0812 0x14ec4ba41418276) (w 0x1c7436f81f71316 0x6d46ca805c836b 0x6d64c684090e3a 0x174531874d1995))))) (q (q (q (q (w 0x6d4002871d0812 0xd601a813b0282 0x10a209dc4470a09 0x4cc6c8403b8076) (w 0x3fc21441418e3a 0x5820dac5051b8e 0x39fc4b84161859a 0xefc0ddc35f14fa)) (q (w 0x82e08881a2840f 0x2b20dac1b50a0d 0xa111c98303ee 0xe340ca4225800a) (w 0x179462a41958812 0x89e2a284d71af2 0x8c663980ad1429 0x1b5c37d86fd0275))) (q (q (w 0x156456388968277 0xe4c04f423b8eda 0x8bc5c2409f8292 0x5646e2423f863a) (w 0x4ac0acc479175e 0x10245e7425587a6 0x286c06a80ac84b3 0x4cc4a440d58e3a)) (q (w 0x8c638e823084db 0x7dc001871d0445 0x2862001c71d0812 0x326c1be42238266) (w 0x9ee64f809b061a 0x1d9441586710675 0xd3c3ae85b10b6a 0x1a3c68f834d1662)))) (q (q (q (w 0x8043e187d5175e 0x203452e8a8701ea 0x3d631f88071016 0x3542a38ccb04b1) (w 0x179c0df40d58e3a 0x11ac23280bf00de 0xb40158d5e837f 0x11ac23280bf00de)) (q (w 0x4fc565402b8882 0x2ba40df8227050a 0x149c323895b08aa 0x2b8a037c53f09ae) (w 0x314c54081c11bce 0x6fe22a8ae90a46 0x135c54b82071269 0x35429f81331436))) (q (q (w 0x35438e84090392 0x5240378a36840f 0x2b450d803501aa 0x1be103898d000a) (w 0x722013c77d004d 0x1c7420480d500de 0x81206acd9300df 0x4a45438865147e)) (q (w 0x16ac4958807101e 0x27746818a8502ae 0x2b41938a1311ae 0x327c0e682110282) (w 0xd7c045836101b6 0x76c13683970292 0xf4c19381d68117 0x2b4509899d0b56))))))) (q (q (q (q (q (q (w 0xc718808b1752 0x3540a4871d0462 0xe01a806f04da 0xe00183d90445) (w 0x1bac64f827b163d 0x1ba045c35f06c2 0x1934015406380c6 0x3d4209402b8a8e)) (q (w 0x54c7598a291342 0x287c46f89e51402 0x4a638e8ba9032a 0x27b447380f51461) (w 0xc9c5428a071446 0x31740948063134a 0x2ea40ca80d500de 0xac38e85470116))) (q (q (w 0xd40a4800308ae 0x95207ac003173e 0x252c49e85330b56 0x4a638e8ba9129a) (w 0x654094848f01e9 0x35401a81490116 0x38b2045c0030a8e 0x135437f83a901a6)) (q (w 0xd40a483c9079a 0x1bcc68f805881eb 0xf6c74b836d1462 0x1f0c0628a230a66) (w 0x202c4208a8710da 0xc9c54288071012 0x28ac38e81f7006a 0x3a8c01a812f09ca)))) (q (q (q (w 0xac07a895100b3 0xd4045814908ae 0x123c06a806f0006 0xf4c4d240c58006) (w 0x4a422b802b00b2 0x22c06280d5025e 0xf1c00180350292 0x25ba015c0030a8e)) (q (w 0x24cc43b8aed077e 0xd8453e81151636 0x1bc001802b0a8e 0xeac067883280b3) (w 0x22e2448667026e 0x86c08b84fb026d 0x22c3018017001e 0x78c344400f8dfe))) (q (q (w 0x14dc23981b50cbe 0x149c541800f0b2e 0x1c7402c8ebf09ae 0xac00185470292) (w 0x2ad401a80d500de 0xac1ec80030a8e 0x25bc10f80de801f 0x8fc5c280710cd6)) (q (w 0x28c02b8785166e 0x28c468f8201056a 0x1f544f688e7134a 0x203c52e8a870f86) (w 0x2a14403880b101a 0x1c745c08409064e 0x169423840599d46 0x29745438729134a))))) (q (q (q (q (w 0x2a1426a88070dee 0x135c031832700b2 0x11545158b81032a 0x3c0a4871d1bd2) (w 0x151c0158b1b18ba 0xd406a806f0006 0x25d2031c02b191e 0x76c02c83d30bda)) (q (w 0x16475284d480b3 0x322422d8dd70b2e 0x151c5158063191e 0x37a422a819500de) (w 0x354001871d001e 0x254401580350292 0xac0078de908aa 0x52438e80d50006))) (q (q (w 0x2b450c4003806a 0xc572871d165e 0xae2ac8a98801f 0x3e0018c1d001d) (w 0x56202ccb0f0005 0x8c471880638b56 0x284c1e9812b00b2 0x524001813d133a)) (q (w 0x3c5d480ad006a 0x2b94001400f8e3a 0x14cc031400f801e 0x366c00740358256) (w 0x14cc53f40038006 0x4c005888a801f 0x18e594897080b3 0x674041807b0805)))) (q (q (q (w 0x1c1c738406f8342 0x1d2c01080ea80e3 0x83a010c91712aa 0x39bc010408b8576) (w 0x20b4087847a8043 0x26a449b86b101fa 0x1c241b0895511e2 0xd7a051c7050e0e)) (q (w 0x85c6b68487006e 0xe9c1b0837b019e 0x28e1bc80a30752 0x138c185821b0db5) (w 0x305c6b7873b074e 0x84442740ad8e0a 0xde467a40c5806e 0x1ba206ac10f1a92))) (q (q (w 0x37e1be873d0a36 0xa8c2de8c9b06c5 0x3ae3a386e70cc6 0x37b207ac7471735) (w 0xb5c06341298a7a 0x4be0d4846e818f 0x26dc126805516b1 0x258202ac07b00be)) (q (w 0x1fc4db869f093e 0x1b24366865a80bf 0x1784533802509ea 0x32e40b18ce70b72) (w 0x37a012c78710b2 0x8bc14e407f8e86 0x326c1b040df8c7e 0x1d0c1be873d0382)))))) (q (q (q (q (q (w 0x54e66c8d708283 0x1dcc0a18935015a 0x1cf42d288991096 0x14c428783c909ca) (w 0xf2c4df8e7d0256 0x18ac0758cce815b 0x1cec3738d770b7a 0xdf451689070e7a)) (q (w 0x19744f540eb86f6 0x15840acce990e2a 0x68a0d4c73b0e2e 0x2e2473e409d813a) (w 0x2b407589a68347 0xf240a485cb0e8e 0x397a056c0030a1e 0x5f436d85c30436))) (q (q (w 0xea460b815309c6 0x5ea075c3a70e96 0x291c0c685e3014e 0x1e7442087a910c2) (w 0xf3c1e887990f36 0x39c2ba89a716a2 0x5e4069893506fa 0x2e244df83a901d6)) (q (w 0x13940a480ad145a 0x143c4c6840f0792 0x68c6628531099e 0x27604e82ca814f) (w 0x2b60e784c3185d 0x2914075c7430351 0x29c1e4800302a7 0x5ee0608202814f)))) (q (q (q (w 0x5020d1c4c30bc5 0x29140ca83c900fe 0x524053839703e2 0x1fe053809f0006) (w 0xe4c00183270049 0x17bc3d087db01da 0x960ed87e310ca 0x15602f818f00a9)) (q (w 0x119c3508c431c59 0xc202fc53f18ae 0xf40c9818f018e 0x184264843f00f2) (w 0x5f40408d150142 0xea46b882c3057a 0xb7c3ee8c17074e 0x1fc1e484090f72))) (q (q (w 0xebc73e403191da 0xf240a9807f0062 0xecc44a40318006 0xc5bb407f8762) (w 0x1ac37340a78062 0x5064518718818f 0x1ac44e08c0b12e5 0x15fc2c683b3077e)) (q (w 0x50638c8a2f0282 0x54e733819306c1 0x61c12b8c6105d5 0x14fc29284df085a) (w 0x129c4b98a4d1832 0x54c49b859d077e 0x399c5ff8a810e5a 0x5244d483cb1382))))) (q (q (q (q (w 0x289c47884e50812 0x29140a085cb0e32 0xc0188a3b0792 0xdec09f80c4830f) (w 0x61c1be835f06c2 0xc40018a270792 0x161c60586b0818b 0x24dc4b989c10b32)) (q (w 0xef41dd83af0e32 0x29141e480c5131e 0x31601880031476 0xdec2ac821101a9) (w 0x3561b4835f06c2 0x399c54082ff1471 0x5244d483cb1382 0xc451d8a450792))) (q (q (w 0xf2449b80d50006 0xc0188a3b148a 0x25cc09a83a6827f 0x4fc1d983bf1382) (w 0x289c52283c90e9a 0xc0188a3b018a 0x3cc4e040a7814e 0xebc49b80c592e6)) (q (w 0x29c4c783bd0776 0xc40018a3b0792 0x3ce02785a2814f 0x43c66c84a90139) (w 0x86c21787190d62 0xe9c54181530cce 0x399c06b818302fa 0x26a41e589c11ade)))) (q (q (q (w 0x23c41e484e50812 0x35451d8a450432 0x24dc51d8a450792 0xeec1d780c4813b) (w 0x52449b809d131e 0xc0188a3b0792 0x1e0a04ec0a70a1e 0x13e4056818d004e)) (q (w 0x1c640a0856d04f2 0x39c2078a0f11de 0x29344aa8e6702f2 0xf3c52283bf12e6) (w 0x1e6c52a87a907a2 0x4ac0a1879d10c2 0xecc4e0814b1352 0x28ec1e483bd131e))) (q (q (w 0x14c404e80030062 0xe9c09a840b014e 0xefc4e0898f12e6 0xf2404e83b3077a) (w 0xc0188a3b148a 0x861678020804f 0xd7c1b0821305b9 0x1c141fe83a71ade)) (q (w 0x330c6f24031867e 0x29e3a38c64813b 0xea413587330c71 0x1cc408f8a810626) (w 0x191c29f8acd08aa 0xc4c74584b4815b 0x3160958baf1486 0x1d1448c8e9b0241)))))))) (q (q (q (q (q (q (q (w 0x1e2b9800681ab 0x6a2090c3fd01d5 0x398469f413587fa 0x1bb448f413f94aa) (w 0x5063a385bb1646 0x4a462a8629123d 0x1e6a094c7470b76 0x39c0958143027e)) (q (w 0x2dd209fc003148a 0x241c09f41438e86 0xc4d08a1f145a 0x277c0b8414b9c66) (w 0x14943c5852a82a7 0x19f42bf86b082f3 0x1c620c3c717025a 0x355c33e8365012a))) (q (q (w 0x6fc36c8bc31b82 0xac10880a4812b 0xae2ac835f06c2 0x4ac0ed802702ad) (w 0x28dc0568a24814b 0x21043ce8089018a 0x2a14403880b14ba 0x14d40648953064e)) (q (w 0x1c1404e8a2d03b6 0x27c450580270292 0x92c0aa40ad934e 0x15b4017849a8193) (w 0x9ac571846b1692 0xc4c1b880db009e 0x47c5408b7f02c2 0x31643238deb08aa)))) (q (q (q (w 0x28dc29f8a5d0f3a 0x14d420988071016 0x5240538a2d03b6 0x269c01384e50812) (w 0x28b2017c953064e 0x2974403809d150a 0xc9c0178a25175e 0xd2c49a80c912a6)) (q (w 0x2b403184d50766 0x462031c027134e 0x2c5401b80cd0062 0x2e241af836109aa) (w 0xc6272814900c6 0x1d945dc810b1c05 0x49c1a1831b004a 0x3b401381a50246))) (q (q (w 0x3452012c1db0a6a 0x30346b883a900aa 0xff44a28a4b182e 0x149202ac8ed0e0a) (w 0x35c4449873509be 0x712031c1e30e0a 0x26042e0817d128e 0xa3415583370142)) (q (w 0x934040806700d2 0x2df429f8deb00c6 0x47c0958a250ca2 0x14d402a89a7034a) (w 0x9c07a8a2d03b6 0x263407688ed0e0a 0x56c6b3893503c6 0xd0c017405595f6))))) (q (q (q (q (w 0x10fc02f402f934e 0x35c468a80610992 0x1444a28c17181a 0x23b4382802f07fa) (w 0x28b40ed81a4805f 0x26344d380f50256 0x189c318846880bf 0x38b449f84c9087e)) (q (w 0x35c68a806115d6 0xea46068d7101a6 0x17c1fe8945182e 0x1540178a250a62) (w 0x23b44c6893501da 0x56c57d8d670e0a 0x9c27281490062 0xc609581a4805f))) (q (q (w 0xba02ac45f005d 0x56439c405f8286 0x100402f85c300c3 0x1c5c2c3821901d6) (w 0xbc0018a450e86 0x17742d2806080bf 0xc9c209880f10ca 0x53c5ee81db0a6a)) (q (w 0x9c02f84d50762 0x1c542b68e9b00aa 0x1c5c2c382190316 0xbc0018a450e86) (w 0x186094814080bf 0x1842ce855d1191 0x4c2030c74318b2 0x1c5c74d8d450afe)))) (q (q (q (w 0x24ba031c7430e2a 0xc9c05240678296 0x15448b891d125a 0x4fc4a5406980be) (w 0x3cc0b1409d927a 0x202c52a879d09f2 0xc4420984bd1012 0x19c034809d064e)) (q (w 0xd94323862f01b6 0x86c16582d9187e 0x1ce454183ab0d1a 0x12242ae855f0ac6) (w 0x18c62e859d1c66 0x3ac1ff83fd00c2 0x15401384e50292 0x19ac38b856d1d36))) (q (q (w 0xbc52287430e2a 0x3622030c05f0006 0x18601780611196 0x157420984b70e71) (w 0x24a462e83270c7e 0x19f406a89171262 0x309c1d883b3156e 0x3a6c02a802709aa)) (q (w 0x1d0c38a866b0e2e 0x17c001802f148a 0x23643c9893080c7 0x245c48c8c5d156e) (w 0x3b41de83bb01f6 0x19ac02f806300c2 0x291402a87430e2a 0xbe0138003005e)))))) (q (q (q (q (q (w 0x1560d080b70339 0x861fe80210145 0x8426a83b10155 0x7c473e81208043) (w 0x27c01083b309aa 0xbc1c68397032a 0x28ea010c0030292 0x2f0a017c0210006)) (q (w 0x1b645408d571d26 0x115429f81bf0aca 0x31451c8a270c8e 0x283c20481491352) (w 0x201c4208a5d13ea 0x104c405879d0112 0x14d44aa8327004e 0xc0108a2f03b6))) (q (q (w 0xae2bb802a80bf 0x291416a821900be 0x844788149005e 0x61c6f7402f8006) (w 0xefc4b98ad30e9a 0x8401789371476 0x34fc513405f8006 0x104c4048a550aee)) (q (w 0x9c5268955064e 0xefc4b980e703a2 0x24dc02f8a2f0aea 0xbe0108003005e) (w 0x14fc32384550129 0x26a40628a271472 0x27d450784090292 0x297410c83b112e6)))) (q (q (q (w 0x1e7404488071082 0x9c19384131016 0x1fc483853503b6 0x24dc16a8955148a) (w 0xbc4e08a3b0766 0x52401580030042 0x29141d9893711e2 0x8401789c11476)) (q (w 0x2cc427402b8006 0xbe0f18173111a 0x8a4106815306b9 0x9404687d1056e) (w 0x283c477832b0636 0x3840178a3513ea 0xeec4b983af1382 0x69409380310686))) (q (q (w 0x14d407681db004e 0xef449b8219145e 0xac4c78a3b148a 0x16a012c0210006) (w 0x215c3ba85b91bfa 0x58c114875d0eae 0x21945dc810b1972 0x203c5278a550f3a)) (q (w 0x9420988091016 0x6940188123024e 0x27d447780270686 0x28bc29a81db01da) (w 0x3840178a350432 0x25cc1d789c1148a 0x28ec1de89370776 0x84001802b131e))))) (q (q (q (q (w 0x1ac4707801e804b 0x11cc133867d109e 0x171c69f856d00d6 0x78c0a48d9b144e) (w 0x292c4aa80e10432 0x7e52288f1128a 0x105408f8e4f06fd 0x3b400f883f0ee6)) (q (w 0xef449b8219145e 0x26a44aa83af1382 0x29141dd8973004a 0x1024015898f1476) (w 0x11ca00fc0210006 0x104c33588090486 0x7c11983270f26 0x76c29a802f146a))) (q (q (w 0x9c10c8a2f01c2 0x24dc51d8a4501da 0x27041dd8973077a 0x84015898f075e) (w 0x8e4701401f8006 0x2e947348954804b 0xc010801f072e 0x2b944a9401f8812)) (q (w 0x2522010c01f1436 0x9e38b85970476 0x1c741dd89971305 0x8437c8743004e) (w 0x385c584402b803e 0x9c015896712ae 0x7c01086f90e86 0x117c00f8e46804f)))) (q (q (q (w 0x245c1df89388057 0x286a013c0270056 0xb0c171402b803e 0xc6040803d0d0e) (w 0x8202fc5851ab9 0x160c0bf406188be 0x3a6c38a87170cfa 0x1844a487430df2)) (q (w 0x8600f80270042 0xfa451d800313a9 0x8bc4a0402787fa 0x2572030c9d112ba) (w 0x5d2031c0030e9e 0x321c6bc406781fe 0x321c23240698b4a 0x1ae4e684bd18fe))) (q (q (w 0x74c03580690bbd 0x14042b68869139e 0x144bc4069939a 0x1a2035c10d00ba) (w 0x74c434856d001e 0x273c38e806b11fe 0x44407f888080d3 0x1afc1788dd480d7)) (q (w 0xc7c06f407f8e4a 0x23638381368113 0x274a04ac3b912b9 0x91404a409d8f4e) (w 0x248401b81011102 0x122434440958226 0x1bfc09b809f88fa 0x2544d589d508e6))))))) (q (q (q (q (q (q (w 0x91412482130226 0x25601b81011102 0x1bfc382857d179d 0x22044728137011a) (w 0x25741dc89aa8147 0x84c04a85010146 0x44c4408921048a 0x17204ac0370202)) (q (w 0x143dc8b710df2 0x13f40c289d48147 0x45c05186db14de 0x61416f40a392f2) (w 0x29636d8a6f09fa 0x31840c4817b033d 0x1c6c041874d05ce 0x1bf4502859718f6))) (q (q (w 0x78c05282df0df6 0x84c10a80a3020e 0xdc13082650a3a 0x1c6a041c09512f2) (w 0x19fc09d861f0dc6 0x1bf42238c7b0b26 0x2202051c6d50df6 0x1ee43ee80ff048e)) (q (w 0x25e401b80a3014b 0x292051c083012a 0x20c04a8979006e 0x140c0348920814b) (w 0x294449040698b2e 0xf041098c7b1356 0x257412f867f076a 0x25e45aa8ce30e32)))) (q (q (q (w 0x36040678070814f 0x1c4c63d83c112ba 0x165c2c185931242 0x20c05180a5014e) (w 0x2544bc8037119e 0x165c490408395ca 0x25607680e51396 0xc50e801f1229)) (q (w 0x2960738b508147 0x29e19483191535 0x2ae7178d411281 0x3a056c22513ad) (w 0x32743cd40b790c2 0x1ca062c4cf014a 0x1d0c05640738cfa 0x8ac14e40c98e9a))) (q (q (w 0x20c536850c81a7 0x11045738adb0cf2 0x17e45368ba28107 0x20e32680830db2) (w 0x172c38e85470159 0x35e149828881ab 0x359206fc07312b9 0x2caa075c165019a)) (q (w 0x60c03740f38df2 0x106c0fa83ea80df 0x2a453340f5883e 0x4bc17b8df10046) (w 0xdcc1ae815f02ba 0x29743f287731d5e 0xd0c0028835107e 0x17a207dc12b01da))))) (q (q (q (q (w 0x4062898511024a 0xd744ea809501e5 0x389c47f822b0fb6 0x16ac0804107851e) (w 0x275c5a289cd0a66 0x25407680f31396 0x270c1ae80db01d2 0x23fc1158005119a)) (q (w 0x1b34367828f1c4e 0x9ac64040e98bea 0x1f843b787d50112 0xc7c1478e2701d2) (w 0x274c2f886730c7e 0x10c46c340e99082 0x186c05680db012a 0x1f6c435810706ba))) (q (q (w 0xb3c36787dd01d2 0xa3c71388ff0456 0x3a62e586730c7e 0x35435b8b110139) (w 0x3b407989cb13ae 0x1f741ae80db012a 0x1f944378887059e 0x9ac11588ff063e)) (q (w 0x328c43a87c90112 0x389c339863f01d2 0x32c40d74095851e 0x4d204ec6730c7e) (w 0x275c4c986ff18d2 0x1d6c3db809d0fba 0x25436583470686 0xed4044822d1356)))) (q (q (q (w 0x1f943e488871a66 0x21ac43a886f150e 0x23344e180e91946 0x389c47f8005059e) (w 0x19cc31f831f051e 0x1f745c3805c812b 0x172c00282cf012a 0x2763a38a62812b)) (q (w 0x1d3c3a680f300b9 0x41e040820a81d3 0x2bb46a58c2510ed 0x91443b410b8ab2) (w 0x7c488412184ae 0x48e08981051432 0x4961b3810910ed 0xd7c55c812112dd))) (q (q (w 0x2b1c6484127877e 0x2ae401b816710ee 0x28e2094c35f06c2 0x7c4888003170e) (w 0x1d0c6c2413193a6 0x28e400489d2826b 0x26f2004c7470ea6 0x274c609813f8772)) (q (w 0x1b6c3978a390006 0x85454c84d71542 0x21dc4b78d230422 0x29f408689330242) (w 0xd7c1b08037173e 0x352c2ac8b0c821b 0x4a41b0835f1266 0xa8c64841418dd2)))))) (q (q (q (q (q (w 0x62c08c80cd06fe 0x1b9c37481290282 0x4341af8361006e 0x49c48841299cae) (w 0x274c091801f1266 0xd840868a190252 0x2de41c80b6821b 0x28ac62881d30aea)) (q (w 0x1bfc51b41239446 0x4a672b841a824f 0x24440a0c16b0dd1 0xa943734143871e) (w 0x105c0a189510297 0x54e0bc8a228287 0x5061b084170281 0x54a0aac1210679))) (q (q (w 0x29f450c8153917e 0x7f40db809b02aa 0x304075834b1456 0x244408689a507ba) (w 0x296c3d1811882ab 0x4b438d867f0946 0xdc36b81550b1a 0x26941af83610286)) (q (w 0x43420b8a450df2 0x50437d86fd159e 0x4a409389bd146e 0x105c1af814b0316) (w 0x54c515412d8252 0x7840f98a190b8a 0x24440968933173e 0x1be437e83dd0282)))) (q (q (q (w 0x4a40a18a37148a 0xd841af86d701d6 0x269409389bd0696 0x395c20e40eb821a) (w 0x2e9a075c0eb024f 0x384c09241298aea 0x2b1c43b412d9d8e 0x156476341418eda)) (q (w 0x50e518893306be 0x21dc128811506cd 0x4fa0a5ca7d158e 0xd7c4b78213074e) (w 0x44c43b893315da 0xd8453e80eb022a 0x154c72b86e8827f 0x1c5c0cb836082a7))) (q (q (w 0xcf404d81fd146e 0x3ac72b841b0182 0x172c0a982cf024e 0x314441b80a481d7) (w 0x28e20aac5cb1446 0x124467081ad008a 0x2954436873f17ca 0x1e643cd85a51082)) (q (w 0x29ac0ae8d8f00ae 0x133c18a83051d46 0x106c508812b0a62 0x39c0048bb51a9e) (w 0x7ec0f982ed1266 0x24441c780eb1456 0x2694474822f02a6 0x181409381c7021a))))) (q (q (q (q (w 0x1164a8813f1432 0xcc40fe80090835 0x286409380930136 0x14640aa40eb827e) (w 0x62c07581fb1456 0x4fc50c812711d2 0xe3c0a4804512de 0x3ae4a8810d134a)) (q (w 0x25bc075810b1265 0x48409240eb808a 0x3ac4888ab915da 0x21da022c04512de) (w 0x42407c816904ee 0x2ae443b40eb86ce 0xccc07582510482 0x11409388e903da))) (q (q (w 0x24c00481fc81d7 0x21dc2ac80938136 0x286409382510482 0x42e0758045027e) (w 0x49c049818b0239 0x114147813f1432 0x106c085836701d6 0x28e46cd81228127)) (q (w 0x278c0fd89330e92 0x49c474841b0126 0x2444022813f1432 0x2df4091409381d6) (w 0x79c49987011472 0x24c20b8a0913f6 0x23a402280eb1222 0x11609f8a19024e)))) (q (q (q (w 0x24e0228c6d1461 0x1d2451c8c8f0245 0x50c09f8a190126 0x24e2e580451462) (w 0x24c515800916d5 0x11409f8a191462 0x244455c812c8013 0x260228a310012)) (q (w 0x11672b8b731221 0x24e37e86fb159d 0x552075c5590281 0x3ac4998d9b027a) (w 0x4344d2814b1432 0x170a075c0450292 0xfdc07988c907ea 0x288c50880351472))) (q (q (w 0x3ac4a8838f16ea 0x241e4810d134a 0x28dc2e58e57008a 0x245cd8a2a8013) (w 0x193431140099cae 0x3ae2a38cea808b 0x2a7a085c12b1d55 0xf8c100410d8dee)) (q (w 0x28dc0048130823b 0xc51c81351432 0x2651b800913a6 0x274c00187431471) (w 0x1bfc60241218e9e 0x2414b898a8247 0x1d0c02e41259222 0xed44b741278e9e))))))))) (q (q (q (q (q (q (q (q (w 0x1c6c04989bd0d0a 0x244c587170522 0x107419c83ea825b 0x1fc35b4131883e) (w 0x2abc02e41359b5a 0x2dca09fc00515fe 0x50600285cb024e 0x48651b81210259)) (q (w 0x161c56780931ca9 0x2692049c1210b32 0x288c1358d991826 0x19e45188b750112) (w 0x8ac39b87c1029a 0xed44de82c912a2 0x14d4076809312de 0x161c2cc8a19159e))) (q (q (w 0x244c588e90b2e 0x24e51b81210ada 0x28644d28b7502a9 0x2b3c2b1858304d2) (w 0x4840a68e990cfa 0x25bc4de8a370dfe 0x24c49983c1076e 0x24ca049c0091316)) (q (w 0x7c1de8a190b2e 0x262c04989d3025b 0x24e51b81210012 0x28da0a1c3e9074d) (w 0x244c589d3025a 0x24e04981211cae 0x244400481411315 0x1ba2049ca370126)))) (q (q (q (w 0x142e58a37024e 0x4942a980091316 0x364c51540098126 0x231a004ca370012) (w 0x1eec1394093867e 0x7c02c412188a6 0x23b2092c8970aa6 0x22093cbe3029a)) (q (w 0x1a8c026804b0c72 0x23a2025c09908fe 0x22025c04b0c8e 0x506373812d8c8e) (w 0x55a025c04b0e92 0x36c0ed87410792 0x1a8409585330dae 0x1414286801d0b86))) (q (q (w 0x1274263864711ba 0x151c233846b151e 0x12400f8aad0876 0x25c047804d008e) (w 0x11fc23e80930132 0x540058013109e 0x4b444e414b8006 0x23c0268047029b)) (q (w 0xc9c0a588b30aa6 0x2c44080930716 0x22cc5b380150026 0xc193884f0296) (w 0x4c02588810716 0x12e04980150016 0x7c4278b671165 0x4c00588970006))))) (q (q (q (q (w 0x2c1c467414b802a 0x3adc42741538296 0x54c44d88810006 0x22ec00a800b0026) (w 0x14fc44e41538096 0x134023800b0ca2 0x12c45d8153011e 0x23c453c812682ab)) (q (w 0x154c02c813d1a7a 0x55446e8651113a 0x25c047804d008e 0x12c45d80930132) (w 0x2c0098153003a 0x151c092401d802a 0x540058013113a 0x166047804d008e))) (q (q (w 0x4c0018021109d 0x22ca049c0150016 0x744408093158a 0x2c009804b1176) (w 0x4b4234401d802a 0x127c251804d008e 0x17dc004401d803a 0x4962fe80088097)) (q (w 0x22093c6330011 0x18ec00441538c6e 0x55e322800882ab 0x220acc64b0011) (w 0x17fc004415b8502 0x59634d800882c3 0x220b3c4550011 0x32840044169850e)))) (q (q (q (w 0x5ce422800882d7 0x220baccaf0011 0x19bc00441799a8e 0x6166ab800882f7) (w 0x220c3cc230011 0x2f0c004418987b2 0x63e6108008831b 0x220cbc76b0011)) (q (w 0x313c004419f941a 0x6a64138008834b 0x220d6c5150011 0x370400441b7952a) (w 0x7065ca8008837f 0x220e2ce4d0011 0x2d8400441c7973a 0xc6fb884e8013))) (q (q (w 0x2c00a80131102 0x1d20e6cd530393 0x1340e6812d1b0a 0x11c0fc800b003a) (w 0x1260e487530092 0x2744274075960e 0x24c001814b1116 0x12414780751102)) (q (w 0x153400a800b0026 0x132c32680b08093 0x7c445855300b2 0x11c00a800b0026) (w 0x2ab4024801d009a 0x760478099012e 0x220402cc74f1125 0x540058013003a)))))) (q (q (q (q (q (w 0x151c0a640138282 0x134023800b0026 0x224a005c049011e 0x213c217842d1b1a) (w 0x362a009c00b0006 0x1b8c0c6401581ca 0x11e22484aa803b 0x282024c04b0089)) (q (w 0x2c4a3404d8016 0x23e005898080eb 0x4e2049c00b1365 0x2c23d40978016) (w 0x27600584868133 0x10ba050c00b0909 0x2c21440b18016 0x52e00589c88273))) (q (q (w 0x33d20a6c00b0ec1 0x2c0bd418d8016 0x7260058a0882f7 0x7b20cfc00b033d) (w 0x2c0da41cd8016 0x3d600580f4836b 0x2fc201dc00b0075 0x2c03741cf8016)) (q (w 0x2e005813080df 0x5c15f81e3026d 0x3d40f2814a8263 0xc7c069400b8016) (w 0x7460b086da81a7 0x28b40ebc74f0281 0x7c5b9890c83cb 0x273c0018907142a)))) (q (q (q (w 0xc4838d8503ca 0x1baa0f2c1e5139e 0x1b6a0f3c547025a 0x7d40bd41ed8096) (w 0x556346815482f7 0x7c6161867b05d1 0x15602a80750339 0x1d619b832f0099)) (q (w 0x142a08ac1151849 0x1b5c70c85950892 0x4bc720419d8222 0x214006813683e7) (w 0x1bfc10f8b4d0172 0x2e45a640859142 0x3403a804d04ca 0xe9c046805107f6))) (q (q (w 0xd545dc89930262 0xc0c258408d8dfe 0x4e44ec883300e2 0x135c28480b50886) (w 0x2194034800f139a 0x21404687e30fca 0x24840e980e50d8a 0x2284536856d11fe)) (q (w 0x20c23985830b26 0x1402e89d701aa 0x992034c0ad03ca 0xb9c01981311586) (w 0x22840418069047a 0x164c2c18a6d01aa 0x275c1aa81e508e6 0x171a019c6ff015a))))) (q (q (q (q (w 0xaf40e1840502f2 0x383c06783ab0752 0x3546e384fb022e 0xcc039858309b2) (w 0xd540f287130dfe 0x2b44eb800500ba 0x35459f403392ba 0x37c53d86d71a22)) (q (w 0x2b42cb81e513ae 0x3540e881b480d3 0x165c03486fd09b2 0x7944eb80ad0066) (w 0x136c22188808067 0x1b403581b50a1a 0x20c4e880951282 0x1354490859701aa))) (q (q (w 0x275c01983b50782 0xce4ea81e5015a 0x28ea034c3b509a9 0xc1de8937132e) (w 0xcc002805d0146 0x213c088806e80d7 0x78c033867d0d62 0x1bfc53d859701c2)) (q (w 0x28ec72c84d5126e 0x1ac1dd83af077a 0x17401980a30006 0x38443e4033800a) (w 0x7c4fc405d94f6 0x154c377813e80cf 0x2dc40f2406b8ca2 0x1be2a681e480db)))) (q (q (q (w 0x2b74373874d0065 0x59c0a940339b12 0x20e2a181e480e7 0x792042c75103c9) (w 0x1d4c0f2408d8e9a 0x2b62c881e4812b 0x79205ac58b03c9 0x15fc0f240b98b1a)) (q (w 0x3562e5859e819f 0x166a08bc5cb0b85 0x172c2d041378b96 0x5e62e58202827f) (w 0xd2086c6df0219 0x1b7c08e40358dc2 0x763a4801c823b 0x4d207dc38901f5))) (q (q (w 0x151c03341359a4e 0x283c5608aff120a 0x75c4e38003025a 0x7c4ae40679416) (w 0x2bb444541b591ee 0x41400f810f01fa 0xd020e8c105036a 0xb0418082e900f6)) (q (w 0x2ec41bf41e5982a 0x57c0b1811f015e 0x15e3e4877300ae 0x6d40e88aed1101) (w 0x2be07e810f020a 0x4ea0afc01b15a1 0x193430f870f0a8e 0x1bec37e84470daa))))))) (q (q (q (q (q (q (w 0x6d604d8bde8277 0x3220e8caab16dd 0x1b545b440c98e9e 0x4409c804483eb) (w 0x7d433f80190036 0x11637e86fb0daa 0x2204022861d15b9 0x229409980110036)) (q (w 0x19fc00c8a450276 0x97a099c6fd0df6 0x2ef2006c00d002e 0x19c5b2413b80ce) (w 0x7de033876483eb 0x1e0a0fcc0671055 0x19c3b441fb80ce 0x8060338d2483fb))) (q (q (w 0x2a6a043c067010d 0x19c61b420380ce 0x81e0338df2840b 0x2e4a105c0671c85) (w 0x19c703420d80ce 0x84603383e6841f 0xa20dcc0670371 0x19c529402980ce)) (q (w 0x1fe033807e8427 0x3332053c067014d 0x19c07d421580ce 0x1bec5c7815e80cf) (w 0xea07dc0450dfa 0x19345c7861f0032 0x11437e86fb0daa 0x3ec12381338266)))) (q (q (q (w 0x92409940fb808a 0x74207dc04501f6 0x3ec129864f0066 0x11652280450006) (w 0x3ee160867d05c9 0x152099c1cb0401 0x284a02ac7090306 0x1bc374415f96ea)) (q (w 0x40c07b884e83a3 0x8662c38e86842f 0x2f2210dc1910dd1 0x2bb44274223800a) (w 0x1c5a065cab90196 0x31a45228e5515be 0x89e0eb8a3a844b 0x1bc09680950dc9))) (q (q (w 0x10d403b82348453 0x117448e407781de 0x8b6025862081df 0x6a4135811f0445) (w 0x3620d4cc6700e6 0x11c5cb8b59017e 0x17c0f880110d06 0xf62258081007a)) (q (w 0x25ca023c55d022d 0x21c470440bf8196 0x32e3f187e10bde 0xfcc04981c917b1) (w 0x14bc2d5818681b3 0x18c72c4117899e 0x362031c14112e2 0x13206cc15b02b2))))) (q (q (q (q (w 0x1140f641878366 0x72602287168367 0x22a0d1c1dd0345 0x7dc3e5875b004a) (w 0x88c0b881ab03f6 0x7d2012ca5d0686 0x1bec729408b81c6 0x5043a789ca81c7)) (q (w 0x293403141ab83ce 0x7b655486e883bb 0x26320f8c66b1bdd 0x25e4001898f1b06) (w 0x260c2a381ed83da 0x232c69e8979003e 0x23e42a981ec83ef 0xc61c41ed83ee))) (q (q (w 0x49a0f6c1ed131e 0x53403141f78cba 0x2640508136829b 0x2bb406a855919b2) (w 0x2845cf813e81ab 0x29f41af82570132 0x2bb40a0809501aa 0x29f400988808133)) (q (w 0x3561c888fe8143 0x18a010c02111e9 0x183c09a4137849e 0x32e40ec87d51152) (w 0xd7427a8491041e 0xf946c7884714e2 0x22641a180671616 0x1b7429a80350256)))) (q (q (q (w 0x4d607685ab099e 0x2c209fc8fd03fd 0x7c48740b182c2 0x3b429882d283f7) (w 0x64215420f8256 0x18a117c01b0022 0x14c46184231848e 0x8d6267812b175e)) (q (w 0x1ad211cc0cf17dd 0x31a11dc6bd05e6 0x2bb403140c798d2 0x9740ab8b52847b) (w 0x70606c81c0847f 0x36e2049c0930835 0xc47f4241863e 0x90e3a1874f122a))) (q (q (w 0x9ac0aa42458282 0x2974543869d0e4e 0x91e171806282ab 0x93e17c82fb02e1) (w 0x4fe2ba85ab027d 0x152128c2bd00c5 0x1b3465142538b0e 0x95652a886d09e6)) (q (w 0x18a125c24b00c5 0x95c031425984b6 0x936126806284af 0x18a12dc68500c5) (w 0xb3c19e425d8d06 0x986167826284bf 0x18a131c33500c5 0x2040314265857e)))))) (q (q (q (q (q (w 0x99e16786888103 0x1a2a136c67d00c5 0xb0c0314273859e 0x9e6198806284ef) (w 0x18a03dc07b00c5 0x144031427b9682 0x9f65a6806280a3 0x18a13fcc0d00c5)) (q (w 0x31140314097812e 0x52e0a580628503 0x18a142c2cf1a15 0x280c031407980f2) (w 0x78e0f18062850f 0x18a059c0b300c5 0x384031428997f6 0x1c6038806281c3))) (q (q (w 0x18a017c02f00c5 0xc4031415182a2 0x18616780608063 0x18a083c10700c5) (w 0xb3c006428b9caa 0x1d603a8062801b 0x18a02ec05d00c5 0x45403141318262)) (q (w 0x2e0058062822b 0x6d20f2c1e500c5 0xf403141b5859e 0x46e08d8062807b) (w 0x18a07dc0fb00c5 0x894031406580ca 0x27e167809e844b 0x272a031c09900c5)))) (q (q (q (w 0xa1c31040998146 0xa3605580d4850f 0x28a149c0030cad 0xa4c4ea40bf817e) (w 0x46a149c08d012a 0x1bec145405580aa 0xa2e14981d08237 0x91a0fdc1fb13a1)) (q (w 0x742149c3090606 0x4a145c28b0b6e 0x2d42009c0190022 0xa5e0e9800f1ab6) (w 0x2820ddcdaf0375 0x2860dd823d022a 0x285a05fc003017e 0x164057411583f6))) (q (q (w 0x28408c823d1a06 0x289202cc14906c2 0x254c1c782971912 0x14c661824b0aea) (w 0x1d243a7835f1476 0x5c1b080db0516 0x31a414b84c0815f 0x24840ddc9d50aea)) (q (w 0xda406d80af051a 0xa2c00f836101fa 0x272c0018ac8815f 0x28405781fb9632) (w 0x16412b835e815f 0x90c4894059815e 0x1641b08109015f 0x244c55c88928213))))) (q (q (q (q (w 0x42402c874f047a 0x3e411e88928487 0x2fc3a1810906c2 0x244c02c824301aa) (w 0x90c06a80bf0e86 0x284015405980b2 0x1d243a189d51226 0x2405740bf8012)) (q (w 0x2c0c14a8000815f 0x77412b8893019a 0x18c004836106be 0x269c3a780a1047a) (w 0x34fa000c74f00b2 0x6244e68059816e 0x34ec490857503a6 0x2bc00089d70132))) (q (q (w 0xa2c00480bf0146 0x61b080db0142 0x244a031cb73121d 0x40a04099848a) (w 0x2860e980588003 0x244a009c01b0025 0xeb44c7401b8056 0xae088811301fe)) (q (w 0xdac2d48e8d0421 0x25e0bd8096815f 0x31b400e81f702e5 0x248205bc04b156a) (w 0x1d3c3a189370006 0x106a05fc141126a 0x5340e683f104f2 0xbbc178817081f3)))) (q (q (q (w 0x2084c24f0d6e 0x5ee11389d7077e 0x5ec0e6cb9f017d 0x52411389d70146) (w 0x5ec004891482f7 0x19605c806482f7 0x5ec4c783bd0449 0x7760bd898f0782)) (q (w 0x89c4eb821b0145 0xef406440a382f6 0x5ec4c781dd0146 0x265c05141dd9476) (w 0x77405f8a3b18d2 0x5ec4c783bb0147 0x5ec1dd898e83ef 0xb40c881768437))) (q (q (w 0xa24358827d109e 0x94c0f4807d00f6 0x9ec0288a4b042e 0xebc4e08ad303c6) (w 0x263c20480bf1476 0x26a40ee81f702f6 0x1bfc02e402d8146 0xebc01589c104a6)) (q (w 0x2fc51d817b131e 0x24541dd801f143a 0x263c0ee80a3005a 0x1b451d402b82f6) (w 0x1461dd81aa805b 0x1760ec8dff02c5 0x275a036c01f0145 0x1b448a8dab0436)))))))) (q (q (q (q (q (q (w 0x3840178abc80f7 0x5ec4c783bd017e 0x2a8c6d8402f948a 0xc9c13883cf02e2) (w 0x68c103802480fb 0x219452183af01ba 0x1f1c52e884114aa 0x75403e87bf0f82)) (q (w 0x51a012c3430a5e 0x213c0b780810506 0x27040f180b3042e 0x6940b281cf075e) (w 0xa74150826b009e 0x27d4477850f004a 0x1b448a819106d2 0xac19383bd017e))) (q (q (w 0x8cc092865313ae 0x3ea012c17b131e 0x59c0c281bf03ca 0xbc51a8025144e) (w 0x3841b4812d024a 0x864388856d148a 0x1ba403d80e90b0e 0xef405f80050322)) (q (w 0x263c015806b12aa 0x24546d589d702f6 0x2452012ca3b00da 0x96012806d005a) (w 0x2872016c1110061 0x263a012c02503ce 0x9431e817b0066 0x31c51d40259476)))) (q (q (q (w 0x263c0128387070a 0xeaa012c02b02f6 0x8e438b402b95aa 0x1c52017c11b00ca) (w 0x2e40678d1101be 0x2340e840319866 0x945c388f4809f 0x7e4a08003003e)) (q (w 0x940018daf1281 0x1ae075806592a6 0x19403580211281 0x2dd44a540219742) (w 0x252471b801e80cb 0x15200fc9530042 0x44c05f402182a2 0xe9c01d829280ab))) (q (q (w 0x1ae12889f70a1a 0x91a036c0030049 0x61a03ac075049a 0x1ee1bd837d02d2) (w 0x8ac44c8d971771 0x289448989a701da 0x2752051ca1b12a6 0x1bdc0aa40b38036)) (q (w 0x161c05f40b98db2 0x33e60b80be818f 0x50206ec3fd04fd 0xc0128a1b0e86) (w 0x1aec32a86bc81bf 0x2312070c5d7041a 0x10602080430446 0x10e08880ff1125))))) (q (q (q (q (w 0x224c26b85391d39 0x2fc0f180430042 0x102416f801b077a 0x5e404140e98776) (w 0x361a041c01b0812 0x6c02180210076 0xeec20482df03c6 0xf201dc3bd017e)) (q (w 0x20c035403d84b2 0x68408381b1009a 0x10c01088930102 0x91a026c1e30036) (w 0x13406080810076 0x10c0108893020e 0x102416f81e30036 0xee1de80bf0776))) (q (q (w 0xe8468a80790059 0x674040805f04ee 0x78c02180211126 0x2ec06180c10076) (w 0x20408381a1009a 0x6c02180211126 0x2fc20482df03c6 0x9fa016c3bb077a)) (q (w 0x21a452b8a850792 0x254c19380b51226 0x10dc13b808100ea 0x8444984e5005a) (w 0xb7c00d81e30086 0x10241dd83bd017e 0x312403e89a68077 0x942d385ad01ba)))) (q (q (q (w 0xec2f1800f0bba 0x1d44a9803d1466 0x2041c988eb13e2 0x78c02180211126) (w 0x2d429981db0ada 0x244c0748a25017e 0xb421b82770ca6 0xb7c00d84e5077a)) (q (w 0x3a82007c3bb0812 0x292c1d2819b011e 0x3c04d809102fa 0x674016843704ee) (w 0x10c01088930102 0xb7c0f1801b09ca 0xef405f83bb0812 0x1d0c38a400f8012))) (q (q (w 0x4c2c380f28037 0x39f400d826d04b6 0xef405f83af0776 0x92007c06d001e) (w 0x4dc5d540138e86 0x8606f89ca8037 0x8fa016c1950155 0x1c24530403b8096)) (q (w 0x10e29a8128807b 0x902026c231050d 0x55c05b405f8c7e 0x19e298806680d7) (w 0x8d2036c005041d 0x14bc09f40758dc2 0xbe042802e80f3 0x40203ec3890269)))))) (q (q (q (q (q (w 0x1d2401240818a2e 0x21639d80248107 0x1a8a012c7390049 0x60405f408f8e3a) (w 0x26e0c180be8123 0x2fa055c599017d 0x3f405f40b5820a 0x2ee07b80be816f)) (q (w 0x2fa060c1eb017d 0x43c05f40c383de 0x37e08180be81bb 0x2fa074c193017d) (w 0x2b405f40eb83c2 0x2fe0c58118815b 0x1dbc4388c7f02d5 0x8744e640f38c7e))) (q (q (w 0xfa07bc44f02ce 0x614187808f0cba 0x12c0ab8153024e 0x59c71a80f6807f) (w 0x38c0638c7a81ef 0x11602281c91d32 0x37606e80b71101 0x264c441884101ed)) (q (w 0x211c34680f281c7 0x264c07180f700be 0xb400082850ce6 0x9ca071c8d301aa) (w 0x5c32e80bf008a 0x71c22c8185024e 0x12c0ab80010722 0x9ca00bc0390946)))) (q (q (q (w 0xfc0938c690cba 0xe602581570002 0x5c01c84591569 0x55c11680490946) (w 0x38a00bc36109ca 0x30b402f403982ce 0x49c135868d0112 0x474045403f82a6)) (q (w 0x31a4110853503a6 0x27543b987c9011a 0x328c06e886b10ea 0xe401f85f102c2) (w 0x18fc4c980db1386 0x41428673025a 0xe606a802d1282 0x5c4e880610282))) (q (q (w 0x273200bc3610002 0x3740c4806f018a 0xd8400b8ac3158e 0x5e06a802d1326) (w 0x37403781bb01a9 0x36c01c8ac3158e 0x87c06a802d1326 0xb60a08361002e)) (q (w 0x220406881b313a9 0xb44e880398492 0x5e1b08017006e 0xd841af80370071) (w 0x220406681c4805b 0x6da01bc03704c2 0xd7c01680370312 0x41c88361002e))))) (q (q (q (w 0x5c0198978802f 0x25e401989d4805b 0x2ee201bc651002e 0xe633982370196) (w 0x14d401883c10159 0x26ac148856d176e 0x1f942f7835d068a 0xe54076887510e6)) (q (w 0x372c2e6823a8063 0x1f540408c631a7e 0x1f8442087a10bde 0x27341ae87db0fc6) (w 0x1b3421a84330a6a 0x341c0278b750d9e 0xc413a861b1976 0x270c46689d50192))) (w 0x8cc31f800509ca 0xdc4a0839501da 0x18c01712f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1482796),(1,1040449),(2,974901),(3,102762421346443917250895892),(4,153),(5,1153027620029538348),(6,810740302977589293),(7,532533),(8,128657491853445),(9,17249050750),(10,693275741697817796392014520342),(11,105565263667264),(12,128657491853459),(13,1031448572636504108),(14,9482680420458892411073),(15,12148080680),(16,14228652116),(18,1153058959534047358),(19,138551284424887),(20,43610742339460662060297727983595726228658850527504764517887377414),(21,9224335909991585497239),(22,1139538261959155776),(23,76473782489588974700199980),(24,7084036168595265814553),(25,16980443189),(26,38386973832962032150175769),(27,105564458360896),(28,17282012686477014263365475551991406612),(29,15369412741),(30,124259512311955),(32,1396215943801511943),(33,12986944723789992402969),(35,1004424227301081185),(36,15369535652),(37,1876195),(38,8560320698775344799788),(40,139093858492461),(41,1135006622772535324),(42,117110136283164),(43,8782736475870869931911225108758545),(44,314466089824205014043394777108),(45,1188972292932182020),(46,61150167148221636757310647594874208273),(47,1657385142790234153),(49,140752789995544),(50,140748763349032),(51,12581071318170431037465),(52,12482682925),(53,125907370516644),(54,215427259092119380841006833672),(55,1777760),(56,129205166882860),(57,127558517186726),(58,215427259092146402988661293081),(59,7221379649562506696173298448048133),(60,38386973832974676332380189),(61,104465886879888),(62,21103543196642173195244907615467282438),(63,519972560543223766163619605086582148825094),(65,17248559230),(66,1153058959533785214),(67,973128469113632278444939690020),(71,131407344418943),(72,102814740275228),(73,1153027619761291408),(74,17248559200),(75,869297544701878316),(76,1245208),(77,120409073868828),(78,129203489095812),(79,130307430506541),(80,314466089824205014043193450516),(81,41875022827821620434524956885858557997),(82,693275741661054914284801466393),(83,262470491963644311155090112518),(85,139103053651996),(87,4259615216634865357013832588473981877012791302),(88,15234908292),(89,138552693751960),(90,99516071190556),(91,99515802738716),(92,8377157636851232390943933435674679),(93,84122639949852),(96,106113677860892),(97,106113677795356),(99,139103053766684),(100,1157564206682734645),(103,120409275457564),(105,89464347826480609726111782),(107,1324083581831913481),(108,106115691372713),(111,84122639835164),(112,8276134273594445970064961494712353),(116,121506437963804),(117,106113677910044),(119,869294795787780124),(122,1153027620029726873),(124,1153027619761102892),(132,911217564650025141159321837615),(133,6936898556885740514926246092005401),(134,1720444882952609847),(138,1026937276159164516),(139,1022608598485762101104922517589),(141,140754468823084),(144,319780864995418146),(145,139102986444987),(150,233),(151,84628054283738580041015316),(152,1126019766160744492),(153,254443782487288410838054385887243193307576857169920016),(155,125905424130092),(156,108312768168068),(157,163424709612943488351884935172),(158,11342643257),(160,256),(161,1126006022265561258),(162,963857191877664914),(165,106114751643692),(166,1153027619761160236),(167,76473302842704113206362140),(172,1908905),(173,12282306727),(175,140751716139092),(179,1761479),(185,15839568036),(186,15839568077),(191,1053962173263708200),(194,8560307172580884021410),(196,215),(198,137449826304132),(199,130857454813399),(203,122060220809366),(204,12618144956902162473030),(207,118210453495977),(211,12986944727638819987479),(212,6288121448413599198305738109149237),(214,15973761239),(215,34897455101275552323140190044093742336648392548358),(218,97318054649901),(219,117660026429592),(220,30529029805961730265759748),(222,1153060607592185900),(223,8560307172580884021413),(224,12953510057),(230,14295670812),(232,2097248),(235,2072769),(239,12544740816812287483957),(243,213),(246,1474612),(248,140754468429933),(249,519997982211214556927826553360643860406292),(250,381130873798179934303072853734261856043012),(252,1783483732595408962),(253,17248714836),(254,1841997538375368710),(255,12544222867120810532893),(256,31060032041904160473561124407502513469175244161040),(257,262470491963644309505084358662),(258,51509978324425546537373823031492870148),(261,7951650389209365051915210374381574),(264,158475367750253137817556353030),(265,262470491963644302907209203716),(266,1783485382601162818),(273,11437233557519181594646),(276,1581152),(279,128657491853511),(290,16979787800),(298,69288200038047991198418368947961536532),(300,125905155432492),(301,139104127393836),(302,130307497500716),(303,797232802831663149),(305,106114751733804),(306,102815814148140),(307,1067481769849749549),(308,1126006022265561242),(310,139104127639596),(314,13134568224772870971428),(319,129205368479788),(320,9445872497405521985580),(331,2576106207839887344451745472520212),(339,15975132598552018321428),(342,16912818262),(503,8412670144302153113621),(533,109412279795844),(540,1459221259950268420),(553,2670663),(561,8560266639634079228068),(576,1769969634238832644),(584,12544182333624451440660),(598,4259615215969825411185515176203802978713583622),(618,1523770),(696,106390158035981287140098077),(759,3514709),(840,12482682909),(851,12544200349672429264915),(863,1720444884026638398),(923,1032469801304868079467978063892),(951,3481897),(953,3547417),(976,3514649),(986,3186983),(994,2109509264084285687177835008262164),(1002,3481969),(1010,3547445),(1016,3547447),(1039,3252551),(1056,3383639),(1074,3514721),(1079,3449189),(1080,3481957),(1096,15237560108916392214578),(1103,10330573028832560971783),(1106,1053962173800874068),(1119,2576106206328656309979313431003161),(1155,17248010336),(1250,14647012061241271173124),(1314,16980598910),(1319,3416373),(1322,3416405),(1326,3383607),(1340,38386973832960382882734105),(1347,3383679),(1375,12544177830023884120084),(1379,12148088995),(1389,1044961022799683748),(1390,16980443329),(1402,16980312257),(1408,217903139613411998060121235461),(1409,106115422937238),(1413,765076263939606970228950638612),(1427,693275741697817784297118154772),(1430,11437553315291949621270),(1438,1765440743830511650),(1454,102761941677051505598177305),(1466,2097367),(1477,106115422937257),(1480,257522056795314166893839196185),(1488,14295670937),(1500,11363446581224343371796),(1501,11363649243207575085076),(1522,103367511405016791560798230),(1527,1053967671761666148),(1529,1135024762365157471),(1540,8412471985915394564120),(1545,106115422937254),(1565,14496301120),(1568,1720444884563222575),(1585,693275741697817789794676277265),(1625,14093884494344469569567),(1628,12544222869320035377172),(1629,1603340298196131876),(1652,2190757758042249769719333323456529),(1667,13134568226422339739683),(1695,12544200349122673451028),(1735,19608019702233996458672799008914849812),(1740,250093207596888775321025060889),(1743,19607897928538539447156311339269521416),(1746,140754468831467),(1750,314470320990737138909272211462),(1755,140754468692181),(1759,2097321),(1766,124827162323397161555517525),(1783,140754468831419),(1784,421996660355358394052522362193109764456468),(1801,15369412771),(1808,819754098428944409),(1820,12080062489),(1821,9335016377732713341080),(1851,15570837630),(1865,129205166956698),(1868,140754468946125)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2376020 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x27340cc8a450e29 0x25e40648b7508a6 0x85440f84e5002e 0x19ac4e185351972) (w 0x1f8c2f787db1082 0x7c44d5834506ba 0xc44ea84e50192 0x25e411980ed072a)) (q (w 0x74401b8941002e 0x25e427289d50192 0x3243744031802e 0x13942a989d5006f) (w 0xc447f801712f2 0xc60488070802f 0x5c4e8864d0059 0x79c010401793aa))) (q (q (w 0x26c1d54017802e 0x65a010c2650262 0x5a016c5a5023e 0x2ac38d403f8246) (w 0x13541da81ec808b 0x26fc5c589a6809f 0x35a030c3450686 0xdcc40a82f70f6a)) (q (w 0x1f943f884391772 0x2f94036884b1602 0x3b4267812b00ea 0x2d74248848080db) (w 0x16c50d8777099e 0x87c01180a915b6 0x28cc6cf8bb902ba 0x1fa452a8a4f0686)))) (q (q (q (w 0x4ac11187ef0f42 0x16e00781ec8047 0x3a6413680c717dd 0x452038c7150e2e) (w 0x10241b080b500aa 0x274202ac001077e 0x156519805503ae 0x3ac061814b0125)) (q (w 0x1bf438a4075829a 0x37bc1db89ba8103 0x2fbc02a8989008a 0x3022040cda50102) (w 0x268c5dc80a50016 0x20fc13487e50ee6 0x3c41db81ff09aa 0xbc0388a170ac6))) (q (q (w 0x2fbc37e8db70e2e 0x1544c4811b04b6 0x3a4c04e402f8102 0x5b406f80bb01d2) (w 0x1074181825f017a 0x34fa038c0c101ea 0x243c1f7808980ce 0x50c01589a300e2)) (q (w 0x15b40558bef0cc2 0xf0401f86ff09ca 0xbc0278051013e 0x102402a89891442) (w 0x18a015cb750102 0x1544c4802b072a 0x3b4044402b929e 0xae6df802a805f))))) (q (q (q (q (w 0xfe32f865d031d 0x2622015c74f0055 0xac4e88055001e 0x241c0e8402b9466) (w 0x156136817e80a3 0x1c5474c865d04cd 0x1c60ac803280c7 0x2ca02dc05b002d)) (q (w 0x3c4c640818012 0x244c04080171742 0x3c000898c8113 0x7344c6408b93aa) (w 0x27540a480b3001e 0xefc045400f8112 0x16a007c9d5001e 0x6b402340898002))) (q (q (w 0x197c04280250386 0x3a6438a806304ce 0x4c52280510e2e 0x1c5a007c00f0112) (w 0x152012c715029e 0x20c0a0404784b6 0x31c452400f801e 0x156038894880a3)) (q (w 0x1a9c00381b904e9 0x18fc41f887500ee 0x32ea031c0e70a6a 0x32e4100813b1be2) (w 0x42a03bcc63000e 0x2e401640858dbe 0x29741ee810d165a 0x2404c402d950e)))) (q (q (q (w 0x17840e5807e8113 0x1fe19186b30d5a 0x1a4c34781d90265 0x14d465c86b90bc2) (w 0xf8c1f280288117 0x130c39286bf0de6 0x1403f808b0d56 0xdc50d407f8a6a)) (q (w 0x6a2045c52d0a6a 0x2892046c1670a7e 0x1694046894b00e2 0x77c027839900fe) (w 0x21943ea8041000e 0x297454387a10bde 0x1f6c3f187e11616 0x8dc33983691772))) (q (q (w 0x18fc31e8e390292 0x3c001802b0116 0x1e0f6808901da 0xdc4d3819f12a5) (w 0x37341c040378a7e 0xd740ad80d90fb6 0x1c403089a7144a 0xcc4a9404f800a)) (q (w 0x1c45f9804e8067 0x1c019c0370066 0x38e411b801701da 0xac045863f0c7a) (w 0x3c00181ed0112 0x1c02a8a1a800f 0x1e0f6802b0c7e 0x42404386c70415)))))) (q (q (q (q (q (w 0xde65c861500ba 0x21c403b81cb03e9 0x9bc52e87a10bde 0x1f6c3f187e104e2) (w 0x141a18bbb0f8a 0x13e29a8b91086a 0x17c04382f91679 0x1f5465c80d31a0e)) (q (w 0x1f842f7876f10e2 0x15611b86730fc6 0x21c43ea8041006d 0x297454387a10bde) (w 0x1f6c3f187e10842 0x19cc1b48bb90072 0x14d40158237001e 0x4b4019403781da))) (q (q (w 0xac11b8003002e 0x1c01b80ed0a6a 0x7b4044800f1c72 0x32e46d6805e8067) (w 0x221c0f98c63113e 0x21bc54387730bde 0x9d4435887510e6 0x1541ae86cb0d9e)) (q (w 0xcc5c884210866 0x19cc29a80ed006e 0xac0f68237000a 0x1c00780891c72) (w 0xce0fd8140800f 0x14c1b04007800e 0x2b1c6df874f006f 0x95201cc63f003e)))) (q (q (q (w 0xc7c3398d8f01c2 0x5a02ac4cf0a6a 0xdc007800315ba 0x244a01bc651158e) (w 0x1f5402a405d83ae 0x211c67480db03fa 0xd841f183e51086 0xe3c01a80850256)) (q (w 0x16ac29a802b0ce6 0xd6267800f0dba 0x3bc1b081b700a5 0x23ac4f88a25006a) (w 0xe4096818915ba 0xdc00f805d0056 0xc00b80070012 0x1e0f38033001e))) (q (q (w 0xfc039830f011d 0xc61d4033831e 0x8a201ac06f001e 0x3c0018017000e) (w 0x15d407380a0800f 0x289201bc913144a 0x6240e980e700b2 0x1c2ba8add00ba)) (q (w 0xc00b8009025a 0x7ec3734007801e 0x79c01a812d000e 0xe60558050800f) (w 0x269a01fc07d0559 0xac01f80710382 0x244c50d89f111d6 0x7b4001801700e2))))) (q (q (q (q (w 0x3c00380010012 0x11c022817e807f 0x9608d80250dfa 0x940e9807900c9) (w 0x252447a81ed0e9e 0x1c01f801f12a6 0x240078003002e 0x960018016803f)) (q (w 0xd24109868f035d 0x145438891068e 0x1854437888710d6 0xfe015863f001e) (w 0x81465d812f0051 0x29743d08871005a 0x1f6c3f187e102ce 0xb600489128053))) (q (q (w 0x3c001801703ae 0xc641948028808b 0xd0c0278bbb144a 0xc47589a71b32) (w 0x3b40078233000a 0x10d42198421072a 0x1c00081ed1722 0x14d4272801f0c7e)) (q (w 0x612014c02b006a 0x44117812d0162 0x8405580c70032 0xa3c26a81bd0dfe) (w 0x5c3a780070236 0x80a008c00f0006 0x32cc6318cb91976 0x21c402080479882)))) (q (q (q (w 0x297454387a10bde 0xd743ed87e30fc2 0x10cc0148011068a 0x3b41ca8b910842) (w 0x8cc00280450a6a 0x3c003800103da 0x139400f802b0c7e 0x1d3c0164011806a)) (q (w 0x5c003801100ea 0x2ba020c00f0006 0x1e6c453805703e6 0x15bc65c8737107e) (w 0x18fc11980050dea 0x1d3c47583690056 0x3c001801700ea 0x1041ca80ed0a6a))) (q (q (w 0x7c003800103da 0x116008803509ca 0x1f8c05387a1164d 0x7e44e2835d0f8a) (w 0x1b44153404f872a 0x19b465d803f10ea 0x11402785f30de6 0x304c581826b023e)) (q (w 0x23ac1b4823309aa 0x4403a874f13e2 0x3b40078003002e 0x2e4421a8433072a) (w 0x18fc003800103da 0x10429a84e5003e 0x11a01fc02b006a 0x2a1c3d085ef10e2))))))) (q (q (q (q (q (w 0xd743ed87e30fc2 0x2e44219803f068a 0x10429a80ed072a 0x1d43a788eb13e2) (w 0x1400180170022 0x1c00081ed0466 0x7c015863f001e 0x7fa008c03509ca)) (q (w 0x2dd43f1890b0bde 0x7c00588fb1776 0x4407880350056 0x1d3c003800103da) (w 0x13940018017005a 0x7b40088691001e 0x1a42016c0070002 0xc00b8913012e))) (q (q (w 0x40f68011001e 0x91201fc02d000e 0xb401f874f01f2 0x3c0018017000e) (w 0x12b45dd8210805b 0x18c35b87e50632 0x221400284d503e2 0x69c6d68043114e)) (q (w 0x1e6c631889f002a 0x1cdc42f85710842 0x8cc2ba80f1072a 0x2e44219801103a6) (w 0x18fc003800103da 0xd40168535003e 0xc00b874f0056 0xa201fc00f09ca)))) (q (q (q (w 0xedc26a803f1606 0x1cdc3cd8015023e 0x3c40168535072a 0xc00b80110aea) (w 0x40f68233001e 0xd4272801f000e 0x46c01c40038056 0xc00381fb0502)) (q (w 0x1064061807a8023 0x5e0f38a1a802b 0x9c00a40298006 0xa40f38010802b) (w 0x39414b815e8023 0x286c0fd82810ada 0x267401a801f070e 0x3c003800103da))) (q (q (w 0x7e00181e70022 0x7ec012800b0d21 0x3c003800103da 0x2422005c0030022) (w 0xc0f3800b003e 0x14fc71d86908017 0x286c0fd8af501f2 0x2c0f3800103da)) (q (w 0x940088003000e 0xe3028001801e 0x2003c25d0001 0x188c000400b888a) (w 0x467098000801f 0x200fc1750001 0x5cc00040278092 0xae02580008053))))) (q (q (q (q (w 0x2016c03b0001 0x4dc0004035809a 0xee12c80008073 0x201fc06b0001) (w 0xc03640018036 0xe00180228037 0x8e4d38a791449 0x4b40b381bf0051)) (q (w 0x4b401940298056 0x7a014c0290056 0xfa40674007800e 0x2c01d800e803f) (w 0x3e010818c8017 0x8bc09c80010309 0x3c3838709006a 0x62007c12d0056))) (q (q (w 0xac0078031007a 0xe423186ea801f 0x4b4015800104c6 0x244c71080228003) (w 0x3c26a80010052 0x4b401580070016 0x1164375400180b6 0x6a005c027007e)) (q (w 0x15cc1ae82090242 0x2c2c0018abf07c6 0x18445f802f00ce 0xac07689a7144a) (w 0x14b414781ed000a 0x244c096805b0dd6 0xe00b813d0312 0x244c7108bf30145)))) (q (q (q (w 0x79c00080030052 0x16c0968e7703da 0x602d80090452 0x72001c0b706c1) (w 0x1bac001809d0856 0x4b401581410022 0x4001c0b3005a 0x2a000c00903ce)) (q (w 0x8bc00e4005825a 0xac1f4801f04fe 0x2e09686eb0dce 0x38e408b87db06b9) (w 0x1bdc4898a2501da 0x5c00584d5068a 0x20c0f6802b000e 0x2409686e7012a))) (q (q (w 0x4002821f0312 0x6d40a2400780b6 0x40e08b03002a 0x14003800d00d2) (w 0x7040f680090312 0xa000c05b0002 0x600081e70012 0x240c48037002d)) (q (w 0x1b9c041806f0002 0x79c040812d0dd6 0x1b9a001c1d70003 0x400180250026) (w 0x25a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h30 h51 h56 h58 h62 h64 h89 h92 h100 h122 h123 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376020 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3604,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z808,Z4118,Z808,Z808⟩,Z1595,(R u121 Z2532 121)⟩,⟨⟨Z290,Z3823,Z290,Z290⟩,Z952,(R u101 Z1895 101),Z2797⟩,⟨⟨Z476,Z3946,Z476,Z476⟩,(R u71 Z1161 71),Z2156,(R u121 Z3142 121)⟩,⟨⟨Z631,Z4024,Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2359,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z865,Z4141,Z865,Z865⟩,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3875,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z996,(R u101 Z1936 101),(R Z2855 u120 120)⟩,⟨⟨Z494,Z3965,Z494,Z494⟩,(R u56 Z1197 56),Z2214,Z3230⟩,⟨⟨(R Z703 u94 94),Z4043,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1487,Z2379,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z892,(R u100 Z1752 100),(R (R (R Z2671 u36 36) u51 51) u60 60)⟩,⟨⟨(R u71 Z368 71),Z3903,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1056,(R u56 Z2027 56),(R u57 Z2920 57)⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,(R Z1233 u120 120),(R u124 Z2259 124),(R Z3263 u123 123)⟩,⟨⟨(R u71 Z749 71),Z4064,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1517 30),Z2427,Z3509⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3760,(R u100 Z180 100),(R u100 Z180 100)⟩,Z912,(R u100 Z1854 100),(R u101 Z2736 101)⟩,⟨⟨Z450,Z3926,Z450,Z450⟩,Z1121,(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨⟨Z571,Z4004,Z571,Z571⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u101 Z2310 101),Z3323⟩,⟨⟨Z787,Z4087,Z787,Z787⟩,Z1569,(R Z2460 u64 64),Z3568⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3615,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z814 1),(R Z4123 u51 51),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1606,Z2548⟩,⟨⟨(R u7 Z304 7),Z3829,(R u7 Z304 7),(R u7 Z304 7)⟩,Z964,(R u101 Z1901 101),(R Z2802 u120 120)⟩,⟨⟨Z480,Z3951,Z480,Z480⟩,(R u71 Z1169 71),(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨⟨(R Z651 u69 69),Z4028,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1397,Z2366,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,Z4147,Z873,Z873⟩,(R u101 (R u65 Z1692 65) 101),Z2626⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R u56 Z2863 56)⟩,⟨⟨Z500,Z3970,Z500,Z500⟩,(R u56 Z1201 56),(R Z2221 u123 123),(R Z3234 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4049,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1496 u89 89) u94 94),Z2385,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3722,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z899,Z1756,(R u124 Z2682 124)⟩,⟨⟨Z387,Z3907,Z387,Z387⟩,Z1067,(R u100 Z2050 100),(R u57 Z2924 57)⟩,⟨⟨Z546,Z3990,Z546,Z546⟩,(R u57 Z1245 57),(R u100 Z2264 100),(R u124 Z3297 124)⟩,⟨⟨Z764,Z4069,Z764,Z764⟩,Z1553,Z2434,Z3515⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3764,(R u100 Z185 100),(R u100 Z185 100)⟩,Z916,(R u100 Z1867 100),Z2748⟩,⟨⟨Z454,(R Z3930 u51 51),Z454,Z454⟩,(R Z1127 u94 94),Z2124,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z583,Z4009,Z583,Z583⟩,Z1341,(R u101 Z2320 101),Z3328⟩,⟨⟨Z795,Z4091,Z795,Z795⟩,Z1580,Z2483,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4131,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u30 Z1620 30),Z2560⟩,⟨⟨(R u71 Z320 71),Z3833,(R u71 Z320 71),(R u71 Z320 71)⟩,Z971,(R u37 Z1910 37),(R u56 Z2810 56)⟩,⟨⟨Z484,(R Z3955 u51 51),Z484,Z484⟩,(R u71 Z1175 71),Z2191,Z3198⟩,⟨⟨Z682,Z4034,Z682,Z682⟩,Z1405,Z2371,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z878,(R Z4153 u51 51),Z878,Z878⟩,Z1712,Z2636⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1973 7) 37),(R u56 Z2875 56)⟩,⟨⟨Z514,Z3974,Z514,Z514⟩,Z1210,Z2227,Z3245⟩,⟨⟨(R u71 Z733 71),Z4054,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1502 30),Z2394,Z3488⟩⟩,⟨⟨⟨Z152,Z3745,Z152,Z152⟩,Z904,(R Z1787 u36 36),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u65 Z422 65),Z3914,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u30 Z1087 30),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z551,(R Z3994 u51 51),Z551,Z551⟩,(R u57 Z1253 57),(R u124 Z2268 124),Z3306⟩,⟨⟨Z770,Z4073,Z770,Z770⟩,Z1559,Z2440,Z3524⟩⟩,⟨⟨⟨Z247,Z3780,Z247,Z247⟩,Z922,(R u37 Z1875 37),(R u56 Z2765 56)⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u7 Z1137 7),(R Z2138 u58 58),Z3105⟩,⟨⟨(R Z595 u92 92),(R Z4015 u62 62),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1364,Z2333,Z3337⟩,⟨⟨Z799,(R Z4099 u62 62),Z799,Z799⟩,Z1584,Z2488,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),(R Z4135 u51 51),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z1653 u92 92) u94 94),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,Z986,Z1931,Z2843⟩,⟨⟨Z488,Z3961,Z488,Z488⟩,(R u56 Z1189 56),Z2198,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z696,Z4039,Z696,Z696⟩,Z1447,Z2375,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z884,(R Z4161 u51 51),Z884,Z884⟩,(R Z1735 u36 36),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z363 71),Z3899,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z1999 71) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z525,Z3980,Z525,Z525⟩,Z1222,(R u124 Z2252 124),(R Z3258 u123 123)⟩,⟨⟨(R u71 Z742 71),Z4058,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1508 30),Z2408,Z3501⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3754,(R Z163 u36 36),(R Z163 u36 36)⟩,Z908,(R u100 Z1846 100),(R u37 Z2712 37)⟩,⟨⟨(R Z436 u89 89),Z3922,(R Z436 u89 89),(R Z436 u89 89)⟩,Z1109,(R u121 Z2096 121),(R u121 Z2942 121)⟩,⟨⟨Z564,Z4000,Z564,Z564⟩,(R u30 Z1300 30),(R u37 Z2291 37),Z3318⟩,⟨⟨Z776,Z4082,Z776,Z776⟩,Z1564,Z2453,Z3547⟩⟩,⟨⟨⟨Z285,Z3801,Z285,Z285⟩,Z945,(R u101 Z1889 101),Z2784⟩,⟨⟨Z469,Z3942,Z469,Z469⟩,(R u7 Z1148 7),(R Z2143 u58 58),(R u121 Z3132 121)⟩,⟨⟨Z599,Z4019,Z599,Z599⟩,(R (R Z1388 u89 89) u92 92),(R Z2353 u62 62),Z3353⟩,⟨⟨Z803,Z4114,Z803,Z803⟩,Z1590,(R u121 Z2519 121),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3610,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z809,Z4119,Z809,Z809⟩,Z1603,Z2537⟩,⟨⟨Z293,Z3826,Z293,Z293⟩,Z954,(R u101 Z1896 101),Z2798⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,(R u71 Z1163 71),Z2161,(R u121 Z3143 121)⟩,⟨⟨Z635,Z4025,Z635,Z635⟩,(R (R Z1393 u89 89) u123 123),Z2361,Z3384⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z866,(R Z4142 u51 51),Z866,Z866⟩,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,Z1000,(R u101 Z1937 101),(R Z2856 u120 120)⟩,⟨⟨Z496,Z3966,Z496,Z496⟩,(R u56 Z1198 56),(R Z2217 u123 123),Z3231⟩,⟨⟨(R Z704 u94 94),Z4044,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1489,Z2381,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z894,(R u100 Z1753 100),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z369 71),Z3904,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1058,(R u56 Z2031 56),(R u57 Z2921 57)⟩,⟨⟨Z540,Z3985,Z540,Z540⟩,(R u57 Z1239 57),(R u100 Z2260 100),(R u124 Z3291 124)⟩,⟨⟨(R u71 Z751 71),Z4065,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u30 Z1524 30) u62 62),Z2430,Z3510⟩⟩,⟨⟨⟨Z181,Z3761,Z181,Z181⟩,Z913,(R u100 Z1859 100),(R u101 Z2740 101)⟩,⟨⟨Z451,Z3927,Z451,Z451⟩,(R Z1123 u94 94),Z2112,(R u124 Z3095 124)⟩,⟨⟨Z572,Z4006,Z572,Z572⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2311 101),Z3324⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1571,(R Z2461 u64 64),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4128 u62 62),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u30 Z1607 30),Z2551⟩,⟨⟨(R u7 Z305 7),Z3830,(R u7 Z305 7),(R u7 Z305 7)⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120)⟩,⟨⟨Z481,Z3952,Z481,Z481⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z3186⟩,⟨⟨Z652,(R Z4029 u51 51),Z652,Z652⟩,Z1399,Z2368,Z3390⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z875,(R Z4148 u51 51),Z875,Z875⟩,(R u101 (R u65 Z1698 65) 101),Z2627⟩,⟨⟨(R u7 Z340 7),Z3884,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z1957,(R u56 Z2865 56)⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u56 Z1202 56),(R Z2222 u123 123),(R Z3235 u64 64)⟩,⟨⟨(R u7 Z722 7),Z4050,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1498 u89 89) u94 94),Z2388,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z901,Z1758,(R u100 Z2683 100)⟩,⟨⟨(R u1 Z389 1),Z3908,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1072 u69 69),(R Z2061 u120 120),(R u57 Z2925 57)⟩,⟨⟨Z547,Z3991,Z547,Z547⟩,(R u57 Z1248 57),(R u124 Z2265 124),Z3300⟩,⟨⟨Z765,Z4070,Z765,Z765⟩,Z1554,Z2435,Z3519⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3775,(R u100 Z186 100),(R u100 Z186 100)⟩,Z917,(R u100 Z1868 100),Z2753⟩,⟨⟨Z455,(R Z3935 u62 62),Z455,Z455⟩,(R Z1128 u94 94),Z2126,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z585,Z4010,Z585,Z585⟩,Z1358,Z2325,Z3331⟩,⟨⟨Z796,Z4092,Z796,Z796⟩,Z1581,Z2484,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z843 65),Z4132,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1631 u64 64),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3835,(R u71 Z321 71),(R u71 Z321 71)⟩,Z973,(R u37 Z1911 37),(R u56 Z2815 56)⟩,⟨⟨Z485,(R Z3958 u62 62),Z485,Z485⟩,Z1177,Z2193,(R Z3205 u122 122)⟩,⟨⟨Z685,Z4035,Z685,Z685⟩,Z1406,Z2372,Z3424⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z879,(R Z4156 u62 62),Z879,Z879⟩,Z1729,(R Z2641 u123 123)⟩,⟨⟨Z360,Z3896,Z360,Z360⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R u56 Z2878 56)⟩,⟨⟨Z515,(R Z3975 u51 51),Z515,Z515⟩,Z1213,Z2230,Z3246⟩,⟨⟨(R u71 Z736 71),Z4055,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1503 30),Z2398,Z3495⟩⟩,⟨⟨⟨Z153,Z3746,Z153,Z153⟩,Z905,(R (R Z1788 u36 36) u51 51),Z2700⟩,⟨⟨(R u65 Z424 65),Z3918,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1099,(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z553,(R Z3997 u62 62),Z553,Z553⟩,(R u57 Z1254 57),(R u124 (R u100 Z2269 100) 124),(R u124 Z3309 124)⟩,⟨⟨Z771,(R Z4074 u51 51),Z771,Z771⟩,Z1560,Z2442,Z3528⟩⟩,⟨⟨⟨Z258,Z3782,Z258,Z258⟩,(R Z940 u51 51),(R u37 Z1882 37),(R u56 Z2766 56)⟩,⟨⟨Z460,Z3939,Z460,Z460⟩,(R u7 Z1139 7),(R Z2140 u58 58),(R u57 Z3116 57)⟩,⟨⟨(R Z596 u92 92),Z4016,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1365,Z2340,Z3339⟩,⟨⟨Z800,(R Z4100 u62 62),Z800,Z800⟩,Z1585,(R u57 Z2493 57),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3641,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4138 u62 62),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1654 u92 92) u94 94),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z330 71),Z3861,(R u71 Z330 71),(R u71 Z330 71)⟩,Z991,(R u101 Z1932 101),Z2845⟩,⟨⟨Z490,Z3962,Z490,Z490⟩,(R u56 Z1191 56),Z2203,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z699 u94 94),Z4040,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1449 30),Z2376,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z885,(R Z4167 u62 62),Z885,Z885⟩,(R u100 Z1749 100),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z365 71),Z3900,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1047 u5 5),(R u101 (R u71 Z2000 71) 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z529,Z3981,Z529,Z529⟩,Z1225,Z2253,(R Z3259 u123 123)⟩,⟨⟨(R u71 Z745 71),Z4059,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1511 30),Z2414,Z3505⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z164 u36 36),(R Z164 u36 36)⟩,Z909,(R u100 Z1847 100),Z2722⟩,⟨⟨Z440,Z3923,Z440,Z440⟩,Z1112,(R u121 Z2100 121),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z567,Z4001,Z567,Z567⟩,(R u30 Z1305 30),Z2299,Z3319⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,Z1565,(R Z2456 u64 64),Z3563⟩⟩,⟨⟨⟨Z287,Z3803,Z287,Z287⟩,Z947,(R u101 Z1890 101),Z2786⟩,⟨⟨Z470,Z3943,Z470,Z470⟩,(R u7 Z1149 7),Z2148,(R u121 Z3136 121)⟩,⟨⟨(R Z621 u5 5),Z4020,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2354 u62 62),Z3359⟩,⟨⟨Z804,Z4115,Z804,Z804⟩,Z1591,(R u121 Z2523 121),Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3613,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z810,Z4121,Z810,Z810⟩,Z1604,Z2541⟩,⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,Z958,(R u101 Z1898 101),Z2799⟩,⟨⟨Z478,Z3949,Z478,Z478⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z644,Z4026,Z644,Z644⟩,Z1395,Z2362,Z3385⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z868,(R Z4145 u62 62),Z868,Z868⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1009,(R u101 Z1939 101),(R Z2857 u120 120)⟩,⟨⟨Z497,Z3967,Z497,Z497⟩,Z1199,(R Z2219 u123 123),(R Z3232 u64 64)⟩,⟨⟨Z705,(R Z4045 u51 51),Z705,Z705⟩,(R (R Z1494 u89 89) u94 94),Z2382,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3719,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,(R u100 Z1754 100),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z370 71),Z3905,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1060,(R Z2033 u36 36),(R u57 Z2922 57)⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,(R u57 Z1242 57),(R u124 Z2261 124),Z3293⟩,⟨⟨Z754,Z4066,Z754,Z754⟩,(R (R u30 Z1525 30) u62 62),Z2432,Z3512⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3762,(R u100 Z182 100),(R u100 Z182 100)⟩,Z914,(R u100 Z1865 100),(R u101 Z2742 101)⟩,⟨⟨Z452,Z3928,Z452,Z452⟩,(R Z1124 u94 94),Z2117,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z573,Z4007,Z573,Z573⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),(R u101 Z2313 101),Z3325⟩,⟨⟨Z790,Z4089,Z790,Z790⟩,Z1572,Z2464,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4129 u62 62),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u30 Z1608 30),Z2553⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3831,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z969,(R u37 Z1906 37),Z2806⟩,⟨⟨Z482,Z3953,Z482,Z482⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z3187⟩,⟨⟨Z674,(R Z4032 u62 62),Z674,Z674⟩,Z1400,Z2369,Z3395⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z876,(R Z4151 u62 62),Z876,Z876⟩,(R u101 (R u65 Z1703 65) 101),Z2630⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1020 u92 92),(R u37 (R u7 Z1962 7) 37),(R u56 Z2866 56)⟩,⟨⟨Z509,Z3972,Z509,Z509⟩,Z1203,Z2223,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z723 7),Z4051,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1499 u89 89),Z2389,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3733,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z902,Z1763,(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u65 Z415 65),Z3909,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1075 u69 69),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z548,Z3992,Z548,Z548⟩,(R u57 Z1250 57),(R u124 (R u100 Z2266 100) 124),(R u124 Z3302 124)⟩,⟨⟨Z768,Z4071,Z768,Z768⟩,Z1557,Z2437,Z3521⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3776,(R u100 Z187 100),(R u100 Z187 100)⟩,Z918,(R u100 Z1869 100),(R u56 Z2754 56)⟩,⟨⟨Z456,(R Z3936 u62 62),Z456,Z456⟩,Z1129,Z2132,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R Z593 u92 92),Z4011,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1362,Z2329,Z3333⟩,⟨⟨Z797,(R Z4093 u51 51),Z797,Z797⟩,Z1582,Z2485,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4133,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1642,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z322 71),Z3840,(R u71 Z322 71),(R u71 Z322 71)⟩,Z980,(R u37 Z1912 37),Z2821⟩,⟨⟨Z486,Z3959,Z486,Z486⟩,Z1182,Z2194,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z689,Z4036,Z689,Z689⟩,Z1408,Z2373,Z3425⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z880,Z4157,Z880,Z880⟩,Z1732,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z361 71),Z3897,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1038,(R u101 (R u71 Z1988 71) 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z519,(R Z3978 u62 62),Z519,Z519⟩,Z1219,Z2236,Z3247⟩,⟨⟨(R u71 Z739 71),Z4056,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1505 30),Z2401,Z3498⟩⟩,⟨⟨⟨Z155,Z3749,Z155,Z155⟩,Z906,(R u100 Z1799 100),(R u37 Z2703 37)⟩,⟨⟨(R u65 Z428 65),Z3920,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1103,(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨⟨Z555,Z3998,Z555,Z555⟩,Z1288,Z2276,(R Z3314 u120 120)⟩,⟨⟨Z774,(R Z4077 u62 62),Z774,Z774⟩,Z1562,Z2444,Z3540⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3783,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z943 u51 51),(R u37 Z1885 37),(R u56 Z2769 56)⟩,⟨⟨Z462,Z3940,Z462,Z462⟩,(R u7 Z1143 7),(R Z2141 u58 58),(R u57 Z3117 57)⟩,⟨⟨(R Z597 u92 92),Z4017,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1366,Z2342,Z3351⟩,⟨⟨Z801,Z4101,Z801,Z801⟩,Z1588,(R u57 Z2497 57),Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3644,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z859 u89 89),Z4139,(R Z859 u89 89),(R Z859 u89 89)⟩,(R (R Z1655 u92 92) u94 94),Z2580⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,Z992,(R u101 Z1933 101),Z2850⟩,⟨⟨Z491,Z3963,Z491,Z491⟩,Z1193,Z2205,Z3211⟩,⟨⟨(R Z701 u94 94),Z4041,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1450 30),Z2377,Z3434⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,Z887,(R u100 Z1750 100),Z2647⟩,⟨⟨(R u71 Z366 71),Z3901,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1051,Z2011,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z531,Z3982,Z531,Z531⟩,(R Z1231 u120 120),(R u124 Z2255 124),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z746 71),(R Z4060 u51 51),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1512 30),Z2418,Z3506⟩⟩,⟨⟨⟨Z178,Z3758,Z178,Z178⟩,Z910,(R u100 Z1852 100),(R u101 Z2729 101)⟩,⟨⟨Z443,Z3924,Z443,Z443⟩,Z1115,(R u121 Z2102 121),(R u57 Z3011 57)⟩,⟨⟨Z569,Z4002,Z569,Z569⟩,(R Z1312 u58 58),(R u101 Z2304 101),Z3321⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,Z1566,(R Z2458 u64 64),Z3564⟩⟩,⟨⟨⟨Z288,Z3810,Z288,Z288⟩,Z948,(R u101 Z1891 101),Z2788⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,Z1151,Z2150,(R u121 Z3137 121)⟩,⟨⟨Z628,Z4021,Z628,Z628⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2356,Z3373⟩,⟨⟨Z806,Z4116,Z806,Z806⟩,Z1592,(R u121 Z2525 121),Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,(R Z4122 u51 51),Z811,Z811⟩,Z1605,Z2545⟩,⟨⟨(R Z296 u69 69),Z3828,(R Z296 u69 69),(R Z296 u69 69)⟩,Z961,(R u101 Z1899 101),(R Z2800 u120 120)⟩,⟨⟨Z479,Z3950,Z479,Z479⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R u121 Z3149 121)⟩,⟨⟨(R Z647 u69 69),Z4027,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1396,Z2365,Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z871,Z4146,Z871,Z871⟩,(R u37 (R u1 Z1678 1) 37),Z2624⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R u56 Z2862 56)⟩,⟨⟨Z499,Z3969,Z499,Z499⟩,(R u56 Z1200 56),(R Z2220 u123 123),(R Z3233 u64 64)⟩,⟨⟨(R u7 Z710 7),(R Z4048 u62 62),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1495 u89 89) u94 94),Z2383,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z897,Z1755,(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨Z386,Z3906,Z386,Z386⟩,Z1064,(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨⟨Z545,Z3989,Z545,Z545⟩,(R u57 Z1244 57),(R u124 (R u100 Z2263 100) 124),(R u124 Z3296 124)⟩,⟨⟨Z758,Z4068,Z758,Z758⟩,(R (R u30 Z1526 30) u62 62),Z2433,Z3514⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3763,(R u100 Z183 100),(R u100 Z183 100)⟩,Z915,(R u100 Z1866 100),(R u101 Z2745 101)⟩,⟨⟨Z453,(R Z3929 u51 51),Z453,Z453⟩,(R Z1126 u94 94),Z2122,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z576,Z4008,Z576,Z576⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2317 101),Z3327⟩,⟨⟨Z794,Z4090,Z794,Z794⟩,Z1574,Z2475,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z833,Z4130,Z833,Z833⟩,(R u30 Z1609 30),Z2557⟩,⟨⟨(R u71 Z319 71),Z3832,(R u71 Z319 71),(R u71 Z319 71)⟩,Z970,(R u37 Z1907 37),(R u56 Z2808 56)⟩,⟨⟨Z483,Z3954,Z483,Z483⟩,(R u71 Z1174 71),Z2170,Z3192⟩,⟨⟨Z679,Z4033,Z679,Z679⟩,Z1402,Z2370,Z3397⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z877,Z4152,Z877,Z877⟩,(R u101 (R u65 Z1704 65) 101),Z2632⟩,⟨⟨(R u7 Z342 7),Z3886,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1971 7) 37),(R u56 Z2869 56)⟩,⟨⟨Z512,Z3973,Z512,Z512⟩,Z1209,Z2224,Z3241⟩,⟨⟨(R u7 Z725 7),Z4052,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1501 30),Z2392,Z3479⟩⟩,⟨⟨⟨Z141,Z3739,Z141,Z141⟩,Z903,Z1765,(R u124 Z2688 124)⟩,⟨⟨(R u65 Z418 65),Z3910,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z549,Z3993,Z549,Z549⟩,(R u57 Z1251 57),(R u100 Z2267 100),(R u124 Z3303 124)⟩,⟨⟨Z769,Z4072,Z769,Z769⟩,Z1558,Z2439,Z3522⟩⟩,⟨⟨⟨Z188,Z3778,Z188,Z188⟩,Z919,(R u100 Z1870 100),Z2760⟩,⟨⟨Z458,Z3937,Z458,Z458⟩,(R u7 Z1135 7),Z2135,(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨Z594,(R Z4012 u51 51),Z594,Z594⟩,Z1363,Z2330,Z3335⟩,⟨⟨Z798,(R Z4094 u51 51),Z798,Z798⟩,Z1583,Z2486,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4134,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1652,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z327 71),Z3841,(R u71 Z327 71),(R u71 Z327 71)⟩,Z982,(R u37 Z1913 37),(R Z2832 u51 51)⟩,⟨⟨Z487,Z3960,Z487,Z487⟩,Z1187,Z2195,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z691,Z4037,Z691,Z691⟩,Z1411,Z2374,Z3427⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R (R Z4160 u51 51) u62 62),Z882,Z882⟩,(R Z1734 u36 36),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3898,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1997 71) 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z523,Z3979,Z523,Z523⟩,Z1220,(R u100 Z2251 100),Z3257⟩,⟨⟨(R u71 Z740 71),Z4057,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1506 30),Z2404,Z3500⟩⟩,⟨⟨⟨Z158,Z3753,Z158,Z158⟩,Z907,Z1817,(R u37 Z2710 37)⟩,⟨⟨(R u65 Z431 65),Z3921,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1106,(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨Z557,Z3999,Z557,Z557⟩,(R u30 Z1293 30),(R u37 Z2278 37),Z3317⟩,⟨⟨Z775,Z4078,Z775,Z775⟩,Z1563,Z2450,Z3545⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3795,(R Z270 u5 5),(R Z270 u5 5)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R Z2778 u62 62)⟩,⟨⟨Z467,Z3941,Z467,Z467⟩,(R u7 Z1146 7),(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨(R Z598 u92 92),Z4018,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1367,Z2344,Z3352⟩,⟨⟨Z802,Z4102,Z802,Z802⟩,Z1589,(R u121 Z2516 121),Z3595⟩⟩⟩,⟨⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨Z864,Z4140,Z864,Z864⟩,(R (R Z1658 u92 92) u94 94),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,Z995,(R u101 Z1934 101),(R Z2853 u120 120)⟩,⟨⟨Z493,Z3964,Z493,Z493⟩,(R u56 Z1195 56),Z2211,Z3229⟩,⟨⟨(R Z702 u94 94),Z4042,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1473,Z2378,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z891,(R u100 Z1751 100),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z367 71),Z3902,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1054,(R u56 Z2025 56),(R u57 Z2919 57)⟩,⟨⟨Z535,Z3983,Z535,Z535⟩,(R Z1232 u120 120),(R u124 (R u100 Z2257 100) 124),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z748 71),(R Z4063 u62 62),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1514 30),Z2421,Z3508⟩⟩,⟨⟨⟨Z179,Z3759,Z179,Z179⟩,Z911,(R u100 Z1853 100),(R u101 Z2732 101)⟩,⟨⟨Z444,Z3925,Z444,Z444⟩,Z1118,(R u121 Z2106 121),(R u57 Z3012 57)⟩,⟨⟨Z570,Z4003,Z570,Z570⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u101 Z2307 101),Z3322⟩,⟨⟨Z785,Z4086,Z785,Z785⟩,Z1568,(R Z2459 u64 64),Z3566⟩⟩,⟨⟨⟨Z289,Z3820,Z289,Z289⟩,Z950,(R u101 Z1892 101),Z2796⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,(R u71 Z1158 71),Z2152,(R u121 Z3138 121)⟩,⟨⟨Z629,Z4023,Z629,Z629⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2358,Z3376⟩,⟨⟨Z807,Z4117,Z807,Z807⟩,Z1594,(R u121 Z2529 121),Z3603⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
