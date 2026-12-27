import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2365137 : Store4 := (node (node (node (node (node (lf 286739) (lf 3288719403) (lf 121510733455517) (lf 14228185172)) (node (lf 1695919) (lf 106115288719529) (lf 1908905) (lf 116559775957036)) (node (lf 121508719730843) (lf 7121298999747529801888) (lf 17114816699) (lf 15033172047)) (node (lf 125906229436579) (lf 1827023) (lf 3391797) (lf 125906229436579))) (node (node (lf 11074084997) (lf 35737416572945) (lf 123710025195735) (lf 13087473688)) (node (lf 29138736029715) (lf 9224218816401005428890) (lf 15906726061) (lf 125356405981236)) (node (lf 12819112095) (lf 125907840311429) (lf 17114833121) (lf 15302574180)) (node (lf 100617059377319) (lf 1531274456747122756) (lf 3162443) (lf 100617059377319))) (node (node (lf 84122371432581) (lf 12148170915) (lf 15772442787) (lf 1695900)) (node (lf 118209782210711) (lf 139100906021037) (lf 16040911023) (lf 13087752250)) (node (lf 123705863954589) (lf 647245) (lf 3416479) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3359083) (lf 8560081976655523119240))) (node (node (lf 95118293049477) (lf 1098981675319574692) (lf 131407143297191) (lf 13892911144)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 1728691) (lf 138551351017536)) (node (lf 12013838499) (lf 7315628109) (lf 3293463) (lf 12013838499)) (node (lf 90671650296583557193433100) (lf 1558297154291458074) (lf 3383707) (lf 90671650296583557193433100)))) (node (node (node (lf 1335429) (lf 11879702695) (lf 123709890863261) (lf 15301640199)) (node (lf 5436219409) (lf 864792845495894168) (lf 16040943843) (lf 15436447788)) (node (lf 990879889489084556) (lf 1728707) (lf 2072701) (lf 1884367)) (node (lf 99517145063557) (lf 123709085556881) (lf 3522869) (lf 99517145063557))) (node (node (lf 882795696314450053) (lf 106114751783081) (lf 140202699579551) (lf 123155503644696)) (node (lf 46730922074117) (lf 35738222026797) (lf 15906676941) (lf 12483739706)) (node (lf 14966579355) (lf 14564253893) (lf 2072769) (lf 125359358771296)) (node (lf 6715398561535624495238) (lf 119311307530437) (lf 3178833) (lf 6715398561535624495238))) (node (node (lf 10268778629) (lf 12282388627) (lf 59930430971941) (lf 15302099044)) (node (lf 1253401) (lf 103915996946589) (lf 1958065) (lf 123157785346106)) (node (lf 123705863938201) (lf 1695949) (lf 3178761) (lf 123705863938201)) (node (lf 1400875) (lf 53332287332377) (lf 3482023) (lf 1400875))) (node (node (lf 647185) (lf 101717107859607) (lf 1071984270166769830) (lf 125355600674856)) (node (lf 102815008792731) (lf 140200551866551) (lf 16980549813) (lf 1753283)) (node (lf 1351717) (lf 14832738501) (lf 3522841) (lf 1351717)) (node (lf 103915460059301) (lf 14832853147) (lf 11275395112) (lf 103915460059301)))) (node (node (node (lf 1335443) (lf 16040452267) (lf 139103053717661) (lf 16912539772)) (node (lf 11879456905) (lf 1414164371881811994) (lf 1941613) (lf 102266661453876)) (node (lf 990895282853224588) (lf 14295867589) (lf 1711436585126035516) (lf 2080975)) (node (lf 125906229502117) (lf 14430150867) (lf 3326271) (lf 125906229502117))) (node (node (lf 1122439) (lf 12953460909) (lf 12986944728738600517664) (lf 17046896664)) (node (lf 1252017190627065862) (lf 35738221977645) (lf 15906480301) (lf 14228570196)) (node (lf 1318945) (lf 14564237449) (lf 3195139) (lf 15436906596)) (node (lf 57727649128485) (lf 990910679573217476) (lf 3490139) (lf 57727649128485))) (node (node (lf 11342585993) (lf 169328817643556) (lf 1603338648727093284) (lf 94569274638376)) (node (lf 10330573015638421438472) (lf 1564735) (lf 2007267) (lf 17047175226)) (node (lf 123705863905425) (lf 1794255) (lf 3326221) (lf 123705863905425)) (node (lf 10994736874783114616866) (lf 14564384981) (lf 3219847) (lf 10994736874783114616866))) (node (node (lf 9961593105864873607174) (lf 855785096552530086) (lf 15638257893) (lf 98967589650476)) (node (lf 120409073885339) (lf 140200551833759) (lf 1135041811574325428) (lf 1884227)) (node (lf 29140078370853) (lf 14832738445) (lf 3424553) (lf 29140078370853)) (node (lf 103915728511141) (lf 9224371956933029675162) (lf 12080701492) (lf 103915728511141)))) (node (node (node (lf 1409359877) (lf 35737416622125) (lf 9298154428528259072156) (lf 94568200896536)) (node (lf 7674638256168252833928) (lf 7010609527555859234970) (lf 68726792429613) (lf 13893009460)) (node (lf 4228112407) (lf 14295801989) (lf 17114718399) (lf 15436775508)) (node (lf 8412526037914533249156) (lf 14430134419) (lf 3440961) (lf 8412526037914533249156))) (node (node (lf 1122313) (lf 11879653521) (lf 15772459235) (lf 1491100)) (node (lf 100615985504407) (lf 106115557187741) (lf 201218077605934) (lf 1884342)) (node (lf 53330676293657) (lf 1044949476048404616) (lf 3293443) (lf 2080998)) (node (lf 97318121824421) (lf 1098999269854716100) (lf 3490145) (lf 97318121824421))) (node (node (lf 86321394720901) (lf 846777897163571364) (lf 8707908163813707907236) (lf 105564391079976)) (node (lf 828750302635278472) (lf 106115691405495) (lf 2056403) (lf 14362869824)) (node (lf 2885984291) (lf 1053962173398220994) (lf 3260687) (lf 2885984291)) (node (lf 102816082649251) (lf 14564384921) (lf 3441021) (lf 102816082649251))) (node (node (lf 1695889) (lf 855784546461073558) (lf 15638257833) (lf 11543273516)) (node (lf 103914654638235) (lf 35738356162593) (lf 16980599003) (lf 2080963)) (node (lf 95119098552483) (lf 778319) (lf 3260721) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 68725987057749) (lf 12886007872) (lf 8707709976289488486564))))) (node (node (node (node (lf 9518817198302440767492) (lf 4228259887) (lf 139103053766813) (lf 1753223)) (node (lf 927837191354318982) (lf 106115288719513) (lf 1630363545496281130) (lf 14362705964)) (node (lf 121508719763613) (lf 565315) (lf 16846250171) (lf 15034081376)) (node (lf 99517413531813) (lf 1958095) (lf 3424565) (lf 99517413531813))) (node (node (lf 13221568645) (lf 11215841098488869093392) (lf 140202833862871) (lf 13892780056)) (node (lf 46730922074131) (lf 9224227823600260169882) (lf 130307900350637) (lf 15436513332)) (node (lf 14966595743) (lf 125908377182341) (lf 2089185) (lf 1884374)) (node (lf 127005875314855) (lf 1531274456747122708) (lf 3195211) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 12148170899) (lf 8634112179769926238370) (lf 14228357204)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 140203773485287) (lf 13893058618)) (node (lf 106113677910169) (lf 745551) (lf 3449251) (lf 106113677910169)) (node (lf 8560118005452542083208) (lf 999917328870719638) (lf 3211631) (lf 8560118005452542083208))) (node (node (lf 112711552966797) (lf 1098981675520925860) (lf 1071984270166999238) (lf 116559507521576)) (node (lf 972878685320454280) (lf 140200686117047) (lf 1126034062429536434) (lf 17047224384)) (node (lf 15235063971) (lf 14027432133) (lf 3408153) (lf 15235063971)) (node (lf 90673421238057828838834188) (lf 14967087323) (lf 10201653272) (lf 90673421238057828838834188)))) (node (node (node (lf 1597573) (lf 12819243183) (lf 139103322218653) (lf 15301927012)) (node (lf 10805715085) (lf 864792845361676440) (lf 16040943787) (lf 138550008840236)) (node (lf 990895282853224602) (lf 1859779) (lf 208915598770268) (lf 16912449615)) (node (lf 125906229469349) (lf 14027432081) (lf 3359035) (lf 125906229469349))) (node (node (lf 73735) (lf 11879702697) (lf 8265145767599913156766) (lf 125354526933016)) (node (lf 46732801155093) (lf 68723839311931) (lf 15906676909) (lf 12886392896)) (node (lf 12819095703) (lf 14564253833) (lf 1843393) (lf 15436873824)) (node (lf 8486285992611741450374) (lf 121510330785989) (lf 3391829) (lf 8486285992611741450374))) (node (node (lf 11342520453) (lf 12550824099) (lf 57731139018789) (lf 1884316)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 1941737) (lf 125356808634426)) (node (lf 106113677893777) (lf 1679555) (lf 3211529) (lf 106113677893777)) (node (lf 32438747504683) (lf 5973385241) (lf 3252619) (lf 32438747504683))) (node (node (lf 385031) (lf 100617327796375) (lf 1071983720075411622) (lf 15436415016)) (node (lf 120407194837147) (lf 140200551866543) (lf 16443547861) (lf 15033172035)) (node (lf 24741763391523) (lf 15906480325) (lf 3195163) (lf 24741763391523)) (node (lf 95119232770189) (lf 14967070931) (lf 11543085063) (lf 95119232770189)))) (node (node (node (lf 1597587) (lf 12819226791) (lf 139103053652125) (lf 2080903)) (node (lf 14026940553) (lf 1414163272302936090) (lf 68726792478821) (lf 105565196386356)) (node (lf 1302559) (lf 15369609413) (lf 16980599021) (lf 14363033684)) (node (lf 125905692565637) (lf 14698586323) (lf 3350935) (lf 125905692565637))) (node (node (lf 1237127) (lf 11879686289) (lf 12986944728738332016672) (lf 11275567144)) (node (lf 87421443301523) (lf 68723839311925) (lf 139104127590573) (lf 1753270)) (node (lf 35736342749209) (lf 15638143113) (lf 3227907) (lf 138553766936676)) (node (lf 57727112224777) (lf 1098999269854716114) (lf 3277151) (lf 57727112224777))) (node (node (lf 11342651529) (lf 169328817643540) (lf 125909316706469) (lf 98967321215016)) (node (lf 101715631349911) (lf 35738356244527) (lf 2007251) (lf 13087801408)) (node (lf 123708011454617) (lf 1794243) (lf 3162383) (lf 123708011454617)) (node (lf 102816082665643) (lf 119311441764505) (lf 3375485) (lf 102816082665643))) (node (node (lf 1187975) (lf 855785096552530070) (lf 15638257893) (lf 12215222316)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 852056) (lf 1884355)) (node (lf 55528357437477) (lf 15906480269) (lf 3326251) (lf 55528357437477)) (node (lf 97318390243469) (lf 1810525) (lf 1490951) (lf 97318390243469)))) (node (node (node (lf 2483101701) (lf 35737416622121) (lf 9298167940976408625308) (lf 98966247473176)) (node (lf 1812127763) (lf 9224227824150620029098) (lf 68726792233005) (lf 116560312827956)) (node (lf 6375858207) (lf 15369543813) (lf 140204578824415) (lf 138552693194836)) (node (lf 1368103) (lf 14698569875) (lf 3522881) (lf 1368103))) (node (node (lf 22541666164741) (lf 7084346957107568115856) (lf 15369789603) (lf 12886179904)) (node (lf 118209782161559) (lf 103916399665325) (lf 16040943847) (lf 16912924796)) (node (lf 53330676293649) (lf 1044953874094915720) (lf 3318163) (lf 17047715964)) (node (lf 101716705222823) (lf 999917878962176198) (lf 3514795) (lf 101716705222823))) (node (node (lf 95117487743109) (lf 9002857885867424759972) (lf 9003056068993060733092) (lf 11274838056)) (node (lf 972865490711134344) (lf 106115691405487) (lf 2056371) (lf 123158187999296)) (node (lf 1306066984232058915) (lf 5436448837) (lf 3211543) (lf 1306066984232058915)) (node (lf 1053937981860438178) (lf 15101272277) (lf 3473789) (lf 1053937981860438178))) (node (node (lf 1302663) (lf 106115288719541) (lf 15638257833) (lf 13087637548)) (node (lf 121506840682651) (lf 1441187619047702576) (lf 16980598971) (lf 14227767375)) (node (lf 99517145063587) (lf 909391) (lf 3309873) (lf 99517145063587)) (node (lf 8707709976289488486540) (lf 68725718556749) (lf 1597575) (lf 8707709976289488486540))))) (node (node (node (node (lf 1106053) (lf 4228243499) (lf 123709890928845) (lf 15033171975)) (node (lf 1187857) (lf 101717107875993) (lf 15906726115) (lf 123156845821996)) (node (lf 121508719730829) (lf 1614019) (lf 16846119099) (lf 15302516836)) (node (lf 95119098552453) (lf 1513254010252525584) (lf 3473717) (lf 95119098552453))) (node (node (lf 11074117765) (lf 97318524526761) (lf 140202699612375) (lf 116558433779736)) (node (lf 46732801122323) (lf 1548349) (lf 139104127639725) (lf 138550545711156)) (node (lf 10671579287) (lf 15503909063) (lf 2089153) (lf 16913186940)) (node (lf 127005875298467) (lf 1531272257522401300) (lf 3244363) (lf 127005875298467))) (node (node (lf 9731907717) (lf 12550856883) (lf 1876069) (lf 1753244)) (node (lf 7895918115861830975622) (lf 106115557138589) (lf 140203773452463) (lf 116560715481146)) (node (lf 88521223381137) (lf 876623) (lf 3514795) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 1777753) (lf 3244399) (lf 8560118009301034123400))) (node (node (lf 253969) (lf 105015777091751) (lf 1071984270166999206) (lf 14362673192)) (node (lf 1270064574955216914) (lf 105015911309487) (lf 16980549861) (lf 14227767363)) (node (lf 11476983971) (lf 14832771277) (lf 3424537) (lf 11476983971)) (node (lf 97318390292645) (lf 14832853203) (lf 1278087) (lf 97318390292645)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 139103053717709) (lf 1884167)) (node (lf 11879456909) (lf 1531963) (lf 15772442795) (lf 17047060524)) (node (lf 8117414157133615939724) (lf 1613893) (lf 208915598770236) (lf 16913129596)) (node (lf 125905424130181) (lf 1843409) (lf 3277119) (lf 125905424130181))) (node (node (lf 188423) (lf 97318390276241) (lf 9371954918371161129118) (lf 15436283928)) (node (lf 46732801122309) (lf 68723570860085) (lf 16980484301) (lf 1597622)) (node (lf 14966579351) (lf 14564335813) (lf 139654889996480) (lf 138553498501216)) (node (lf 1384489) (lf 121510599237829) (lf 3424597) (lf 1384489))) (node (node (lf 92919001391241) (lf 12550824083) (lf 1603340847951945796) (lf 16912711804)) (node (lf 10330573015638421454868) (lf 139100905971869) (lf 1071986469257216176) (lf 15436562490)) (node (lf 123705863938193) (lf 1794253) (lf 3178765) (lf 123705863938193)) (node (lf 32438613270563) (lf 6510288921) (lf 3449251) (lf 32438613270563))) (node (node (lf 647199) (lf 105015642742935) (lf 1908841) (lf 138549740404776)) (node (lf 102814874558611) (lf 140200551866527) (lf 16443547829) (lf 15033983072)) (node (lf 55528357404707) (lf 13758931085) (lf 3424547) (lf 55528357404707)) (node (lf 130303739125925) (lf 16846151899) (lf 11543830572) (lf 130303739125925)))) (node (node (node (lf 1597603) (lf 16040583343) (lf 9298167940976811344076) (lf 10470227992)) (node (lf 11879587985) (lf 105015911211163) (lf 68726792478765) (lf 13087703092)) (node (lf 2080595991) (lf 13758931077) (lf 16980484285) (lf 123159530176596)) (node (lf 125906229436549) (lf 14295916691) (lf 3375425) (lf 125906229436549))) (node (node (lf 1368199) (lf 106114751733905) (lf 12986944727638820388896) (lf 11544002604)) (node (lf 100615582834835) (lf 68723839311917) (lf 130307497500845) (lf 15033876576)) (node (lf 53330676293663) (lf 1044953874766020804) (lf 3252619) (lf 17047519332)) (node (lf 57727649128457) (lf 1098997070630109380) (lf 3318163) (lf 57727649128457))) (node (node (lf 6198790635083801870468) (lf 169328347742228) (lf 9003074085041039229124) (lf 12215189544)) (node (lf 119307817394327) (lf 35738356244511) (lf 2007219) (lf 13893107776)) (node (lf 8265006124671624741008) (lf 1925315) (lf 3211535) (lf 8265006124671624741008)) (node (lf 102815948431523) (lf 15101272279) (lf 3391869) (lf 102815948431523))) (node (node (lf 1302673) (lf 828762948696850582) (lf 128108608659625) (lf 102266124582956)) (node (lf 981886983952621714) (lf 9371810785588483047582) (lf 17114833147) (lf 16913031292)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 3391789) (lf 55528894308389)) (node (lf 130303739076749) (lf 68725987057755) (lf 1491079) (lf 130303739076749)))) (node (node (node (lf 4630585349) (lf 35737416605737) (lf 1826911) (lf 12215058456)) (node (lf 10403111059) (lf 9224227824150620029082) (lf 15906726117) (lf 14362771508)) (node (lf 10805829787) (lf 125908377247941) (lf 1148555359906676926) (lf 17047388244)) (node (lf 1324083581899038726) (lf 1744981) (lf 3547567) (lf 1324083581899038726))) (node (node (lf 22541666230281) (lf 12282405043) (lf 15772475619) (lf 1597596)) (node (lf 100615985488019) (lf 103916399665309) (lf 17114718443) (lf 2080950)) (node (lf 88521357631641) (lf 1044953874766020744) (lf 3326211) (lf 88521357631641)) (node (lf 6789194545579406164104) (lf 999917878962176150) (lf 3391845) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 1098981675520925874) (lf 9003074083391570215076) (lf 13087604776)) (node (lf 972878685320454294) (lf 106115691405471) (lf 1859795) (lf 125357211287616)) (node (lf 11208532131) (lf 6241755205) (lf 3227927) (lf 11208532131)) (node (lf 1417261) (lf 14564368537) (lf 3506557) (lf 1417261))) (node (node (lf 1433735) (lf 101717107974313) (lf 1908965) (lf 11543371820)) (node (lf 103914386186381) (lf 1441187619047702560) (lf 17114816747) (lf 14228774996)) (node (lf 99517413499043) (lf 1712335) (lf 3326257) (lf 99517413499043)) (node (lf 8707709974640019669132) (lf 123709890977949) (lf 1695879) (lf 8707709974640019669132))))) (node (node (node (node (lf 1204357) (lf 11879702699) (lf 123709890928797) (lf 15033491552)) (node (lf 3288473609) (lf 101716973658265) (lf 15906726059) (lf 125355869110316)) (node (lf 846764701413228684) (lf 1630403) (lf 9372081034554964132026) (lf 1884239)) (node (lf 125905692598437) (lf 14027432081) (lf 3506485) (lf 125905692598437))) (node (node (lf 13221798021) (lf 11879702701) (lf 140202699612319) (lf 14362542104)) (node (lf 29138736029701) (lf 35738222026805) (lf 16980484325) (lf 17047126068)) (node (lf 12819095707) (lf 8486466157489704943750) (lf 2072801) (lf 2080982)) (node (lf 127005875364007) (lf 121510599237843) (lf 3342667) (lf 127005875364007))) (node (node (lf 92919001325701) (lf 12282388643) (lf 59930430971973) (lf 15033663584)) (node (lf 7896026205551489900678) (lf 106115557073053) (lf 1958125) (lf 14362820666)) (node (lf 106113677893785) (lf 12175328519692063703106) (lf 3547567) (lf 106113677893785)) (node (lf 8560118009301034107016) (lf 6510288981) (lf 3285391) (lf 8560118009301034107016))) (node (node (lf 385041) (lf 105015777091735) (lf 1044962122311188646) (lf 123156577386536)) (node (lf 87421711769747) (lf 105015911309471) (lf 16980549845) (lf 14228676692)) (node (lf 8338730055520019054755) (lf 15906513101) (lf 3490073) (lf 8338730055520019054755)) (node (lf 97318390292621) (lf 16846135515) (lf 11274616839) (lf 97318390292621)))) (node (node (node (lf 1335431) (lf 12819226795) (lf 121510330736797) (lf 1884295)) (node (lf 10805715081) (lf 1414164371881812010) (lf 9224444023324234498218) (lf 12215287860)) (node (lf 990895282651873420) (lf 11953940561512599404548) (lf 208915598639164) (lf 2080847)) (node (lf 99517413499013) (lf 1712273) (lf 3309887) (lf 99517413499013))) (node (node (lf 319495) (lf 11879686313) (lf 1843297) (lf 138548666662936)) (node (lf 1237015) (lf 68723570860077) (lf 16980484269) (lf 1695926)) (node (lf 14966841503) (lf 15638143173) (lf 3187075) (lf 17047486560)) (node (lf 57727112241161) (lf 9003002018649834406084) (lf 3490133) (lf 57727112241161))) (node (node (lf 10268844169) (lf 1482805) (lf 1603340847951945764) (lf 2080924)) (node (lf 10330573015638421454856) (lf 9298023808194401632412) (lf 2056437) (lf 138550948364346)) (node (lf 106113677861009) (lf 1925325) (lf 3195149) (lf 106113677861009)) (node (lf 58827831877675) (lf 123709622509781) (lf 3187075) (lf 58827831877675))) (node (node (lf 647215) (lf 7010591510958326464662) (lf 7047258153) (lf 17047027752)) (node (lf 120407060603027) (lf 140200551833775) (lf 16443416757) (lf 15302418532)) (node (lf 55528894275619) (lf 15906611405) (lf 3326247) (lf 55528894275619)) (node (lf 130303739125901) (lf 14967070875) (lf 12080021511) (lf 130303739125901)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 9298167940976811344028) (lf 92369177608216)) (node (lf 14027071633) (lf 138001528610971) (lf 68726792429645) (lf 12080242740)) (node (lf 4228112411) (lf 15369674949) (lf 9335178535360133824700) (lf 125358553464916)) (node (lf 8412490009117514285188) (lf 14698602707) (lf 3408193) (lf 8412490009117514285188))) (node (node (lf 1630343) (lf 12953460905) (lf 15504023779) (lf 12080873524)) (node (lf 118207768879251) (lf 68723570810925) (lf 139104127393965) (lf 15302312036)) (node (lf 35736342700049) (lf 972891882010476680) (lf 3260675) (lf 16913318012)) (node (lf 10920940892388331929636) (lf 1098999269653364932) (lf 3408225) (lf 10920940892388331929636))) (node (node (lf 1207006482650996740) (lf 103916265447589) (lf 9003074085041039229092) (lf 102265856147496)) (node (lf 119309428072601) (lf 1432179320012783646) (lf 2056419) (lf 116561118134336)) (node (lf 1335331) (lf 1925339) (lf 3244303) (lf 1335331)) (node (lf 129205167038635) (lf 123709622509721) (lf 3416479) (lf 129205167038635))) (node (node (lf 1433745) (lf 855785096552431766) (lf 1908967) (lf 105564659515436)) (node (lf 88521223397517) (lf 1581121) (lf 16980599019) (lf 2080835)) (node (lf 55528894341157) (lf 663631) (lf 3522861) (lf 55528894341157)) (node (lf 6936768500368374268044) (lf 68725718605909) (lf 12483354682) (lf 6936768500368374268044)))) (node (node (node (lf 4630814725) (lf 35737416605713) (lf 1576312102422429726) (lf 105563317338136)) (node (lf 945853788618670227) (lf 9224227824150619963546) (lf 16980484331) (lf 123157382692916)) (node (lf 10805829783) (lf 117111747289221) (lf 2089213) (lf 15034138720)) (node (lf 127004935774371) (lf 51133264076869) (lf 3227973) (lf 127004935774371))) (node (node (lf 9740061023700435124228) (lf 12550840499) (lf 15504007331) (lf 1278031)) (node (lf 118209782145171) (lf 103916399599773) (lf 17114718439) (lf 105565599039546)) (node (lf 106113677910173) (lf 1044953874766004360) (lf 3350935) (lf 106113677910173)) (node (lf 8560118009301034123428) (lf 972895731106496662) (lf 3457381) (lf 8560118009301034123428))) (node (node (lf 112710479126669) (lf 1098979476296319140) (lf 9003074085041038983332) (lf 11274936360)) (node (lf 972878684850667656) (lf 106115691372719) (lf 1859763) (lf 15436611648)) (node (lf 11476967587) (lf 5167947789) (lf 3277079) (lf 11476967587)) (node (lf 59926672416805) (lf 15101272217) (lf 3539325) (lf 59926672416805))) (node (node (lf 1433759) (lf 101717107974297) (lf 15638241449) (lf 13892943916)) (node (lf 121506572230797) (lf 1441187618913386528) (lf 17114816731) (lf 1753295)) (node (lf 125905692565667) (lf 1695943) (lf 3375413) (lf 125905692565667)) (node (lf 8707709976289488437388) (lf 139103053766869) (lf 14227767303) (lf 8707709976289488437388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x189a39ec317075d 0xd5400b473f879a 0x11e40d181c486ab 0x5340a080828e83) (w 0x1d0e2eb85808283 0x14f6001853f0a79 0x169229fc5430b05 0xc1a385330b96)) (q (w 0x1d1e2eb85aa8e8b 0x1d261ff840d06b1 0x16fa2cdc5470b35 0x1d362c2874b8b92) (w 0x14ce00185350a65 0x1c429885d10aa9 0x17342cc45358006 0x1d460b184428e9f))) (q (q (w 0x1d4e0038011032d 0x165c3aac5d70ba9 0x1d6617e850f0eaf 0x1d623adc75705f9) (w 0x15142d747598272 0x1d7629f85d88a8b 0x1d7e255819108ad 0x9423b0c05d0131)) (q (w 0x1740ff417182e2 0x154c2e785488ec7 0x33a2a4c071007e 0x15142c340398072) (w 0x94422583a08ecb 0x17642a185830b5a 0x175c2b1444b8a1e 0xe441dd45438b02)))) (q (q (q (w 0x16262a385888b03 0xff620483fd06b1 0x144c1ac831d08a9 0x1d9e20885168a27) (w 0x135c27b84f90a25 0x1da612480168a27 0x16da3b5c24304b9 0x175621885d50bae)) (q (w 0xbfa2dcc5bb0b71 0x101c1d947578eae 0x9d409580c48edb 0x17442d1476f84e2) (w 0x168e03883470aaa 0x5a3b8c44109c5 0x27a360c6c10bee 0x1bf40414773872a))) (q (q (w 0x1b9c00b47758c02 0x1dde3a185968dcf 0x15aa2bac5d70ae9 0xc94233456b8ba2) (w 0x14ee29d85608ef3 0x20a2b0c5d70b79 0x16f610581218242 0x20a2ebc2df04ed)) (q (w 0x17242ed42dd85ba 0x1186230851c8b93 0xa8a2edc325077d 0x68c0e142a38a02) (w 0x1df617882728ef7 0x1dfe0c1822f038d 0x1e0633583250cc9 0x5a3c1c17d04c1))))) (q (q (q (q (w 0x1a2a3c2c24d0496 0xe923c3c2b10566 0x68404147898eca 0x13dc27c83588f17) (w 0x1e3e26e83b28f1b 0xb723c8c2e904e5 0x140439d42db85b6 0xe441d942dd89f6)) (q (w 0xa823c9c41109ce 0x3a4041479583aa 0x1da612387688f2f 0x1e6617582ed0105) (w 0x165c2a085ab0749 0x62c12f454185fe 0x1e6e15486ce8b57 0xa6a3cec1ef0219))) (q (q (w 0xaec14e479f85ca 0x1e8e19283c28f43 0x1e5a3d2c31708a9 0x74c3cf479783a6) (w 0x3a4173829c8f3f 0x1ea63cf80830f4f 0x17643d5c5cd0b59 0x51c0a486da8f5b)) (q (w 0x11443a682508293 0x133c02e87a888a3 0x17342ec474d89aa 0x1ec623d83268f5f) (w 0x176a3d9c2a704a1 0x190c1c887b58176 0xf1c32586450c72 0x18523dbc4f3078a)))) (q (q (q (w 0x1ede3db84f3079a 0x14be29785a1068d 0x191a2d0c5230c9d 0x11922d0c5a10f6e) (w 0x18ca3dbc4bf0346 0x10dc0d1864908de 0x12fc192846308d2 0x193c32586450c72)) (q (w 0xc5c1da464988da 0x119a3ddc4eb0f73 0x1efe19287bd8346 0x11522d0c6490b41) (w 0x20a324c49d0872 0xe5c1dd422b8456 0x116a3e1c4210f83 0x1f16275818d0646))) (q (q (w 0x13dc27c831d06b1 0x11cc22d47c7875e 0xeda3e4c437062e 0x13643e347cb8726) (w 0x64c0bf80168f8f 0x1f3e04a80828f9b 0x16320c6c18d0385 0x1c416b85590b8e)) (q (w 0xdbc24383588387 0x1f2e1ff87ca8fa3 0x1d5e09c87570a19 0x96612c84d504c5) (w 0x10dc192847308cd 0x1f4e05d827484c7 0x7f23eac0bb01b9 0x1592160c2c103ae)))))) (q (q (q (q (q (w 0xc6c22d474f8e9e 0x159e2dd85668faf 0x1cba3ecc12501e9 0xf441d747db8a4e) (w 0xebe26c84cf0622 0x1af23eec06303fd 0x11523efc7390f6a 0xe923f0c7350626)) (q (w 0x18c08847e38156 0x1f9e23a84568fcb 0x9523f4c0f50215 0x1efc35e47eb82d2) (w 0x1ce23dfc4d70e72 0x1f823dfc7bf08f6 0x19bc279846d08de 0x1e3426b84cf0f7e))) (q (q (w 0x13d437c87110e4e 0x1be4388878d095a 0xf1c3ed47bf89ea 0x9ca3dfc4f50f7e) (w 0x2743ec47e18176 0xf2409c80cc8fb3 0x1fbe05d83be8fdb 0x9d22d2c5a5068d)) (q (w 0x11c422b47f1817e 0xdb61b6845c8fe7 0x15c23fac19104c1 0x11f422a45718b9a) (w 0x68c13847f78626 0x1fee25b87dc8ff3 0x1c42d485cf0aa5 0xf142794385870a)))) (q (q (q (w 0x15562aa80708aa7 0x154a2a3c5470ad1 0x133c28987c708da 0x1be43df871d0e92) (w 0x144e27a871109ee 0x1d243c683af0e4d 0x13dc37c87bf0e3a 0x15921d7c4f50e22)) (q (w 0x17242df45658b9a 0x16a63d683a28ad3 0x94a2dfc3f90e5d 0xfe41d145c9855a) (w 0x1d26029833a8b9f 0xee23c6c2bd04b5 0x9621d8c3b109a6 0xab428743b9858a))) (q (q (w 0x9cc10981208f5b 0xf6c1d8412184ea 0xf441d947c7880e 0x94a3ffc3910ffb) (w 0xbfa2a1c0d10a86 0x982400c0cf0e9e 0x150a401c23f0576 0xd1a2a1c3c90156)) (q (w 0xacc37143478b4e 0x1d963b283a28b4f 0xe5c216480584a6 0x118a403c3bf0782) (w 0x172c2cf4809897e 0x1740a281108b3f 0x1ef626887bc9017 0x13406c826d0389))))) (q (q (q (q (w 0xbbc0418239028a 0x1440e2480d85e2 0x7540b3480f8472 0x5e40ea81f69023) (w 0x205624581da9027 0x1ebe2c187af0a1d 0x2ac3b2481784a6 0x2ac12983f30796)) (q (w 0x17dc0414819856e 0x206e21b88088bef 0x63240ec5250e5d 0x68c13887690096) (w 0xd3420b418d88ea 0x1ebc0b844178836 0x1ebc1284171856e 0x1da61ab84148837))) (q (q (w 0x1ebe1a583530829 0x117e22f84d108b1 0xa7240fc3c709e5 0x106a15cc2450572) (w 0x149415b86dd02ee 0x63436f482187e6 0x1b5440682850bf2 0x1aac142847f0bf2)) (q (w 0x2084292861f0cb2 0x142420b81710f5e 0x148c40c83f3073a 0x11fe05d80e0831b) (w 0x203617782f10105 0xff632e83fd0c65 0xb7e17082df0105 0xda4170c3650669)))) (q (q (q (w 0xf941f183ba9043 0x51c0a9841687cb 0x54e05a80d8828f 0xf643eac2830fa9) (w 0x18c439386bd028e 0x1e2a411c509073a 0x1e2e13982710172 0x20640c688230dc5)) (q (w 0x61c21b8458831b 0x11662818358830f 0x2641b8805d0831 0x1d861c787608833) (w 0xd261a483510829 0xd461f383e90539 0xd4408380610f09 0x1e5c0fd43e787d2))) (q (q (w 0x10541b881070f2f 0xd243d7841707ce 0x208e1e3871e9033 0x2064412c36f0829) (w 0xf9e3d7841707ce 0x20661e383cb0c51 0xa7e14f84db0531 0x3ec09f808303a6)) (q (w 0x105c163834907ce 0xf9e29286bc827f 0x156220bc49103fd 0xc941e045598b8e) (w 0x20a61f386aa904f 0x41c0ff80ed0f99 0x15e62e385789057 0x11b4416c4ab08bd))))))) (q (q (q (q (q (q (w 0x20c60a5813e905f 0x20ce05582ad102d 0xd9420cc0210831 0x3b420a81ff002e) (w 0x1740ea87d101f6 0xa6c14e83510466 0xafc28082e90f52 0x20d61a487af048a)) (q (w 0x1b74416c30d1059 0x5a4236844b0742 0xab41e3841b09e6 0x1eb42ec85cd0b5a) (w 0xfcc41a86bf0897 0x17e4284839d1052 0x7fa2d6c6e30db6 0x1d9412a44198832))) (q (q (w 0x20ac20c81988ecb 0x57c1b287af027e 0xdc41b781fb0fba 0xa0441882c7082a) (w 0xd4412788310602 0xe7416382d9048a 0x1d9209fc2310a12 0x178c0b483718156)) (q (w 0xf1c11882830fba 0xcc01a860704de 0xd4420a836f027e 0xe74284824505b2) (w 0x1f4209fc2c707e6 0x41c0ff81f707d2 0x1b44156841b02d2 0xb8c16f814b00ba)))) (q (q (q (w 0xe741a487af07e6 0x205a0a5c2c70a12 0x20cc31843498156 0x106e29284198da2) (w 0x106a3d7c3010506 0xe741f987af028e 0x4fc163814b0a12 0x11a209fc8290b5a)) (q (w 0x183c2368147897e 0x181c1e3861309e6 0x4fa0a5c035006e 0x4fe2d6814b0462) (w 0x52e09f85230dc5 0x8c628181d70535 0xafc118441b848a 0x20343714231848a))) (q (q (w 0x17e436a88290b5b 0x1b0c2fb47af8466 0xcc01a826e8bef 0x9be2fb8083048a) (w 0x4fe09f852b0295 0x9e20a5c5a90a1d 0xdc22d4c033006a 0x30413943718796)) (q (w 0x4fe09f85a08fa3 0x1a3240bc46d09e5 0x63409f86770a4a 0x6360278760827f) (w 0x3a4059839b013d 0x1e14041801706b2 0x1840e981d503ae 0xafc0ff81f90fba))))) (q (q (q (q (w 0xe6e281829a8167 0xafc0ff805d0165 0x3c43ce829e8167 0xafc25884a106b2) (w 0xa6c07884588ec3 0x7bc22cc785053e 0xafc40541ef80c2 0xafc3cb810c8f3b)) (q (w 0x1840f584588f2f 0x2cc3ce879700c6 0x75414d40b3857e 0x2ce3b080b28f2f) (w 0x1d8611982270105 0x18c0f3806108b1 0x141414e41e7857e 0x5c1ac878501da))) (q (q (w 0x7fc0ea81d700c2 0x7e615f81f90fba 0x7ba22cc2bf0221 0x1d820f7c2bf00c6) (w 0x20a6086878581d2 0x89e36d82270281 0xb94173879d0105 0x1b4c09f863b0166)) (q (w 0x2ce35585f90daa 0x5143d485010dc5 0x9142fc86d5057e 0x2ce05986ab0c76) (w 0xbca225c3f90895 0x16b403b80750a46 0x1aac2fc86d50f3b 0x2cc35f844b0db6)))) (q (q (q (w 0x136423082789057 0x108c1de83c109c2 0x1b6436f80bb07ae 0x1aac41584618dc6) (w 0x2cc35f844b0db6 0x112c0a4863a8167 0x20ae02e81108293 0xb9417382bf0106)) (q (w 0x112c3ce86da9063 0x1b5409f88310d7e 0x11623cec6ab0bf2 0xa6222cc1f903de) (w 0x18c0f5835901e2 0xafc11884590222 0x2fc1394831848a 0x1f3414584d51067))) (q (q (w 0x117c0c3843708aa 0x124418684470dba 0x17642d7850d0fc6 0x17342dd86d90dbe) (w 0x13cc2c1858708da 0x20c435f82ad0b92 0x4fc127863b0f3a 0x1aac2fc86d50da6)) (q (w 0x2cc30f80ab0796 0x1aac17486e2830f 0x1b6c0a685ac8b93 0x1b542e486bf0896) (w 0x18ec0c386ab0bf2 0xa404787a88b5b 0x3b41ac801706d6 0x1b8c280829d01e2)))))) (q (q (q (q (q (w 0x7e40f781f703aa 0x1b54369837102d2 0xafc12281870bf2 0x187c31d85ad0462) (w 0x7ea0f7c6ab0166 0xd6407b81f98962 0x1ea40e985050532 0xfe436d814d0282)) (q (w 0x91415f823103de 0x1aac2fc86d50da6 0x3de2d6863b030e 0x131428e84d708c9) (w 0x1b6436f8423034e 0x1b6c23681410dc6 0x3dc35f844b09e6 0x17e436a863b0b5a))) (q (q (w 0x2cc30f83cb0d56 0x3de3d780b3830e 0x894104828b04e1 0x20a20c3c2450106) (w 0xafc2fc80b303ce 0x1b4c07b86d5027e 0x7cc0f8811083cf 0xc3422386dd08be)) (q (w 0x16bc28683a50922 0x161c2e685bb0bb2 0x13cc129846d0b06 0x118430f83cb0156) (w 0x1aac09f844b0db6 0x1afc15680f70166 0x9e207bc63b03ce 0xb94104827101a6)))) (q (q (q (w 0x4f435f8083048a 0x1aac2fc86d50292 0x34e05980f7012a 0xa2a0a4c0950b79) (w 0x47c09082790376 0x52404a8245030e 0x1afc2258226830f 0x1b5412780d3030e)) (q (w 0x3dc05986ab0bf2 0xf1c3b240b38c76 0x17842c540d387f2 0x61e0b480d281ef) (w 0xb7a0ddc3e70165 0xb1c1418301031a 0x1c420ddc0b30376 0x1abc141830105c6))) (q (q (w 0x6ee05982c70376 0x79e163882b05b5 0x1ad422c80ab030d 0x61e0f386ad0c3a) (w 0x2ac1fc82ad1009 0x206430e86b50d52 0x6ec059813f030e 0x61c29580b2830f)) (q (w 0x79e2988002830f 0x1be20c3c6af030d 0x44402e87a90a02 0x4fc16c8831048a) (w 0x4fe0c380b3058e 0x2cc29285bf0831 0x2cc295813f0376 0x1c2426b8462827f))))) (q (q (q (q (w 0x1c4423682e30a3a 0xdfc31183cb09e6 0x61c09f83830702 0x1c2059c1bb0166) (w 0xc943a4413f8ab2 0x6ee1928462830f 0x2052059c0b30b41 0xc1c19341ef8422)) (q (w 0x7ce1c0842a83e3 0x1d42104c30b0885 0xe0421642118616 0x89e4118712844b) (w 0x6aa0d4c0350351 0xcc06341ab806a 0x30e01980c2818f 0x152062c0330189))) (q (q (w 0x139c3e540558062 0xb1e27587c88533 0x2c2172c4ed0ebd 0xac01f40b1805a) (w 0xc061bc841e807f 0x672181c303061d 0xdec25c402f805e 0xc3e122879e833b)) (q (w 0xb02193c3070f61 0x19841fe42c1894a 0xdee240880e86e3 0x152215cc2d90571) (w 0xafc3a643e78056 0x106612287a887fb 0xa20fc2850f15 0x14e4001442b8a6e)))) (q (q (q (w 0x1c62ab80708007 0xf820adc56d02b5 0x170424143e18b62 0x16ec1f0442d8bc2) (w 0x56e2e6815a87c3 0x153a221c59d0aed 0x17440f3444b8ba2 0x11662e5855c83cf)) (q (w 0xa215c5c70855 0x164c2a840038b6a 0x120e2c9856e88c3 0x15f225cc5930ae5) (w 0x164c2c845318b26 0xc2e18580168a6f 0x5a182c305002d 0xc2400b434b8696))) (q (q (w 0xc1e18380168613 0x5a1a9c353002d 0x197400b45398cf6 0x153e37c80168a93) (w 0x5a2a8c6ef002d 0x1bcc00b45578c7a 0x157637480168ab3 0x5a2b6c695002d)) (q (w 0x1ab400b456f8da6 0x15de31080168ae7 0x5a2bec6f5002d 0x4c1ac40178dda) (w 0x2e00583588027 0xd6200ac01506b1 0xdfc0f843598bf6 0xc1e01b830683e3)))))))) (q (q (q (q (q (q (q (w 0xc9a1acc5fd06b1 0x17b429c432786fe 0x15262f485488a73 0x15422a7c6130a9d) (w 0x17942ab45518c16 0x156630785588aaf 0x1b9a2aec6030ab9 0x17c42b645838c02)) (q (w 0x15be2fc856e8adb 0x15da2b9c5f50ae5 0x18442be45778bc6 0x5e30380168afb) (w 0x10622c5c3d90fbd 0x2c0cc4419857e 0x7dc25084ab002a 0xc141db419983f6))) (q (q (w 0x164e00985828b23 0x1bf40ea81d70016 0x133c26c83b48b3b 0x16be12582a08b5b) (w 0x26222ec4eb08b9 0x140414d45b18086 0xa7a2dac24505d2 0xae2173c0e905ce)) (q (w 0x1cf215cc0f10a0a 0x92c1a945bb89d6 0xba415145bd849a 0x10e427142a3848a) (w 0x1cfc38f443989d6 0x5c1e685768b7f 0x18c41e6872e8b83 0x1c0c1e686228b8f)))) (q (q (q (w 0x7541cd80148b93 0x1736268878e8b97 0x7da2e8c2bf0ec5 0x199a0fbc2bf00ba) (w 0x118a2f0c72908de 0x542c945e38986 0x5400985568b27 0x5400986c08bcb)) (q (w 0x4c00a85388bdb 0x17ee05582528bf3 0x54009800b0add 0x4c005856c8bfb) (w 0x2c2fc4601802a 0x180e33f84ad0bf3 0x138a2f6c00b0bd9 0x6543eb460b82c6))) (q (q (w 0x188610981aa8c3f 0x188e06082250775 0x5400580130ae5 0x1a64300463d8d5e) (w 0x188e31183be8c03 0xbea2f2c00b0bc9 0x1b542fe465d8eee 0x164e00585928bfb)) (q (w 0x115233dc77704a1 0x152234ac31308e6 0x1a6600580150026 0x1a62356c18f04b1) (w 0x139428b46998cc2 0x147c37144b38966 0xb5417e45298a52 0x15ac07246c18266))))) (q (q (q (q (w 0x39604d80b10ab6 0xd761d1835d0749 0xdde1bb83790865 0xc2e184830b09c5) (w 0x18d2180c3010865 0x1f6a165c2cb059a 0x8f414444338a3e 0x13ca2adc26104b2)) (q (w 0x9ec12e456b88de 0xac06746d3847a 0x4dc06846e7805a 0x129c34346e9807a) (w 0x164e37e85928ddb 0x15f2377c13905f9 0x1c3400a800b0026 0x1bd61cb84e28de7))) (q (q (w 0x19f42f586790b45 0x19f621b87f28cf3 0x1cd237cc2430ae5 0x1a12381c7290a46) (w 0xbfa386c6470592 0x1a4a39ec221026e 0x147239fc2ab055a 0x69423247498986)) (q (w 0x9623a6c477087e 0xc9440d47518512 0x1d8e38f872b0ebf 0x20223b2c21d0ead) (w 0xc9438f4777864a 0xb9426f82608f17 0x1ae2172c4ed0322 0x4a3afc6b30ebe)))) (q (q (q (w 0x12ec01183050626 0x118c19e87c3066a 0xf541318325034a 0x1c443938437071a) (w 0x8e39c86bd0c26 0x1cba3c7c2c50b41 0xfe43ac479d8046 0x173e1e485ce8eb3)) (q (w 0x176a3cfc2c904c1 0x9423d4c0bf0732 0x1ebe286875d8eba 0x1ec612382490609) (w 0x1f2611e827f04e9 0x8aa3c4c78904a9 0x5940ed422b8472 0x934076829c8473))) (q (q (w 0x1e5e1258796849b 0x1e223e5c24d0afa 0x1f8a00dc01b003a 0x1d0c3a38255003e) (w 0x29c00d80d10ac6 0x7610682388037 0x1a4200fc1390a85 0x119a11cc2b30556)) (q (w 0xc641da4543886e 0x1f3621e84e28f13 0x201c270812f0fa1 0x9e21e0c3c1077e) (w 0xbea3ebc247034a 0x13743f747db856a 0x146410a82f28fbf 0x17562ea850e8a33)))))) (q (q (q (q (q (w 0x20b23f9c3170761 0x4ec17f480782d2 0xfd42d2480f8442 0x2056287850d06c2) (w 0x20a605180a903cd 0x20ae1e483f90861 0x1d1c2e7482d8272 0x20d609c82fe9063)) (q (w 0xfc241bc4950a19 0x13ac3d240eb81d6 0x206e238881a8f4b 0x6ea41cc22f0fb9) (w 0x68c234483b88da 0x1b2c2378657064a 0x1b4425f883b086e 0x11b436686c70d52))) (q (q (w 0x12ec21e84648d97 0x12ec21e81ba9077 0x104c25685168977 0x10dc2728454895b) (w 0x5dc111483d88e2 0x46c038483f82ea 0x80c21a84310112 0x165c3a1825280e3)) (q (w 0x1dee142877a8863 0x1e7a249c4930a19 0xf5c061484189de 0x157421183c30776) (w 0x4c00a8309060e 0xdcc1b6484386b2 0x83c109816686db 0x11ec192846886e7)))) (q (q (q (w 0x47608e87ce908b 0x1e822f2c6410bc9 0x9243f84641847e 0x1f3e12383068f43) (w 0xec23f8c3f90a1d 0x494062484787ba 0x5641008534824b 0x4ee09d82f9051e)) (q (w 0x15ba0acc051038d 0xd40e241c78486 0xc9419d42018062 0xb1616286d285f3) (w 0x14d60bd81890a9d 0x9c40e2805105bd 0x27409242018402 0x4960d18274813b))) (q (q (w 0x1b4e0df80210389 0x21260d082ef04e1 0x212e019803504e9 0xfcc22685690a21) (w 0x11361da83b3061a 0x14460bd81890611 0xe5428884e104bd 0x9d409582708a23)) (q (w 0x15a624988148257 0x20561cc80bf0785 0x213616f87d10105 0x21323b7c84b0edd) (w 0x11d42a1484d89be 0x68c23d82008a87 0x68c23d877909be 0x8d4114884c8403))))) (q (q (q (q (w 0x68c192820108ce 0x3ec079420188f6 0x7b414e809906ea 0x9c01081e903ca) (w 0xd2202dc05b000e 0x153a079c3f90566 0x3ee38880150026 0x97a02ac09300a9)) (q (w 0x2c07d40938312 0x3b42a740fb8e22 0xafc088810b00c2 0x7a601b81f083cb) (w 0x17b20f6c037064d 0x19fc2fc41f18d86 0x8d621e85e28453 0x20f2193c4af0dd9))) (q (q (w 0x11dc25d4349894e 0x12be257860286eb 0x1a5225dc4a90fed 0x90c3cf45e3886e) (w 0x17e625888388bdb 0x482301c3d90f69 0x92c2e541219096 0x19fe3af86bc8b97)) (q (w 0xeca34ac2bf0f95 0xa0410046c389de 0x1c61bb80708403 0x1bb61bf838308d1) (w 0x1d7e01a803708d1 0x140427e84ff03e1 0x12c425086f283e3 0x10fc0bc88108f3f)))) (q (q (q (w 0xd4c28347b58496 0xbca1aac30b06aa 0x4ac1388167041e 0xacc3a1825082cf) (w 0x141e1c5805a841f 0x160a3e5c17504a1 0x17440ea859d0a0e 0x1064126829b01e2)) (q (w 0x140415f85a9053a 0xb5436286b1048a 0xfd432185a30226 0x14342878491092e) (w 0x1f2c29f85d90926 0x85c10d821d0d02 0x83c2cb88350e7a 0x1b9437e86fb0bfe))) (q (q (w 0x1c740ba82b305a2 0x86e25887dc8227 0x125e09f855f0161 0xa721cdc4870735) (w 0x18f2243c50501e2 0x16ba283c40f0802 0x127422e455f8a06 0x167612086f8893b)) (q (w 0x1ada2d7c06103fd 0x28c1d145ff8ad6 0x14142de87948747 0x9722dec2bf01e2) (w 0xd3c3b44643847e 0x1b960be88408d8b 0x6660fd84b10331 0x129625b84a50029))))))) (q (q (q (q (q (q (w 0x157c1b981270105 0x7dc03180150882 0xafc12581791026 0x75400780090b7a) (w 0x8540fa848e82f3 0x49c20c82f506e6 0x1e64220855f0a06 0x18c02e801505b6)) (q (w 0x242de82bf0496 0x6620fac1d5001e 0x242de876102f2 0xa8409381f5001e) (w 0x92c0ea82bf0536 0x6660cf87b482f3 0xafc03181f50b95 0x67e00780090b7a))) (q (q (w 0xa7a0fac2b30d55 0x13ec0bc42158f0a 0x67c15f81fd02fa 0xb9c35d424b83aa) (w 0x67c0fd824b0ec2 0x92e15f800f03aa 0x16f412584a50f3d 0x1c5a125c00f0012)) (q (w 0x113a16dc66308de 0x1a8a173c5850e96 0x5217ac73102ea 0x3c00485bd0942) (w 0xdcc3b081fa86e7 0x67c00a855f01d2 0x3c00485bd03aa 0xa5c0834009857e)))) (q (q (q (w 0xafc0cf817d02f2 0x7f20bcc00f0292 0x7540cf81790962 0x7e20bcc009057e) (w 0x2415f81d5033e 0x240bc82148013 0x260ea82bf001e 0x194a0bcc76103f1)) (q (w 0xf0a0cfc6a108de 0x11e437641d589ba 0x9f412d41f98e12 0x1c240d186ae83fb) (w 0xa5e2928710842b 0x1c421b9c81b0e11 0xdcc38844418a46 0x854330437386fe))) (q (q (w 0x9e20fcc66103f2 0xf0c37f44a18356 0x10fc28e81a904da 0x202437684d709ba) (w 0xe041c187110e12 0x7e40d6837f0102 0x7e605783c28353 0xb120d4c4cb0351)) (q (w 0x6142d742c589de 0xedc19783b2894b 0x13ee10e8834896f 0x200a2afc4770e11) (w 0x9722c2c4ed0322 0x1c122d7c23d04fe 0xdce279837308de 0x85610a86ed0e11))))) (q (q (q (q (w 0x1bfc23180bb03a9 0xdfc1c083830e12 0x97a0eac55f0d5e 0x8ea1bfc23d04fe) (w 0x20403c82f7042a 0x1e414b86d480f3 0x8bc1b9866080f3 0x13bc12e40818b92)) (q (w 0x11040408078842b 0xdf40d4855f099a 0xc2203cc1d50706 0x2060c08195072a) (w 0x1fd20d4c4ef04c1 0x74414941d589da 0x188c1f185cc83a3 0x137419283d10b02))) (q (q (w 0xffc20685e48477 0x100437942938822 0xa5e38d864d081e 0x1a2a1b9c67b05fd) (w 0xcd2193c3270956 0x16ea1bec477071a 0xfb4271438187a2 0x11ec19287bc8707)) (q (w 0x157e05587ec8883 0x4c00583590615 0x1cea2ddc07906a2 0xacc31d45a78b4e) (w 0xc8422f45bd8c9a 0xc7e18f83b08643 0x11418a8387067d 0x1b8415b8676808b)))) (q (q (q (w 0xfa407a433f8f0e 0x1cea1c3c1070222 0x1aea2e4c68d056e 0xc5417c41f583ea) (w 0x12d419042f98096 0x1cdc15986de862b 0x50603c81408643 0x1062041c0790105)) (q (w 0x1e41fe441980f2 0x48603c812087fb 0x9ba2e5c0790ec1 0x1e420f426f80f2) (w 0x179603c8798883f 0x522311c0791019 0x1e416f414980f2 0x5603c801485bf))) (q (q (w 0x2a009c0790025 0x1e4115400b80f2 0xf0603c83c08457 0x472330c0791085) (w 0x1e4125411d80f2 0x80603c82008497 0x220bcc07902f1 0xe441c0400980f2)) (q (w 0x46410183e680f3 0x1abe25f84648cf7 0x1062189c31308bd 0x83c2cb445f845a) (w 0x1c5c089817505fa 0x102c32741138cc6 0xba42dd420f8e5e 0xd413b440b848a)))))) (q (q (q (q (q (w 0x2ac1fc88048b77 0x16ee01985ba8dab 0x1bb639d86d50e39 0x1b5637086d50dad) (w 0xacc07981390225 0xcc01b83be8227 0x138c13584668df3 0xc9427383910476)) (q (w 0x129c0b4867c84d7 0x1d0c39a825509ca 0x157c279856308de 0xebc135871d0156) (w 0x1ce435e852d08ee 0x1cbc06485c70e4e 0x1cd212ac0af0dc6 0x9541e0426b8ad6))) (q (q (w 0x1c9c39c86bd064a 0x3ec3d886f484ab 0xd2421b84bb0636 0xebe1ba861309ca) (w 0x1cec3df856b0e6a 0x1af41e8871d01e6 0x171c12a87270e72 0x95637180c90e5e)) (q (w 0xdd41be831101f5 0xf543e183d5064a 0xdf63938739064a 0x11b4296c0230e69) (w 0x1c741e584f30ad6 0xa2c337825506fa 0xd2212ac0c9049e 0x15ac3904349862e)))) (q (q (q (w 0x19f628f825486fb 0x1e940b484910f5d 0x1bd62398437058e 0xe441c082dd0815) (w 0x1b3c0bf84b50946 0xa9c3c381f50e4a 0xb1c27582a50566 0x5fe21b84730f4a)) (q (w 0x1bd41b9821d064d 0xb1c3d2816902fe 0x5fe2228473086e 0xc9e1c883d10769) (w 0x13ac18b817f0e46 0xb7412284e282ff 0xacc15381f50d9e 0x9440d884f286e7))) (q (q (w 0x177c2cd8589106a 0x5fa0d8c3cd0a1e 0x1e2402a417f8272 0xf44192833b066a) (w 0xe44275831708e6 0x5fc36f86d900ab 0x1bd20bfc2550192 0x1cb436d872b0566)) (q (w 0x1cca0bfc67d02fe 0xe06159833b8ad6 0xe441e882970765 0x102e1ce872506ea) (w 0x1ffc222c3cd06f9 0x6c620581b107e6 0x2022205c4770eed 0x11dc40444a388da))))) (q (q (q (q (w 0x13442058444896b 0x15ac39841b18362 0xe040d84445879a 0x6c622283cd04aa) (w 0xf1423b85cd0375 0x176428784f307e6 0x5d4128853f097e 0x1cac38f85e10566)) (q (w 0x9540d8872d0e52 0x15aa0d8c17f0cfa 0x1b7436d8381879a 0x1e220bfc17f0362) (w 0x1ea40dd854909a2 0xe441e884770e9a 0x19ac3328655097e 0x206a0bfc25502fe))) (q (q (w 0x111638981b1864a 0x13cc21881b505fd 0x4e41e680ab003e 0x111622287188863) (w 0x6c439244318862 0x10c412a82b30642 0x10c633e817f04aa 0x19f421881130675)) (q (w 0x19b2089c3cd02fe 0x44c33180f30a3e 0x17f2089c17f04aa 0x15bc078846d062a) (w 0x93414e84f30462 0x1404004824505d2 0x5d435f86770dba 0x16f415682b702d2)))) (q (q (q (w 0x1b8436a80d3054a 0x196435580ab0a52 0x9541e681130dae 0x11b43b1411382fe) (w 0xf2c2b584f30e52 0x5fc08987150cce 0x148c12a411384aa 0xb9c12841138226)) (q (w 0x956122879082ff 0x12ca173c40f063d 0x15413543158822 0x1c9c06485c70e72) (w 0x149408940558e3a 0xc1202ac055063f 0xd64218c013002a 0xce22e3c323063a))) (q (q (w 0x178c1b3845b0042 0xe6418485930636 0xc942398437072e 0x14a218dc263006a) (w 0xc7c39d811305ee 0x12442368312863f 0x8c428584f301f6 0x1cd42ec82d90572)) (q (w 0x15ac0b487ab0da2 0xfe42e785c9055a 0x1af439786ed01a6 0x14241e580ab073a) (w 0x44c02a831f0a4a 0x2c00a801680ab 0x1542d042b98026 0x4c00a855c80ab))))))))) (q (q (q (q (q (q (q (q (w 0x14ac08942d98016 0x1494337405580aa 0x1f3a02ac0550226 0x8ec3bc41138492) (w 0x1ce435e81a308f2 0x70211dc72700aa 0x158c02587430fd6 0x2bc05f855f0616)) (q (w 0x145a057c0ab00aa 0x89432782c30806 0x1e8c13c812f0a32 0x184c26484c7015e) (w 0x137c26e8441108a 0x1c9c1928467087e 0x1efc23c86bd0346 0x8ec38e80f30e76))) (q (q (w 0x1ce402a86e30e5e 0x1af439c87270402 0x9e2057c0550c26 0xb0c14e4201813a) (w 0x39400081d08477 0x21c16b80cb0162 0x14c429b822300ca 0xfd422c83470972)) (q (w 0x124c10183610932 0xbf4286850f0ad2 0x159c2cc85d9106a 0x15fc2c3853f01ee) (w 0x4e402a81ad04a6 0x68404140018566 0x27c042827901ce 0xc641828223017e)))) (q (q (q (w 0xec40ab853109aa 0xfd429983470766 0x80c1b0849907e6 0x143c2b4849305a2) (w 0x176441a82fd0a1a 0xe4409c81ad0b32 0x12f428e40cb87a2 0x80411d40e589fa)) (q (w 0x191436382e9048a 0xa5a0abc4f5054e 0x9e20e8c39d0526 0x55a100c2e9048a) (w 0x1acc39187250346 0x8ee28f872482af 0x94e25f81a31089 0x8ee02a80af0476))) (q (q (w 0x2bc11d851f0d75 0x8ec28f87368477 0xca41db423b815e 0x103c16c42938766) (w 0x137414982c38802 0x20ec234846509a2 0x68c3228479097e 0xc4e05780550d66)) (q (w 0x10fc18582f90015 0x8d4212851b09be 0x211437c83bb08ce 0x11043d4832508f6) (w 0xbe60d1839107a2 0xc7e05780550626 0xdd40dd85070b99 0x12fc18f863907a2))))) (q (q (q (q (w 0x2bc02a831308f2 0xe441e887b88627 0x224180431f89d6 0x1c441f83f500ca) (w 0x166c2dc82fd0406 0x15ec2d985df0bba 0x10ac299850d0eae 0x13cc0b784490006)) (q (w 0x284065853f04a2 0x1be43988001014e 0xacc02a83d1063e 0x1c1c378860d0d72) (w 0xf3409c87230722 0xe27e84388003 0xc4c39580010c95 0xbe435540018476))) (q (q (w 0x15400086df0db2 0x14940574001815e 0x1b4c08940018002 0x1c626f81a308ce) (w 0x2ba050c1570db1 0x12fc42240a78a3e 0x1b5c159871a8197 0x10c40b81c082af)) (q (w 0x106434a822d030a 0x3cc15387870d9e 0x17420b416f879a 0x176420c850b045a) (w 0x5a43d586bf0cee 0xfe42e7873f056e 0x93c0b786e101a6 0x7d42de82a500aa)))) (q (q (q (w 0x2ae00081570156 0x3c30880f30add 0x1b3a069c00d000a 0x706079816f854e) (w 0x8ee370873f0d7d 0x34c05582e90382 0x29c0fa81a302ae 0x40578055049e)) (q (w 0x14041b9823a8157 0x135c26784d909ea 0x1fec00540d3849e 0x10640788185045a) (w 0x9342d4829d0ab2 0x92c17482450836 0xa9c32586890d9a 0x1ae419080f30562))) (q (q (w 0x34c05587190dbe 0x40578055054a 0x3ce08d81c28157 0xddc17e80870cf5) (w 0x7c2af82ff0036 0x159c02a81ad0272 0x161c29f85990b72 0x1ac400dc3cd0bf6)) (q (w 0x7e05580010d56 0x1b5400d80cb0e25 0x2bc02a81a3014e 0x7c05583cd0002) (w 0x1c6400d86de803f 0x600080ab003e 0x1cac38f82530d69 0x149405780550002)))))) (q (q (q (q (q (w 0xe2407d4001815e 0x153c0c285b10582 0x17408680f101da 0x66420c814d045a) (w 0x83c34686d105ba 0x1b8c15882a70c9e 0x1424152842f0c26 0x6e00080550a42)) (q (w 0x7e36c82b30141 0x3c404c83890de5 0xa740308043045a 0x1b3c12286950832) (w 0x16f415286e1054e 0x117c35f4087867e 0x21c39f82b30166 0x147426184c50282))) (q (q (w 0xbe40ab8423049e 0x1b82043c5bd067e 0xacc35f40a182de 0x28612780a10e7e) (w 0xba412285a9010d 0x169c069801f0142 0x402a80c90036 0x1af429080008037)) (q (w 0x6e00d81f50036 0x1ce400085210641 0x10bc219401b8036 0x10142e6401f8002) (w 0x119c3e1843d01f6 0x41e7847b064a 0x21e39380550346 0x143422382630e69)))) (q (q (q (w 0x14fc2a285d90fc6 0xf2c2fd84f30b0e 0x1cec39380870e3a 0x7c02a81a30036) (w 0x7e23c81468037 0x6c02ac5230001 0x11ac0f684648037 0x6c02a86bc810f)) (q (w 0x15629187388037 0x200dc01b0002 0x1062000c01b0a56 0x52406c401b9016) (w 0x68c13b827500e2 0x3ea023c047050a 0x7cc28e40a78806 0x2be0a280e28157))) (q (q (w 0x4ea059c04f0105 0x13c057410d826a 0x69c05c8082815f 0x212c311827104e6) (w 0x4ee1c887b8826b 0x5264258623083d 0x55e04186230fa1 0x6e28082bf0035)) (q (w 0x6320b7c4ff0b8d 0xec20c6c233028a 0x131404341998822 0xa140a4808309be) (w 0x8ac3a040878346 0x7b600586608383 0x2c00980150aa1 0x8ee261800a841f))))) (q (q (q (q (w 0x15da125c1450105 0x23408442538026 0x53c0a18082811b 0x53e1b484148287) (w 0xab6156875d0f59 0x1df215bc5010499 0x68c13b42c18172 0x1fc439d4277850a)) (q (w 0x44c13a42f98b4e 0x150a180c3c10227 0x91c2a741138226 0x4ea123c7a104ea) (w 0xc4e393813b89d6 0x1a3412888070741 0x17640b885890f56 0xf1c17c83f90bbe))) (q (q (w 0x169c39d83130e3a 0xc4c28983ae8627 0xc4e23887270d7a 0xa140d180470225) (w 0x19bc189879c8227 0x2ec30984710226 0x431887270d7a 0x1c9c3c9864e8227)) (q (w 0xc4c40f871c8627 0x211a189c73508de 0x143c38e831f87e6 0xc3429f85d905f2) (w 0x169c39d845104a2 0x18c423781750626 0xc0217cc7350002 0xa140d18479008e)))) (q (q (q (w 0x184c39782f90cde 0x18c439386bd0176 0xbe608985270002 0xfcc1cf83b10e39) (w 0x14fc2ec850f09e6 0x1cec2288251061a 0x11bc0ba82f90b4e 0x91a089c1130e6a)) (q (w 0xa140d18479008e 0x44a023c0bb0c26 0x11c337811387b2 0x1c9c00086310d7a) (w 0x431887270faa 0x18c439383d90d7a 0x69c2eb42478002 0x91c08982830286))) (q (q (w 0x18c430987270176 0x19ba089c6bd0002 0x18c43938113008e 0x6ea023c0010d7a) (w 0x189c02384bf08e2 0x189a089c001086e 0x17320a1c0010bb6 0x109418c800b05c2)) (q (w 0x11dc2c085771012 0x12fc19283750e9a 0x11c1c88143017e 0x50e000861d0c4e) (w 0x50c312881909e5 0x4089862b08de 0x1a0a089c0470a46 0xac43928645062a))))))) (q (q (q (q (q (q (w 0x50e15280d30566 0x50c1a486f50e49 0xc6a0a1c0470e26 0x11cc1318235034a) (w 0x1ac402383250c06 0x91c2698602848f 0x44c0a1813b0d62 0x1b6409d86d68287)) (q (w 0x104c16c41438286 0xba4122841b06a2 0x191434186c70966 0xacc15882a70e4a) (w 0x91e36c82a501a6 0x20ba141c51f008d 0xe842798169061a 0xb862c487ab04a2))) (q (q (w 0x5c42ef85d90d06 0xa0c39283f90fe2 0x1acc411871f048e 0x51406d4247808e) (w 0x1a5420c804101b7 0x16f419f861105d2 0x11400542f98142 0x69421483090106)) (q (w 0x8d41cb8035034e 0x1ea42398263104e 0x11605d83250c06 0x50c1238113008e) (w 0x13cc236867e8603 0x50c18086b5078e 0x9142d4801a8287 0x1a0c363841105d2)))) (q (q (q (w 0xac615882a70c8a 0x114418681990c89 0x11bc35980470562 0xc7c287419982ea) (w 0x114429f830d0bb2 0x1c94159825184a2 0x6660ba846f0332 0x1c840cc82270ad5)) (q (w 0x6a0ccc1430226 0x1844174841b052e 0x7d42de80a1067e 0x12d200dc2a50566) (w 0x11c19282278fbe 0x11bc0ba8250852f 0xa5c35b86b10d76 0x44c02382830036))) (q (q (w 0x13ca00dc1990286 0x11c19287df0946 0x1e2c11342b1878e 0x3a404142278562) (w 0xc06237881e8563 0x34e06982b305f1 0x6640898227008d 0x1d743f841998036)) (q (w 0x1ad40fa86bb02ea 0x6c14181990d6e 0xa5c355401b8286 0x6e00d81130db2) (w 0x34a089c523008d 0x52069c1f50176 0x6a0a1c4fd09fe 0xf74389401b8226))))) (q (q (q (q (w 0x6c0008627048e 0xf7c00d83c506fa 0x5d600d80010c4e 0xf14000856b0c55) (w 0x11a0ccc3d90036 0x66421b81750816 0x94a00dc1750036 0x11a0bac00b002a)) (q (w 0x1eca00dc01b0a4a 0x7140b482170cba 0xa14029847b0ef6 0x1120ccc2a70346) (w 0x36c319404587b2 0x9e402481a70106 0x13842a484290b52 0xf6430187a9104e))) (q (q (w 0x1f5c13b801b008e 0x10943e040db8176 0x8d419e83630c7a 0xc94029847b030e) (w 0x1340e0418787b2 0x9dc2dd80b9010e 0x6c3328285008e 0x1b1a043c0010c4e)) (q (w 0x21c16882e90332 0x431380470db2 0x11c292801b0cca 0x406d8616810f) (w 0x43417e40db8036 0x166c05680a505f6 0x177c40282ad01ee 0x1fc41e383f90ba6)))) (q (q (q (w 0xe4430140a58566 0x195c0528663015b 0x11c06d82d105d2 0x196c32f80010c2e) (w 0x1962052c01b0bce 0x19b433380a50a4a 0x21c141801b008e 0x21c0658046814b)) (q (w 0x1952043c0a50346 0x430e801b030e 0x44c04380470d66 0x1c8c1e9813a8037) (w 0x11e00d80010c5a 0x21e00d851f0e71 0x177c2ec82e10d11 0x34c1fc87f102e2))) (q (q (w 0x1ce439180870e6e 0xf1c33580010c5a 0x6c36f80470e32 0x4316872307b2) (w 0x1e4c32540478036 0x1c8c000862d07a6 0x34c12840878036 0x1c8c1e980870e6e)) (q (w 0x1b7c000862d0e72 0x1cc4237824f05ea 0x21e00d866b008e 0x11bc043881f0e31) (w 0x6c33580470e62 0x2ec02980de808f 0x1ae40238285010f 0x6c39180010c5a)))))) (q (q (q (q (q (w 0x1c8c000862d07b2 0x149439c40018036 0x1caa000c01b0002 0x600d800100aa) (w 0x8f421f817b02cd 0x48200dc27d0346 0x1a92023c0d7028a 0x19c202ac2390142)) (q (w 0x2863c386a5056a 0x11a052c49f095d 0x9c1db404781aa 0x34e2e581fa8197) (w 0x3561c38127020d 0x2ca06bc5cb03fd 0x129c28b40318062 0x35a06dc4e50167))) (q (q (w 0x18843e4410d8956 0x49e09e824a8227 0x136026814501b1 0x20a09dc3090b21) (w 0x574185413d845a 0x374047812082cf 0x5c605d80df81be 0xcf20c3c27f047a)) (q (w 0x53a0ccc481071e 0x444083802907d2 0x8743ed414f80c2 0x6040ca855883eb) (w 0x7fe0c7826083f7 0x85e34582ab0ce9 0x1442113c0890869 0x2041da423989de)))) (q (q (q (w 0x1892040c317058e 0xfa123c3cd1032 0x34201fc1e70a96 0x81c266403b8076) (w 0x79e13e825c81a3 0x64c0864207847a 0xee054803a821b 0x13ca0c9c02d092d)) (q (w 0x64c067424b8d96 0x94e11f826084a3 0x9de35d827d0cd9 0x152209bc1370aa9) (w 0x5f6328818f02fa 0x60c0bd81890a71 0x106c1b8417d82fa 0xa5e1fb850e8507))) (q (q (w 0xc2a153c17b0af9 0x134426b843f0126 0x8ac0ac80828127 0x39c04f41598902) (w 0x6840df40bd817a 0x39e240822b02b2 0x442024c04901c5 0x4cc09b41598812)) (q (w 0x4de276855a8267 0x562156c4090fc9 0x16720acc63d00c2 0x90437242b3847a) (w 0x15617b805485c3 0x662123c42f048d 0x9143d3419980a2 0x2f612480bc85eb))))) (q (q (q (q (w 0x4320a4c2850291 0x240f2410d800a 0x206275808083cb 0x24a02dc07500b5) (w 0xd3402d4093850e 0x2c00a830a80b7 0x49613e812485f3 0x64a186c27d0ff1)) (q (w 0xa9a04dc1150136 0x65412f41158312 0xc4e0138304854f 0xc5615a84990ec9) (w 0x19ca18dc40f0d31 0x12a422a431f856a 0xce61fb814a8643 0xcf624d8495068d))) (q (q (w 0x1e3219fc0a30a79 0x914276818b04fa 0xd261668214868f 0xaee15e82bb0c69) (w 0xaec31b82bf0ce1 0xd8626e86c286a3 0x1f821b1c1830511 0x1dfa1b3c23d04fe)) (q (w 0xc3438c405380a6 0x34002857686d3 0x1a8c192869c86e3 0xa1c240805286e7) (w 0x85c15a879a80a7 0x85c15282e4842f 0x1840c780d685cb 0x14404c40d7800a)))) (q (q (q (w 0x444031869886fb 0x195432884870462 0x17d415840638c66 0x1a22158c1d30c72) (w 0xa6a1c4c673061a 0x133c13e829d0562 0xe240c1880304b2 0x21415d823f05a2)) (q (w 0x10640be87508563 0x19442f48501056e 0xe7e15d86330cde 0x2c6058853b0b1d) (w 0xf4110880105ae 0x32404282b1073e 0x28c14682d105ee 0x15ac2f342218796))) (q (q (w 0x18340ea830d0c12 0x8840e185eb0be6 0xaec11f828d05a2 0x148c34242218796) (w 0x53403142b18d1a 0x8fc319839f0cce 0x75438140638576 0x15ca0a6c23f0562)) (q (w 0xadc24385f90016 0x1e5c35e863903ae 0x964267827d0536 0x8fc1c4818304c2) (w 0x15ac0a642b78576 0x3241f983f900c6 0xe261e582bb05ee 0x1954333828300c5)))))))) (q (q (q (q (q (q (q (w 0x33c27981b50ca2 0x143c2ea85df0a8e 0xaec17b80c90712 0x532141c3cb056e) (w 0xfcc031c06308de 0x165c3aa87f10a1e 0xadc14182ff09e6 0xf2c11081190236)) (q (w 0xaec16882f70192 0xa0e3aa850e8443 0x32404282b7073d 0x88c400438985ee) (w 0xe2409f802d0056 0xb4416b858d0af2 0x1cf2015c3cb051a 0x1822016c6e90e9e))) (q (q (w 0x17ac279846f0b0a 0xa34015802d0386 0x532015c3cb0442 0x20c428683a5088e) (w 0x13cc2b187470eaa 0xf2c0158119019a 0x168a015c2210576 0xf8209fc33906ba)) (q (w 0xadc031414d87ee 0x143c1f982bb05ee 0x3241e584f30fe2 0x80c17f85970eaa) (w 0x19a2015c2d10056 0x96427686b704fa 0x78c0b4816d04c2 0x18e11f829b0392)))) (q (q (q (w 0x18a0b6c5230c8d 0x14cc2a681e380ae 0x1bda110c5a50a5e 0x1ca2111c6eb0a46) (w 0x148c32386b5068e 0x148c33342b78932 0xd1c39a42b7856e 0xadc33786bd0c9e)) (q (w 0x81a15bc50d0932 0x19bc35e864f057a 0xada19cc4cf0a02 0xd1e28782b787f2) (w 0x170c299844b03c5 0x884216819d0b8a 0x8fc19c829b0392 0x56c241802e833b))) (q (q (w 0x12540ef833d0e8a 0xce414d81c9033a 0x18c01f402f847e 0xfec24d83a106be) (w 0x28c19c8223005e 0x33c066882d0032 0x45c08c811b029a 0x1b9c2d081c3057a)) (q (w 0x151c22187ab0b72 0x174c2ef85d90bba 0xb4410f821d068e 0x661e5802b051a) (w 0xb5c05180b11001 0xb6032802d007a 0x88c0e4815b0e89 0x14b4397402f8536))))) (q (q (q (q (w 0x6bc051802f0a02 0x46440080cd0366 0xadc01d802d0386 0x168424d8499057a) (w 0xa5c41b87f10dce 0x1d542b2850d0a1e 0x13cc2cb859908da 0xa34168801905fe)) (q (w 0x661e5802b047e 0x7842a0816b067d 0x11842cf80570606 0xa5c2ba833d0b4a) (w 0x143424c849b106e 0xf2c01d85970eaa 0x88c17f85990aca 0x1d5428787f1056e))) (q (q (w 0x80c10282ff0b2e 0xac00c806b00ce 0x1b9c079882a8033 0x177c2ee85470b72) (w 0x122c00e402b8792 0x3ec20481e4805b 0x1414397868d0c9e 0x1782017c5010a06)) (q (w 0x1cac186803b8ec6 0x1ad401ec4f308da 0x8fc16883cb0a46 0x14b201fc0190272) (w 0x11b4186866f08de 0x98202bc4f30e72 0x1af2031c4ed032a 0xb4401f872f00ae)))) (q (q (q (w 0xf2c00c8139047e 0x1ad415681ec8033 0x53c04885d0807f 0x5c088818f104a) (w 0x16a420c805d0a46 0xac43cb81d7007e 0x1424243824d01d2 0xbc15d829b053a)) (q (w 0x5642b9403f847e 0x19e2fa81410d6a 0x8fc2d48141007d 0x1e5c0eb81d300ce) (w 0xa6c15a839d0562 0xa94126823f090e 0x9f42f084f2807f 0x5c0ea818f04b2))) (q (q (w 0x1a1435a87970796 0xa9415a824d007e 0xb4400c816d047e 0x3ec0a082ac807f) (w 0x193c0eb81d3090e 0xfc309872f0d1a 0xa9411f82d10536 0xd2a01fc019056a)) (q (w 0xa7c0768261031e 0x3ec0a0800903a6 0x184c397868d0c9e 0x14042818505005e) (w 0x8fc168803f099e 0xbe00c82b5054a 0xfe343856b0ca1 0x14e4138806304fa)))))) (q (q (q (q (q (w 0xa6c1e481d9041a 0x1332033c24d047e 0x44408e8097102e 0x76c02c839b0d8a) (w 0x14241ce81ef0a72 0x93414d83c9085e 0x3a42d480670106 0x1a1a02cc23f053a)) (q (w 0x9f432881370ad6 0x1640af816504e2 0xad417b80c90ce6 0xa9414d802f0792) (w 0x16611f82d10032 0x962033c4b101ad 0x5f42a4806b84fa 0xf242b985510ad6))) (q (q (w 0x8fc0ea8797049a 0x244033800a8123 0x75c14e80e9090e 0x164033c23f0536) (w 0x6415a82a505a2 0x19ba02cc5a1005e 0x1cd40c180918ad6 0x7fc2a785ed03aa)) (q (w 0x1404346864f0012 0xbc1e48059099e 0x8fc00c82a5056a 0xbe291870e8033) (w 0xad431f80670cf1 0x16dc3aa87f1054a 0xbc380813906ee 0x1b403482d10796)))) (q (q (q (w 0xd141a1834100de 0x6600c870f0a02 0x73c0e68829027d 0x166115837c805f) (w 0x1472034c0190d51 0x1ae420e806d897e 0x1ad409c83f90baa 0xb4429180690556)) (q (w 0x89c41a40698796 0x70c14185970b6e 0x1be1fc81390796 0x20d42cb87550fe1) (w 0x19401587f08163 0x4e4058820300de 0xf2c00c824a8057 0xd6c044838480cb))) (q (q (w 0xde437383a1086a 0x17542a387ab0b72 0x2c42ef85d90bba 0xf43f8813907f2) (w 0xf6155823d0796 0x19416982d50a46 0x942034c2d100d2 0x166c2a3880f036a)) (q (w 0x52c2ef866f0146 0xfe405887f1061a 0x13cc39787390272 0x1af411e805780ae) (w 0x1b4415582d305aa 0xb441e580690e1e 0x6d427940698032 0x166c2a382ff019e))))) (q (q (q (q (w 0x6ec359406f8bbe 0x13cc35c846d097e 0x28e1e5806909ae 0x19416982d50079) (w 0xf629182d10146 0xb5435e83cb00ad 0x1c3c36882ab05a6 0x6403484db007a)) (q (w 0x4347401985a2 0x174202bc019007b 0x15b41c584b100b6 0x3c407686010466) (w 0x18dc20d84190012 0xa9405085b5053a 0xb44348802b048a 0x1a5c2f880570a12))) (q (q (w 0x64291869f0bde 0x107403686a28057 0xb4401582ab0baa 0x1a7c1fc83c90272) (w 0x5a015c0190a46 0x12c412687dd00b6 0x2415f823302f2 0x15e02f838b0c0e)) (q (w 0x7ca015c0010055 0x33a02fc12907de 0x64c054806f07ce 0x151c05880890296) (w 0x17643d583a30bbe 0x143c2ee85b9086a 0xb5409c83f90792 0x1a5c34f869105a6)))) (q (q (q (w 0xac28080550a46 0xae00085090032 0x64032c0010d4d 0x6c439940198056) (w 0xae279846f0e6e 0x1cda034c51f0d49 0x19b2036c23d061a 0x1c94168806d0056)) (q (w 0x6435280190d76 0x22625d873280db 0x1b2051c01305f1 0x28a036c3cb0a3e) (w 0x82427140a386b2 0x11b40dd87368153 0x11bc04440b189e6 0xb94399408989e6))) (q (q (w 0x972066c46d08de 0x1b2067c26106c6 0x15c15c406d8002 0x35e253826a80af) (w 0x1b439383750e71 0x12b428b840301f6 0x6439d87bf059a 0x3c6036864f00da)) (q (w 0x192079c1d50e69 0x19ba078c06d01e2 0x1af411e81e701ae 0x6439d80f10a2a) (w 0x1b4032806d0796 0x3c4274806481e3 0x6600c806d0e76 0x1ad2036c2cd040d))))))) (q (q (q (q (q (q (w 0x6435d87590a46 0x212c13e85e881e3 0x60c0fe4117847a 0x46e0be825a8233) (w 0x1d6208cc23d0231 0x11b401d411d8032 0x148c103803b89e6 0xc2a09bc11d0796)) (q (w 0x4dc078413f849a 0x1dac08a825a826f 0xaa0a5c2770cda 0x52c015c7250796) (w 0x4de0788137047a 0x1b220a6c75b0a19 0x53e15e811d0a46 0x864099802f051d))) (q (q (w 0x1eac17e82fb0d82 0x177c2ec80f70b36 0xbe1e580190ba6 0x143424c85ab0e51) (w 0x181438086eb005e 0x55c042870d023a 0x1c7c333827d1092 0x47411e814f0a46)) (q (w 0x148c01d402f822e 0xbc1e5811d035a 0xe43a0402f8b42 0xa4439b81cb0136) (w 0x166407b8565051e 0x4e438582fd0b2a 0x21411585230e5a 0x2124392815700ea)))) (q (q (q (w 0x1b3c164868b0c22 0x6432683cb057a 0x8f401782770cda 0xbc015813701e2) (w 0x1a7a00cc13701e2 0x28a015c11d0002 0x148c015402f897a 0x4352402b8032)) (q (w 0x147c00c802b0073 0xae1ea83bc8033 0x474395878b0969 0xee00c84d10a46) (w 0x134439b84bf0161 0x64274803b0796 0xae269802a810b 0x401d808500d1))) (q (q (w 0x1a74274872480d3 0x6603480190076 0xee39884ed0d45 0x1af400cc0010031) (w 0x82c02581bc80d3 0x2fc179853506aa 0x49418681a30182 0xaf439c87270036)) (q (w 0x1a411e827d040e 0x193c284861305ee 0x6e00c80650032 0x474397847d0045) (w 0xf2c2b540238032 0x12c01187348097 0x6e00c801b0cde 0x1cec034806d0c9d))))) (q (q (q (q (w 0x29a011c0190036 0xb34256851706ea 0x1ce439380d70c9e 0x6c39d87bf0796) (w 0x19400c80230cde 0x1104393401b8032 0x19bc39c801b0d7a 0x13b439a80190096)) (q (w 0x6403280190036 0x6e0c0830a8033 0x8e02181850051 0x20c11684a506d6) (w 0x75c30080e900c2 0x121c14e856d03a6 0x242f8824d0536 0x3a409e84a48087))) (q (q (w 0xa6c14e834b03a6 0xf0a025c009049a 0x14e2034c3bd0652 0x140078611056a) (w 0xad40be4085801a 0x1aea04dc1ad022a 0x22c08540b1863e 0x1b140ed408b821e)) (q (w 0xa8417585e50116 0x5ec04d80ed049a 0x8fc152839d04c2 0x1332060c019010a) (w 0x25c04a81db0736 0x1de0f7815500ee 0x20940ed836501a1 0x1dc08886c5082a)))) (q (q (q (w 0x7bc01284f308da 0x934243815f0616 0xa2417485b505ea 0x324060855b04ba) (w 0xf2c152839d05ee 0x1de00c8085047e 0x64152818304a5 0xba42d4813e810b)) (q (w 0x324042825d0512 0x1dc0ff800905ee 0x148c11f8019054a 0x216174803c80ef) (w 0x21402182450079 0x1dc00c80a1054a 0xe2c02d821a8087 0x121c2e5856d0c02))) (q (q (w 0xbd4118826f049a 0x91418782e90b6a 0x24021828b007a 0x32403b80a10be2) (w 0xa3400c82a505ee 0x16e05880188087 0x12a015c4230055 0x20c030802306d6)) (q (w 0x242fa85730c7a 0x19040748487049a 0xa9414d81d703a6 0x1aca025c4d50032) (w 0x30c2b9802300d2 0x1ddc35c402389a6 0x27c06384f308da 0x22c41283e30046)))))) (q (q (q (w 0x1742e881f7052a 0x3242fa8083045a 0xf2c00c82a5073a 0x2426984d509a2) (w 0x12c17682eb0306 0x8e02d85230086 0x13b41e585ff0ca9 0x962011c0430046)) (q (w 0xba4126827d0136 0xfa025c019054a 0xfe00c83cb056a 0x12c01f833b0cd9) (w 0x135402b403f8796 0xa940ee80668097 0xbd402582e90032 0x121c01f84190462))) (w 0x135417485a909da 0x148c0118019054a 0x238086 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,9408897949412680679602),(4,102815948365981),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(12,46733606748185),(13,5071206584869770567584619883970692),(14,128654404575399),(15,1148544911861424294),(17,42374254151890857272941272675201220633),(21,1148552610255134870),(22,131403183644839),(23,77078245471479180012650674),(24,95668116070537),(28,16912908412),(29,134705610260532),(30,1491124),(33,42374254151908084687231710025455403033),(34,9408879935014305194137),(35,8006711184589094887577),(36,972878685320454277),(38,6789163013784072274065),(41,99517413531801),(42,1135009372758876221),(44,62870378340120442442973318),(47,123160269340827),(49,1031427680909017221),(50,2080948),(53,846777347407683748),(54,9335151480223573549213),(55,943336908701838259416996192278),(56,70126220762173494709846185),(60,125908847091925),(64,8523427205130032160902),(65,95668115996806),(67,7969961814929763016857),(68,76171329664755832317476905),(69,990895282651873425),(70,8117364617537714864273),(72,139649251844184),(73,571996911368631905544590999686),(78,117658147291287),(80,1135006073687121981),(81,9224471043821346062514),(82,139104127500332),(83,9372085528807870136477),(84,619043772751798809598004445346),(85,631424986680928959785380331678),(86,1040449725718257817),(87,972878685119127697),(89,9335178535359664062652),(94,945856537733341331),(98,963857191877664914),(101,9003002017000365269125),(102,623978001528723597571157106729),(103,604172774547402602715880464536),(105,71333560112251040726876294),(106,57733144700127760042049676),(109,1139548160047939772),(111,7969822202791223042198),(114,140203504943294),(115,6789226070776663490694),(117,75566055071195379098968221),(121,9371792765692146983012),(125,139653681987788),(134,8449455557607280443525),(137,569510151031485099876788936854),(139,100617461751848),(140,9002857885317668905129),(141,604171565474004530245985992744),(144,6789226075724264423568),(147,783714856385847430),(149,828762948696850591),(154,77077544224957612397109392),(157,73752592523240602730545284),(160,1013405584475791494),(161,140204578537635),(163,1148545463832068262),(164,9408663734191557648528),(165,76171329493605855962038312),(166,4612172442925433061408),(169,6789226065828122878088),(179,619043770685479711927098720388),(183,9408970009756571443397),(184,7969961814929763090585),(186,1053962173263577112),(191,3984965149811873849380),(195,972895729294418073),(198,95118293147793),(204,118760544739473),(207,1026919682362122292),(212,959370086871089316),(213,1035923583082487970),(221,1071984270166999255),(224,69822255308815611099938950),(227,7084364974254185283648),(232,128657693253756),(244,15436792007),(248,140204578537530),(249,1008928926708973726),(250,11806479192865823367209),(252,999917328870719511),(253,1035953820524650642),(255,9002857884217955950725),(256,1148520721598955670),(259,1098981675453817001),(263,1053967671761666148),(264,1053968771944571045),(266,959370087072440498),(267,1135009372222005309),(274,1144037465621479582),(276,1053962173263740972),(282,1148547113166889158),(284,7859263336088862007430),(285,9408915964911037284485),(291,116558433886297),(293,12482969658),(294,9224227824150619857043),(298,1148520721666203798),(305,127008962699430),(309,139653278269481),(315,1135008823070654504),(329,1098999269653364935),(332,139102919499972),(337,1148520721598988442),(339,9003042533452146950277),(345,12148170884),(348,1053965472738410592),(352,9408668240540568117401),(353,1053963823202607261),(354,959372835784401053),(355,127008962683044),(357,139100905971756),(364,128657491935436),(365,1026937274548166740),(366,16845856892),(367,869299743725060230),(368,959366238043398301),(371,972894631258988677),(378,9224218816401340883101),(380,619043772751744753206188720262),(384,55531847458857),(386,887298196832829572),(387,109412279795844),(388,950348591616016516),(389,75566866538752097593114756),(390,8523251546600475345065),(393,887299847174111366),(394,37782658542144952042070041),(397,70730314890238214372827176),(400,9003056068993060806852),(403,134154848739524),(420,9335011869184880951453),(421,923326993851793540),(424,103916398608428),(425,986377388634980484),(428,128657491853447),(432,1022438076189417653),(435,968378385771700377),(436,64080079026581605446918228),(438,9003042556543501631629),(440,89070643503128),(441,13356138548),(442,15772475607),(445,101166412513425),(447,1098978926540390553),(448,55531847098393),(449,9003029044096291979442),(451,56826376431345803499552908),(472,120960776315076),(476,869295895300309149),(498,995415928669397190),(510,74053606357933454424907910),(536,8634058123378244501636),(537,2072672),(540,9224430508675585163442),(546,140203102208084),(550,4949442797771026957721181329596476),(558,8707894651364685938852),(575,65289927187904618030112904),(590,8671001163217266835620),(592,569509848800016688719550759062),(598,9335178535358053187741),(602,140203236540614),(603,1099006416948732114),(605,134155788370125),(637,96717644530287597777657881),(649,16980599013),(666,1144013822497169554),(676,756693807639068712),(679,139648849559684),(680,1026909785281298532),(681,1777768),(683,89070912028804),(684,126454710026372),(685,73751559392992931148497048),(686,117658617004164),(688,3416421),(693,6778716201),(694,810737003167514676),(695,864780198695960640),(696,3449129),(697,100066430959748),(699,729666712316706840),(704,999917878962200774),(705,954852191243370580),(706,125906632220845),(709,139652406853785),(717,3547457),(720,156),(725,9003042533452146950313),(726,138003206545604),(727,1098981675453816985),(730,1148521271623344298),(735,123159664853081),(736,8264871011734195830873),(739,1053968221517553861),(746,37782510954696409776357408),(752,1026943871617933408),(763,837765198806908986),(766,1053962173263904832),(768,1053962173263806516),(769,1040449725516931225),(773,9224471030624521855139),(783,9003056068993060610181),(785,1148522920622030982),(801,1098981675722277045),(804,1099007517265797316),(854,846777897163530373),(855,1148545463832297638),(887,11806353092076257116185),(889,1135035763589218428),(932,9408965506706834178238),(934,130857387352227),(937,1026915284316102803),(938,3416445),(943,130857454854279),(947,76473782561670215822180509),(949,1098981675520925843),(950,9003024536647971258525),(951,64684320575458385446764690),(952,9224471044370564792483),(953,959364587500781715),(954,954858789118541908),(960,13356040232),(961,9002857884217955950755),(964,1098997070630109317),(967,12953559221),(976,968375087236694163),(978,1062977070778040533),(987,9408884439714182389929),(989,125908578640082),(994,8560320698775009304709),(995,123709353918621),(996,824258248752439446),(998,9224471044371974340786),(1001,7932928714643804045465),(1004,119859250946199),(1005,11806479192865823391789),(1008,7932955736791659724953),(1011,73753182900152593737392292),(1012,544759510679549847462653173906),(1015,7969961829224420925593),(1017,125908847100117),(1020,8523251547150365376681),(1022,1098999269787607250),(1023,134155184300245),(1028,1148545463832297670),(1034,999917328065290387),(1037,140203236565190),(1038,15033966688),(1039,6980116565),(1040,1044956624082018502),(1043,1040453574210543766),(1049,7932955736791659724947),(1056,7859128224800969097373),(1059,120960574849177),(1060,9408668240540568248489),(1061,101167352135815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2365137,get4 s2365137 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2365137 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xff4126810d0ad9 0x2401e82e905ea 0x8c05085f109e2 0x64152839d0086) (w 0xaac35440098002 0x8e00486bb0032 0x241e582ab0495 0x60c035403f8032)) (q (w 0x19b406684f28087 0x85c1e582a50086 0xfc00c80550046 0x92a004c5a10012) (w 0xaac00485010796 0x135c04440238032 0x52c27f84fd0de6 0x15401184cf09b6))) (q (q (w 0x6415280090a02 0x3aa004c51f0796 0x2435e4023884e 0x1cd40218090807f) (w 0xad4346803f0b0a 0xf2c0048019054a 0xdd405380da8087 0x1ce423787270e6a)) (q (w 0x6415284ad09e6 0x1b433782dd0796 0x10c39d84e9007e 0x10e004864f0012) (w 0xf2c279846f01e5 0xfc11e806d0cde 0x1cec346864f09d2 0x10c36882ab0552)))) (q (q (q (w 0x660048019054a 0x2600c800900c9 0x6638d84990e2d 0xc8200fc1a3003d) (w 0x924419403f8b8e 0x1bbc16883688087 0x8f400485df0b36 0x6427685aa8097)) (q (w 0x8f413e804b0a1a 0x1a6c004871b056a 0x1ac429187150002 0x66200cc0090d02) (w 0xdec311404b83d2 0x5740b0827080ab 0xfb41ab80a880af 0x13fc1f8405b83e6))) (q (q (w 0x19e072801280c3 0x9b40d1805b00c2 0x23c1978311038a 0x2f405f8155012a) (w 0xecc1db813b0ee6 0x50411c818902f6 0x97c07c8103024e 0x9f41038849022e)) (q (w 0xb1411e84ef035a 0x40c065819680d3 0x13bc12e825f0592 0x138c244851c80d7) (w 0x1dcc009826709fa 0x184036c23d09de 0x8f42ac80bd00b6 0x13bc1db83110632))))) (q (q (q (q (w 0x1b41ac830480ef 0x21627783b700c2 0xc143b98269028d 0x214091815500e6) (w 0xcbc1888077046a 0xecc1db82930632 0xb1427780f90206 0x8f4034806b04fe)) (q (w 0x21627e87cc80ef 0xc12044c4010635 0x554039808b01de 0x12d2011c0a30046) (w 0x9c188802309ae 0xb0c04283b70526 0x1a4035827f058a 0x8f404280770352))) (q (q (w 0xc12011c72309de 0x1282035c07b017a 0x1de03f82f1023e 0xc2428e82e70475) (w 0x1ec178812300ee 0x1de1c9839509b2 0x22e13287490355 0x13bc1da83d10045)) (q (w 0x11bc390408f8f8e 0xc1a048c4f30f02 0x2561638181032a 0xbe28e840f005d) (w 0x1b40cb80ff01a5 0x1c3b581a9040e 0x12342428011001a 0x8f427784fd09c6)))) (q (q (q (w 0x103c2008013072a 0x1b40cb825e8137 0xb24082810100b2 0xf440f9838f0136) (w 0x440068007011e 0x100411e8407076a 0x13bc1ca83b7081e 0x166178800d0c46)) (q (w 0xc9a047c1430c15 0x8f40d4802709de 0x354094851c813f 0x123408385b501ea) (w 0x13bc27180230912 0x13f42008407047a 0x4a404582788143 0xbd403b81070fb2))) (q (q (w 0x1de27e807f05e2 0xcda017c401005d 0x188c1c380970122 0x1dc0f9802f05d2) (w 0x13f42df80a1074e 0x2c0108025013e 0x101c0038005004e 0x6a42d7840f0802)) (q (w 0x8f410a84ef040e 0x119439140778aba 0x58c25e848f0996 0x6a404d807702be) (w 0xbc132840f0146 0x13bc200840703e6 0x157203bc23d042a 0x18c0c08439072a)))))) (q (q (q (q (q (w 0x6a420780a300ee 0x18e20084ef047a 0x103c20084fd05b1 0x9e4012816680ef) (w 0x4a409681070ee6 0x1ec178802f0246 0x6a4277807700c6 0x7e40374063847a)) (q (w 0xc1c2ea850f083a 0x2c15583cd0272 0x22415c85fd02ea 0xfcc27e81f103a2) (w 0xe442078401080e 0x21404f855880df 0x1004162806f0146 0xe4404782070b5e))) (q (q (w 0x8f420781a900c6 0x1234069406f89de 0x138c0cb80ff090a 0x2fc27e84390ee6) (w 0x1c00680bd0026 0x18c1c8808f00de 0x8f427781a9040e 0xba003c40f0802)) (q (w 0x1dcc02c80bf00b6 0x101c11e84ef017a 0x20a017c0070202 0x1dcc42480bf0096) (w 0x212c0358305032e 0x8f412b808f004e 0x1c08082c9081e 0x7ca025c4ef076a)))) (q (q (q (w 0x2f43b9806d017e 0x103c2008407047a 0x18b202cc0070202 0x9fc279872b079a) (w 0x8f42a9804b04be 0x16b2031c40709de 0xd6400a83050aa6 0x21400980a30016)) (q (w 0x8f4200840f00c6 0xc1c404406389de 0x28c005801509ae 0x1b623680850026) (w 0x13f40a1800b0ab1 0x1e241e8872280df 0x1dc4051407789de 0x1be036806f0ab2))) (q (q (w 0x97c01783ad0095 0x44009805909fa 0x18c036807700de 0x13bc11e8401081e) (w 0x12e40d8558805f 0x4c0058015060e 0x100411e802f0006 0x2bc3b7402f881e)) (q (w 0x212c02b815d0c46 0x1c84237866480b3 0x38c2df806389e6 0x212c02c830b0042) (w 0x1640ca801a80b3 0x101c12f884b0472 0xe541c880070206 0x8f401784d9074e))))) (q (q (q (q (w 0x1274031401b89de 0x9f413f82570b7e 0xe441d580a30036 0x1c01784dd09b2) (w 0x13bc2038401081e 0xc543134007847a 0x1c8439286830cca 0x210400dc6d90e3e)) (q (w 0x9fc13e82c5047a 0x9fc13e801a805f 0x19dc15786be80b3 0x1fa2031c2170dc2) (w 0x1cc03d820102aa 0x7fc1858033006a 0xbc12b805905c2 0x13bc26c83950726))) (q (q (w 0x9fc00382c5047a 0x1224311851c805f 0x7cc07a80a3001a 0xd4c25f875e80df) (w 0x1bc1ab80ef0422 0x3d2037c23d09c6 0x1bc27f84fd0026 0x44402e81eb0b6a)) (q (w 0xb24011806b0216 0xedc11e82e11082 0xcbc02c800709de 0xedc1d983190622) (w 0xb14017800709de 0x1c27787fc8047 0x422011c0230722 0x148c011402f8fb2)))) (q (q (q (w 0x1660c083088047 0xccc051836d0051 0xec4191845b093a 0xe4c1858323032a) (w 0x13bc26e84d9072a 0xeda014c007047a 0x1c2778029062e 0x1401b804a8053)) (q (w 0xa60118029001a 0xedc001816f09c5 0x28c254845c8007 0xc1c984d90b8e) (w 0xde277823d000e 0x60401b83170939 0x147c01180290876 0xea405780c48047))) (q (q (w 0xbc431182750722 0x4402b815d011e 0x8c42584ef04be 0x232014c311047a) (w 0xde13a81c5013a 0x1dcc030826d00cd 0x6e402d809901fa 0xf6c19680370346)) (q (w 0x20c1e883dd0662 0x8e405e83b3096e 0x65c189884900d2 0x212c00383110052) (w 0x97c013825d0592 0x9e11e84ef0046 0x114c18983950005 0x97c00380270302))))))) (q (q (q (q (q (q (w 0x8f4011884b09de 0x9e0ca80588007 0xa6023802f01b1 0x9401487c70035) (w 0xaf416281970042 0xe4412e82c9059a 0x9c1d882390726 0x1c00183b7072a)) (q (w 0x13bc011825f1096 0x211c3b7401b847a 0xe441ca801b02ba 0x8c12f8003076e) (w 0xe277823d000e 0x1eda003c499089d 0x154138401b88f2 0x8e1c8844c8043))) (q (q (w 0x1a72012c2410f05 0xc4421840278002 0x2dc1df40298632 0x1c43fc402f8732) (w 0x10dc3f3403788f2 0x1b8c00186aa8097 0x16623e87a480ab 0x15600080550d25)) (q (w 0x11bc192881b0db9 0x1b8c36f86d909e6 0x15602a86d7078e 0x1e2b08173000d) (w 0x2d4124804d0291 0x6242ac404d850a 0x9ca026c04d02f6 0x8f400880b50226)))) (q (q (q (w 0x7ec398401184fe 0x15ac01d405b8ad6 0xc325403b849e 0x39a030c71900bb) (w 0x183c0a4804d00ea 0x97a033c27f047a 0x4402d823d0076 0x1c641e380670cd6)) (q (w 0xee13f864b0006 0xec316800900c1 0x1ce201dc7390dbe 0x5c4391405d80ba) (w 0x19ac008805b078a 0x8f4325825f009a 0x24316827f0e72 0x4636f805d0e32))) (q (q (w 0x4439180bb0055 0x17438c80090c5a 0x1b7c01d872b0e72 0x8f413d81708023) (w 0x1ce2015c3d90022 0x192a01dc01105c6 0x136008827b0772 0x15640c4805b0cd5)) (q (w 0xec021804d00ae 0x18b402e87190796 0x1c8c008827b0056 0x139c3b340118d72) (w 0x4400086a28057 0xee1ec847e8023 0xcc2fb82010c25 0x1f403d8073006a))))) (q (q (q (q (w 0xc2ab40438bea 0x15bc17980090eea 0x9e4425837104f6 0xcc00682b30f92) (w 0x1cc01a800f000a 0xa342fa807d00f6 0x42f840058086 0x11c40084005800a)) (q (w 0x3e21b8010801b 0x42019c4bf0021 0x11a4008403588c6 0x13623b80108087) (w 0x4202dc47b0021 0x68c008405d88ea 0x19e21f801080c3 0x42034c4c10021))) (q (q (w 0x694008406b864a 0x1c60d3801080df 0x42039c2630021 0x1d340084077846a) (w 0x1f640d801080f7 0x4203fc3750021 0x180c00840858376 0x22e41380108113)) (q (w 0x42046c1c10021 0x4d40084045808a 0x2460568010811f 0x42040c0810021) (w 0x24c0084097861a 0x7e00f80108127 0x4204cc6af0021 0x254008401b8036)))) (q (q (q (w 0xde01b8010812b 0x42025c04b0021 0x1db42ab401180da 0x32418483c50b82) (w 0x160c000856d09de 0x42036c0050012 0x1b42a784f30566 0x13bc184834b06a6)) (q (w 0x242c180010ada 0xf441dd4011800a 0x20e002808280db 0xc2204dc00505bd) (w 0x14046409d800a 0x2060028080811b 0xbe2049c0050125 0x14189409f800a))) (q (q (w 0x8600280208143 0xa2051c005024d 0xe442714005800a 0x29e219872c8053) (w 0xa9a054c3d302e1 0xba056c27f047a 0xb441b3402f80d6 0xdec04d8036815f)) (q (w 0xde0308281046e 0x9fc13982e30e5d 0x26e000869f047a 0x26c058c0bb0e3d) (w 0xb41ab80aa8137 0xcc28e401d803a 0x2e400e82a300be 0x140412a82e906ce)))))) (q (q (q (q (q (w 0x76000869f04fe 0x166c38f80af03e9 0x1a1415a850d0bbe 0x1b6c000869f014e) (w 0x16640fa402d8136 0x6dc139857105a2 0x115c00b8169016a 0x13b4056800f001a)) (q (w 0xb424884990e52 0x1a7c11e827f014e 0x1b6c342821d0002 0x28c06c402d8136) (w 0x5c3b580b5059e 0x178427680ad009e 0x23c038806f005a 0x8f413f80a70a12))) (q (q (w 0x66c04d80010d3e 0x5e0308667003a 0x9fc00b80b104e9 0x1cbc000869f047a) (w 0xf7404040178d6a 0xb6001872e803b 0x17e11e827d04bd 0x1ad202cc00f00b1)) (q (w 0x434f8647005a 0x1b6c0048715005b 0x5e00b8629103a 0x18a4004881d0db5) (w 0x634047409b8e2a 0x1a7c35a827f047a 0x191c04d872f0002 0x148c00bc02d002e)))) (q (q (q (w 0x26e1ed8016805b 0x5a051c423002d 0xf5c00b40a7871a 0x2c621080168157) (w 0x89200bc151002d 0xf6401740b7885e 0x2f615a84fa805f 0x1b201fc34d007d)) (q (w 0x26c04040bf80d6 0x1fc00283348103 0x29c04d80b100d6 0x1fc1f280048137) (w 0x29e1e8836100d6 0x2c630c80090ced 0xeda060c3eb0705 0x136400580c3881a))) (q (q (w 0x1a4a062c4f909ee 0xe4405f40c78002 0x1b4026809a817f 0xf34393839100d6) (w 0x153a036c3cb0e3a 0x3ec06088150c3e 0x1ac03f84bb00de 0x1c9c11e84ed00e6)) (q (w 0x3400086bd0d4e 0x1b6036826b001e 0x22c1cb812f016d 0x1af405d83d90b16) (w 0x22e0c386bc80e7 0x8f413f80730fc1 0x1c9c00086a70d7a 0x10602080d880e7))))) (q (q (q (q (w 0x1ce03680730c61 0x1a9c39380ab0115 0x1b431880730002 0x16c11781be80e7) (w 0x16e0c1827d00c2 0x22e12383670e25 0x1f4a04dc23d0581 0x1af40308727047a)) (q (w 0x4ac04640ab850e 0x1af2046c23d00c2 0x17a01bc6e3006e 0x2438e805f89de) (w 0x1af40558631006e 0x1843d08726806f 0xdc29a86bd04fa 0x12640bb817e806f))) (q (q (w 0x15602a863a8157 0x6a05bc3950139 0x8200dc72709be 0x1c9c142801b00c2) (w 0x5e00b80e08037 0xf6414280870035 0xf64393401b8036 0x1d411e812101ba)) (q (w 0x8613f809b0172 0x1d613f823d01bd 0x84c0418031002d 0xc2d0401784da) (w 0x2660268098810f 0x8f413f80a90d05 0x1f4c01080168137 0x9fc1e286830fc2)))) (q (q (q (w 0x46a00bc23d0162 0xf1c00b40b98ed6 0x1a0c0228686802f 0x306279846f0d1a) (w 0x2c4060801b0ca1 0x19c200bc671002e 0xc036409b8136 0x26c30c86710c6a)) (q (w 0x1b632880170d02 0x1a3204dc4ef040d 0x1b404d82cf0006 0xd4433880170d02) (w 0x1a04338806d0136 0xb2c04d406d802e 0x8f41a486348137 0xb2c0d440b18d02))) (q (q (w 0x5c340806d047a 0x1406240c18ce2 0x144c27b84f9032e 0x2940158634818b) (w 0x2cc3a980a08057 0x31401583ff0532 0x30412b809b09de 0x5c340806d0162)) (q (w 0xe4c015409b8ce2 0x95c11e84ef09c6 0x30404d81630162 0x19c400b868100da) (w 0x1406182288057 0xac26c84f709f2 0x5c340806d09de 0x1a3429280010ce2)))))))) (q (q (q (q (q (q (q (w 0xae08f8082802f 0x19ca01dc0310075 0x13bc3c44017802e 0x28c1b9858080db) (w 0x1a6c34e83cd078a 0x10204dc6a70796 0x2431540418176 0x2c00983068143)) (q (w 0xdbc04f40a3802a 0x1fcc27083950726 0x6c347409f8f76 0x1441083b0814b) (w 0xf4421280770c02 0x1a9c01380bf06e6 0x67a002c4f308da 0x2430d80450036))) (q (q (w 0x9c002868f0d36 0x185a002c4f30d4e 0x1f400f862b08de 0x7e313806b0c62) (w 0x1852022c191002d 0x18c4000861b0006 0x1de026808480d7 0xb4123801f09e5)) (q (w 0x186a00fc06b0c62 0x137c049406b8136 0x216164801680fb 0x5a049c183002d) (w 0x7740cb40b1831e 0x14e02980168167 0x5a05dc119002d 0x9400b40bf819e)))) (q (q (q (w 0x18e0ee8062804b 0x62060c6ad002d 0x16c00b401983ba 0x16e05086dc802f) (w 0x15da050c0b1016d 0x2e009800b0022 0x4601280a104c1 0x1872009c05b0e2d)) (q (w 0x16e35586b10012 0x2742ae87ef0ae5 0xf642ae409d860e 0x54005409d813a) (w 0x5600d86b28017 0xde01b80730cdd 0x192039c27f02a5 0x1960168037806e))) (q (q (w 0x23a050c087006d 0x13e11e8073009e 0x1f4c020806f0a91 0x11c0278665011e) (w 0x10611e80370b42 0x11e06e832b01b1 0x5c2027c78f0cb1 0x195411e827f0082)) (q (w 0x13c00486170cca 0x168400186548083 0xe01b80410cc6 0x198a020c0af0cc9) (w 0xbdc0048289010e 0x9ec32a404f8c2e 0x13e01b804f0cb2 0xda039c0550cb1))))) (q (q (q (q (w 0x2433140878a4a 0x1c401540af8cb2 0x1b2015c27104e6 0x1c635985730722) (w 0x1542058c4010b41 0x84c02140b7816a 0x1bc04c404380d2 0x1384008406780ce)) (q (w 0x1c2cb87da8023 0x147c01b4007843a 0x13cc00b82da80d3 0xb41e6869b0d62) (w 0x1ac2037c001006e 0x26603786250036 0x51405a855301b9 0x304033808f0b06))) (q (q (w 0x19e042827f047a 0x1ac403380010d35 0xb6c0378625006e 0x62033c5a10132) (w 0xdc00d86250a3e 0x1da00cc6b100ce 0xb200dc02f00fa 0xb4434d86b10116)) (q (w 0xad42b580070156 0x198c16d80690e36 0x19c38b80370032 0x660198036800f) (w 0x1e0038445006d 0x12016c2bd0b41 0xce00383c70002 0xfe275834f007d)))) (q (q (q (w 0x1b5a033c0850b41 0x8f404b4007800e 0x1f627680ac80df 0x232012c4ef0049) (w 0x13ac04f408584fa 0x23627e80368117 0xda047c4ff006d 0xbbc01b409785e2)) (q (w 0x26620785a0806f 0x20a04fc1450b41 0x28c01a40ab86f6 0x28e26b808f011a) (w 0x2b6120817b04c1 0x12060c4ef0c85 0x30e000809b8136 0x1aea062c0670ab5))) (q (q (w 0x32e2cb87550a1e 0x1c35983d100e1 0x90411e82f70012 0x16ba038c0c30486) (w 0x19c2d740c389de 0x8f435b40cd89de 0xc401b8056819f 0xc602480e30166)) (q (w 0x27c04180370055 0x1d402480b68057 0xf64390404984fe 0x6403d802b0092) (w 0x1adc010827f019e 0xde01b82708093 0x4c27787ff0e41 0x1c8202bc2f70092)))))) (q (q (q (q (q (w 0x2c404c820f00fe 0xbdc024801300ae 0x4c04386dc8027 0x4c00086a08027) (w 0x12604b80828027 0x2a011c0230d65 0x1952005c08f011a 0xda02bc0030186)) (q (w 0x19c05f40378342 0x1ac002407589de 0x1d403380ba80d7 0xb44037407589de) (w 0x1a03dc6b3029a 0x4c03286550602 0x20e039806480ff 0x1c03283010025))) (q (q (w 0x134c0448664812f 0x9fc001823d0172 0xd9c021803a8113 0x1e0440f866508da) (w 0x185c019827f0042 0x20c0038065012e 0xcc032403b80fe 0xad4020814c8087)) (q (w 0x195402180890932 0x25c32c866d0c2e 0xee009803b0262 0x186a013c091004d) (w 0xec01e80270002 0x15ac1e28022804f 0x8e2378499056a 0xf14036802f0139)))) (q (q (q (w 0x4401284f30d66 0x13bc011846f00ce 0x9c041803b0026 0xac01840118c3a) (w 0xdfc066856b078a 0x13bc009802104fe 0x9c008823d0076 0x1c92008c011003e)) (q (w 0x1aec11e827f0152 0xec008862f0072 0x185c02b80268023 0x4a008c03b0022) (w 0x8e00880650702 0xc277804f04b9 0x2bc00080710ca6 0x4406480230cb2))) (q (q (w 0x4600c80768007 0x982001c0690005 0x1aaa011c0ad038e 0xc0008693002e) (w 0x9e02980a4804b 0x1872017c05f0c39 0xcc00b803300a6 0x186c049802e802f)) (q (w 0xbc0008026805f 0x29200bc0170002 0x5c03240278002 0x1200bc0250006) (w 0x12017c001079a 0x32400183cd00ea 0x1c03280710002 0x1601280170012))))) (q (q (q (q (w 0x2aa00bc02d0181 0x9f401b80610256 0x1a4c3558025847a 0x52016c0030002) (w 0xc01380190036 0xf4017801e802b 0x1dc05383b48037 0x9e277839107a2)) (q (w 0x21403780510091 0x26004801e805f 0x1872018c00700b6 0x4e403d401f803e) (w 0x9c00fc2b5003e 0x126400d80310032 0x9dc01b802e8037 0x403886a50d76))) (q (q (w 0xb400a801b0c5e 0xc0d680650026 0xe0438069000a 0x312002c09b0d25) (w 0x4e001804509d6 0x62c011807104c1 0x3c275805d0f8a 0x2f402a40158006)) (q (w 0x19c00a80128037 0x2c01440138192 0xc7435582b3003e 0x62c025845b0922) (w 0x3c275805d0f8a 0x20432a80030192 0x1aca005c0030026 0x6c06583f300f2)))) (q (q (q (w 0x5c03180650006 0x4c00581ad0512 0x1604380050192 0xd427183950129) (w 0x3400c803f0146 0x1c4001800f09d6 0x1435280870dc2 0x23c0468600800b)) (q (w 0x187400e80028017 0x1a4a002c0050d1e 0x1924045401380d6 0x13ac18b805907ba) (w 0xfc0058003001a 0x4c001800f001a 0x13b4001400b810e 0x4e0c08002801b))) (q (q (w 0xa007c00f0005 0x284005400380fa 0x60348001000a 0x1aca002c033018d) (w 0x12005c00f0022 0x160328001010e 0x3413d878f04b9 0x240394011847a)) (q (w 0x940088001000e 0x6032800b000a 0xd418380b5008d 0x840158019009a) (w 0xc13f823d001e 0x2c000837f0026 0x5001a 0x0))))))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  intro h14 h28 h56 h58 h59 h60 h74 h100 h120 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2365137 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u7 Z1132 7),Z2362,Z3922⟩,⟨(R u71 Z332 71),Z1425,(R u120 (R u100 Z2692 100) 120),Z4008⟩,⟨Z688,Z1653,(R u121 Z3144 121),Z4118⟩,⟨Z899,(R u101 (R u71 Z1999 71) 101),Z3564,Z899⟩⟩,⟨⟨(R u65 Z64 65),Z1199,Z2409,Z3947⟩,⟨Z443,Z1498,(R u120 Z2783 120),Z4028⟩,⟨(R u71 Z739 71),Z1757,(R u128 Z3293 128),(R Z4141 u43 43)⟩,⟨Z948,(R (R Z2138 u41 41) u58 58),Z3661,Z948⟩⟩,⟨⟨Z178,(R u121 Z1270 121),(R u121 Z2532 121),(R Z3970 u14 14)⟩,⟨Z538,Z1535,(R u120 Z2839 120),Z4052⟩,⟨Z788,(R u37 Z1873 37),Z3331,Z788⟩,⟨Z1019,(R Z2221 u123 123),Z3801,Z1019⟩⟩,⟨⟨Z290,(R Z1339 u74 74),Z2639,Z3989⟩,⟨Z597,Z1585,(R u121 Z2944 121),Z4077⟩,⟨(R u65 Z845 65),(R u37 Z1913 37),Z3428,(R u65 Z845 65)⟩,⟨Z1097,(R (R Z2299 u41 41) u61 61),Z3881,Z1097⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1161 71),Z2370,Z3927⟩,⟨(R u7 Z344 7),(R Z1445 u124 124),(R u101 Z2738 101),(R Z4012 u51 51)⟩,⟨(R Z700 u74 74),(R u101 (R u65 Z1703 65) 101),Z3158,(R Z4123 u51 51)⟩,⟨Z904,Z2052,Z3570,Z904⟩⟩,⟨⟨(R Z87 u74 74),Z1213,Z2427,Z3953⟩,⟨Z455,Z1502,(R u120 Z2791 120),(R Z4034 u27 27)⟩,⟨(R u71 Z746 71),(R u100 Z1846 100),(R u128 (R u120 Z3305 120) 128),Z4147⟩,⟨Z964,Z2145,Z3689,Z964⟩⟩,⟨⟨(R u100 Z182 100),(R u121 Z1277 121),Z2554,(R Z3974 u14 14)⟩,⟨Z546,Z1543,(R u128 (R u120 Z2894 120) 128),Z4058⟩,⟨Z797,(R u101 Z1889 101),Z3351,Z797⟩,⟨Z1023,Z2236,Z3830,Z1023⟩⟩,⟨⟨(R u7 Z306 7),Z1375,(R Z2645 u123 123),Z3993⟩,⟨Z628,Z1592,(R u121 Z2979 121),(R Z4088 u43 43)⟩,⟨Z864,(R u101 Z1936 101),Z3439,Z864⟩,⟨Z1107,(R u101 Z2311 101),Z3900,Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1171 71),Z2374,Z3936⟩,⟨(R u71 Z366 71),(R (R Z1470 u25 25) u61 61),Z2753,Z4018⟩,⟨(R Z704 u74 74),(R u100 Z1749 100),(R (R Z3184 u58 58) u64 64),(R Z4131 u63 63)⟩,⟨Z908,(R u121 Z2093 121),Z3612,Z908⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1223 120),(R Z2458 u64 64),(R Z3959 u63 63)⟩,⟨(R (R Z519 u27 27) u43 43),Z1511,(R u120 Z2795 120),(R Z4041 u27 27)⟩,⟨Z758,(R u100 Z1859 100),Z3319,(R Z4153 u51 51)⟩,⟨Z983,(R Z2165 u74 74),Z3739,Z983⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2565 u49 49) u58 58),Z3980⟩,⟨(R Z572 u28 28),Z1553,(R u121 Z2932 121),(R Z4064 u63 63)⟩,⟨Z802,(R u101 Z1895 101),Z3380,Z802⟩,⟨(R Z1046 u5 5),(R u100 Z2251 100),Z3868,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1389 u123 123),(R u120 Z2674 120),Z3999⟩,⟨Z635,Z1598,(R Z2998 u124 124),(R Z4093 u51 51)⟩,⟨Z875,(R u101 Z1940 101),Z3510,Z875⟩,⟨Z1113,Z2325,Z3904,Z1113⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1184,Z2380,Z3941⟩,⟨Z386,Z1494,Z2771,Z4024⟩,⟨(R u7 Z722 7),(R u100 Z1753 100),(R u128 Z3246 128),(R Z4135 u51 51)⟩,⟨Z914,(R u121 Z2106 121),Z3616,Z914⟩⟩,⟨⟨Z141,(R u120 Z1227 120),(R u121 Z2519 121),(R (R Z3963 u14 14) u27 27)⟩,⟨Z525,Z1529,(R (R (R Z2831 u51 51) u56 56) u63 63),(R (R Z4045 u27 27) u51 51)⟩,⟨Z777,(R u100 Z1867 100),Z3325,(R (R Z4161 u51 51) u63 63)⟩,⟨Z997,(R Z2169 u74 74),Z3762,Z997⟩⟩,⟨⟨Z284,(R Z1335 u74 74),Z2590,Z3984⟩,⟨(R Z593 u74 74),Z1580,(R u121 Z2940 121),(R Z4071 u43 43)⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),Z3386,(R u1 Z817 1)⟩,⟨Z1060,(R u100 Z2258 100),Z3876,Z1060⟩⟩,⟨⟨(R u71 Z322 71),(R Z1393 u123 123),(R u120 Z2680 120),Z4003⟩,⟨Z681,Z1614,(R u121 Z3137 121),(R Z4102 u63 63)⟩,⟨Z891,(R u37 (R u7 Z1973 7) 37),Z3548,Z891⟩,⟨Z1124,Z2341,Z3910,Z1124⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1137 7),Z2365,(R Z3924 u43 43)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1426,(R (R Z2722 u49 49) u61 61),(R Z4009 u43 43)⟩,⟨Z694,(R u37 (R u1 Z1666 1) 37),(R u121 Z3149 121),Z4119⟩,⟨Z901,(R u101 (R u71 Z2000 71) 101),Z3566,Z901⟩⟩,⟨⟨(R u65 Z65 65),(R Z1205 u56 56),Z2414,Z3950⟩,⟨Z444,Z1499,Z2786,(R Z4029 u51 51)⟩,⟨(R u71 Z740 71),Z1758,(R u128 (R u120 Z3298 120) 128),(R (R Z4142 u43 43) u51 51)⟩,⟨Z952,(R (R Z2140 u41 41) u58 58),Z3663,Z952⟩⟩,⟨⟨Z179,(R u121 Z1271 121),Z2537,(R Z3971 u14 14)⟩,⟨Z540,Z1536,Z2843,Z4055⟩,⟨Z790,(R u37 Z1879 37),Z3333,Z790⟩,⟨Z1020,(R Z2222 u123 123),Z3820,Z1020⟩⟩,⟨⟨Z293,(R Z1340 u74 74),(R Z2641 u123 123),Z3990⟩,⟨(R Z598 u74 74),Z1586,(R (R u121 Z2945 121) u123 123),(R Z4078 u63 63)⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),Z3433,(R u65 Z847 65)⟩,⟨Z1101,(R u101 Z2304 101),Z3896,Z1101⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1163 71),Z2371,Z3928⟩,⟨(R u71 Z362 71),(R Z1446 u124 124),(R u101 Z2742 101),Z4015⟩,⟨(R Z701 u74 74),(R u101 (R u65 Z1704 65) 101),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4128⟩,⟨Z905,(R u120 Z2053 120),Z3589,Z905⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z1215 120),Z2430,Z3954⟩,⟨Z456,Z1504,(R u120 Z2792 120),(R Z4035 u27 27)⟩,⟨(R u71 Z748 71),(R u100 Z1853 100),(R u128 (R u120 Z3310 120) 128),(R Z4148 u51 51)⟩,⟨Z966,Z2148,Z3708,Z966⟩⟩,⟨⟨(R u100 Z183 100),(R u121 Z1279 121),Z2557,(R (R Z3975 u14 14) u51 51)⟩,⟨(R Z567 u28 28),Z1544,(R u128 (R u120 Z2896 120) 128),Z4059⟩,⟨Z798,(R u101 Z1890 101),Z3352,Z798⟩,⟨Z1025,(R u60 Z2239 60),Z3854,Z1025⟩⟩,⟨⟨(R u7 Z312 7),Z1381,(R Z2646 u123 123),(R Z3994 u51 51)⟩,⟨Z629,Z1594,(R u121 Z2980 121),Z4089⟩,⟨Z865,(R u101 Z1937 101),Z3443,Z865⟩,⟨Z1108,(R u101 Z2313 101),Z3901,Z1108⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1172 71),Z2375,(R Z3938 u63 63)⟩,⟨(R u71 Z367 71),(R (R Z1472 u25 25) u61 61),Z2758,Z4019⟩,⟨Z705,(R u100 Z1750 100),(R u128 Z3186 128),(R Z4132 u43 43)⟩,⟨Z909,(R u121 Z2096 121),Z3613,Z909⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1224 120),(R Z2460 u64 64),(R Z3960 u14 14)⟩,⟨Z520,Z1513,Z2797,(R (R Z4042 u27 27) u43 43)⟩,⟨Z764,(R u100 Z1864 100),Z3321,Z4156⟩,⟨Z986,(R Z2166 u74 74),Z3754,Z986⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2577,Z3981⟩,⟨Z578,Z1555,(R u121 Z2933 121),Z4066⟩,⟨Z803,(R u101 Z1898 101),Z3382,Z803⟩,⟨Z1051,Z2253,Z3873,Z1051⟩⟩,⟨⟨(R u71 Z319 71),(R Z1390 u123 123),(R u100 Z2676 100),(R Z4000 u27 27)⟩,⟨(R Z647 u69 69),Z1603,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),(R Z4094 u51 51)⟩,⟨Z877,(R u101 Z1941 101),Z3525,Z877⟩,⟨Z1114,Z2329,(R Z3905 u27 27),Z1114⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1187,Z2381,Z3942⟩,⟨(R u1 Z398 1),Z1495,Z2773,Z4025⟩,⟨(R u7 Z725 7),(R u100 Z1754 100),Z3251,Z4138⟩,⟨Z917,(R u121 Z2109 121),Z3619,Z917⟩⟩,⟨⟨Z155,Z1229,(R u121 Z2523 121),(R Z3965 u14 14)⟩,⟨Z529,Z1531,(R u120 Z2833 120),(R Z4048 u27 27)⟩,⟨Z778,(R u100 Z1868 100),Z3326,(R Z4167 u63 63)⟩,⟨Z1001,(R Z2217 u123 123),Z3763,Z1001⟩⟩,⟨⟨Z285,Z1336,Z2591,Z3985⟩,⟨(R Z594 u74 74),Z1581,(R u121 Z2941 121),Z4072⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 Z1906 37),Z3424,(R (R Z833 u25 25) u49 49)⟩,⟨(R Z1072 u69 69),(R u100 Z2260 100),Z3877,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z327 71),Z1421,(R u100 Z2683 100),Z4004⟩,⟨Z682,(R (R Z1628 u28 28) u64 64),(R u121 Z3138 121),Z4114⟩,⟨Z892,(R u37 (R u7 Z1974 7) 37),Z3550,Z892⟩,⟨Z1126,Z2346,Z3914,Z1126⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1143 7),Z2366,Z3925⟩,⟨Z334,Z1428,(R u101 Z2732 101),Z4010⟩,⟨Z698,(R u101 (R u65 Z1692 65) 101),(R u121 Z3150 121),Z4121⟩,⟨Z902,(R (R Z2034 u36 36) u56 56),Z3568,Z902⟩⟩,⟨⟨(R u65 Z67 65),Z1209,Z2420,Z3951⟩,⟨Z450,Z1500,Z2788,Z4032⟩,⟨(R u71 Z742 71),(R u100 Z1799 100),(R u128 (R u120 Z3299 120) 128),(R Z4145 u43 43)⟩,⟨Z958,(R (R Z2141 u41 41) u58 58),Z3665,Z958⟩⟩,⟨⟨(R u100 Z180 100),(R u121 Z1274 121),Z2541,(R (R Z3972 u14 14) u43 43)⟩,⟨Z541,Z1538,Z2850,Z4056⟩,⟨Z795,(R u37 Z1880 37),Z3337,Z795⟩,⟨Z1021,Z2223,Z3821,Z1021⟩⟩,⟨⟨(R u7 Z304 7),Z1372,(R Z2642 u123 123),(R Z3991 u43 43)⟩,⟨(R (R Z621 u5 5) u14 14),Z1590,(R u121 Z2977 121),Z4085⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z3434,(R u65 Z849 65)⟩,⟨Z1103,(R u101 Z2307 101),(R Z3898 u14 14),Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1167 71),Z2372,(R Z3929 u51 51)⟩,⟨(R u71 Z363 71),Z1447,(R u101 Z2745 101),(R Z4016 u63 63)⟩,⟨Z702,Z1712,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4129⟩,⟨Z906,(R u120 (R u100 Z2054 100) 120),Z3610,Z906⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1220,Z2432,(R Z3955 u51 51)⟩,⟨Z460,Z1507,(R u120 Z2793 120),(R Z4037 u27 27)⟩,⟨(R u71 Z749 71),(R u100 Z1855 100),(R u128 (R Z3313 u124 124) 128),Z4151⟩,⟨Z970,Z2154,Z3710,Z970⟩⟩,⟨⟨Z184,(R u121 Z1280 121),(R (R Z2562 u49 49) u58 58),(R Z3978 u14 14)⟩,⟨(R Z569 u28 28),Z1545,(R u120 Z2908 120),(R Z4060 u51 51)⟩,⟨Z799,(R u101 Z1891 101),Z3372,Z799⟩,⟨Z1028,(R u60 Z2242 60),Z3861,Z1028⟩⟩,⟨⟨(R u7 Z315 7),Z1384,Z2647,Z3997⟩,⟨Z631,Z1595,(R u121 Z2981 121),Z4090⟩,⟨Z871,(R u101 Z1938 101),Z3481,Z871⟩,⟨Z1109,(R u101 Z2316 101),Z3902,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u71 Z1175 71),Z2376,(R Z3939 u14 14)⟩,⟨(R u71 Z368 71),Z1487,Z2762,Z4021⟩,⟨(R u7 Z716 7),(R u100 Z1751 100),(R u128 Z3199 128),Z4133⟩,⟨Z910,(R u121 Z2100 121),Z3614,Z910⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1225,(R Z2461 u64 64),(R Z3961 u14 14)⟩,⟨Z522,Z1515,Z2798,(R Z4043 u27 27)⟩,⟨Z768,(R u100 Z1865 100),Z3322,(R Z4157 u63 63)⟩,⟨Z989,(R Z2167 u74 74),Z3756,Z989⟩⟩,⟨⟨Z188,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2588,(R Z3982 u27 27)⟩,⟨Z579,Z1556,(R u121 Z2934 121),Z4069⟩,⟨Z809,(R u101 Z1899 101),Z3384,Z809⟩,⟨Z1054,(R u100 Z2254 100),Z3874,Z1054⟩⟩,⟨⟨(R u71 Z320 71),(R Z1391 u123 123),Z2677,Z4001⟩,⟨(R Z651 u69 69),Z1604,(R u121 Z3132 121),Z4100⟩,⟨Z879,Z1957,Z3528,Z879⟩,⟨Z1121,Z2332,(R Z3906 u27 27),Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1193,Z2382,(R Z3943 u27 27)⟩,⟨(R u65 Z424 65),Z1496,(R u120 Z2780 120),(R Z4026 u43 43)⟩,⟨(R u71 Z733 71),Z1755,(R Z3263 u123 123),(R Z4139 u63 63)⟩,⟨(R (R Z942 u27 27) u51 51),Z2117,Z3620,(R (R Z942 u27 27) u51 51)⟩⟩,⟨⟨Z158,(R u121 Z1265 121),(R u121 Z2525 121),(R Z3967 u14 14)⟩,⟨Z531,Z1532,(R u120 Z2834 120),(R (R Z4049 u27 27) u63 63)⟩,⟨Z785,(R u100 Z1869 100),Z3327,Z785⟩,⟨Z1017,(R Z2219 u123 123),Z3776,Z1017⟩⟩,⟨⟨Z287,(R Z1337 u74 74),Z2592,Z3986⟩,⟨(R Z595 u74 74),Z1582,(R u121 Z2942 121),Z4073⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),Z3425,(R u65 Z840 65)⟩,⟨Z1076,(R u100 Z2264 100),Z3878,Z1076⟩⟩,⟨⟨(R u71 Z328 71),Z1422,(R u120 (R u100 Z2685 100) 120),Z4006⟩,⟨Z686,(R (R Z1629 u28 28) u64 64),(R u121 Z3142 121),Z4115⟩,⟨Z895,(R u101 (R u71 Z1988 71) 101),Z3551,Z895⟩,⟨Z1127,Z2359,Z3920,Z1127⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1158 71),Z2368,Z3926⟩,⟨(R u7 Z340 7),Z1434,(R u101 Z2736 101),Z4011⟩,⟨(R Z699 u74 74),(R u101 (R u65 Z1698 65) 101),Z3155,(R Z4122 u51 51)⟩,⟨Z903,(R u100 Z2050 100),Z3569,Z903⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1212 120),Z2424,(R Z3952 u43 43)⟩,⟨Z454,Z1501,(R u120 Z2790 120),(R Z4033 u63 63)⟩,⟨(R u71 Z745 71),Z1817,(R u128 (R u120 Z3304 120) 128),(R (R Z4146 u43 43) u63 63)⟩,⟨Z961,Z2144,Z3670,Z961⟩⟩,⟨⟨Z181,(R u121 Z1276 121),Z2553,(R Z3973 u14 14)⟩,⟨Z544,Z1540,(R u128 (R u120 Z2887 120) 128),(R Z4057 u43 43)⟩,⟨Z796,(R u37 (R Z1888 u5 5) 37),Z3339,Z796⟩,⟨Z1022,(R u60 Z2235 60),Z3823,Z1022⟩⟩,⟨⟨(R u7 Z305 7),Z1373,(R Z2644 u123 123),Z3992⟩,⟨Z626,Z1591,(R u121 Z2978 121),Z4086⟩,⟨Z859,(R u101 Z1934 101),Z3437,Z859⟩,⟨Z1105,(R u101 Z2310 101),Z3899,Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1169 71),Z2373,(R Z3930 u51 51)⟩,⟨(R u71 Z365 71),(R (R Z1469 u25 25) u61 61),Z2748,(R Z4017 u27 27)⟩,⟨(R Z703 u74 74),(R Z1735 u36 36),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4130 u63 63)⟩,⟨Z907,(R u120 (R u100 Z2056 100) 120),Z3611,Z907⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1221 120),Z2435,Z3958⟩,⟨Z493,Z1509,(R u120 Z2794 120),(R Z4040 u27 27)⟩,⟨(R u71 Z751 71),(R u100 Z1858 100),Z3318,(R Z4152 u63 63)⟩,⟨Z980,Z2164,Z3713,Z980⟩⟩,⟨⟨(R u100 Z185 100),Z1288,(R (R Z2563 u49 49) u58 58),(R (R Z3979 u14 14) u63 63)⟩,⟨(R Z571 u28 28),Z1550,(R u121 Z2931 121),Z4063⟩,⟨Z801,(R u101 Z1892 101),Z3373,Z801⟩,⟨Z1032,Z2250,Z3866,Z1032⟩⟩,⟨⟨(R u7 Z316 7),Z1388,(R u60 Z2662 60),(R Z3998 u63 63)⟩,⟨Z632,Z1597,(R u121 Z2982 121),Z4092⟩,⟨Z873,(R u101 Z1939 101),Z3506,Z873⟩,⟨Z1112,(R u101 Z2317 101),Z3903,Z1112⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1182,Z2378,Z3940⟩,⟨(R u71 Z369 71),Z1489,Z2770,Z4023⟩,⟨(R u7 Z719 7),(R u100 Z1752 100),Z3209,Z4134⟩,⟨Z913,(R u121 Z2102 121),Z3615,Z913⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1226 120),(R u121 Z2516 121),(R Z3962 u14 14)⟩,⟨Z523,Z1518,Z2799,(R Z4044 u27 27)⟩,⟨Z775,(R u100 Z1866 100),Z3323,(R Z4160 u51 51)⟩,⟨(R Z992 u28 28),(R Z2168 u74 74),Z3759,(R Z992 u28 28)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1325,Z2589,Z3983⟩,⟨Z591,(R (R Z1579 u27 27) u63 63),(R u121 Z2939 121),Z4070⟩,⟨Z811,(R u101 Z1901 101),Z3385,Z811⟩,⟨Z1058,Z2256,Z3875,Z1058⟩⟩,⟨⟨(R u71 Z321 71),(R Z1392 u123 123),(R u120 (R u100 Z2679 100) 120),Z4002⟩,⟨Z680,Z1606,(R u121 Z3136 121),(R Z4101 u63 63)⟩,⟨Z882,(R u37 (R u7 Z1962 7) 37),Z3534,Z882⟩,⟨Z1123,Z2335,Z3908,Z1123⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1196,(R (R Z2408 u43 43) u63 63),Z3945⟩,⟨(R Z436 u74 74),Z1497,(R u120 Z2781 120),Z4027⟩,⟨(R u71 Z736 71),Z1756,(R u128 (R u120 Z3292 120) 128),(R Z4140 u43 43)⟩,⟨Z947,Z2128,Z3635,Z947⟩⟩,⟨⟨(R Z164 u36 36),(R u121 Z1268 121),(R u121 Z2529 121),(R Z3969 u14 14)⟩,⟨Z535,Z1534,(R u120 Z2837 120),Z4050⟩,⟨Z787,(R u100 Z1870 100),Z3328,Z787⟩,⟨Z1018,(R Z2220 u123 123),Z3780,Z1018⟩⟩,⟨⟨Z288,(R Z1338 u74 74),Z2593,Z3988⟩,⟨(R Z596 u74 74),Z1584,(R u121 Z2943 121),(R Z4074 u51 51)⟩,⟨(R u65 Z843 65),(R u37 Z1912 37),Z3427,(R u65 Z843 65)⟩,⟨Z1089,(R u100 Z2267 100),Z3879,Z1089⟩⟩,⟨⟨(R u71 Z330 71),Z1423,(R u120 Z2686 120),Z4007⟩,⟨Z687,(R (R Z1632 u28 28) u64 64),(R u121 Z3143 121),(R Z4117 u43 43)⟩,⟨Z897,(R u101 (R u71 Z1997 71) 101),Z3563,Z897⟩,⟨Z1128,Z2361,Z3921,Z1128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
