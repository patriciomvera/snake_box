import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2480901 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1433767) (lf 14832803997) (lf 3473749)) (node (lf 46730922074117) (lf 101716906541208) (lf 7047274597) (lf 126457259802696)) (node (lf 981871590655615122) (lf 179227241136199) (lf 974931) (lf 981871590655615122)) (node (lf 125905692598437) (lf 134705007206549) (lf 1126035162746568894) (lf 125905692598437))) (node (node (lf 13221666949) (lf 3557187619) (lf 14832836817) (lf 3539301)) (node (lf 99516071190661) (lf 4094124085) (lf 15638241481) (lf 99516071190661)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 2023635) (lf 12819112095)) (node (lf 30239724216359) (lf 9076798002144061571270) (lf 3244303) (lf 30239724216359))) (node (node (lf 918828891648401540) (lf 1387137825643986964) (lf 15504007331) (lf 3449251)) (node (lf 100615582834835) (lf 34638576148511) (lf 7315742821) (lf 100615582834835)) (node (lf 10805813393) (lf 184723389906960) (lf 7986798679) (lf 10805813393)) (node (lf 1035927981531652258) (lf 5973286937) (lf 3309867) (lf 1035927981531652258))) (node (node (lf 14027071633) (lf 11437512780695877238806) (lf 9003074085041038983332) (lf 109962437656616)) (node (lf 101715631349911) (lf 11953868503918762827780) (lf 201218077835310) (lf 101715631349911)) (node (lf 29140078370853) (lf 14698569875) (lf 2056427) (lf 29140078370853)) (node (lf 129204227498147) (lf 14967070875) (lf 3547567) (lf 129204227498147)))) (node (node (node (lf 10872832132) (lf 12819226795) (lf 1826911) (lf 3473751)) (node (lf 46732801122309) (lf 94905178115550791936065562) (lf 7047274537) (lf 46732801122309)) (node (lf 103914386186389) (lf 15436792007) (lf 1007667) (lf 103914386186389)) (node (lf 99517413499013) (lf 9003002018649834406036) (lf 3252619) (lf 99517413499013))) (node (node (lf 22541666230281) (lf 12282405043) (lf 122060287901856) (lf 3539303)) (node (lf 117108525670533) (lf 4094074925) (lf 1049465172316979368) (lf 117108525670533)) (node (lf 14966579355) (lf 1925339) (lf 2056371) (lf 14966579355)) (node (lf 56628540203047) (lf 9076798002144061472918) (lf 3178773) (lf 56628540203047))) (node (node (lf 1433759) (lf 103915996881045) (lf 13134568226422340206660) (lf 3187075)) (node (lf 118209782161559) (lf 12819325103) (lf 7315693613) (lf 118209782161559)) (node (lf 11208532131) (lf 1712329) (lf 2023639) (lf 11208532131)) (node (lf 1333122667058085896) (lf 14564384969) (lf 3473717) (lf 1333122667058085896))) (node (node (lf 10403111059) (lf 7010591510958326464662) (lf 56631493189671) (lf 1409068)) (node (lf 7969822190145161576596) (lf 125908377215173) (lf 16040911023) (lf 7969822190145161576596)) (node (lf 55528894308389) (lf 46734814781461) (lf 16846119099) (lf 55528894308389)) (node (lf 1053937981860438178) (lf 1810525) (lf 3227975) (lf 1053937981860438178)))) (node (node (node (lf 2483200005) (lf 1433769) (lf 14967070879) (lf 3244383)) (node (lf 99516071190675) (lf 9224227824150620029098) (lf 57731139051561) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 99135754527523827993837576) (lf 13651140118577370775602) (lf 8117288054694580748428)) (node (lf 6641602578041397330052) (lf 1761367) (lf 3350935) (lf 6641602578041397330052))) (node (node (lf 92919001391241) (lf 12550856883) (lf 7181475939) (lf 3482023)) (node (lf 7822230220957683957892) (lf 103916399665309) (lf 7449960547) (lf 7822230220957683957892)) (node (lf 1318945) (lf 14027432133) (lf 9224480056518695862450) (lf 1318945)) (node (lf 127005338443943) (lf 5973401685) (lf 3522841) (lf 127005338443943))) (node (node (lf 5436088337) (lf 9002839869819446395028) (lf 13134568226422339960868) (lf 3441021)) (node (lf 963870386419851410) (lf 860289795624386718) (lf 15906726061) (lf 963870386419851410)) (node (lf 11476983971) (lf 5839167571) (lf 16577650871) (lf 11476983971)) (node (lf 101716168335497) (lf 119311307448473) (lf 3408183) (lf 101716168335497))) (node (node (lf 15944596496403) (lf 9076653869361651826838) (lf 108203214782563847118569510) (lf 1523770)) (node (lf 1269787) (lf 117111747289221) (lf 16040960209) (lf 1269787)) (node (lf 55528357404677) (lf 12544200349672429617172) (lf 7315628093) (lf 55528357404677)) (node (lf 59926403964965) (lf 6241820749) (lf 3490121) (lf 59926403964965)))) (node (node (node (lf 11074084997) (lf 95669055717520) (lf 14967038111) (lf 3391845)) (node (lf 117110136283283) (lf 9224227823600260169882) (lf 128108608659625) (lf 117110136283283)) (node (lf 2214846487) (lf 8560262142083443769540) (lf 2007251) (lf 2214846487)) (node (lf 8412526040113757855876) (lf 103367511432038939215151126) (lf 3514795) (lf 8412526040113757855876))) (node (node (lf 900812294115631236) (lf 12550824083) (lf 15504023779) (lf 3252619)) (node (lf 30238650343447) (lf 103916332482716) (lf 16846266603) (lf 30238650343447)) (node (lf 10805829789) (lf 13758931085) (lf 2023543) (lf 10805829789)) (node (lf 127005875364007) (lf 5973401625) (lf 3375401) (lf 127005875364007))) (node (node (lf 10805715081) (lf 30239992635415) (lf 9003074085041039229092) (lf 126454038577176)) (node (lf 10330573015638421454856) (lf 55531042054213) (lf 15906480301) (lf 10330573015638421454856)) (node (lf 29139809902627) (lf 14698586323) (lf 1007723) (lf 29139809902627)) (node (lf 10994736874783114616866) (lf 14967087323) (lf 3359035) (lf 10994736874783114616866))) (node (node (lf 46732801122323) (lf 101717107875993) (lf 9076843046387410583718) (lf 1867876)) (node (lf 102814874558611) (lf 1026937276964839556) (lf 1941713) (lf 102814874558611)) (node (lf 99517413499043) (lf 134704738771141) (lf 137455464202430) (lf 99517413499043)) (node (lf 4228243499) (lf 14832853205) (lf 3244369) (lf 4228243499))))) (node (node (node (node (lf 1204357) (lf 1564847) (lf 14832738461) (lf 3490133)) (node (lf 46732801155093) (lf 1531963) (lf 57731273498697) (lf 125358553464916)) (node (lf 981886983952621714) (lf 127008023060679) (lf 974899) (lf 981886983952621714)) (node (lf 99517145063557) (lf 134704470204565) (lf 3162371) (lf 99517145063557))) (node (node (lf 13221798021) (lf 3557187603) (lf 122060556402896) (lf 3359079)) (node (lf 117108257235077) (lf 4094124077) (lf 15638241449) (lf 117108257235077)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 2023603) (lf 14966595743)) (node (lf 56628003282983) (lf 8191327264458147414166) (lf 3260687) (lf 56628003282983))) (node (node (lf 148437157003280) (lf 11363464594523139899412) (lf 15772442787) (lf 3473785)) (node (lf 118207768879251) (lf 1432179320012783646) (lf 59930565189677) (lf 118207768879251)) (node (lf 10805780625) (lf 14027432137) (lf 7986798647) (lf 10805780625)) (node (lf 1384489) (lf 14564384981) (lf 3375413) (lf 1384489))) (node (node (lf 1543675923) (lf 11437512784544503480342) (lf 1892455) (lf 117659019165736)) (node (lf 88520954912905) (lf 11953940561512800755716) (lf 16040943847) (lf 88520954912905)) (node (lf 24741763391493) (lf 981902380739747986) (lf 2056411) (lf 24741763391493)) (node (lf 129205167038635) (lf 14698569883) (lf 3178821) (lf 129205167038635)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 192420910940190) (lf 3490135)) (node (lf 83417800140907063963435012) (lf 138001394393243) (lf 57731273269289) (lf 83417800140907063963435012)) (node (lf 103914654638229) (lf 1646665) (lf 811091) (lf 103914654638229)) (node (lf 125906229502117) (lf 9002984002601856041108) (lf 3260675) (lf 125906229502117))) (node (node (lf 40133852274697) (lf 12550840499) (lf 120960776274080) (lf 3260783)) (node (lf 117110136348821) (lf 4094074909) (lf 1925227) (lf 117110136348821)) (node (lf 12819095703) (lf 15705260236) (lf 1859795) (lf 12819095703)) (node (lf 96218610196643) (lf 9076798001593970114710) (lf 3277077) (lf 96218610196643))) (node (node (lf 11678236816) (lf 6936804533563976614036) (lf 13134568226422340206628) (lf 3219847)) (node (lf 118209782210711) (lf 12819325087) (lf 59930162339885) (lf 118209782210711)) (node (lf 11476967587) (lf 14027399313) (lf 2023607) (lf 11476967587)) (node (lf 1333122667058069512) (lf 14564384921) (lf 3506485) (lf 1333122667058069512))) (node (node (lf 14161240211) (lf 9076653869361651925158) (lf 108203214782563847118798918) (lf 1474612)) (node (lf 7969822186296669536392) (lf 117111478853765) (lf 1958063) (lf 7969822186296669536392)) (node (lf 55528088969221) (lf 12544200349672429731908) (lf 1007725) (lf 55528088969221)) (node (lf 1053944579064430763) (lf 6241869909) (lf 3342663) (lf 1053944579064430763)))) (node (node (node (lf 4630683653) (lf 1417385) (lf 1827031) (lf 3318163)) (node (lf 117108257235091) (lf 9224227824150620029082) (lf 7047028777) (lf 117108257235091)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 2023669) (lf 8117414157133615939732)) (node (lf 8412526040113757855906) (lf 48934106587159) (lf 3416479) (lf 8412526040113757855906))) (node (node (lf 110511187435657) (lf 12282388643) (lf 6778806307) (lf 3359091)) (node (lf 1237015) (lf 103916399599773) (lf 7181459499) (lf 1237015)) (node (lf 18144022470681) (lf 14832771277) (lf 16443547861) (lf 18144022470681)) (node (lf 127005875314855) (lf 48934106603545) (lf 3522845) (lf 127005875314855))) (node (node (lf 9731940489) (lf 9002857884217955877012) (lf 128108474425509) (lf 3473789)) (node (lf 1253401) (lf 1613893) (lf 130307900350637) (lf 1253401)) (node (lf 8338730055520019054755) (lf 6107603027) (lf 974937) (lf 8338730055520019054755)) (node (lf 11342749833) (lf 14564270233) (lf 3473719) (lf 11342749833))) (node (node (lf 29138736029715) (lf 9076653868811560468630) (lf 9076870068535266394310) (lf 1638472)) (node (lf 32437673631771) (lf 125908377182341) (lf 1958125) (lf 32437673631771)) (node (lf 95119098552483) (lf 119311307530437) (lf 1711434935858593852) (lf 95119098552483)) (node (lf 12684992677) (lf 51132995575837) (lf 3195211) (lf 12684992677)))) (node (node (node (lf 13221568645) (lf 1466419) (lf 14967087321) (lf 3424613)) (node (lf 86321931657349) (lf 1548349) (lf 15638257865) (lf 86321931657349)) (node (lf 6375596055) (lf 7969930299079227113608) (lf 2007219) (lf 6375596055)) (node (lf 1368103) (lf 103367511405016791359471638) (lf 3547567) (lf 1368103))) (node (node (lf 95118293082253) (lf 1482805) (lf 15772459235) (lf 3375481)) (node (lf 47832447000599) (lf 103915929829532) (lf 16040943787) (lf 47832447000599)) (node (lf 10805829785) (lf 15906611405) (lf 974951) (lf 10805829785)) (node (lf 819750800968704162) (lf 5973385289) (lf 3408169) (lf 819750800968704162))) (node (node (lf 1187977) (lf 11437260579116744491030) (lf 8707908163813707907236) (lf 1277980)) (node (lf 10330573015638421438472) (lf 46734143692805) (lf 130307497500845) (lf 10330573015638421438472)) (node (lf 55528088969251) (lf 14295916691) (lf 1007707) (lf 55528088969251)) (node (lf 96218878664867) (lf 14832853203) (lf 3391803) (lf 96218878664867))) (node (node (lf 15944596496389) (lf 101716973658265) (lf 9076870068535266164902) (lf 1884262)) (node (lf 120409073885339) (lf 1630279) (lf 1908945) (lf 120409073885339)) (node (lf 125905692565667) (lf 134704738771093) (lf 137455464071358) (lf 125905692565667)) (node (lf 7449468967) (lf 14832853149) (lf 3375445) (lf 7449468967))))) (node (node (node (node (lf 1335429) (lf 1958063) (lf 121510330736797) (lf 3359063)) (node (lf 46731190509573) (lf 94905178124558541550665770) (lf 57731273498665) (lf 126458199326806)) (node (lf 1286173) (lf 14362935495) (lf 1007715) (lf 1286173)) (node (lf 125906229469349) (lf 9003002018649834406084) (lf 3195139) (lf 125906229469349))) (node (node (lf 1122313) (lf 3959873587) (lf 122060556402848) (lf 3408231)) (node (lf 117110136316053) (lf 4094124061) (lf 128108474212521) (lf 117110136316053)) (node (lf 10671579287) (lf 181426532859980) (lf 2056419) (lf 10671579287)) (node (lf 56628540153895) (lf 9076798002144061571222) (lf 3293455) (lf 56628540153895))) (node (node (lf 1302673) (lf 1387141674136010772) (lf 1876069) (lf 3506553)) (node (lf 100615985504407) (lf 105015911309471) (lf 7315742765) (lf 100615985504407)) (node (lf 725166411895472272) (lf 1712333) (lf 7986667575) (lf 725166411895472272)) (node (lf 1333122667058085924) (lf 119311441764553) (lf 3391797) (lf 1333122667058085924))) (node (node (lf 1812111379) (lf 105015777091751) (lf 57731273482311) (lf 125355600674856)) (node (lf 6789122479188201341064) (lf 117111747322053) (lf 1958123) (lf 6789122479188201341064)) (node (lf 55528357437477) (lf 1744981) (lf 2056379) (lf 55528357437477)) (node (lf 129204361715875) (lf 16846119067) (lf 3342661) (lf 129204361715875)))) (node (node (node (lf 1409359877) (lf 16040583343) (lf 14967070935) (lf 3539287)) (node (lf 83418980732527781374738436) (lf 138001528610971) (lf 7047258185) (lf 83418980732527781374738436)) (node (lf 121508719730837) (lf 40136939708425) (lf 811059) (lf 121508719730837)) (node (lf 125905692565637) (lf 9003002017000365523092) (lf 3293443) (lf 125905692565637))) (node (node (lf 40134926082057) (lf 12148170915) (lf 1859683) (lf 3285391)) (node (lf 117110136283269) (lf 4094009373) (lf 7449976939) (lf 117110136283269)) (node (lf 14966579351) (lf 6241755205) (lf 1859763) (lf 14966579351)) (node (lf 100616656707747) (lf 1777753) (lf 3211543) (lf 100616656707747))) (node (node (lf 1187857) (lf 9002857885867424759972) (lf 13134550210374361710628) (lf 3391869)) (node (lf 819742003801809042) (lf 12819292335) (lf 7315497005) (lf 819742003801809042)) (node (lf 12013838499) (lf 1712273) (lf 16577781975) (lf 12013838499)) (node (lf 12416524455) (lf 14564368585) (lf 3522869) (lf 12416524455))) (node (node (lf 7748434236364146507923) (lf 9076653869361651925142) (lf 108203214782563847118798886) (lf 1490998)) (node (lf 7969822190145161576584) (lf 125907571875973) (lf 16040943791) (lf 7969822190145161576584)) (node (lf 29140078338053) (lf 12544200349672429731860) (lf 893021) (lf 29140078338053)) (node (lf 1053944579064422562) (lf 51133398294557) (lf 3408201) (lf 1053944579064422562)))) (node (node (node (lf 4630814725) (lf 1417361) (lf 14967038111) (lf 3514795)) (node (lf 99516339626131) (lf 9224227824150619963546) (lf 15638257893) (lf 99516339626131)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 2056437) (lf 8117414157133615939724)) (node (lf 8412526037914533249156) (lf 48934106488855) (lf 3449251) (lf 8412526037914533249156))) (node (node (lf 110512261243017) (lf 12282388627) (lf 7181492323) (lf 3391859)) (node (lf 30238247673875) (lf 103915996946589) (lf 16040960235) (lf 30238247673875)) (node (lf 18143888220177) (lf 14832738501) (lf 16443547829) (lf 18143888220177)) (node (lf 100617059360931) (lf 5973401673) (lf 3178785) (lf 100617059360931))) (node (node (lf 1187981) (lf 9002857885867424645268) (lf 130307497681093) (lf 3383707)) (node (lf 10330573015638421454868) (lf 46734412161093) (lf 15906676941) (lf 10330573015638421454868)) (node (lf 1351717) (lf 5704933395) (lf 206716105719896) (lf 1351717)) (node (lf 8560118005452542083208) (lf 977398781112287384) (lf 3506487) (lf 8560118005452542083208))) (node (node (lf 46730922074131) (lf 101717107974313) (lf 9076870068535266394278) (lf 1736788)) (node (lf 87421711769747) (lf 954875284611965060) (lf 1958121) (lf 87421711769747)) (node (lf 99517145063587) (lf 121510330785989) (lf 16040845503) (lf 99517145063587)) (node (lf 8707709974640019669132) (lf 6241820701) (lf 3244363) (lf 8707709974640019669132)))) (node (node (node (lf 13221601413) (lf 3691421747) (lf 14967087313) (lf 3457381)) (node (lf 99516339658901) (lf 33539064504365) (lf 15638257833) (lf 99516339658901)) (node (lf 6375858207) (lf 8560226109437932765320) (lf 2056439) (lf 6375858207)) (node (lf 30239321546787) (lf 103367511432038939215052822) (lf 3162383) (lf 30239321546787))) (node (node (lf 95118293049477) (lf 1387141674136125476) (lf 15369789603) (lf 3408249)) (node (lf 10256632915856673923090) (lf 1564735) (lf 9224444023324234498218) (lf 10256632915856673923090)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 974935) (lf 88521223381137)) (node (lf 1035923583082487970) (lf 48933972287513) (lf 3457321) (lf 1035923583082487970))) (node (node (lf 14026940553) (lf 11437512784544503578662) (lf 9003056068993060733092) (lf 100066832859176)) (node (lf 88520954929301) (lf 55530236715013) (lf 1067481769849749676) (lf 88520954929301)) (node (lf 29140078338083) (lf 14698602707) (lf 1007675) (lf 29140078338083)) (node (lf 102816082665643) (lf 16846135515) (lf 3211583) (lf 102816082665643))) (node (node (lf 29139004497941) (lf 101717040857256) (lf 9076870067985174806694) (lf 116561655005256)) (node (lf 120407194820755) (lf 56630687899719) (lf 130857723298000) (lf 120407194820755)) (node (lf 125906229436579) (lf 134705007206597) (lf 137454927200446) (lf 125906229436579)) (node (lf 7449600047) (lf 121510733455517) (lf 3391829) (lf 7449600047))))) (node (node (node (node (lf 1335443) (lf 11745452199) (lf 995415378645057692) (lf 3408215)) (node (lf 46732801187861) (lf 94905178124558541550665754) (lf 7047274569) (lf 46732801187861)) (node (lf 85837127663781805736280084) (lf 15436677319) (lf 1007699) (lf 85837127663781805736280084)) (node (lf 125905424130181) (lf 8117540287063797563540) (lf 3227907) (lf 125905424130181))) (node (node (lf 22541666164741) (lf 3691405331) (lf 122060556337312) (lf 3457383)) (node (lf 99516339626117) (lf 33538661785629) (lf 15638012073) (lf 99516339626117)) (node (lf 12819095707) (lf 1794253) (lf 2056403) (lf 12819095707)) (node (lf 56628540137507) (lf 9076770979996205891734) (lf 3326223) (lf 56628540137507))) (node (node (lf 1433745) (lf 99517816152213) (lf 59930430971973) (lf 3539321)) (node (lf 118208171548823) (lf 12819325111) (lf 7315693645) (lf 118208171548823)) (node (lf 1335331) (lf 14027432081) (lf 2023655) (lf 1335331)) (node (lf 10920940888539839889416) (lf 119311441764505) (lf 3424565) (lf 10920940888539839889416))) (node (node (lf 10134659219) (lf 105015642742935) (lf 61029808365639) (lf 126455112319016)) (node (lf 7969714099905612644488) (lf 125907840344261) (lf 1958119) (lf 7969714099905612644488)) (node (lf 29139809902597) (lf 51132995624981) (lf 16846250171) (lf 29139809902597)) (node (lf 837765199746654370) (lf 9224371956933029675162) (lf 3211591) (lf 837765199746654370)))) (node (node (node (lf 2483101701) (lf 1433773) (lf 1827035) (lf 3211615)) (node (lf 86321931657363) (lf 7010609527555859234970) (lf 7047258153) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 99135754527527676485877828) (lf 679987) (lf 6936696433977169445004)) (node (lf 125906229436549) (lf 9003002018649834291348) (lf 3326211) (lf 125906229436549))) (node (node (lf 92919001325701) (lf 12148170899) (lf 6913040483) (lf 3309935)) (node (lf 6641530511650192507012) (lf 103916399665325) (lf 7315742763) (lf 6641530511650192507012)) (node (lf 14966841503) (lf 7315497029) (lf 1728691) (lf 14966841503)) (node (lf 100617059377319) (lf 48934106603593) (lf 3408153) (lf 100617059377319))) (node (node (lf 5435957257) (lf 9002857885867424759956) (lf 13134568224772871192612) (lf 3416479)) (node (lf 963857191877664914) (lf 12819292319) (lf 15906726117) (lf 963857191877664914)) (node (lf 15235063971) (lf 1728595) (lf 16577781943) (lf 15235063971)) (node (lf 11342766217) (lf 14564368537) (lf 3359031) (lf 11342766217))) (node (node (lf 1220629) (lf 9076626847213796245654) (lf 108203214755541699262988326) (lf 126456051843126)) (node (lf 7969822190145161560200) (lf 125908377247941) (lf 16040960233) (lf 7969822190145161560200)) (node (lf 55528894341157) (lf 12544182333624451366932) (lf 892989) (lf 55528894341157)) (node (lf 1417261) (lf 6241869853) (lf 3457353) (lf 1417261)))) (node (node (node (lf 10000343173) (lf 1384593) (lf 1826975) (lf 3375461)) (node (lf 117108525670547) (lf 9224218816401005428890) (lf 128108608659657) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 128107668906183) (lf 2007267) (lf 8117414157133615890572)) (node (lf 8412526040113556504708) (lf 103367511432038939215151174) (lf 3482023) (lf 8412526040113556504708))) (node (node (lf 756688309946753156) (lf 12550824099) (lf 6913024035) (lf 3539315)) (node (lf 47830433718291) (lf 103916332548268) (lf 15906726115) (lf 47830433718291)) (node (lf 1297054836638056464) (lf 15906480325) (lf 16443416757) (lf 1297054836638056464)) (node (lf 127005875298467) (lf 48934106505241) (lf 3244321) (lf 127005875298467))) (node (node (lf 14026940557) (lf 1499191) (lf 9003074085041039229124) (lf 1245208)) (node (lf 10330573011789929414664) (lf 55530505183301) (lf 15906676909) (lf 10330573011789929414664)) (node (lf 24741763391523) (lf 14430150867) (lf 2056315) (lf 24741763391523)) (node (lf 58827831877675) (lf 1794139) (lf 3522871) (lf 58827831877675))) (node (node (lf 46731190509587) (lf 101717107974297) (lf 8781695141208057757862) (lf 1753174)) (node (lf 102815008792731) (lf 1026932878649892996) (lf 1941737) (lf 102815008792731)) (node (lf 125905424130211) (lf 121510330785941) (lf 137455464202462) (lf 125905424130211)) (node (lf 1433647) (lf 6241755165) (lf 3342667) (lf 1433647)))) (node (node (node (lf 11074183301) (lf 3959857203) (lf 14967087265) (lf 3506533)) (node (lf 117108525703317) (lf 33539064504349) (lf 128108608430249) (lf 117108525703317)) (node (lf 10805829783) (lf 8560262138234951729288) (lf 2023651) (lf 10805829783)) (node (lf 56627600613411) (lf 119311441649815) (lf 3211535) (lf 56627600613411))) (node (node (lf 112711552966797) (lf 1387141674136125460) (lf 15772475619) (lf 3424633)) (node (lf 87421443301523) (lf 34638576148527) (lf 1941613) (lf 87421443301523)) (node (lf 10805813401) (lf 1712209) (lf 974903) (lf 10805813401)) (node (lf 1035927981531660455) (lf 5973385241) (lf 3522857) (lf 1035927981531660455))) (node (node (lf 1319057) (lf 11437512784544503578646) (lf 9003074083391570215076) (lf 1376296)) (node (lf 101715094462613) (lf 55531042021381) (lf 1957999) (lf 101715094462613)) (node (lf 55528357404707) (lf 14430134419) (lf 8255266875) (lf 55528357404707)) (node (lf 102815948431523) (lf 14832853147) (lf 3277119) (lf 102815948431523))) (node (node (lf 46731190542357) (lf 101717040758936) (lf 1908841) (lf 125357748158536)) (node (lf 120409073868947) (lf 179226167279687) (lf 974947) (lf 120409073868947)) (node (lf 99517413531813) (lf 121510330671253) (lf 135255903944894) (lf 99517413531813)) (node (lf 1433771) (lf 14832804045) (lf 3424597) (lf 1433771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa343c2e90709 0x1712344c5610ac6 0x1a3631e868b8c9e 0x163a347c64f0c79) (w 0x171a2c7c0010b22 0x18f42aa46918b2a 0x161c31c85f48d27 0x17f234ac001064a)) (q (w 0x87411f46978c9e 0xd761ae83aa8d33 0x161a34dc6310c39 0x167a2c3c0010b12) (w 0x402185850c96 0x1a7632a85ce8b13 0x14c2311c6550c45 0x1a7431d469f86c2))) (q (q (w 0x1a8e1a684268d43 0x8fa326c64f0c99 0x166430146a5843e 0x1a9e34886508b33) (w 0x1162354c1690479 0x8f2355c4d70316 0x1abe15486ad82de 0x169a358c1610479)) (q (w 0x16462f580430b22 0x150c236850d04c1 0x17ae31985108b4f 0x12a319c4890d01) (w 0xd6c1c446818286 0x16642e546b38126 0x171432785ae8d6b 0x1ae61ab83a08d6f)))) (q (q (q (w 0xcaa35dc59b0b99 0x1afe20186bd87f6 0xf9a360c1a508d9 0xd5c1d246c3824e) (w 0x1b1e11a80088d8b 0x18fa364c6230c75 0x166c2eb463f8c82 0x1b2e1ab83a68baf)) (q (w 0xdce295837308b9 0x9ac137812b019d 0x1b3e13d865e8d9b 0x2230dc6410c35) (w 0xd2421546d18126 0x10bc240844c8da7 0x1b5e13d866a8dab 0xdbc36cc6970c79))) (q (q (w 0x1b7610986688db7 0x93a36fc6d90aa9 0xe92370c22f0122 0x1b441c546e38a92) (w 0x1b46299852b087a 0x932372c3590711 0x193c30c46e7845a 0x1a3e34786188dd3)) (q (w 0x17222d9c59b0b65 0x48402546eb8b2e 0x9c2377c2030ddb 0x18c430042718a46) (w 0x87412e46f18c3a 0x1aec12046f38a7e 0x14cc174845c8deb 0x1be636a86788def))))) (q (q (q (q (w 0x22329c6310ca5 0x159414c46fb835a 0x1bfe2cb86428dfb 0x1c062a582cf04d9) (w 0x12a381c17904a5 0x6bc02547058412 0x1c261e9842a8e0f 0x14ac1c4470b8692)) (q (w 0xa5c09087048e1b 0x77c14b47058526 0x1b1e11986c68e1f 0x1c4620985490af5) (w 0x12a389c2a90cd1 0x1c5e16487158596 0xa4a38cc18504a1 0x17cc192471b855e))) (q (q (w 0x1c7621e84588be7 0xe9238fc2e908ad 0x19042ff4721869e 0x143c1b745ff8ca2) (w 0x1c8e04183bd047e 0x13e188804f061d 0x1122392c3510731 0x1612256c4ad0962)) (q (w 0x10bc22544b18c96 0x1ca6102804a8e4f 0x10ec22b472b80be 0x844025472d899e) (w 0x138c21f84728e5f 0x1cce20985768e63 0x15dc39ac4130609 0x139c2a3868908e6)))) (q (q (q (w 0x61c179845c8e6f 0x125c22e47398a66 0xe1239dc43905d2 0x19242d4473d85de) (w 0x236000808d0b06 0x16a6091805f0095 0x168e2d1862d0bbd 0x6622efc2a90479)) (q (w 0x18120c9c193000a 0x20c12241998caa 0x1d06346823c8e7f 0x1d0e24281a50389) (w 0x92e125851b04a9 0x9562a181a504b9 0x1a023a2c0c904dd 0x87c358413b8276))) (q (q (w 0x14142254681853a 0x194430e87478ae6 0x171c2e485950b2e 0x1d2609281028b2b) (w 0xafe0d082bf04b9 0x15523a5c1630395 0x14ec1dd874d890e 0x1d46041836e8e9f)) (q (w 0xef43a9c02d01b5 0x1d5e064826c8eab 0x1d66226850b06dd 0x11223a4c0690e91) (w 0x18643ac475b885e 0x17d419246198bfa 0x1134378836e8beb 0x18f42aa84ff0a02)))))) (q (q (q (q (q (w 0x11622c9c6190b26 0x62c1294619892a 0x155436c836c8ebb 0x9aa36cc53d06a2) (w 0x165c2de475f8366 0x1bfe37f85bc8b2f 0x1552081c1290205 0x10bc23541298e82)) (q (w 0x167e2cf80428e83 0x18722cdc59b0b61 0xbf423745b18ca6 0x2ec2a2825e8ca7) (w 0x1b360d686cc8ec3 0xdb23b1c19b0391 0x16f22ffc5730bfe 0x143c1b645bd8dd6))) (q (q (w 0x1d6a3b2c2410dd7 0xa84352475b85b2 0x2e405a85888d4b 0x1da610e85de8ecf) (w 0x1a523b5c50706d9 0x112a21ac435086e 0x142428685730b62 0x1db628e826a8b63)) (q (w 0xe1e1c38519071d 0x1bb21c7c08301b5 0x1bb6137826d0416 0x8fa3b7c21d04c1) (w 0x94a3b8c0db0d6e 0xc923b9c22b055e 0x1ad41b643258bee 0x38c01b45f7847e)))) (q (q (q (w 0x14c2071c059002e 0x11ca3bac5470882 0xe5a3bbc54709ce 0x2ec06b477985f6) (w 0x19242c180008ef7 0x139c24d84748b07 0x1dfe28985170efb 0x1e0610f82a10485)) (q (w 0x145c0d884e908e9 0xb4c19144e98a26 0xe3c1b880250f07 0x193c30a85af0c06) (w 0xe3e04185c50b96 0x15942a582c70af5 0x8743c2c6710cda 0x18542e5823f0d4a))) (q (q (w 0x19dc1a8836d0c06 0xefc1f483c90836 0x4c41c747878106 0x11fc1a487870852) (w 0x1714327863d0aaa 0xd4433b85010826 0x172c30a860306da 0xe3e1df83e90106)) (q (w 0x139c39b834509f9 0x19cc243867b0872 0x12fc2648679071e 0x141c2aa857308fe) (w 0x1944301836d0a02 0x193c32086150c7a 0x20c2e285c70b96 0x1e1e1f482a9077e))))) (q (q (q (q (w 0x105c27582170095 0x152c163857b0af2 0x19c4336865f0aca 0x914352821d02c2) (w 0xaa40418787047e 0x1dde21c87768f0f 0xc1c34484e70aed 0xd241a284210742)) (q (w 0x128422b44218a92 0x1e2e1a8839a8f13 0x1186230851708b5 0x116420e85130aed) (w 0x128c267843b09fa 0x1da435781550cf2 0xcac2728689043a 0x19ea357c40307f6))) (q (q (w 0xd243398737090e 0x1394267843b09fa 0x1e0c227473788fe 0x14141a4803507a6) (w 0x132424685730ce6 0x11fc39b867902de 0x104c21445058552 0x19cc33b83490e6f)) (q (w 0x15541d683bb0762 0x18f4328861d0a0a 0x172432786410c62 0xcac35785c50b8e) (w 0xfa420183fb027e 0x141629f87870cae 0x19dc09d83cb0e6d 0x18761b683510422)))) (q (q (q (w 0x844357c13b0851 0xeb41d886770826 0xd4433b461d8c3a 0xeec1ed836d0842) (w 0xd1420e8673080e 0x1854301861d0692 0x196c043823f0b96 0x195c336821d0a0a)) (q (w 0x1e1c15483e906ca 0x15fc28e857c8843 0x10a420b804a8a0b 0x15f60cc863a8a3b) (w 0xe940a1852f0dd9 0xd420980c901da 0xeec1d886730cee 0x15fe13c854b075a))) (q (q (w 0x12c34482cd0af5 0x1024214834d068a 0x17ec32a86050732 0x31433b835106da) (w 0x3b403780b30192 0x12a2fdc54b01de 0x1bea302c2cd059e 0x1814136826b0182)) (q (w 0x152c018802f0d8e 0x314136461d84f2 0x15ec27585290096 0x1bee2a586050a0a) (w 0xfa42fd841b042e 0x1bea2fdc61d04f2 0x9e42fd841f0286 0x14bc137457f8afe))))))) (q (q (q (q (q (q (w 0x104c06481b3074a 0x14ec33b867b0796 0x9e42a5857f0a7a 0x10863c384210cae) (w 0x19ca2bfc7870cad 0x1254250867b0e9e 0x132433c84570bf7 0x190431e86510ae6)) (q (w 0x1a042e285c70c9e 0x1a2433883350676 0x149428a85570aca 0x108432f82a907d2) (w 0x196c04386d88aaf 0xcac33d84030912 0xec41f484e509ce 0x104c1ec86770c3b))) (q (q (w 0x152c37dc57b0af2 0x1cde21085570cbe 0x13f43b4c4e70cf5 0x1e3623f84890f07) (w 0x19ec1d6853b0251 0x15d62ba84e70852 0x1e342ba85fb09f9 0x12fc2648679069a)) (q (w 0x190431e86510ae6 0x1a042e285c70c9e 0x4ec338821f0aba 0x1cdc16682c70c0a) (w 0x197c0b082a907d2 0x4ea2bac4210afe 0x15ec2148577041a 0x19dc1a485490826)))) (q (q (q (w 0xeb41dd83b10ce6 0x133c1ec832a8aff 0x139c3c685770676 0x19cc33d83490a8e) (w 0x123c24984890cf2 0x14fc10e857f0252 0x197c336855702c2 0x10843c382a90cae)) (q (w 0x18cc33044218aea 0x124c24386668aaf 0x87435845578aae 0x5bc0b086648aeb) (w 0x17ee06080e48aff 0x9b413580c50e0d 0x19961a8836c8c67 0x116e0c0843908b5))) (q (q (w 0xe92333c4210db9 0xda422640c38186 0x16ec3a143698a16 0x5a412085c50c9e) (w 0x126c33c867b0e6f 0x1cda3c3c21d0942 0x16f40e24737843a 0x14723c7c2410b7b)) (q (w 0xe3c32b83d30276 0xfec32d82ab047e 0x55423083350656 0x69439b86790f1e) (w 0x83c27284e70cf6 0xd243c384fd042a 0xe3e10e84210cd2 0xaac32d84d10d79))))) (q (q (q (q (w 0x19e40b482410b2a 0xe3c25f833b09ae 0x874210866907d2 0xcc107851c8483) (w 0x4fc1e9834901de 0x21c041865b0cae 0x1084334824100de 0x135c1a4878c8483)) (q (w 0x9f4120848f0cf2 0x19a433686670cbe 0x15ca120c4210476 0xdb41b88507088e) (w 0x18f432886030aaa 0x172c32786410c2a 0x14fc11f85c50b8e 0xe3e1558087043a))) (q (q (w 0x952203c105080d 0x14a41474447843a 0x168c021428f852a 0x14841d442958586) (w 0x19242da43a38746 0x9521d4c0430b3a 0x151c32a867b0b9e 0x14142bb863b057a)) (q (w 0x12c24984170aaa 0x1b7410a820f0cbe 0x100c35f868909ca 0x197a28ec21d0a7e) (w 0x124c33d82d308b6 0x15543a7837108fe 0x193c30a863d0c06 0x19e42e285cb09ae)))) (q (q (q (w 0xaac043838f047e 0x8741dd851d0cb6 0xfa433686730a7e 0x1d3a120c2410842) (w 0x12342aa438f8c7a 0x1084120866888b7 0x147626b84608483 0x19da2cec4e50af1)) (q (w 0xd407745a38796 0x85430282408b6b 0x171e06483a28b8b 0x1414214861d0b45) (w 0xf7434484170666 0x83c37d813b0096 0x1714333865f042a 0x19da2d1c2410a96))) (q (q (w 0x1414380861d0196 0x1bec20b852907ba 0x83c32f82810096 0x152c2d186dd042a) (w 0x904210823b0b8a 0x168e375823e8483 0x178432785cd0bfa 0x9b22e2c6470c7a)) (q (w 0x19a22e6c5510196 0x54a120c4210482 0xd8403641e183c2 0x159c148406d817e) (w 0x854107804a817f 0x108632a85ea86c3 0x104c1a483c90845 0x17ae24985548b9f)))))) (q (q (q (q (q (w 0x11d22fec50d0895 0x10f40a946038a4a 0x17e02f86ee8c3b 0x11422ecc6550bb1) (w 0xc42320c6430d36 0x1614000464985b2 0x8840b385868b0b 0x15942c046558446)) (q (w 0x12c42d646678a96 0x2ec1cc44b18002 0xc0c239439986a2 0x104c21245ad8a9a) (w 0x1afe217846c8d7b 0x199a375c5330e75 0x12742744667858e 0x1aae29a86aa89d3))) (q (q (w 0xe62377c4810e4d 0xec436c43998766 0x18ce13c86328db3 0x22c5c58b0001) (w 0x168402140018b1a 0x10e2d280428b1b 0x14422d0c6350a21 0x18c42f745118c6e)) (q (w 0x17be31886268b4b 0x182a2f8c6150be1 0x193c2ed460b8c2a 0x168632785a08bb7) (w 0x16122dfc5e10b7d 0x192c2f945858c96 0x17a631c85e88bc3 0x162a2f9c62d0c55)))) (q (q (q (w 0x184c000458b8c5a 0x10e30980428003 0xcaa1ccc5450731 0x8dc00441e383c6) (w 0x3fe07f80088c27 0x11de23b851f08f5 0x2407f8239052d 0x87412f447b8ad2)) (q (w 0x146c297838c8c2b 0x1454293838a8c4f 0x18b611b82968c57 0xf7e1ef856908f6) (w 0x161a23dc53308bd 0x1a1a318c2210446 0x8e430946358a66 0x8c416386fc8c27))) (q (q (w 0x14cc21d85308c6f 0xe942a683068c73 0x1a2c2e8464b8746 0x77c05f832a8c9f) (w 0x1a1e28b870c817f 0x2cc07381d101d1 0xe220e8c19b04c2 0x34237dc5150a4e)) (q (w 0xbd237ec12500d2 0x1c0622e8459066e 0x17562ea860b0735 0x182e0d0819d0ecd) (w 0x11cc386c52b0741 0x17040ec47278606 0x124432440018002 0x8b40bc824c83b3))))) (q (q (q (q (w 0x1926041823e8b83 0x11ba39bc14f0a61 0x150c0d28485085e 0x6f610581bc8e77) (w 0x112a3c3c0b301ad 0x1ba42f6478d82ca 0x1e46188844d0f1f 0x1e4e21784850895)) (q (w 0x11d23cac5ef0b91 0x112c0e2842d0336 0x1e2617387888f2f 0x4da3ccc1890495) (w 0xcb41b743a98752 0x8a413f432d86da 0x71a3cdc2530496 0x3c0e4479d805a))) (q (q (w 0x56c225400f838a 0x1e8610f86488f3f 0x97a392c53d0e49 0x181428242c18582) (w 0x117a351c4130d46 0x6740e247a3887a 0x9c3a547a582ae 0x36a3a5c7a50b0e)) (q (w 0x10cc3cf47a58056 0x1e9e1a9836a8f3f 0x1d623d4c2a10cd5 0x1ba434b82df02d6) (w 0x11040db84748eb3 0x1eb624d87ab8a9e 0x1ebe2fa84330b0d 0x1ec627285610aed)))) (q (q (q (w 0xb023d9c50b08dd 0xafa160c2250172 0x10c422442bf844a 0x46608c80d68f6b) (w 0x1e32171c5e505c5 0xd541b745e58862 0x1ee628c84568f6f 0x3ce0798133020d)) (q (w 0x1802083c3b30cc9 0x142c1b546658b4a 0x62c28e47bb8892 0x1ef6264878c8a3b) (w 0xb424581a50391 0x10b426f846a8f7f 0xb4c19f845709fa 0xbf42a083110626))) (q (q (w 0x14ac1c547c18916 0x104c35c47c38a2e 0x1f162a483cf0d73 0x14cc17487c308b9) (w 0x14dc05287728f8f 0x8a413b826e8f93 0x179626185e48f97 0x1f3603e829f047d)) (q (w 0x9e013807b01b5 0x18ae31583350df5 0xffc3e7c3450855 0xe2401082f68fa3) (w 0x1f562f785d28fa7 0x1f5e0d2825508e2 0xbfa3ecc3490645 0x11b423581a30b22)))))))) (q (q (q (q (q (q (q (w 0x1a2c34b87228347 0x1c8e10b872e8b23 0x7a6103815103d1 0xbfa397c3430679) (w 0x8fa3edc5850bce 0x14bc1c446b58d6a 0x8b413a86cc8fbb 0x1f8621085c28fbf)) (q (w 0x1bc622486f106d5 0x11aa354c21d0d51 0x8c17a47e385fa 0x1e4e0b487928fcb) (w 0x11aa3f3c62308d5 0xd5c1c247e98a16 0x1fb61a883968fd7 0x115a3f7c0a50711))) (q (q (w 0x19c06647e58fca 0x3361d383a1025a 0xc5205ec0630179 0x7c0ea43a78cca) (w 0x195411f4665802e 0x17f411e4655848a 0x18062f786008bfb 0x18943f8c69706d5)) (q (w 0x11243c7830e8fe7 0x2ec17e878a8f1f 0x56c34a47f58a86 0x143c1cd415b8982) (w 0x984286846e8983 0x183430485d70bde 0x1f5423745ef8a86 0xe6c287850b04c2)))) (q (q (q (w 0x2ec1db82fd0bde 0xb4c1c245ef8a86 0x183619882f48c13 0x6860d0819d0b11) (w 0x15ca2c4c60f0815 0x193434b836b0a0e 0x1fde37486928c1f 0x1bba3fcc6c908e1)) (q (w 0x1ff60b287fb8fee 0x1dda38fc5330e3d 0x10fc23a4777892a 0x10fc2d647ff89c6) (w 0x5a422845ad89c6 0x200e0b781289003 0x201611e850d0899 0x201e077811f01d5))) (q (q (w 0xb82225c68f0895 0x1552170c5830bc6 0x178e0e285838dfe 0x3242a883c70d95) (w 0x10c621887ae8d97 0x14fc10e82a71005 0x143422585548dff 0x142c224444b8a06)) (q (w 0xf3436947af86de 0x200e04386d88da7 0x202610e853f0251 0x1b9e29a817d0dcd) (w 0x202e104820b02a5 0x1c6a134c27104d1 0x1c0ca42718456 0xfd4083471b8006))))) (q (q (q (q (w 0x3a400b80ec820f 0x8cc0db826e901b 0x10fc271847c901f 0x33e09280ce9023) (w 0x22409c3b30ced 0x205e1c488158132 0x161a067c069019d 0x6cc137481982ba)) (q (w 0x1ece3d9839a9037 0xbda366c2330d99 0xcd61c58389066a 0x20760ba81830011) (w 0xd6c40e852f04a1 0xfd403f85fe903f 0x8417a482186a2 0x9bc095826a9047))) (q (q (w 0xb5c16e8694904b 0x120c217865285bb 0x1b3600386cc8ca7 0x221d3c3a706d5) (w 0xe141c4802100ce 0xeac18b83a480cf 0x147c2898458862f 0x188c3f4839a904f)) (q (w 0x122c2f747e98332 0x20ae1ff832a9053 0x694414482d87f2 0x18842df81c49053) (w 0x20c602c8038905f 0x942403c80701a1 0x20d605088338306 0x147e289851f0e01)))) (q (q (q (w 0x1d84288c5d70a21 0x16b624d85ac906f 0x1e22392c3b10e49 0x10e430c478989aa) (w 0x20e62a487328c33 0x1f323adc4830eb5 0xebc3fa47cd843e 0x2fe11b80be8feb)) (q (w 0x205a3efc0070fbd 0x14ac03348178a6e 0x1fa62a087e880cf 0x19a3ebc5430fad) (w 0x14ac3dc40678a2e 0x30e1af80c28f73 0x15743c086a70ae5 0x1a9e267845886bf))) (q (q (w 0x1d92316c5670c59 0x15842ce47658d2e 0x10e021862e8b3b 0x94a317c02901b1) (w 0x1bd4323478182fa 0xb641dd87ae8deb 0x20ee04087588f5f 0x3ec2b486130e1d)) (q (w 0x8ac127470f8566 0x136e26d832a907b 0x1d8241fc03b0e2d 0x134c26d4841843a) (w 0x18b4202832a89b7 0x1438782b3022a 0x49c1b0484383be 0x77c1598291052e)))))) (q (q (q (q (q (w 0x210c1468845846e 0x1b52421c83f00be 0x1a3412246d58d1e 0x212607b8360908f) (w 0x210c0ef828f851e 0x20fc05f48438566 0x1438782b3007e 0x1e425880bc807f)) (q (w 0x13fc12e40bd8112 0x2ec1cd40bf8a1a 0x1adc06a44b186a2 0x20fe12086748d6f) (w 0x96e131850304b5 0x77c19588490c59 0x98e15980050e1e 0x4520dfc201037d))) (q (q (w 0xfc422828d0806 0xa3c02f82630566 0x98201fc1df0566 0x98205ac227016a) (w 0x2cc1d5411580c6 0xb64320855484c7 0x7bc26e428d8776 0x18b60d2825a851f)) (q (w 0x190629a818b0ee5 0x93a387c5510ead 0x9123abc22904ee 0x9dc128484582c2) (w 0x5440dd48498452 0x212e1ad800882a3 0xc6a426c17d031e 0x14d43ae40e381c6)))) (q (q (q (w 0xe5e17e83968ebb 0xc423a8c2d90ea1 0xf1431a484f85f6 0xe14010838890a3) (w 0x113c169838690a7 0x2156155865a889f 0x2a442bc2f1070d 0x159411b877490b3)) (q (w 0x21461ab88508eeb 0x11d23a8c3bd0ea1 0x1064394485b89ce 0x1066302857b0af2) (w 0x13f2394c2eb070d 0x108a42ec4e70936 0xcac1a3885f87fe 0x14142b085630c0a))) (q (q (w 0x19ec1e184e71072 0x104c29f866d0a76 0x18121a3c53d0cee 0x149c211857b0696) (w 0x14e418183c90742 0x14fc336853b0cf6 0x90429e86770826 0x1dc2430c3470cea)) (q (w 0x1a8c33881310f52 0x19cc01684e70cce 0x19d4041824110c2 0x19dc3368413068e) (w 0x14ec11d85030cf6 0xd1e2a9853f0a7a 0x197a2a9c4e71071 0x101442c4347868e))))) (q (q (q (q (w 0x199e21e8530880b 0xcaa351c68f0899 0x123c33f42ef85de 0xb43c347718926) (w 0x2166177845c8f0f 0x126624c843910b5 0x1a1629d853d0d09 0x15943d4c7a90ce1)) (q (w 0x14f433b48618476 0x1ea611d87a890c7 0x218c3d482c70e21 0x14fc336486190c2) (w 0x11e2430c86110cb 0xf2424f83030e1a 0x180e3018838893f 0x1eac21f882d00cd))) (q (q (w 0x14e424e83c308ea 0x139c29e86770366 0x104c1e183570dc6 0x19e29e83470cee) (w 0x19e2301c49d0c05 0x166433987510932 0x192420985cb093e 0x14f403386750cee)) (q (w 0x140428185390366 0x180a033c861068e 0x19c432434789ce 0x19c29d867a80cf) (w 0x1266047800880cf 0x12a24fc05f1019 0x18e417740338066 0xd240a184288c07)))) (q (q (q (w 0xc1c1d285270832 0x3241e584130746 0x31c018804a8833 0x117231cc0e901de) (w 0x6c4025445d85ce 0xbcc0c6847a8363 0x1d46269847a8e1b 0x154a3d5c0670cad)) (q (w 0x104c06486e30a4e 0x14f43d586770cda 0xf2c32b47ab8a7e 0x1eae03387ab10c6) (w 0x1a1429f84190cdd 0x14ec29c80670cb2 0x2b400440678f56 0x60c19a44198132))) (q (q (w 0x203a0c1c53704a2 0x28400445398a9e 0x63c00446598122 0x1a5c2d1466f82fa) (w 0x6f43e545a38d16 0x1a163838268837b 0x1bb2170c32f05c1 0x16607580e900b2)) (q (w 0xc62197c5510192 0x1ef2383c2e90942 0xd8a3d5c42f090a 0x129418f436387c6) (w 0x223e5c03505d2 0x304075480f8146 0x5d400448618122 0x29429b8251106a))))))) (q (q (q (q (q (q (w 0xc442d28642906b 0x61442583348623 0x29429b825102ea 0x20d20bac035005e) (w 0x8a413c817510c2 0x1d3c16c86d482eb 0x14d433782528b4b 0xb7e16f844c8c87)) (q (w 0xbda24cc09b0931 0xbbc1c646d5803a 0xb7e0b582de90c3 0x1a7a35fc1a50d7d) (w 0x31c1d142398472 0xe8e0508798818f 0xa4414b81270201 0xa4420281e28203))) (q (q (w 0x149c1ac835b0012 0x49e42182b30a5e 0x213a202c093101d 0x1a7e0ea8479004a) (w 0x1d023ccc0790f6d 0x1f4c3f547418902 0x9440c281828f6f 0x29441a835b0307)) (q (w 0x203e29b881e8fa7 0x207e117809104a1 0x1ad603c86b50f31 0xe2a3ccc0a30da1) (w 0x20d617486eb109a 0x149c2b4856710c1 0x1d9634587649087 0x72a426c8250e45)))) (q (q (q (w 0xbd2427c02d0926 0x5f438e401d803a 0x1c762a7875e85eb 0xebe1a883af072d) (w 0x722393c54d0e4d 0x6243b9475f805a 0x218e10e864890c3 0x1e6a3a2c5510e89)) (q (w 0x32c02548658a6a 0x219e111823e8197 0x81c0a8407980f2 0x81e19c86d482a3) (w 0x185217ac53505e9 0x14cc1b9461580ce 0x194e2a0865286e7 0xd7a1d7c541075d))) (q (q (w 0x15241a3435f8542 0x1afe24286be868f 0x4a235ac2230d69 0x9ec3e9412980ce) (w 0x1f4e29988348dab 0x60a3fec4850ff9 0x151441b41838a6e 0x1afe2a186be906b)) (q (w 0x1ff236ac5370da9 0x123414647fd8a76 0x20de019831a851b 0x206a035c06b06c5) (w 0x1c721b1c2750a9e 0x131c224471d84ea 0x121c240867e9037 0x2840c782508cff))))) (q (q (q (q (w 0xd4017833490d3 0x10bc2888254866b 0x1aa432784468a23 0x8e01180088c9f) (w 0x21ae17980a3070d 0x1f1a394c0a30e51 0xba425286f70f32 0x1a9e21d86a68def)) (q (w 0x1e6642980970011 0x45a260c4c10ec1 0x1e641c448538152 0x1a740cc84c08f33) (w 0x15a417744c18176 0x21be26a845690db 0x1f1a438c4d508c1 0x17401b8019002e))) (q (q (w 0x5e174831f0632 0x18ea00cc17f04fd 0x9dc38740378fce 0x1434351405d8452) (w 0x1a8e1f587a6863f 0x177a3d3c2e710e1 0x161e2c3863102ba 0x18c6044816d0489)) (q (w 0x1f1e10f87e10d49 0x723f0c7e508b1 0x15c41b8401d8672 0x11340ad84488fcb) (w 0x7a20adc6a30862 0x63c12941e98976 0x1eac0b2882e8977 0x2ec35b4485890a)))) (q (q (q (w 0x1f9e1a9836c8d6f 0x594417c48f0bc5 0x94c00c824e90e3 0x21ce22581288033) (w 0x12342aa868f0f5d 0x135425084fc8d1f 0x102e08d840a90eb 0xb423e3c55d0f8d)) (q (w 0x151426048778242 0xeac18b83068983 0x41e03f8106862f 0x41a2a2c6c90aa9) (w 0x164431e46018c02 0xefc24682d90aaa 0x2ec316459180ce 0x155435087608c5b))) (q (q (w 0x1ade35b86988d43 0xc1a35cc3c30d71 0xe243cc80cd0eea 0x336428854906ae) (w 0x21ba364c0610289 0xf0c35e477585de 0x8d439c80088d7b 0x6c41a347398a5a)) (q (w 0x108c08f8307069a 0x1ec441686bd0b9e 0xd5c37185490d72 0x1b220d8c3c30826) (w 0x1b8c35e8423023e 0xd1e1e1841306ae 0x194a021c04309c1 0x1ae61da853b0a8a)))))) (q (q (q (q (q (w 0x11ba35ec1690395 0x1b2629e82fd090e 0x21460a4814d04d5 0x1baa437c4c90ff9) (w 0x1a2439b46eb8cde 0x8a413a88328e6f 0x21e615186709067 0x197a273c4e708f9)) (q (w 0x21ee33c866902ca 0x139a403c80701d5 0x1ddc33c44e78a8e 0x1dde243848d0cf6) (w 0x19cc43ec5cf0ced 0x19cc182877690ff 0x22061e081288eef 0x13243774883891a))) (q (q (w 0x221e04c881c910b 0x1376193832909b9 0x1df2273c30509cd 0x1ff433d84e70a8e) (w 0x132432f86570772 0xd1c273c6770cf2 0x1df62b38100868f 0x1554444c3c10ce5)) (q (w 0x1ef433d84ff0b5a 0x194430d863f0dde 0x19c42ae84e70ae6 0xfa41fc882d0efa) (w 0x1324156848f068e 0x19e432f865b0cae 0x19a404c80ab014a 0x5240bc814b029e)))) (q (q (q (w 0x264443800902fa 0x7c0aa8249048e 0x25c0bd8008848f 0x19ac00f88550e26) (w 0x1f1433b4249848e 0xd1e1e083b50cae 0x92412244e78aaa 0x139c323861b8d76)) (q (w 0x128424a8673060e 0x19c037815508fe 0x186a273c2470cd6 0x91c335806f02aa) (w 0x152442d83068c37 0x2421e81490f8a 0xed432b86770126 0x186c32385550782))) (q (q (w 0x19c00f86730926 0x186e123866b09ce 0xfa41ef835f0ce1 0x133c19583590c6a) (w 0x1e2438f814b097e 0x24c1e886d10012 0x19ac00f806f02aa 0x18fe17484e7048e)) (q (w 0x1ee43c484cf0655 0x1b46174852b06b2 0xcac338814b07bd 0x135c267835f0322) (w 0x5543c4871f097e 0x91c335801f00de 0x20e21afc3e909ce 0xc24244846b09be))))) (q (q (q (q (w 0x10b429284390cf6 0x5c17d863506be 0x9142e18623079a 0x19c03781550492) (w 0x1b4431f82470cd6 0x926273865f0c36 0xba41e681d30fb1 0x19dc1dc85550eee)) (q (w 0x1a2c31e80670362 0x195c32d82a7048a 0x19a40048093012e 0x139c124818102ee) (w 0x19ac00f806f02aa 0x151c42d4181848e 0x221433d849d0363 0x1c4c12285c90d36))) (q (q (w 0x65c0a4814f03a7 0x1bc0aa82130cd2 0x19ac0c08679003e 0x100443e414f848e) (w 0x220c2aa86730772 0x19c410f8067091e 0x18f404f803f0cae 0x92603782450d16)) (q (w 0x1cdc1d280dd0fa1 0x5341ab85490826 0x1f441bb873681bb 0x4ea1afc14d0e16) (w 0x9821afc35f041e 0x87439d81a5072a 0x152c2a3866d0cf6 0x19dc1da867306be)))) (q (q (q (w 0x123c2aa83ad01ba 0x188c31e8249015e 0x9142e1868b0d3a 0x19c00f806f02aa) (w 0x1ea206ec2470cd6 0x374124c855007e 0x19e406ec2470cd6 0x7c0ca81930cbe)) (q (w 0x91c0c0814f0e36 0x5cc0e98668829f 0x1b720c0c1550292 0x1bc0c0819703de) (w 0x145c123866b003e 0x74e0a785330cf2 0xd7e1e083b910fd 0x1dfc369830901c5))) (q (q (w 0xe041bd83490b9e 0x154c18340e38706 0x19cc1da86770f8a 0x15541af865701c6) (w 0x197c24783810a2a 0x912071c5330cf2 0x38c32386bb0492 0x74c0c981950292)) (q (w 0x1bc0aa814f0a66 0x91c3358067003e 0x91434680e2829f 0x1bc0aa81950292) (w 0x91c3358067003e 0x38e299814f0536 0x91c335806f0301 0x38c29986790a2e))))))))) (q (q (q (q (q (q (q (q (w 0x38c0f9819681c7 0x53c123801f0a66 0x25c0f982ba81c7 0x7c0048247029e) (w 0x6061e0845a8293 0x18f40c086d30ce5 0x42c08682450d16 0x19c0378657015e)) (q (w 0x42e33586790536 0x1c085809f0575 0x5cc0a7801f02aa 0x42e123814902ee) (w 0x2bc00381f30321 0x53c123810b003e 0x19dc1e180cc815f 0x19b415e821d0ec2))) (q (q (w 0xadc2b286370532 0x240bd814b029a 0x2bc04b810d0212 0x1a74071801f0cae) (w 0x19ac0aa82450b86 0x1bc0a7829b048e 0x240bd82ba815f 0x7c0578093013e)) (q (w 0x197a057c14f048e 0x64c0ca871b01ba 0x38c08580af0cf2 0x1c62057c01f048e) (w 0x177a066c22904ea 0x58410e81a50b7a 0x1bc286844e81bb 0x14c2071c245047a)))) (q (q (q (w 0x1dcc43d41098ace 0x159c436410b82aa 0x526158865a821b 0x1d7a0a6c22d0e05) (w 0x123c2aa414f8916 0x6462ae842082e7 0x19ec33c83b90ff9 0x65633b865f0cae)) (q (w 0x60a0cbc2e50655 0x40a0c1c22f0132 0x3e4004410387c2 0xfc08b8113007a) (w 0x1c4c01f84990566 0x1cc43341d38f52 0x91e299884280e7 0x926374864d0e8d))) (q (q (w 0x214a158c4db0f45 0x6f413642b7807a 0x9dc11480070182 0x24604885fa837b) (w 0x1c7a15dc1350c5d 0xaf412f42e58942 0xdde264828c86bf 0xe221bdc21f0511)) (q (w 0x220a1c0c357078e 0x1ac21e3c48d0896 0x8f21efc5b10b2a 0x1f2a150c21f0542) (w 0xfd42d143e187a2 0x1f94347444f8556 0x164416c863d0d2e 0xefc04180670302))))) (q (q (q (q (w 0x1266051885688b7 0x17aa1efc4c907bd 0x10ec3a844db8776 0xfac3f344e78316) (w 0x159e26784fc8aa7 0xc1a24ac4950cf5 0x118c184430788c6 0x10e621c867a8613)) (q (w 0x19ea21fc43f0cf5 0x11e433d447388e6 0x11d623a867a88f3 0x19ea23bc4770cf5) (w 0x118c0e0447d88fa 0x126e24d867a8383 0x19ea24bc4970cf5 0x118c254454f8a9e))) (q (q (w 0x127624e867a8953 0x19ea2a6c54d0cf5 0x6cc33d45478a8e 0x1106220867a8367) (w 0x19ea271c4e30cf5 0x6dc33d43038606 0x6e60dc867a836f 0x19ea2abc4630aad)) (q (w 0x1e5c33d44e989d2 0x168e3d6867a8b23 0x19ea2dec6190cf5 0x16b433d45cf8ffe) (w 0x177e408867a8b5b 0x19ea0dfc463037d 0x14e433d45fb90ba 0x186634f867a8a73)))) (q (q (q (w 0x19ea30dc7d30cf5 0xd8c33d462f8e3a 0x18de393867a86c7 0xc5a31fc7310cf5) (w 0x6c433d431788c6 0x19ee375867a8363 0x6f20cac4630329 0x143c2ff41bd88c6)) (q (w 0x1dac2b944638a12 0x1a442cc86510a13 0xaac23182430b96 0x1a62231c3f5010e) (w 0xf141d045998556 0x58424988808b97 0x211214ec29d043e 0xefc2aa45ff854e))) (q (q (w 0x1a460b2828c8ca3 0x17da34fc3b50e99 0x21c1fa83b106a2 0x1b462a782728d63) (w 0x1c0ef803f0201 0x66431187b28203 0xe0605283808dd7 0x12a377c0b701ad)) (q (w 0x1ba40714703818a 0xc1423c40e38d76 0x87c14f823c88f3 0x35c09a8766853f) (w 0xeb430440db81b6 0x11da304c87308a2 0x1da42bb4719893a 0x1b6e36d85548e37)))))) (q (q (q (q (q (w 0x1c7613b822910d1 0x186a050c0a10975 0xdca04cc67b0132 0x90a1b9c35b0cde) (w 0xd9c2b942438b2a 0x12ee21e800886cf 0x165604383f50bed 0xe2a2fbc48901b9)) (q (w 0xc2400483570126 0x1bdc1f08177030e 0x6421c5c2e90a66 0x16fc4274191844a) (w 0xa42c643e18c8e 0x14222c6c74b0392 0x193434b82ad07ea 0x8a413a82508a13))) (q (q (w 0x19ee21c82e48c37 0x2182121c5b10485 0x1d0a2d8c537015a 0x49c3cc46f78b7e) (w 0xed41cb4127807e 0x1c7e1e0874c872f 0x1a7a153c2a70d59 0x9821cbc3970afa)) (q (w 0x1afa2bec4710faa 0x1ca2356c6a90f2a 0xd0c43a472787a2 0x1ae624186b88687) (w 0xe2a34fc5410d3d 0x19c3e3438b87a2 0xc9e193877487a3 0x1652358c2ab0d61)))) (q (q (q (w 0x15041cb45958556 0xf7e0b083de872f 0x1ec2288c5430a21 0x108a2a1c5490826) (w 0x262030c42500c2 0xd1442f4099879a 0x1cc61ab87b68e53 0xc0c2d681970631)) (q (w 0x16b61a483cd081a 0x207a0e7c1cf08ed 0x15b41b54477830a 0x1cee2d484228e6f) (w 0x10841cd846904c1 0x14fc1df83510176 0x14c2234c1990d3a 0x9ba1f1c3e307ca))) (q (q (w 0xa406b80b30ec6 0xc6a137c5bf0b36 0x964237431b8696 0x1bd432842598a1a) (w 0x151c38d434b8106 0x159e271856687cb 0xc0c2e5849b0b59 0x18d22a6c3570a9a)) (q (w 0x21622d6c35907f2 0x9822e5c5330d4e 0x52c01143938726 0x1ade15586b68c6b) (w 0x1bd626c84d10655 0xc8238dc34d0851 0x188c2d347478692 0x2ec2aa863b0d3a))))) (q (q (q (q (w 0x145412945a78772 0x1d3620983a08e97 0x11f235cc1a50d71 0xf923a8c19b085a) (w 0xcc427e43e5881e 0x504025433188ae 0x39606280e48ebf 0x121c34f82fd006d)) (q (w 0x1d8e0b78808806f 0x11de29a827b08ed 0x5600a80130489 0x1c740ea82110381) (w 0x14d413d8005005e 0x1ba43dd41c1830a 0x57c34a41d58d2e 0xd4c1aa808506d2))) (q (q (w 0x1a5c374836b06e2 0x12740d985ce810b 0xfb41f9832482bf 0x4403b836b0b1e) (w 0x11443da850b0866 0x123416c84490f5e 0x129c3ec43258776 0x7ec256804286a7)) (q (w 0x194c235804f0236 0x1ba42f883af0f16 0x18f432281990c46 0xbf421782d90c76) (w 0x13e0c286a68087 0xfd41df85c50ca1 0xda603e82ab00ce 0xfb61a4813f0e11)))) (q (q (q (w 0x6821f9c0670edd 0x182c03880d90266 0xc7206dc19d01b6 0xf1a029c05700a6) (w 0x19c202bc16f0992 0xd2427e419d8292 0x10ce1e985b48343 0x109c212834907a9)) (q (w 0x5842498128895b 0x111e34e84468b6b 0x181438b820d10ed 0x15243a645c5884a) (w 0x18f22e7c3c306ae 0x3b2071c64701c6 0x7aa302c03507a6 0x9a428982c50d4e))) (q (q (w 0x1c8c10980c5104a 0x6b40bb861d03fe 0x19ca062c2790466 0x14dc41941eb890e) (w 0x9a629b861a8427 0x203420a81430d09 0x14bc1e586c7074a 0x154406482790e1e)) (q (w 0x9e424f42c58cee 0x19dc1e582c50192 0x3b60a180ec874b 0xc1c2e341438062) (w 0x1bb40258605025e 0x1d140d781b30286 0x9e41e583a50d8e 0xb1433b85510192))))))) (q (q (q (q (q (q (w 0xb1611483628287 0xd601a83d30e8d 0x18ca1b1c5e10b11 0x1621d2c52f0a42) (w 0x3b202cc2770452 0x99c105804b0066 0x8a41e5832e8067 0xc1423e40ed84ee)) (q (w 0x6c43b4849b04cf 0xd625380348363 0xf9a1f1c3e307cd 0x13244104125824a) (w 0x18d414843e78766 0xe2437d838706b6 0x42621f8108882b 0xf3404c83090e0d))) (q (q (w 0xd2421140998692 0x2943668418893f 0x8a413a881d04a2 0xd5c1ad85210a6e) (w 0x88c00a82e08aa3 0x8f440285fd0442 0x88e1e187ea802b 0x1e72170c2330ccd)) (q (w 0x122436045898926 0x12242a285fd8a7e 0x89c08a45458a7e 0x3400881c6822b) (w 0x4640d815a801b 0xe5a113c50b06aa 0x146c3ee46058812 0xea403d80da8c17)))) (q (q (q (w 0x89416082bf04c2 0x36406b863b0d3a 0x10a203dc6470b36 0x2941c340db80be) (w 0xb061e685ac857f 0xea61ab83c30711 0x3461ad835701a1 0x16462df86e90b21)) (q (w 0x6dc2a785a304cd 0x20c407542678882 0x2bc1c640eb81d2 0x168e1a4860c8883) (w 0x10aa26dc06709b5 0x155432b83ad0276 0x12242fd45ad8ca2 0x128427e82050b5a))) (q (q (w 0x19cc1a4824100ce 0x4e43af420589b6 0x123416c80848b5b 0x362042c4cb0986) (w 0x166c015831300a2 0xae32285f10c8e 0x19a2028c4890251 0xfa42154215842a)) (q (w 0x1d41f884308627 0x132e113836a8987 0x1a5c374883b044d 0xb641d383150bda) (w 0x89e0168491077a 0x1a5c374883b0995 0xe9e24883bd05b2 0x19a2248c6ab0cd1))))) (q (q (q (q (w 0xecc2ea417b82f6 0xece1a880bb0ec2 0x1d02265c3490d5d 0x2bc12745d58a76) (w 0x19a2127c537049a 0x139c33444d789ae 0x62e0c5866889cf 0xc22198c4d50661)) (q (w 0x17ee18e83230792 0x117629a818508b9 0x1d621c7c697071d 0x8b43c040898112) (w 0x188c35f86788c1b 0x185c3c986788c37 0x19e22b7c56f0c36 0x1f6a2b7c56f0d5a))) (q (q (w 0xcaa007c14f001e 0x127c394814f87f2 0x19dc33984130a86 0x122429f85828c2f) (w 0x11c421b800e8b07 0x188c2df80b50bfa 0x14fc31d86470d3a 0x3e32b81a50912)) (q (w 0x1c7c33a83ad0c2d 0x14fc00786510aaa 0x169a007c6570912 0x3c0d284890a7e) (w 0x940e4400f8cae 0xac615886688393 0x10bc2a283b10ce9 0xbf43fc869e8b4f)))) (q (q (q (w 0x185e09d87ce8bfb 0x1afc0b486f70c51 0x196c1f686728c37 0x3c2ca83ed8482) (w 0x142c10e81a50bfa 0x165629f84890a8a 0xd2425081c90641 0x165433e83d30393)) (q (w 0x12240d285fd001e 0x72433e43218a7e 0x17f419083ad0762 0x72629f8489034a) (w 0x72434183b10b29 0xfcc1ca84708393 0x722190c69d0c46 0xe562c18545085e))) (q (q (w 0x186c0e483210b71 0x14fc24481a5072a 0xd24383856e8393 0x17f4339800f07a6) (w 0x72429f8489034a 0x19ac0e4c3090cee 0x1a8c1f884348643 0x1a7434b811506d6)) (q (w 0x1b6c006863b0c7a 0xd442c185550a8a 0x694244853f0762 0x26418c82d30cea) (w 0x19dc18483490942 0x17f4339400d8642 0x26629f8489034a 0x3c04c83d30019)))))) (q (q (q (q (q (w 0xffc0f1400d8cee 0x5e420a829101fe 0x1f2415785b104e2 0x29429b822b0aca) (w 0x15741c985a08133 0x9418d40ff844a 0x1be40e3871705a6 0x3fc338810b0132)) (q (w 0x16fc37487ab0cd2 0x151431486250bae 0x1afc1e98537014a 0x19ac33985a7085e) (w 0x17f400781c30cf2 0x3429f8489034a 0x3618481c90cee 0x1c6a04cc401024d))) (q (q (w 0x1c4416487170276 0x3c1e586710aca 0x71207fc00d0826 0x165c142857303e2) (w 0x17442e985db0c9a 0x157411281a504aa 0xbec2be410b8546 0x152437183a10166)) (q (w 0xb4417d80c6824f 0x15dc15e820d0fae 0x89409385270e22 0xf2c0d282570506) (w 0x14fc07f84130a92 0x36006800f0912 0x197a007c0990cd1 0x19a204cc66d0286)))) (q (q (q (w 0x7940a940ff83ba 0x17d2093c4430356 0x2342c383eb07e2 0x75c0f880650ae6) (w 0x8fc2ae8285050e 0x19611e815d02da 0x1942046c44303c1 0x11942aa41538d1a)) (q (w 0xecc23488350c76 0x5761a883b10a7e 0xbfc1cc811d0585 0x179c286822508de) (w 0x16320b6c1fd0bba 0x7f40b682610172 0x69405a81630b0a 0x2ec17f40b982ae))) (q (q (w 0x2e405f825b08de 0x58c0ab85850bce 0x1efc2f181a5016a 0x188c0cc800d077e) (w 0x18ec34e86470b7e 0x14fc0d284890ca2 0xa601481ca816b 0x19a205cc2b50cd1)) (q (w 0x5fc33440bf8566 0x58e0f9866882af 0x19a20b6c18d0cd1 0x5e4334417f8312) (w 0x626157866882f3 0x19a20c6c4d90cd1 0x7bc15c41ab89a2 0x64e0f78192838f))))) (q (q (q (q (w 0x79a0e4c1f50cd1 0x7bc10c41d783de 0x1060f7804083bb 0x19a20efc1df0cd1) (w 0x134c334403d807a 0x78e107866883c3 0x19a20edc1db0cd1 0xd84334403b8076)) (q (w 0x79e28e866883cb 0x19a20f8c75d0cd1 0xfc33441f38c82 0x7d60f78712807f) (w 0x19a20f4c1ef03d1 0x7bc43d40198032 0x5360a6866883fb 0x1372046c08d0cd1))) (q (q (w 0xadc33441ef83de 0x8662e08668841f 0x19a2080c1010cd1 0xe8c33442618b62) (w 0xa0e386866884e3 0xe12142c6f50cd1 0x8a151c3370676 0x5fc42542af82f2)) (q (w 0x212a159c14d04a6 0x149c0c482610202 0x5fc0bc884a84c3 0x189c159838c856b) (w 0x8ac0c4824c856f 0x6260c48670849b 0x1de1aa807706d9 0x123c16c83bb02b5)))) (q (q (q (w 0x19c0c0865682b7 0xb0e29f86a08573 0xdea17fc4a30d4d 0x19c2ec84210966) (w 0x1f435b431b843e 0xd8624587e28643 0x67e0d3819f0cb9 0xf9a1bdc4c908c5)) (q (w 0x1ba400a4393855a 0x1c406a40158d76 0x10341ea40b7816e 0xac21cac42b084e) (w 0x1c437742b182f6 0x1324156824880e3 0x46c1b1439982ca 0x564110812886c7))) (q (q (w 0x24613b809082b3 0x982110c3630735 0x8b4333426186b2 0x19c40b4829e86c7) (w 0xe402280d0853f 0x3462648690808b 0x90a1cdc5350c19 0x90e15583f5010e)) (q (w 0x6d60da81db0c39 0x3bc07480310e05 0x100432d40318276 0xe86246876283b7) (w 0x212c10782030b59 0xfc05f800f0f32 0x27c32d400f8802 0x1ea40078854807f)))))))) (q (q (q (q (q (q (q (w 0x27e09f865a801f 0xdea09fc06702e5 0x19bc128417382de 0x214192420f8a6a) (w 0xc9617e86ea810b 0x19aa055c0ab0cb5 0xb643c7437b907e 0x1fea1d1c42f0906)) (q (w 0x20121d9c4810a76 0xcaa1f3c16905b2 0x1a343a743eb8f9e 0x18e21f9c0870d32) (w 0x19da200c13b0796 0x1ba4042440d81da 0x1f3a042c3bb0d2e 0x185a20ac3450e76))) (q (q (w 0x10443614443879e 0x54e0a9873e88c7 0x193c0cd843f0361 0x1a742ce82bd0de6) (w 0x151a0d8c6a90b86 0x17242cb81b10e86 0xea20d8c1690d52 0x1196037807d03b6)) (q (w 0x11a629983ff0e79 0x5632380150c79 0x12f21fec3fd0cb5 0x784141415182a2) (w 0x45e08b865a83c3 0x1d2a238c80b05a1 0xfe41c444838a52 0xaca245c359079e)))) (q (q (q (w 0xace29b83890c16 0x11a2259c5290ed9 0x1cb419583270a56 0xb041e682e90942) (w 0x2fc32d42c18a66 0x1e440c823c817f 0x16b432d423d8c62 0x148428987ee85d3)) (q (w 0x148c3678250864f 0xf3c15f44d18a26 0x17b42b687f0857f 0xb6417e83a3061e) (w 0x19cc1a8867f0762 0x12a21d1c6770cf2 0x53a254c4fd0e46 0x1172269c6fb0c56))) (q (q (w 0x8a4317445d894a 0x33629a80cc894b 0x57a26cc5350e39 0x2b4109415f8a9e) (w 0x84e29b8380815b 0x1e9a130c22b04c1 0x10ec0f043818942 0x1376425881683c3)) (q (w 0x13a050c5350141 0x12542b3404f8946 0x31625180c48a3b 0x6d2080c2370201) (w 0x14d41b141b582f6 0x8e62b48238846f 0x60a119c2330e71 0x21c227418386b6))))) (q (q (q (q (w 0x113e29d871e86c7 0x9622a2c3c10ea5 0x128c0e042598a06 0x132e1e984ca8383) (w 0xc215bc537056d 0x15041b0403184f2 0x74e0e9885486c3 0xf7a1e0c3c1078d)) (q (w 0x12740e743c78552 0xde2a08036839f 0xca1efc5410dd5 0x7d4007403384ca) (w 0x9962a08324801f 0x34218dc55f0635 0xee416140d18a7e 0xc961dd868e8587))) (q (q (w 0x1b12021c5410085 0x3e432d43c5878a 0x3d607a865a81f3 0x196a07bc0f70cb5) (w 0x27432d40fb81f6 0x25604a865a813b 0x196a04bc0970cb5 0x4f432d408f811e)) (q (w 0x29e053865a827b 0x196a054c0a90cb5 0xf432d409b8136 0xee01d865a807b) (w 0x196a1fdc3fb0cb5 0x50432d44038806 0x4e609c865a8283 0x196a05cc0b90cb5)))) (q (q (q (w 0x44432d41138226 0x43e087865a8223 0x512058c1050161 0x4140e34145820a) (w 0x19610f8064820b 0x19cc24483490f05 0x942fd41c78926 0xd2427e87690396)) (q (w 0x72e0a08704804b 0xf3c33980570cad 0x140e15483ad079a 0x105c27484eb0951) (w 0x195c1a287290886 0x19e418583c105ee 0x108c10885a88887 0x19cc254c3490da6))) (q (q (w 0xdc33b44438886 0x150620b81e489d3 0xc22afc2f70e52 0xe8432b866d059a) (w 0xed42bc82a900ae 0xcac33b84b50356 0x1454289840f0826 0x15dc27884228acf)) (q (w 0x19ca2b4c5150a26 0x14dc33584a90ace 0xcdc1c185330cf2 0xe0e1be83790ad2) (w 0xa8433682c70ce1 0x200431086bb0362 0x5bc1c1865f091e 0x12d40d585790552)))))) (q (q (q (q (q (w 0x15a420784130656 0x145428984bf066e 0x14cc33c85370cd6 0xe0e1be837905a6) (w 0xd34254c05f0855 0x12f42bc82090096 0x1454289851709ca 0xaa426480e28413)) (q (w 0xbc41da855f027e 0x8240cb832b0ce6 0x103c20b84130cee 0x5a41c1837d06f2) (w 0x19e429b866b0cbe 0x17142bd40e38a66 0x1454289857700c2 0x5bc26484428abf))) (q (q (w 0xcac17886dd0552 0x103c20b80e30412 0xde41be83830abe 0x14cc33c85370cd6) (w 0xbc6217803681c7 0x1c8a1bcc4df0ed2 0x53c211437d882e 0x1441a683ad0e52)) (q (w 0x19c43d4804b043e 0x3433682c7059e 0x137c27584e50ed2 0x145428985770af6) (w 0x19e429b866b02d2 0x17c2bc40518a66 0xfa410483eb0e56 0x144c2a08503078e)))) (q (q (q (w 0x14dc335848f0a2a 0x105c20785330cf2 0x15e2104c65f00a2 0x2409d880b09d6) (w 0x19cc04980a30da6 0xee41da83870cae 0x140c1e3887307d2 0x146c28b82a90326)) (q (w 0x123c07185150a26 0x19e429b866b02d2 0x14420986770a66 0x24e10484bf0cbe) (w 0xa12071c1ab0655 0x14420782090126 0xbc433b40518cbe 0xf0c26f87690ce6))) (q (q (w 0x103c2af8577079a 0x19e428a851307f2 0x13a433940938a66 0x10bc39483cd0786) (w 0x137c27287690656 0x19e428a85130aee 0xdf4049c0930a66 0x1b7c1b5405180a2)) (q (w 0x14f424682d90327 0x197a104c3510762 0x1c8c0cd81fd105e 0x126c27e84750356) (w 0xa1633c85130a2e 0xc2401a886f0cbd 0x19cc1d8853d050a 0xdec29a86790412))))) (q (q (q (q (w 0x19d4209867707d2 0x139420e81e500a2 0x6643bc4285882e 0x155424d863b0c7e) (w 0x1c8c32f8195091e 0x19cc0f284c9050a 0xdec29a86790412 0x105c204851307d2)) (q (w 0x19dc1a883b10a7a 0x82602886750826 0x19e40fe819b105d 0x145c24d851d08ea) (w 0x19aa142c65f0a26 0x1eac34086790a6a 0xb1c35d86e90ce2 0x155433686470c7a))) (q (q (w 0x195c1428489016a 0x14433a83b10a7a 0x145428984e50af2 0x12a2142c65f0692) (w 0x1c8c0f2828507a6 0x104c33b84170692 0x145428984e50af2 0xd4430242098412)) (q (w 0xdda142c4130cee 0x19e40f282f183fa 0xa14239849d092a 0x13941048673060a) (w 0x14f420b85130a2e 0x14433a84130cee 0x19e417882148413 0x82c24e84950096)))) (q (q (q (w 0x1da423e84730af2 0x105c28a85130a2e 0x14433a86770a7a 0xe5c20983050ce6) (w 0x19dc1a884090ce6 0xa1602886750826 0x13541bd80530e5d 0x1eac33c853505ce)) (q (w 0x1c8c32f8051042a 0xcac14284130612 0x13d420b840f0412 0x1fdc20b84eb0096) (w 0x105c391865f0912 0x19d433b83b10a7a 0x852029c41300a2 0x19dc1d8804b10de))) (q (q (w 0x1c8c32f83430cf2 0x89428842f18656 0xb34338866d0aba 0x19e432f82f10592) (w 0x15e41a18723057a 0x105c28a851300a6 0x19d4209867706a2 0x103c104832b00a2)) (q (w 0x21c432f4053850a 0x1c8c0c6819b0cf2 0x1da427e84750686 0xd1414280530936) (w 0x14f41d882090656 0x103c20b84130cee 0x14433a85130a2e 0x19e43d581e480a7))))))) (q (q (q (q (q (q (w 0x55401242098dd2 0x128417384d50702 0x191c31e85bf0412 0x343368555059e) (w 0x14ec26f857b0912 0x132c32b83bf0ed2 0x1454029857709d6 0x9602886750a26)) (q (w 0x15741e4815d0ced 0x19b43388429044a 0xaf416782cb0242 0x94391865e82bb) (w 0x13ac265865702ba 0x15ec2bb87690692 0x19d402985130a2a 0xfec213402580a2))) (q (q (w 0x142c0d142098282 0x41c15280f306da 0x188c2d986970ce2 0x18ec323863d058e) (w 0x122400685550cda 0xfd41df853b0cbe 0x82410b865700fe 0x12c02680250656)) (q (w 0xd24265865702ba 0x15ec02886750616 0x1da427284eb09be 0x144c28a80530aee) (w 0x50430085d4804b 0x48429a804b0cf2 0xf54211842906f6 0x14433a839105fa)))) (q (q (q (w 0x1da427584df0af6 0x144c28a80530aee 0x13606980250ce6 0x19e416c838f06e1) (w 0x1fc1b4866b0a6a 0x14433a83bb07ea 0x1da40128673090e 0x144c28a80530aee)) (q (w 0x486201832a81e7 0x3cc0a08209084e 0x19dc1d5812b0096 0x13ac2bd8519009a) (w 0x1da4012830709ca 0x144c28a80530aee 0x175416c87f2809b 0x14d41a882fd0cf2))) (q (q (w 0xf2c1f4837b0cee 0x195c09d8429084e 0x1da427584df009a 0x144c28a80530aee) (w 0x19d401286730776 0x14d41d1404d80a2 0x4ac23183ab06f6 0xd141a6832b0096)) (q (w 0x94183804d067e 0x15ec27584e50ed2 0x14433a80530aee 0x9628c85150a26) (w 0x109403081390095 0x18cc166804a809b 0x22029c5130a36 0x19da047c09b011e))))) (q (q (q (q (w 0x3ce2048413075e 0xbec18184b10ced 0x22095c3031026 0x15da0d1c0a7012a) (w 0x1cd423e428589da 0xa9621f84e30aee 0xef401681190ea9 0xbc626f85048233)) (q (w 0xdde2b282c70b01 0xa5a1c1c3b70ef5 0x2fc0ef810101f6 0xfc0ed838681f7) (w 0xa5e16385788203 0x221c7c3fd0dc9 0x1b9204bc0970152 0xb1c0dd40a987f2))) (q (q (w 0x104c33b41bb8592 0xeb41d884250747 0x19cc02f86d2876f 0xec41da8675077b) (w 0x15dc2bc84130cee 0x5a443985470ed2 0xf9419543d5891e 0xf5433c84d5099e)) (q (w 0x123c1e343eb897e 0xcac0d584cf0cf2 0xfa41bd833b07f2 0xfae1f583fd8476) (w 0x1f3c33a8243013d 0x123c43983ad0546 0x63426a857f0cf2 0x12fc0e185630656)))) (q (q (q (w 0x12e4293851507fa 0x13240f1424387d6 0xffc34d84150c12 0x158414f832b0b92) (w 0x149c28a85650ac6 0xe22151c169091e 0xfae1e7803f03b6 0x2bc05485610655)) (q (w 0xa8c33c85bd08d2 0x149c28a83cf07d6 0x55442340a98486 0x108a151c5bd040a) (w 0xcac1e58413068a 0x200c2b185610cee 0x21c1518679091e 0x19d4121851507ea))) (q (q (w 0x21e11d80a906f6 0x45c088828b0ce1 0x55403783390542 0x16f415184570fc2) (w 0x1ba41f38679092a 0x136c323863d0d76 0xfb404f830b0926 0x2a433a837b010e)) (q (w 0x90c11d85250a2a 0x1f843b48330810f 0xd940128439092a 0x2a612183ed0616) (w 0xd5c17783050c7d 0x404172838f0a42 0x14cc1e783eb007e 0x125421c80a90cea)))))) (q (q (q (q (q (w 0x2fc08140a98486 0xbdc08b81110006 0xf5436984c9040e 0x4040ed87cf084a) (w 0x27c04383cf007e 0x56a145c0a90cf2 0x1ad434b86e90112 0xeec16c84c70c7a)) (q (w 0xdec1f683d509b6 0x19e4247828b0cea 0x226043823b0152 0x177a054c3f51005) (w 0xc14025832b0416 0xa2e1a4834d068a 0x79402f8313078d 0x2a433a83cf0516))) (q (q (w 0x123c1f284130cee 0x1da42bb8579025e 0xa2c27e42a38a8e 0x15e41f284170826) (w 0x12542a387690aee 0x21c04482a30cf2 0x153433b40878486 0xefc1dc86750113)) (q (w 0x123c0b488731112 0x5a121c0870cae 0x125c33a86770606 0xeb444483bf0772) (w 0xcb417140178cae 0x59c287858f06de 0x1cc041873f0c92 0x153c24a847880e7)))) (q (q (q (w 0x162433684650336 0x195c0b08575048a 0x14cc3398439010e 0xcac2b183e482cf) (w 0x19e426a84cf0517 0x71a121c4bf0486 0xd8c09b41c788fe 0x1d5408c854f04de)) (q (w 0x1cc10d866d0b6e 0x1a5c32488630caa 0x191c31e86bb0b36 0x20c0e381590aaa) (w 0xa0432b80670cea 0x5c22282430476 0x180a039c1c3010e 0x24425810d0472))) (q (q (w 0x86c29c847b0a9e 0x8fc05981550cda 0x10e406b82450d32 0x72c089410d8a66) (w 0x184c07d800901f2 0x1f40ed80bf048e 0x10e4141810d00de 0xa840aa85bc81f7)) (q (w 0x59c07d86710a66 0x191c35d859b0b7e 0x19cc01680670bd6 0x90c00b80730cf6) (w 0x195c0e1823b0502 0x16fc35e4017810e 0x195c15c802d0c8e 0x5c33c848f010e))))) (q (q (q (q (w 0x15541dc808880e7 0x19cc0338365002a 0x540a98674802b 0x19e4247816900e6) (w 0x19c0438657002e 0x5e24d81a0802b 0x4e40f240738ed2 0x104c1e2864a810f)) (q (w 0x2261ab83c30a92 0x1b1c13c854b1099 0x3ee20281ad0146 0x1b619580fd00d9) (w 0x71207ec12d0249 0x126c191410d8b76 0xb1c08241198692 0x22096c579024b))) (q (q (w 0xf9426c8237037a 0x152c1ee83db03de 0x12d4096824e826f 0x4dc19584070972) (w 0x4b6114833b0a96 0x1c8a09bc54b0aed 0x151c2bb8579025e 0x59e0068768825f)) (q (w 0xb0a0d0c3fb0655 0xdd408441ad844a 0x16c08c82f90a6e 0x106c0dd81dd000a) (w 0x15dc2bc84750402 0x16115849b0a8e 0x198a02dc54b052d 0x42609785470e66)))) (q (q (q (w 0xbf416b8221072d 0x156c339853d076a 0x193422485730a0e 0x18ec31e81990dd2) (w 0x46621784ab097e 0x19fc08c869f0ce5 0xab419d828f07d2 0x6ee097865e8233)) (q (w 0xa3c25c84b50232 0x19da08cc1db0676 0x4240e2c3070b9e 0xa3c25a84b90232) (w 0xcec07186790676 0xcec071410987f2 0xed433940e387f2 0x19e41cc863d0aaa))) (q (q (w 0x4243b883e90a7a 0x15da084c0e303b6 0x12d425c85470746 0x4240e2833b051e) (w 0xd440c940e381c6 0xb6437841098a7a 0x46627f85010cea 0x12fc1f481d50ce9)) (q (w 0x64c16c86748327 0xfa408c85550c7a 0xeec33a4193897e 0x38e33980e30326) (w 0x1da4344812f0cc1 0x38c33f848d0ee2 0x71c6790676 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32038231518424479794610180),(2,22838617191877295729020245604891144454174015275053),(6,60480052191273),(7,1098997070628888629),(8,484618584794857923186082814047685739429892),(10,56079119982633),(11,130857723043942),(12,604171565400217553951551291436),(14,116561655931021),(17,108312969625746),(18,245),(19,84628054184646193965113349),(20,10920940888539705581585),(21,933438224939442465862746030097),(24,7969817694243189366932),(25,65289410710595752024064153),(26,110514207531161),(27,495452590436966473),(29,79724055724060),(30,77524495597596),(31,117108257234972),(32,918813498284212269),(33,933438225492970898763364868169),(34,527426234952074045781106040964),(38,999920078052245532),(39,1099007517064077481),(40,2007253),(41,9039728847768826093712),(43,30528623901022121246433305),(44,74356907723997784650727572),(45,137454926913719),(46,968378385771700377),(47,1564833),(48,122060556402833),(50,63144699238988855351317261253527961624),(51,974901),(53,117661972979867),(54,70729687520766035332595859),(56,84628054391810127288229896),(57,15839338598),(59,12544200349672429297683),(60,1387155418501259283),(61,62642262843592672007094687092080508936),(66,126034243351505880654127133),(67,10804887580),(68,14430150806),(70,8670771446647633502252),(71,89070710726684),(72,6752323570481449033864),(73,16443490517),(74,99515802738716),(75,117108861214748),(76,84118411329576),(77,84122639835164),(78,99516071190556),(79,10805780508),(80,8449455562006669238405),(83,99515802624028),(84,468422195707027485),(85,117110136283164),(86,959367338091946117),(87,14295539861),(88,7822230217109191819293),(90,3800412115392084123673),(91,84628054391811776824156179),(92,103915995889692),(94,210466129132587454921537937429),(95,103916398542876),(97,9076798002144061104275),(98,1031424931324518553),(99,8191327264457341788313),(101,968374536876777616),(102,1031424932129874068),(103,117658147291287),(104,3726625148993521688617),(109,122060287901887),(110,3837386668333332799529),(113,130307430523080),(114,55617339931267281554931848),(117,534850550051423518200377278596),(118,968374537346556052),(121,1540353675020116041),(122,87421577486364),(123,102815008776220),(124,102814740275228),(125,959367337286508693),(126,9224362949183414722711),(127,102816082649132),(128,972894630654976028),(129,122608030015634),(130,103916331442205),(131,1531271707766267929),(132,3837337146881655611460),(133,257522661405694339059005366313),(134,1873554622342545444),(135,6936696432327499284508),(136,8117288053044910587932),(137,8117414157133414563868),(138,11437512780695071793171),(139,8117414157133011845148),(140,524922546185099921589197799497),(144,128657693294620),(146,860291444957880349),(147,8670771451595771379875),(148,3837319117087701352484),(149,846811742735971365320258936857),(150,4807478301180150054404825498886173),(155,137454927200439),(156,10805829660),(157,11678261401),(158,88520954880028),(159,1693408991134523433),(160,10805714972),(161,100616656592982),(162,725166411626971165),(164,103916399665180),(166,9002857884216949112876),(167,128657693253836),(168,619041959436878880845826687143),(169,35667148984237849472958489),(171,99517145063468),(172,3837319117087701278755),(173,7221379648655221963587776753582084),(174,549708249001780195350450708505),(175,129204898570342),(177,12684927020),(179,131399021944873),(182,125905155432492),(185,3726638666389339349021),(186,7969952807180618244249),(188,99516876611628),(189,125905155678252),(191,99516876365868),(192,1693418337855938585),(193,65289853472986468395065491),(196,103915996004396),(197,125906229436460),(198,15906480172),(200,15237542083521692524599),(202,68916667681185718176899117),(203,1053962173867958469),(204,3383639),(206,103915996004380),(207,819747498070695971),(208,128657693179932),(209,99516675170332),(213,15906725932),(214,3837314614587988303897),(216,71032287563719563106754601),(217,100616656707686),(218,8449433042359063699500),(219,100616522457190),(220,100617059360870),(221,137454926217256),(222,74355690229874573739974759),(223,100066833784935),(224,8449424030210529992807),(228,8707709972990349377580),(231,1071965574307848294),(232,51511966255614090670908775577913057330),(233,990879889219887157),(234,1032474637598514425730978979908),(235,837765199679471661),(236,812119194395164532798566768648),(237,14832803868),(238,95668787085357),(239,102815814148140),(240,1058471820808724524),(241,1433644),(242,1294380),(243,1044961020786155564),(244,131403116503085),(245,13422633063),(247,130307430506541),(248,8449455562006669197356),(249,1031427131152957484),(250,4094074925),(254,125355600224293),(258,13873014518841428320297),(259,125357748953229),(260,999919527759323164),(263,8449437547608159715474),(265,990910129817165977),(266,1187884),(268,9002857885867424636972),(273,1098999269787607236),(275,30528771529028902909714457),(281,8560320691626170540201),(286,119997251173940307905888301),(288,14831755317),(292,126034501659974905484509220),(293,846777897163456660),(294,9002853382267797274668),(295,959370087072440498),(298,11437445230550093021225),(300,108202698242185890940477463),(301,1396149973036613654),(304,959382731657486380),(305,9076798001593970114583),(306,1022569908321459731210250272790),(307,1071974371340607590),(308,7859137233649222844564),(312,6936804533562298638380),(321,8707894651364685422636),(322,1126035162545242287),(325,15705145446),(326,4353918045686252249124),(327,1067481769849749549),(330,283758665448800272),(334,2693490376279687766041),(335,11364032074464669016093),(338,9224480051569148346470),(339,11363649242107862163485),(343,887308643468460076),(344,9003042552144851132460),(345,66498890031614534005981228),(346,959382731254702124),(347,66498779274588898083373100),(348,1693437029553610805),(349,84628054184644544429211665),(351,990909029164687513),(352,15369674953),(354,824258248953741414),(366,32040260867454665727688722),(367,107598235323386772274356229),(368,75566940623002805772673187),(372,11678261276),(375,1053968221517553861),(376,14899724399),(378,1062977070777671843),(383,1099007517063979172),(387,13423403111),(388,14362927207),(392,113945095817803035383988232),(395,74357535088955371765809255),(397,124825538847770394885529626),(399,13909313461468149473316),(400,26599578012717786016751641),(402,102763048585289166102274068),(403,9113682483092091478169),(407,65289927187904619238072468),(408,9003083092240293970125),(410,4949472509238775234862699766775945),(417,130857253314761),(419,117111276642377),(421,35667148984234000980934681),(425,972888033585340552),(430,9076798003793328914582),(431,11437841578103627202582),(432,108202919603130170765549609),(433,1878049428829806621),(435,114852454355379251298402325),(436,468421094047719449),(441,8560320693827207323829),(443,1108016365116547255),(444,131398418227273),(445,14832795828),(446,1826985),(448,125907840344228),(449,84628017435285878737109000),(451,990910679573102740),(453,8449568162991865798759),(457,36875964132408979003514905),(458,66499000707586373027365016),(459,463922444504809545),(460,126034354072506565969387549),(461,1031427680908894356),(464,30528623901022121380716589),(466,7785381783651287769232),(467,126034243351505880654094361),(468,1098999269787607188),(471,12618036868861838139465),(473,486445391383560228),(475,120957017202773),(478,120960574808136),(480,32644723700693638750437401),(483,3837377681475043172393),(488,441397847418904596),(495,1022569908321459731210048946198),(496,1697897194444849177),(497,5071211541165059937815837818896562),(498,16779010150),(502,689097477064138780),(505,31132976130364993710759965),(509,14832853020),(512,7932928709695397634196),(513,14832738332),(514,117108861247637),(515,995415378645057565),(517,192420910940183),(518,824258247879983190),(522,120960776249518),(524,117110136389781),(528,15237560108916392214578),(536,3726688208735562776580),(537,7416419872882147139732),(538,3800475185030400983044),(540,15369789542),(543,15772442726),(544,9003002017000365523109),(547,15237474509734260678697),(549,3984965149813752881188),(551,206715098832921),(557,454910296507981849),(558,8449626711988192583849),(560,1062977070777794724),(568,559606630827887031217173061790),(569,9076870068534930620518),(570,9076870068534930358374),(571,1031423831812808851),(573,8707894651364685938852),(574,9076870065234516426854),(577,1130506872711053460),(578,463926289976598566),(581,1098998719897084052),(584,1044961022799421484),(586,15638241382),(588,8117540287063461666949),(589,15638012006),(590,15637749862),(591,122060556402889),(594,855784546662424678),(598,8191345278307034988696),(601,1130507972424163494),(605,125909316288644),(608,124824837894019089818902553),(609,250093812281182046009059090436),(613,122059280990361),(616,9113506814115294904360),(617,1130532163827703956),(619,15906676780),(620,1031424932129742981),(621,1693400194034868265),(622,8117540287061851127940),(625,16040943718),(627,8671001156069300281388),(641,977398223906185261),(642,15973728446),(644,126034501587908512199188500),(648,302088503152099495923960660009),(654,129207985897574),(655,74659729681894429093560452),(672,1826860),(673,1925335),(674,10330505466592283009044),(675,2023526),(680,959382731389051049),(681,1531273906991308820),(683,109962437927015),(708,10920801276951391404057),(709,220454363217924),(712,589438350506407799537133199115571968679972),(713,31435797948646748888268820),(716,1387138925356883988),(717,3547417),(719,215507366297616),(721,116562259910788),(722,463926292661215268),(730,26599061526401721494249513),(735,3547433),(739,8191327264457341984921),(741,8560320698775345209508),(742,7932955736791659724959),(743,14430150854),(746,1612349146651205702),(748,3383611),(752,216061149134924),(754,13134563722822712401961),(756,3252551),(757,1693418336983523369),(759,31435871731112846156939289),(760,3514697),(761,3285359),(763,463901001746063401),(767,11363433064927097757716),(769,619044377030187124733630783666),(770,1004359347591594057),(773,990910679572963476),(775,126034501605924562660786236),(778,1396149973036736534),(780,29963526872762520015715606913110836930485542264900),(782,8449410519962276364451),(785,3383655),(790,93695551441260201340379161),(793,74355948493304303560368272),(795,71939646556238516089069670),(799,1108014716520284262),(801,8449455562006669197458),(806,3416445),(808,1693418338057363481),(812,99516675203221),(818,8560118005452541960325),(823,125906229436562),(835,1022438076189417620),(836,2056396),(837,3416373),(841,228706338275416),(842,3911115109376611991556),(843,3416405),(844,1387141674270367764),(845,3481957),(846,3383607),(847,206715098947657),(849,1531273906991308868),(850,169328750534676),(851,1099007517265797284),(852,11363649245956488470569),(856,391859900382593053),(857,9003002018649833939091),(860,3800484190580187258921),(861,3547445),(867,12282388612),(868,13208332681419566948390),(869,968391031162069145),(871,101716973527080),(872,7010587004609114587238),(873,120960574890144),(874,65289853472984818926297241),(875,101716168220724),(876,468424944620576788),(877,35667148997762394196836372),(878,1384492),(880,9002857885867424555155),(882,9003002020299303198868),(883,1031427681110368419),(884,3416421),(893,1130524467246309524),(894,117659959255191),(895,31435797948630255207292957),(896,604184865318429938479321612420),(901,120959769247897),(906,105015911235728),(908,1071965574308085862),(909,122060287508625),(912,9076798002144061079635),(913,1384606),(914,1540282755446382614),(915,990909029500002437),(916,122060287942861),(920,604183656060523896177241456840),(923,12544276910866095030340),(930,7932928714643804045465),(932,119859250946199),(935,206715098931273),(936,9076870049834910638119),(938,84627943648301887787311124),(939,9002857885317668741268),(941,13134568225872584286281),(946,126033911292098154030465044),(948,1957990),(961,129757943038054),(962,14898642998),(963,84630378686091204648706068),(965,103367511405016791560798230),(966,107598382910851810972770345),(968,2109620692289638907222691686940680),(969,13134568225872584024105),(973,73751411787507996986376340),(975,13134568226422339739683),(976,11363577188362718978073),(977,9003074083389556687011),(978,84628054328761381772492817),(980,12482748469),(981,1603338098971090985),(988,1062977070777917636),(990,13134550210374361522217),(992,3992279881548622908178746468090202937794830344),(993,1022435876964696212),(998,1387141124380139545),(999,120960776249504),(1007,74356833937021490886369432),(1012,1022571721747150195846537592854),(1014,103367511432038939215175750),(1018,103366957998189880329822233),(1022,3984960646214125461545),(1027,534854781291855219797137703048),(1028,3837319117087835594788),(1031,7859263336088862007444),(1034,959366237305086084),(1038,99517145063570),(1039,9002839869818506780819),(1041,954875284611965077),(1043,1112518865903722660),(1044,3800421132487614603289),(1045,128657693294805),(1046,15705284821),(1051,534852968530387177594783252633),(1052,16779165911),(1054,9002857887516893552788),(1056,11437373172956055117849),(1060,9002835366218879410324),(1061,117112149655684),(1064,9076653869361651818659),(1074,69217939963953137581228180),(1077,8449599696438547390597),(1081,32644834507274264206811172),(1084,12482748461),(1092,13422501913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480901,get4 s2480901 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480901 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcaa097c3f90ce9 0x71626781938676 0x38c267812f0655 0x69c364412f8676) (w 0x156434a86770cda 0xb5403b8573086a 0x188c34b864d05b6 0xeec31d863d0c1e)) (q (w 0x20e415686730e9e 0xf741fd83e5026e 0x12fc1f483d707b2 0x4bc27980e309ae) (w 0x38c267833b0656 0x152c166857880ef 0x10dc0cf846c81c7 0x16ac2f9858b09c2))) (q (q (w 0x38c13e823b0116 0x7dc059806301d2 0x66431188370e4a 0x1bc009863b05a6) (w 0x102420b85550212 0x19d421483b10db2 0xd241f481db013e 0xf4c06983090a7a)) (q (w 0x644338401380ee 0x10bc24085550c76 0x19d433c866d06a2 0xb2c21483ad079a) (w 0x105c282813700be 0x14f41a4865f0e46 0x43202fc1bb00ee 0x70c33c81fd0492)))) (q (q (q (w 0x21e4002866a8117 0x12fc1f4808b0552 0x6ac25c80770676 0x19e2002c1c3096e) (w 0x11d40cd8005091e 0x19e2002c4b70a8e 0x9dc096408b890a 0x19b41e380130cd6)) (q (w 0x22c0d28679032a 0x12240e184bf07d2 0x12e4255805f000a 0x7140c984f70356) (w 0x57439140058cee 0x80c265865f0cae 0x19d428283490912 0x95411286708027))) (q (q (w 0xd4265865f0592 0x1a7415e866d0cae 0x155436c863b00fe 0x19dc33a83b10026) (w 0x141409b83090a76 0xf741fc83fb07ca 0x1dc1f4800507b2 0x17e3448838800b)) (q (w 0x16279833b000a 0x1a4a045c0150cbd 0x21624683bb010a 0x44a074c37f1045) (w 0x81c08b410d81f2 0x2e40ed82b2825b 0x4b4080412f8156 0x3fe07f82908327))))) (q (q (q (q (w 0x26e01e809b022d 0x67e23988390609 0x138c2b0815108f9 0x17543b441518a8e) (w 0x173c28282fb09be 0x27412541a78826 0xf2c20b80c68357 0xbcc3638602818f)) (q (w 0xec02541bb86ea 0x2fc07b8292838b 0x71e29b875681ef 0x3fe2b282c901fd) (w 0x3de2b282cb01ed 0x9aa0e5c1e904d5 0x12743c141e9859a 0x152c163826c83ef))) (q (q (w 0x8c19388508403 0x212413b82bf079e 0x12a011c0a50a6e 0xbc2101c13b0e36) (w 0xaf41ce87e90812 0x104c39487308443 0xf3409642378786 0x2ac09781db056e)) (q (w 0x4be26f8166825b 0x64a0a9c06702a5 0x59e0ed83cf007e 0x64e26f800d09c5) (w 0x99211cc4130b8d 0x80413580b30336 0x8ee2a58231058e 0xd8a05ec11b0179)))) (q (q (q (w 0x324044411b8776 0x103c0cb88368193 0x15ec27584e5082e 0x152c2b282c700b6) (w 0x132a121c34907a6 0x78c0f28247882e 0x92620b842683c7 0x52106c20d0e29)) (q (w 0x5a412085a503a6 0xf3c2a08424802b 0x19cc00a867503b6 0x90633c809f0cbe) (w 0xfb421581db0ce9 0x90418583d30692 0xd7c2bc4241813e 0x1434218848300c6))) (q (q (w 0x11240aa816b0a8e 0x123c14683250eb6 0x1a5c31d869d05b2 0x14fc2f5863d0dd2) (w 0xb7c00842658776 0x1ba434b850b06aa 0xfc42b882648023 0x1a5c351801106d6)) (q (w 0x14fc09785eb0c7a 0x9ae1dd82d9091e 0x14f408485710519 0x3b4125867702aa) (w 0x123c135866d04ee 0x992135c3bb05b2 0x1a5c30786a307e2 0x14fc09785eb0c7a)))))) (q (q (q (q (q (w 0xa32132c3bb05b2 0x92c33b81550a7a 0x994336827701da 0x104c37e426584d6) (w 0x1cda073c42501ce 0x17ac31e86970022 0xb6432f848f0a7e 0xe2135c6730776)) (q (w 0xfa404881170076 0x19dc0bc81090012 0x9dc07682710496 0xeec132826b0cda) (w 0x123c04f867305b2 0xe605c809d0cbe 0xf4c1a485410851 0x2e409686750072))) (q (q (w 0x27c33c82410cd6 0x14f404e840c8073 0x54146866d0cd6 0x56264809f01a2) (w 0x13941d887fd002d 0x14209832b0cee 0x10ac21483fb0806 0x5433983d30692)) (q (w 0x5633c84c9013e 0x39c048c4e501c5 0xd3400d832b0096 0x10ac17b8417081e) (w 0x81c08887cf084a 0xfc0ed86fb013e 0x76c36983cf0202 0xe40fe80150cea)))) (q (q (q (w 0x45a00ac09f0cbe 0x6e07b80ff038a 0xa9201cc56500b5 0x4a202dc5470ac2) (w 0xb641dd84db063e 0x1d92068c169091e 0xd2c31e844b0ae2 0x20c1df81530ca2)) (q (w 0x210433b40e380ce 0xe441c82bd0cda 0x1da434e85650af2 0xecc31d87a90a8e) (w 0x19cc44482b90782 0x21c36940e78cae 0xf8415c40ed83b6 0x38c33a80ed0ce6))) (q (q (w 0x195c33c848f02d2 0x57428240ed802a 0xd2400b81e5082e 0x19dc08482d90ce6) (w 0xcac2b084e51072 0xfa41fd8403000a 0x1b42080c657077e 0x6402582cd0372)) (q (w 0x2411780f500d2 0x9401d803d029a 0x6605c81170226 0x104c01dc2cd0a09) (w 0x14f429f86770cda 0x1a5c374815a80d3 0x1944146863d098e 0x4e40a0804b00d2))))) (q (q (q (q (w 0x1bc03a80810032 0xb642d285930ed2 0x123c0808657077e 0x1d62a084268033) (w 0x19cc1a4848f0202 0xcaa00cc0870032 0x2342138563068a 0x99c0db84131072)) (q (w 0x4431e40818ed2 0x20429d844f0db6 0x68c116821904fe 0x2e4012879b00de) (w 0x123c0808657077e 0x4616c801902aa 0x1d541f8806302b5 0x1a5c37483a701b2))) (q (q (w 0x1944323863d0b36 0x50402584eb00d2 0xb400881310272 0x5ac32b83bf091e) (w 0x21c03a40118032 0x4433980198692 0x4b2008c48f0202 0x2e40088675010e)) (q (w 0x5433c80ed0cd6 0x17a42fc83408023 0x17c41808029062a 0x187c3c883f10b7e) (w 0x13fc29e81190c42 0xb416c828d08a2 0xefc3fe848f02ca 0x164431e40298992)))) (q (q (q (w 0x104c31b40638c8e 0x194429e86770792 0xa4339849b00c6 0xefc3fe85470ed2) (w 0x132424781650cea 0x16243a8878c8053 0x191c31e85bf0dd2 0x19dc182853d0302)) (q (w 0x1da405585370752 0x39c3fe866b0a8e 0x123c0b286731112 0x195c01481db0992) (w 0x126c031855480eb 0x19dc0ca83b90a8e 0x12c20984eb00d2 0xf3409c81410846))) (q (q (w 0x76c03a83490da6 0x440b284c90052 0x5432b8679091e 0x150409b40118cbe) (w 0x139441c81b10cda 0xffc1e3832b0ac2 0x123c1f4837b07f2 0xf2c24f40158cd6)) (q (w 0x34433b86730826 0xaac00a848f0152 0x90c33940298cd6 0x1aa434f80638cda) (w 0x18f433b8309053e 0x188437483a90d76 0xe1c169844d004a 0x542178169091e))))))) (q (q (q (q (q (q (w 0x19d41e7866b0556 0x87403140698052 0xf4421083b50ce2 0x88c1a786770612) (w 0xb4c012856b070a 0x18f43c9844d027e 0x170c2e4868b0d36 0xf3c034806f048a)) (q (w 0x123c00a80290cea 0x10bc155816900ce 0x47c0f240158cd6 0x19dc20980890852) (w 0xeb444483b90692 0x1a6c31e87ab027e 0x91433a85c90d16 0x5432b807d01c6))) (q (q (w 0x5a424782ab0116 0xccc06d40158cd6 0x20e42828563080e 0xf2c2098011025e) (w 0x6dc01983068053 0x1742e38659059e 0x8a413b8745065e 0x104c1e580290cda)) (q (w 0xa633c8011002a 0x19ca019c049048d 0x18f416c839903c6 0x14f41d885550212) (w 0x123c01480638cee 0x4433a83f50cf2 0xd14275805e8053 0xf2c21184250276)))) (q (q (q (w 0x123c01480630826 0x4433a83f50cf2 0x15840c988388053 0x84c33683ff0656) (w 0x29429b848b0192 0x1ae421f815080bf 0x19b433b8673060a 0x7940d2848480c7)) (q (w 0x19b40318033002e 0x4140b1401789ca 0x5c0e388490072 0xffc0a7800509ca) (w 0xa402f8537014a 0x5e33c8011002a 0x1264195851100b5 0x1574112820b0e4e))) (q (q (w 0x11c40c482d109ba 0x122c15782b304c2 0xd3c35986870c16 0x15dc20b85370712) (w 0x19b40978579057a 0xc9c05286fb057e 0xed41de4063879e 0x1144374863d0aaa)) (q (w 0x15e403181650992 0xc9c247866d025e 0x14f415f82d30df6 0xf3c052805f0cee) (w 0x49415a405f8cf2 0x17c0e388490046 0xf3c00b83890d66 0x540148537014a))))) (q (q (q (q (w 0x151200bc6790022 0xcfc2d784290262 0x1c82011c227074e 0x1a5c06a836d0166) (w 0xa6323863d0b36 0xa4328853b00e5 0x19cc1a484290262 0xefc36c86770046)) (q (w 0x149c41c4023891e 0x2cc17d87690756 0x18f406b81d9089e 0xb41d385af0bda) (w 0x17e2098549077e 0xf2421180050045 0x152402f86730692 0x123c36c86770826))) (q (q (w 0x18b2011c3f500fe 0x14142a3866d057a 0x13942a08577026e 0xffc1fc832b0ac2) (w 0x62441e405f8cae 0xe0c03d806f0ce2 0x166c1dc853d005a 0x792031c0bb0c8e)) (q (w 0xd2436984230246 0xaec0318673079a 0x14dc336827f0176 0x191c2cd86570772) (w 0x18e31d869d00be 0xde428282cf03c9 0x155403186730a82 0x19dc24783b90a7a)))) (q (q (q (w 0x5c32b80230cea 0x560088679002a 0x18e09182150289 0xf341a486d30846) (w 0x1a741cc805f002a 0xee42aa863b0c7a 0x19d424786770a7a 0x4400b86570046)) (q (w 0x1840a2405f8cf2 0x158c1fc80fd084a 0xf0c39485430656 0x186209808906ae) (w 0x1c4228879f05b9 0xb40b284c90bca 0x17c1f78673002a 0x18f437486470b36))) (q (q (w 0x19dc1dc853d0aaa 0x44011867500c2 0x19e424780170cae 0x18e03186d2802b) (w 0x1ef403183cd0845 0x4c405b80270862 0x1ba400a83490da6 0x1554323863d0b36)) (q (w 0xee41f483f707de 0x18433b805f0a7a 0x195c0118675091e 0x4633c8011002e) (w 0x132c00ac4eb0075 0xb1c0e58298802f 0x8e2a585650072 0x197a013c4df0071)))))) (q (q (q (q (q (w 0x1b3c21940118022 0xee0e1809f013a 0x26202fc6dd0021 0x8da031c53d0a7e) (w 0x7a2033c4130126 0x1f7c40a4069835e 0x1c605682690a96 0x20b420982850801)) (q (w 0xcd41c48529100e 0x5d4268880f04a2 0x70c1e780a5103e 0x66c08a40758a6e) (w 0x127421684310c32 0x1d6c22483f109a2 0x17c404e83250d46 0x1a7434b86e903aa))) (q (q (w 0x18f4322866b0dae 0x5540b781710c76 0xb641dd828d0aaa 0x13240e18063091a) (w 0xfb4335407b8cf2 0xee03d86730076 0x19cc019c0330e45 0x19e401d83f5010a)) (q (w 0x440e1806300be 0x1c6201dc66d0cea 0x155402183790366 0x19e43398305091a) (w 0xcc021c3b10722 0xec0a181c300c6 0x15ea01dc6750022 0x15242b28839041a)))) (q (q (q (w 0x76c033407b8826 0x16c26940678076 0x18540e882bd0af6 0x19c15385c30d3a) (w 0x1b5c06f80e1043a 0x440e1806300be 0x104c2a48679079e 0x22405985cf060e)) (q (w 0xaf40d3405b8076 0x170c34e86230c2a 0x2cc335821d054e 0x1d2031c6770112) (w 0x1d601d8011103a 0x30c02d806700c6 0x17c33b85490826 0x19e4336803b079e))) (q (q (w 0x1b541d0866a80b7 0xfc0b3860b0536 0xf3c33c81db013e 0x60c03a40638ce6) (w 0x18c37f866b0dae 0x19cc246805b076a 0xf3c02f80110cf2 0x4202dc66d0076)) (q (w 0x15ea02dc05b0066 0xcd430580ef083e 0x14c2598633074a 0x11c02481af059a) (w 0x152c13c80fb0062 0x4401d83cf00b6 0x11240b884c28077 0x1a8c146832503aa))))) (q (q (q (q (w 0xb6424683bf0992 0x60431e86e90d2e 0x12609c8722808f 0x14e1e483490852) (w 0x139427e405b8826 0x100c031c0050656 0x124256406787f6 0x129c1a4837d00ce)) (q (w 0x11c339805b00cf 0x195c336853f0cea 0x19e4008805f0076 0xc7419b832a80b7) (w 0x1da40f7863f039e 0x12042a380730256 0x18f432884a70692 0x16c03f85090c0e))) (q (q (w 0x11c33983bf0992 0x195c336853f0cea 0x19e4008805f0076 0x39c02486d280b7) (w 0x12626481db02de 0x96c17e819b0e31 0xdf428282bd0982 0x6041bc863b0d3a)) (q (w 0xee429f8673060a 0x1372039c6770176 0xbac0cb804b024e 0x4e40a0835b103a) (w 0x1b941c483870c16 0xea403983cd0da6 0x12433585370156 0x195c02f80110cf2)))) (q (q (q (w 0x16c0ed803b0cda 0xffc1fc806280eb 0x105c10b814480c7 0xd2403186d30846) (w 0x18403983cd094e 0x19b432b80110cf2 0x16e03a805b0076 0x19dc29e80670085)) (q (w 0x19d402d803b0022 0xe7c166804c8087 0x12943b483e90e32 0x46433581b3058a) (w 0x1234023845b0a76 0x104c2648675077e 0x11c0298672808f 0x4433c80430826))) (q (q (w 0x16c01d865700be 0x11e2a580688087 0x7da029c2cf0b99 0xbdc1d98345066e) (w 0xe241c68155079a 0x2ac056855100e2 0xee4024866b0a6e 0xec32b80110cee)) (q (w 0x132402181db00b6 0x132024c67900be 0x12420983c3002a 0x10e02181db00b6) (w 0x12601180cf0401 0x19dc1c9855d0ce2 0xefc0b9866b0452 0x14c391404d8cae)))))))) (q (q (q (q (q (q (q (w 0x19ac1148275009a 0x19d432b83bf02e6 0xec02f80110cf2 0x1052026c04300b6) (w 0x1e0c108828f00c6 0x19cc23f815f0692 0x140c02b88730766 0xec32b801102de)) (q (w 0x19e4264804d00b6 0x14e02f8043055a 0x9d412780490209 0xee4029866b0452) (w 0x195c02f80110cee 0x134021805b0076 0x134021803b00c2 0x9ec05c81aa8023))) (q (q (w 0x3fc025403b82ae 0x109a021c0bf01ee 0x4f4021404985d2 0x9c082401b8036) (w 0x1361168008804f 0x94a029c09f03a5 0xf8a02bc17f014e 0x158c20783f906b2)) (q (w 0x4202dc0110a66 0x14d4008405f85ce 0x19e0c2801080c7 0x42034c4a30021) (w 0x1244008407389ae 0x20621d801080eb 0x42042c43d0021 0x1184008408788a6)))) (q (q (q (w 0x22e22f80108113 0x42046c4590021 0x1354008409388aa 0x2b617680108133) (w 0x4205bc4a10021 0x63c00840c382fa 0x33e0c380108193 0x42068c1770021)) (q (w 0x11ec00840d9899e 0x37e3e0801081b7 0x42070c1e70021 0x209c00840e38dce) (w 0x3b63dc801081cf 0x42077c51f0021 0xbbc00840f583e6 0x3f6380801081ef))) (q (q (w 0x4207fc6430021 0x2194008410185ea 0x45643580108227 0x4208bc6a70021) (w 0x1e8c00841198466 0x4961a180108247 0x42066c0cd0021 0xac400841278cde)) (q (w 0x4ae30e80108253 0x42096c4950021 0x1364008413d8872 0x2860508010827f) (w 0x420a0c38b0021 0x11dc008414586e6 0x13e0278010829b 0x420a7c51d0021))))) (q (q (q (q (w 0x70400841518b96 0x55e198801082a7 0x42062c0c50021 0x139c008415b85c2) (w 0x58e0bd801082bf 0x420b2c45d0021 0x62c00841678506 0x5ae0f8801082d3)) (q (w 0x420b6c16d0021 0x83c008416f836a 0x5ce1cd801082e3 0x420bac2ff0021) (w 0xb040084177840a 0x5ee0f0801082f3 0x420bec3810021 0x6ec008417f8976))) (q (q (w 0x124c01683108023 0x11407541818bd6 0x4540288389100e 0x4f43b4819e808b) (w 0x55c34440eb8a8e 0x3ac28a813d0ed2 0x4940a7828a81d7 0x1da409680eb0692)) (q (w 0x43604a810c81d7 0x9fc3cd80e30345 0x2540b5411580c6 0x3a40944095845e) (w 0x452074c3fb0806 0x22208ac1690172 0x1e2a092c0ad02da 0x2fc00d41298816)))) (q (q (q (w 0x1b8410081048037 0x9dc11480630182 0x1640608126825b 0x63419540599092) (w 0xd64425816702f6 0x4f6028838d0a56 0x2dc08081250011 0x15c004414f80e6)) (q (w 0x254031852d010a 0x17e02f833c80af 0x2c2042c1630245 0x4d43d2401f803e) (w 0xe426f8036826b 0x181428241578a1a 0x97436482bd0a16 0xf7c34e862304b2))) (q (q (w 0x1a7c17e83b50c76 0x58e07584870a76 0x3426f85410a09 0x31c101416781d6) (w 0x37407540c78796 0x4a609487ec81bb 0xac0d4811d0529 0x2ec2f784c1073a)) (q (w 0x6b405d82208057 0x664243853b05fa 0x25c09e40bb81d6 0x2e402b4085810a) (w 0xb4c042407580ea 0x173c33b82fd0302 0x76c18388890ce6 0x1cc29d865702f2)))))) (q (q (q (q (q (w 0x1ea042c0eb0cbe 0x4c42568427069a 0x19cc33880f30eaa 0xdec04180190d4a) (w 0x1aec31d81990cd6 0x19d432886470b36 0x3ac29d84890cae 0x168c07980488033)) (q (w 0x22c33980e902de 0x2dc11481a3014e 0x1d408a811300ae 0x66400c81690172) (w 0x21433a86510c76 0x9436e865f0912 0x3ac039853b0cae 0x12611d86708033))) (q (q (w 0x122433582810f9a 0x195c32f88290cda 0x20b409e407b81d6 0x57c0b481230832) (w 0x60435d82d300f6 0x155417e863b0c8e 0x18444486730cee 0x14ec32b805102f2)) (q (w 0x3ac32f848900e6 0xc5c3c3867280c3 0x152420980e1016e 0x19ac33b82d3069e) (w 0xda4083837106da 0x18f42cd869707ea 0xefc03f86510c8e 0x197c24480610cea)))) (q (q (q (w 0x14ec32b80190dba 0x52c0eb401981d6 0x14ec05d802a80c3 0x18ec0cc82fd090e) (w 0x222015c0eb089e 0x1ee02880ed0882 0x84439182e90491 0xb4c187833f010b)) (q (w 0x19dc17e848700f6 0x5e433983070b9e 0xe3203dc0eb03b6 0x56c29880970126) (w 0xcac2b183590232 0x1a403d809901b2 0x195c0bc888900a2 0x12203dc1db0a96))) (q (q (w 0x195c3358281053a 0x126075865f090e 0x102404584ef0aed 0xd6c0a28397024e) (w 0xe1c295834f0a4e 0xb4c02480ab071a 0x76c03d865f0302 0xbf431d80510a76)) (q (w 0x152c22786450be2 0x173c33b802b0cda 0x5e44448673060e 0x12607586570032) (w 0x1f3411f81570ce1 0x113c32386bb00fa 0x19c038407b81d6 0xd84013811280e3))))) (q (q (q (q (w 0x36c091842d0832 0x20aa013c0eb00a2 0x212c298838d0ac2 0x21c06180c900b6) (w 0x14406f8027015e 0x8a42a586771112 0x173c038865f005a 0x195c0bc8673060e)) (q (w 0x10641c6402781d6 0xcac2b1835902b6 0x9c03b809901b2 0x1c432f818105a6) (w 0x124156807b0cd6 0x17c4015866d0a96 0x18ec32282fd0c46 0x19cc2e7844f0cee))) (q (q (w 0x1440bc83071112 0x3ac00c853b0cae 0xae1a48084804f 0x3cc34c87a10f09) (w 0x18ec32381990d76 0x20c01586730e9e 0x195c335837b03ea 0x682016c0eb0cea)) (q (w 0x19da015c02b02fa 0xdc112825f04c6 0x94c26f866d033a 0x68c2bb82bd019a) (w 0x1494295852d0af6 0x2340738101085a 0x1a7403380630a76 0x3ac33a874f0c76)))) (q (q (q (w 0x13c41748394806f 0x19da024c07709d6 0x4dc41c866d0fea 0x26419585630092) (w 0x18ec0cc80f3006e 0xac33983070e9e 0xb4031804f00ce 0x19d400c865700d2)) (q (w 0x822015c0eb004e 0x100c02f402d881e 0x77402a802d0656 0x2dc27e84e509d6) (w 0x13ac174402d8692 0x158c2078137084e 0x1404c80d90656 0x4da016c349005a))) (q (q (w 0x48201bc4e50ac2 0xd74195404987f6 0x12b41a683450196 0xba401b8049084e) (w 0x19cc18380f3002a 0x18ec2a58199005a 0x122405a85550cda 0x6429d802b0cbe)) (q (w 0x9c33a8657077e 0x734139402b81d6 0x19b410d854b04da 0x47c33b83210d62) (w 0x108c21383c90262 0xefc391841702ba 0x19ac1a486570cea 0x15ea016c0eb06f6))))))) (q (q (q (q (q (q (w 0x2dc073872302ba 0x4a02dc0eb0692 0x142431e865109e6 0x158c207805b097e) (w 0x13c033817d0656 0xefc29d802d00c6 0x3ac32b867500fe 0xa409884288027)) (q (w 0x19dc2a584130792 0x2d42aa86d90cda 0xd24009865f0912 0x195c03f83bf0a76) (w 0x4e075867507ea 0x11ac23781fb0b3d 0x35c06a830d0266 0x142c2f083ab0166))) (q (q (w 0xdb426684c5069e 0x104c09a83710aa6 0x166c34b85090a92 0x191c31e86770c46) (w 0x121c3a786d90c76 0xfd40098673060e 0x19d41df802b00fe 0x14ec32b8019004e)) (q (w 0x66069801381d6 0x3ac32f81410ce5 0x1340b840278026 0x4c0a6815304f6) (w 0x3dc3e1402981d6 0x122c1e7817502a2 0x2022015c01300a2 0xc1c0138487068e)))) (q (q (q (w 0x197c0aa800f0282 0x3ac0098051079e 0xc413c8046805b 0x33c016866d0d8e) (w 0xb600983cf0cbe 0x197c01680690055 0x1a7c33b402b8cd6 0x166434585cf0c7a)) (q (w 0x1bc01f80fb0cda 0xc1c013866b0056 0x4c075865f0282 0x1acc1d48044804f) (w 0xae00983cf00a2 0x150c016c1630ced 0x137c01583ff0656 0x95c00681a504fa))) (q (q (w 0x14424580270386 0x4c07581790ce6 0xe5c20480368057 0xe1c1c480f7069e) (w 0x3ac028848b079e 0x18406d40318026 0x24400884bd0a82 0x139401b80810072)) (q (w 0xffc195854b0ac2 0x1b2c33b8031000a 0xc1c339802b0cda 0x4c028848b02f2) (w 0x173c016400581d6 0x3ac00681a509be 0x77c0cd812a8023 0x1a94286867108de))))) (q (q (q (q (w 0x188c35d823f0bfe 0xbf434f863b0c8e 0x19b436586c70cee 0x5e418386730022) (w 0x14ec1e78051001e 0x1bc01384890cd6 0x2bc20280a3007e 0x1600980eb000a)) (q (w 0x1405280290cbd 0x4bc0b1400f8026 0x162008c0eb034a 0x19dc008866d0a96) (w 0x1405283cf0b9e 0x5e4339830700a2 0x1600780eb0026 0x2dc092400f8cea))) (q (q (w 0xaf4223402780e6 0x19b40bb81670c76 0x3ac039866b0cbe 0xae36e8029801e) (w 0x425783670635 0x1a94143828903f2 0x3c4338821f0aba 0x4440ac8079017e)) (q (w 0x27c01e81d30136 0x9c33983bb0236 0x1aec31d85d90016 0x5dc31e864d0c8e) (w 0x4c00780730912 0x2f43c5400181d6 0x1a9433b83af05fa 0x6c0798671018e)))) (q (q (q (w 0x1c2c1b183070ce6 0x51c0b7813b076e 0x1aec00080090d8e 0x18ec323863d0332) (w 0xdec335865f02ee 0x1b7412b80730a76 0x3ac00c800f0056 0x10a000c0050026)) (q (w 0x8e2005c231042a 0x4a00dc0130796 0x2b41a9402783c6 0xb6009802f07a6) (w 0x19dc1eb82fd0251 0x18441a283cb0656 0x3cc11e8427084a 0x191c04f81990d76))) (q (q (w 0xeec3a783f30c76 0x9408b802d0ce6 0x19b410e853b019e 0xb600980eb001e) (w 0xd421184130611 0x4c075834907a6 0xc401280fc8063 0xb40bf800901a2)) (q (w 0xc6002800100d2 0x19b401885f70cbd 0x433581f506f6 0x4a018c00501d6) (w 0x4ec07240338066 0x2401782110e46 0xbe0098279018a 0xfb420980a90ced)))))) (q (q (q (q (q (w 0x4c007830b002e 0x19c426f8376802f 0x87c311840908d6 0xd441cb82fd0a1a) (w 0x136c33b85b50c76 0xc1c339801b0776 0x122401cc54b002e 0x19ac0fa802f0cbe)) (q (w 0x3ac01880010a76 0x1d3c1f64001801e 0xb434580b10c7a 0x1a436e81f50d32) (w 0x19b41bd800100de 0x4c00780eb0cd6 0x374014402d800a 0x19b4016865f0912))) (q (q (w 0x922014c0eb0cd6 0x6bc39184f90276 0x7c01086650112 0x9e4062808f0012) (w 0xa41bd800100d2 0x19ca00fc0050026 0x19c4013800b0236 0x2e007806f0d4a)) (q (w 0x8600982ab00a5 0x191c31e86bb0015 0x2e007807302ee 0x1a2c339863d09b5) (w 0x2c0b08245002e 0x7c32f84890042 0x1bc1bd866b0052 0x14075800f0002)))) (q (q (q (w 0xd14036804a8003 0x109c275800b869a 0x3cc292852d0aee 0x66407780fd02ea) (w 0x27c047863b02aa 0xfcc3a780251012 0xcc33984870776 0x400380030cda)) (q (w 0x3c00980690cd6 0x192001c00501d6 0x19341368671057a 0x152c10085d90d76) (w 0x155431d86470c7a 0x641d8853b0152 0x7ac36e80eb001e 0x9e41c88309006a))) (q (q (w 0xc06082350286 0x19ac1bd80010042 0xe00280eb0026 0x19ac33680dd0055) (w 0x3ac001865f0912 0x540058426802f 0x3cc04f808f006e 0x66401386730236)) (q (w 0x1cc0bb863b0c7a 0x3c0098235000e 0x122400b803901d6 0x19ac001865f0042) (w 0x3ac000853b06f6 0x3aa000c005001e 0x9dc00940038912 0x2e1fa800e800f))))) (q (q (q (q (w 0x3aa00ac1a501d5 0xeec0074017860e 0x7e29d80ea8033 0x3a010c46701d5) (w 0xd4400740258762 0xae12a80ea8053 0x3aa016c6d9001d 0x6fc075402f8aae)) (q (w 0xce00280fc8063 0x1aa01ac7ed001d 0x1740094037800a 0xf618480ea8073) (w 0xfe00981bd01d5 0x4a021c13f0025 0xf4c00940458142 0x12e0a68012808f))) (q (q (w 0x136009815301d5 0x4a002c0050039 0x42c075401d8cb2 0x1462658012809f) (w 0x4a006c00d01d5 0x27c00940539092 0x16e04e801280b3 0x3a02ec3b7001d)) (q (w 0xec009400f8212 0x17e04d80128077 0x19da009c12d0025 0x10a41d583ad001e) (w 0xca41f481030e92 0x13ec0f6805f021e 0x7240f281ff0272 0xbc00282d30012)))) (q (q (q (w 0x53c03a808b002e 0x5cc07a803b00e6 0x14bc2918057012a 0x16c03180b904a6) (w 0x4aa002c00102d2 0x7400381df0062 0x18c11580f5049a 0xaf4015401d82d2)) (q (w 0x18ec34e822502ce 0x9c33980190bd6 0x7c000801d0ce2 0x19da00cc6dd0cbe) (w 0x14c00d806f005a 0x9c00b80190cda 0x140b480630016 0x436e865f0006))) (q (q (w 0xcac2088050800b 0xcc0b282110e46 0x1a40ba804d02fe 0x4031804b00ce) (w 0x100c02a8040802f 0x3fc07c810d021e 0x141158149008a 0x6602c800100b6)) (q (w 0xa401a80210321 0x141420484130cee 0x1a740cc825d057a 0x89400f85550c76) (w 0x150c024401b89be 0x6c012805d0cee 0x164001800d002a 0xfa00ac0190ce2))))))))) (q (q (q (w 0x14c06180090a96 0x197c00a866d0086 0x402d801700c6 0xd240238318802b) (w 0x3c33982d3016e 0xf433b80250022 0x13c338400f8006 0x20e42828565057a)) (q (w 0x3426f800f0826 0x14c2001c003000a 0x15940118039006e 0x5fc0718105058e) (w 0x10c009854b0012 0xc33680070452 0x4031865f0016 0xa8017000a))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h88 h96 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u62 (R u60 Z3265 60) 62) 64)
  have u48 := (R u64 (R u62 (R u60 Z3276 60) 62) 64)
  have u32 := (R u64 (R u62 (R u60 Z3277 60) 62) 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u112 := (R (R (R Z4072 u32 32) u48 48) u96 96)
  have u127 := (R (R (R Z4078 u32 32) u63 63) u96 96)
  have good : Claims4 f s2480901 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u88 (R u71 Z1161 71) 88),(R u112 Z2368 112),Z3712⟩,⟨Z455,(R (R Z1446 u96 96) u124 124),(R u60 Z2649 60),Z4109⟩,⟨(R Z647 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z2921 57),(R Z647 u69 69)⟩,⟨Z903,Z2162,(R u127 Z3263 127),Z903⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1244 57),(R u112 Z2472 112),Z3783⟩,⟨Z480,(R u62 Z1507 62),(R u120 Z2685 120),Z480⟩,⟨(R u71 Z739 71),Z1869,(R u121 Z2937 121),(R u71 Z739 71)⟩,⟨Z922,Z2217,Z3385,Z922⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1312 u28 28) u58 58),(R u121 Z2529 121),Z3861⟩,⟨Z522,Z1565,(R u62 Z2758 62),Z522⟩,⟨(R u112 Z799 112),(R (R (R Z2035 u39 39) u48 48) u56 56),(R u57 Z3013 57),(R u112 Z799 112)⟩,⟨(R Z969 u67 67),(R u60 Z2243 60),Z3524,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1365 u28 28),Z2593,Z3987⟩,⟨Z578,(R Z1734 u33 33),(R (R (R Z2830 u39 39) u56 56) u63 63),Z578⟩,⟨Z875,(R u121 Z2109 121),(R u127 (R u121 Z3142 121) 127),Z875⟩,⟨Z1056,(R u101 Z2317 101),Z3620,Z1056⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1169 71),Z2382,Z3721⟩,⟨Z460,Z1472,(R u60 Z2656 60),Z460⟩,⟨Z684,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z684⟩,⟨Z907,Z2166,Z3322,Z907⟩⟩,⟨⟨Z158,(R u121 Z1265 121),(R (R u112 Z2486 112) u128 128),Z3792⟩,⟨Z484,(R u62 Z1518 62),(R Z2697 u124 124),Z484⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),(R u121 Z2941 121),(R u71 Z746 71)⟩,⟨Z935,Z2221,Z3412,Z935⟩⟩,⟨⟨(R u71 Z330 71),Z1331,(R Z2562 u58 58),Z3866⟩,⟨Z529,(R u127 Z1594 127),(R u62 Z2771 62),Z529⟩,⟨(R u65 Z840 65),(R u120 (R u112 Z2054 112) 120),(R u127 (R u121 Z3037 121) 127),(R u65 Z840 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R u112 Z2254 112),Z3568,(R (R Z995 u24 24) u28 28)⟩⟩,⟨⟨(R u65 Z424 65),Z1388,Z2610,(R (R Z4002 u32 32) u96 96)⟩,⟨Z595,Z1752,(R u120 Z2839 120),Z595⟩,⟨Z879,Z2126,(R u121 Z3150 121),Z879⟩,⟨(R Z1072 u69 69),Z2329,Z3645,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 (R u88 Z1215 88) 120),(R u112 Z2412 112),Z3753⟩,⟨Z469,Z1495,Z2663,Z469⟩,⟨Z700,Z1842,(R (R u57 Z2929 57) u58 58),Z700⟩,⟨Z911,Z2170,Z3328,Z911⟩⟩,⟨⟨Z184,(R u121 Z1274 121),(R u57 Z2493 57),Z3830⟩,⟨Z491,Z1532,(R u37 Z2712 37),Z491⟩,⟨Z758,(R u101 Z1932 101),(R u121 Z2945 121),Z758⟩,⟨Z950,(R u60 Z2226 60),Z3439,Z950⟩⟩,⟨⟨(R u7 Z343 7),Z1338,(R Z2567 u58 58),Z3876⟩,⟨(R Z545 u67 67),(R Z1600 u96 96),(R u120 Z2783 120),(R Z545 u67 67)⟩,⟨(R u65 Z849 65),(R u57 Z2067 57),(R u121 Z3041 121),(R u65 Z849 65)⟩,⟨Z1004,Z2264,Z3574,Z1004⟩⟩,⟨⟨Z441,Z1392,Z2619,(R (R Z4050 u32 32) u96 96)⟩,⟨Z599,Z1756,(R u120 Z2888 120),Z599⟩,⟨Z883,(R Z2143 u58 58),(R u62 Z3178 62),Z883⟩,⟨Z1083,(R u62 Z2346 62),Z3658,Z1083⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R u88 Z1229 88) u96 96),(R u127 Z2427 127),Z3776⟩,⟨Z476,Z1499,Z2677,Z476⟩,⟨(R u7 Z710 7),Z1865,(R u121 Z2933 121),(R u7 Z710 7)⟩,⟨Z916,Z2193,Z3337,Z916⟩⟩,⟨⟨(R Z190 u67 67),(R u121 Z1280 121),(R u121 Z2516 121),Z3854⟩,⟨Z499,(R (R Z1550 u96 96) u126 126),(R u101 Z2734 101),Z499⟩,⟨(R u112 Z788 112),(R u101 Z1938 101),Z2999,(R u112 Z788 112)⟩,⟨Z961,(R u60 Z2233 60),Z3508,Z961⟩⟩,⟨⟨(R u71 Z365 71),Z1355,Z2589,Z3955⟩,⟨(R Z571 u28 28),Z1726,(R u120 Z2795 120),(R Z571 u28 28)⟩,⟨Z866,(R u121 Z2096 121),(R u62 (R u57 Z3110 57) 62),Z866⟩,⟨(R Z1046 u5 5),(R u101 Z2304 101),Z3589,(R Z1046 u5 5)⟩⟩,⟨⟨Z450,Z1428,Z2644,(R (R Z4073 u32 32) u96 96)⟩,⟨Z631,(R Z1763 u97 97),(R u120 (R u88 Z2901 88) 120),Z631⟩,⟨Z895,Z2157,(R (R u127 Z3259 127) u128 128),Z895⟩,⟨(R u7 Z1143 7),(R u112 Z2356 112),Z3691,(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u88 (R u71 Z1163 71) 88),(R u112 Z2370 112),Z3713⟩,⟨Z456,Z1447,Z2650,Z4134⟩,⟨(R Z651 u69 69),Z1799,(R u57 Z2922 57),(R Z651 u69 69)⟩,⟨Z904,Z2163,Z3317,Z904⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),(R (R u112 Z2482 112) u128 128),Z3784⟩,⟨Z481,(R u62 Z1509 62),(R u120 Z2686 120),Z481⟩,⟨(R u71 Z740 71),Z1870,(R u121 Z2938 121),(R u71 Z740 71)⟩,⟨Z924,Z2218,Z3386,Z924⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1313 u58 58),(R u121 Z2532 121),Z3862⟩,⟨Z523,(R (R Z1577 u32 32) u63 63),Z2760,Z523⟩,⟨(R u112 Z802 112),(R u120 Z2049 120),(R u57 Z3014 57),(R u112 Z802 112)⟩,⟨Z970,(R u112 Z2250 112),Z3563,Z970⟩⟩,⟨⟨(R u1 Z389 1),(R Z1366 u28 28),Z2594,Z3991⟩,⟨Z583,(R Z1735 u33 33),(R u120 Z2833 120),Z583⟩,⟨Z876,(R Z2112 u97 97),(R u127 (R u121 Z3143 121) 127),Z876⟩,⟨Z1058,(R u101 Z2320 101),Z3632,Z1058⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1172 71),(R (R (R Z2406 u39 39) u48 48) u63 63),Z3722⟩,⟨Z461,Z1483,Z2657,Z461⟩,⟨Z690,Z1818,(R u57 Z2926 57),Z690⟩,⟨Z908,Z2167,Z3323,Z908⟩⟩,⟨⟨Z159,(R u121 Z1268 121),(R (R u112 Z2487 112) u128 128),Z3822⟩,⟨Z485,(R u62 Z1519 62),Z2700,Z485⟩,⟨(R u71 Z748 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2942 121),(R u71 Z748 71)⟩,⟨Z944,Z2222,Z3417,Z944⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1335,(R Z2563 u58 58),Z3868⟩,⟨Z538,(R u127 Z1595 127),Z2772,Z538⟩,⟨(R u65 Z843 65),(R u112 Z2055 112),(R u127 (R u121 Z3038 121) 127),(R u65 Z843 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R u112 Z2256 112),Z3569,(R (R Z996 u24 24) u28 28)⟩⟩,⟨⟨(R u65 Z431 65),Z1389,Z2615,(R (R Z4019 u32 32) u96 96)⟩,⟨Z596,Z1753,(R u127 (R u120 Z2841 120) 127),Z596⟩,⟨Z880,(R Z2138 u58 58),(R u64 (R u62 Z3160 62) 64),Z880⟩,⟨(R Z1073 u69 69),(R u62 Z2335 62),Z3651,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u120 (R u88 Z1221 88) 120),(R u127 (R u112 Z2414 112) 127),Z3756⟩,⟨Z470,Z1496,(R u60 Z2667 60),Z470⟩,⟨Z701,Z1843,(R u121 Z2930 121),Z701⟩,⟨Z912,Z2174,Z3331,Z912⟩⟩,⟨⟨Z185,(R u121 Z1276 121),(R u57 Z2497 57),Z3833⟩,⟨Z493,Z1534,(R u37 Z2719 37),Z493⟩,⟨Z759,(R u101 Z1933 101),(R u121 Z2980 121),Z759⟩,⟨Z952,Z2227,Z3458,Z952⟩⟩,⟨⟨(R u71 Z361 71),Z1339,Z2571,Z3877⟩,⟨Z546,Z1712,Z2786,Z546⟩,⟨Z859,(R u57 Z2070 57),(R u64 (R u60 Z3058 60) 64),Z859⟩,⟨(R u88 Z1008 88),(R u112 Z2267 112),Z3577,(R u88 Z1008 88)⟩⟩,⟨⟨Z443,Z1393,Z2641,(R (R Z4067 u32 32) u96 96)⟩,⟨Z602,Z1758,(R u120 (R u88 Z2889 88) 120),Z602⟩,⟨Z891,Z2145,(R u62 (R Z3183 u58 58) 62),Z891⟩,⟨(R u88 Z1113 88),Z2347,Z3663,(R u88 Z1113 88)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1235,(R u112 Z2462 112),Z3778⟩,⟨Z477,Z1500,(R u120 Z2679 120),Z477⟩,⟨(R u7 Z723 7),Z1866,(R u121 Z2934 121),(R u7 Z723 7)⟩,⟨Z917,Z2194,Z3339,Z917⟩⟩,⟨⟨Z287,Z1288,(R u121 Z2519 121),Z3858⟩,⟨Z503,(R (R Z1552 u96 96) u126 126),(R u101 Z2742 101),Z503⟩,⟨(R u112 Z791 112),(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60),(R u112 Z791 112)⟩,⟨(R Z964 u67 67),(R u60 Z2237 60),Z3509,(R Z964 u67 67)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z1362 u28 28),Z2590,(R (R Z3965 u32 32) u96 96)⟩,⟨(R Z572 u28 28),Z1727,Z2798,(R Z572 u28 28)⟩,⟨Z868,(R u121 Z2100 121),(R u62 (R u57 Z3111 57) 62),Z868⟩,⟨Z1050,(R u101 Z2307 101),Z3591,Z1050⟩⟩,⟨⟨Z451,Z1434,Z2645,(R (R Z4074 u32 32) u96 96)⟩,⟨Z635,Z1765,(R u120 (R u88 Z2904 88) 120),Z635⟩,⟨Z897,Z2159,(R (R u127 Z3260 127) u128 128),Z897⟩,⟨(R u7 Z1148 7),(R u112 Z2359 112),Z3707,(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u88 (R u71 Z1165 71) 88),Z2373,Z3716⟩,⟨Z458,Z1469,Z2651,Z4142⟩,⟨Z652,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2923 57),Z652⟩,⟨Z905,Z2164,Z3319,Z905⟩⟩,⟨⟨Z141,(R u57 Z1248 57),(R (R u112 Z2484 112) u128 128),Z3786⟩,⟨Z482,(R u62 Z1510 62),Z2689,Z482⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2939 121),(R u71 Z742 71)⟩,⟨Z926,Z2219,Z3388,Z926⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1314 u28 28) u58 58),Z2541,Z3863⟩,⟨Z525,Z1591,(R u62 Z2762 62),Z525⟩,⟨(R Z805 u96 96),(R u120 (R u112 Z2051 112) 120),(R u57 Z3015 57),(R Z805 u96 96)⟩,⟨(R (R Z992 u24 24) u28 28),Z2251,Z3564,(R (R Z992 u24 24) u28 28)⟩⟩,⟨⟨(R u1 Z392 1),Z1372,Z2597,Z3993⟩,⟨Z593,Z1749,(R u127 (R u120 Z2834 120) 127),Z593⟩,⟨Z877,Z2117,(R u127 (R u121 Z3144 121) 127),Z877⟩,⟨Z1062,(R u101 Z2322 101),Z3641,Z1062⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1175 71),(R u112 Z2409 112),Z3724⟩,⟨Z462,Z1489,(R u60 Z2661 60),Z462⟩,⟨Z697,Z1822,(R u57 Z2927 57),Z697⟩,⟨Z909,Z2168,Z3325,Z909⟩⟩,⟨⟨Z161,(R u121 Z1270 121),Z2488,Z3823⟩,⟨Z486,(R u62 Z1520 62),(R u37 Z2703 37),Z486⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),(R u121 Z2943 121),(R u71 Z749 71)⟩,⟨Z945,Z2223,Z3424,Z945⟩⟩,⟨⟨Z334,Z1336,(R Z2565 u58 58),Z3874⟩,⟨(R Z540 u67 67),(R u127 Z1597 127),(R u62 Z2773 62),(R Z540 u67 67)⟩,⟨(R u65 Z845 65),(R u120 (R u112 Z2057 112) 120),(R u121 Z3039 121),(R u65 Z845 65)⟩,⟨(R u88 Z1001 88),(R u112 Z2260 112),Z3570,(R u88 Z1001 88)⟩⟩,⟨⟨Z436,Z1390,Z2616,(R (R Z4035 u32 32) u96 96)⟩,⟨Z597,Z1754,(R u127 Z2847 127),Z597⟩,⟨Z881,(R Z2140 u58 58),(R u64 (R u62 Z3172 62) 64),Z881⟩,⟨(R Z1075 u69 69),Z2336,Z3653,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 (R u88 Z1224 88) 120),(R u112 Z2415 112),Z3763⟩,⟨Z472,Z1497,(R u120 Z2674 120),Z472⟩,⟨Z702,Z1844,(R u121 Z2931 121),Z702⟩,⟨Z914,Z2179,Z3333,Z914⟩⟩,⟨⟨Z187,(R u121 Z1277 121),(R u57 Z2499 57),Z3835⟩,⟨Z496,Z1543,(R u101 Z2729 101),Z496⟩,⟨Z769,(R u101 Z1936 101),(R u121 Z2981 121),Z769⟩,⟨Z954,(R u60 Z2231 60),Z3469,Z954⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z1340,Z2573,Z3881⟩,⟨(R Z569 u28 28),Z1723,(R u120 Z2791 120),(R Z569 u28 28)⟩,⟨Z864,(R u57 Z2074 57),(R u60 (R (R Z3076 u28 28) u58 58) 60),Z864⟩,⟨Z1020,(R Z2273 u124 124),Z3578,Z1020⟩⟩,⟨⟨Z444,Z1422,Z2642,(R (R Z4070 u32 32) u96 96)⟩,⟨Z626,(R Z1760 u97 97),(R u120 (R u88 Z2892 88) 120),Z626⟩,⟨Z892,Z2148,(R u127 Z3257 127),Z892⟩,⟨Z1127,(R u62 Z2348 62),Z3665,Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R u112 Z2463 112),Z3780⟩,⟨Z478,Z1505,(R u120 Z2680 120),Z478⟩,⟨(R u7 Z725 7),Z1867,(R u121 Z2935 121),(R u7 Z725 7)⟩,⟨Z919,Z2195,Z3382,Z919⟩⟩,⟨⟨Z290,(R (R Z1310 u28 28) u58 58),(R u121 Z2523 121),Z3859⟩,⟨(R Z514 u3 3),Z1553,Z2748,(R Z514 u3 3)⟩,⟨Z795,Z1957,(R u60 (R u57 Z3002 57) 60),Z795⟩,⟨(R Z966 u67 67),Z2238,Z3512,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1363 u28 28),Z2591,Z3982⟩,⟨Z573,Z1728,(R Z2804 u126 126),Z573⟩,⟨Z869,(R u121 Z2102 121),(R u62 (R u57 Z3112 57) 62),Z869⟩,⟨Z1051,(R u101 Z2310 101),Z3608,Z1051⟩⟩,⟨⟨Z452,(R (R Z1442 u96 96) u124 124),Z2646,Z4105⟩,⟨Z638,Z1773,(R (R u120 Z2906 120) u128 128),Z638⟩,⟨Z899,Z2160,(R (R u127 Z3261 127) u128 128),Z899⟩,⟨(R u7 Z1149 7),Z2362,Z3708,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1167 71),(R Z2380 u126 126),Z3718⟩,⟨Z459,Z1470,(R u60 Z2655 60),Z459⟩,⟨Z675,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2924 57),Z675⟩,⟨Z906,Z2165,Z3321,Z906⟩⟩,⟨⟨Z155,(R u57 Z1251 57),(R (R u112 Z2485 112) u128 128),Z3789⟩,⟨Z483,Z1517,(R u120 Z2692 120),Z483⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),(R u121 Z2940 121),(R u71 Z745 71)⟩,⟨Z932,Z2220,Z3390,Z932⟩⟩,⟨⟨(R u71 Z321 71),Z1322,Z2553,Z3864⟩,⟨Z526,(R u127 Z1592 127),(R u62 Z2770 62),Z526⟩,⟨Z811,(R u112 Z2052 112),(R u127 (R u121 Z3036 121) 127),Z811⟩,⟨(R Z994 u28 28),Z2253,Z3566,(R Z994 u28 28)⟩⟩,⟨⟨(R u65 Z415 65),Z1384,Z2606,Z3994⟩,⟨Z594,Z1750,(R u127 (R u120 Z2837 120) 127),Z594⟩,⟨Z878,Z2124,(R u121 Z3149 121),Z878⟩,⟨(R Z1070 u69 69),Z2325,Z3644,(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 (R u88 Z1212 88) 120),(R u127 (R u112 Z2411 112) 127),Z3752⟩,⟨Z467,Z1494,(R u60 Z2662 60),Z467⟩,⟨Z699,Z1839,(R u57 Z2928 57),Z699⟩,⟨Z910,Z2169,Z3327,Z910⟩⟩,⟨⟨Z181,(R u121 Z1271 121),(R u57 Z2490 57),Z3824⟩,⟨Z487,Z1531,(R u37 Z2710 37),Z487⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),(R u121 Z2944 121),(R u71 Z751 71)⟩,⟨Z948,Z2225,Z3433,Z948⟩⟩,⟨⟨(R u7 Z341 7),Z1337,(R Z2566 u58 58),Z3875⟩,⟨(R Z541 u67 67),(R u127 Z1598 127),(R u120 Z2780 120),(R Z541 u67 67)⟩,⟨(R u65 Z847 65),Z2064,(R u121 Z3040 121),(R u65 Z847 65)⟩,⟨(R u88 Z1002 88),(R u112 Z2262 112),Z3572,(R u88 Z1002 88)⟩⟩,⟨⟨Z440,Z1391,Z2618,Z4045⟩,⟨Z598,Z1755,(R u120 Z2886 120),Z598⟩,⟨Z882,(R Z2141 u58 58),(R u64 (R u62 Z3173 62) 64),Z882⟩,⟨Z1076,(R u62 Z2339 62),Z3656,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 (R u88 Z1227 88) 120),(R u127 (R u112 Z2418 112) 127),Z3775⟩,⟨Z473,Z1498,Z2676,Z473⟩,⟨Z704,Z1852,(R u121 Z2932 121),Z704⟩,⟨Z915,Z2191,Z3335,Z915⟩⟩,⟨⟨(R Z188 u67 67),(R u121 Z1279 121),(R u57 Z2503 57),Z3841⟩,⟨Z497,(R (R Z1548 u96 96) u126 126),(R u101 Z2732 101),Z497⟩,⟨(R (R Z782 u32 32) u48 48),(R u101 Z1937 101),(R u121 Z2982 121),(R (R Z782 u32 32) u48 48)⟩,⟨Z958,Z2232,Z3471,Z958⟩⟩,⟨⟨(R u71 Z364 71),Z1341,Z2588,(R (R Z3945 u32 32) u96 96)⟩,⟨(R Z570 u28 28),Z1724,(R u120 Z2792 120),(R Z570 u28 28)⟩,⟨Z865,(R u121 Z2093 121),Z3105,Z865⟩,⟨Z1032,Z2276,Z3579,Z1032⟩⟩,⟨⟨Z447,Z1423,Z2643,(R (R Z4071 u32 32) u96 96)⟩,⟨Z628,(R Z1761 u97 97),(R u120 (R u88 Z2898 88) 120),Z628⟩,⟨Z894,Z2150,(R (R u127 Z3258 127) u128 128),Z894⟩,⟨Z1129,(R u62 Z2349 62),Z3670,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R u112 Z2465 112),Z3782⟩,⟨Z479,Z1506,Z2683,Z479⟩,⟨(R u71 Z736 71),Z1868,(R u121 Z2936 121),(R u71 Z736 71)⟩,⟨Z921,Z2205,Z3384,Z921⟩⟩,⟨⟨Z293,(R (R Z1311 u28 28) u58 58),(R u121 Z2525 121),Z3860⟩,⟨Z520,Z1564,Z2753,Z520⟩,⟨(R u112 Z797 112),Z2011,(R u60 (R u57 Z3003 57) 60),(R u112 Z797 112)⟩,⟨(R Z968 u67 67),(R u60 Z2239 60),Z3515,(R Z968 u67 67)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z1364 u28 28),Z2592,(R (R Z3984 u32 32) u96 96)⟩,⟨Z575,Z1732,Z2806,Z575⟩,⟨Z871,(R u121 Z2106 121),(R u57 Z3123 57),Z871⟩,⟨Z1054,(R u101 Z2311 101),Z3610,Z1054⟩⟩,⟨⟨Z453,(R (R Z1445 u96 96) u124 124),Z2647,Z4108⟩,⟨Z644,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2920 57),Z644⟩,⟨Z901,Z2161,(R (R u127 Z3262 127) u128 128),Z901⟩,⟨(R u88 (R u71 Z1158 71) 88),(R u112 Z2366 112),Z3710,(R u88 (R u71 Z1158 71) 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
