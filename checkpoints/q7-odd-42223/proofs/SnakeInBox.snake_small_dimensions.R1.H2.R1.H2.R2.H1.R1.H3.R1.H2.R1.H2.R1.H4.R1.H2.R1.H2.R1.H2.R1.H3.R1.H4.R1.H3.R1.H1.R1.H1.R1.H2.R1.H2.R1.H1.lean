import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1966204) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 1744981) (lf 140204578693311)) (node (lf 10805715081) (lf 1387141674136125460) (lf 119860996178076) (lf 3408183)) (node (lf 7896026205551422750854) (lf 68723570810909) (lf 9076870068535266164902) (lf 3391869)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 1085498367650955440) (lf 116560447045686))) (node (node (lf 4630683653) (lf 8707655931444491223180) (lf 8191327264458147414166) (lf 8389402689)) (node (lf 29139004465171) (lf 11437512784544503480342) (lf 15101321425) (lf 3244363)) (node (lf 6789122479188201341064) (lf 105015911309471) (lf 1080992019110461640) (lf 14228185172)) (node (lf 29140078338083) (lf 12175328519692063703106) (lf 2007219) (lf 13422362688))) (node (node (lf 1237127) (lf 16040583343) (lf 6510288921) (lf 3227913)) (node (lf 86321931657349) (lf 1531963) (lf 8634112179769926238370) (lf 3211615)) (node (lf 981886983952621714) (lf 565315) (lf 68726792478765) (lf 16107372568)) (node (lf 15369412773) (lf 1941709) (lf 2023543) (lf 15302418532))) (node (node (lf 86321394720901) (lf 3959873587) (lf 12765696389844703002650) (lf 3195163)) (node (lf 47832447000599) (lf 35738222026797) (lf 8707908163813707907236) (lf 3244399)) (node (lf 14966595743) (lf 125907840344261) (lf 132507192090855) (lf 11543740460)) (node (lf 12416589991) (lf 132505178579089) (lf 2056315) (lf 117661971955796)))) (node (node (node (lf 1597573) (lf 837765199746654370) (lf 12544182333624451366932) (lf 1148555360443678910)) (node (lf 14027071633) (lf 6936804533563976614036) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 10330573011789929414664) (lf 103916399599773) (lf 57731273498697) (lf 11543830572)) (node (lf 123705863905425) (lf 40136939708425) (lf 974899) (lf 126456051843126))) (node (node (lf 10000375941) (lf 3288719403) (lf 9076798001593970114710) (lf 3227907)) (node (lf 46731190542357) (lf 105015642742935) (lf 1013431976446263456) (lf 3375445)) (node (lf 7969822190145161576584) (lf 140200551833775) (lf 8255299691) (lf 15301927012)) (node (lf 55528894341157) (lf 1794255) (lf 2023603) (lf 14362001472))) (node (node (lf 40133852209157) (lf 11879702701) (lf 119311441764505) (lf 3244303)) (node (lf 117108257235077) (lf 105016045559987) (lf 59930430971973) (lf 3342687)) (node (lf 10537361557) (lf 1614019) (lf 68726792233005) (lf 98966515908636)) (node (lf 125906229436549) (lf 647239) (lf 974903) (lf 116561655005256))) (node (node (lf 112711552966797) (lf 3959840787) (lf 1794203) (lf 3178789)) (node (lf 84023517546408279781031942) (lf 33539064504349) (lf 57731273482311) (lf 3482023)) (node (lf 12819095703) (lf 125907571875973) (lf 132507192058031) (lf 12080119860)) (node (lf 11879620745) (lf 132506252353681) (lf 8255266875) (lf 123159664394326)))) (node (node (node (lf 1597587) (lf 1417261) (lf 9002984002601856041108) (lf 9408965512754617893054)) (node (lf 1812127763) (lf 9002857884217955877012) (lf 140202833862871) (lf 3408193)) (node (lf 84122774184073) (lf 103915929829532) (lf 15638257893) (lf 12483354682)) (node (lf 11208532131) (lf 99135754527523827993837576) (lf 811091) (lf 12482773050))) (node (node (lf 13221666949) (lf 11879702699) (lf 48934106603545) (lf 3326211)) (node (lf 46732801187861) (lf 9076626847213796245654) (lf 7181492323) (lf 3490133)) (node (lf 10404224882845128286226) (lf 1144019321196298398) (lf 16846266603) (lf 98966247473176)) (node (lf 11611185315) (lf 1679437) (lf 1859795) (lf 1966144))) (node (node (lf 9731907717) (lf 16174686381) (lf 123709622493385) (lf 3211543)) (node (lf 117110136348821) (lf 7010609527555859234970) (lf 13134568224772871192612) (lf 3457381)) (node (lf 6936696433977169445004) (lf 1613893) (lf 132507057823949) (lf 10469998620)) (node (lf 56628540203047) (lf 1695943) (lf 17114783975) (lf 16107765832))) (node (node (lf 1433745) (lf 12148170899) (lf 15101288605) (lf 3522861)) (node (lf 118208171548823) (lf 35738221977645) (lf 108203214782563847118798886) (lf 3252619)) (node (lf 1318945) (lf 7822338331541218279556) (lf 140203773485231) (lf 116560312827956)) (node (lf 1044931881714614408) (lf 5704933395) (lf 17114816699) (lf 139652339056726)))) (node (node (node (lf 872488965) (lf 130304812884133) (lf 103367511432038939215151126) (lf 1040449)) (node (lf 1220629) (lf 11437260579116744491030) (lf 140202699579551) (lf 3227975)) (node (lf 101715631349911) (lf 69823350956087) (lf 132506789388489) (lf 1597575)) (node (lf 15235080355) (lf 8560226109437932765320) (lf 2023669) (lf 16107651130))) (node (node (lf 188423) (lf 12819226795) (lf 6510288981) (lf 3514795)) (node (lf 117108257235091) (lf 101717107974297) (lf 15369789603) (lf 3473751)) (node (lf 102814874558611) (lf 4362592289) (lf 9224444023324234498218) (lf 117657945423896)) (node (lf 12148121765) (lf 15906513101) (lf 16443547861) (lf 13423370312))) (node (node (lf 13490069641) (lf 3691421747) (lf 1008925627905638600) (lf 3408153)) (node (lf 30238247673875) (lf 9224218816401005428890) (lf 134706081079493) (lf 3457383)) (node (lf 6375596055) (lf 46734143692805) (lf 1067481769849749676) (lf 11543248940)) (node (lf 12282355879) (lf 12396644407632502292496) (lf 16577781943) (lf 14362001487))) (node (node (lf 1140957193) (lf 12550824099) (lf 15101173917) (lf 3473717)) (node (lf 118209782210711) (lf 68723839311917) (lf 9076870068535266394310) (lf 3506553)) (node (lf 35736342732825) (lf 56630687899719) (lf 132507192107185) (lf 12080611380)) (node (lf 1400875) (lf 14295916691) (lf 8389500989) (lf 139653010145376))))) (node (node (node (node (node (lf 1106053) (lf 17047617662) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 46734814781461) (lf 140204310388927)) (node (lf 11879456905) (lf 1387137825643986964) (lf 123159531061404) (lf 3473719)) (node (lf 1253401) (lf 68723570745373) (lf 9076870067985174806694) (lf 3416479)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 117659958689846))) (node (node (lf 10000343173) (lf 8707709976289488486540) (lf 9076798002144061571222) (lf 794689)) (node (lf 46731190509587) (lf 105015642841255) (lf 15101321377) (lf 3260747)) (node (lf 7969714099905612644488) (lf 140200551866551) (lf 1925227) (lf 14362001415)) (node (lf 55528357404707) (lf 1695949) (lf 2056439) (lf 647232))) (node (node (lf 1368199) (lf 1450033) (lf 5973286937) (lf 3244301)) (node (lf 99516339658901) (lf 94902964506261946789871642) (lf 1876069) (lf 3244383)) (node (lf 1286173) (lf 581699) (lf 68726792429645) (lf 10201563160)) (node (lf 15369281669) (lf 1679501) (lf 1040503) (lf 1015875))) (node (node (lf 95117487743109) (lf 3691405347) (lf 1827035) (lf 3277083)) (node (lf 47832446984211) (lf 35738222026781) (lf 9003056068993060733092) (lf 3285391)) (node (lf 10671579287) (lf 112713432342661) (lf 140203907735787) (lf 139649520484396)) (node (lf 11879637129) (lf 132506252353737) (lf 8389615723) (lf 123159530176596)))) (node (node (node (lf 1204359) (lf 1053937981860438178) (lf 1531272257522401300) (lf 1148555360443547838)) (node (lf 7674638256168252833928) (lf 9002857885867424759972) (lf 105785658228184424664121374) (lf 3391803)) (node (lf 10330573015638421454856) (lf 103915996946589) (lf 7047274569) (lf 12080701492)) (node (lf 1335331) (lf 57729259986953) (lf 1007715) (lf 16107618358))) (node (node (lf 11074117765) (lf 3288719399) (lf 1777753) (lf 3252619)) (node (lf 46730922074117) (lf 7010591510958326464662) (lf 1859683) (lf 3391829)) (node (lf 7969822190145161560200) (lf 140200551833759) (lf 7449960491) (lf 1015815)) (node (lf 55528357404677) (lf 1794243) (lf 2056419) (lf 15033172032))) (node (node (lf 40133852274697) (lf 132503030849709) (lf 123709622509769) (lf 3260687)) (node (lf 117110136316053) (lf 105015911276699) (lf 13134568226422340206660) (lf 3514795)) (node (lf 10537361549) (lf 1630403) (lf 132507057873125) (lf 102265050841116)) (node (lf 8412526040113556504708) (lf 778319) (lf 7986798679) (lf 117661166649416))) (node (node (lf 918828892453707908) (lf 12282405043) (lf 14967070875) (lf 3211559)) (node (lf 100615582834835) (lf 68723570860085) (lf 57731273252903) (lf 3359091)) (node (lf 14966579351) (lf 125908377247941) (lf 140203907735727) (lf 13087703092)) (node (lf 15637717129) (lf 1728595) (lf 8255135803) (lf 126458199326806)))) (node (node (node (lf 1597603) (lf 59926672416805) (lf 1761367) (lf 1040509)) (node (lf 10403111059) (lf 9002857885867424645268) (lf 123710025162911) (lf 3440961)) (node (lf 101715094462613) (lf 1564735) (lf 132506789404873) (lf 524295)) (node (lf 15235063971) (lf 99135754527527676485877768) (lf 811059) (lf 13087752250))) (node (node (lf 13221798021) (lf 12819243183) (lf 5973401673) (lf 3350935)) (node (lf 46732801122309) (lf 9076653869361651826838) (lf 6913024035) (lf 3539285)) (node (lf 10404368998033204142098) (lf 1144019321196232862) (lf 15906726059) (lf 100065759117336)) (node (lf 12148056227) (lf 5167947789) (lf 1859763) (lf 1015872))) (node (node (lf 10268778629) (lf 132503030833297) (lf 123709622493337) (lf 3227927)) (node (lf 117110136283269) (lf 9224227824150620029098) (lf 13134568226422339960868) (lf 3506533)) (node (lf 1302559) (lf 46734412161093) (lf 132507057823917) (lf 139648446742556)) (node (lf 10846928735012479320070) (lf 1827023) (lf 17114783959) (lf 13422788680))) (node (node (lf 1433759) (lf 12550856883) (lf 14698586269) (lf 3375413)) (node (lf 118209782161559) (lf 35738221977629) (lf 108203214755541699262988326) (lf 3375481)) (node (lf 18144022470681) (lf 8412634141899923931268) (lf 8855513644349823500462) (lf 117659824472116)) (node (lf 1044936279761125512) (lf 6107619411) (lf 16846250171) (lf 125359358771296)))) (node (node (node (lf 1409359877) (lf 130303739076749) (lf 103367511405016791359471638) (lf 8523620417)) (node (lf 15944596496403) (lf 11437512784544503578662) (lf 9371954918371161129118) (lf 3408201)) (node (lf 119307280507017) (lf 34638576148511) (lf 16175145189) (lf 13422362631)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 2056437) (lf 12483264570))) (node (node (lf 319495) (lf 16040452267) (lf 5973385289) (lf 3547567)) (node (lf 99516339626131) (lf 12416639129) (lf 15772475619) (lf 3490135)) (node (lf 120409073885339) (lf 4362575905) (lf 1941613) (lf 123155503644696)) (node (lf 11611185285) (lf 1679557) (lf 16443547829) (lf 14228676692))) (node (node (lf 13490135177) (lf 3959857203) (lf 977398781112287384) (lf 3424537)) (node (lf 47830433718291) (lf 9224227823600260169882) (lf 134705543946405) (lf 3539303)) (node (lf 6375858207) (lf 55530236715013) (lf 1080994217999302828) (lf 13087637548)) (node (lf 15503581351) (lf 132505178579145) (lf 16577650871) (lf 1015887))) (node (node (lf 3288473609) (lf 12550824083) (lf 14295867549) (lf 3506485)) (node (lf 6715326495144419672198) (lf 68723839311901) (lf 9076870068535266394278) (lf 3539321)) (node (lf 35736342700049) (lf 98530627489893313900199942) (lf 1085498367919587536) (lf 139650057355316)) (node (lf 32438747504683) (lf 14698602707) (lf 1711436586065690684) (lf 15301836900))))) (node (node (node (node (node (lf 1204357) (lf 17046683772) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 1531272257522516036) (lf 140203773386943)) (node (lf 14026940553) (lf 11363464594523139899412) (lf 1826911) (lf 3506487)) (node (lf 18143619768341) (lf 103916399665325) (lf 1908841) (lf 3441021)) (node (lf 123705863938201) (lf 1646665) (lf 974947) (lf 123157516910646))) (node (node (lf 11074084997) (lf 8707709974640019669132) (lf 9076770979996205891734) (lf 3162371)) (node (lf 46732801122323) (lf 105015642841239) (lf 15101272273) (lf 3178833)) (node (lf 7969822190145161576596) (lf 140200551866543) (lf 7449976939) (lf 14362402902)) (node (lf 55528894275619) (lf 1794253) (lf 2023651) (lf 1695808))) (node (node (lf 1630343) (lf 35737416622125) (lf 123709622509781) (lf 3162383)) (node (lf 117108525703317) (lf 94905178124558541550665770) (lf 59930162520101) (lf 3277151)) (node (lf 10478020867438799962132) (lf 680003) (lf 68726792429613) (lf 139648178307096)) (node (lf 99517413499013) (lf 15906480269) (lf 974951) (lf 1597564))) (node (node (lf 95118293082253) (lf 3691405331) (lf 1794259) (lf 3391773)) (node (lf 47832447049751) (lf 68723839311931) (lf 9003074085041038983332) (lf 3309935)) (node (lf 12819095707) (lf 125908377215173) (lf 132507192090799) (lf 100067638165556)) (node (lf 12416508041) (lf 123709085524113) (lf 8389615707) (lf 125358553464916)))) (node (node (node (lf 1335431) (lf 1053944579064430763) (lf 16443449557) (lf 1148555359906676926)) (node (lf 1204243) (lf 9002857885867424759956) (lf 140202833862875) (lf 3277119)) (node (lf 10330573015638421438472) (lf 103916332548252) (lf 7047258185) (lf 12214255623)) (node (lf 2617548835) (lf 57729259970569) (lf 1007699) (lf 12214829110))) (node (node (lf 13221601413) (lf 7449485359) (lf 48934106603593) (lf 3260675)) (node (lf 46732801155093) (lf 9076653869361651925158) (lf 6913040483) (lf 3424597)) (node (lf 32437673631771) (lf 860289795624386718) (lf 16040960235) (lf 1106044)) (node (lf 55528894275589) (lf 1925339) (lf 2056403) (lf 15301640256))) (node (node (lf 9739988966106397196292) (lf 16174686383) (lf 123709622509721) (lf 3293455)) (node (lf 99516339626117) (lf 105015911211163) (lf 13134568226422340206628) (lf 3391845)) (node (lf 12684861595) (lf 1728707) (lf 132507057873069) (lf 10469507100)) (node (lf 1368103) (lf 909391) (lf 7986798647) (lf 123158724870216))) (node (node (lf 9961593105864873607174) (lf 12550840499) (lf 14698569883) (lf 3227943)) (node (lf 118207768879251) (lf 68723570860077) (lf 56631493189671) (lf 3391859)) (node (lf 14966841503) (lf 125907840311429) (lf 140203773485287) (lf 109963242962996)) (node (lf 828759099600830600) (lf 5839167571) (lf 17114816747) (lf 16107880534)))) (node (node (node (lf 873787397950718084) (lf 90671650296583557193433100) (lf 52232641470487) (lf 8523849825)) (node (lf 14161240211) (lf 1499191) (lf 140202833862815) (lf 3522881)) (node (lf 119307280507029) (lf 35738356244535) (lf 16175145191) (lf 1105984)) (node (lf 11476983971) (lf 8560262142083443769540) (lf 679987) (lf 109963645616186))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 48934106505241) (lf 3416479)) (node (lf 86321931657363) (lf 9076653868811560468630) (lf 15504023779) (lf 3359063)) (node (lf 87421711769747) (lf 1144019320927797406) (lf 16040943787) (lf 10201071640)) (node (lf 15369281699) (lf 14027432133) (lf 1728691) (lf 17046683712))) (node (node (lf 13490004101) (lf 16174686353) (lf 119311307448473) (lf 3277079)) (node (lf 7822230218758660702340) (lf 9224227824150620029082) (lf 130307497681093) (lf 3359079)) (node (lf 2080595991) (lf 55530505183301) (lf 132507057627309) (lf 98967589650476)) (node (lf 12282290339) (lf 1958095) (lf 17114783927) (lf 139651399532616))) (node (node (lf 927837191354318982) (lf 12282388643) (lf 15101239501) (lf 3391797)) (node (lf 100615985488019) (lf 68723839311925) (lf 108203214782563297027211302) (lf 3408249)) (node (lf 35736342749209) (lf 8412670172895966150788) (lf 132507192107241) (lf 125356405981236)) (node (lf 1044936280432230536) (lf 5839151123) (lf 16846119099) (lf 126458870415456)))) (node (node (node (lf 2483101701) (lf 6936768500368374268044) (lf 103367511432038939215052822) (lf 1024097)) (node (lf 29138736029715) (lf 11437512784544503578646) (lf 1843297) (lf 3490121)) (node (lf 119307280490633) (lf 96114251527134608856825886) (lf 15638241481) (lf 13422878792)) (node (lf 8338730055520019054755) (lf 8560262142083443769480) (lf 2007267) (lf 548928))) (node (node (lf 581639) (lf 12819226791) (lf 48933972287513) (lf 3178761)) (node (lf 117108525670547) (lf 12416622745) (lf 15504007331) (lf 3539287)) (node (lf 981871590655615122) (lf 11806208975238779502624) (lf 68726792478821) (lf 125354526933016)) (node (lf 15369347237) (lf 15906480325) (lf 16443416757) (lf 14362894422))) (node (node (lf 1155085) (lf 3557187619) (lf 1794139) (lf 3490073)) (node (lf 30238650343447) (lf 1548349) (lf 9003074085041039229124) (lf 3162479)) (node (lf 10805829783) (lf 55531042086981) (lf 1957999) (lf 117659287601196)) (node (lf 15503646887) (lf 132506252353741) (lf 974953) (lf 1695868))) (node (node (lf 5435957257) (lf 1482805) (lf 123159933780172) (lf 3522869)) (node (lf 7895918115861830975622) (lf 33538661785629) (lf 8781695141208057757862) (lf 3187075)) (node (lf 88521357631641) (lf 127008023060679) (lf 1085498367919587504) (lf 12214337590)) (node (lf 58827831894059) (lf 14430134419) (lf 2089087) (lf 15436054630))))) (node (node (node (node (lf 1335429) (lf 129205167022243) (lf 1531272257522515988) (lf 1148555360443678942)) (node (lf 11879587985) (lf 1387141674136010772) (lf 52232909938719) (lf 3522871)) (node (lf 10330573015638421454868) (lf 103916399665309) (lf 7047274597) (lf 3383707)) (node (lf 123705863938193) (lf 57729259987013) (lf 974931) (lf 125356540198966))) (node (node (lf 13221568645) (lf 8707709976289488437388) (lf 9076798002144061472918) (lf 3195139)) (node (lf 29139004497941) (lf 100617327796375) (lf 15101272225) (lf 3211601)) (node (lf 7969822186296669536392) (lf 140200551866527) (lf 7449960547) (lf 15033491552)) (node (lf 29140078338053) (lf 1925325) (lf 2023635) (lf 14227767360))) (node (node (lf 1122313) (lf 35737416605713) (lf 119311441764553) (lf 3211535)) (node (lf 99516071190661) (lf 94905178115550791936065562) (lf 55531981545509) (lf 3318163)) (node (lf 10478020867438799912972) (lf 811075) (lf 59930162339885) (lf 94568469331996)) (node (lf 125906229502117) (lf 663631) (lf 974935) (lf 17047249022))) (node (node (lf 95118293049477) (lf 3959840803) (lf 2056411) (lf 3522845)) (node (lf 84023517438318590189256710) (lf 33539064504365) (lf 1892455) (lf 3342703)) (node (lf 14966579355) (lf 117111478853765) (lf 140203907735783) (lf 102266661453876)) (node (lf 15637880999) (lf 132505178546321) (lf 8389615675) (lf 14228095060)))) (node (node (node (lf 1335443) (lf 1053944579064422562) (lf 16443416725) (lf 1148553160883421374)) (node (lf 1543675923) (lf 9002839869819446395028) (lf 123710025195679) (lf 3375425)) (node (lf 88520954929301) (lf 103916332482716) (lf 132506789404901) (lf 12214919222)) (node (lf 6644129827) (lf 99135754527527676485877828) (lf 1007667) (lf 139650191573046))) (node (node (lf 11074183301) (lf 7449468967) (lf 5973401685) (lf 3285391)) (node (lf 46731190509573) (lf 9076653869361651925142) (lf 6778806307) (lf 3473749)) (node (lf 32437539397651) (lf 1144019321196298414) (lf 15906726115) (lf 17046757502)) (node (lf 10773348923200854310916) (lf 1053962173398220994) (lf 2056371) (lf 15435874368))) (node (node (lf 9740205138888510980100) (lf 11879686289) (lf 119311441666201) (lf 3326223)) (node (lf 117108525670533) (lf 102816351084699) (lf 13134550210374361710628) (lf 3424613)) (node (lf 10537312397) (lf 1859779) (lf 130307900350637) (lf 123155772080156)) (node (lf 56628540137507) (lf 1712335) (lf 7986667575) (lf 125357748158536))) (node (node (lf 1302673) (lf 12148170915) (lf 15101288661) (lf 3309863)) (node (lf 100615985504407) (lf 68723570860061) (lf 108203214782563847118798918) (lf 3539315)) (node (lf 8191210140627843104918) (lf 125908377182341) (lf 131407411994799) (lf 13893009460)) (node (lf 1044936280432230564) (lf 6107603027) (lf 17114816731) (lf 14362312790)))) (node (node (node (lf 1089541) (lf 90673421238059478307651620) (lf 103367511432038939215151174) (lf 1040481)) (node (lf 7748434236364146507923) (lf 30239992635415) (lf 140202699612375) (lf 3547567)) (node (lf 88520954929289) (lf 35738356211743) (lf 15638257865) (lf 1105987)) (node (lf 12013854883) (lf 7969930299079227113608) (lf 13651140118577370775602) (lf 13893058618))) (node (node (lf 73735) (lf 11745452199) (lf 5973401625) (lf 3449251)) (node (lf 99516071190675) (lf 12416639157) (lf 15772459235) (lf 3408215)) (node (lf 102815008792731) (lf 4362592317) (lf 15772442795) (lf 109961363914776)) (node (lf 125906229436579) (lf 1712333) (lf 9224480056518695862450) (lf 13422362691))) (node (node (lf 10268844169) (lf 1466419) (lf 123709622395033) (lf 3375385)) (node (lf 1237015) (lf 9224227824150619963546) (lf 125909316706469) (lf 3408231)) (node (lf 4228112407) (lf 55531042054213) (lf 1080994218402152620) (lf 102266124582956)) (node (lf 15503515811) (lf 1712209) (lf 16577781975) (lf 14228774996))) (node (node (lf 1187857) (lf 12282388627) (lf 15101239453) (lf 3424565)) (node (lf 118209782145171) (lf 35738221912093) (lf 131407143297191) (lf 3449251)) (node (lf 18143888220177) (lf 1630279) (lf 132507192107217) (lf 16107601972)) (node (lf 1044936280432214152) (lf 14430150867) (lf 8389615725) (lf 15033401440)))) (node (node (node (lf 4630585349) (lf 8707709976289488486564) (lf 9076798002144061571270) (lf 1024065)) (node (lf 46730922074131) (lf 11437512780695877238806) (lf 15101321433) (lf 3195211)) (node (lf 101715631349897) (lf 105015911309487) (lf 16175145161) (lf 1695879)) (node (lf 1351717) (lf 8560262142083443753096) (lf 2007251) (lf 1597504))) (node (node (lf 1122439) (lf 16040452263) (lf 5973385241) (lf 3211529)) (node (lf 117110136283283) (lf 101717040857240) (lf 15772442787) (lf 3490139)) (node (lf 981886983952629915) (lf 1597507) (lf 59930565189677) (lf 126454038577176)) (node (lf 12148056197) (lf 13758931085) (lf 134705476960436) (lf 15033983072))) (node (node (lf 9887797121270329483268) (lf 3557187603) (lf 6376087579) (lf 3522841)) (node (lf 47830836387863) (lf 35738222026805) (lf 9003074085041039229092) (lf 3211631)) (node (lf 12819112095) (lf 55531042021381) (lf 13503584176538449985582) (lf 123156845821996)) (node (lf 8486322024707295297670) (lf 123709085556881) (lf 206716105719896) (lf 17047347326))) (node (node (lf 5436088337) (lf 1387141674136125476) (lf 123159933780124) (lf 3359031)) (node (lf 7896026205551489900678) (lf 68723570810925) (lf 9076843046387410583718) (lf 3219847)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 109963377180726)) (node (lf 102816082665643) (lf 8043744303020015894674) (lf 140204578824415) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x201e28a81dd03e9 0x1d2404c6050afd 0xeba0bfc18702fe 0x15f2405c5ed0bde) (w 0x1c0c33a480d84a2 0x1bd2408c6f5101f 0x187c3d048138e06 0x18c240bc7d3102b)) (q (w 0x1602318c0010c66 0x19da40cc3e904aa 0xeb424046378c6e 0x207637a85de9037) (w 0x1a8240fc2bd051d 0x41d086290de2 0x208e38186aa9043 0x1a52412c0d70539))) (q (q (w 0x96414046958c76 0x20a637486d0904f 0x18ac314482b8cf2 0x4bc32186298002) (w 0x17e0a3814500be 0x1b431386ff0c8d 0x64c260412f8002 0x190e383867e8c57)) (q (w 0x1c1c36a482d8d1e 0x20c632186f2905f 0x1c02419c1c1051d 0x96c14047018e06) (w 0x18e631c86b0906b 0x137a41bc55309bd 0x77a0e3c553038e 0x6a413f4839832a)))) (q (q (q (w 0x193a41ec2ff1077 0x89a319c06d0c66 0x1bac2cb464f80ca 0x20fe0c480748dd7) (w 0x1962420c6390cf5 0x107a421c6750e06 0x18ec33e484587ee 0x212617c87a0908f)) (q (w 0x212e23c8471075d 0x52426c3f70845 0x20bc379484f84ee 0x12d428884fa90a3) (w 0x1a1e31d868690a7 0x3f242ac3f70849 0x215e15682b102d2 0xe8432386ff0d3d))) (q (q (w 0x1c1c32b485980da 0x216e083867f8cfe 0x217606585a90519 0x5209ec1670279) (w 0x1b3a0b3c7930e22 0x2e400a46cf8dee 0x12b428384ce8e23 0x1eee3dd80148f27)) (q (w 0x1bd242fc2bd0ed1 0x218e20488619046 0x21963ac82510f61 0xa32433c8610bbd) (w 0x1982434c271016e 0x174c21146618dfe 0x21b61f6840890d7 0x1c44208486f885e))))) (q (q (q (q (w 0x1c462dc85b10972 0x1b32438c1b30515 0x204c36648738e06 0x199e31d86668d9b) (w 0x8cc409c15f00e9 0x21de2d482b290eb 0x21e636886e90d5d 0x21ee2e482590535)) (q (w 0x541a4834b0735 0xa0e12c828290fb 0xac243fc51f0f61 0x138a440c1d504ea) (w 0x52441c5b906ca 0x175c212488583aa 0xcac157488786fa 0x9440fb48898baa))) (q (q (w 0x1c0c332488b8372 0x9ec13c80148ccb 0x9440de81f6911b 0xbc417a8760911f) (w 0x224e0ec80749123 0x22560fa819103ed 0x225e17882df0ead 0x1d244cc323055d)) (q (w 0x17c4402489b8492 0x227e10182d8913b 0x213a450c5ad0845 0x174c305484f84ea) (w 0xc9c03a48a38922 0xb843cd48a5864a 0x22a618f82d2914f 0xe82455c30505a9)))) (q (q (q (w 0x12e426f469f8d3e 0x22a60ff88a8915b 0x22be09b832105a9 0x1ab2458c8a900ea) (w 0x22ce38286ad8dee 0x22d62b5824d0b01 0x20ae267882b04fd 0x1f61c8807d071d)) (q (w 0x132a45bc3ed0831 0xdfa292c5250a4e 0x133245cc3830a2e 0xdf421248bb895a) (w 0x8d403a48bd81e6 0x187c3a84235810e 0x147c2c148bf8e9a 0x230e06484109183))) (q (q (w 0x1372462c1dd09fd 0x1d2463c54b096e 0x12ec27c48c9849a 0x3c421148cb8ac2) (w 0x233e2488606919b 0x13e4303849106fd 0x23462b385d11016 0x16e40e1836f09c5)) (q (w 0x23560e181f291a7 0x1a3632586e30d19 0x1ad246bc2ff04fd 0x204413f48d98e0e) (w 0xa242d0829291b7 0xa4e07982b08513 0x4940948023109d 0x20fa46ec0f30562)))))) (q (q (q (q (q (w 0x9c1b8483f8302 0x7cc26f84e3077a 0x1332469c8d30386 0x138a46fc5fb0b16) (w 0x1b2c32e48e186d2 0x238e03482268cbb 0x18be1d0862f0d45 0xaba351c1d50559)) (q (w 0x177a472c0f30576 0x171421d88e78a16 0x23ae056840891d3 0xaba3ffc5c50ffd) (w 0x3cc21248ed81e6 0x23c625684ca91df 0xe82479c6ab0815 0x164420243a18d42))) (q (q (w 0x1e3e2e4878e8d43 0x18d637a863511e5 0x101a479c0f70561 0x21861f685df10c2) (w 0x77415648f58b8e 0x23e637985de91ef 0x6a446dc8db0bbd 0x23f6065828c91f7)) (q (w 0x1b247fc4ad09dd 0x18ec32f46478c8e 0x196e37b865a8c77 0x197e277855d0afd) (w 0xa72480c37909e5 0x215a481c0e10b9e 0x22cc203485783aa 0x165420348b38bf6)))) (q (q (q (w 0x23c61ab88f0920b 0x4ba41ac2eb1069 0x235a06cc0dd01b2 0x163420348d784b2) (w 0xcf44168902920f 0x2082416c31504c2 0xab2258c4b10966 0x2b408644b38b46)) (q (w 0xa3c2da84109213 0x8f4409490b8b7a 0xad2409c2b1055e 0xa02486c2af03ca) (w 0xa7a487c0a705d2 0xb7c140491184b2 0x210c140491384b6 0xc141484915821a))) (q (q (w 0xbd43da491784da 0xa0442084069233 0x17442b384f89237 0x19063788640923b) (w 0x247e37e86250001 0x23162cc859d1189 0x248612d82eb0509 0x16740ed856909f5)) (q (w 0x80c0ce41db8b32 0x6c4101821c8ad3 0x249629a820a9247 0x11c493c351073d) (w 0x196435889090816 0x19d433d87030d96 0xc8c3054909815a 0x1ed43be85f10baa))))) (q (q (q (q (w 0x20d430982590f22 0x1ac4365867b0502 0x127c3d483ed080e 0x24a6056843f0896) (w 0x24a425481711211 0x1bd42ef850507c6 0x12443d886750e06 0x1eac2c386130f6a)) (q (w 0x101c1f687a90c3a 0x2b433d86cb0d62 0xf742bd4909887e 0x1ebc25a856711a2) (w 0x1eb448487a10a16 0x14ec2a287b10f6a 0x177c2fd86130a0a 0x1ac420385870b1a))) (q (q (w 0x1bdc36586f50e0a 0x19d433b867b0e06 0x1eac38a87a50f3e 0xbfc21f80ad0c3a) (w 0x160c12a80749253 0x182425084950ad6 0x17c42ea83230c16 0x1ec428d86130f6a)) (q (w 0x22cc3be87ad0a76 0x165412c81a90f22 0xa0414388350b1e 0x1e9438a87ab1252) (w 0xbfc21f80ad0c3a 0x24a625a891c906b 0xe0440585670c0d 0x108c20f80410696)))) (q (q (q (w 0xf3c1f183dd094a 0x161c48d492b8ba6 0x15446a492d8b12 0x120c1d2847e91ab) (w 0x120e28c84dc88ff 0x1382497c3ed0835 0x1602272c4e50b3a 0x1eaa1e7c3d5079e)) (q (w 0x166430349318c3a 0x12dc2bd84df0942 0x67c3d6851b0a96 0x202c12c88d7107a) (w 0x11e423883af0ac6 0x1eba41ec7a50f3e 0xf8c3d088d10a16 0x1e7c2a584b70af6))) (q (q (w 0x14142b187150f4a 0x115c49384d091a3 0x1e842c583e300b6 0x6a42a2850d0bf6) (w 0xbfc28288d10f5a 0x234624884a889a3 0x10bc3d087a907c6 0x13442ef842b0876)) (q (w 0x1ba437a87050da2 0x19dc33c87030dee 0x6141d7883d0cea 0x1e7c498847908e2) (w 0x172441a87350f4a 0x1b461d3881a89a3 0x1ea441f844d11a1 0x101c28283ed116a))))))) (q (q (q (q (q (q (w 0x206e38a87a50bbe 0x124445a883f0951 0x10bc3d087a90a3e 0x1e9440d842b0876) (w 0xfb43d4481b8e2a 0x10ec23284071256 0xf7425087a10902 0x1bd4358881b07c6)) (q (w 0x19d433d87030d96 0x13443a680b10502 0x1cd43be85c904b2 0x24c441a82ff0802) (w 0x183c2d1860c89a3 0x183e02b808a8c1b 0x1ec241ec8d90de5 0x77446e44d189a2))) (q (q (w 0x171c2e287a90f5e 0x234615d87150f3e 0x204a46bc0f30251 0x4a421181890b6a) (w 0x1ea402d849101e6 0x10ac21d842f0f42 0x1c543d282bb0baa 0x202c194860a91bb)) (q (w 0x12a41f483dd00ea 0x1c1c35a8419090a 0x1ea41f684070d52 0x26406b80f301de) (w 0x1e7c2ea812b0252 0x1d235ac7150f4a 0x2212493c3290656 0x249c15782ad01d6)))) (q (q (q (w 0x175402b8053109e 0x3bc15748858576 0x182c2b585af00ea 0x24ae2ea89270c1a) (w 0xac09082a903d9 0xebc238806b0052 0x202c30586070ac6 0x24ac12a860f0786)) (q (w 0x175435a84a5093e 0x1e9438a88850576 0x62449542a98f3e 0x8443d882a90946) (w 0x237438a87a50576 0x108c2da82b08553 0x113424880f303ba 0x171c2e287a90f5e))) (q (q (w 0x1cd415d85d50552 0xaa6498883509a2 0x12961a4834b0729 0xeba268c5c30ffd) (w 0x16042c183c10a5a 0xab407788928fff 0xfb42034835855e 0x224e30987b4910b)) (q (w 0x12d427042a98552 0x1ac440d44e1837a 0x1c0c36587350dea 0xa0433a867b1212) (w 0x11c43a683010162 0x21943da83e30ffe 0x187430987ab0f62 0x206e3d2879f0552))))) (q (q (q (q (w 0x133a495c0ed0845 0xb62201c5910806 0x52e033814b111a 0x1df412c85c91035) (w 0xc4c412481b90fe 0x112c450860a904b 0x17ea43fc5d30922 0x101c205858d0992)) (q (w 0x1bd438286b10bbe 0x19ec38186f70d96 0x172414086750cee 0x132618080b104b2) (w 0x22362b1854d0afd 0x1202450c0b11235 0x159c2c049338286 0xdd249bc513126b))) (q (q (w 0x19424043758692 0x1ffa49cc08b0786 0x17243c144a5894a 0xf0423e47838b8e) (w 0x1e3e2e1878e9277 0xb4616b85af05a1 0x1b216bc6e30c95 0x120218ec31d0d1a)) (q (w 0x109a1d1c3a30752 0x13921d4c4210b4e 0x15f2210c553037a 0xc240a544278ace) (w 0x212c10285f30446 0x1d409b82d88297 0x14e4129824b0b66 0x153418482050296)))) (q (q (q (w 0x1a24162414b9096 0x1bcc29c870703f2 0x181c2ef83130b4a 0x15f425085050c1a) (w 0x21942b1854d111a 0x52c3c885e705d6 0x11e4425880b0ac6 0x1ec438a87a50f3e)) (q (w 0x13820a5c2590b92 0x102c28287af06a2 0x1bd435885df11d2 0x19ec2a987030d96) (w 0x132414087ad0cea 0x52c3a683010162 0x1ed42e482590876 0xaa43be87a10f62))) (q (q (w 0x52e30989311036 0x23a2111c3e91119 0x14342ef44818dea 0xaa40a587588993) (w 0x13862a984e48297 0x1c544498223124d 0x1ec43d2879f1096 0x1822111c9310296)) (q (w 0x1754405864b8ac6 0x1e943cf86130f6a 0x1e7c42584790296 0x88e11189310f4a) (w 0xc242f9820505a5 0x88c3d8468d84e6 0x234422687a88447 0x4aa405c5c10b8e)))))) (q (q (q (q (q (w 0xaa4432481b80b6 0xea2111c2231097 0xc8c44948d181e6 0x13143d6493d8296) (w 0x19ec28d84ef1242 0x1c1c36585830daa 0x22cc35486b10a76 0xfb41bc855d080e)) (q (w 0x1e843d486070a16 0x127c22b844d08ce 0x201c35a89390f5e 0x1d34058830107d2) (w 0x15c40582bb0bce 0x11fc0a588dd0baa 0x1ac63d884010446 0x1e44038806f0666))) (q (q (w 0x249c4494333927a 0x10041d1814b0666 0x109a199c2230e2a 0x17ec3d785050a76) (w 0x1bd438288e90bbe 0x1ec438186f70f42 0x1ed433a86771212 0x10fc49686130502)) (q (w 0x224a213c5e704b6 0xccc38a883f0652 0x24f43c884270e6a 0x10041d1847f0296) (w 0x88c3a680b10602 0x128430543339096 0x75400a80630c1e 0x17c415782ad01d6)))) (q (q (q (w 0x1c543cf88930baa 0x224a33ac2bb04e6 0x1ac43c846778baa 0x11fc19988930cea) (w 0x19d60a584010446 0x83c09080290439 0x14c0f681d9054e 0x9d4427830d0376)) (q (w 0xaec33a883504e6 0x10041d186d104fa 0x19dc19987150f3e 0x23d2153c14b0446) (w 0x12843d487ff0a0a 0x182c45187b108c6 0x184c3c887b50be2 0xe8c23f843f084e))) (q (q (w 0x2c433b879f0802 0xc360a5874d0602 0x213c08b81bb03d9 0x6240ec88350566) (w 0x1cd415d82a7107e 0x10041d1847f061a 0x19dc19987150f3e 0x45e425814b0446)) (q (w 0x10c39785d50569 0x2414140414b8082 0x1c0c33e86ab0447 0xa9e37d86f50d2e) (w 0x3e415742b38bbe 0x10fc39c430d8bb6 0xa40354333885e 0x15c307812b0786))))) (q (q (q (q (w 0xaa408b87588747 0xcc4039832e822f 0xcbe2f982d28553 0x1d2198c20305a5) (w 0x1baa125c2530496 0x1bf433443c38e0e 0x109e00081af0c4a 0x13ea23fc0f7055d)) (q (w 0x12e40ce460f8b56 0x19d6127889a8c4b 0x1a22043c08710e9 0x1440f646778e0e) (w 0x189e31380008cfb 0x106216bc2d700d9 0x13c2344c3ed01c2 0x8ec49246ab895a))) (q (q (w 0xe061a583808477 0xe0a1bfc34b06fd 0xd3c26043838696 0x18ae1a7862a8983) (w 0xffa1b9c34906e5 0xf4c24d43ff869a 0x77e02181de87a7 0x20e224dc3d50ae5)) (q (w 0x10407f4573846e 0x3ee02080fa81ff 0x3f2080c0410201 0xd241b840fd8082) (w 0x8d61ea823486e3 0x71a0edc51503b5 0xe407341c78b76 0x3a601c80e881cf)))) (q (q (q (w 0xdea1e3c3c707b1 0xdc026437b807a 0x13e01b804e809b 0x12221eac3cb0915) (w 0xf342af43d98796 0x74e01d81d28913 0x22a2245c51b111d 0xd2c45c455f84e6)) (q (w 0x1ad628388ba8d63 0x1c42344c4310d11 0x10bc47a46d5869e 0x12c61a384b08dd7) (w 0x234a37bc2731161 0xe406c47078012 0xf3e1e784a481b3 0x2252c2bb1069))) (q (q (w 0x192403640018c5a 0x1916322806c8c5b 0x1182036c64d00d9 0x1bb42cb44618d7e) (w 0x165e37785968c93 0x1a72326c6e90db1 0x1b2c35d469d8d96 0x118636584608d77)) (q (w 0x1922345c7030d15 0x1a5c33846498e06 0x1a5e37e86dc8ce3 0x189a322c6fd0c89) (w 0x1bfc34f46278dfe 0x1a6637886988d3f 0x19b2329c6f10ca5 0x1b8c000466d8de2)))))))) (q (q (q (q (q (q (q (w 0x1b6363806c8003 0x521a7c34f0029 0xd3400a43498692 0xcfe19f8014869b) (w 0x521a5c34b0029 0x1ee400a43ab8756 0x1b1e3ad80148d7f 0x52365c7c70029)) (q (w 0x1ef400a46d98f82 0x1b8e3b580148dbb 0x52374c79f0029 0x1efc00a46ed8f8a) (w 0x4600883ae802b 0xeba004c009075d 0x1c641d740138026 0xf241a1837a875f))) (q (q (w 0xdee1e883808687 0xe0a1bfc3d106fd 0x10c2b9438187a2 0xcfe38b833e8707) (w 0xeba1a5c0450695 0xf4435843af8e3e 0x15ce38e86be87a3 0x1b2a358c7090d8d)) (q (w 0x1ca436c46bf8e5e 0x1b2e39286dc8d8f 0x1b8a36cc7210f75 0x1c5437446dd8e16) (w 0x1ba639686ec8dc7 0x1a2200ac7270029 0xc2437b46898b9e 0xe842a181ae8ddb)))) (q (q (q (w 0x6be48f86290cd2 0x1402334c0110db1 0xa7227ec4fd0b4a 0x16b420846d984b2) (w 0x9e416c46ef8b36 0x1bde028808a8de3 0xeae13d82790755 0x1bf62dc84b70b6d)) (q (w 0xea421185d706f5 0xa0440786808dff 0x4a381c2590db2 0x193a197c203065e) (w 0x794092464f8612 0xa7c06b81238246 0xfa42c141e5839a 0xc24032821c8e13))) (q (q (w 0x17442b684f88e17 0x137c1de83708e23 0x1aec20d471789c6 0x4c33447198d0a) (w 0x4c00881668cd3 0x1c762d8841e82cf 0x1c7e13880bb0519 0xb12390c0ad0501)) (q (w 0x2437147258bd2 0x1b72393c0130022 0x1ca600980110012 0x59a3adc3f1080d) (w 0x236432b41678012 0x1ca63b787288ed7 0x1dbe01c80370211 0xad2393c7a50e4d))))) (q (q (q (q (w 0x19a23cfc1cd01ae 0xd8424146698012 0x1ee61f784068907 0xd7e204835f0c4d) (w 0x10223ddc0ad1225 0xf623dec3450682 0x1ee416b86c5110a 0xd341a785b687b3)) (q (w 0x1efe2e487648d8b 0x19a23e0c0d7055d 0x4437446698fae 0x1f163ee80130012) (w 0x1fea18dc31b0539 0xf8c3e947c78b76 0x1ffe2b387fc8faf 0x16da405c04b0219))) (q (q (w 0xd04202483587f6 0x33400a4839868a 0x1f223a7c74f0176 0xfbc202483f8886) (w 0xb9417587689097 0x158c2f6860685d7 0x21d62c884f2909f 0x37613080dd0635)) (q (w 0x192218dc3e3126d 0x1922134c26907e2 0x1eba447c267095e 0x5cc0a2431b8636) (w 0x149c1e1412d825a 0x221621888848a4f 0x221a436c43110d9 0x1a12443c0f707fa)))) (q (q (q (w 0x12e40e3489b8d76 0x1a8635084ca838f 0x22a62ce85b10821 0x22c62dc836509c6) (w 0x22e613182650c4d 0x4be06f80db025d 0x22ee1d084870c59 0x2082469c2070339)) (q (w 0xac246ec3f307ea 0x1bba47ac26b0572 0x193434146ef8776 0x24161f1839e8d07) (w 0x82a464c2551191 0x226c3444195832a 0x4e416a420b9206 0x9e4198489b84f6))) (q (q (w 0x242644d86e90663 0x138a0cac2370329 0xb943b342378382 0xdbc1a4492185ea) (w 0x24b625a84fe924b 0x242c138826f1249 0xadc42b490b851e 0x1dac083492584de)) (q (w 0x21e420249398832 0x2b438148798996 0x24fe0198370927b 0x230a4a0c82f09dd) (w 0x9c093436786ce 0x13ba461c0c90822 0xfb420b49438b22 0x24fe49f84dc928b)))))) (q (q (q (q (q (w 0x1b624a3c3bb06e9 0xbc0f9485b90b6 0x193435749498046 0x252e41184048d5f) (w 0x169c208494d8dae 0x27c0558626929f 0x3841bc892e92a3 0x165420d49538b9a)) (q (w 0xa7c2c984f292ab 0x1af435c86870c9a 0x1a0c27949578b9a 0x106c2ca8591053e) (w 0x38421a837912ae 0x1b041ea45cd8b9a 0x255e1bc841c8d07 0x9fa4acc63b0215))) (q (q (w 0x16342fd495b84b2 0x25763808823080a 0xe624afc6f311d1 0x1b342ef496180b2) (w 0x16024b2c6b512c7 0x187c3c849678a3e 0x181c0b6860892d3 0x24a24b5c5670ba2)) (q (w 0xaf414449298a1e 0x238e12888e292db 0x21aa4b7c35710dd 0x13c24b8c2b10b6a) (w 0x1e6a116c22d0456 0x574093496992d2 0x3bc094415d8256 0x1b3426649738576)))) (q (q (q (w 0x176c224885492eb 0xbf447d485581e6 0x177a47dc5c904b2 0x25d62c4859312ea) (w 0x236a4bbc0b10dd5 0x3ea4bcc2590b92 0x174c214841f089a 0xd341a586cb0922)) (q (w 0x25ee1d780110026 0x20d62f785d31069 0x67611c823d0339 0x14024bec5f50f89) (w 0x14062eb851706fa 0x17ea155c8770555 0x203c380827f0b1e 0x21de13688aa8baf))) (q (q (w 0x1eca455c27711e5 0x7ca479c30105e6 0x20024bfc1ef0106 0x9d41a546218c42) (w 0x9e01383749303 0x8e09280230251 0x12344c1c5ef0c15 0xe840fe862c930b)) (q (w 0x58e0b180fc83fb 0x7da4c3c05903ed 0x10c43d4498980b6 0x263618582889317) (w 0x65e0cb82710dc5 0xe6a4c7c56b0c11 0x9dc371499186fa 0xef41ba499384ea))))) (q (q (q (q (w 0x265e11d8610932b 0x160a438c26f10e1 0x70c0fb4999877a 0x58a4cec0551337) (w 0x68431441638126 0x26860ee82b0933f 0x1a8a43ac8750835 0x6ec0fb46a384ea)) (q (w 0x14612780511347 0x7d242bc27510ad 0xab2012c1ef004a 0xac24d2c1d90652) (w 0xdca4d3c0410086 0xd321b9c4110776 0xa3a4d4c1b3037e 0x26ae1fc89a90b6a))) (q (q (w 0x1a82030c06102a1 0x17ec38286ad0d9e 0x1b4e35d86d28d5b 0x26b61f680a91165) (w 0x26be2f883230c11 0x26c615881690559 0x26ce1aa835b1041 0x240628484ad1201)) (q (w 0x26d61fe80f70851 0x215a4dbc7010bf5 0xc7c1564857801e 0xdfa18fc27303b2) (w 0x1444496437f808a 0x235628e88d4925b 0x137a33ec1bb0cf9 0x106a4dcc5a50b32)))) (q (q (q (w 0x250e46c882f1286 0xf9425481870da1 0x1afa0c3c49b06f6 0x126e3ef80130022) (w 0x1b4623784750025 0x4024ddc20505b1 0x6fc147410182ba 0x1c5a4dfc0c7137b)) (q (w 0x10224e0c5990b4a 0x10b41ab84f30d5e 0x102625683ed06f2 0x165e48186870b2d) (w 0x126e3ef80090935 0x169411c82410a71 0x1141bd46878b46 0xe06022838086f7))) (q (q (w 0x25f21e8c04507a1 0x1e5c0b346af8be6 0x1c4625d871082cf 0x22aa3cbc5db1369) (w 0x154424147df8bb6 0x22ae13c88d28907 0x233a469c5db11dd 0x17544d248cf8ba6)) (q (w 0x25f628e899c91df 0x19f2478c50911e1 0x96c487467d849e 0x238e2aa88e2921f) (w 0x215a4a9c42d12a5 0x113c45e4857801a 0x1c1e46a8706917b 0xcba409c9a71025))))))) (q (q (q (q (q (q (w 0x16e4485432f84f2 0xd161a288dc91ab 0x249246ec3091211 0x172c4a14909801e) (w 0x22ee1e588ba9217 0x26ca097c039025d 0x1140c349258682 0xf661e583d8830f)) (q (w 0x155e2ab83a70ab5 0x156e021804509f9 0x17c42f685ef02cd 0x22ae25f88aa82cf) (w 0x242245ec5db1179 0x1c40c34909801a 0x15542a687c4830f 0x12f40d885689287))) (q (q (w 0x19fc14e456984f2 0x15442a587c48cff 0xb5c32a80e8933b 0x19561fe892a85af) (w 0x24ae2fa813b05a9 0x137a4d2c61d0f19 0x17cc37849b38a96 0x192e2f6864a8de3)) (q (w 0x1ab62a283570d59 0x24d2372c06d0dc9 0x81c37849358a1e 0x26d641486b4840f) (w 0x15f24e1c37b0851 0x1d6a1dcc5810772 0xeac44f475b813e 0x4ee184813b0bea)))) (q (q (q (w 0x674120821b0a71 0x17cc0b286ed066a 0x4c45284bf0de2 0xc2413c806900ca) (w 0x80c00680070276 0x86e3668792833b 0x4dc00686751245 0x75e0eb85688757)) (q (w 0xc24034819d065d 0x1a600680070276 0xa6a0cec2f50ef9 0x106a197c5930b0a) (w 0x41a25fc3ed01c2 0x45c3d345699086 0xa842c482988ceb 0x4c1d586f08533))) (q (q (w 0x1c09d820300d2 0x89209dc309001a 0x80c03481b10782 0x1e92034c13b0612) (w 0x19e209dc7dd0c3e 0xadc1454203936a 0xa8643988f0844b 0x245a1d5c0d70851)) (q (w 0x176c47646cd8372 0x1e9607582b08de3 0x1f7613582b9051d 0xd32421c0c70511) (w 0xde420b489f87f2 0x23b6070893c882f 0x2392421c1bf1085 0x23aa472c5db04e6))))) (q (q (q (q (w 0x11cc3e248eb86ae 0x248e3f3875108f6 0x23aa074c65301d1 0xdf446246539082) (w 0x194c39048c58a2e 0x24644024653887a 0x1d4417a874c9233 0xbfc3ac48f391e6)) (q (w 0x1fba49ec8910f66 0x5024dac78d0b9e 0x1e320a0c15108d2 0xd8c4c8419d833a) (w 0x4ec0bf405580aa 0x1d609d807482ff 0x204a376c13b0dd9 0x4ec12548138276))) (q (q (w 0x129609d84a48497 0x249a452c13b1149 0x4ec04349278276 0x4e09d8012810f) (w 0x22008c13b0021 0x4ec46440098276 0x25ee09d897a9193 0x1a2368c13b0da1)) (q (w 0x12d441b40698276 0x17b43e2413b837a 0x181c0c38926906f 0x61e02284911146) (w 0x13ea21ec43d11d5 0x210421e48eb8ace 0x10402182aa9083 0x1f9c32987d28087)))) (q (q (q (w 0x194e2c385890ff6 0x12644c8c56b00e9 0x1266493860b0c12 0x271602080450849) (w 0x1e6c44e82730b6d 0x271e17a82df033a 0x24724e4c0130ae5 0x9cc44c49cb8a26)) (q (w 0x27362b388ce9133 0xebc00880130691 0x1b2a1b5c36f06d6 0xdbe00480110026) (w 0x21124e7c44b0951 0x1b4400480110696 0x2602368c475088a 0xdac271498184ee))) (q (q (w 0x274e0ec807493a3 0x24b60ee89811259 0x275619182730569 0x1fda4ebc5c70fdd) (w 0x276e3d989d98c46 0x12f436280550011 0x1c4424b85ff0b66 0x14044e2841f09fe)) (q (w 0x2314443837d0a2e 0x1560ee83f7088e 0x1ec220fc61f13b5 0x12d427d84978ace) (w 0x107c49845018a22 0x944c045ff93b6 0x962d981dd09fe 0x1c462e285c70fd5)))))) (q (q (q (q (q (w 0x1fae3c882e90e99 0x188c443c61d0f65 0x271616f879a918b 0x271c3d982eb0f21) (w 0x16ac2cd85ad0be2 0x188c3d749c784fa 0x1eac17a87f693b7 0xbcc16f874a93bb)) (q (w 0xbd44eb47eb8fd6 0x1eca4ebc5c70f52 0xbd43c849c5938a 0xbae13e89c505d6) (w 0x275c17583231145 0x170414a8919138e 0x67248cc5ff0b86 0x13fa48cc9190b92))) (q (q (w 0x112c28b837d0e3a 0x271630f88048e3b 0x275e2e189c78f6a 0x25ac40c88b500e9) (w 0x183c46749df87c6 0x16ac4ef87ec8c1f 0x171c2e0855b09f6 0x159c3f645178a2e)) (q (w 0x13f228bc5c70a2e 0x277e28a855b8ace 0x171c28b837f0fda 0x1b4623786d08a2f) (w 0x1d424f0c4fb0976 0x279605389e388ee 0x1974083817913c5 0x110c4f282810cf6)))) (q (q (q (w 0x21ac06b85890fa6 0x17fc248844507ee 0x170428b80550c3e 0x1ec202ac1dd0bfe) (w 0x7742e089e10a2a 0x124424b85c70f52 0x24642ff80550f52 0x13ea02ac5c713ae)) (q (w 0x20021e8c50307a2 0x1fba24bc61f0ace 0x145e2e384fb8c3e 0x20fa307c5150c1d) (w 0x187c329483f887e 0x145c248871d10a6 0x200228bc5c10bfe 0x125c28b46538c3e))) (q (q (w 0x14043d6449783ba 0x1c7431c87a1087a 0x1ea439084910cf6 0x171c02a84970f4e) (w 0x16242e081dd13ae 0x15648c85ff0b0e 0x1e3221ec5670c1d 0x17243be84978c3e)) (q (w 0x187c3fe405580aa 0x1542e285018f5e 0x21c01781ec80ab 0x145e0298023024e) (w 0x482288c5110e0d 0xac40128949010e 0x14c15d81dd0556 0x16142c4882a804b))))) (q (q (q (q (w 0x269c49384a48b13 0xf8c0c484a88bff 0xfdc2d681870932 0x12441d4837b0846) (w 0x201a0c3c0f3089a 0x1804211460f9192 0x18062d785ad055e 0x25ea383c4710f89)) (q (w 0x4c363471d8012 0x1d2363c0090022 0x15c03a48078306 0x20ae092812b01e2) (w 0xcb248cc36109c5 0x1454406494982da 0xeee1dd847c901b 0x24da23ec5f11135))) (q (q (w 0x774155497b87ce 0x9d435f49d78576 0x145401287df0562 0x3cc39782bb03ba) (w 0x1d143c785c11006 0x170c2e387f100aa 0x1cbe01884e28d7f 0x16cc0ee85111259)) (q (w 0x230c1a545118b42 0x1126079844910aa 0x162433e81a90ebd 0x1fcc0018357124e) (w 0x27743f187cd002a 0x1cd22c4c1dd0d7e 0x1fa239dc73b0c46 0x923a2c7a90c46)))) (q (q (q (w 0x1b8c3d880030a2a 0x22f422485890c46 0x16842da82750a22 0x7744eb82b10fbe) (w 0x17043a280f30576 0x15439d85dd0b8e 0xe4403e804c804b 0x112609c80968563)) (q (w 0x172401289a50f09 0x20642d985fe804b 0x7742b3851507a2 0x170439c87ed0576) (w 0x9435f85c700aa 0x10f402a87408a23 0x1afc012851103ba 0x11344b845898b82))) (q (q (w 0x12442c480f30576 0x1afc2e081dd0a22 0x233403a4511804a 0x206430685ad047a) (w 0x159c28a89cd087a 0x1c3c3c5844d0922 0x9428887830e66 0x172402a85c10d7e)) (q (w 0x942e289da804b 0xea402281868a23 0x17243c480f30922 0x15439f8711089a) (w 0x14443fa84d10b82 0x1b12012c0250b8a 0xdca022c0bf01a6 0x1562de828f037e))))))))) (q (q (q (q (q (q (q (q (w 0x61e49082eb0ef1 0x225c3b382e10ea9 0x1de417c875489a3 0x24bc39145119122) (w 0x1b722c4c039007a 0x18643fc45c18182 0x185c3da45dd8c46 0x1b8a2eec5dd0f56)) (q (w 0x54235fc0b7018e 0x1d1a0a0c14102ca 0x5f40a8470f85e6 0x203c41182228e23) (w 0x1c8e2de88fc8447 0x10e02189d30555 0x1cee090817d100d 0x1cfe02b81830241))) (q (q (w 0x1cee02980c10e75 0x1d060e085bb051d 0x1d160d981bf0dc5 0x1e26313866b03a5) (w 0x9240dd81d903d9 0x1cee00180530e76 0x1e2e17182df0e91 0x7b4124824f00e9)) (q (w 0x2604469478f8362 0x20440947cd8b6a 0x176c0798127024a 0xd9428c83948fc7) (w 0x1c4609b87108fd3 0xe72236c46d07fd 0xe6a3f6c51f07ce 0xe6e02d83650a3a)))) (q (q (q (w 0x49a3f8c0c90dc5 0x10423f9c0b701d6 0x1040d989a90692 0x16f4093828f137e) (w 0x227c1b947f58196 0x16f414781b30382 0x16c029803f0196 0xfc3f987f4807f)) (q (w 0xa1a01fc26b0576 0xff422447f58352 0x23a41ab821a8893 0xd423483ba8437) (w 0x133a01ac06702a2 0x57c19a43bb833e 0x112613d8448866b 0x42267c1c50521))) (q (q (w 0x200e13d81391376 0x1d5a1d4c0f10751 0x1fc23abc76105ca 0x210c37147f18172) (w 0x23fa403c87110d2 0x6e414448438a0e 0xa3c0e0805490ab 0x21a62de89aa80ab)) (q (w 0xa3a448c50d0a49 0x1b5244bc271016e 0x30c4c646d58192 0x22f631f804e913f) (w 0x137a429c1dd10a5 0xd7420548c3896e 0xfbc1f88132919b 0x73402381f091fb))))) (q (q (q (q (w 0x9ac15b828c91ff 0x1f0615b87c09243 0x24b64d888c903d9 0x108a4b8c0cd0dd1) (w 0x160a4c0c3fd01ee 0xe416b498d8aa6 0x2696016837085af 0x1d424d5c2b70f19)) (q (w 0x6dc456497192e2 0x22b60bd8646836f 0x6e40d981bf0d61 0x23de2ec88f693a7) (w 0x276e1f6842f080d 0x105a204c5090811 0x227a4eec3ed085a 0x6cc374489f8372))) (q (q (w 0x12f44df86c48367 0x170225ec59d0b56 0x261c03a45c1816a 0x25a4c3c51f1192) (w 0x7ba07ac0f5026a 0x147c464898703b2 0x200c2f98010826b 0x26fe23884791007)) (q (w 0xd1e1a083470995 0x25c63a880bb12e1 0x245a166c2cd02a1 0x244e449e1838a) (w 0x96439049c98022 0x22b60ba88ac93c7 0xa4a4f2c52f0981 0xaf444f42938bb6)))) (q (q (q (w 0xb940c387570e96 0x5e40548106913f 0x22e645c829c93cf 0x10602080f900e9) (w 0x29412fc25f0501 0x22662ea8898814b 0x6da4eac5d513a9 0x176c4c041b78b76)) (q (w 0x170606185c09303 0x4ea36cc0250db1 0xc24401413b8a1e 0x1fce15c87f29007) (w 0x1fb2480c5cb1201 0x11541b347ed80b2 0x22be13988ae86cf 0x3d24eec5cb13b9))) (q (q (w 0xc244df40f584ee 0x10262e58408937f 0x10f2476c5cf11d9 0x1754300443d8ba6) (w 0x17fe15d85fe8c03 0x201a3c7c00d0f1d 0x9446d4807857a 0x1c0e012870291b7)) (q (w 0x11242dc02510b5 0x175424c49e98b7a 0x145e00185168933 0x15244fc2fb113d) (w 0x269c49640558b7a 0x12f62d284bc925b 0x17fa2cbc5cf0b2d 0xbe444f45ff8baa)))))) (q (q (q (q (q (w 0x12f615e84bc913f 0x1122230c3ef08c1 0x4c36240f781ee 0x25423644498012) (w 0x102c1d98146812b 0x11b6225837a8767 0x130233fc67f13cd 0x268229bc5370336)) (q (w 0x23da362c2b70bb2 0x24416b48f7856e 0x150c265409182aa 0xf401d84f285af) (w 0x6ce0df81b2807b 0x6fe28585070f9d 0x72606381c9051d 0x268602d805306e5))) (q (q (w 0x269e23d84731005 0xd224f5c2750db9 0x232444a49ed8066 0x1b5445848958a3e) (w 0x1b561b2851d1106 0x240a25bc4b71365 0x15542c1488392aa 0x26ce32b810692ab)) (q (w 0x38432188d91105 0x27be2a884dc9107 0x191632286a5078d 0xb3603282cd0e15) (w 0x240a385c55109c9 0x14cc16c49f184c2 0xfb442087ba8a67 0xc1c18287469083)))) (q (q (q (w 0x16ac25c80448e8f 0x70427188b10b4a 0x1161b285b90a3a 0xa740e881cf01b1) (w 0x250437940d98536 0x250602d888a9163 0x1b121ddc3bb051d 0xbcc3bc46c581ae)) (q (w 0xaf428f894093e7 0xd861b0870a9283 0x2ce05981a7050d 0x2692385c93f09bd) (w 0xbe4453493f877e 0xbec4f947578eae 0x26962f989ba914f 0x4d2299c5f30a65))) (q (q (w 0x17c445149bb856e 0x1d763b1875f0eba 0x652230c5e508c1 0x66c2db45358a6a) (w 0x182416983ff0476 0x66e2f8892b1136 0x1fe43a984790935 0xffe2f885f30bea)) (q (w 0x1c7224dc5bb0e2d 0xdba2f9c78508f2 0xb4c10288a308f2 0xffc13687471256) (w 0xd4041864e8beb 0x1d3c00a81c51276 0x17cc0a586ed0bea 0x4dc3ae8331040a))))) (q (q (q (q (w 0xb4c16a892b1136 0x5fc13683ff0e8e 0xa4200ac26d0296 0x33426740358372) (w 0x4f6235813c8107 0x182c30484951321 0xf244a287d88297 0x16b443f89c2838b)) (q (w 0x15a21e4c4910b46 0xe2c1a143ff81c2 0x1dba1a1c4f509e2 0x10c420985890ed6) (w 0x7161e581c4899f 0xf2e1f0825312a9 0x1fda1f0c5f10f35 0x187c3f783131146))) (q (q (w 0x138c3fd44f58c46 0x1d4423c87f68be7 0x141c24187fa8beb 0x1be447485df0fa6) (w 0x35c2e289e70cba 0x1d442b383c90ffa 0x107c24884790c1a 0x166c2d583131002)) (q (w 0x187c2f785ed0f8a 0x193e30f87ef09ea 0x193a224c0110891 0x20c46e464f887e) (w 0x279c3a883070336 0x121434486bd0c76 0x104c18984010c16 0x9b41f080e10862)))) (q (q (q (w 0x20e30f83150f36 0x25c445584790025 0x9b449581430522 0xb4c1c181b3060e) (w 0xf84189830708fa 0x174418a879b04da 0x66e30f878d0106 0x141428382370ff5)) (q (w 0x1be443685df06a2 0x279c32c865d1046 0x1ff40cd87510152 0x10c404185a50ba2) (w 0x187c3c680e10b8e 0x141c47c4083883e 0x1a240cdc7fd11b2 0x182c30484850ace))) (q (q (w 0x200411bc5c70862 0x1e3418a83e10626 0x20c2dd87fb0b32 0x11e43e240838c3e) (w 0x18244c2856308fb 0xaba344c8010baa 0x1d1e18980d71356 0x1d3e13582950c3e)) (q (w 0x1d4e1898689083d 0x24e23aec61f0106 0x175430584850f82 0x1d440bc80a904d6) (w 0x10c41f683130eba 0x1d7630f80830b8e 0x11f62f685ef08f9 0x1d7e3ae861f083e))))))) (q (q (q (q (q (q (w 0x1fec4e585070ff9 0xddc1c387d30906 0x1be4497886d0bbe 0x196432e88d91046) (w 0x2a43a789e70cae 0x17b43e2875f0ea2 0x10c43ae85ab0bde 0x200404185d50b8e)) (q (w 0x1aac3fe43878c3e 0x1d1a3a7c55d0ace 0x20c13585d5052a 0x66c45b47478c3e) (w 0x182c30484850ace 0x16ec3fd87470b8e 0xc4c40083870b36 0x20c2ea84310c3e))) (q (q (w 0x7044b8828e8107 0x9ac14a89ab1212 0x19240c782c68337 0x99c1ea85eb08be) (w 0x18cc1ec89510d92 0x1de20c7c8230c8e 0x20e327861f0106 0x1e321c3c3af0891)) (q (w 0x93c37b43af862a 0xce42b443d987be 0xcdc21f80ad13c6 0xf7e4718800866f) (w 0x20c19b80e109e9 0x107a19bc61f0f1a 0x1d4c19b44499146 0x21043e9445f8c3e)))) (q (q (q (w 0xb4c3fd83990f36 0xc4429a8551077a 0x79c0f083cb0b06 0x35c15782b5121a) (w 0x158c49c83810f8a 0x52c1f484850ace 0x194c3058609130a 0x188c20983ed0fee)) (q (w 0x117c3a884f502f2 0x9f418983370baa 0x1cb404180ad004a 0x1f4a1e5c61f087e) (w 0xd44282838d0732 0x11c43785df0702 0xfa431c86f50ace 0x203c30489150296))) (q (q (w 0xce4329841f0cf6 0x61c27a87210826 0x95c2d4833704e6 0x9413e83130796) (w 0x10fc3968083015a 0x15443fd43378c3e 0x7843fe85830a0e 0x141415782b503ba)) (q (w 0xf7408385df01ae 0x194c20f865d0dea 0x1e3433d880f0672 0xf843e283150f76) (w 0x16bc2d185ef0bda 0x187c189843f066e 0x20e04180ad004a 0xad40f381e10b05))))) (q (q (q (q (w 0x25d446d41e1855e 0x51c03c809083cf 0x18ec33389e7028a 0x18ec08680a902f2) (w 0x96c48d40798152 0x187c04188048123 0x112427d40838c32 0xad62b1871c828b)) (q (w 0xe1a19bc47108f2 0xce6303856308f2 0x158c1e5c4790e0d 0x117e24885d30c0e) (w 0x107c32984f588fa 0x15a630f87510fde 0xa422d1c51f1031 0xb5444d81b30292))) (q (q (w 0x2062327c26d0ea2 0x236437985df0a0a 0x181624286050832 0x1f1422d85630b45) (w 0x181423c84a908e2 0xc94452817f07d2 0xfb4200889d0c9e 0x104c4da87510e5a)) (q (w 0x18342b187068c9f 0x24743fe46c988f2 0x14141bb84ab09d2 0x1ff42e883388def) (w 0x7043fd850708e2 0x141c2f9471d8522 0x5043fe802d0056 0x9bc138891d0dd2)))) (q (q (q (w 0xae282871d0b66 0x9041c587d70b01 0x5c40bf80870216 0x178448380990056) (w 0x141436486f70b2e 0x1bcc49785df06ee 0x190c411865d0d76 0x240c24286810d0a)) (q (w 0x193c3cd82610416 0x26d4070841f0ca6 0x187c39687510f1a 0x15a420983ed0862) (w 0xae04186190206 0x50613581b90449 0x26ac38f81b30515 0x90623e8688844b))) (q (q (w 0x1d4219cc4710671 0xa54135861f044a 0x22d4196402b8056 0x63c3e9815307c6) (w 0x42c12382450716 0x1a2c3118619105a 0x1414364865d0d02 0x106c32186f30bbe)) (q (w 0x1aec07083ed0b92 0x82c24289030d0a 0x194c27a87ef04c2 0x1e343e1879b083e) (w 0x1d4421f87db0e56 0x4cc16141538106 0x63c36081fb0cc2 0x54c0ba817b07aa)))))) (q (q (q (q (q (w 0x165c2f58907013e 0x1bcc20d85df0dee 0x190c34588230d76 0x240c10586810d0a) (w 0x13d43f783ed01c2 0x10fc3a880830c32 0x188c20f82610b92 0x1e343e1879b0ca6)) (q (w 0xc2c3b087db0e56 0x54e30f8751060e 0x5d62a885190af5 0x11e419c8471106d) (w 0x1fbc2ea841f0922 0x1ffc40c418f9002 0xd7a112c5050a0e 0x116c25442c392a2))) (q (q (w 0x37c3a786050b46 0xb0c335864703a6 0x1f6c39584010206 0x1dc1f684130f86) (w 0x208c379882f07d2 0x10fc11285df0dea 0x14ec404435f8b8e 0x12bc2f084cd0672)) (q (w 0x116e43983e9111e 0x17438481eb0115 0x7ec10b82150a76 0x19c422d835f048a) (w 0x8942ef86fb0dea 0xcac49388c907d2 0x1cb420f817f0482 0x1fec2e383ed11de)))) (q (q (q (w 0x6cc046819f0336 0x104c4848971051e 0x1e6c1858761031e 0x40c3a8843f060e) (w 0x9ac14a89ab0baa 0x200401581530c3e 0x9b419c402b8c3e 0x5641ea41538be2)) (q (w 0x13e03b804e831f 0x126025804901b1 0x228c46783270569 0x36620985f108e2) (w 0x66e1f18491139d 0xf8c0cd88b502fd 0x10f43fe88e90fa6 0x177c32985050e5a))) (q (q (w 0x1bd443d81cd087e 0x19cc40787ef0c86 0x20c3c689e311da 0x1a220f5c779004a) (w 0x96c1f0879b0646 0x1fec2b3885283f7 0x1754474850d0ffa 0x66c4ed87ee842b)) (q (w 0x1f4c1f188b502fe 0x177c282872d042a 0x203c31c86f5087e 0x940fd87210cf6) (w 0x1de40f58801015a 0xac30f8751083e 0x7ae0af832c8057 0x27920fdc5cf1105))))) (q (q (q (q (w 0x85626a8995000e 0x15ea024c0490219 0xf742b385150782 0x8962368422842f) (w 0x1bec321863b0091 0x172421f88e90de6 0x21ac1fd83ce8093 0x1243e9844b0a3e)) (q (w 0x5e4041867f01ae 0x1724248843f0152 0x279a120c7c30fb6 0x20bc31d84f1052e) (w 0x23a428586f30df6 0xad62c985c9087e 0xf3c1cf82151069 0x112c28f80590b06))) (q (q (w 0x90412b82b50fa6 0x157419384011192 0xfa44e687fd119e 0x17c4451872d114a) (w 0x125c015861f0483 0x66e0cd87d284af 0x15ac3fe81eb0092 0x1f6c45188cf139a)) (q (w 0x1263cd82610f86 0x1f14225821706f5 0x16b42f784290846 0x98433f80d70092) (w 0x20c2e4861f0f36 0x213c21f80a902f2 0x95c24b85d30922 0x1ff2024c6530056)))) (q (q (q (w 0x73428284eb0ab6 0x1be414c83770bbe 0x195c32e864303f6 0x194c3c680e113ce) (w 0x1e0c21f80830fde 0x142c37541eb8c3e 0x1240f5802a84af 0xfbc07481fc8093)) (q (w 0x279c41184070eb6 0x199432d82c5025a 0x1a3c34886930cee 0x91400c805e81d3) (w 0x1e419e810d028e 0x1acc34a863b0cce 0x662ca8267080e 0x19dc03c82290589))) (q (q (w 0x7ae1128428825b 0x4b6379812d0df5 0x90c38485050bbe 0x7f621f81790106) (w 0x20c0fe80e90679 0x1dc21f80a902f2 0x5e4041801881d3 0x1f6c395843f0152)) (q (w 0xd0a00cc61f0f86 0x1e419e810d0456 0x1a6441786950c76 0x241c1d086a90d66) (w 0x3a42c585e90bd6 0x2a40bc80830032 0x1f0c3ed872b087e 0x1ff42e280770826)))))))) (q (q (q (q (q (q (q (w 0x661e083b10c3e 0x1a4433288230765 0x20c07481fd067a 0x3a621f80a902f2) (w 0x8b412185050e11 0x20bc34a8079067a 0x101c03cc6a90d66 0x5e404185930b2a)) (q (w 0x7f62e2843f0152 0x3a42c58079120d 0x2a40bc808303fa 0x241203cc5c5087e) (w 0x23a43e9844b00b2 0x5e4041812c81d3 0x20d4152886a825b 0x3a43e982150896))) (q (q (w 0x1ff4248840111d2 0x241c09640e987f6 0x208c19e84070b2a 0x3a437d86f50d2a) (w 0x643e280790aea 0xc8c2ae87fd0f36 0x233c4e68499109e 0x20c20984911146)) (q (w 0x175414a80a902f2 0x1f6c396872b087e 0x66015861f0f86 0x3a62ea89270295) (w 0x22a096c72d1191 0x1643f6805d094e 0x142c33387d3028e 0xe044ed86eb0d66)))) (q (q (q (w 0x4b41f480a90ffa 0x1fbc39680e900de 0x12430f88010032 0x25ba02ec02b02f2) (w 0x1f4c3fd850d10ce 0x4b402e897b126a 0x171c074806f07d2 0x12405480190fde)) (q (w 0x187c3968801087e 0x15ac02040198056 0x124449383c90c1a 0x1f6c395807880bb) (w 0x187c3fe84130f86 0x1cb414a805d0782 0x17bc2f687c507c2 0x17b43e282170c3e))) (q (q (w 0x191a02ec61f0bde 0xb0c03d822d01be 0x9a419e89e7021a 0x1a5431d8823111e) (w 0x1bcc37d86f5105e 0x20c25685070bbe 0xfb421f80a902f2 0x95c3e940798b8e)) (q (w 0x2a403c87fb0906 0x1fbc3e187db0e56 0x85c3fe40798c3e 0xf843e2805d00f2) (w 0x16ac2f085ef0bda 0x187c02488010032 0x230200cc41f0056 0x2a4442402b87ce))))) (q (q (q (q (w 0x17623c80d88093 0x1d4203cc8510bbd 0x10a406b89e70796 0x20bc31d84ef06ee) (w 0x141c2ef86f30df6 0x1ff42ae85c5095a 0x12444e688cf109e 0x166c2cc841f087e)) (q (w 0x187c2dd87fb0b3e 0x1ee30f88010032 0x3662cf859903d5 0x41c47481710335) (w 0x19ec407865d0dea 0x10fc3fe879b0f76 0x182c3c68323015a 0x273406c80d70b32))) (q (q (w 0x2b438184910b36 0x273406c80d70ef2 0x642cd80830922 0x263a03dc61f00f6) (w 0x2762096c075114a 0x1ee329861f00f6 0x20bc20c879f09e1 0x15742cc85a111b2)) (q (w 0x16643058609090a 0xe3445e41478b36 0x1ef42ef801f0c4e 0x208c379810910de) (w 0x5ec13282630c76 0x82c35e86b711b2 0x10fc04184191272 0x7e26780e107da)))) (q (q (q (w 0x1baa0a5c7c70ef1 0x181c2b387fd0a0e 0x42a00fc01f090a 0x1e6c45688a5009e) (w 0x254c13081d10c7e 0x18ec48182991172 0x1bcc37d864311b2 0x10fc04185070bbe)) (q (w 0x1cb43e187db0e56 0x9843cd404f81c2 0x1214302820b025a 0x1ff42b3896b0c0e) (w 0x8dc00f80ab009e 0x20c396878d01c2 0x16641f68783087e 0x7e0a587ef0b36))) (q (q (w 0x1ec00c861f1002 0x5ee03d84fa809f 0x13c0bd88ed0f19 0x13e20f861f0106) (w 0x66e00c861f0295 0x10fc0cd850710c1 0x1e4a0f5c17b0b8e 0x12241ae84f1031a)) (q (w 0x1b9c2f485eb0d3e 0x4bc3198647111e 0x141c2e383ed01be 0xf2a097c873095a) (w 0x8b419e41fd909e 0x7f43028105025e 0x1e6c3a880e900ee 0x20c30c87c30e5a)))))) (q (q (q (q (q (w 0x1bd430f859b0b32 0x71437d8695105e 0xc8c03d88d90b12 0x12b42ef86f3028e) (w 0x171c1f6843f0a0e 0x2ac054804f0032 0x1ee0cd817b03d6 0x1cb407486c50c09)) (q (w 0x182430385c70b42 0x1de42cc859b0ace 0x6430f807b0ffa 0x5ec1f6804f087e) (w 0x1ada03dc653083e 0x78406b84190446 0x2614305899d090a 0x9421f85990b42))) (q (q (w 0x16fc0bd83ed015a 0xfa403d827d0802 0x13c30f872d01d2 0x1e6a00cc0190b36) (w 0x10fc00c83230122 0xfb403d80ad009e 0x188c3fb861f02f6 0x18644e286530c3e)) (q (w 0x13e30c89c48033 0x226c04b832701fd 0x38442d407b8272 0x2ae24881528123) (w 0x1cb407fc2f90d61 0xe0058003001a 0x14bc29980950b6d 0x232412880028017)))) (q (q (q (w 0x1254250800b0afe 0x11c41c3884f0ac6 0x100405582dd08f2 0xe329826d0032) (w 0x274a005c0ff12e1 0x25c2006c1b305f2 0x6e448b80958c3e 0x4a055c14300d2)) (q (w 0x2ec0a4800b040e 0x2e0a182dd019a 0x2c148807b0019 0x1754055847908e2) (w 0x40c00185a70ba6 0x107c136801905ba 0x2e30f87788007 0x17400f40038006))) (q (q (w 0x36001861f0ca6 0x16642d0899705a5 0x226c35180fd0922 0xadc44c8323115e) (w 0x6416e8103001a 0xb3202ec0030b32 0x1ee03a817f049e 0x52055c61f0e59)) (q (w 0xc8c45780fd0826 0xa5415b889911de 0x17410889bf001a 0xb7430c84010206) (w 0xc2d081430032 0xe005841f093a 0x20c19d80910289 0x640ce80ad087e))))) (q (q (q (q (w 0x26fc06a400d8006 0x7340cf867d00f6 0x190c423887b0506 0x9f408186f30df6) (w 0x1cb44528327064a 0x20640488336802b 0x177c329833b0a0a 0x3419388a5002a)) (q (w 0x1004081819d057e 0x9f421f82dd0106 0x1cb449e80ad004a 0x3600c800305ea) (w 0x5fc004806507b1 0x1a34376892b11ba 0x3413983230abe 0xbd4396893d05ba))) (q (q (w 0xe20f80190006 0x77a006c45f1001 0x16cc13789cb047a 0xa443e986c903e2) (w 0x11c1bb838b0a0a 0x42c49785df0132 0x197435d86f3020e 0x82c3428643090a)) (q (w 0x7c3f780e11206 0x194c19d800d04a2 0x10fc16e80830372 0x1e6c3c682610b92) (w 0x61c17587570c3e 0x240a006c0030032 0x107a00ac5df1062 0x2234383400d801a)))) (q (q (q (w 0x3a412983e908f2 0x187c396841f0ca6 0x640018757001a 0x273406c82408007) (w 0x35c07087ef0922 0xc30f88010ea2 0x16544118406801b 0x344f3867f0cb2)) (q (w 0x1d44054843f0106 0xc30f878d0b92 0x11240b1400d883e 0x21dc08182b71132) (w 0x1d8400687790646 0x23cc30f875105ee 0x1d2a006c0190006 0x1d4200fc2fb05ca))) (q (q (w 0x3400f879b05c6 0x1e62001c0190006 0x7c16e81b911c6 0xb940b3801905ca) (w 0xc2f88757030e 0x6e41ef400d8032 0x64171875105ba 0x1d5c006879b0f8a)) (q (w 0x17c42f785ed030e 0x1d22001c0190006 0x1d52006c2f705e2 0x2152006c00d0e1e) (w 0xc0274019856e 0x7e1ff88268007 0x256a02ec8ff053d 0x6d40f7407b8352))))))) (q (q (q (q (q (q (w 0x2460ee89de8107 0x209a056c36b13dd 0xd9427040d5814e 0x11fa06cc51f037a) (w 0x16bc30840e984ee 0x3fe2a788c281fb 0x1f9a082c5510b05 0x213c368412f8c3e)) (q (w 0x122209cc4910ba6 0x24020a2c3cd0dca 0x1e621985c500f2 0x171c1bc850b09e5) (w 0x5260c485dc828f 0x26f20a9c4d70b6d 0x59e2de826b056e 0x1ecc3ac82ed0f21))) (q (q (w 0x404093417b8eae 0x1ebc49487ac8203 0x1e841bf850b0a1a 0x61e41e85de82ff) (w 0x1e3a0cdc51b1319 0x110c46d419d83aa 0x2fc48b41c58a1a 0x10cc2ef41e18b7a)) (q (w 0x7f605f874483d7 0x81e1d283ad0ab1 0x6c437180bd11e5 0x82e0fe8769005e) (w 0x24c210ac51b0f61 0x7a41e7421788a2 0x85c1f1890508de 0x10dc2ef817f06ca)))) (q (q (q (w 0x1ecc44981390f52 0x1ec401288870f56 0xbf4143880f0dea 0x2e405e87350e9a) (w 0x6f40da87590dc6 0xbc04c819f042a 0x23aa0f4c1fd0ed2 0x15143d942158ba2)) (q (w 0x145410a42178d6a 0x1eca10ac2170f5e 0x88e3da82178c26 0xa1c33c8829042a) (w 0x6c40c9875905fa 0x314371874d0322 0xbc04c819f0172 0x1da40f487ad0f62))) (q (q (w 0xc6c0bf422583fa 0x1ea421b85df0a0e 0x221c3d541398272 0xa1c40786f50272) (w 0x2640cf82510416 0x7a43d687b1004a 0x89439a81fd0ed2 0x85209cc2170f6a)) (q (w 0x24f414386791052 0x1d640e581910326 0x67c10b87b50272 0x1eb43d8802f0132) (w 0x4e60fe876903d2 0x20ca0bfc4430991 0x6462dd826b056e 0x96c0d482e704fd))))) (q (q (q (q (w 0x72e183874c8327 0xf0a0f4c48512ad 0xbc43fa41fd8bce 0x942e387728417) (w 0x9c405f8054842b 0xa6c0ab80e680ab 0x249416b40e7853e 0x55e1fa83f3068a)) (q (w 0x1092112c59910b9 0xdd2076c3fd01da 0x97a114c02d077e 0x1c0446f409d813a) (w 0x1544004422b90e6 0x754041422d8a96 0x8de029899a8107 0x71628689750389))) (q (q (w 0xe6a120c44f11ad 0x4f416a425388aa 0x4f2007c00f04f2 0x8ec16982d104f6) (w 0x17c4304860b001e 0x2ae0558714801f 0x228209ec54b0af5 0x80a12bc25905e6)) (q (w 0x80e12c883b0352 0xdea12fc50f0a01 0x139c290426389ce 0x99e273838084cb) (w 0x1402134c4b50a01 0x139c26042838976 0xad6273862a854b 0x140215fc5670a01)))) (q (q (q (w 0x13fc28042c389f2 0xb3627e8500858b 0x77a16bc5030a01 0x139c1c141df89ce) (w 0xc6e289850085f3 0x1402196c5d90a01 0x174428043378a2a 0x7760ee85008673)) (q (w 0x140219dc56f0a01 0x15b428043438ac2 0xdd61be850086bf 0x14021bdc4f70a01) (w 0x76c280437d926e 0xe06494850083b7 0x14020ebc1d70a01 0x275c280438387a2))) (q (q (w 0xe3630785008717 0x140209dc13b0a01 0x23dc280439b901a 0xec625e85008743) (w 0x14021d9c8cb0a01 0x139c29b40918122 0x163c2ca88b2877f 0xf2e48385fa8793)) (q (w 0x19ec31b86390e0a 0x2c418083c9050a 0xf461808826879b 0x77416243d9814e) (w 0x2582162c337065a 0x1ba2196c51f07ce 0x10fc2ef43df8c3e 0xf9e21988e687c3)))))) (q (q (q (q (q (w 0x8d203ac0ab00e9 0x2ac12542358156 0xfee05584a48497 0x249a1ffc0ab1149) (w 0x2ac04344258156 0x10f605586fe810f 0x21f21a6c0ab0699 0x2ac1a744498156)) (q (w 0xd260558348869f 0x232222dc0ab11a9 0x2ac4d4445f8156 0x11f605589e888db) (w 0x20aa1c6c0ab0719 0x2ac434447f8156 0xec605583b08907 0x261a09ac0ab0269))) (q (q (w 0x2ac44a44978156 0x129605586d48933 0x112253c0ab1375 0x2ac09640458156) (w 0x2ae05589ec825b 0x21d2257c2110aad 0x23c225ac8d9105e 0xde42e5892f0da6)) (q (w 0xa1617482848977 0xb32174c0ef00e9 0xafc30344bd866e 0x132643185de8983) (w 0x72615c826b0391 0x1eaa15cc11511e9 0x1514101441f883e 0x12e41a7420385fe)))) (q (q (q (w 0xfdc05c8410899b 0x6d40e182670892 0x16e402d84a504a6 0x16c1bf425386ca) (w 0x24615d8091071a 0x23820fec26103f9 0x146c38b44a58a3a 0x208c18183ca899f)) (q (w 0xadc14744d58e02 0x9dc3d244d784d6 0x13ae28f898889cf 0x926127824900e9) (w 0x93e2de80d313c1 0x236a27ac599129d 0x11ec35744f784b6 0x13e6219841688f7))) (q (q (w 0x20ea27ec44311cd 0x20f41f344ff85fa 0x1154129450189f2 0x1146228841e84a7) (w 0x107a229c453083d 0x61420f449f893e 0x11de23b841e830b 0x107a23cc479083d)) (q (w 0xf7420f447588ea 0x1246248841e87bb 0x107a246c48d083d 0x125420f448f891e) (w 0x124e249841e892b 0x107a250c4a1083d 0xf8c20f44a38946 0xf961f2841e87c7))))) (q (q (q (q (w 0x107a1f4c3e9083d 0x112c20f445788ae 0x1136226841e8897 0x107a222c445083d) (w 0x11c420f446f88de 0x6060c0841e88e3 0x107a0c4c189083d 0x12741e9441f8952)) (q (w 0x116624e845887a7 0x1ea210c51b0841 0xf6c0ba407b85e2 0x1e6284807882eb) (w 0x105a1edc5cb07cd 0xe9405643e78b96 0xe9601d8788815b 0xf6a20bc5cb0a01))) (q (q (w 0xf8c2c1449d8de6 0x174c248884e8953 0x1276417849c8a03 0xb32281c1c1096d) (w 0x225a0f1c58103c6 0x125430642cd8382 0x20bc37983e08a1f 0x1e8c30f87da8a27)) (q (w 0x71e28d81c68a2b 0xf0c20d84ed053d 0x172421f83ed01c2 0x143a1e1c8d90c86) (w 0xa5c0a344ed8af2 0x145425842978b26 0x6be28a81ae8963 0x1b2287c5150c59)))) (q (q (q (w 0x1454323406d8a2a 0x14be28a869e8a43 0x2162299c5150c5d 0x145418e45378a2a) (w 0xd1628a8344863b 0x20822a7c5150c89 0x14540ab45578a2a 0x1456314850e82af)) (q (w 0x4f2260c3390981 0x12dc4e8413d8686 0x11ac1e9455b8b72 0x157e22f858087a7) (w 0x12a22b0c05903e1 0x187c3d344a98a3e 0x15a61f4841e8acf 0x15fa2b6c3e30739))) (q (q (w 0xefc2db424b8496 0x159e2b387e68adf 0x77419b825103dd 0x106a2c7c1b9056e) (w 0x123426045a381c6 0x13741da857a8b7f 0x17460778120876b 0x142c1ed83791161)) (q (w 0x17760d489788bb3 0xb362dd82bd0599 0x2d439f80f500e9 0x9340ef40f581d6) (w 0x14c11b81c903e6 0x7042dd82bd000e 0x208c43986a08393 0x7ce0d1855683bf)))))))))) (q (q (w 0xfbc1f880af0806 0x208c43984050816 0x14341ab86a08bd3 0x14fc0f945eb8876) (w 0x52440941f38a8e 0xe7a2f9c24101e6 0x512302c51f07c6 0x1f40ac822f0a4a)) (w 0x2774497890109de 0x236441788730d3a 0xd5c37986f50df2 0x292c379095a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372529668),(1,5704785945),(4,128657491853445),(5,12080128052),(6,810742501396193341),(7,77078097654304170831085724),(8,128657491853459),(9,128657491853475),(10,292185284589678529463749853209),(12,846777347407716500),(15,217903743264660562530653118484),(17,7969822190145161576581),(18,974901),(19,1026937276964839561),(21,1085497266058690705),(26,9002857884217955950740),(30,13208400238713586335751),(31,972894629782790297),(32,968374536876777616),(33,7010591510956984156304),(34,8449581680389965390002),(36,1531271707766267929),(38,1188963496839159812),(39,2080833),(40,1044936280230731909),(42,65289853518031260963217555),(46,6288121434509033374426057467412489),(47,25942501580785586235662040977341916589098669228036),(48,56825417187140972093513861),(52,102815948365981),(54,1823983139865886726),(58,11678236816),(60,463926292795432998),(61,11363649248705267540013),(62,99135754527523827993837585),(65,8560320675683251912867),(67,12819243169),(72,77077913294947074067079270),(74,815240602995662876),(78,1387141674135920659),(82,1387155418501259283),(85,108312969625746),(86,604187585586018543077418508493),(89,11363577188362316259333),(106,11363464595622852796441),(108,1085493418573504685),(110,11437512782895235981337),(115,6288235307460345269194200354848786),(116,9076766462650938220691),(118,9076770979995400216723),(122,63475394755841556644831379),(123,7932942225441276723347),(125,819742003801809042),(126,9408947493956987895987),(127,9003069581441411424420),(128,534854781291855219797137703048),(130,8892375604549595537584),(139,68725181513781),(145,7969745628951496278164),(150,77078245480487476698267792),(151,14227767361),(154,8892235968220457369758),(156,117109062541376),(157,1099010815598895206),(158,8892389116999154401382),(160,1098981675453817005),(162,38085258972452033805811718),(163,13208332681419566948390),(164,139648782508177),(165,134698496720948),(169,619044377583638984890678395045),(171,3969702804136291953267514457869339968411844612),(174,7969822189595405746312),(177,117658147291287),(179,959367338091774085),(186,1085498367449604297),(189,12483657789),(191,1693418337855938585),(192,88521357598816),(194,88521223381088),(195,188574163861592),(196,88520954880096),(199,12913288357932669026327),(200,125906363785364),(201,1387164214527172653),(202,128654404575399),(203,815249950053007424),(205,1085493418237755565),(206,6789226072975619637384),(215,170159296342070068353503555246717845684228),(217,99516876472444),(219,1062977070777671843),(223,125357748199527),(226,267425577109543161499457191961),(227,1085493416425791651),(228,72846340952455439746900071),(229,851283146057449500),(233,1324087980348203042),(235,102815948365926),(237,134706349072486),(238,12282290278),(239,126034501659974905216278596),(240,7859155248048000762003),(241,72846562326909969570537574),(242,6288081817707545731848874188267570),(243,32644834507274264206811172),(244,846818388839539144148914872342),(245,1693418338057379913),(249,2211032737889233837254991509766148),(253,124824837894019089818902553),(254,124826203092707527279206455),(257,4612149944718035689517),(259,130307430506668),(261,11363649248705133256724),(266,14362771575),(267,1040448),(269,463926292661215268),(273,2080832),(274,9113650942499590938777),(276,125358554259597),(277,126035128867289459990167588),(278,1085497817693896837),(282,131403519107230),(283,8560320675682781962373),(285,131403183644834),(288,64987179224166896868991112),(292,11879686302),(293,8892402629995650195614),(295,959369537115234437),(297,8560320691627378286695),(299,26599504347345279731015709),(303,132506789388390),(305,13423403111),(306,1080992018976014439),(307,14362927207),(308,15369789542),(321,15772442726),(322,93089465064845414636953620),(324,846777897163456660),(329,7932928714643804045465),(331,108202661276641798750887959),(332,1396149973036613654),(336,15385071002865149583433),(338,1053967672365301863),(339,13909241395077481668628),(340,139650796044470),(341,855785096552431766),(344,6653284013773808845578436851466244),(345,35667148997762392720318484),(346,1053967672365326439),(348,74356944617485932942270613),(351,140203907735654),(353,9076870068534930620518),(354,1085491768299282534),(358,125906229338259),(360,855787295844155546),(363,9076870065234516426854),(372,824254399589310608),(373,12482748469),(380,100067035111527),(390,7932955736791659724959),(397,132506789159014),(398,311980235037580650697946431494),(399,1107988325019869359),(406,1085478024404041873),(407,1396170314471628838),(408,9224227824150619988131),(409,117657945448533),(410,1144019320927797409),(411,16175145062),(412,17114783846),(413,131407411535974),(415,89070240825411),(417,132507192090726),(418,32039744327097051387052036),(419,1603340847951945795),(420,108312768168068),(421,109412279795844),(422,116009349562500),(423,124805442584708),(431,140203773485158),(432,8892375604549394178212),(435,9002970490153102155909),(437,1053968221517553861),(439,1053962173935091798),(440,954875284611965060),(441,604183655912936430039030988932),(442,118210990497894),(445,131404995551334),(446,9408924959464767225958),(447,14362935495),(448,1148550411500175462),(449,9076870065235590168678),(451,75566940623005555088785586),(453,855784544783220838),(454,8892159406475358306406),(461,1085498367919104102),(464,855784546662498406),(465,4381515513062185260660959420293265),(466,19949268479188367631859716),(468,8191327264457341788313),(469,9076798001593970114583),(471,819723306264944699),(472,8375637058863494217830),(473,9076883580983482826854),(474,604187585733610511715073278157),(476,1085498367650930864),(477,59155595175988692269867840611656941636),(479,125359560679527),(481,1022575348487643492341189591065),(483,1513262256791060496),(484,37782916756040583452450836),(485,940937193163728707974544719892),(486,37782916756040582982565917),(487,72846340902935088990855344),(488,11363757329598631878676),(489,1144036911503073377),(490,12913288357932669026334),(492,11363757329598631878681),(493,206715098947657),(494,132505178579040),(495,89070240825409),(496,1693418338057363481),(497,132505178546272),(498,114912455172192),(499,103366958029716727928602697),(500,132505178087520),(509,9076653868811560362128),(511,140200551866512),(513,107598235323379625314517013),(516,31133566489239492302782484),(523,463922444504809545),(527,999917878492004448),(528,132506520682669),(530,140200551833744),(531,247607956756579826726766428164),(542,8191327264458147430550),(546,119311441764448),(548,70125667436400930001584260),(549,119311441666144),(550,119311441272928),(552,119311307448416),(553,119311307055200),(555,119310501748832),(556,977398781112287329),(557,69218973125745250625945748),(559,16174686366),(560,15827869416879370706970),(566,116010624786578),(567,14698586208),(568,14698127456),(570,14295867488),(571,14295474272),(572,13758603360),(573,1130520617008996476),(574,75566940483364826897465493),(575,65289927187899670227787924),(576,228705331486793),(577,959382731456159892),(580,1648386740300103726),(581,1085493416627118216),(582,140202699612256),(583,122610244640864),(584,140202699579488),(585,122609976205408),(586,140202699120736),(587,8892235968219853389982),(588,8892235968219115143304),(589,574473397570472579474476269700),(590,197369250111561),(591,14967054432),(592,14966988896),(593,14966595680),(594,9003042556543233196165),(595,8892235967670567338142),(596,1085497266058690656),(599,131957302001709),(600,31133492715769044853112836),(601,9261121310098747441318),(602,8376927351593282970459234346778646),(603,9003096604688644874404),(605,267426182052135883570458206230),(606,1085498365368909926),(607,846786653429897556466059370521),(608,1148555360108003430),(612,35667148997762394196836372),(614,125909316288644),(615,604187585401524071394964701316),(616,837768498280669245),(618,1032479775680763189848315240468),(619,1098978926540390548),(624,8892375604548789969060),(626,1062977070777794724),(627,9076626847212990832787),(629,8892235968219987607705),(630,77077913398533715062415456),(634,1112507869512106132),(635,3837319117088104030244),(636,103367511472574634396368969),(637,14362001473),(638,1693418337990156313),(639,11363649242107862163485),(640,1148550411902967904),(641,9003096604688644874421),(647,1783450743219552262),(648,98967589756989),(649,1616857144392065049),(650,163421989087109479419942584324),(651,65289041744179733653012613),(656,1765436344710070278),(658,513166747051290671220402105835452795265030),(659,124826092412250233525387314),(663,1769972933713297474),(665,1806001730732261442),(666,131403183644839),(667,262470491963644309505084358662),(679,29017208385589903601303558),(683,262470491963644302907209203716),(685,72846340952480183121256612),(687,1085498367650955422),(688,8560194570494498078865),(691,1736788),(692,8892330561403274535008),(694,72846340893919642727284832),(695,619044377583634481289775898727),(697,900808995714924616),(708,12618536781614682906631),(711,1085468127658352742),(715,302086991478316143573624832025),(721,846786653429897554816791928851),(735,9408965510004562772064),(736,729669461565677620),(742,31435871731112846156939289),(744,55617339931267281554931848),(747,15385147566804842225700),(748,4353927053985891147849),(750,31435797948633004120645677),(756,4649849670899222089395720289248164417368203270),(757,13135613063734913310793),(761,5152341170814031918944750272716936),(762,112708264132636),(767,1148518522240049296),(768,77078282238853341443973270),(770,8892303531561588949088),(774,140203706269886),(784,16106922049),(786,8449410519962276364451),(787,14499438098204019703812),(788,14647012050793696116740),(792,15089733908562725355524),(794,1697905443735109652),(797,3547417),(800,3252489),(801,3383607),(804,15385134061506068627506),(805,1148553161084854462),(806,3481959),(809,1966145),(810,9076798002144061104275),(815,59487841456460034544122383587886252102),(819,3547421),(820,1053962173800874068),(822,3252519),(826,116556621676597),(827,3383611),(830,828757450333233285),(833,14462814860124271362078),(835,1112518866104737967),(842,3547457),(843,3187055),(846,3514697),(849,1107989974287311011),(853,108203214782563847118823462),(854,2535603289261842384427231021072429),(858,1603340847884836900),(863,815240603264786496),(867,1053967671761666148),(869,963859390498111574),(870,1098981125563719828),(871,3449189),(876,1396149973036736534),(878,810737003167514676),(881,89070240825408),(884,89070240825468),(885,57180443811860),(887,1130522268021661844),(888,7932955736791659724953),(894,75566940582470409327886514),(896,3416445),(901,604186074354943536047022768328),(904,56826413320329801267052684),(907,604184865318429938479321612420),(908,93998336303003415255498774),(913,7859159753297432559769),(914,94904624722236330264117290),(915,128657491853376),(916,1053962173263806516),(919,73753035317191151377883269),(925,55617339989812977199136901),(927,6789108968389319229585),(928,1031425481885761684),(930,99516876472384),(961,14362787959),(965,810733699196231739),(969,1603338098971279396),(971,999917328065290387),(988,1531273906991308820),(991,100067638698036),(994,128657491853436),(998,7969961814379738636420),(1006,9002835366218879410324),(1007,968375087236694163),(1009,65289927187904619238072468),(1012,72846230213461798211363014),(1013,102265050865717),(1016,959355791340642368),(1017,7969817698090406273160),(1025,8043699253277296402579),(1027,1098981675319369792),(1029,84628054328761381772492817),(1031,3416373),(1032,3088693),(1033,74355727132375418508853392),(1034,13422796872),(1035,1638472),(1037,7969898764533436194964),(1038,228706338275416),(1039,9002826357370357227668),(1041,3416405),(1042,11437841596249796960306),(1043,1387141674270367764),(1044,3481957),(1047,3383655),(1048,3088695),(1051,1148555908320166012),(1052,186922882998339),(1055,116561655046169),(1057,13208400242012121243718),(1058,9076798002144061595846),(1059,3547445),(1060,900788649783173165),(1061,1531273906991308868),(1062,9076798002144061595798),(1067,9076761955752708694168),(1071,101715093749812),(1074,11878793260),(1080,1098981675520925859),(1081,3416421),(1083,9224227823600461521050),(1084,267426484283635823773781475396),(1088,1107986675685154966),(1091,794688),(1092,9408668240540568117398),(1093,8892375579808771711112),(1096,13134581738870489555012),(1099,9002839869818506780819),(1100,1148520721666203798),(1103,837753651719577661),(1107,98960409075741),(1108,1022435876964696212),(1111,9224218816401340883101),(1116,7971754532725210340484412470247428),(1117,8032096675049588280127517135863814),(1119,1277980),(1122,97),(1123,9003096604688644874436),(1126,12544240882069076025364),(1128,8191327264457341984921),(1129,7969961829224420925593),(1132,3383639),(1133,3837319117087701352484),(1138,968378386040152217),(1140,206715098931273),(1143,1148519072331612335),(1145,10469482549),(1149,31435797948630255207292957),(1150,10404346509172259651611),(1152,13208332683068834390054),(1153,11437373172956055093273),(1156,9076761955202818662552),(1157,1022571721747150195846537592854),(1159,1387141124380139545),(1160,11437512780696078565398),(1161,1387144423317872660),(1163,9002853380617992962196),(1164,73753035317191154129772708),(1167,14351864145614343290884),(1168,1098981675453816980),(1169,128651182637084),(1174,609139343898264952382745247880),(1175,103367511405016791560798230),(1177,119860996177949),(1182,11543224373),(1183,116561655931021),(1184,1085478023263002777),(1185,1085497816955330684),(1186,103367511432038939215175750),(1187,125358554259588),(1188,1004407732747813038),(1189,1878049428830044228),(1190,1616840650442555460),(1196,15975276702193544249352),(1197,1387141674270367780),(1198,126035128867280662823469116),(1199,226506308231241),(1201,196270745256024),(1202,35667296643782474791059492),(1203,1085498366040285360),(1204,1523770),(1206,846776246755074196),(1208,815240602996146204),(1209,7969817686545936883848),(1211,468422195707027485),(1212,3837319117087835594788),(1214,1031434827935907973),(1215,1044936279761125521),(1216,999917878961954963),(1217,1148553159809654974),(1221,963819254229499929),(1225,100617327509568),(1228,8892375593004522053808),(1230,1085497817693896828),(1231,982944340424173133789904551940),(1232,604183655912936430035876872329),(1233,8560118009301302313093),(1234,8670816494189718904986),(1235,959369536578232467),(1237,101716973289526),(1238,2535603290470288584192343247396889),(1239,1148553160883134647),(1240,9076626847213796245663),(1241,15200513451097743081492),(1243,1878069772278399036),(1244,1112518865903722660),(1248,74659729681894429093560452),(1251,2080894),(1252,1053962173263970376),(1258,1148520721598955670),(1262,12618036868861838139465),(1269,6752319077326712242228),(1272,11437373172956323569689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480439 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9421f82a707c1 0x2442307c0a70602 0xf741b84611804a 0x160c1e2806a86e3) (w 0xf161f480570116 0x160e0d485450389 0x115602d84550255 0x1e42252c1c30949)) (q (w 0xf8c2bd41cb8396 0x18b622b881a8c57 0x1bd206ac2f301a9 0x18be2ef83ed1296) (w 0x1d2319c3f90699 0x1ba231bc1890302 0x270231cc7e70192 0x115c09446458e5e))) (q (q (w 0x1694322464780b6 0x146c3ba45a58b32 0x185c22646458eee 0x96c14246178252) (w 0x9961f4826484b7 0x166419084b70419 0x94407789b10556 0x1894041823108be)) (q (w 0xaec13a81d5036a 0x1f5430c87a0841b 0x8342b982770bfe 0x622118c05700a6) (w 0xf12142c1210c46 0xa1405a86230312 0x1f5444485ff08be 0x1413b80eb0c32)))) (q (q (q (w 0x1414118848b0f42 0x1f4428387cf0576 0x10944c142858a16 0x188c3ea822d091e) (w 0x1694018861909ca 0x188c0c042ab8192 0x117c07782ab0242 0x15cc0e1823704aa)) (q (w 0x1f3c1068231050a 0x142c28387d10f42 0x268a118c2bb0a0a 0x974213428580a6) (w 0x10ec15388e884bb 0xff40ec80f4854f 0xaae13b82bb0526 0x1d21e2c22f0749))) (q (q (w 0x13ec3d4442780ae 0x15ce2de84d689f7 0x16963a485c10e7d 0x1e6a2e0c6190ef5) (w 0x18644e38899113e 0x62312c0f30576 0x1b72327c76112e2 0x1e2c26882ab0e76)) (q (w 0xb8c17282e10c9e 0x220431282c105be 0xb7415d85db01e6 0xaac39d86e285bf) (w 0xb0417387eb0eb2 0xaec2ed80f31102 0x52430b42ab85be 0xc843da807500ae))))) (q (q (q (q (w 0x1e444728899063e 0x3cc15d87690556 0x1d320a4c2df0bb6 0x5ec3a2830301ee) (w 0x1afc00c82890eb2 0xb7416f81490f66 0xaec2ed80f31102 0xf4c44c813e8033)) (q (w 0x25c3cb816508d6 0x113407983fd01ea 0x113204bc2bb0fc6 0x1afc3f180f5910e) (w 0x176c079888104d6 0x3d409340f78576 0x4fe15d80f300a6 0x7742278263012d))) (q (q (w 0x1f7c07487e303b2 0x220409f86e304ee 0x25e15d85db01e6 0xff413180f511a5) (w 0x13ec15d87df03ba 0xe7c26d8152827f 0x17a0a4c51d03ee 0x23340d481ad034a)) (q (w 0x211c333882304b6 0x12b427986db0dae 0x10e40a487ad0a0e 0x62404483770f22) (w 0x3b4300889900ee 0x17cc0b88813010e 0x4fc02d8241089e 0x7340ee874d0f4e)))) (q (q (q (w 0xff407480b50172 0x3cc15d82770fbe 0x1e7438980190bb6 0x26407b8769004a) (w 0x1ec200cc4fb012e 0x17e15d808709d6 0x108c0b081350f61 0x3cc02f86f10b6a)) (q (w 0x25c227802f0bb6 0xbe15d80530482 0xe2c2da826311a5 0x17e07982bb0de2) (w 0x76403a88870311 0x4a402f851702be 0x64371802f00a6 0xaec2ed80f31102))) (q (q (w 0x188c27d80f509f6 0x124c0c480428033 0x11343e684230046 0xaec37885b50032) (w 0xbe27d85db01e6 0x145c0c482a31025 0x176c07982bb0046 0x8e27d844d005e)) (q (w 0x10e02b81890251 0x191c0b6826311a1 0x774021881300ea 0x8c3e6829303b2) (w 0x176c07982bb089a 0x6600c802f09f6 0x15c33e819d0db9 0x8e07780eb0576)))))) (q (q (q (q (q (w 0x175421280fd0bfd 0x17e12a8776805f 0xe343bb407783ea 0x83411b86dc8113) (w 0x1b7204bc2bb08be 0x20e15d82370106 0x9d40da897f0bfd 0x139c36e86450576)) (q (w 0xaec3bd85d50986 0x191422f8104816b 0x22a074c4c30eee 0x117c24580e900d6) (w 0x16940a1877707d2 0x22242ff80570312 0x75436e827701d6 0x188c15d877b016a))) (q (q (w 0x16c22b856c80d7 0x1ae30c806a816b 0x1704272832b09d9 0x3bc0c081210062) (w 0x1ddc3228083012e 0x1426186230576 0xc603581c300a6 0xfea035c52f0d05)) (q (w 0x1dea041c5b50b4e 0x128c3bc802f0c26 0x1d40ec81ed046a 0x114c0ae812b0312) (w 0xe0a017c2bb0c46 0x1c1436786b50676 0x242f385450bf6 0x11d423787670ef2)))) (q (q (q (w 0x22a43aa800d063e 0x67c05581bb09ea 0x642098007005e 0x49c07580310eea) (w 0x62403a81d9030a 0x188c229815d0256 0x184c3bc40078576 0xbe2ff800d8ef6)) (q (w 0x62400386dd04ea 0xaec093812b01d6 0x27aa003c62308a6 0xaec2ea88ef09ce) (w 0x1c029800d03b2 0x3bc0c08124801b 0x1c02b800d00ea 0x1e31184530576))) (q (q (w 0x15c006c5ff0b81 0x32405c86dd04ea 0x10c0174097800e 0x9d431184530576) (w 0x1c06480b90dba 0x1b7413a800c805f 0x3600380c90172 0xaec01780ef0111)) (q (w 0x75403b4089812e 0x1c06480b90dba 0x1de00680970576 0xe8a055c3e504c9) (w 0x1dc055845300be 0x43c0ce800d0112 0x1b7404b802f01de 0x1c06480b9018a))))) (q (q (q (q (w 0x1e01886230576 0x125403a856b0eed 0x10942d786090c16 0x1dec2ea86230bfe) (w 0x53c1d1400d8c32 0x62402b808b0256 0x1b740e684e6805f 0x45401484091102)) (q (w 0xa600c82bb0132 0x1ae429d864d0cbd 0x48406b841b0976 0x14241bc802f0052) (w 0x8a4196876d085a 0x99c2e584ad0116 0x1ddc048845f07d2 0xfb43ba84130576))) (q (q (w 0x1dec2ea80190ee2 0x1bc01880070c32 0x188c006818900ae 0x18c055808a805f) (w 0x8c36e81dd00a2 0x674124818901d6 0x8e02b82bb00de 0x2441f480290115)) (q (w 0x1db401181210eee 0x1dd420982bb08ae 0x1dec2ea80190ee2 0x15c01880070c32) (w 0xbc12486230312 0x10a003c00d00de 0x3401780070046 0x1e15d86230062)))) (q (q (q (w 0x26b2006c51f0169 0x7da011c4310a8a 0x215c23e40298a3a 0xadc236828f0196) (w 0xfe42d385bd04d6 0x74a017c5ad07ee 0xc627784f3045e 0x10e0e686ab03b9)) (q (w 0x1e4a028c485082d 0xa202fc50712c6 0x1152014c2bd00b6 0x1d82031c0cb057a) (w 0xc5c14e40778c3e 0x22e29485268113 0x55a03bc0770eb1 0x6a426940918b22))) (q (q (w 0x2ae32880e6812f 0x17a205ac3e306e1 0x208c28683571072 0x13e2073c5470a7e) (w 0x1b4074c41b02b2 0xc41d2866f07ea 0xde4277822f007a 0x151c29740318b8a)) (q (w 0x1114422406d8a7e 0xf430c852481df 0x3d625686f3105e 0x1224439853f0d69) (w 0x18642ef85d90dea 0xd541e386a50d2e 0x188c25685c50a1a 0x17a07bc2450866))))))) (q (q (q (q (q (q (w 0xf9a07ec4330b8a 0x190403688bb07e6 0x14fc1aa83410c7e 0xfcc06f8536820b) (w 0x37e1bc83e7083a 0x1b7c06f848700d9 0x4142448145009a 0x1a7435a83930a7e)) (q (w 0x1be401d88d910e6 0x1e42ec86f30dea 0xd6c07b86190bbe 0x143407e834106aa) (w 0xde421984ad0b8a 0x61c20d406d848a 0x1904314804d01b6 0x22ec20b404d806e))) (q (q (w 0x17142868345009a 0xd541a083790866 0x394287404d806e 0x13e420e83f50c52) (w 0x37e1bc84330b8a 0x18a414e83170a1d 0x3de2ca83f5082a 0x3dc04582970835)) (q (w 0x190c01b804d01be 0xc41bc85c509de 0x236441783411202 0x12b421983db0de6) (w 0x22e435340378a1a 0x37c1e3815b02b2 0xc401b83930a9e 0xde4219834106aa)))) (q (q (q (w 0x1be434e88d90c86 0x1bcc417803d1202 0x12b428685c507b6 0xf6c37a88730996) (w 0x1b40d581a30426 0x188c256850d048a 0xd14074854e8063 0x132c1c788910a8e)) (q (w 0x21cc34e803d09de 0x1bd437c88d9105e 0x12b42e2850d0de6 0x188c2ef83790866) (w 0x13bc11781a30866 0xde428685c5095a 0x1be41ed40379202 0x143401b807d0d3a))) (q (q (w 0x17c24e83790866 0x17a01bc4330b8a 0x10cc2e280370356 0xe4c03f810a806f) (w 0x1a7437d863b0096 0x243c4b4403d8df2 0x1dc400187308097 0x17e2708076809b)) (q (w 0x132036c637083d 0x1da2026c45708a2 0x17d43e2407d8c3e 0x37e0de807680ff) (w 0x3a639c80030fc1 0xd2a07bc0030e79 0x3f600980090022 0x38448184310e31))))) (q (q (q (q (w 0x10c4084410587da 0x118c20f410f81c2 0x49e238807e822b 0x1b2094c0070ec9) (w 0x1714421406d87c6 0x4fe0e68560826b 0xa320a2c46f0e51 0x5262de828b0272)) (q (w 0x1cd20a7c55300ed 0x124426041538c3e 0x5862a883b482af 0x5961cf844b04cd) (w 0x5c62dd81c11231 0x5ee20588230901 0x186439a418186ae 0x11d42378726830f))) (q (q (w 0x84e1b18946837b 0x1042114c0190ef9 0x87403b42358692 0x90628e8252843b) (w 0x1ec20ffc1ff00ed 0x16cc1d842458ca6 0x1bcc27485de84a7 0x172408283c30b2e)) (q (w 0xc42082c3ed085e 0xc2c03b425b8422 0x9d6184807684cb 0x1da0dcc1b900ed) (w 0x6c403b425184a2 0x6ee0dd80768363 0x1da149c30500ed 0x155403b42198432)))) (q (q (q (w 0xaae2a680768547 0x1da160c211061d 0x87c03b4227844e 0x8861108076843f) (w 0x1da104c2110411 0x8442ac406780ce 0x816102807685bf 0x1da100c20100ed)) (q (w 0x222c03b406580ca 0xb8e48b807685c3 0x65211dc2110475 0x21dc03b41958422) (w 0xb9e198807685cb 0x1da182c94300ed 0x4ec03b406980d2 0xc26108893c8277))) (q (q (w 0x1442185c80300ed 0x250403b430f8422 0xc7e10885348623 0x1da190c9a500ed) (w 0x108403b40d981b2 0x3fe07f80768663 0x1da0a0c14100ed 0xd403b433b934e)) (q (w 0x7860f08076806b 0x1da0cdc19b00ed 0x844103419d833a 0x3e108800e840f) (w 0x1da108c39b00ed 0x92403b41d783ae 0x71e0e380768493 0x1da127c24f00ed)))))) (q (q (q (q (q (w 0x92c03b434b8b1e 0xd8e36680768497 0x1eb203bc28500ed 0x241ef40f781ee) (w 0x3dc3f242858022 0x1e04001873281ef 0xa4c3c843718efa 0xfc405184068707)) (q (w 0x562e480148717 0xa121c9c51b096d 0xc3e442858026 0xc3f3439b8e6e) (w 0x15141e643a38e86 0x2260728088874b 0x12a2011c3030045 0x13f409d40e584a2))) (q (q (w 0x36c04d81068277 0x36e0ac806a8137 0x4aa1d8c3dd0495 0xf7a1dac0c700a6) (w 0x75c1e1c0bf01a6 0x106a0ebc5bd06c6 0x24241e140db81b6 0x141c15f8244878f)) (q (w 0x1fbc4f8879a879b 0x1bd41ed43d38e86 0x49402b82e887cb 0x22fa092c6370256) (w 0x14342ee42e988ee 0x31606288be87e7 0x22fa1fec47711e5 0x186410b4409830a)))) (q (q (q (w 0x12ac25682c4882b 0xe960d483a48843 0xdf2212c5bf138d 0x39c2f5437d87c6) (w 0xe74109802681cf 0xde425a4027872a 0x34606888be8427 0x271a216c0250f7d)) (q (w 0x16a430d8621025a 0x1f43bc412d8b5e 0x60c096888680fb 0x1fea096c17d030a) (w 0x6ec10e417d8c3e 0xb3c38881838492 0x19c060812d02a2 0xb2c030418584ea))) (q (q (w 0x1c2a030c3ff0592 0x16842d984dd06da 0x16841b386748377 0x146c0dd421d8b6a) (w 0xfcc3d68245045a 0x6ee3d084010876 0x6ec2468613138d 0x1df410e84770f4e)) (q (w 0x1ecc30e87b30612 0x61413682730ed2 0x1fa027c04f030b 0x187c329864b091a) (w 0x6142d481430c46 0x304096804f00c2 0x186030860a809f 0x271a03fc5af0b52))))) (q (q (q (q (w 0x16bc2d4861900c2 0x186027812d0182 0x13c030807f0445 0x49a027c0c1025a) (w 0x19d43d940618286 0x187c371407f8ed2 0x1ba413c827b009e 0x13e027827b04f2)) (q (w 0x1ea2060c61f0e85 0xe6c3d0412781d2 0x141c2e28964825b 0x1461f68050830b) (w 0x2c4413881111d1 0x18dc226847e8377 0x7ce0d581f2843b 0x10ec411887301cd))) (q (q (w 0x88e19b857a81cf 0x16c2c0837b03e9 0x7d619b83e3001a 0x7aa124c3e30b01) (w 0x17bc2df41eb8a1a 0x1254195860c84f3 0xb261d187b284f7 0x22fa165c473117d)) (q (w 0x267440042cf80c2 0xdb62d784b286cf 0x3f21bdc491138d 0x14643f488c708ea) (w 0x11bc228836507c6 0x55c1bf43658b72 0xc1c45f41578702 0x9d613a88be860f)))) (q (q (q (w 0xa6a17cc2f90441 0x18443864381862a 0x9fa01cc0390076 0xee05980a5133e) (w 0x2b62dc83a70159 0x3e2ea8323001d 0x1ba2059c3dd1331 0x60a05ec0cf017a)) (q (w 0xcec067c6e900ce 0x81445f82dd00d2 0xe8c20082f31246 0x60e17882eb05ea) (w 0xb440a883ff0669 0x1cc0378137115e 0x11ec49182050306 0x2f419d86e900ce))) (q (q (w 0xbd416e83a30802 0x22fc17882eb00d2 0x4dc067406785e6 0xeb410283210616) (w 0xbc403482dd074e 0x22fc033804f05ea 0x182027c2eb05e6 0x22fc17a804f0c46)) (q (w 0x11bc3e2404f85e6 0x2004280806188ea 0x10dc033c61f0fde 0x1f4c283837c80d3) (w 0x10a037c17f0bbe 0x26bc4ea855d079a 0x41c3c680d70baa 0x211c31d88270096)))))))) (q (q (q (q (q (q (q (w 0x1bc37986fb105e 0x13c012806904a2 0x5e40538003025e 0x194c30c89c70c3e) (w 0x9ec22f40438c46 0x177c037878d079a 0x1bd40338437003e 0x271c021820b101e)) (q (w 0x187c31186190ca6 0xc097804f004a 0x7e0be8179014e 0x176c07c84930845) (w 0xc23b812e8087 0x7e311801f117e 0x110440b83650ca5 0x7c001812f0886))) (q (q (w 0x1a624689c680cf 0x3543cd800f0f19 0x9f412d89c7121e 0x3e30f88bf0c32) (w 0x55c13c80ad106d 0x203c37a84fd04d2 0xd943e9851b001e 0xc09780250c46)) (q (w 0x18644e38653003e 0x4ec3e9400f8c3e 0x4bc2dc862306ca 0x7412e406f8006) (w 0x2741438281021a 0x1bc37d88470c76 0x22fc0538179001e 0x7c261804f004a)))) (q (q (q (w 0x1f0c395865300ce 0x188c23b400f8c3e 0x3e001812f001e 0x762cc85a9103d) (w 0xde41c7894b0d35 0xfb40df842f06ae 0x7e3d487ad0f42 0xdcc377846f0011)) (q (w 0x5c2033c5ad0b36 0x18143d8406f8a3a 0x110c40b409d86a2 0x2f613583a0815b) (w 0xd82067c0d302cd 0x13c4ad40d38a32 0xae12a802a81ab 0x140a07cc2510335))) (q (q (w 0x97c09e410d8a36 0xa60e08028825f 0xed209dc51b0419 0xfe402a413d857a) (w 0x5462e284fc80ab 0x1b20abc51b0391 0xaec092406d88ae 0x2262e78088824b)) (q (w 0x7120b3c2610701 0xcdc0f141718886 0x60e2e585d882fb 0x84a018c2470061) (w 0x10dc00a419b8b96 0x71618186ac802b 0x213207ac5cb01e9 0x17c44e341c9888e))))) (q (q (q (q (w 0x8162ea89c683c7 0x271a105c5d3138d 0x17bc4e3420d8bda 0x91e19c89c68427) (w 0x271a12dc323138d 0xafc4e3425d8c06 0x9e62b189c684bf 0x271a13dc56b138d)) (q (w 0xca44e3427f8656 0xb4619389c6857f 0x271a175c325138d 0xd7c4e342f18ae2) (w 0xbd624a89c685e7 0x271a185c60d138d 0x182c4e343218c12 0xc9630389c68647))) (q (q (w 0x22fa154c5fd0551 0x53445f4137826e 0x30e06188be829b 0x22fa05dc0bb117d) (w 0x19445f40cd819a 0xc9e23888be80cb 0x22fa194c479117d 0x50c160426584ca)) (q (w 0x15740c187a88287 0xafc101877c8583 0x1da43d8861303b6 0x76e2dc87ad0b7a) (w 0x157412f84ad0305 0xcd613d83208657 0xc9413c84750e4d 0xce6237859b0b32)))) (q (q (q (w 0x1df40b881250e69 0x6a410181db0f42 0x14ec155851f066e 0x9e4190857f0b02) (w 0x11d425083010e4e 0x117c207840d05d2 0x1eb4237833905ea 0x16642de85b90ed2)) (q (w 0x1ec430e86130b36 0x76e22f896682e3 0x9e430e82f507c6 0x1ea219cc6130f62) (w 0xb0a028c37b00a2 0xdfc028833b866e 0x167413c83390f42 0x184c1bd87b10b32))) (q (q (w 0x1460b885670c3a 0x16642ce825f0675 0x184c1bd837f0f62 0x12143d084170c3a) (w 0x159c1bd87a907da 0xce630e861302e2 0x117c28f80b30659 0x1ec413d80750677)) (q (w 0x1a4028872705ea 0x184c1bd82670672 0xf7417a81db0c3a 0x184c03480510e4e) (w 0xd7e19c861d0f62 0xce41af825f03b5 0xbd4028872707ba 0x1ec430e861300d2)))))) (q (q (q (q (q (w 0x164059816480a3 0xf8c03a845f0676 0x4143d441658a3e 0x107c13085e70896) (w 0xb440af877d0f22 0x3ea082c31304fe 0x251c0028033094e 0x108c1cf807f09b2)) (q (w 0xf8c2cf85990896 0x12b443c40338a3e 0xd4426c87ad0a0e 0x1ea413383ed065a) (w 0xac02c853b0066 0x1cd421f810500ea 0x159c30e83e300da 0x97c13d832302e2))) (q (q (w 0x16642cd8051064a 0x1eb2015c6130f62 0x183c3b485bb0302 0x5c42b3843b0152) (w 0x97c01587a10a16 0x16642cd8051064a 0x1c9a019c6130f62 0x187401983270652)) (q (w 0x166c028832504f2 0xce30987b10b32 0x1eb409a83571299 0x1ea42dd83ed06f2) (w 0x18dc20f844d00fe 0x157430e80330e6a 0x144192825f04f6 0x184c3d885990b36)))) (q (q (q (w 0x159c01587a10876 0x16ec00f403382e2 0x1d40b4842900fe 0x98c01983d707d2) (w 0xc8c13d825f0056 0x5c42b38051064a 0x1664309861d0f62 0x1d200fc59f0b36)) (q (w 0x16642d083fb057e 0xdec4ee87a88057 0x12fc3d44033890a 0xdd44c5837706ea) (w 0x33405d86e280a3 0x2ee178832480b3 0xc9416b837b06fd 0xc2a066c28305e6))) (q (q (w 0x96c19040fb8aba 0x5c618d862a82d3 0x60630987b104be 0x82c1bd81c90879) (w 0x12f20e4c3f7088a 0xde40e6828384be 0x1bcc32181fb0532 0x17243d0837f02fe)) (q (w 0xb5e3d4843701c2 0x2204088892d0f61 0x264c15d8139040a 0x85c3f881d50192) (w 0x44607e82c28193 0x91c2d58213041a 0x53423489328273 0x53620f816f08a6))))) (q (q (q (q (w 0x1f740cc82b9083d 0xad415285770c6e 0xc8c2db8325057e 0x184c00f8205084a) (w 0xc920b7c26b0f66 0xa143934199840a 0xcdc0ee81ee83ab 0x10941238110854b)) (q (w 0x5b42af41118272 0x91c19283210942 0xb7c0dc416d866e 0x133424d42b58382) (w 0x114c065845a8573 0x13ac44b80530572 0x24ca0fbc5bb03ee 0x32c061811d022a))) (q (q (w 0x12b41978786822b 0x1bcc321882f09e2 0xaa412f81bf0bbe 0x10ac08d814d0626) (w 0x15dc2ae83c1083e 0x127c0b581228237 0x87414987830236 0x15c03a81150512)) (q (w 0xf0415a82e10622 0x53c2bb852d0aea 0x7ba02bc1cd0c6e 0xf0402b8115856a) (w 0x15e2bc852d0aea 0xf0402b823f0229 0x15e2bc852d0aea 0x12b4283851309e1)))) (q (q (q (w 0x1cd43d9861304be 0x187c1d1411b8aba 0x3dc2e4811b023b 0x754237856706e2) (w 0xf0402b8115039a 0x53c2bc852d0aea 0xbbc2f389b680af 0x96c1f087910dea)) (q (w 0x97c19185c50a0e 0x1cd43d98613040a 0xc9c2b380f7023a 0x754231846708de) (w 0x46e29683c10a76 0x118c233846502dd 0x46c29683c10e4e 0x2722091c14f00ae))) (q (q (w 0x10ec20f8463079e 0xa843e9414d8856 0x118c2ef806d0dea 0x187c3fd83050a0e) (w 0x97c31b85c5029a 0x14ec2b3861904f6 0x15e429685750782 0x53c02b811b0aee)) (q (w 0x8643ee41238246 0x48c06585bd0e46 0x15c135814f0236 0x15d415a81f680af) (w 0x15c16f85790a5a 0x156a08dc3c10a5a 0x2400884cd0382 0x15c16f857508de))))))) (q (q (q (q (q (q (w 0x85a091c52d0782 0xa2a0b5c1870006 0x65c08282db0286 0x45424b897d032a) (w 0x1bd447487a1056a 0x14ec00180a909aa 0x16ec2bb85790aea 0x97c13d852d05be)) (q (w 0x125a08ac16b02a6 0x82c191815f056a 0xccc0a687350736 0x15d408a843f0876) (w 0x119c23180570aee 0x15e40ea832708d2 0x5ac13d83c10a5a 0xb2408d81230ace))) (q (q (w 0xf2a02bc11b0246 0x1d208ac8230e02 0xc4c082829b027e 0x174087411b8b8a) (w 0xc8c10587a901c2 0xad415b83710236 0x196437a88e90f42 0x5ac1e481150d02)) (q (w 0x10fc16485c50a76 0x15ba02ec5670e6a 0xb9413682d904ba 0xc0c177814f0f22) (w 0x2a400f805d05ba 0x97c164861f0e6a 0xc9c2b3816b04f6 0x119c234846508de)))) (q (q (q (w 0x15d41e081d508c6 0x15c2bb85790a5a 0x43e31b814c80bb 0x4c008834d0469) (w 0x114c06585bd0012 0xaf402e411588de 0x10ec39b405780ae 0x146c0fb405d907e)) (q (w 0x5613080148237 0xc9c3f380b1054d 0x8140b4412388de 0xdec10580ee827f) (w 0x18a407181d281df 0xd14370841b0cda 0xd54117848911b2 0x6140c686f306b6))) (q (q (w 0xf6c01b83790306 0x3bc3f7843300f2 0x5b413184ad0b8a 0x187c39587c30fa6) (w 0x14b429885230a76 0x168a071c3c105be 0x19b431481d307ea 0x12240d588d90dc2)) (q (w 0x6140c686f3045e 0x1e41ed83790306 0x171407787ef0866 0x1f4c0b68263095a) (w 0x1e629d872b0f86 0xde41aa80db082d 0x1e8406dc5c70866 0xd1c2fd858d0bca))))) (q (q (q (q (w 0x236443987010996 0x148c29d86f30dea 0xf6c3d0414d895a 0xf0416f81bf029a) (w 0x1e4071816d0606 0xb7c29185310a5a 0x1ea203cc2e90782 0x5b4131814d81de)) (q (w 0x14b429880e300f2 0x1eb203cc3c105be 0x1e4071c7fb0c3e 0x178c2f280da80f3) (w 0x177c37988d90b1a 0x54e2e3850d0866 0x5b20afc2fb0e4d 0x179426580db04be))) (q (q (w 0x17842c5858d0bc6 0x21cc380815f0bf6 0x177c37986f511b2 0x1b2c28685c70866) (w 0x444e480ef067e 0x1b1c07e80090026 0x14ec03c82ab060a 0x1e6174846f0782)) (q (w 0x36e1bd820b0649 0x21e20afc5c70c5d 0x1bd42ef85850b0e 0x143421d835703be) (w 0x5a63e987fb0fce 0x161c2b3835710f1 0x77c2b3416b8b0a 0xd5c2b3416f8a76)))) (q (q (q (w 0x5ac2ef86f502de 0x10ec2b3416f8a76 0x27220b7c07902de 0x43a0c3c213041a) (w 0x14b42bc857704f6 0x1743e580db0aea 0xf040c387c9085e 0x1db430f811680bb)) (q (w 0x14ec0b48057021f 0x65603c816f0f92 0x67c0fe82e30f29 0x6142cc877f0eda) (w 0xc940cc8977095a 0x27242318327084a 0xfb429d816905be 0x1bcc3e486eb0132))) (q (q (w 0x36c3e585c70bbe 0x1741e08187032a 0x1e520c2c07902de 0x1dfc14881fd060e) (w 0xc940cc85a90b32 0x5541768130832f 0x179423086630bf6 0x106404785570002)) (q (w 0x131c0d18197090a 0xfb438d87b7033e 0x8404c80db0f96 0x8aa000c8d906ba) (w 0x14ec0b480011092 0x1bcc3e4815f0dd6 0x177c37a87010df2 0x65406d87cb0b8e)))))) (q (q (q (q (q (w 0x148c0b7805d030e 0x6141d689330556 0x1f2408780790782 0x14ec03c816902de) (w 0x97c09c816c8003 0xf040008505037e 0x187c03f400181c6 0x48a02ec0570802)) (q (w 0xd9c3bc832705fa 0x11bc2b340798fa6 0xdbc2eb83e4811f 0xd3c2ad80ef033e) (w 0x8b433480130022 0xf0429d82ff011e 0x159a008c54b029e 0x11bc4e4410f828a))) (q (q (w 0x17408780110f92 0x15c12f826300f2 0x152c0a783c10aea 0x187c39340118002) (w 0x176000854b0782 0x11bc3f34079811e 0x1e6000807906ce 0x56414b808b00d5)) (q (w 0x20bc258892f0306 0x28c20b835311b2 0x57c1bc86f30042 0x10ec28586eb07da) (w 0x1f4c3c687ef11d2 0x862e2872b0f86 0x1ea43be81cf028d 0x17ec25885e30aae)))) (q (q (q (w 0xd4c30f85890716 0x208c380834106b2 0x1bd44ae88d9105e 0x1714474843b0de6) (w 0x36c0108303102a 0x119c19384250332 0x53c29d845d08c6 0x4603c80110002)) (q (w 0xf04008805d0f89 0x752000c0010a96 0x752008c3c10a96 0xafc19040218782) (w 0x147c000405d840a 0x1bcc0fe896880d7 0xfb425685070bbe 0x159c07b82c906e2))) (q (q (w 0xb4420f842b08a2 0xbd41858199010e 0x342e383e303b6 0x41f1858104ce) (w 0x84035853102da 0x3a2008c4fb0022 0x863d48267001a 0xdc2035c9770015)) (q (w 0x107c036804d04ae 0x14142c080870466 0x6641f1807f00d6 0x842b3842f07da) (w 0x119c21284630616 0x4008846f064e 0x1cd408281da809b 0x8cc03682c90c3e))))) (q (q (q (q (w 0xc2c1f185050b02 0x3439a406b8ace 0xa3c103821880f3 0xe5c08f8519051a) (w 0xf8c22b841f072a 0x2640548079023a 0x1ac0af86eb06a2 0x842b3842f009a)) (q (w 0xc9413385a90b32 0x119c2378327084a 0x46000801108c6 0x36c109820d03a9) (w 0x45a008c3c10022 0x1ca42288669050a 0xf8c1e087c5079e 0x15e429685750002))) (q (q (w 0x1fa010c01100ae 0x44010846f00ae 0x118c237806d023a 0x4008827b0042) (w 0x1eca010c6130023 0x44010804d8c32 0x5b2035c57d00af 0x1f141a1804d041a)) (q (w 0x88a03cc47508de 0x84c10681d5076e 0xd5c0af87ef01b6 0x5c43e9850d0876) (w 0x22e03c87e700ae 0xfbc1f881f30805 0x208c43984050816 0x10ec1ab85df0dea)))) (q (q (q (w 0x5c43e981690a1a 0x1cac02b808b0b86 0x1e43f384c30f86 0x10ec073881c80f3) (w 0x13412f408b8a1a 0x8cc185407980f2 0xdec036827b0afe 0x10fc21787430fde)) (q (w 0x147c2bd408f87c6 0x1fba051c05707c6 0x115c22587430092 0x12428f80268093) (w 0x28c2ae813506ee 0x1bcc37a882f1046 0xb3c026808f0bbe 0x141c2e284c300ae))) (q (q (w 0x12620083e300f2 0x1864204837b083d 0x9c13387b30592 0xf8c03c84c30a3e) (w 0x1241d383ad1266 0x115c16440278802 0xf0a013c401004e 0xb9c1e1404990e2)) (q (w 0xb4a03cc5bd06c6 0x36c1bf408f83fe 0xc543d940a38586 0x2a073c3d30f36) (w 0x8e4190400b801e 0x16bc2d482090476 0x2522074c26f04da 0x14e419083250402))))))))) (q (q (q (q (q (q (q (q (w 0x1864329805704f2 0x3de2d785a90b66 0x182087c3af0f35 0x159c30f862301ee) (w 0x2c135826d0006 0x4413c853881ef 0x187c30c880101d2 0x188c23784750012)) (q (w 0x9c413783df01ee 0x16cc00185670016 0x15c25740098b5e 0x157409a825e8017) (w 0xdec077830b06ee 0x78c149807881d3 0x1f4c04587fa80f3 0x30c39584eb0236))) (q (q (w 0x2dc0d980cb0fce 0x46e395808a81ef 0x1fec0a584cd099d 0xbd403687d30236) (w 0x9f407b845f049a 0x32c3f380c3018e 0xea205bc0b70366 0x912063c44d05ea)) (q (w 0x186415e8623016e 0x172400c878c816f 0x2dc3d940f78b8e 0x4dc16a40b781ee) (w 0xbac047411b84ea 0xb4408d408f83c6 0xc6403c411b83c6 0xc7c15640798626)))) (q (q (q (w 0x48e15f82ac823f 0x4c6102825b055d 0x1074485848501f5 0x20c414f40fb8626) (w 0x172421b80e10bbe 0x23e136808e826b 0xab406b81cd0335 0x814139825b0262)) (q (w 0x3ce07981c8826f 0x3920a2c2f500d9 0xbac19a40218042 0x84c212414b83c6) (w 0x23c08d807482ab 0x78c09f408f84ca 0x854079842c8237 0x91c10680cc827f))) (q (q (w 0x83406d87ee819b 0xc2a0acc2cf02be 0x1cc0a24169857e 0x83413c80da828b) (w 0x5b423781d482db 0x162c43c416f88ea 0x6162a283570d5a 0xb6a0b4c27b02d1)) (q (w 0x78c08d825b023e 0x44125411f840a 0x75407883b0830f 0x16b41098423060a) (w 0x11341bd820b01b6 0x11d408a40db82da 0xf8c0a2818681e3 0x36c3f784330fa6))))) (q (q (q (q (w 0x45427b8968822b 0x9e403041958236 0x65e295848880c3 0x666109820d0509) (w 0x102406182bd0c59 0x30e061896c8337 0x68e1ab850d03bd 0x68c37a816b07c1)) (q (w 0x1cd42fc850d087e 0x159c0dc82650186 0x17241a5877c8357 0x23a0dfc3e102a2) (w 0x27c264408f84da 0x37416388fd0266 0x27e21f85c904c2 0x27c3be801f0281))) (q (q (w 0x19404787910bce 0x87c113866303f2 0x14ec29e85430a66 0x19dc41181a31096) (w 0x6fc37986f50c86 0x1e7428683570356 0x9940618735087e 0x1e82032c5670372)) (q (w 0x1fc03280218042 0x19607187b110ca 0xaca047c25f0421 0x27e012850d0876) (w 0x1a4307806d0e69 0x9ec12f87270a0e 0x3942c082ab0546 0x27c3d083e30a3e)))) (q (q (q (w 0xc0405887b110ca 0x27e2b3806501c6 0x6bc297818d0155 0x150c2ca80af0806) (w 0x102c425838b0a7a 0x208c43981a3080a 0x177c37986f50c86 0x1c4c08182290b92)) (q (w 0x10ec1ab815f0f3a 0x18d40df40ab8a1a 0x10ec05587350152 0x1ec4010850d06ae) (w 0x1da42b3806501c6 0x17241144065813e 0x7a425e409f8b8e 0x2ae18981cd0616))) (q (q (w 0x48a057c2e900c9 0x9243d040c383b2 0x1414283850d04be 0x48e0b681bc81bb) (w 0x23c2c581530995 0x1922047c0570bf6 0x14f42fb84c50122 0x25e40d281ad011e)) (q (w 0x1c04439830104b2 0x9421985df0dea 0xafc1b6805c811f 0xaec064812503b2) (w 0x1ea4195808f0efa 0x37403284530246 0x1da405787b110ca 0x8407187130f3a)))))) (q (q (q (q (q (w 0x5943d0405d8f62 0x97c17a80690e4e 0x52c19182790656 0x1df4102811b04b6) (w 0x211c02583d903c6 0x1ea421b85df0df6 0x1ec4432816f01ba 0x94057805d0e6a)) (q (w 0x9603280e30ed2 0x3c4080816d0f61 0xfc44b84831342 0x16f422982bd0196) (w 0xb9c18982d68097 0x78c12781e10dc6 0xe140dc87910706 0x240c055813480bb))) (q (q (w 0x190c070805d04c2 0x10dc2ef86f311b2 0xdfc3d4832b0b8e 0x2fc371405d870a) (w 0x33c2b982051212 0x1df402e8020811f 0x21940b780dd011e 0x38c02587350f62)) (q (w 0x8601281b900ca 0x3c41bd80bb0439 0xa3c4d085af0202 0x225c01f801d0906) (w 0x762de84530196 0x1bd2010c0210f65 0xd5c21d85df03be 0x38c2a2809f0a1a)))) (q (q (q (w 0x66c08b8768804b 0x12a2012c0250f42 0x117c059827905be 0xf8c0a2860503b6) (w 0x115c02d87b10a3e 0x38c012808b0f42 0x1ecc04f80210e26 0x77425e40258ace)) (q (w 0xecc1dc8726807f 0x12e123833704be 0xc0c0e2858d0309 0x196174802480bb) (w 0xc4c19180cd00cd 0x19cc32186d903ca 0x46412c806509fe 0x27c010885f0226))) (q (q (w 0xdec10580e308a6 0x72406b80ef04c6 0x3a41224067804a 0x190c41786d90626) (w 0x1da412c84ff0ce6 0x22e3d481c901ae 0x7601287450039 0x195403380650116)) (q (w 0x843d4820b06f6 0x38c3be802508a6 0x217c02a801c80cb 0x10cc17488fb0ed2) (w 0x38c3d0850d00ca 0x1df401284530042 0x151404e8096803b 0x20a402d84530f66))))) (q (q (q (q (w 0x1df412c84ff0cf2 0x84012801d05d2 0x76a02ac0e310be 0xf8c12f8065828a) (w 0x154283824500cf 0x7d202ac01d01c6 0x80c3d8814508be 0xc2a045c77d0f66)) (q (w 0x3c425182eb05e2 0x18c40381430c6e 0xba404587690b7a 0x84071801d00aa) (w 0x128c191401d804a 0xdb404189a10256 0x1cc0ec82bf0056 0xaec064812500e2))) (q (q (w 0x94229801d040a 0x10fc2a281de803b 0x5fc37a83570a1a 0x15ea015c7b3004b) (w 0x156005872704f2 0xf8c01083270652 0x1e843d880638a3e 0x1df42e485670056)) (q (w 0x38c010801d0e6a 0xe641de872680e3 0x97c10383b302fa 0x141c123818100a2) (w 0x1ec41f0851f07c6 0x2a426a86b70dea 0x10fc3d9854500e2 0x17242b3802b0f42)))) (q (q (q (w 0x8400e87350efa 0xde4025402b81c6 0xbd4034841d08be 0x73425e404b890a) (w 0xc4c0fd829906f2 0x190c46c804b0616 0xdfc0bf832b0de6 0x38421b85c90f42)) (q (w 0x11bc02a404b8f52 0x1461f1802108ea 0x1ec40b7804b0a3e 0x743be873501c6) (w 0x5ac012402b8056 0x15142b3843f0a1a 0x9403187a0804b 0x7439a802101c6))) (q (q (w 0x30a012c7b10f66 0x9fc186404b840a 0x96174802480ab 0x18e08f81630261) (w 0x1ea401185e70f22 0x10fc1d2876904d6 0x26043a240238e6a 0x1743d0844b094e)) (q (w 0xdec02a845f01ba 0x9ac15b87b10046 0x1cd421f83a50ed2 0x8407185670f66) (w 0x8e012802b003a 0x1e843d8850500a1 0x1cd40d4858303ce 0x38c2a28023003a))))))) (q (q (q (q (q (q (w 0x8401287b30606 0x524031814280a3 0x1443b4826b056e 0x1cd401087a9086e) (w 0x8c012802b003a 0x740b78244803b 0x554182401d8046 0x10bc19580f50422)) (q (w 0x1f4c28680218bbe 0x94400884a88047 0x10bc12280230023 0x8e3c1861f0fde) (w 0x143421785c70041 0x187c12280110fa6 0x4742b380230032 0x8e0c485688043))) (q (q (w 0x97c03a8263018d 0x4406d802304f6 0x187c226837b048a 0x304071801d0042) (w 0xe00e85670006 0x72010c3e300c9 0x141c03340238c3e 0xfcc2ee82450fa6)) (q (w 0x963c6807d061e 0x12ac2ce85b30775 0x91419583370586 0xdc37a824710e6) (w 0x14341ab837f0bbe 0xae3f7842f070a 0x9141f1827b03b5 0x16c316815d0c6e)))) (q (q (q (w 0x2dc01587d308ae 0x10bc07b8025057a 0xdfc01f402b8fde 0xfe1c2821b0656) (w 0x340a282670719 0x91401f87d300b6 0xaec3f780070352 0x94c1628244800f)) (q (w 0xdfc01b81dd09ce 0x3615d838506ae 0x25cc37484990ca5 0x115c02d813d0fe6) (w 0x12c31b800d0fa6 0x81415d800704d6 0x7401187ef0056 0x50c0ac400781c6))) (q (q (w 0xa24122814b04f6 0xaf40d980b7043a 0x14341ab843b004a 0x82c226837b0caa) (w 0x912006c4130032 0x8c00687d3004e 0x159c00e80e3000e 0xe00e811d0006)) (q (w 0x16f413280d10069 0x2640fd89b2800f 0x75c03c836306f2 0x3621a80e10b7a) (w 0xcdc1d983b9070d 0x9e212824704be 0x61a015c2e90005 0xd618582f50942))))) (q (q (q (q (w 0xb4403a83e9030d 0x1c9201ac03505d6 0x7440c18489032e 0x59c0e68283095a) (w 0x1b9c01a879b021e 0x211c14080a10c62 0x6940d686430cee 0x177c4bc86f30df6)) (q (w 0x1fbc1bf84330656 0x96402785c9052a 0x143439587c3048a 0x98c12f40358fa6) (w 0x4401a80ef01b6 0x8c3bc802b048a 0xd6001801d01c6 0x17240e4882501d1))) (q (q (w 0x8601087d2806f 0xdc3f7843300c2 0x190c417861f004a 0x1ec12c82450ce6) (w 0xc071803500fa 0x862012c01d052a 0x1a1c11281ed0016 0xc2c1928087047a)) (q (w 0x18dc251820d05e2 0x120c4d0812b01e2 0x114c2de82bd0196 0x2841e240358006) (w 0xa9448981470306 0x6940d6882f108e 0x65437986fb033e 0x143421089690bbe)))) (q (q (q (w 0x1f4c1bf81150236 0x914128801100c2 0xaec00c80f305d2 0x38c01187c30f1a) (w 0x4a40278003027e 0xde00e8035004a 0x203c37a81eb0041 0x18408d89690326)) (q (w 0x91430f878d0032 0x4fc0128129006e 0xc00e80e3006a 0x16f402489208043) (w 0x840604025856e 0x2c0b84021803a 0x34073400b84be 0x190c122816f0fde))) (q (q (w 0x17243e9817f0de6 0x3c3bc800702f2 0x912003c1030012 0xc07180070022) (w 0x1e00e80210046 0x361218031004d 0xc8418581e9048d 0x78c006833d0626)) (q (w 0x190c46c869501ce 0x5fc19586f30df6 0x2408187d306fe 0x38421b85c9048a) (w 0x11c4ac400d8fde 0x99c2ef839d0df6 0x147c1f1800b0a0e 0x10dc070800d08a2)))))) (q (q (q (q (q (w 0x5e4122816f0fde 0x16f4003802b05ee 0xc2e480230ef2 0x74010800f01c6) (w 0x8141e384d6800f 0x20420f400b8b7a 0x1041e1819d010a 0xdec0e484450086)) (q (w 0x40c0dc800b09ae 0x24025802f0b7a 0xd3c04982da801b 0x16dc05e86a3077e) (w 0x50c0f1825b0262 0xbc01282e9001a 0x16f44d58205019e 0x1c01187790f1a))) (q (q (w 0x74010800f0012 0x1e44380038006 0xe00386230005 0xa003c26f0691) (w 0xe0018613009a 0x16ec001400d8b72 0x760e080028023 0xa010c51b0005)) (q (w 0x12e40014023829e 0x9e2728002804b 0xa015c4df0005 0x1464001402f86d2) (w 0xd60e180028063 0xa01bc1b50005 0x1bf4001403f89c6 0x10e02f80028083)))) (q (q (q (w 0xa023c9b90005 0x1c5c001404986d6 0x13e0db8002809b 0xa022c0450005) (w 0xcc4001405181b2 0x17607f800280ab 0xa02fc1750005 0x644001406181f2)) (q (w 0x196116800280c7 0xa033c2690005 0x8dc00140718482 0x1d60e3800280e7) (w 0xa03cc4a50005 0x434001407b859a 0x20e09780028103 0xa042c55b0005))) (q (q (w 0x584001408782ae 0xa601480028117 0xa048c13b0005 0x37c001406f80de) (w 0x25e3a080028127 0xa04ec3930005 0xd94001409f86ce 0x2ae06980028143)) (q (w 0x912001c4cd0005 0x24fc11340218042 0xd4401340438086 0x1e62d08078815f) (w 0x91c033825f0145 0x97c04581388147 0x22e051859b00ce 0xf8c02f80830221))))) (q (q (q (q (w 0x19c12f83370116 0x16604a805880bf 0x231420a805f0489 0x19e0c7892e80bf) (w 0x9601281b10055 0x60a041c1771015 0x22e2c9811b0aba 0xc72033c0671289)) (q (w 0x107401e81d102b6 0x25607085cd03f6 0xde400a80e101f5 0x17c46c850b0b8a) (w 0x1741658048802b 0x1ec4010809300aa 0x9d410740a3801a 0x15f4021822104f6))) (q (q (w 0x39402e8025127e 0x24c02a82510146 0x1ec401184150042 0x7e3d9861d003e) (w 0x187407782c10af9 0x98c3d084ab0f66 0x105400680510056 0x94404980210046)) (q (w 0x4b2012c05f0f62 0x2a444380e502f6 0x941a88567087e 0x1ec4011873500aa) (w 0x25200fc05f003e 0x142c2e28713002a 0x54437988d906f2 0x221c174401580be)))) (q (q (q (w 0xa040458790804b 0x1bec42380a7121e 0x23a021c05f02a2 0x10c3b48415003a) (w 0x543be80250606 0x2b43d080ef0f52 0x1ecc44380a104c6 0x7c3d88735082a)) (q (w 0xc9c0ea401580be 0xeac09340258156 0x72c0c18261053a 0x18c148855d0efa) (w 0xc8c02c83250626 0x12ac2d585b10b66 0x10540158047009e 0x190c00e80110b8a))) (q (q (w 0x17c2b388e90de6 0xac20a80008057 0x23a437988d90066 0x74012812d04c6) (w 0x8403f80110102 0x105444380150ace 0xc8a000c05f0f62 0x12a4023845f020a)) (q (w 0x15c02f83e30062 0x2ac0ea821300d2 0x1fc0088081003a 0x9639a8567082a) (w 0x13bc279822f0a41 0x424083838902e6 0x1644297842901ae 0x101c2a4854107d6)))))))) (q (q (q (q (q (q (w 0xdec041840b0f72 0x18ec41184d50416 0x1bec37a8127105e 0x142c47486eb0de6) (w 0x2a4012812d04c6 0x10fc44387b30002 0x105400f80150ace 0x171439a87130f3a)) (q (w 0x112000c05f0f62 0x187c000401588a2 0x963118000803f 0x43a1800f0ef1) (w 0xba2007c0010c3e 0x6c28a402b804a 0x73c0e883170136 0x18ec0858107007a))) (q (q (w 0x1bec07085cd03f6 0x1cac3e1878d0de6 0x1fbc285815106f2 0x2c02f81790fa6) (w 0x7400a826301de 0x24012800f082a 0x17c000802b003e 0x3f40cc80408017)) (q (w 0x82c1fb80ef08ea 0x11bc3f78001082a 0x2400f800b086e 0x406080250002) (w 0x2408e80008013 0xa1a004c1030003 0xe4415881a70036 0x1c43d040098012)))) (q (q (q (w 0xfa005c00100be 0xaf40018097000e 0x1ec043801d0042 0x1e02f8001048a) (w 0x22a2007c0cb001a 0x114c04e80850092 0x4462800d08de 0x184c219814c802b)) (q (w 0x98c005850b12f2 0x67c1fe87b300e2 0x6e02f8001118a 0x49415d86130095) (w 0xd400d877d1326 0x446284530f66 0x91401080148037 0x6e3b4801b002b))) (q (q (w 0x3bc37a83db0f51 0x1df41e88613101e 0x6c04c80c50192 0x2c3b488c50f66) (w 0x402f807104c6 0x1fba00dc61f0017 0x1f4c1ed861901de 0x35440786f50036)) (q (w 0x91405082630016 0x1aa00fc05f118a 0x1e34092824d0aca 0x1044024801f0c3e) (w 0xdc01a807d0c66 0x114c0108015033e 0x914006846f0016 0x1fba006c001118a))))) (q (q (q (q (w 0x203c07786f507b6 0x2443c688270c32 0x100400d86390fa6 0x2c45380b90132) (w 0x284131800d018a 0x402f88c5048a 0x2e000800f00fa 0xbe40f8400d8ace)) (q (w 0x17c0498053005a 0x2d4030400f8002 0x154462800f002b 0x914011802104a2) (w 0x1dc1a4400f8016 0x94402a82bb0122 0x91400780010042 0x115c0178604801f))) (q (q (w 0x1fa00dc00100a6 0x6c224401f8016 0x6e000845700b6 0xe438d864312bd) (w 0xb3a011c05f001a 0x194013402582da 0x24033835108ba 0x18f401287ef06f2)) (q (w 0xec05286c3123e 0x68446c88470d3a 0x25e437986fb0df2 0x6ec12c8017006a) (w 0x1ba4285843b11d2 0x187c3e987c30f1a 0x9142e2801b0046 0x3401086190612)))) (q (q (q (w 0x15c254401780be 0x6e000814508be 0x1174004809f015d 0x1b0c48f83d50c7a) (w 0xfb41bc808907ce 0x1a743f7803b014a 0x69c32188d9108e 0x1bcc37d86f9004a)) (q (w 0x10ec47481bb12f2 0x1e343e982590a16 0x6c011861f0f86 0x8400b818b006e) (w 0x17c30c8309048a 0x1f400f8623001a 0x16cc03c400f801e 0x9fc0ae83fb08b2))) (q (q (w 0x14c039845f04aa 0x104c30a86e3040a 0x8400c82bb0122 0x2c3d9800f048a) (w 0x18dc2e840178002 0x14c039824d08be 0x8415d80910dc6 0x3c12280170002)) (q (w 0x48402983de802f 0x5a4497863701ae 0xde4379848511b2 0x8c440b85df082e) (w 0x24400d83ed085e 0x18642e280190576 0x17c00680010c46 0x5e122800f002e)))))) (q (q (q (w 0x211c30f89130f35 0x177c37986fb026e 0x6c2178231102e 0x342e280190576) (w 0x186400cc00100be 0x7c311800f00fa 0x3e00b8099048a 0x56005801500a9)) (q (w 0x4226820b01d9 0x1400a8244802f 0x1600f8623001e 0xd4422e809f004d) (w 0x18f4360800900ce 0x211c34e891f0c4e 0x67c0d081a711b2 0x236c37986fb0df2))) (q (q (w 0x142c21d88e906f2 0x1e343e987ef04b2 0x187c01180170f86 0x1714010801b04c6) (w 0x3430c808d048a 0x14187807d00be 0x1600f8623001e 0x102413f84270241)) (q (w 0x264058804b055e 0x410280190576 0x9dc03e8619001a 0x7c311800501d6) (w 0x16000800f048a 0x2004c00b0099 0x21c02f400b80f6 0xd8002)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,152),(1,15234908292),(2,180),(3,16376045716),(4,9003056067342048198788),(5,1482899),(6,16174719109),(8,2007221),(9,128657491853475),(14,1482917),(16,233),(20,110513066737817),(31,1099005867595432100),(42,16174841900),(54,8892330553157876916320),(55,124258572902581),(58,132503299186732),(78,134156593750180),(91,815235655193821229),(290,240),(420,108312768168068),(559,16174686366),(583,122610244640864)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480439 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x2007c0290001 0x2dc000401580da 0x15400683488003 0x14122800b00ea) (w 0x4c2478014802f 0xd2430e824d08be 0xfc000800f00de 0x3400380030012)) (q (w 0x2c00e8021013a 0x91400b80050022 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h64 h84 h96 h110 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4163 u56 56) u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1053,Z2117,Z3253⟩,⟨(R u71 Z365 71),(R (R Z1311 u28 28) u58 58),(R (R u110 Z2380 110) u126 126),Z3574⟩,⟨Z545,Z1519,Z2645,Z3874⟩,⟨Z791,Z1814,(R Z2910 u128 128),Z4041⟩⟩,⟨⟨(R u1 Z44 1),Z1125,Z2218,(R u64 Z3280 64)⟩,⟨Z446,(R Z1366 u28 28),(R u110 Z2463 110),Z3665⟩,⟨Z593,Z1591,(R Z2694 u124 124),Z3922⟩,⟨Z869,(R u37 (R Z1888 u5 5) 37),(R u121 Z2934 121),(R Z4067 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1175 71),(R u60 Z2242 60),Z3353⟩,⟨Z477,Z1447,Z2537,Z3752⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1666 1) 37),Z2762,(R Z3956 u56 56)⟩,⟨(R u84 Z905 84),(R u110 (R u101 Z1939 101) 110),Z2999,Z4092⟩⟩,⟨⟨Z284,(R u57 Z1248 57),(R Z2299 u46 46),Z3443⟩,⟨Z503,Z1502,Z2590,Z3821⟩,⟨(R u71 Z740 71),Z1750,Z2833,(R Z4015 u126 126)⟩,⟨(R u84 Z1001 84),Z2053,Z3105,Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1070 u69 69),(R Z2141 u58 58),(R Z3259 u128 128)⟩,⟨(R u71 Z369 71),Z1335,Z2404,Z3589⟩,⟨(R Z570 u28 28),Z1534,Z2650,Z3902⟩,⟨Z802,Z1822,(R u57 Z2922 57),Z4045⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1132 7),Z2222,Z3321⟩,⟨Z453,Z1384,(R Z2486 u128 128),Z3707⟩,⟨Z597,Z1597,(R u37 Z2714 37),Z3928⟩,⟨Z882,(R u101 Z1895 101),(R u121 Z2938 121),(R Z4071 u96 96)⟩⟩,⟨⟨Z156,(R u84 Z1209 84),Z2253,Z3385⟩,⟨Z481,Z1474,Z2553,Z3757⟩,⟨(R u110 Z685 110),(R u101 (R u65 Z1692 65) 101),Z2773,Z3962⟩,⟨Z910,(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3003 57) 60),Z4105⟩⟩,⟨⟨Z293,(R u57 Z1254 57),(R u110 (R u101 Z2311 101) 110),Z3488⟩,⟨Z519,Z1506,Z2597,Z3830⟩,⟨(R u71 Z748 71),Z1754,Z2839,(R Z4019 u96 96)⟩,⟨(R u84 Z1008 84),Z2057,(R u57 Z3123 57),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1076,Z2167,Z3263⟩,⟨(R u1 Z398 1),Z1339,Z2414,Z3615⟩,⟨Z574,(R (R Z1552 u96 96) u126 126),(R u84 Z2677 84),Z3908⟩,⟨(R u65 Z840 65),Z1842,(R u57 Z2926 57),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1158 71),Z2227,Z3327⟩,⟨Z459,Z1391,(R u57 Z2499 57),Z3713⟩,⟨(R Z620 u5 5),(R Z1602 u96 96),(R u101 Z2734 101),Z3942⟩,⟨(R u84 Z891 84),Z1905,(R u121 Z2942 121),(R (R Z4075 u56 56) u96 96)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1221 84),Z2260,Z3424⟩,⟨Z485,Z1494,(R Z2566 u58 58),Z3780⟩,⟨Z699,Z1712,Z2791,(R Z3978 u126 126)⟩,⟨Z935,(R u101 (R u71 Z1997 71) 101),(R u121 Z3036 121),(R Z4110 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1271 121),(R u110 Z2359 110),Z3534⟩,⟨Z526,Z1511,Z2616,Z3854⟩,⟨Z758,Z1760,Z2847,Z4025⟩,⟨(R u84 Z1019 84),(R u57 Z2074 57),(R u121 Z3144 121),Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1120,Z2193,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z440,(R Z1362 u28 28),Z2427,Z3645⟩,⟨Z578,Z1560,Z2685,Z3914⟩,⟨(R u65 Z853 65),Z1867,(R u121 Z2930 121),(R Z4061 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1169 71),(R u60 Z2235 60),Z3337⟩,⟨Z470,Z1423,(R u121 Z2523 121),Z3721⟩,⟨Z631,(R u64 Z1616 64),Z2748,Z3952⟩,⟨(R u84 Z901 84),(R u101 Z1934 101),(R u121 Z2980 121),Z4080⟩⟩,⟨⟨(R u84 Z186 84),(R u57 Z1239 57),(R Z2270 u124 124),Z3433⟩,⟨Z496,Z1498,Z2584,Z3789⟩,⟨(R u7 Z723 7),Z1727,(R Z2804 u126 126),(R Z4002 u96 96)⟩,⟨(R u84 Z948 84),(R Z2035 u56 56),(R u121 Z3040 121),Z4116⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z1279 121),(R u110 Z2370 110),Z3568⟩,⟨Z538,Z1515,Z2641,Z3863⟩,⟨Z770,Z1773,Z2889,(R Z4032 u126 126)⟩,⟨Z1023,(R u121 Z2100 121),(R u64 Z3173 64),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4164 u56 56),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,Z2126,Z3255⟩,⟨(R u71 Z366 71),(R (R Z1312 u28 28) u58 58),(R (R u110 Z2381 110) u126 126),Z3577⟩,⟨Z546,Z1520,Z2646,Z3875⟩,⟨Z795,Z1817,(R Z2911 u128 128),Z4042⟩⟩,⟨⟨(R u65 Z63 65),Z1126,Z2219,(R u64 (R u60 Z3283 60) 64)⟩,⟨Z447,Z1378,(R u110 Z2465 110),Z3666⟩,⟨Z594,Z1592,Z2700,Z3923⟩,⟨Z871,(R u101 Z1889 101),(R u121 Z2935 121),(R Z4068 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1182,(R u60 Z2243 60),Z3375⟩,⟨Z478,Z1468,Z2541,Z3753⟩,⟨Z652,(R u37 (R u1 Z1672 1) 37),Z2770,(R Z3958 u126 126)⟩,⟨(R u84 Z906 84),(R u110 (R u101 Z1940 101) 110),(R u60 (R u57 Z3000 57) 60),(R Z4099 u126 126)⟩⟩,⟨⟨Z285,(R u57 Z1250 57),(R u110 (R u101 Z2304 101) 110),Z3446⟩,⟨Z509,Z1503,Z2591,Z3823⟩,⟨(R u71 Z742 71),Z1751,Z2834,Z4016⟩,⟨(R u84 Z1002 84),Z2054,(R u57 Z3110 57),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1072 u69 69),(R (R Z2143 u46 46) u58 58),(R Z3260 u128 128)⟩,⟨Z386,Z1336,Z2406,Z3591⟩,⟨(R Z571 u28 28),Z1543,(R u60 Z2655 60),Z3904⟩,⟨Z811,Z1828,(R u57 Z2923 57),(R Z4046 u56 56)⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),Z2223,Z3322⟩,⟨Z455,Z1388,Z2488,Z3708⟩,⟨Z598,Z1598,(R u37 Z2716 37),(R Z3935 u126 126)⟩,⟨Z883,(R u101 Z1898 101),(R u121 Z2939 121),(R Z4072 u96 96)⟩⟩,⟨⟨Z159,Z1212,Z2254,Z3386⟩,⟨Z482,Z1485,(R Z2562 u58 58),Z3763⟩,⟨(R u110 Z687 110),(R u101 (R u65 Z1698 65) 101),Z2780,Z3964⟩,⟨Z915,(R u37 (R u7 Z1973 7) 37),(R u57 Z3013 57),Z4106⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1265 121),(R u101 Z2317 101),Z3500⟩,⟨Z522,Z1507,Z2604,Z3833⟩,⟨(R u71 Z749 71),Z1755,Z2841,Z4021⟩,⟨(R u84 Z1012 84),Z2064,(R u57 Z3124 57),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1089,Z2170,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u65 Z424 65),Z1340,Z2415,Z3616⟩,⟨Z575,Z1553,Z2679,(R Z3909 u96 96)⟩,⟨(R u65 Z847 65),Z1843,(R u57 Z2927 57),Z4052⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1163 71),(R u60 Z2231 60),Z3328⟩,⟨Z460,Z1392,(R u57 Z2503 57),Z3715⟩,⟨(R Z621 u5 5),(R Z1603 u96 96),(R u101 Z2736 101),Z3943⟩,⟨(R u84 Z892 84),(R u37 Z1912 37),(R u121 Z2943 121),(R (R Z4077 u96 96) u126 126)⟩⟩,⟨⟨(R u84 Z181 84),Z1224,Z2262,Z3425⟩,⟨Z486,Z1495,(R Z2567 u58 58),Z3782⟩,⟨Z705,Z1723,Z2792,Z3979⟩,⟨(R Z938 u20 20),(R u101 (R u71 Z1999 71) 101),(R u121 Z3037 121),(R Z4112 u126 126)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1274 121),(R u110 Z2362 110),Z3563⟩,⟨Z529,Z1512,Z2618,Z3858⟩,⟨Z759,Z1761,Z2855,Z4026⟩,⟨(R u84 Z1020 84),(R u57 Z2076 57),(R u121 Z3149 121),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1121,Z2194,(R u64 Z3274 64)⟩,⟨Z441,(R Z1363 u28 28),Z2432,Z3653⟩,⟨Z581,Z1565,(R u84 Z2686 84),Z3915⟩,⟨(R u65 Z856 65),Z1868,(R u121 Z2931 121),(R Z4063 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1171 71),(R u60 Z2237 60),Z3339⟩,⟨Z472,(R u84 Z1428 84),(R u121 Z2525 121),Z3722⟩,⟨Z635,(R u64 Z1622 64),Z2753,Z3953⟩,⟨(R u84 Z902 84),(R u110 (R u101 Z1936 101) 110),(R u121 Z2981 121),Z4086⟩⟩,⟨⟨(R u84 Z187 84),(R u57 Z1242 57),(R Z2273 u124 124),Z3434⟩,⟨Z497,Z1499,Z2587,Z3792⟩,⟨(R u7 Z725 7),Z1728,(R Z2805 u126 126),Z4004⟩,⟨(R u84 Z950 84),Z2049,(R u121 Z3041 121),(R Z4128 u126 126)⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z1280 121),(R u110 Z2373 110),Z3569⟩,⟨Z540,Z1516,Z2642,Z3864⟩,⟨Z775,Z1787,(R Z2906 u128 128),Z4033⟩,⟨Z1025,(R u121 Z2102 121),(R (R Z3183 u46 46) u58 58),(R Z4156 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4167 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1058,(R (R Z2138 u46 46) u58 58),Z3257⟩,⟨(R u71 Z367 71),(R Z1313 u58 58),Z2382,Z3578⟩,⟨Z547,Z1531,Z2647,Z3876⟩,⟨Z797,Z1818,(R u57 Z2920 57),Z4043⟩⟩,⟨⟨(R u65 Z64 65),Z1127,Z2220,Z3317⟩,⟨Z450,Z1379,(R u110 Z2472 110),Z3689⟩,⟨Z595,Z1594,(R u37 Z2703 37),Z3924⟩,⟨Z873,(R u101 Z1891 101),(R u121 Z2936 121),(R Z4069 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1184,Z2250,Z3382⟩,⟨Z479,Z1469,Z2548,Z3754⟩,⟨(R Z675 u46 46),(R u37 (R u1 Z1677 1) 37),Z2771,Z3959⟩,⟨Z907,(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60),(R Z4100 u126 126)⟩⟩,⟨⟨Z287,(R u57 Z1251 57),(R u110 (R u101 Z2307 101) 110),Z3452⟩,⟨Z512,Z1504,Z2593,Z3824⟩,⟨(R u71 Z745 71),Z1752,Z2836,Z4017⟩,⟨(R u84 Z1004 84),Z2055,(R u57 Z3111 57),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1073 u69 69),(R u110 Z2155 110),(R Z3261 u128 128)⟩,⟨Z387,Z1337,Z2411,Z3610⟩,⟨(R Z572 u28 28),(R (R Z1549 u96 96) u126 126),(R u60 Z2661 60),Z3905⟩,⟨(R u1 Z814 1),Z1834,(R u57 Z2924 57),(R Z4048 u126 126)⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1139 7),Z2225,Z3323⟩,⟨Z456,Z1389,(R u57 Z2490 57),Z3710⟩,⟨Z602,(R Z1600 u96 96),(R u101 Z2729 101),(R Z3936 u126 126)⟩,⟨Z884,(R u101 Z1901 101),(R u121 Z2940 121),(R Z4073 u96 96)⟩⟩,⟨⟨(R Z162 u20 20),(R u84 Z1215 84),Z2256,Z3388⟩,⟨Z483,Z1487,(R Z2563 u58 58),Z3776⟩,⟨(R u110 Z688 110),(R u101 (R u65 Z1703 65) 101),Z2783,(R Z3965 u96 96)⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),(R u57 Z3014 57),Z4107⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1268 121),(R u101 Z2320 101),Z3501⟩,⟨Z523,Z1509,Z2610,Z3835⟩,⟨(R u71 Z751 71),Z1757,Z2843,Z4022⟩,⟨(R u84 Z1017 84),(R u57 Z2067 57),(R u121 Z3142 121),(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1097,Z2183,(R u64 Z3267 64)⟩,⟨(R u65 Z431 65),Z1341,Z2418,Z3619⟩,⟨Z576,Z1554,(R u84 Z2680 84),(R Z3910 u96 96)⟩,⟨(R u65 Z849 65),Z1865,(R u57 Z2928 57),Z4053⟩⟩,⟨⟨Z87,(R u71 Z1165 71),Z2232,Z3331⟩,⟨Z467,Z1393,(R u121 Z2516 121),Z3716⟩,⟨Z626,(R Z1604 u96 96),(R u101 Z2742 101),(R Z3945 u96 96)⟩,⟨(R u84 Z894 84),(R u101 Z1932 101),(R u121 Z2944 121),(R Z4078 u96 96)⟩⟩,⟨⟨(R u84 Z183 84),(R u84 Z1227 84),Z2264,Z3427⟩,⟨Z490,Z1496,Z2573,Z3784⟩,⟨(R u7 Z716 7),Z1724,Z2795,Z3999⟩,⟨(R u84 Z945 84),(R u101 (R u71 Z2000 71) 101),(R u121 Z3038 121),Z4113⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1276 121),(R u110 Z2366 110),Z3564⟩,⟨Z531,Z1513,Z2620,Z3859⟩,⟨Z764,Z1763,Z2886,Z4028⟩,⟨(R u84 Z1021 84),(R u57 Z2080 57),(R u121 Z3150 121),Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1123,Z2195,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z443,(R Z1364 u28 28),Z2435,Z3658⟩,⟨Z587,Z1577,(R u84 Z2689 84),Z3916⟩,⟨Z859,Z1869,(R u121 Z2932 121),(R Z4065 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1172 71),Z2238,Z3351⟩,⟨Z473,(R u84 Z1434 84),(R u121 Z2529 121),Z3724⟩,⟨(R Z647 u69 69),(R Z1627 u28 28),Z2758,Z3954⟩,⟨(R u84 Z903 84),(R u101 Z1937 101),(R u121 Z2982 121),Z4088⟩⟩,⟨⟨Z247,(R u57 Z1244 57),Z2276,Z3437⟩,⟨Z499,Z1500,Z2588,Z3818⟩,⟨(R u71 Z736 71),Z1729,Z2806,Z4009⟩,⟨(R u84 Z952 84),Z2051,(R u64 (R u60 Z3057 60) 64),(R Z4129 u126 126)⟩⟩,⟨⟨(R u7 Z341 7),Z1288,(R (R u110 Z2376 110) u126 126),Z3570⟩,⟨Z541,Z1517,Z2643,Z3866⟩,⟨Z785,Z1799,(R Z2907 u128 128),(R Z4035 u96 96)⟩,⟨Z1038,(R u121 Z2106 121),Z3211,(R Z4160 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1067,(R (R Z2140 u46 46) u58 58),(R Z3258 u128 128)⟩,⟨(R u71 Z368 71),(R (R Z1314 u28 28) u58 58),Z2395,Z3579⟩,⟨(R Z569 u28 28),Z1532,(R u60 Z2649 60),Z3881⟩,⟨Z799,Z1821,(R u57 Z2921 57),Z4044⟩⟩,⟨⟨(R u65 Z65 65),Z1128,Z2221,Z3319⟩,⟨Z452,Z1381,(R u110 Z2474 110),Z3690⟩,⟨Z596,Z1595,(R u37 Z2712 37),Z3926⟩,⟨Z881,(R u101 Z1892 101),(R u121 Z2937 121),(R Z4070 u96 96)⟩⟩,⟨⟨Z141,Z1196,Z2251,Z3384⟩,⟨Z480,Z1472,Z2551,Z3756⟩,⟨(R Z678 u46 46),(R u37 (R u1 Z1678 1) 37),Z2772,Z3961⟩,⟨Z908,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3002 57) 60),Z4102⟩⟩,⟨⟨Z290,(R u57 Z1253 57),(R u110 (R u101 Z2310 101) 110),Z3458⟩,⟨Z515,Z1505,Z2594,Z3825⟩,⟨(R u71 Z746 71),Z1753,Z2837,Z4018⟩,⟨(R u84 Z1005 84),Z2056,(R u57 Z3112 57),(R Z4138 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1075 u69 69),(R u110 Z2162 110),(R Z3262 u128 128)⟩,⟨(R u1 Z389 1),Z1338,Z2412,Z3614⟩,⟨Z573,(R (R Z1550 u96 96) u126 126),Z2674,Z3906⟩,⟨(R u1 Z830 1),Z1839,(R u57 Z2925 57),Z4049⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1148 7),(R u60 Z2226 60),Z3324⟩,⟨Z458,Z1390,(R u57 Z2497 57),Z3712⟩,⟨Z605,(R Z1601 u96 96),(R u101 Z2732 101),Z3938⟩,⟨(R Z887 u20 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),(R Z4074 u96 96)⟩⟩,⟨⟨(R Z164 u20 20),(R u84 Z1220 84),Z2258,Z3390⟩,⟨Z484,Z1490,(R Z2565 u58 58),Z3778⟩,⟨(R u110 Z696 110),(R u101 (R u65 Z1704 65) 101),Z2786,Z3973⟩,⟨Z932,(R u101 (R u71 Z1988 71) 101),(R u57 Z3015 57),Z4108⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1270 121),(R u110 Z2356 110),Z3505⟩,⟨Z525,Z1510,Z2615,Z3841⟩,⟨Z754,Z1758,Z2845,Z4024⟩,⟨(R u84 Z1018 84),(R u57 Z2070 57),(R u121 Z3143 121),(R Z4145 u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z1098,Z2191,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z436,Z1355,Z2420,Z3620⟩,⟨Z577,Z1559,(R u84 Z2683 84),Z3913⟩,⟨(R u65 Z851 65),Z1866,(R (R u57 Z2929 57) u58 58),Z4055⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1167 71),(R u60 Z2233 60),Z3333⟩,⟨Z469,(R u84 Z1422 84),(R u121 Z2519 121),Z3718⟩,⟨Z628,(R u64 Z1610 64),(R u101 Z2745 101),Z3948⟩,⟨Z899,(R u110 (R u101 Z1933 101) 110),(R u121 Z2945 121),Z4079⟩⟩,⟨⟨(R u84 Z184 84),Z1235,Z2267,Z3432⟩,⟨Z493,Z1497,Z2577,Z3786⟩,⟨(R u7 Z722 7),Z1726,(R Z2801 u126 126),Z4001⟩,⟨(R u84 Z947 84),Z2011,(R u121 Z3039 121),Z4115⟩⟩,⟨⟨Z334,(R u121 Z1277 121),(R u110 Z2368 110),Z3566⟩,⟨Z535,Z1514,Z2639,Z3861⟩,⟨Z769,Z1765,Z2888,(R Z4030 u56 56)⟩,⟨(R u84 Z1022 84),(R u121 Z2093 121),(R u64 Z3160 64),(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1124,Z2217,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z444,(R Z1365 u28 28),(R u110 Z2462 110),Z3663⟩,⟨Z589,Z1590,(R u84 Z2692 84),Z3920⟩,⟨Z864,Z1870,(R u121 Z2933 121),(R Z4066 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1174 71),(R u60 Z2239 60),Z3352⟩,⟨Z476,(R (R Z1443 u96 96) u124 124),(R u121 Z2532 121),Z3739⟩,⟨(R Z649 u69 69),Z1659,Z2760,Z3955⟩,⟨(R u84 Z904 84),(R u101 Z1938 101),(R (R Z2998 u124 124) u126 126),Z4090⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1245 57),(R u37 Z2291 37),Z3439⟩,⟨Z500,Z1501,Z2589,Z3820⟩,⟨(R u71 Z739 71),Z1732,(R Z2830 u56 56),Z4010⟩,⟨Z969,Z2052,(R u60 (R (R Z3076 u28 28) u58 58) 60),Z4131⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1310 u28 28) u58 58),(R (R u110 Z2378 110) u126 126),Z3572⟩,⟨Z544,Z1518,Z2644,Z3868⟩,⟨Z788,Z1813,(R Z2909 u128 128),Z4038⟩,⟨Z1051,Z2112,Z3251,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
