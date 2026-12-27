import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s1717922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12483084346) (lf 286725) (lf 286725)) (lf 58827831877675) (lf 15906480269) (lf 3490079)) (node (node (lf 14026940557) (lf 17046683750) (lf 14026940557) (lf 14026940557)) (lf 3959873587) (lf 68725718556749) (lf 3244369)) (node (lf 32437539397651) (lf 33539064438813) (lf 15906726059) (lf 327687)) (node (lf 106113677861009) (lf 140200551866551) (lf 8523735135) (lf 12080021544))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 90673421238059478307651620) (lf 15101206673) (lf 3457325)) (node (lf 15944596496389) (lf 103366241058964) (lf 9298167940976811344028) (lf 3244383)) (node (lf 121506840682645) (lf 139101174472891) (lf 16980484269) (lf 14362001415)) (node (lf 1368227) (lf 106115691421857) (lf 3187075) (lf 100067101294636))) (node (node (node (lf 24740957888517) (lf 14228774996) (lf 24740957888517) (lf 24740957888517)) (lf 7449468967) (lf 12618104422856248672326) (lf 3391803)) (node (lf 17044108140563) (lf 104465886920854) (lf 1843297) (lf 3539303)) (node (lf 12819112095) (lf 139100905906333) (lf 130857723101360) (lf 100065759117336)) (node (lf 55528357404677) (lf 55531042021381) (lf 3178761) (lf 12080185396))) (node (node (node (lf 1695889) (lf 14227914836) (lf 1695889) (lf 1695889)) (lf 35737416605737) (lf 8255168603) (lf 3211591)) (node (lf 18143619768341) (lf 94905178124557991190806554) (lf 195720318328868) (lf 3449251)) (node (lf 53328528777241) (lf 69823216705583) (lf 8523833403) (lf 98966515908636)) (node (lf 95668720124038) (lf 12175328519692063703106) (lf 3375385) (lf 116560447045686)))) (node (node (node (node (lf 872488965) (lf 12885491776) (lf 872488965) (lf 872488965)) (lf 102816082665643) (lf 778319) (lf 3522851)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 139103322218715) (lf 3473749)) (node (lf 10404369013426501148690) (lf 35738221977629) (lf 59930565189677) (lf 12080701492)) (node (lf 8265006124671624773784) (lf 140200551833759) (lf 115457101795695841518534718) (lf 548904))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 103915460010125) (lf 5704933395) (lf 3375413)) (node (lf 46730922074117) (lf 30239992635415) (lf 69825498701911) (lf 3490145)) (node (lf 8117414157133615939724) (lf 103916399599773) (lf 1957999) (lf 819207)) (node (lf 29139809902627) (lf 106115624206496) (lf 3260675) (lf 13892943916))) (node (node (node (lf 95118293082253) (lf 15034081376) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 14967038103) (lf 3309887)) (node (lf 47830836387863) (lf 31339772813337) (lf 6510321697) (lf 3342701)) (node (lf 14966579355) (lf 1564735) (lf 1007667) (lf 10201137176)) (node (lf 12080947362) (lf 56630687899719) (lf 3162383) (lf 117659824472116))) (node (node (node (lf 1695903) (lf 14362116182) (lf 1695903) (lf 1695903)) (lf 106114751783085) (lf 14832853147) (lf 3375433)) (node (lf 10330320810210796666888) (lf 104466222637210) (lf 1603340847750348836) (lf 3391869)) (node (lf 53328528744465) (lf 96114251522628260181950494) (lf 8389615709) (lf 10469531676)) (node (lf 22542605918217) (lf 1925327) (lf 3490073) (lf 12214648886)))) (node (node (node (node (lf 2483200005) (lf 117660629778496) (lf 2483200005) (lf 2483200005)) (lf 1053944579064422562) (lf 1827023) (lf 3408169)) (node (lf 82814444134824463330082835) (lf 11363464596172608782356) (lf 139103322218709) (lf 3408215)) (node (lf 102265185861787) (lf 68723839311901) (lf 59930162339885) (lf 12483354682)) (node (lf 2885984291) (lf 9371806279240076607646) (lf 17114579134) (lf 14227767336))) (node (node (node (lf 40133852274697) (lf 14227767368) (lf 40133852274697) (lf 40133852274697)) (lf 8707709974640019669132) (lf 46734814781461) (lf 3506485)) (node (lf 46732801187861) (lf 93696104730989123407855638) (lf 140202833862875) (lf 3424613)) (node (lf 2080595991) (lf 106115557138589) (lf 13503584176538449985582) (lf 16912449543)) (node (lf 29140078370853) (lf 680003) (lf 3350935) (lf 11543543852))) (node (node (node (lf 385041) (lf 1695846) (lf 385041) (lf 385041)) (lf 16040452267) (lf 1761433) (lf 3440961)) (node (lf 47832447049751) (lf 35737953542185) (lf 123710025212113) (lf 3309935)) (node (lf 1318945) (lf 69823350956091) (lf 8523800663) (lf 117657945423896)) (node (lf 56627600613411) (lf 44535120453641) (lf 3293455) (lf 138550545711156))) (node (node (node (lf 1140957193) (lf 15033204832) (lf 1140957193) (lf 1140957193)) (lf 12953460909) (lf 53332555817045) (lf 3490121)) (node (lf 10330428900450345582600) (lf 1548349) (lf 13208400242012120989734) (lf 3539325)) (node (lf 106113677910173) (lf 140200686117051) (lf 139104127525053) (lf 116558702215196)) (node (lf 10920724719606218145828) (lf 7315529805) (lf 3326235) (lf 12482797626)))) (node (node (node (node (lf 188423) (lf 138551351017536) (lf 188423) (lf 188423)) (lf 59926403964941) (lf 53331750363153) (lf 3522857)) (node (lf 46730922074131) (lf 103366241058964) (lf 139103053717709) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 68723570745373) (lf 16980484331) (lf 1105992)) (node (lf 11208532131) (lf 4362592289) (lf 8523849793) (lf 835624))) (node (node (node (lf 79791760605864921497911300) (lf 835656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 12544200348022960848916) (lf 3473719)) (node (lf 116558702772373) (lf 104465886920854) (lf 140202699612319) (lf 3359079)) (node (lf 6375858207) (lf 139101174472861) (lf 16040960209) (lf 85772107743256)) (node (lf 55528894308389) (lf 55531042054213) (lf 3514795) (lf 100067638165556))) (node (node (node (lf 9961593105864873607174) (lf 17047347326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 123159665344664) (lf 3195205)) (node (lf 118209782161559) (lf 1531963) (lf 1925283) (lf 3424627)) (node (lf 53328528793625) (lf 69823350956079) (lf 7986667575) (lf 138548666662936)) (node (lf 56628540137507) (lf 1477224663142137864) (lf 3522835) (lf 12214362166))) (node (node (node (lf 5436088337) (lf 835684) (lf 5436088337) (lf 5436088337)) (lf 3691421747) (lf 53332555767885) (lf 3260747)) (node (lf 10805780629) (lf 68723839311931) (lf 7449960491) (lf 10200743943)) (node (lf 106113677893785) (lf 140200686117039) (lf 139104060407996) (lf 10469818396)) (node (lf 10920724719606218129416) (lf 14832771277) (lf 3490077) (lf 116560715481146))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138550948364346) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 8707854109071898083468) (lf 3178785)) (node (node (lf 14026940553) (lf 139654889193596) (lf 14026940553) (lf 14026940553)) (lf 3691405347) (lf 68725718556701) (lf 3375445)) (node (lf 50031738724379) (lf 68723570860077) (lf 16040943787) (lf 1105960)) (node (lf 123708011454617) (lf 140200551866543) (lf 8523735103) (lf 12214255656))) (node (node (node (lf 1368199) (lf 15033172035) (lf 1368199) (lf 1368199)) (lf 90673421238059478307651596) (lf 1008921229322190992) (lf 3522861)) (node (lf 29139004497941) (lf 1499191) (lf 9298167940976408625308) (lf 3318163)) (node (lf 103914386137229) (lf 103916399665325) (lf 15906480301) (lf 14362402902)) (node (lf 1400995) (lf 106115624304816) (lf 3195139) (lf 102266124582956))) (node (node (node (lf 42334217805837) (lf 14362001487) (lf 42334217805837) (lf 42334217805837)) (lf 7449600047) (lf 12618104422856248672278) (lf 3211583)) (node (lf 30238247673875) (lf 104465886920854) (lf 53332690051153) (lf 3359083)) (node (lf 14966595743) (lf 7084401006900703232156) (lf 974931) (lf 102264782405656)) (node (lf 55528894275589) (lf 97926090784102505085681668) (lf 3227913) (lf 12080242740))) (node (node (node (lf 1302663) (lf 138552693194836) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 6107586587) (lf 3227975)) (node (lf 13745439023113) (lf 105016045559963) (lf 1603340847750348836) (lf 3187075)) (node (lf 53328528777233) (lf 69823216705567) (lf 8255266875) (lf 100066027552796)) (node (lf 100067236438150) (lf 1695949) (lf 3408153) (lf 117659958689846)))) (node (node (node (node (lf 2483101701) (lf 12885549120) (lf 2483101701) (lf 2483101701)) (lf 102815948431523) (lf 909391) (lf 3211559)) (node (lf 1543675923) (lf 1482805) (lf 123709890977949) (lf 3490133)) (node (lf 102815008792731) (lf 68723839311925) (lf 68726792478765) (lf 12214255623)) (node (lf 8265006124671490523280) (lf 7084410014100092207262) (lf 140203773386943) (lf 589864))) (node (node (node (lf 40133852209157) (lf 17046683715) (lf 40133852209157) (lf 40133852209157)) (lf 6936768500368374268044) (lf 6107619411) (lf 3391797)) (node (lf 46732801155093) (lf 34638307581975) (lf 53332690001951) (lf 3514795)) (node (lf 1302559) (lf 139100906021037) (lf 69826438324327) (lf 1106020)) (node (lf 55528088969251) (lf 106115489988768) (lf 3285391) (lf 116559775957036))) (node (node (node (lf 112710479126669) (lf 819279) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 122060220711062) (lf 3350935)) (node (lf 47832447000599) (lf 35737953558569) (lf 6510223393) (lf 3162479)) (node (lf 12819095703) (lf 35738356244535) (lf 679987) (lf 10201194520)) (node (lf 12081004709) (lf 98530627489893313900199942) (lf 3211535) (lf 123157382692916))) (node (node (node (lf 1695919) (lf 14362132566) (lf 1695919) (lf 1695919)) (lf 11879702701) (lf 14967070875) (lf 3408201)) (node (lf 10330428900450345598996) (lf 855787295844155546) (lf 1612353545167495238) (lf 3416479)) (node (lf 53330676293657) (lf 106115691405495) (lf 8389501021) (lf 10469572636)) (node (lf 31338833174537) (lf 1925339) (lf 3522841) (lf 138550679928886)))) (node (node (node (node (lf 4630814725) (lf 123158187999296) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 1958095) (lf 3424553)) (node (lf 1220629) (lf 11363446580124630417428) (lf 139103322218701) (lf 3424599)) (node (lf 119857371906203) (lf 33538661785629) (lf 68726792233005) (lf 12885426183)) (node (lf 3422855203) (lf 1581121) (lf 140203706269886) (lf 14362001448))) (node (node (node (lf 40134926016521) (lf 14362001480) (lf 40134926016521) (lf 40134926016521)) (lf 8707709976289488437388) (lf 1531274456545771588) (lf 3522869)) (node (lf 46732801122309) (lf 93696104703966975552176150) (lf 140202833862871) (lf 3457381)) (node (lf 4228112411) (lf 139101174472885) (lf 17114718443) (lf 16912539772)) (node (lf 24741763391493) (lf 1613893) (lf 3416479) (lf 11543560236))) (node (node (node (lf 647185) (lf 16912449615) (lf 647185) (lf 647185)) (lf 12819226791) (lf 1843413) (lf 3522881)) (node (lf 84022336846697872777953286) (lf 35737953542169) (lf 15101321377) (lf 3482023)) (node (lf 18144022470681) (lf 35738356211759) (lf 8523800631) (lf 123155503644696)) (node (lf 30239724216359) (lf 1477224663142154308) (lf 3326223) (lf 139650057355316))) (node (node (node (lf 2214731785) (lf 15033221216) (lf 2214731785) (lf 2214731785)) (lf 11879686289) (lf 68725718605909) (lf 3539273)) (node (lf 10268893333) (lf 35738222026805) (lf 1925227) (lf 3359103)) (node (lf 123705863954589) (lf 106115691372719) (lf 16980476124) (lf 117658213859356)) (node (lf 10920688686960707141640) (lf 6241755205) (lf 3375389) (lf 12482838586)))) (node (node (node (node (lf 319495) (lf 139650862661696) (lf 319495) (lf 319495)) (lf 59926672416805) (lf 12396576851988690042896) (lf 3244331)) (node (lf 29139004465171) (lf 12617949348) (lf 139103053717661) (lf 3359067)) (node (lf 85837127663781805736230924) (lf 106115557187765) (lf 15906726061) (lf 1695879)) (node (lf 11476967587) (lf 4362477601) (lf 8523620417) (lf 16912449576))) (node (node (node (lf 10201669766) (lf 16912449608) (lf 10201669766) (lf 10201669766)) (lf 7449485359) (lf 1531274456545656852) (lf 3506487)) (node (lf 116560313385109) (lf 12752183462) (lf 140202699579551) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 103915996946589) (lf 1958097) (lf 10200875032)) (node (lf 55528088969221) (lf 46734143692805) (lf 3522821) (lf 102266661453876))) (node (node (node (lf 1187975) (lf 117661971955796) (lf 1187975) (lf 1187975)) (lf 26941189365801) (lf 1794139) (lf 3227973)) (node (lf 963857191877664902) (lf 67624193450027) (lf 1917090) (lf 3506547)) (node (lf 53330676293663) (lf 69823350956063) (lf 8523849851) (lf 139648178307096)) (node (lf 56628540203047) (lf 647245) (lf 3211543) (lf 12214403126))) (node (node (node (lf 82209907429036952849055752) (lf 16912449636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 68725987057749) (lf 3293515)) (node (lf 720660063086346376) (lf 33539064504365) (lf 13355992209000642732074) (lf 10201653272)) (node (lf 106113677893777) (lf 140200686117023) (lf 139104060407996) (lf 138548935098396)) (node (lf 1400875) (lf 14027432077) (lf 3522845) (lf 117660227125306))))) (node (node (node (node (node (lf 1335431) (lf 139650460008506) (lf 1335431) (lf 1335431)) (lf 58827831861283) (lf 663631) (lf 3359011)) (node (lf 11879587985) (lf 3691405331) (lf 68725718491165) (lf 3391829)) (node (lf 32437673615379) (lf 68723570860061) (lf 1941613) (lf 11543830572)) (node (lf 123708011454609) (lf 140200551866527) (lf 8523604031) (lf 12482723880))) (node (node (node (lf 1630343) (lf 819267) (lf 1630343) (lf 1630343)) (lf 90673421238059478307602444) (lf 5839167571) (lf 3359023)) (node (lf 46731190542357) (lf 31339772698647) (lf 1826911) (lf 3342687)) (node (lf 121506572181645) (lf 103916399665309) (lf 139104127393965) (lf 15033171975)) (node (lf 1351717) (lf 106115624304800) (lf 3227907) (lf 105564659515436))) (node (node (node (lf 9887797112474236461060) (lf 14362992726) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 91277957943850287122169894) (lf 12618104419007622332438) (lf 3244351)) (node (lf 47830433718291) (lf 35737953558581) (lf 6510338141) (lf 3506539)) (node (lf 10671579287) (lf 9298023808194401632412) (lf 974899) (lf 105563317338136)) (node (lf 99517413499043) (lf 97926681079912863791333380) (lf 3178765) (lf 13893009460))) (node (node (node (lf 1433735) (lf 139652204838996) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 104576584825608357357961242) (lf 3260743)) (node (lf 31337759301653) (lf 855787295844155546) (lf 195719848296484) (lf 3219847)) (node (lf 53330676293661) (lf 69823216672815) (lf 8255135803) (lf 102265050841116)) (node (lf 26940786663461) (lf 1794253) (lf 3424537) (lf 123157516910646)))) (node (node (node (node (lf 4630585349) (lf 13893107776) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 1712335) (lf 3309863)) (node (lf 1812127763) (lf 93089501971846011145191444) (lf 139103053766869) (lf 3539285)) (node (lf 120407194837147) (lf 35738221912093) (lf 68726792429645) (lf 12214919222)) (node (lf 1335331) (lf 9371810785588751483038) (lf 17114710238) (lf 647208))) (node (node (node (lf 40134925950981) (lf 647240) (lf 40134925950981) (lf 40134925950981)) (lf 8707709976289488486564) (lf 5839151123) (lf 3424565)) (node (lf 29139004465157) (lf 93694038668630720082395158) (lf 52232909938719) (lf 3375461)) (node (lf 2214846487) (lf 139100906021021) (lf 61030076833839) (lf 835591)) (node (lf 55528357404707) (lf 565315) (lf 3293443) (lf 117659287601196))) (node (node (node (lf 112711552966797) (lf 1695844) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 1761493) (lf 3375425)) (node (lf 47830836371475) (lf 35737953558553) (lf 12986944728738600452128) (lf 3211631)) (node (lf 14966579351) (lf 35738356244527) (lf 1666398940255895602) (lf 13892780056)) (node (lf 1368103) (lf 13826056326) (lf 3244303) (lf 12080414772))) (node (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460911) (lf 122060556427418) (lf 3424585)) (node (lf 10330428896601853558792) (lf 103366643761306) (lf 1612353545167495206) (lf 3441021)) (node (lf 53330676293649) (lf 106115691405487) (lf 8389500989) (lf 10469629980)) (node (lf 26940786647049) (lf 128657491869900) (lf 3195163) (lf 139650191573046)))) (node (node (node (node (lf 78582687194285503361908741) (lf 12885721152) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 33538393350187) (lf 1712209) (lf 3457321)) (node (lf 15944596496403) (lf 11363464594523139899412) (lf 123709890863261) (lf 3473751)) (node (lf 1286173) (lf 68723570810925) (lf 13429720636300764741676) (lf 12886007872)) (node (lf 2886000675) (lf 4362592317) (lf 140203706269886) (lf 15033172008))) (node (node (node (lf 40134926082057) (lf 15033172040) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 1531274456545771540) (lf 3359031)) (node (lf 99516339658901) (lf 93696104730989123407757334) (lf 140202833862815) (lf 3506533)) (node (lf 4228112407) (lf 106115557073053) (lf 17114718383) (lf 17046683655)) (node (lf 55528357437477) (lf 46734412161093) (lf 3449251) (lf 138550008840236))) (node (node (node (lf 647199) (lf 16913129596) (lf 647199) (lf 647199)) (lf 16040452263) (lf 1745049) (lf 3547567)) (node (lf 84023517546408279781031942) (lf 31339638497305) (lf 15101304993) (lf 3359091)) (node (lf 53328528793629) (lf 35738356211743) (lf 7986798679) (lf 10201366552)) (node (lf 56628003282983) (lf 1477220814650114056) (lf 3490065) (lf 102266795671606))) (node (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 12953460881) (lf 51133398294557) (lf 3195211)) (node (lf 10805780631) (lf 35738222026797) (lf 7449976939) (lf 3383707)) (node (lf 106113677910169) (lf 106115691372703) (lf 16980476092) (lf 123155772080156)) (node (lf 10920724715757726105608) (lf 7315497029) (lf 3391773) (lf 12482895930)))) (node (node (node (node (lf 581639) (lf 589891) (lf 581639) (lf 581639)) (lf 59926672416781) (lf 12396644407632502292496) (lf 3391789)) (node (lf 46731190509587) (lf 12617949332) (lf 139103053652125) (lf 3277149)) (node (lf 121506572230805) (lf 106115557187757) (lf 139104127639725) (lf 14227767303)) (node (lf 1351843) (lf 96716463925156082222497824) (lf 8389402689) (lf 17046683688))) (node (node (node (lf 1155085) (lf 17046683720) (lf 1155085) (lf 1155085)) (lf 4228243499) (lf 14832803989) (lf 3522871)) (node (lf 116560313417877) (lf 12752183446) (lf 8265145767599913156766) (lf 3457383)) (node (lf 10805829787) (lf 139100905971885) (lf 1958065) (lf 94568200896536)) (node (lf 29140078338053) (lf 55530236715013) (lf 3547567) (lf 105565196386356))) (node (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 6376104027) (lf 3342661)) (node (lf 963870386419851398) (lf 94905178124558541550665770) (lf 59930162274341) (lf 3539315)) (node (lf 18143888220177) (lf 34638576148511) (lf 8389615723) (lf 10469310492)) (node (lf 88858040197222780681601030) (lf 745551) (lf 3227927) (lf 12214460470))) (node (node (node (lf 9731940489) (lf 17046683748) (lf 9731940489) (lf 9731940489)) (lf 3557187619) (lf 53332555767837) (lf 3342667)) (node (lf 1269787) (lf 33539064504349) (lf 16040960235) (lf 10469212167)) (node (lf 123705863938193) (lf 105015911309487) (lf 2089087) (lf 139648446742556)) (node (lf 32438747504683) (lf 15906611405) (lf 3440927) (lf 123157785346106))))) (node (node (node (node (node (lf 1327238) (lf 12885450816) (lf 1327238) (lf 1327238)) (lf 10994520702001000833058) (lf 647239) (lf 3391779)) (node (lf 14027071633) (lf 3959840803) (lf 105181121531399715726917660) (lf 3424597)) (node (lf 10404368998033204142098) (lf 35738221977645) (lf 68726792478821) (lf 12080021511)) (node (lf 8264866511433774596240) (lf 140200551833775) (lf 69826438225983) (lf 12885426216))) (node (node (node (lf 1122313) (lf 835651) (lf 1122313) (lf 1122313)) (lf 97318390292645) (lf 6107603027) (lf 3309873)) (node (lf 29138736029701) (lf 34638307680279) (lf 53332690034775) (lf 3408225)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1135037413930401964) (lf 15033491552)) (node (lf 24741763391523) (lf 869299194305052832) (lf 3252619) (lf 11543314476))) (node (node (node (lf 9887797121270329483268) (lf 15033172047) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 12618104422856248573974) (lf 3277119)) (node (lf 30238650343447) (lf 31339772813353) (lf 6510338129) (lf 3309933)) (node (lf 12819095707) (lf 9298010295745849426076) (lf 1007699) (lf 10201096216)) (node (lf 11544076450) (lf 1736901) (lf 3244301) (lf 116560312827956))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 11215908654132681342992) (lf 14967087323) (lf 3342663)) (node (lf 18143619768329) (lf 104466222637226) (lf 1603340847750348836) (lf 3375485)) (node (lf 35736342700049) (lf 69823216672799) (lf 2072701) (lf 105563585773596)) (node (lf 31338833174565) (lf 1794255) (lf 3473689) (lf 12214632502)))) (node (node (node (node (lf 4630618117) (lf 116561118134336) (lf 4630618117) (lf 4630618117)) (lf 1053937981860438178) (lf 1695943) (lf 3375401)) (node (lf 5570256915) (lf 11363464596172608782372) (lf 139103053766813) (lf 3359063)) (node (lf 120409073885339) (lf 68723839311917) (lf 68726792429613) (lf 12482723847)) (node (lf 2617548835) (lf 9371810785588483047582) (lf 17114710206) (lf 1695784))) (node (node (node (lf 22541666230281) (lf 1695816) (lf 22541666230281) (lf 22541666230281)) (lf 8707709976289488486540) (lf 1744981) (lf 3473717)) (node (lf 46731190509573) (lf 93696104730989123407855654) (lf 105785658228184424664121374) (lf 3391845)) (node (lf 4228128799) (lf 106115557138605) (lf 69826438291503) (lf 1106022)) (node (lf 55528894275619) (lf 581699) (lf 3326211) (lf 123156845821996))) (node (node (node (lf 112161729937549) (lf 835663) (lf 112161729937549) (lf 112161729937549)) (lf 12819226795) (lf 1843415) (lf 3408193)) (node (lf 47832446984211) (lf 31339772715033) (lf 15101321437) (lf 3285391)) (node (lf 14966841503) (lf 35738356244511) (lf 8523800679) (lf 116558433779736)) (node (lf 30239321546787) (lf 40136939708425) (lf 3260687) (lf 12080431156))) (node (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 1810525) (lf 3457353)) (node (lf 10330428900450345598984) (lf 104466155389082) (lf 1612353544697462822) (lf 3473789)) (node (lf 87046201075363972919820304) (lf 106115691405471) (lf 14020088513050138345532) (lf 13892812828)) (node (lf 89462576903014139050622984) (lf 1679437) (lf 3277083) (lf 105565599039546)))) (node (node (node (node (lf 73735) (lf 12885737536) (lf 73735) (lf 73735)) (lf 59926672416811) (lf 53331750395977) (lf 3506473)) (node (lf 29138736029715) (lf 11363464596172608667668) (lf 139103322218653) (lf 3490135)) (node (lf 85835946946058649289785356) (lf 68723570810909) (lf 13429788191944845393964) (lf 589831)) (node (lf 10699336765825203077155) (lf 4362592305) (lf 8523849825) (lf 819240))) (node (node (node (lf 79791760533807327459983364) (lf 819272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 1531270608053633044) (lf 3408183)) (node (lf 117110136348821) (lf 93696104730988573316399126) (lf 140202699612375) (lf 3539301)) (node (lf 6375596055) (lf 139101174472877) (lf 1958125) (lf 17046757502)) (node (lf 29139809902597) (lf 55530505183301) (lf 3482023) (lf 139649520484396))) (node (node (node (lf 647215) (lf 17046683727) (lf 647215) (lf 647215)) (lf 16040583343) (lf 1843353) (lf 3178821)) (node (lf 100615985504407) (lf 35737953443865) (lf 1013431976714698912) (lf 3391859)) (node (lf 35736342749209) (lf 69823350956087) (lf 7986798647) (lf 10201382936)) (node (lf 56628540153895) (lf 1477224663142154248) (lf 3490067) (lf 105565330604086))) (node (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 864788446912544912) (lf 68725718605853) (lf 3244363)) (node (lf 10268893321) (lf 35738222026781) (lf 7315742763) (lf 3473791)) (node (lf 123708011454623) (lf 140200686117047) (lf 16980345020) (lf 10469802012)) (node (lf 10920724719606218145800) (lf 7315496973) (lf 3440925) (lf 13893058618)))) (node (node (node (node (lf 1122439) (lf 14227767363) (lf 1122439) (lf 1122439)) (lf 59926403915789) (lf 15101206733) (lf 3440941)) (node (lf 46732801122323) (lf 12148048020) (lf 8265136760400524181660) (lf 3211615)) (node (lf 88521223348365) (lf 106115557187741) (lf 16980484301) (lf 14228185172)) (node (lf 11476983971) (lf 106115691421873) (lf 3162371) (lf 98967589650476))) (node (node (node (lf 24740957921293) (lf 14227767375) (lf 24740957921293) (lf 24740957921293)) (lf 4228243495) (lf 1761367) (lf 3359035)) (node (lf 1237015) (lf 12282282134) (lf 9371950412022486253726) (lf 3506535)) (node (lf 10805829783) (lf 139100905971869) (lf 1941681) (lf 98966247473176)) (node (lf 55528894341157) (lf 55531042086981) (lf 3383707) (lf 12080144436))) (node (node (node (lf 1433745) (lf 14227898452) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 6241869851) (lf 3162439)) (node (lf 1253401) (lf 94905178124558541550665754) (lf 195720318328900) (lf 3252619)) (node (lf 35736342732825) (lf 69823216705591) (lf 8389615675) (lf 94568469331996)) (node (lf 88859811084653856798556166) (lf 876623) (lf 3277079) (lf 13893025846))) (node (node (node (lf 10805715085) (lf 16912449638) (lf 10805715085) (lf 10805715085)) (lf 3557187603) (lf 68725987057693) (lf 3178833)) (node (lf 32437673631771) (lf 68723570860085) (lf 1941739) (lf 10470088732)) (node (lf 123708011454621) (lf 105015911309471) (lf 8523800639) (lf 11543085096)) (node (lf 32438613270563) (lf 14832738445) (lf 3473695) (lf 12483067962))))))
set_option maxRecDepth 524288 in
private def p1717922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x158416e495989ca255e459828e8d0f1bb41bfc6e10d0d0df610582e684130824036810b06fe0ba2104c20906f925562ce879492a702e414e46758cea0f821bec37d05cd17e628285728b7316e42fc49518b3a1d624a7c875061e1eba4a6c33f0539252e1c1838500d925262598590928f082c176490f86da243a4a2c0b50539250e24d8941865a15da49fc17901f524f624b85769277125c49cc33f0aed24de24d83390aed24d618382f30f4524ce1bc837b00d924c61b582bc925f230c21b492d865a0ba2495c381057924a6183830b0f69136626c83ec924f230c14a4925866e15da491c1c511e517d637585f492430684003491f8a0a11bc2b9491d82861642332c6cf0cc9246e45f84ee92330ddc15e46ef8da61bba48bc0b9053d24560cf800692270ddc2c7491191661392487c36f00d9243635986d30d11242e124814100d9242605e80fa920f16dc31745fb8b7a17ea310c6d30c411abe37586ae920b0cdc4804903884a10da480c5210ae923fe18b84830add18b62ed85ed8dca17b230ec6eb0c39187e31686e10c3d23f6384800691f30c2447c828d11f7225432747058e0a001a47cc309073923de3c388f5865e0a6a479c33d053523c638f884100d91c5638a80068d631b8435848ef8e22001a476c3330aed23ae1a588bc91d322e430741498292044a473c19d053523960cc80068c6b18d437a85e091c701641f085cb0dca19d2470c49b0aed237e1a484a50b211aa635586a891bb0ccc14e463d8b7a18f2379c6f50de5236e35c84ec91b3043c23646938dc21a4a469c5050ae9233e24a848b07d918ce2de8632919314e426b462b8c56231e37585e2918b0ddc2c848c38d1618c22e0c6d50a9900e602c80390b921b8c2e048a98416001a2e9c049046516c602c85b10ba516d60d8828e8b6706fc14740d982f601b2023c0470fb6036441d858d10721c6441783cd0a5216441a485b510120dc43f9855f0502155c3c581d709da1aec35e85b30b6e1b5c31c854d055e0adc16780bf08961d244198455084a20c22dac5b505961e2a2dac5570b6a1d243c581d711860d2445482b4918718e42db86bd09d916d622b88c68b43024c14e404781b220ec2c68719105e14cc29a859106920ddc1c08389101201b44618047118d13560dc828e87ff143c27043f7884a153210ec4511065011e41d88090fe6157c17c88c9106201bc38c882f105a1c5c22b8749118a0ffc2d381511126113c3b58833014a233c34286870b6616d42f1864f0bee1bb407580f1073a046c2b780c9001208741fb80470b8a16843c585c904be01621ffc80908ae1d2441d87f305f22324418882f07fe0fb4245876b02be234c26a48d784f615bc14888d5912e1bb226ac76b1012057c46284d48d1716e434548d388ae1d24052803d023617ec46785bd0d190ffe40488c507fe12543b5815f09ab1dac05284d50b661a1446748d184f60a42467c44f086a109441944d58842202441d87f305f2178c327839d04b21354078802701112336119822f03360842465c45310691ba637586e89187230c41888c988a6231e2ce8834918b0b5c3c548c388de1c64417847b090620d43b588930b4f108426b40d98b1a20bc29985350b22169c06c85730aee147c199833f064e0fb446187db0712044423648c385460e2c0a3846c81b314cc41788870ed6036417885750a421e9c186830110120dc43f940d98a6e0362460c557036a075c27084ed117f1ab4451c6f50d7103664178533114620d4443876b069220e42ba833d06660c9c3d388090fe6059406c87db05021e2c45ec557059609840eb839d055e22ee32688b98dea18d206cc575105e14cc1a485350e320e240368837105e221c3b588a3106a0ccc40483270fe60cf43d388ab106211bc41c80d90b7f024c14f8219833a136a06cc78b02ca036207bc6e10ca1036613081b500de14a429d853d01ee036410c84ed0a86155421a88330d0a11442d987490c220b5c0f842198d721aec2df85b30be61a0c3568641023610d427082190a8e0b7206cc261105a207438b81cd03aa074415f88b70bea17dc2d985b50c9e1a1c1ce843505ae10943a480d9106522de08d81190082040407f88a7800601642d186e50b9503de2a2854b086a1a0c34286870b7e16cc2da86b90c9e17dc276839d0236073416b803d057e1d2407b80f50111169e2c8858d107214cc29a8529105e1f0429b85750ae620dc3c582f108de221c45188ab03721dac41a88310162169c14a85c784f609e43f983810fb5169e3b587c1016206e4314862d0c5e18c42df85b50b6e16e435c85f70d661a2c27084e507ea0f042d384ed0a8610d22d3c76b05e21c64417881d0e2e075c0e887db06ee0e041c488a710121fcc036821302ca01bc08d8119008e04042e385a58006169c2d248b589c222ce31788b18da61aca457c2f10ae922a605f80cb115122b613c82908ca716f432948ab891a12641f648a9889620ca453c37707020d0a452c6eb0d09228e244849307d9228602e805f0715227e04982a0913b000c1f085a50dbe19da44dc4910ae522661998574912f16d431645af800616c42d748958dd618aa449c17d02e601b2448c5350b1d223e3f987ff0ff222361dc84329117066c003488983ae13b2443c48f093a0fb2068c0d109560d54221854b0561221616282cd0e7d) (q (ReplayFast.packedGroup 6 0x293e3358a4d8d5e1392525c869036a1eb2524c47108f219f2523c55703ae13ba522c23b1335290e0dc8a418772139251fc331053928f63718292947700bc0b480f0947307fc2eb4a37805207d251ac263007e0892519c7a912cd28c61788576945f02ac1484a2d8d8a28ae0e2829a945318142f34a27834a0a6a44fc1a5113d28964be88e903e126d60e989b494470d242c84a2183fa229a4dac1cf1335233e0da84e08e5706d44e441a7839e069c0fa471f85960b3439d471b8e361d7c17a87648e370bdc18687a2883307fc2ea407b807e106403d46ff836a07e237dc553055d1bd63c68789114d1bae41188470e4a229a2e9c3290ba51b962d886a48daf09e436b82910dc7225431b46e187020bba36fc27d04fe169236ec38105cd0b9648782e500d91b6e23482ec8db31d740dc87768daf09e415846d384f20aba367c281119d176e2ac85da8d971c9c00346c58e66001a361c6fb000d1af638680068d571c7c00346a38e46001a34dc6ff000d1a5e39580068cf71cdc00346758e06001a338c719000d103e38d83ec879b103c1e6464b8e36001a1e5c407075e0f2a2f8c64b0be10f8635183e080b31a8c02c40038d46000a2d4c6cf0b51177636f85dc8cc71b7c331466f8dca19d22d1c6e50b45196637286588b771b8c2dd465f8dc61b2a32ac6e30cbd065e32a81968123195404840158caa005230cc6550c31188e32a86228bff1b842ff466d8dc219b22fec6eb0bf9175637585d48c831bac32045cd8d5617322e4c6ab0b9101ee355807a8c4b1aac34b46098d5619c2303c6d30d791816369866e8bb31bd42ec44658dea1192122c6f50489175e37a85d68a9b1b6c2a646018dba15322ffc6d90a9917f636b854c89f71b1427d45d98d8613ea232c69b08c90f8633d83e0848b189412241978c12065a2ebc605032d17563038196827717f409d45d18bfe04ea2e6c601027502462ec80908b93175c048407b8baa01ea02cc5d100b116ee2e480588b5b173402c40158b760052001c5ad000516a62d48002916f0c0445b499b803226d2068c55901a123ae165899a919f0bd44754039802e00e2298c78f119d077600d81dc81a7006406941df8036077a25fc40b0a61106e202841a878b0eb41e244af881212ba1e1c3ad078500de00b8036879700741e5441d880a107206ac01901a9092e209824a828710440a14423881a108a06dc02101b5037601080dc83c7008c0f141e18046078225ec411097d00ee20884bc803f007c01d49e184a2278208ec11d12dd287e1bb83a88bb7109406584428b9f173c02c418b8006062c2ed459586ee16522d1c5a3000528761dc83d48c7f1bd431f490b810a242a50dc4b10b2109ae139826b00d928664688a178c52170637a85c0942b119c2c84a13920e0a4235cc6f50d7213aa508c0210573008c15c4a0f8e7606e43aa4a0d87f20ff42a0420986520822505c4fd0b1d282618b82ff0ec9281e1b882e68c0710c4219405f80b21724371860280bb017c02e83908b9f1b3c2e74a0583721ec2501c27912f9280623482e893ff1ff440284a90ff5236e37a88da93fb14cc28d854093f70ca410682e693f30a4c4fbc61503e127d630a8292886310c427249f3884a10d24f8c72f000d27be05f844293db0dd41b9806c93d706fc0d8879682170dc418f82e9074e042c4b449e984f216d2467c8cf0eb9279e1c3838900d9128e21284448943128c1f284a093cb035c15e49e38a8a150c4e749e18a06083a4efc27b05fe0a524eec42b094e11022cfc6e30b3e000a32dc6df0cb5276e05f84448b871b7c2e149d987a611044ebc68f0cd1275628f857293a721bc2ac87ec93a3228c30749cf8522230c21a49cd8146271233ec67d07c1272e05589c4939325e44e3c6d509c12716078862b0521270e13d82f30521270613c82b2937f10641eb49bd8a9215bc2f584e0937710941dc8437121a137a4dcc47b086922ee166834b05020e7445d89a6936f151c21a49b5818e030c45349b3837226c613c829291a30bfc46846858d0a0f54375866a935f073415f49ad85a60a5a4d5c3b909bd26a614989078a9610d230ac9070c291a1e2b786870869269e065855905610b9608582e4934b0f2427746ef84de09a403646b389be17ae37786b28bcb1b842f245bd8b7a17aa2e5c5cb00b10a3613d81b905aa0a344d1c62b01e126861e484ea933f22cc14a45b78b6e1852309c6e10c252676052898a93370a041a581d712fa23a40fb40f781ee184a4ccc46f087519de33b83e0932f185436985e6918f231c34246d58d5e18421fbc4250aaa10dc1fb86830dea1b524cac16b01d5264e058899188fa26324c7c3b9120526361dc843a931705844c4c03501e1261e05584368cf306cc0fc45ab87c216ac33c4985839a13ba2f4c6ab0bd1260e15f82bb017e0d240758981873a03dc2f2497f85f609ec2da497d8aae075c15740d9866a0e8c1d5837b01b125ee00c801b056525e60eb81f092ef075c0fa497581560a5a347c6f50d1d25ce1b582e892e30c54147496f88d2044a4b6c31b0535191e02c83690b9e1b3c3234143828625ae042806c92d309d4136806c92cf147c1f6424b810a092c036496584f60bcc147418b8dca168a088c147022106260c4805d0315258e27a84de92c31094221495f87aa01dc1e9495d81560a442a5843692b7) (ReplayFast.packedGroup 6 0x1ffc3c282d50f761684199829b034a2cf4237857695271e1422687f30ff22a4c2d0c0ab0b421eea549cb810eca0ce43ff83b915262dfc3dd4b8181c61ff453687fe96ff0a6c47681a508de15d42828b3d0ffd168619985a096fb06e42724b7b856618d40764b7988fa2dde212843516eb11045b9c8a50d212d9624783ec81c71ffc22787fb08a61fe43f98b6501c620025b2c4530ff21ffc3f983b908ae1d0c5b285050aea0ccc3dd8b670f092dc605586d696df137c5b6c90d08652d964008b6508a61fe422787fb0a0a1fcc3ff80e38792155421283b91376137c35686b50d1e182422283d501c6115c3a14b6b837e0a5a5b4c51d07d92d965b2889b0ff12d965b287ee96cf02ac5494b6588ae1d0c2b987f3089e1fec237849716be1d9434685bd16161e125b1c15f086a2d8646380ea96bf1094217888e96bb15d428c88ab0aed2d6e2218a5701d522ae3fb88aa96b305840754b2187922c825abc6250d7d2d56328839c96a700d45a8c1f9132e03ba5a7c1f90c2e184c2f4865101de0e7405f80cb06920af43ea4b1d963a163207bc0f703ed2d3645184ee969712442bb4b498faa157c3f54b4786160be43dd4b1f85f22c7a148c8c305212d160b582d313952a7e54f82f30fa11b1e3f783050d8e0c0c3b38afb0f492d0e12982550b1d19862a18425085213bc2d1866107952d0653382d115592cf61dc898d121a13a2126c24d16792cde053800d01e2178c44a88a50526004c4c3400d8016003459b4b3f934e2c242ed4b3d833e083a4aec895114a257259dc14d01b52a4e16a8a92966f24bc1494a99966e1e6c41d8a9910f52ce6227886c95330ee40528b3915262a64227881910da2c2c4638902952706e45494a9995321f4259cc2d505ae1f4440c8a99889e2a6443684e5121a240a59bcb3710e9295652a82bc966f11f4052879b107621ec4c683b914da1a2416a82d711621f4440c8a9909c92cd6536887a9667075c4be84f11663181c31c4b2f805202840784b2d8a12233a595c42b085a2272170c1ff05c12ca62228447085a1694256c677095a16b2593c0c9018a229a592c8e30cee12ac2d280cd12c12c8e14182850b452c862ab81d7059613bc36086bf0c7a18944be854b08812c561678b14957b0b3c2ab81d709da14a455e82ae93af275c1eb4b1f85e20c2c18787bb0f4623be477829a963b14a427546ab86760a6c0e286aa963716d40d8862f0b6e25da58cc271066a0e9a0f7c0ef01e202fc04982bf053e07340d281ee962f10ec54b83b511c52c5601a855703ae25dc0d382b303ee06cc131899a962709c419783aa9623143c4674b0f886e231c0764ae795ce2c363d7829b038a1b2a585c2d7014a057c4c44af5865e2bd2584c6250c752c1e3d783350ee92c163b083350f3d2c0e439844f10d52c063d6844f0f5d1a161d783b1075a1efc342898695ff18143444afb86762bea57ec2cf05ae1f5a57dc29b038a1c5257cc37707492bde214843695eb0e941d5826f12652bce120823b03e10d7614080c706b92bc6299858c95df069427248ef838a23ba576c6af15d70f040dd84e48d8f0be417f87bc8c4f0a044be42678c4e099a28ac51507c30f843634ae9884e10ca573c77506761eba572c159018e03ba571c03507a92b86198832f0ebd2b7e1d883ad08650b8609a813105c12b764bd870a95b71a3c2224aa187562a841d246798b4a00a433c49b5855e26d41584ad982ce16b22e4c5c901dd2b5e1e584ee95ab00a40dd81f895a7151c2b1856507e619f2568c1f9031e07da567c3bf0a2d17262e481f686bb0d741584acd86ee0aea565c85507d92b2642083ec958f098c0fc4ac58a3e2a22561c41f09ad259e4268966958302fc15e4abf84f628ba55ec3490b1d2aee252858c86cf0d9c1b285ca957300bc0b380f0956f066415d45ab87e616aa55ac019002e03ba559c333067e1d9a558c33d067e1d7a557c65b07890fce21a83f3086d16ae2d5869d090d1196213810308ea1174232413782ae04dc075445d884e117421a418b8156270a0b7c18b01a9017e02f816e955b1e3c1f646f78dee181c2754aab886e10ec2128793089e11f43ca4aa98126029414e833f0eb92a9e3bf89230ce92a960e184e49547244414a4aa186ea25a254fc2f105ea0a6c3da8a9d838a1b1254dc6af14812a660d281b505360cbc3da4a97884e11c421a4a95869214a42c74a9389ca1adc35a86330d160a4c2a5898695230734060c0bf057d010e0d882d512ea18bc3108631146a0894110804300820302547c62f151b22c45204a8b87560e941ba86ee8b93073405f82c2818302ac13d81ff03fa080433b867d0b4a16c4214810101821722544c80d07d92a1e4ba862b13112a162db81f8940b06c45024a838032005c0764a818c2a07e253fc3410aed29f61a0857a8cc7198c36f83cb052613ac53dc6070c5d29e61ac835b0b592936526861094db029423e8a6d133929de1dc8a4f949e0f5253ac6af0cd529ce34488b109c929c60da8a6914df1adc2724a6d8bc622944c64a6b8aaa1b042754a698c3216f45324a678f8a0fb2532c1f903ee06940e6829f057e024c05f80ec94c70734530c2bb057e297e0a580da94bb05ac0af877494b71f7c1f64983839a260a52cc425132a110c52bc68f0bc1295615f825303320782529c0a508fa10d2528c0351011))) (q (ReplayFast.packedGroup 6 0x1e2c16888089777120c4f94bb98162028c3a7496b862e0c2440c476f8ede0fb209ec13d12d50c1640283050ef90e46034806b07212ede18082de976b1e840d88782881f103c0034bb3882610442c6443188620aca5d8c3770745167e2cf86570785045e08b811b08be042211dc23b046e13b25d7c1af0b492eb6290834289d306e42744bab893a147c2bd4ba7846608ac28d8210974b05ec0b8806c969f14642ba48ef82f20eaa125c377074a0e8c5b2824a8fe705fc1d540c181821e120e9c1d3039e229a060c0c1100110c60f480ec81c717f435d40c181821f5447782cf03ae1fcc3f887fb089a113c3fe80e3174a1eea071c7f901c61fbc477803501821f541678b4f08621d943088331144e07d25d2c0c10faa23bc16781d70fe61fc43fd844d0ff22e843ff49c7877610da3f8c55701960f243f884450a960acc447cb3109dd1fc62ab87f481c723bc06087d501c6200c2ce87fd0fe21fe422787f30ff6156440081d707922e743fac9c70d291fc60718ba710051c3e2a584448863038c40187f908f61ffc477870f0fe21fd445286af131a223c4d580a90132109c218850d1747141c0d5889c973b155c06583c909452e4e0fb88e905692d7e04c80a90b452bfe1aa8353059e18f430c81f503ee06ec0d582651336172c59182b291df1fcc477878494eb137c53a83d294131aec452843293ff155c0eb8977079e13ba477c74311de11443fd48ef91de20024ecc3b913b123be22b87fd08aa1fe4071880301821f542ac81d7079211ec47749c78c0e13ba253c4ab094e238a477cb5f09de0b06303868881831e143f987ff100228243f780c10e8611542288457138e1fe43fd8425079215545bf84a3088202fc48c89fe818328243f788010ffe1fcc3c2803501821ff422784530ff61fe41e483b9173a0f5457f8ba2818328243f782c10f761ffc40087f30f0a038c40180c10ff611343fc83b9173a11ec4c6868911622c4427287a3034a23d2060c7f30792155406084ef0d761abc58888ee9413038c4018a09174e1fe2060c1cd01822e4a504c0e3100628243a1845717492c762528b1c94130b043dd87ff0fe60ee4504868d0d6e2e8c5ccc4e50126069414f4a0985821eec3c282d70fe600d42de8a69161609845cc48ef8f460cbc47742c194121fe422982c10ff92ea616980a302be268c4d64ba788a62e962ce87fc85830b043f780e30b3a200a1a3c9ad051e029c36f42c185820d1c4028b2586ee1c461d483a18a7a244a160c347100a0ddc160434794121fe422987fd01c6165c40142c18e222d9416083a30496244a160cb65074228243fc828b01c61fdc388834702f601b422684551686036c16043a194121fe42268455164a0e845b28b9581b60af2592ca090ff21fdc3888b2506ee0e8c3778b65827e0af2592c4530ffa038c5ca8802948705ec0b889ed16c9282621780e310061c3c3f887f514121d0c22884570fe61fec3fe842508f61ffc44786830d121a3c4518605116220041dc8555079226ac27289dd12be13ac277850d0a0e070c0d782411649282652180e310061fdc38882f1163e282418a87ef0f4609c454583a302f627b25d1c0e31006240c21d87fb08f6113c3fe4ba187722d9a521c7850ffe0b545214b9f8b22112415e4a43837225d431788b114861fca497c92f052d2e7604980ab014a1eec51f876497331d945cc87a29737024c14f4b99867623ba5cbc895135906a601a82790aae075c4bb8b7b036e06a44cd49c78ffe11544e34b9383ae1f540e68b930fde038c15d880306ee2e562cb8804972700d41e4855505ae05ac07785e10bce1a3c30284471723131c1eb4b8f96ae111a5c3caf906ee05c45b2c6ef07451716292857a808b16ec2e28044938f0ee43fc465d884a11022d0c3d309d6228c33440e381c61ff45b287430cba1fe42d087ef170e2d3c3c287650ffe1fcc1dc803516ce1eec19f8b8d0aea0a6c3d18505034a09844e34b8d8a422d7619e8574969f1e143ff8a6d0fe519762d087ef16ca1d0c5c380e316ba197417887bb067a2d3c3d14b8785ae1e125a7c7fd089a1fec0b587850fe600d413087ff036a2d3a5c1c3490739197622687f30b421fbc5b2874305a61e144008b830cba2012455c1bf0772139a32ecb6501c61fec22c855507921974294853311562e1c5c5c6b90d59197632e85a10fde038c3fe8b650e8605ac2c7858d0692053c01d848d0ae62e1c29086b70f46194c130839c950f02ac5434b898146262a5c1c5a10fde038c5c14b878ae61ffc2828b85837213825c1c59b0ff92d963f9880116ca11543fc4b658ffe0ee407184510f0a1fec2aa83c9084a2dfc22084a513fe1634294853709d615cc451846f0d062d7a32ec5a10fde0bc418489350eca15d428e8b64878b0f142d7865c89ab09e426a4b658fee15dc2928b6495270ff42bb49c7938e07e22d0cb830b42038c5498b5d08b12e0e549874301c61ff4178833306720cdc3dd87650f46028c3c289eb0fe60b5414b862b13152a4e3ff880108aa1fe43f983b90f0a16843fd84250aaa0f245498b8188822dfe34886950d5e181430384e507aa07a42774a938b421fec3f983c90aaa11543fc842501c612944ff858d0a5214dc27585730d7611bc452888e8b43168422887428b432a4c2d085050f0a0b5444c87ba8b432a4c3f9844d0ff2) (q (ReplayFast.packedGroup 6 0x10445c281b90d621bb42b7859908de203426b845302a231044208a870e99312618e83a2988f057c45d4c45823a0a72621c1b50d5a1adc45186191886203460087df03ae25dc277803507921d3422888449887188c0da826104420c1c14d87c4841701ac1f4820b0346083a4f4c26103620882108c2c713d1082e10582108c970a1406182b28417082c3254c4187ce0fa41f1818302f2212423f876e842301ac1f481a3042130fe0dc8b85116625924abc1b912ae2e1246cc48f11b130f620984110b1a21625efc279058a0a3a53cc13501d518ae42f80ab0ea91366474897888030b1c5ef42b590f206e43e742ad856a151415643298c5603aa118c5510f910136026820b08020ca426c82308cc7153c16881f915aa00bc3318a78986310dc46189b2984f2e8441e4adf95be027c2d144d989b22b2a115c32904560df2118c19d046108ae1158005184e051c1354c2784160ca41764b6984f2269a115c04d04160ca40ce822a809b100402644d98a4a2da2026c04d09b12f7e13c8c2712f92a4e5498574928f00cc4df46fb86be1bea36dc48d0932296a200c329021e251a1fec0ab086904862cb87ea809f013c0bf87df0e1a2e9409087e50aee1b6c3f543fb809208be00f8088809f013c13883aa809f235402741bd837a1b7a027c04f075504a613d8bde809f1f7c3868c310fda04844b483a5028e053c094804f08020fec5ff84d7045e1faa093c5190af1048638687df02420ff424a817f187a25a41388275024e0e9261ec7f307fb1c343ef83fd18621fb261dc4670b1930c65f589a902e225a21fec22f07f92fc60b4802f01dd1b4602c86d0969300d43ed49a987560e9413a8932824f051c027812691cf143c5f848d584ea0eaa36dc59711221fb2172c8a51351048609081a30d7908be2cb87e482430484092c8e70d790486092870d0fbe0484136827505ca1f5411783fd986a1faa117c7b90f42024c23787e7062a143c0df822e824304841d5422f8abe2352092c125012611bc13883fd0faa08bc28285210fd62d2436d822b034a30c43dc82ff11ab277c46a856e8db714843f58505024207ec36d8b130f711b6e237827b05fe15bc3738b190c7e0d2416e422f84e20494117823303361af21fec271024a0ff461d822e87fb0ff428d8a5b0db630ee10586bc987314041734c37891e15da61ac5751756123c619c51914b530c60e286bc985f173c2ef80d4868f0c2c1a34c2d8c6a0ac2615c61316a930a654c877a984303bc31a82b495ff075c2ab803515fe30824ffc2c7037209e42ab81d7056618dc31c86af0b6e181c4ff84e4984f18f435b4c258aae075c4d98c2394f613ba610c1d70aae00d431e861912fa0ad44bb81f7050606ec132825f1335307e34686b7086e227c2724acb8a46146c5654c0d88fa02c421289ce96e312342b94661876219825b1c0a516c52c6e1638b1a81cb15540724b1785922dc226ac2c709a9062e169818a83530b3c0d4443988722c5a021c313008510c61678430936b0b3c4da491d9766247258dc27916352fce1d68bf294870cd452144a78812129a0e9c01b03a522262ab8888964f00645934b338aae2cca006c0b3001912b620484ac88cb15942324a3d859228f25d4c5550d712a1e16a8a868b3f0eb42cf4b8786122ea2595c335170d058e1d88b2a80f7058c03d42e5863e0b9237ac7010de92d961c48b6485c30a1c17049b3858e26ca55cc2d715712f2e1438a38963f0b3c6064b058aa62f2a363cb1f0d8d2a7e17c8a9e946714845194ae195c22c1260ec0b50d850f363d483ec804b00941e6419f833e078251ec279015628f41594c1b934e180631e860096c7120c5b146158c2a0a3a160c42507920ee427782c1086d30661e984c30865305e30c81f0945328a40774c158a3a15d2609c0cb16b117ae2f5856e9823071433d4c0f864e15da606c1d70fe1229e01688a6954b0ef45524c0b90b20fb21b6c36d05da066c1074c0986660a7415f80931805301e19083a4980b11bc4c64c03817e03a24b9c36b12e530061b582ba92e70c844b94bff86722ff624e857897f72fe43dc82cf0f012fe616482d50f052fde052899097eb1a3c22042a5854a13ba5f9c3b7077a2272072c3c9077203942774bc7857e052c15d40e58d761afc4528625120603942514885978e22143a24bf187721aca5f7c3810b1d1756140855703b207fc0d684ef0baa1aea5f6c4450a9b18942a64beb87560e8c1bc8ba497d3109424180a50d0d2f9e1c480da97cb0af459d8590911f189435a42b78aae223c15b4abb89d6111c2948aba97c7155c1e480cb171e13aa359c6b30add2f863b183350f412f7e18a81bf05292f763b983350f592f6e245846c8047053c01d40218042008c15f4b9987720dfc3588b991319261645189848bb308142ec4bd985fe0c0c3cf4973857a05144b94bd7827e036a5eac1650e712f4e19382e897a311bc23e89390ec52f3e40d82cd0fd92f363e582c90fc92f261b583a291230de444849ef894a27ba442c8850e812f1e5e38bc90fad2f1e1698bc6923b01b4499891d07512f2e140835f056d2f263de82c90e892f1e44287b888730ec41d68438978b173c2f788e3020e158c16f4145828a036a5e1c0a7005603c25e0cbc10f0e0b4c39d4bc185a20b543a24bbf977e1e1c1628782977f0b4416387d6977b) (ReplayFast.packedGroup 6 0x29da645c2f10b86037c22688e118ca318c17e80c112e63132640c53712251f163ce87a990fa2e8443245c38a86151416985c30f5231f464487c5089e31b4424c84918a91f162a1854510ba1f146404c89906a113c6304c8190ba0fa44384c7d889a114c62c4c4590ee22042278c7c8f53170c18587a9188a104a637c9ab10e11ea631682f1060e170c1848577187621dc24b877c8b8713046138c810f52167416985430a8a32242e1879710921e422e1c16b05a6151401a89cb0b8631bc43187ab0ee20d0461d4c898a8615143c58831106e20ec05589cf123e255a3d4c2f106160c1c61d88630f521e6a61dc5750aee14dc28c8c3b1465321e41d8c8592021e9a640c2d3089a31746308c55006a06e45c38c63190231bc6278c43190716746284c8187260bc418588e110da15545654c278c5a1e74440887d0aaa21bc2268c2710c931fe4408c7d8aaa21ba63dc59d10c531e63b887ab18ef0d0454985750aee147463ac48f07d931ce4398c718aae1f922fcc5f912ad31be0d88261081931b64308c6b8aaa216a634c87f0aae1faa633c7e10aae21822e1c5450b85314e2ab87e6989b31346294c659022155440b4c638ee615543bc4c619072317e2aa883298bb1e6462dc5550f2531664398c578aaa219a62ac8690aaa21e2626c5571899314e3f4855910d53146622886c989f1eb42aa87b2989b15543f14c458aaa21fa621c34111c131064f58a050efd1af611586bc987b08ac33a4887845619ea030c061110d2fae0308bea935301844d4404d80c20132115c061045504f6030813c948701845214b2b80c22caa5d2c06117492a2e0308a8a95eb018457a4aa180c22a82377c0610ddd0fb603083ec93db01844f6490b80c2242a4f3c06113cd252e030894a92670184499410b80c2042a135c06104d525a6030896881b3018406c420980c20822487c061121d01b6030806c912701844494bb380c208ac0034b81826a191a5a0c06104561c52565c87f0616205a544c06104561b1253bc7d70aae205a4e6c7630aae1de24e4c48f0a3a302a4cac7b7062a220a4b5c92910320c543d246c781821b1c179881890b325ac3bd830b0ecd21562bb8a930aea24f4244876f0a3a1d7a428c2f110362a4c2bb857510a22a2428e85010f4a1b7417d80c090a3285424783810ece0bf4060484d80c21df4115867a90932104517484581560b4c4ca484191860fa2316c54f0c5a1e62417c575101b14843bf474d8a8a02ac3a6854307f91fde2cc879a8c5b18b42a8854f0fe7113443547df8bd203b23d4c7a910f51f164618a2e8c5b153c31647a983720b542a1854501562e84149883b106a18c434589b88f1f20cc42d8ba110d11d3646182928c5b218443c8ba11071185604681070c5a03522e1c15f1399104e59c8874881b151430a81f887d30ee44c343e781962c5a1f1c3c908810e3e0e982b286db0db417441cb867e2382074c33f128901a64b980c080c303a4424838f082610340348061101a20bc42880e91092113c42283c90f1e21342a082710f5206d401a845314ee2102074c413081a01a4030880d0f1e21342a082710f5206d4428882f04b20f9c1f483e30b861d3401a81cb108a113442083b9174213943e286b70d6a16f430c868b03e62fdc0e681d70ede1f7c51f82bf012602fc4c684c901d1072e2e1874d00c2203441788510f1e2c7c3ef81cb10b2165c42a843f0b8601a4030880d0f1e20bc428874d163e1f7c01a89730fee15d41f383e907c60bc419983390f8a1dbc16a827b0d6305844e645c390a22ecc42c854f105e1e3c4268455108211443f9406b884a2e02030c3930f1e01ac42a80610f8a1ac42e188488fe7211437dc3b9084a12a41e48b808d6320bc426845308ae21045d0874c8b872ecc2cd885884ef02fc223406b9766166442c406180d201ac030840d082615045ae82768b2b06c414b4527864e0a7201bc0370b8616b2208c26112f10e460eb82ac871b0a0437d4215864215d2105c0b7147d078e199895283971044209859480d321343c7820b0a0a01ac03483e907c61ac43d485270a7e20bc5d988590396078c10a839106660e3415d8401834207821c8c06b00d20a6c14e81c703320aec15f838d01e60eac3a680db02a200d42268c091082178c35789aa842b0c9c2bb8c4505d9078e428854f036a0f9c1f483e30f8a2e1435686b70c6618640f180c1042a0dac4068261168207e42cd803510920e3e22b874c842b0f9c03482e705de0cb408941e38ac225fc13d85c105aa1d3422a84511082109442241cb90a21ea43ef838f03961fdc14081e30f8a0b1c17d895683c71ea44e48261101a0ccc1d141cb80d6078c3ef882f10a21ea403481cb13922b2c130880c8397155c3d481b50f8a072c5c282c704f21fcc4ab82f1042a310a1c7c7df17662144035806906920e3c1c88acb0f8a10045c24acb866615dc176811d11b927263ef87a913922034165872a93931f7c3d483e700d20ccc1d583a30e560b3c3a6817902262ecc17683908fe70b1c4e446b18f1e0f9c2908acb0d6214143f949bb83720b1c0fa491b8792246c4d547f3987a310461e83e707d20f8c138882f0b2e21243f98457089e114c3b7874d108a210405289ba98970b1c50146b187ce2b2c2828c3d05e2165c424882f0d621f141978c418b322032358c55b081a)))) (q (q (ReplayFast.packedGroup 6 0x280e35c8a03177e166c3de80b5129a32b2501ca030b361e1a501c59b195a1ae42cd84510fae280c07487bc94072024408880f102e33cc5014c3d987a1dfa274c5750aee14142378b6d09d133d663b87ae99e7075c1e48cbb0d2a181c2c184f094070f245018b09197533c62bb8a930aea123c28c8aac99df06d42724ced855e0ac406781d299d71ec41dc87a699d30d5c1a887d495b702fc56d4ce78abe336a672c8871009338e26183d299c3258422383c91061336e13d8cda99bb0af415d80bf039a2e3e4d283c9171d32ce3d9822b13e12de6193829a937310b40458444930b02c45bc460b85ee0bcc3b041dd8b46182c0ee46b999661ae443b888108a21154437883d10ca10941e48ce1110611ec66e809301e626e415f89850d0533863ce883d08aa2194228886f084a03a43be847d10fa337c0d281b511e61eda66ec29f034a337c43e46b98d721e1c409881708a211544088809101e12a421283c90882333c40a46b98b3632c4659859b19ba1144433845510ba1094439883507921e5419e87af10e20ee40da8b7f09ca110435685810d71337e1dc8b6d09c9337614d829d01e61b2c0cc82be99b30c9c14e829b01e62952659ccb30f7a206c3c38813102e114422a88111012203c2548425079211043488cb7102932ce65987cb10ee32c422a885d08a2219c212879505a23364060856104f621c40dc8cdb942e259266cc795106a1144433845510ba10941688ccd19aa1dd466bc0b1125e21c266ac32d19a715d42bb8a9319a3146463a4ccd85e20c1c48087ae996733346594ccf87722dfa666c59b0f3a2204228845510de20f44328425079221f465b83b90d2219ac1e984c70881325e28c8c96942722544528a1281a7177c069444b8ac209ec2e04025804a112a665c4ab088d332624e8c0a998f1de4662c3c90ed5330e00c801d088d27a618389e8998311f405889f2997f1ff465ec22b0d9532ee254865c9973006400e84a30e4132de1dc86af16f924a649487d1061e1e7a49ac9350f760bd43cf460387721abc452860313192d1e5a386c70fa132d62cb883a925f06e41dc892e9967166c3e94cb18b3221d2657cbb30f5d32b62cb881899572a243da4ca984561a8a653c309052d329641e85511065328e40882d70f2508c60cf82310fa5323e647859099432a4c1f64c9f8976164a647c4bb00d915160c0817500d9067e2a28c8f08a2067c6488c4d0e230ddc01082bd12260aec06b825500da06043884c8f833e32646478a771923324464445539106154c3f54c9d90ee15444334c9b896e1632647c7410aae1d5a645c32b0ae9320e36a8a4098db1e0c2ac879298b314741f6488d923e137a2a2c545089e15140cf845719311516647819f18b2256462c854508a222322a2cc59033e11445e08c8b0eaa283c2a28749077211343a74c5998ca3164641819f19323174168845518da318462a81b9077215141788307187532663a885550ead25662288744911b067c44645458a8a2562446c9510ea5150e2a1888c992f123c60549d393a6154c2a887e2991f323c0cf844f08ae32563ad85510ea1324e2ce8882991f323c648c45118fd27262bb8a930aea1df44e487b6991f067c3ad8745191b166c3a94c8b85e20c2418382f30e721cf43a1822b0aee2a4c2ba848f0a3a103a63fcc7f0a9e15444354c898eb6153c3ab4bfd8a4a2ff263ec86d05fe1fea628c86305fe1fe2622c80f0616218a5fcc80f05e61fe257cc48f093a296a562c2df151704c430a49e38b3a21ca4e6c59d0fc9214624c83ec90930e0416147c5891a302a3a6c53307d91cde28c8ac48d63279c2c8858f097618b629a806c8b871e6c206c2b91075092e3e2883c833f18b42e1819f188a092c227881310e6155c53b87e48497092c16a8c5c849718b40cf8c4518b2170c6328c4d04960bc463e8c6d1912150c2a28848857321ec5d0886284970ddc57c84d30b21067e2e1819f05aa317439b878714ee2fe20cfc24b033e170c206844d0d621d3453b8c690572319a3a6c8190572203a358c62d11060ae4432440d98ba31343168c7f049631442e18c65033e1d342a280350d62318c2068335189e16d431788b116223152206c3770746096420681b1189e2844595474d90a220ec41882b9815611ec4f1424b8e6e0ae412582d517f229dc62e424b85721cdc0cf84c101be092c3a68459067229dc63389cd015611f44f14a7786ee2e7a125c24b0572067c2268c5d006a1ac449b8c628d631514358424b85721cdc0cf885114ee20e441885570156278c3ed847d04960ce43b54a7790a2130406f845890a3113463042b9833e170c06f854517821e1c632844d101e202405582b88e6f18b40cf88810aaa21bc226883d0c5a219405585450f3a0b5415cc03513c613244e5419f8b8618b44288737151618b42e1873705e2067c1258c6905fe0304128c3710b1e14f41d1424b86ee244c2c8824b08920ae20cfc2f114ee1b1c1c086dd0576163c128819e95170bc46328c5105fe0c540608c4f06e209c41d1473785e21cdc40d88831102265418b85570efa1fb4521ca431515214617885c30c5a15d4549857710a2322c16a8c8d17f20ddc4898a1509fa2ab2646c62d0f39322e31685c310a2322c178874c984f26ac48683e88e9b15dc2378575184e30ec29b89eb12261d34633485190a2) (q (ReplayFast.packedGroup 6 0x136428282810aea0c9c0604adb8bba343c39f8b8d0e7a1d24072875507722b6c3a08b9b0ead346e1938cf18aea15dc549851909120fb25cdc261036a29344bc4adb8eaa1d2439f8adb0eae113c6788751017e2e6a53ec49714f934661dc80d090ab0bc4184830710a9345e28e876f89121dba68ac7391a27125c4a04d0f9a1e16646858759081b1e6c217840c9a2300d44ba8a870c5e0e6c5424d0f8bba166459c8d0b0eb21e6c07287d11076104c3f58cf7963e21fa209c87b077200d4260887f15321dec2098a2d07921ed41ea826114d219ca663cb1f0fcd32ce659877899471de43b58777198e328c01a83b907aa02fc4d78668994710943bc876b198e333c2224adb88ae0af43ab80bf19e12b660ab8ad894cb17943098a6494a329443cf4aa9806a07da544c0130dbd29be02081c10056005453740e599ee03943fbc2d3151103962ee839319ee0b5c16687830fee113c5548ca30f1610943cc8797079203944c781cd0d062b6c15f4d0d96f203023fbccf705ae1fda682c4930ae533de2ee8cf71a0a342e22b85dc99ef0e4c22b844f0e922f0439d87570eaa1d4439f8cf1017e33da684c7e905961e62682c71f0e8126be45189af09dd340621283e299ef0af45cdc2bf04a607340f082c103322e6a678c44f0e921d443aa83c919db333c2514b578792128c5ab84f08f0b1e1466bc3250eb904262318429021132c60b385ca8bbb15f41c9842f0b3617746584cad85360aec646c1990d9531be1be88fc945b0cec5164c2f803230ba61ec77719ae1ec261ac0a91a112a2616b878094a333dc3b0485995121dea2eec04d191a17742cd8859186a294416b8794986b0d241ab83510fca26d60608327136929463ca80a502be0454528830d04c20e7432885e51a0929463d7833d12a526d636382e690b3166c42c85dc92d700d441a48598eea0cfc14d819d0d9516ae2d589b68fdf33c43ae46f3986a1d8a363c29b0042222a35ec7a10d7a1d8a022cc3d0eb90026004804489cf0eb427388248c2b098437f45dd83be166c3e544f9867e334a262c32717a615d42bb8a9308d230e41f641df99da077c656881284e71b1c42c41df99da09cc0ef4363847e13b20efcced0f0e33b40ef804d10262f04407874501561c4c40584f90ece13143f7827b06be0d841b182930c6217a43458a3b0b5a177439b8615099226244044615815631bc4f980d514a203b227cc0ab08fa0b942f1898b101113166768d0083bf01346768bc103be09ce3c381b91029077e676880f009a1d1440980ab100e202c39b89750c5218c431f86f30bd21a2c54b827308de132423e84c501d61d9c4a087ef0ac209ec4ad82df0b1213e4098808d03bd09ce02687450e6e204c3c389750c621a2c055843b13e620241dd84350a8e152c54b85e90c5218fc45c8807101628ec4ce8a87006a1d9c0ac80ed136a09cc30a82df0fdd1cde1788577120215d43d2896b0e6d174e2f685ca84e70cb42ba88150a0a255a104c20904e6174a684c02901e132360268c8c9a0f181c2f34ced99da2bda67fc32d19fd34164c488349a071e540d88a87106923ee169826103620e7447d89ac820f109c214810699db01342cd8cd093f715dc54989fa99a31d4c243c8710f2a2e8441a445f87e6117c2434bfd99ea1dd20deca2f037a25d21e6c40f125a043c5d58b4f079927ee500849e881f2ff411589fb125a043c2074c31877e10ea5f6c57719a215d2172c89505c92bde2cd885c9407166c43a488784fe31ba35cc3b1075a207c4c38746809b280c43b881b009a324a162c8870f6d013635c8a030fda206c43b804d0fa60b14524c45510c90b163ce82c5067e0cf4193877d0f6e20140b286cf11010b1643e857708a211bc480886f107a1edc2128291836a337a026c45514061ae443b8bed0099027e04f829115ed03464888bde809b206c3f6827910ca0b14228886f181a1df42b380d106aa0d2c402804d0f3a21944378425107a1fb4162827910ae20ac1308b410c621a2c43e8c3107722bdc52440d18f3a1fb413c8865058a21bc606877d10ae20ac0688c770f6d034621282c504f209845a08629112e22e4347865101a20e74264816d139e02cc6764bed9406206c2fec56706120c1c17985fd0ef929260dc8cb70c2207e40f8803303a5136626c897c809b01343db45fd8f6e2014026c04d0cf50a961e485fd17da1aec15245f1969e2a4c63a41df820e17c4524418f831e077a637c09f18dd2bde04f8af696830c1c2da411385ce044c17643e187e20f824b5c48f06261d9a363c96b16821b1a680c32d0aee15d424787368227051c0894c3181660f046184cff8aee2a4c2ba848f0a322b2267cccf919fb24043cf4cfb92021ec267cc33f06821e7a67bc22b11f933ce5d585770aea123c28c8a6699af08ac34b4c35986a15da637c429139d145e0eb838c87c30f8428b4a0388aa280a428c48d10a12cce0eb89a49407280c35c8cf30fca1e54409885d0eea11444338835084a335c3e582cb06ae166443a88731642075c1e48581166613c414086bb0ffa1abc19385750a0a31ba66bc8350f2a1f94165885d0612335a679c6b90b361f5c3c3880f08a2204440488170feb075c1e487f519752efe05888ac9407115435c8a03102632c441a845110ce1f943ca82cb06ae21cc59083c90b022ccc13c80e90f95) (ReplayFast.packedGroup 6 0x18440518895052d09de2cd857f01ca09dc465883084ef103c285857f01ca0e642cd835b069215ec13b838d079a00d40ef8513014617240dc8a05065633ea0efc85f0372077a13bc40f0b3615fc285857b01ca0e5c1cc858506b60d5c4f581df1286161c01a85c9014609dc3b1458788a61e5213bc0350b0e280c2e480a30eee1db413b87788b93268c14b4587806a21a43b986ff01462e5c30841df8afa0e4c3c881df006a344c5c387708af70d5c3dc87810f9a1f0c38387c904ee1f3a285c357136a0c9c538440f86ae0d24178850b01be15f411880e5081e15ec1e6830905e226622bdc0df081e0bc467e440f860e0c343dc87c7081e1d82285c357136a29c2207c40f0a150e363ca838d0efd144e22987748a17126c196892d0af60b9c0a28c39049a0b0a1adc2cd136a1fda1acc5130a1619f213bc35906b60d241e4803505ae09dc2f0860f0cd20f541eb83b7083a09940b385c8883b16ec33f841c84ef0d241e4868f1146244427581cd0b0e09dc1614c3f906a219c3f28b1f10e52ad627a84ea8e1f032c45c868f0e1d0b361c982cd1305280e55a8a57198516662cc8a0308a630fa387c70f134d32462cd8794868f067c1a386df142d30fe61f854f0b3221fa643c44f18fd30fe0728c3e8b5309ec06040d38b52034a53ec52114f930ce28f8c32990b1354371c6e3189530fe2cc8862809b114422b823100991806300897c985b15dc24c848d171f2d3c1f64b21987e30b45c7874f0e761d5c3a084530ea60d5c22687510e9212a45904c2d985a30fe5c78c3f188f11544304c3f8afa0e4c2a78457009930b65c7874f089a29840d086c29837007400d84ee971f03942be8c90843726ac10d84e496c3143426f408d826202346174b57859a30b447c49b586920d444da4b4787721d2257fc32d06561d7a56fc2cf15fd29be0508a6e816702cc56f4b41833e339a004c017001126160cf89849237155448d42a58aaa0a92599c559183529be1de8a6e91f70c1c47d4b17833e336a1a3c2d3068d0f8620283e0961315545ab43cd865a0f32004c07100112bbe2aa8ce095b715545c74acf85a230fa36bc19f0dad103e196840e813f09fc04f4aab85a22d02526c94319fd292e2a88cba947b156459943e78ab20f9a4edc2f7188d0b062aa82c0935f067c51e49a5833e2c5a4c1cafd0f0526062aa8d00922315544d2412586620492369c19f0da524361c98b4681fb03f417448f982be029407545ab8a8e16aa446c9a716122e7242ac0ab0fc6263c3468633031625d406081bf0f421cae2908c8a8de7344c3b946c982be02945b0898e89ff13fc26d4663884a0ee42ee85c501261ab4577829e8c1714144d545dd884a263c34185c587921a3c4ed89ae8af324344d5446582ae32c20f2c279145d03960f285dd1a1e03943cb84650af21e0405585c50c621a2c3c5898f089e1e4a2e2c855031625d4060838d188115e60f285dd1a1e24ec3ae84650f161e5c072844f0f260ee40af80a515561a342de80eb017e032c3c182bf0f320734160446583ca342c39d438d8656322c1c6851d0aee122455641e588ca343c0f2872b0b8a03042bc876b0c161e9c1a08c848c17177442a80e5106e06e44ba86290c7e15841a8827b05ba0b7c38b882d015623ec0fe815702ce173c2f7810719b515e62ee8d0f03ca2154072872b08ca20dc0dc89750c5218fc2e280c10ac20d4413d82dd05be18bc4588717105a02ac2b3815f01fe15e447c825f04ca16c436481b9187e139427b8ace8b8b11942ee8d0f0e56159c689876b02be15e4643832b0f4d15e623285dd01ca343c39581e5106e06e442a89750c5e16dc314868f0156098447d85850b060d640dc8717103a20b405580e510722b540fc81f10cc600bc0e88425164e110a232c5dd1a1e079442a872b015603945d0803508ca030413d89c502be1ddc24b8a7f0e5603942ee8d0f03ca21546208d1088cb344c6788777065631045c341e58e56177468780e503ca1f0468d80c106a2119417882f5190911962178d1b018220dc2328adb01be04544a94465867e0cf43b587a702be029413081b5073a193432888b90c2611943ed828112fa20e2232c98303e107962ee8d0f01ca07943e685790182119430582f119e511962ee857901820d442b087c30f7e159c2e28cf90f3e1d8423289008b8b00d40728261036a320c37f4465877200d41c98115014a2c2c1a185e10bc6179c109863f114a1abc302843708ca137c1ec854b07c213dc16e45798772344c3b080a51616178c45286af111a10ea0f2cd1b0182079417b82f1127a17120f2cd1b01820d442bc86f3077207944c0893d12222666480875e93030cfc558891197361de22bcc5790de733c419f833d0eee1ec40af8b0b04c226022bcc03501be0ee448885790de60a6c2278a61034a073452681f48af30ee40528b0b1496178c29088a5133215e2488c33f067a292c3b189110ebd292e1dc80a51616178c45286af131e13942278a4a95b724f43b545c585e21c6c1c685771a2e15d21c6c4930b8907961ab815f161617842f185e511721abc328838d148207941ce4a71869233a45e982e70aee15d454984690a02296a488c3b9006a0984538472b8bba115c39587490bba343c072842f0eaa283c1dc891110aa0a5c4b28bb91a2a0302395cd0b15b5136613081b50e56))) (q (q (ReplayFast.packedGroup 6 0x178c2f385f50b6e2b4445b48d9800613141a587eb10da0d245cf474d896e2362262c4c50e99236e23e8118898b000c1a48b9f09891d361a48003142210bc26280c114f216442c784b70a662c843a68093014a236c2c785330a6a1dec19282e70542068c54e820e96431f443e587c114ce2a4c19687610f021fee53687cc8e9b163c29985290b2212dc3a6816b0ff6236e1938ca08ff720ec634887f0f3626240eb88db0bc1131643687c9098a1fea53cc7eb0f720c9c2c8858f0aee2a4c25b853315f2127a3a6c875064e16442c78a93096e1d32508c94910da1f2468d87fa841b07341604003832a000c1068a058fa610bc1254003841a000c494c59d03bf10bc0ef87948c9304bc32341df83be20d230fc2d3036227a430f897487671e644c48838800724a41a48399076602ac169819f041a16442528a71084a2d6c05f86490692083449483b3061629c41698591094a067c0558399084a2d6c06280df085e004c09c8a5712920a8c0ca8a050c5a1a643488633114a25d4517818b000610da502c349041a24a41d98a7105a61644252819f01560e642128b5b017e04e452b84b5032a28442af8a0494230a8c1a480c10c8e21240378a11168601b2324c34d125603021d7c4090c59004e0cf83af16ea1ae2001c27d06d2004c001864894af10fc65c8a57150504e609c8b94825f04bc53c4ae3931e2dcc4c04a71929211ae2178af6876708341a4804b929216443e484a50f9e15540258761014a120c5bb83c90f81012e4a487c9022a1f044c086910d2a1abc302804b0a0a26ac3e6404b8b1e1f3c4a487c907921c242358a1b0a66299c3b0804b092a1084201878107662b8a494c20d0726037c442834912520be41a587b9139a09ec5384929841a159c1a480c11252083459089cd0726037c44283490b3a0e642c787cb0a522e5e43981e50c6217a431488a30156067c07582ab09d924a6178830b18de24a25cac12f026a2d6a538c591094a1ee453887e9145e18a434789810fb51b1e42186c6970302ac0f2832981960ca2590c20d16420d2411f83530f7229c43f480ab0fb60b043f34b21869225246268591094a0e64106839301be22140ca8b210f721f74385870d14e202ac235842516b601bc5c04b21869225242c78c4d0a521644252820d0726037c442842f15ee109406585db16b61a5405586070f9e22243c04af78f921e3c3c948c7918e27ca574cccf0fcd2b0658881b5182e1ada544c7930f1631743cc86630f2d18b6203865d108511ae2c8858f096a18b2106c20d032a03041a5846b0fda167443b8721990e113c43e883d1102198c437446b841a03041a5834f069a0d2406f859d0b2211ac15e8b9f167511ae2c884a50b1e1f743f2870d0e1629c450d84b50a6a14cc3c187db0fd201b452d80350792260403783ef0d2a1074191c60507ad08361a48195041a20f43ce83230efa02942418b0b0bc6229421d83b910f90c8e192872105cd08361a4820d05d20c8c2c8846b0b1d140e289876a88d7052428182ee85d30ba42c8814988d60522106c349064a2a241a482e7041a0df426d4721834619ea363c8210e42238a2cdcb1f0ce105162cd82e705d20a8c52886c71292051415e4a89864a2a062c782e70a07068c4f0424d8a06093248aca1119ae0b9c48a82ba94fb02fc2c884a512c129c64a487e28d8f1b1c3f64a51995a1f9250cc7af12921eb2501ca8912e91e8e3b287bb14fa25d43d181bf0ffd0a1e14381ff12b527c64f884e51746137a486c3111405216649488591219281613d8a1894070c243e849f188e62ba24e9c0b1194d26d64948213121a1f441888a5085630abc15881db03b2266a208c1b5082126b656088f8934701d447d825d007124b6428857691cb06744f848cb89b21eba129c1b91359019e530806704a62e52420c0cb0dad19fe0da84e28b370c94191875e8b3300d413b458580622c9a280c4251082062a207c86710e21f9463b89a70f5e18dc0df889517bd0e3628082ec83bf21c442e8ba10f9506560ca844d03be166c42e80e50a9e21ca13bc2f50a15077e227819584ee1664590857d03be03041c6823101ca06542078830832b15f41c6823101ca06543c88c910982161a0cac38d0fee00d40ca859b0f9621c40dc8235170e09845fe41958afa0e3411880e50fee15840ef8453032908d60dc8a810afd065601a83930f8e217c42d883f103e2fe413d81b90afe18a4318862f0c7e17a42db82dd03f207d411a8265073606545e18b2701dd15fe0dc89648af733e43b0438d871a15ec207c453081d15ee1c6857b19220b5c01a81cb14ba166c438877505ee142c5c687ae8af7114c1c645138ee61d8c58f8778871b15f4289838d0b363274072885c8a2715f465280e510610e362be8c8701ca1e4442f82d7006a2e343d582f50a16057c1c6450b84c230ac37f438d92761dc20efc1df08a60e34207c59b10690e360ef838d08a610bc5268a5d0fee166c3ca87cb10e21dd4666803503720f3605185c8871b077c1adc32718590d5e2bb851910a1077e2be8357046203943c887c703be20c21abc0df0afa0d5c4e980e51a362bda1abc32706a30a6c01088e514c109de2cc8b2106a2030413b850b06ae1f040cf80e5089a20c21abc2770a160d6c2cd857f072a0e5c22680e50f8e217c3c8885d037200d468981f90ee2) (ReplayFast.packedGroup 6 0xd0440287b7069a062c13d86310c5e17a43458621130e0fcc1cc8397138a2cdc0758009018a088c11281ff0b090f462bb8a9308de123c4e78c0b04f630e440243c5867e24e45498c9686ab01dc21281950006004c1aa888286d3248453043558aea15cc19f832d08de1f4c40280ab06a709ec4e7424b82be029408c4077802606542178077037b092c3e9404381560654009882b10ae1cd40d880430c3e25d45c3823d0c6200bc2f4864880ef004c0ca8077021f0b5c3ce40778692043c15d81a109fe004c0ca8003110610bc1a481bd00ee2014126810f107a0d3443b816b0546215c2ba8573067e11bc3be80a500e21a344c8887c849b0bc417a82f7139101c605285bd00e203c20dec013032a113c4374071814a057c2de85fb11f2046408d80710119043e0ca80130fda0d2c402886f0006220c1a4842f089e01dc3e985fd032a004c3f6842f0692000c441834b100a21bc22780770fa609e4055887702d60d541a98393179e07945a286310c5e16e4458810f0a0a148441e87b7115621f2087c80510ae1cd42ba8573065a11bc3be89cf0232046c08480710ba501de5e9832713f6043c54985751872302a009c349085e037c262819f05a602ac60b858f0b2214a42528077087e109452b8b95002609340b58a59018a06f415580c105e60d340c5827b0c5218c431789cf166e2714347868b0c4211bc23c8471088218b448185770ae60f3c282822506d200bc40643698b622c9c4718ad30bb106f603b84c505a60d2460b8591094a067c055824d14b20314065816b01be10bc2128013172a295c2c787dd06d20bc40de80c1069a062c13d86290c6218bc4e78b37138a3034347868b0c4211bc23c87630882240c2b98341079e141411287a086d315dc50a8a78837b01dc26282d3032a0d2460b8591094a067c055824d14b20314065816b0b1e0da402881bd09fa0f143b18cc10d1a2ff4319832b176a25d20dec2d30b2212940cf80ab14b2032c0b584c101be10bc212801314ae15d42b98c8b065a11bc50a849f0f42284c4f98b7707de178c353868d01e2133431983d1037a1a0420d436985b21f7406f842f069216442528425002602ac0cf8b9514ae0da427e83c50ec6045c3d0832b17f90f1657c894086d30b643ee857519160cb43d081170ec509361cc824c8557164459d892a849b037c21784c500ee0d2460b8591094a109400982d30156067c5ca8a57087e2d6c05f80c5049a24ac06082f3069a062c13d86290c6218bc4e78b37138a1a3c345862108de1104316890307e615dc2b983cf0a0a089415585210f5d0aae2c784fd14361e9c29283ec844b0bcc145839304260d0c08a80090556088c11281ff037e0f12155c07504c200e2126c077098a0b4c0558425033e0d2460b8591094a2d6c065858f17661f9208bc0ab06d2191c3228643007e06f42f686310b72045a03bc399098a0934060818b0c5e188431886a90bd209ec1a7834d05e60aac1518349182e164425282d30dc22d14422807708de11f423c85770ae6141429086f30f5a210c004879313d6098411246f38692163c27e84b707da1bcc5194077910e13342028077185d1bce145839304261ccc1a146e185161b8453888668a4b124c29285728dc32524060818b0c6217a405582d301e225ac3ca424d8556305c26280ab05a60d245fe82f1065a30ac12688670ee611f450985e3108a02fc161424d8692131460b82ab0de6164425d84b717fa0cac19682f10b1e02ac169853307da147c2b9846f1426178c42280bf109209344b786e08de70d2460b84c50de630ac5fe832b05e2340c50c474d837e21c2155c349182e0aac1788bfc855713141a480ab05a60aac060834b03161f8c31889490bd22d0c0b587db13121e0a155c4c5182e0d242c8858f01560b4c37982ab0fc6252425b87e514f20cb43b1847d1426178c3ed898b0f051bce0af816b0de62974433874d065a282a379c9490de50aae26282d306aa0d4c60b8349185602ac13c89c5033e079431488b912f618c4354868b0b720b641a48591094a163c29982ab1086219c5cb832d0ee611f452988db099a31bc0844b97952615dc50a83ec85570d242c781e50c6217a405580eb055609e44e2819f0c5222e44bd86a90d1616e445182d9094a14a425b8a0b065a2e5c62e847d14a6236c2668109080a31be03b85d298bb067c276877894172a4c2ba8a0b07d92ece50d8bb29857163c2998bd0982f000c20684c581be13141668349173e2f925a1c7fd06961f922ebc1d10bad1cce28f849d0ae50b0e46c82c2898b13145a1873297fb163c2bb8a1517f32a4c2ba84fd07d927ee19389fa976714cc5d18a5a96eb2c2c3ed4a79952629e25a1c349087e2dd246ccb4308011cce00187d1098a10fc3998003085e037c3cd84590827104c41d473380061fac001834b1006032c39983490b2212942ed86990b7a23e43bd832517662a02262c34911b213145bac42f01be2dd25e8ca1b07da2e8e28f8d0496eb163c2c88459099e284629b8572898b23642628a11069225243e585910b1e12dc2998a670a3e15cc3e08781093a1fec3b04b21884e10d2508c34906960d345084a798aea13f452d4a11973e252438687e50fba1f64385816b0f06163c2c88bd10fb614d429984b7097600d452d806d152601bc19f833d0ec61e84052899d04c2)) (q (ReplayFast.packedGroup 6 0xe7419289750316069406083811882163c29b82088097130400187610e121f0c38387c10f021f243e7804b006a10941e48555070e279c449806f08420d54070839d01ee193432881d50d1e19b422280c9026d03861e48035098206540ab8395114a03840ea81f70c1e185c3478609032103862aa83c9084a04dc2d886690d4a1a3c4c08445095e038422e43958c2219ac0fb81d5026d0d563c080df04b209841fd879e856303041c0859113de0b0a141c789006a1a1209bc3d507ae0ed420e40438026000c02189cd0b3a20d43e58c7310e6208c4238725015609e44d281e5018e030c31486311172182434581170da627140ec81db02ce1bac1dd81368087000c0ca84c1089e3134021815702ce0a0c3dc87d90e161f743b187db0fd21f8c055842507920ac431486310d1e1a2c4c0890307e6117425783bb0d421a7c36f866f0aba1702158c0ab0e1a062c0608077094a19743488285914a263c3f3428389820a0c0558279134a07941f3801901ce18a43188843104220cc43588b90c121a2c15886d30776076c09bc43b090210741ec4043889e31342608003032a0a143dc87d90e161d8c3ed87e90fc602ac021839d0c9a193c328868f112a22944ae85e5130228bc22e8a03026e1a84257404381561f7438584c1032a010c192c6290c620c9434785e9026e2602021c70d0316030403b80430f050c9605586290c621a3c45185e90d162604078845d006212bc11d86e4850b0a0c055827903ca2e04314863110862084419886b117217a45e180f100620ac2141c7c10f9e08f63e48b1f0f01088e0f281ef84f218a44e288b9022f00c401582b08027000c009877b044628b43da811704c2104c43a816b073a19442f2861303de00d441d4223822e004c0548223100621d40b5883b006a1fac140882910a61cc4001887f18d2075c4be8c2111d618e431d80c70186099412f85b70bd2172c43d8977186a06ac2d142238026045c054887502d6000c41d80350ef61fac43f81d701ee098465540f781ee0e7208bc0130f3502a63cd87eb167233dc41d40138446004c054824b0152113c3b98c63194502a6054859d10e220d401a811715cd03f61c08b9e8153008422780a901fa030209cc6b709c503f6001813901be03f411e826105060e7432786510d5e299401a8b11106d0a0e13084250abe0a0c630881d105a1c5c41c883716222b0435686b703a207542e0861915b20a2433c4283806a29a4339868d0d321adc0c888790772143c33f419182a210942aa83c9130211141eb84a501c210544f9846f09ad04e6419803501be21a407e87ad022f09845888a690d6d03f619d829b14c20714033c06703c102a61c08325022d004e1118191087e140c0c882230026167421f8c3e80270644111839300261c343ed804300ee1c342c685910a6614d409c40438fd20f2421f8c4d094a2ba432e40138006010c065800300261c6441c83910c76189407e4013864a032c0018b1f006a32cc3978827109e084c1308a810706252c449806f0026129459f85db050a1a6432985bd0c7a0e7407682ad02ae02a40e9419183221dcc227824b8b3a1dd20c8c2230496000c1aa80c10abe16743f28823108e1c9441a8281006a31cc43981d7050625f4132825f073618dc31c863b184219042db85e905ba25dc61a819113350d562ce87e51046211c3928727106a31cc439828304c232ba141c1d7006a000c0fb8b930c1e184430980c31172228c452865112fa22241ce854b0506059c0708435086e0fcc23983bb133614b444e424b8496088a195c97d1662291a150ca2907a9092e001844f10661f8c435803503ae092c2af828111d625f412c82610c6e18e43d686410d5e16dc19d82dd12ee07ec0d2822d0c1621a2125c0c119521eb41308ac110d1088e111875c844b0e0415d40438182157c0214223844a088c21f8a88847b1ecc3d387b1189e198a112c2250445010e2128042844b000c3c1859d0f2a08943c587850f320a0444642258f06032c001878b0f322e7434c86910ca616f431e88a50d5e269c156828505020a0c0ed80c1044a2a041098044844b1e2c381878d0e021e2421280030706252c449806f0842004c2c5822502ae119437a8b5f138d08961ce80eb04b2024c2a082a10a0a06942708796844716740a3c793089e1e5209cc38b1126051c0048bdb14b5045e36e88a9150103f62ed84a500ef16441c1894b1126004e2d3848b0025010e1408b328027163429983ed001312545614003872a0654009810f001204540ca80030026220c1c98223044a03f402182d91759010e07e8195002601dc00482250fa60294212843f046204e411185050006220c402832b0f6e0e5c3ce807702be2e040ca80131056215c39a861f008608f423a8887022d03f60098195044a1f4c00480a500ee10940018883069215dc23783fd139e1a3413d85fb100a03f412542258012065403b80030026220c1a48225064e20141a587ed057a02fc41e86c910f908960048115085e037c4a94223801202940af819500ee000c0098883069215d42b9846f04461f4c5c08a130fda178c4d64223801202940ca80770026000c4418349064e20141a587ed057a02fc46388f880130654009810f002606543be83550a0a01dc212843f0006220c41588570e6a0d241e287d3046202ac09c83d1065a) (ReplayFast.packedGroup 6 0x59c0be859d166a1e6a0bec0a51046211c39288750fca21c43ca848307722b7c346843a82cf20d40a5c59d1075051e439810d8b3a21fa073c19f014a057c00180e708fa284c32786bb0bc60e7447c80f1178600c408687dd0fce01c64c8823b00e21a32086c0a508fa284c31b81e504f21b4c31889cf03b2076c34583b113362fdc42540e7833e208c42382230fc900360a38425087e04340068009014a037c07381070182052c3c588370f822b3c48f8352829702940a58b0b0bc62254452818b131e1f320a5c7810a021e5a073c10d085e039c3cd883b05721f42073c00d028e10940868009014a057c5b18157017e1a3431985bd076615540a58b0b01ce1f020abc0a51775052e21287810f36120c50983530d220ac20a3c10d085e113c57b410d801a113c0048115085e037c03b8be717c901de15e82bf070e008e0f08199122d003600680090726008c03b815f000604340a387b90fb621543f341478006032c1f387c10d921f32086cc4d014a1f8c42188210f9220cc43581ef177d01de1c98023189a13040528d1b018201dc08687830fb62c2c14285e2821b000c14080cb16ad01de03b8146801b002426080a5089e02a4241800d021a10944f98b630d1a032c2de8b74821b029400187e310d620cc58585e10bc622e4452890712f901de00187e310d620cc1408b0b0c6a25f2006c783001a051a012c2090ae5008e4a484b30b1a095c009838b02960092009cba309662bc44a483ed091211b41718576801b10940658b628013002416b800d0f361fdc27c875c801b002416b895500120b3416b87f7089e2a22004c0770012003400980230eea297400182a301561d7447d875f1202148457f85730eca11bc0c5827b1426273c31485e30a8e109c212863f158a2112011c009001a05cc00980770ace03040868c7701be10bc0c586310d161ae4314868f033e0ebc65c88970ca217a431f827b0156000c011816b108a2d1454b839d00ea055c21280c501920fcc5e2825d04be1dfa0abc7ad11f61e4a011c0df085e062c318868b0d7217a4314863f0156000c3d78795157223ec0ab8022821b062c318868b0bd218a431f827b054602ac2b38003085e037c21f810d15061ae423789cf136e109c16f8a8b108a03ac4238c770f5e055c0b3802282e70cb408bc38117f904362bb8941068203040c586310d1617a4314863f04f610fc15180ab0006121c0b58845152e2a2c16f8547130e33ac47d879707d21e2a083c3810555004e00980770eba1dac5d08776804709ec08682dd05be07f42e785ef0d3a041c22f89ce80270024689800d00ee004c31486310c5e1a2c458844f1a26030413d868f092e15cc282893d06821304055819f0ace008c620842509ce0ebc2e0810d8ac615942d54023892e15cc28c87330e460fb45e889e7096205f42d340138516062c3d1400d80ee067c0048003001a1da43b6876304f207941f386290c5e22e4458876b00261dd43bc811716890036004839302e6003424e848f021a0fb42998af10046163a086c39302e6123c24e80c307da14cc28c8af10b1e12ec0db40c3865a17c2006c3930006002403b81730156067c21780df0aee25041a080c1048a062c3148631112e22e431f868f0bd21a2c3288add021a0ebc35c840f02d62d144228a97073a01d4061842507ce240c064800d0f421f9c1dc89a28187000c3f187ad10d2031c061825d178a11e4618410d80120e4c4a085730e6614641f68c9b096e11b429a8591021a0e2a0b9c4970ae6344c3998519040e0fb40b984b10492286a104c949096608240a082498b1a095c1c5424584f209ec3ea4207892e15cc399851907da12c410342098966081e464858c826f07f4122407780ee04dc3e5816b0ec20024001857b19e61e0419687bb0f8216643e641b791420e2c12484230a8104de03b80090ec2125c2b987090e66146453384b10b1a14d429c889309ad01de03b813700062974004875d0eee1dac01a850b156230ea0c9ca93171d064628c8966826f13e400440e18ab21c3a03bc00912761bf4001842f01be1d743b58035089e1dcc3bc8c630eee346c4a980c1156209dc13080e080971d74227850280271dcc2598af10eee26ac282857309261dba004c013001210343e8400980260024494404389721642004c0130086113c025819f08d60024326864f0d1e22540c580c1070229f41614009889e012c23580ab00121dac3c5813703221e2c21280ab0d22178c03b80ed017e039c318862f0d1622c41fe856b170a20da073ca2f0b8e0b0a03bc1570e321094055819f09820654073802912c2129403b86310c5e1a2c458898707fa0fcc22e856b095e2e1455786a080ef062c03b80c0826f20b440e80ab00060e7409b85e3032322541298836826f097c132819f0156295c21280f101d630d40f680c9164e16b413e89cf0ad20d1a004c44f0096067c055846b14ae10941418009174204dc1cd887901c3059c01a83c901c210144eb83ae826f00d4055819f00060e74543898911f6271412f8193036e17842f185e90a9209ec13f85a50d1e229450980c10c360ebc1f984730ad60e0410386770b1e14a427d4009884a02ac0cf878d0f321d7438183c9026e054400484a516ee15ac613879680131c0c3ae800915e214c455685a713ce286a09bc19f0156295c2608003032a))))) (q (q (q (ReplayFast.packedGroup 6 0x18644588889147603b40fb8aeb1489093604987d70f0e092c40b422f88ae08ba125c9b30c5e22c42db81b9184a25dc1e784e4845f114c4078815012609342278811049608ba126c4530175092e530820d102d092639b827284830f2401a81b9033e172414b86290c6218bc45185e90c1216dc27580ed07aa0f5c06483b700f22bcc20e422f84361d1410f87d7077210940658b0f006a1e1a115c787101206e401a85c884471e9423d881503ca20242878b3c843f2bf43c3421b84361154407421b902a202410d84571012204c10f8819102e088c2288810844711ec1dc8425079210cc34186890d1e18144c084c707a5087e2288811084a202440980e9053e1d9c0d2847d19bd086e40a8093016a1d9c38a845710262644341868911461814458821b1032248c3d283b90e26201c2288811102e319416089ab07922b8c284851109d6257c12084a68437086c28787a5038a23dc228881718ca20443318a3d0fad086e22b881308aa11444078809102211ec40a89ab077210945b641138536251408983eb0431083e58f885a841312a42234207836209e416381d713ee25c20fcc27b037e0bec147406780ce29820f7c19510ca000c3ad41ed82c211fc180850f0abe15bc37885fb0c4628d445b81fd04b608820f2c8150f4a06d43c341bd8696189a0cec021000e02dc0ce829e834706e40fc417d88161b4425f414983460524177403d8006038401e817d0f2106de2468aac82fb14842b9889b16e21264556853315e2163c0a7844d0075051e5a6866881c303840db870301be0da2073c1a114c103860a3875d02fa1e6c0db80e0811b0c9c5a5857717fa12341c2808c81c31e0c3c98c6d0f32000c3c884530f2a057c3c580cb079203842f080eb01461e040778031012a02843f8835b03b6076406086f501ce0d7407f84ab0b9a18ea0dbc003089a1e42070c0cb0d1e038446f8446831718e431d86070c4a2aea0b3c85d089a219a038c58f00e216420a3c00302ce00f40b98147018224d43c88781093609ec2b985050f2e310445a828e82fb000c3c8845312a9059e3bf8003007a051c0be81670f0505f6178830711c21f1a0b3c03d02ce250c060834b02fa1e5c087844d0c521e4c45c8b6882fb000c0a3878082cf000c3c841479272126c3c8410f837e2f7a01ec03d0006043a0a2c50f022f06fc270410f8b0e1e42073c3491446163c038c4a50a522f8a025c329115900260e18bae800700240ca804b0fa6000c184877d060e1edc1798ce48097002400181950096201417c824d1105012e004819500961df4001830d0f6e0c445c6888280970654004800305e2012c5d58939192e15d2025c009032a000c441830f0589002600182f100120b5c16687f700960bdc18880c1022e1e6a025c04b01820be417a8aa70f35012e1c08914808b0c34183876080271294578400980060bc40048071008a004c184830713310116038800900060bc4025401380e2002400182f1008a000c178800917fa01c421780df0026039c22c40f78a6e1632073cd1b0011004e1c185771526004c24f83eb08d20bb40d18901041d02a628c8a32811b00ec5fc858c80e3002400182f119a5012e480871a808b1d841868cfc801300240228003121a2162022c00900060c2c4da80028013000c21780df008a002454f845901fa0302004c04b00121fac398879b1052214c00182f1107621fc01a83b915be2e6c33986b70d82307c1ec89ab1112109c27a83e08097000c17c80c1008a012c00183110496167465e404b800616744a74045808a1e6c20980a8808b1304001819501be0c4418782f9018201141c08144808b1af4025844f196601c41158ca90b360112038c7ad0f4e2c7c3bf4009800621ec188830f05f230f40604003832a00240878195001210bc3ce81bd032a0024038887702d6000c41e887d006a29b4285877d0f6e0cec608829a80e300240ca80710e422812038c009032a28140ca8009000601c443b816b0b3a220c5c6879d0f6e09841ce86510c2620f401a86ff10f901c60ca80090fda20f43ce844f10de2c7c440400d95a207dc0ea8b268013003416b82cd0fee2a2400687f705ae0024052815f089e1e5423e878b0f2e26441dc8b990d1217dc458811b09ca137c0d2821f05361dfc19e803d8b3a1e6a006c0df085e003422c80e70546003400480a502be000c01e81df08fa01c41ce864f0ca2284c2f287c116161e02038c47d014a01c44528a1308761f041dc87cc80e310fc052815f0bc623e4078807500e21f043c5882d03da097c4ba808d0c6216e446d40718bc61aec21f8b0b0f021e640cf878d08fa02940af80710f2d00f600680e70726002408a80df031202940af8003085e01dc01080bf089223e42f185e50bea22943578651073a096407b847d023600f4358858d0a7608ba07bc0a5106a1e544388261077229043d7843b034a120c479887481cf003421780df08b20034004815f087e03dc073879910721f3c15a8a8681cf000c07387db0f8220dc642878a81cf039c3c087fb0f9503de00680090006051c5c680f710721f6c41b878b09b21e9a07bc0f70f3221e4536887281ef057c001816702fa03dc3f3417d814a057c0018a6d13220ee43bf868d0d12194c458821b073903de3cb87b1006a075c13080f682cf1f9443888cb0f29051e0068009028e) (q (ReplayFast.packedGroup 6 0x1a2445884e3171a1e640da87b285ef11bc23e89390ef10bbe430818f102e000c3ab845713c507b60c7881700061d5c22b88730a0a04340c7881700061d5c22b8873025e1fa4400834b0ae615d423782f1067a0cfc41c87b30ef205943cc8d0910f209840da839d0c06193a0c7c18f10e607b422b875685c7120c473418f83da1d5c0c7831b10020ccc43f855f065e1ecc198877905e211fc41c845510c2239c43c42b588a221aa0f6c18f06362004199887f0abe0cbc3d983310ef20bc409781ed10e62c0c43c850f17d208fa0f6c7e90f320b8c42788270e5a0bbc430844d10d63134065887908fe05842af82810a1e06d42b786e70de222e40e785bd05660d740f68bf1165e0ad2177c79905c621e4536883885c70b3c3cc411d8a4e2de41b7811d071a0db2162c26d07450ad604a81d2839f073c51c41ed836a07b2097c12f031f239414d412f825e21cc0c7823f88a621820c7c12f10e6115c3ab818f00061de41988816831f04bc43982f108ae1d5c001881706360ccc197880110fe1ecc2af8483047d04be178818f10c204bc18d833106660cbc400877910fe1ecc2af847d047f21e44738838831f1cbc22a844d06d104be40b810d102e000c3ab845110d61094074877908fa20e419e87b310f20ee42198689116233bc3cc40eb82c20f3201cc425125d002e06580ab04f2067c341868d11721a3c31985bd16d20acc251829301da03ac097823f0862002c039803900b20f24306818e8563067c225412b87560e8c0c0890e81f3158416f895b01fe0404510409b88aa217c3c8809b0f8e0ad443288610256115c42e80f903e7165c43140f986660eac07c829c82571e4404d87c7056a21940958333056104ae13a826d11e205d4095806304e21eac12c879101361f1c15a886510622a841d287e1121e1fe42b081d70a9e06d438e881f107e115c228885d10b60a1425483c9147a2c1413e85d50d821afc067852f0c3218240f98947114d0ad6418845110b6218438887e1147a1aec35782c5056a09d4136853d11e20dec2c742c582ea060444888f0856b0eac58983330f562c44431409b813621943888831056a1e4204dc7911062026c15ac7e1058e09e443081eb08a2216a0f5c3c90655026e228885b0f2220c4158845710c221741e484a905c614a404d8925066e09c415a81810755026e430852b10ba12a441887910e3a20fc3d582c5146215dc19083390ff21dc413d82c3013615cc1e481b90e3a20fc28285190a3e09fc4ab8ac903a207ac22d8bf3149d0b1629482c5056a0bc40c088d485c7067c0f2827d0a0a158410a87f8858b1eac42e84a9106221841e4819f0f221c7441f85290a560ad402d818104ea0eac50683210ae20ce43fc85410ee2127c041845b0586024c04d80fb017e001c104818d17e62dfa161c27b079206e40cf8295027618a40ff85d6856b0ad4161826d06e615042b883a2858723c415cc0d706ea0af215ac3f908450ac6431859708ae2172155cb110a1e17aa125c2c704950a1631c860712210a0e216842b02c62fcc5b0427f922222fc270427d8dee162209dc1bf06262a8c14a83b7077a18a40b18bf4820b098411a800303f218bc45885b70c52228c44b82fb037e09ec0cf895709ca306c0d18b2d15aa07c41fa83ad005e07540e8859f0786195c32c865b0caa197c25f84eb080e0f2c2dd8465164e12b41a78105027508d601a823484ab24dc3bb418f83d2063a129c3c9149d09260518c128177202440a824904aa113422788131012203c1dc821b0e8a02ec14f829d034a094c27288190d6a2acc3458bf684ab2024124821b0e8a205440b87870176204463283c9163e1f5c14f8a55017e09542298ced101d095640482490f0e205c10d874510222c7c3eb80bb053e2954632881304fa2adc66e82bb03c2129425482550b26206a13ec21b14bd095e25580ff088e1a4c09d4249902a205c3c387bd049206e440882570e8a2f0401a8b1f0fae09de531825c84e71714356425d922227440fa4257879206e40cf845508ae203c40984250772333c65b8cdf088219ac6714253901e11ec10d874510120ee405d84e519be1ad42a3868b17ee1d9c14e8afb05e2239c3d24249889a203c3c387bd1742256211bc035045f320c4bb422385020d741c741f78792075c13c819f18460a3a0f2c19f17162e1205dc809012608bc40980bb102a07dc40783b90f0e088c5e087bd017204540f242238772086c22887bd102206e410fca73131d07de05d844d08aa1d1410f8a6103421c5205dc815045e024c0fb880f077202ec408898f0d1222c411187bd16fa1e1a111c21b08b102ee0fb880f077208bc409809308a21d1405d878714da02e40f2cafb03ca088c27288190d6a2acc115c68b180a15da05dc451017507de22684550e8a1e1c01a822f1026024c4058807102207dc3de8249037208ac14b81690c6218bc2f485b7116203b40d181f50e2a08dc0c68aa5164d07de40881f70f0e11543a2822f1026024c05b8a610ece205c0e6898b049b341c48841f7849a1ef40fb88110f0e086c3a287d7163e205a0fbc24d0f7a086c3a2822f1026024c3c3844d101e29b40fb876706760cfc111881883ef09343de878704361d143eb822f1026024c38a81f7131a11bc23d8577103107de0c680351016201c40b81d70d061a3434488a30b7a) (ReplayFast.packedGroup 6 0x11444338425037e337c41a40e190ea03844388795032a204c1208851027a030449287af05f609ec2fc82d508aa1d4a120c835032a204c13687af126e1dd421784550ea60094051831310e20b0c3ca8725108e08ee120816681c321d443b84550ea608ec06082e901c209f44098247007909f619b826d1259091e621877505fa028c52e8871106a00d414640e190ee21d422a82e9047603043a987af048e204c0708261106a08d4438424785f60ba43a9893704fa1dd42c880a3048d0ba63a982c385aa1e5213ec4a50ea60bec49b8775014609ec2178725108e21c42d9862f1162059c41a8795165a0b0c0124247885e0a2c1a483770fca2f344208166847721dc4a1823b06e20c84174423b902621dc22a875305a600f44a1877501461cac3d7883510e2098415a80350c5e16dc0d14239889e1f2a0d4c56106c214bc13e4031806226fa0b4c2bd057602fc0e680ef169a178209ac36b179202161d28247027e0214036407583ae00d413c82d5033e0b144e286290c5e05a445185b7035208ec554403783ae0b1c13c819f0566312c09a8979137608e403a8036818f075c1638279033e02ac4d789b1184a27e406580c70c5218bc1e588a30b6e199c11d89bb005e16c20f6c005025605d418f4005800a07b21aec005148507ee00281fa83a700140e9410d800a0432095c00502550d6e002854486ab00145f54353800a26a21a7c00512390d1e0028ba48653001457a4325800a2a8218fc0050ddd0c4600289ec861f0014485430b800a279a17bc0051265042e002810a84d7001413542ef800a25a20a1c0050285036600280d885d70014487406d800a01b207cc30101f10b1616388ac856b0c4c2ca416f803205ba08fc7d7009e1d8a031c0a316b1001e002800680b714d41bc85928043120c058831700420a5431888970d161bb44db856e804315242a58686800b0014338800500b6018c002805b089a1a8c33a802100cb2c7c012406388aa1b0a02dc005023e1b0c02d806500c623c433882b508a21a8a15ac005056a1b2c33a80210ab2109401283c90d2e0ee451e8ccf0d761afc4c088a50c12306214cc683114628f4012411f800a19d4002805b00ca018c47880030e2a008416782b50d961a5c3388ba114da23f434d8331004a08dc0d281b512da0a643828b1304e2047c5d342b580420194031805b000a113c22984570d4623c433886c30196000c21287150cea00d4167869707722e8458788fd0126029451f869a85270dc42c7423f88e62c82046c03512ed0086010870c804b02344398457011a21cc11f8757107200943e78799174221e2039c07307ad09b619b8c148013002433b41ed87560e94137890e827b0c842bb411384f60bfc147408d907200943e788790f3206e4089880104f602343bc82fd03da0a3c318868b0bd22e244c9813c83db044c40080250f9e02343bc82fd04f621e43cc81b905aa1d5c41c845510c202c44938992812f230c4ef408d811a205c04b887f031f0ce40f68bec812f025c43080250f9e044c400827b10f21e640dc808d102e1cbc17f855f08f6063c14788970dda15bc2cb850f11021ecc138833517d5063e04b886108f6044c400855f004a1f3c17f879910f2023440b872f058e1fa441c859711ce220459587b2812f1e640468817004a1f3c49b887f012e0b540c74097907200943e788790f3206e4089880104f60bfc147862f1162023440b826d0f6609c419a88ef004a1f3c17f88790f3206e413d828f0c5e22c413687b30eae00d404b85971101025e3ab86310bd218a445c8799011a205c01287cf109e209c3978b2b089a1fa443580cb012d09b643c8799004a1f3c0dc83fe8227023440b872f022607ee18f81d302f62e9448782c483a70e940e983aa83db147c5ff41d384ea243a089c08d102e1de408982f106420c7443f87b310f2143c23f80250f9e1e640dc89bd116a16d414a82d5016204f6623875682271de408980250f9e023440b82710f660c4c397896906de09b412c88790f3206e41d2813d0a8a04fc1758757057a07ec05187e9136618bc31082210a0a143c10a887e82271de401287cf10f21e640dc808d102e1cbc5e4812b0fd21d5c13c82c701460a4c31885e9171220e2086c933191d030e1008220812f2b9413c819f17e203b415980a7012e074a046c879004a1f3c046811310c21e640dc80c30ef205940868839025e063e22a8756825f00d41e64113821a030c3bc808d004a1f3c05880030eae21e4228886b0f3210944978838821b00943e782d10f31030e012810d10c2030c40087cf10f21e6441c81b905a22a3c4b2410d88aa1e6408687b304c200943e782d11072030c4008757046a21e2086cc430219030e06189410219030e061810c811b0e4c01287cf05e22b2c18389010f650096012818f102e1cbc046886100061d5c22b8873021a0c9c5bc888b022502360c78817032a2204012844d011a21fc097818f0b3a205a012c1ed004a04be2298872804b063c40b810d03da063c40b81951102200409787e9056a1ecc22a87570f3209841778873092224ec012877913b621aa177c2b50f66063c40b81ed08aa1e64130875710020bd409787e902d622ec3f942b583da0cf42bb85751526123462c41ed90c207b41778879031e205c001875708ae21cc43f82f710720ad421283b90866))) (q (q (ReplayFast.packedGroup 6 0x7b629b8c9a83bf00940f687c303be20b4203840508a21134425874b107e0ee40018a751016141444c41df804a210c2aa81df0d7e18941e88273107d0f4620484070cb90ae62048407080a0ae2174c39b07d904ee174813a82d315540b441f7858e07da120c3010481088e1678222879f15542e242578aaa1772005c2c9001505560aa8256879b155c300409785aa025a0d4c555035104be16a812e80970b24025410585a20412073c45501cd0b4e16b859883c70b2c5cd41cf862e078a0d6c1ad039d077600d81dc846b0b4c11a43cb8aaa0f8a1e2c2d51711092616482488413154410443bb85922da2087c307021d0ece168857e830f13040c343b18982127a1d7c4c108b100ee260803a875b1304250401f89ae007a0c2c185003d05de0bb801e8737122400f41838306007a1ccc4d3003d0e5e210801e872b134400f438f896a007a1c6c4b1003d0e2e259801e870b107c00f43838926007a1bac497003d0d86267801e8647124400f4315889e007a188c453003d05fe0bf801e8217042c448834685d307b401242b9884a2762148c457003d09fe26a8a7b111107b613f883f03da1e32146c40b080e10141dc85a083db10240cf81ed0c5a1a5430381de83db101c202819f105a11440f6874a84ff067c139c4550e9620b43c6823b880e10140f6c03507ae19a445181df880e102c275417b90f6200c2bf879a82cf2a4c2bb851d0f890026004851481c30c740f6409783720c5c1e6401f803e21ca01cc5291751007e00f87cb007220d4438842f012e1e5407088470e4a11543a9803502ce1ff413f8775062e028c11d41678f2a007c3e581b9033e00e4070842f012e211c392855f05fe09ec08989570c5218bc28685070b8216dc45881f5154a07440b18166806f135431785b70c5222e40dc813d006e034209ec1b91a3100e601c8775027a05ec42e8cbf03be204c00f87cb012e1e5441a887103722a3c2bf41df8eea05ec1098271160e23ba09ec85d0ea6007c0ef403984e6217466880e1062e02c404b879508a220d4433803910e1025e3ca817b0426038400f87cb058e0b5416887e50ea6204c146887108aa04f422881b910ba20d4583831d10ce02c43fe8097131d0a363ca801f0f960b1c3f282d110260b543a9817b05720c7a13fccbd02f705ec139c01f0f9509a61a983a303020bda126c31b025508a6448835a82f708a40bd87e501c2067c3d7845508a21d34438885d10ce20d42878425004a09cc270422982f61ebc3f2875301c20c540cf802510e21e545888835090e143c16a86ad02ce255c2a585c483c702c424189ce82f705ec163879482f71ebc438827902f618bc45880e116221e520bdc0e1062a16cc438414387720fda00fc0250f2a007c3a98451106a219c62b845510ba050c3f2866310e1050e00f875308a2315c433883501c21c94411884710e2075c1e48a3d199e246c16083b90d7614344dc88a50d5e2bac4f840f1884a038c51e401f90e2007c42e800310261e5407080f10ab6050c586801f10ba000c409879510e60384078855b02862c4435688b903c6120c3ba81fb018205ec113c2cf0a2d05ee3f2832502f60c4452841e381c20aac18c83030eea07ec060414382860382078c795003e2174001881301c221dc0c480f102870bc4198832f0eea1ebc24182aa81e3038400f885d0006204c43b81890f2a21cc3928823108e03c4060814306920ddc3f28c71059e0a04300897d085218dc45286af15da20d41dc89ab0a1a27c20a1c0e114a20e8c1d282cf03ae096456087af04d2050c2c841898abe030407bc31b01e30a6c1b88a070746163c0cd822713c1007e3ca842f02ce21cc41a83c910e2113462b80df01c2159c61f803503c60bc413f8813032a0b5c43b819d031229740b4834906160e0407b834504b2007c14f809314c203c40e6824c803f037c52a8229017e007c07780890bce1054191427f83c6038419787af0a1e06d4531827e83c70a6c6468a6081ef0b5c5328b5481c3078c409819510ea21dc07087cb10e22e343ca87af036a0a343a9845108aa0094433885d106a315c1e4842519be333c32e846f094a03dc2b9428d83c6204c43a80e10f962e343d7887101be000c42e828d064e0a4422680e7000d0a4606081e3102603843e584550ea621d40e58a5d0f2a0b5c5a185991069078e43a80e10f96078c228886710e21e54174846f08aa21741b08835084a0a443d741e383c60e0c1ba80b8870703843e588dd10e9078e17480e10f9621d421e88dc83330ccc14d81c703c606642268a6086eb03843e58875127221d424e848f07da03843e58333169d0db609e836982ea0bba1b0c33312010ba607087cb11da21d2161c33318590a36616887480870bdc021806c84fb21444ea83ec84830a1c07c413d864a0e8c1b9835a81cb0c4c5b54037878200da070c0e110ba21d409e80e519ea1dd43ca887105a206e44e9862f116213941dc883481cb038442e813d10ea21c43ca81bf060e067c072887705a209f408782410fc909f616880030ea6067c314862f04fa11444338835084a1714012427d8b6e1f9420880248483274c4b2877502e6030209ec0e110ba21d4409827d120a21c43d78835077206fc120846f027a15dc2b980c105e20ce4282827b0eea137c058899e84fb03843a9848710b9091e17e82948483) (ReplayFast.packedGroup 6 0x181c48884eb03aa05f428480c280270afc05f8aef002608620c1c1f102eb2744488415f80721eac043880f0f22098442f81b50e9e0b5c41880350c2a184430b86af0bd22c4443181750fc21e443a782d7032a21941268183067e1dc403b815f017e2d4a126c2d702d626245a98093017e253403b4175810e203c01c87ab0f221d3c012885f05ae20c401a86150c221abc588886304c223ac3fc832702ea15d2116c33106a9081e14184a70795040e0808103080d00e61458039027e203a0f9c177030a0c7c17b83a280730654103886516ba218c3c8859d0522009418a874f028a20c442d82d70fc200d41e486ab0ee201dc0af80bf02d203bc18583890bc20e5c01c81f2842f079c270420f875601fe119822d00fe05041274207840e14844314207883e021c4078537032a21942c6859d071907ce1358540836705dc0c2806c830715d42bb8a930a32104a0bac5050a42233c3d5417183ae00d40468aa9034e06cc12d826307b5051618a820e810f00940438865028a026c1a481710fc20d7c3fc817507460ea419081f3030505d60a2809b010e21940b887e106be1fe407087ab0f220d2409f825905de081c0ba8c0710c505c60a2809b069210440a2809b06920ea407a82bc828b04fc3a78421042e0d243a7813f010e21943c881450fc20d7c1b287f903f61dc45dc81710f5609c4624417184f2207c15a86290c5e22e42db83f91061051610b8791069204fc42f81450ee207ec3fc827b06ba1eac17d89570a1e218c19c83a3074a05c417741459062085c1a4879106e60934431885f027e2ee40dc8317052e18bc4588b110f5609c40a283a2849b04fc18a883112e6093417e87f886e704fc3c8885f03721d3c1c98161106204bc0a282fd08361fe210bc2170f210d7619a835c842f1d3c09f808710ca0e4c418814510be06e414687e108361fe42b082170ee20bf4126428d85aa0a34625421784f600d416a819f03720abc3f0835d0f560bec4bf89570c5218bc31f85b705ba085c37f41458e9e04fc16a82f1049a1dc40fd8339066a1fe443187ab12fe18bc458814510bd09363a78035027e0b545dc824d10b6217c18a81b901d5093601a813f05aa207c1e4885f0372293c14b825d0b920ef431881d503a205741fd87de827f021c432871d103e1f1c012854f0f2220c442f824d0ff2158409f82f1065e0ccc19887ab10c61dc40da8b110a1e0aac2cb86ad0d6e22c423b8485062a228c311885b146a0f2448884eb03aa160c295858101360fdc3a780ff0192054c2e8413f849a1fe44188791010e21943e380250a9e04fc1d183ab0692026c3a7830f0fc2289c157430f86e60a741a380b8855f075c14082cf011a23a4157413f849a1fe442f8791004a021c432825904e20bbc3d581b5027e0e9419283490fc2026c15c874e827f09641878175027e1d3c15e82b90fc1093641887910f8e009418d829b03f6074c14e81a5012609341778175017109360a8831b049a2f243a787e1059e26244cb808c872b18cc535438f90c6314418b810b0ee1021e448808706b6026c1a483a9070714f42c7408787061d3c1d780250f2220c442f80870f5600d40da8a770fc2319c0eb82cf12ee183c45c88a309da2af4294828105261fe2043c85f10621e440128271010e22441c7408784e209a41d58bb107461d3c3f0837105ee0de458f808700fe216c4fe88cd03da107a1c7c0d90ee20bc419787c703720e3c0a8835b025e1d3a1c7ca1f07521f841a48c84870722441c78395071a107c1c1438f871e0e562c8802506920ddc04d87e10e9e0c541078790871f0e3c177806d030a0e5c2a0858b0751083e107883087071eac1ca8863070614dc28f85190b1a0e34564439590be20c43c8802516221ab4451831510b6244451e81cd159a1f821c1c5750ae60e0c1cd8ac90a662bc42c78395073e1502211c55f11ad108616a8790883f148c28d8ac8849f093c0364309901e3114183830918f1107618b804a800b0c7400283a3030a0baa20dc80f026b300409a893088270e6c564441193ca0bba207c33102fe0c92206c40d0f5220f2206c1b1085e21f441e8035081a098411a8805149a2e1c3be440d9036103449b83130ef9103641e803503620b5440d8937062203ac3be440b8aee09b436d41f78b4a0f72029c7490e721d043a882fd03ed00260298008806f014c01b424180a6090203ac05300e9031e02980c68507014c141400b80a6002a111c053044503e602980f8801b014c006440980a627c21acc05306b1101e029889c880b014c5f9416380a6058a1ffc05316510ff6029843887f7014c59343f980a62c5202fc05300bd0d9e029836687ef014c47143f380a614521f7c0530cdd0f9e029867c87c7014c2d843e180a6173a1efc0530b950166029805887bb014c2d643db80a6266a1e8c0530c8d0db602988b685730a041af81d7059e2892146c8e90119034e199829a8033006409880d284770db419240b5817602d402b80b500061b0c0e2833b0535077e25b875080af1cf400187a480ab05dc0364053847620fc0ef885307be0f741ed805700aa014c2038405109620b41dc82b907a61b1c3358315114a11ec2a1828d00490ae611d883f05721554012423b88aa1d2c416878d004a08ec1ef83dd07b6015c02a80530aaa113436342e987162bc2139c38305d1)) (q (ReplayFast.packedGroup 6 0x157c2b784c70a0e13741e584110a960a0c0ea8203032d08f60f4873f01e21f0421087bd004a1f3411e87c9062a107c44882a4883f0bbc29e8c9e854b107c53b87b8847b1e0421781e9087e0ebc3e084210f7a00941e485550f9a0ee439f8b1f16fe1ee44c08b25094a016c0d941e98f8200943e6845508a20a443e387c908f60ee421285550792337c21986830d121e04451860503d213ba078c7c108421ef4012834906ee0dc43dc87bb0abe0a0411e873f08a2026c3e480f10f0108f621087bd06ee1ee43e08025054a1f1c226823c854b10843de83770f720dc43dd82810abe0bdc13a837906921f0401287cd054a1f2420f8314854b10941528b3288431f043c087cd08421cfc00187c70622167401c4175877a0fea006c035035606ec1fd800d03aa05d2006c0c50b4a03241ee825f0019112e1388056888f0c543e080650f91110e3c084218f9a0a4422a84510f821f1c3e4802507a310941dc83c90aaa108201cc7d10f0200e43e380030f7a241402b81b50443290435a868b17ee1d8419c8cf280731f4401c87bd044210dc2214221804a2dc422687c9163e32043dc4039804a00d43e8857d0e0e05ac3fb8437088612345b8844d0aee141429087c905e2015c58f85550792098430a81b50c1e184430b861316a20974451861d0c12194406481d509d60884018839d00720f42221ca67087311340a7443789322752218c92500ad0e4618e805681e3155c07843678a7e04aa153c4a90196075c1598391054e1a642de861917e2093c5918366883f0a8c3c08bfb056a29b402b80d90ec1106e19b805684ab205442f825510f5104e347842b0b8211841e5441187920f2c223842b01920fda1f7c5090a220fba1fcc15b02da0f7a1b1c429084e101a121c24306c5053e299814f15e10fd63c58957106d0fc60c08087101d06064708339017500ee2c6858f06f600ea0a7c58f029e00ea044c18104ea022215dcaeb081108ae0bf83aa82ef0e940bb83a2810b02141d1417782ee0bba054c3f507e20f6202bc77f00ae1e7c209822b0f6233ac5b340578efe104c06f822b004a106c05487b5085e1e9c3d8803505761e8402b811502c202945fb85970d1a1edc2de8c0300ed015e115841301be015c012877f0f4e1ec415d87a1051610bc3828ae107d30a6c19283c5861e2ada15dc413006a037c02b828b08360b3c1178a6d034a2b8414d422b8efe1eac20d80a90f6a10443d3844d004a313c20d84130f5a00d41e48b1f0f4208ac15e82bb017e073456d8b4d0cd22e42115c41b01521ed41bb83f88153009420980a901be015c3d5822b089a039c003422b882602a43bf87a701be015c3d587a1163e11343d640b786662fdc34488b1144e2902054c7a7016e1d7c1e2879f06661ec420d84130aea15dc28280a9091a1eac2bc8bf6816f0f143cf83330f621e9c1f48093016e1eac14d81a5148208ac35a43e9878a23743cf43c58f4e0f143bf87b108262e8420f43c588261dfc16a8c41078a1e843d8841b01be1d7c0b087a714da04bc3d582fd089a01a21e2c3c50ebe0ce41f4441f926e1eaa1f4c77f0f62104c3d38ba111c21eaa1e2c4130f62106c051877f136618c42f483c50f4d002e00583e888372c043bf87b1083e104c20d879f004a10c43d387a1081e0c443af87ab014a095a218c413004a2c7c3d3441b88261e9c5d0841a883f104c06f805708370c443d544138836104c3d5873d0efe009422887ad084a1e9c62783c9083e1edc3d88ceb0843333c4c084a50b1a14a42d084eb0986282220fc7a70f5a0f246278a4b199e1ec220dc2910e7907a60f48a1c8827115439e44118b3a1e921fcc5970f6d0a1e140828680ab0fe402a83a8881b0bec0df8aa287f306141d443e58a1e2fa21edc62f1162137a1cfccc10162249a14ac9110d7e189435d86af0d8218cc1e481bf04f6045c55282950a2214244dc83e70b5e07fc0cb4373867a2a72106c87d08aa219441e845110de08340d28a55017e009463f8372841b0a7c04980f3057e0834012439b8a522c221c7c58b008d0e161db851114e9091e13d824686e70f24251888f14810dbe2cb887a850f0a1c07c436588ce00ea1abc9930ef50cfe1fa83f107a5007e1f28385003e053c25e40cf885a033c221431f864215dc10a8a0103210a9e2a582a7088506de28c81b683470c843a78357042900ce019826503450bb63dc81250ec509be17883ab074a0bdc1b8826f17b20302173c1d1080d0ad616781b516221b54046427f8ace0bfc18b8995109a2012135c2e705da0dbc4b7416782ce15d2127c1bb146d09360cf89c0830f06940dc81b50fa623d43db404d849a061c2b9857509360ce440d804d03dd093628c824c830f24e419f8b4f030d09363ce818712721f4c53f87b7081a15dc3ad83390099061e2478cc880bb01740c34201864615ca0afc5050402218c457815e8403004c3e388650ace057c1c78c4482bf004c3e387e110ca09fc54a8c84826b123c49c40c3863604d201cc20102f9004e42f80390f56021c4078791036a09840af8451004a216c41880130fc20b2c0eb81828027021c407815f052231ec043880f032a21940af8831004a1144635885b00721eac3c8826110be1c7466c80e90ff21dc438d88d9004a0f2414881b5057e0aec05f80f306920c2c0aa829f00de004c34c86950c46) (ReplayFast.packedGroup 6 0x84c0cc43419456015a08ec213023909b61368056867b241402b433b8e56015a19bca7f00ad0cd64808056865f0df402b43299632015a191c32900ad0c7e109871a81b3036402b40498092015a18ec34100ad071e10981c68617233402b42338466015a17cc21306890ba62908056838b071402b42e7866a015a16fc33b00ad0b7619780568593179c5bd85b702e1038e21283c901c613ba152c02f158d04de4518af304b607541218136851323d402b40e181c2015a13bc62911720932133c425166506be17b83a681e310cc0788682812b120c21d868d0c6606bc12340918512040404a842d01221a6422241c381460b2436b41af86fe1bb434181af0386067c2af827b11fe1704283850d06c508e619b840a845300043a042019626015a0f0c56d1709077e199822906a5064e00987c682c7205411c87fe82830d6c1d4405980b2099a09dc891036503fe07f88ed091a017207fc3330325017600083330aea23b4035890109f214fc29b806107460eac1d78141023a326c02e406191da2a4c1d84001804a01843a2874904ee1d540358905000211343a780ff0d6a1a2c0c787390332264c39f400180c21d14482805700d601b4644875b0eaa1d2439d86f90e8e1d441d78973079212a449b87430e7206642b083010e7e09ec0b9842b052a074405680010a1214ac0f240018002058a056c4170709000600080ad027505ce2a6844080ef10ac0b181d1052901b6462891314ee01b41b28a1080c301ac0ca875b02e61cfc27c8749029a0e1c073844d00ee11242c6853700c1039e1d780e703c229820a6c58f0b220af429b8449029a0d942b941738eaa06543ad873b05a2283c100838117de1644294853302e621443a485730a0a147c0f283ed0792077a0b9c1950eb605cc39c874f054a274a100c755141e0a2c39d83930e862b3c1d985050c5e15d42b988b109ca08041a1849b05b908060ca875b0402163c299885105bb2d1c3a74283867a015a13bc1a5141e034c39f4273971a015a0a1c8b303f101ae035875b032a1d1413982770e9223b439f83210e8609ec2b083390e72009418a83110ea21d3c5dc81430ea909de2bb827384e61464191874f06ea1ce4035875b032a1d142ba8215120a0ccc3a180570e7e2ee439d81b1048e18bc45880ff85061d5206dc9ab011f03c4356406b80d615cc28f85190a6e0fb41c6858c80d70c8c139874f05d21d443a4802515e21d5439d8c99079212941dc806a80c314cc1bb8745061601bc1c0874306921be43a387550e76023c10080570ae60bd40da846f00c2214439c874f0772290435686b519be18fc345854b0a8e10a416e8bb7087607f40ff80ff015e07da047c7550e7614a41bb874507021d0c1c483490eb2023c39f82770e9e0b7c5888a4100ae069414d833b00ee036c2ce831485bf1674356831501e21d4213bc3770e8a1674188408f8e761d543a282f90abe1be43a3819f04f6283c5e0895707662d0428685070c5218bc31f88a311620b7c2768aa508c6023c17342018a4209dc100874f16ba0ddc1c087430eaa1d1439f873b141e0ecc152c62f11620a0e520874884ef1d5429083770e8a0e043a18b8d1202065c2b983410e761ce41d986310d161d244c9874f10a22dc421c4111822211b2138c27b081908f6491805684730c7c43d422190fa065440a421786263032107c0030ea90196107879b10761fac226806510d9083e06f879b089a21b441d803510f606d413b8024840b09ec17e8c0c840720c423d883a83d3015c515867083cf00f439d416f96921e0a03cc32f1456001a039c07900e5035606a816f0bbe07443328ad6832f00940cb81e706221f1a0f3c7810f9a07a40da81e683d31f043e683b9047a1cfc0cb8781006a293c1e481e883cf08f439f87c1032e1e043e681e7014a08e43e48b1f04ae1ee20f3c0390fa606543de805704e2065c3b08ae10455065e0cb87c9047a1cfc3c087cd0f8200e43e9854f032a1ef422687c7040a1aec2f1820f00ae080c294888909da1ee41ae8761133a2fdc0f38a8d0d11083e11e873f0f021f343e080390fa606543de8597036a08843e842038f821f340cb87c9089a1f1c1dc8781047a1cfc01a80390fa606543de82050cd60f6420a82710a8214841014205914a1abc54d8bf7135606940da850500ae2b84138820f0745051e0a38a1c832f08f439f87c10f0200d43e680390fa6153c0ca87bd0f7e1c1c2548b1f07921ee410b83cb13ba08242a5842d017e0324548893112221eec36086bf0352182401883d507c60f7c1de83b707ce168c10281ab032d085e11e87c100721f4c0ca87bd0e7e1e0458f87b90d2a181c48881cd042e2f1c177421780721f4c3e0823d0e7e1e0458f87b90f9a1a5430389110a9e0f242758529152200d430283d7082a1a4435786990b7a150428284cb042e03ba11ec78100721f4c2a787cd0f820a4422884550f921bec3e342038b2e1f420f4c2390f9103c62aa83c90d1e228c58e898080db053448c40398f9a10843de87c100da110c39f88910f0200e40d98447164a1ee2036c4210f7a00943e687c10f7e1c1c07881e90e7e08f43e38311089a1e043e48b1f006a15541e487b907420ea41d18b6505e2244c294853509d60d1c03686c10d761afc3b0806f0d5e1ba4304862508fe2c441ea83d700ae0ef41db831d0f76)))) (q (q (ReplayFast.packedGroup 6 0x62415540118afa2094025875500221e5c0248039016a03dc1d1802501820cc441b8777006a008c3f38c53059e075c14087f110d211340438315014a0b244ce402387460cc40f28acd089a244c29a802280931e5c008804b00b621ec012833d13d601b441b87e7009209e43aa82d513ea0232036c89100da015202dc79700961d541c9857d00b611341888025106e21a458f816680b702041c9857d02ce1f9c59280750732016a040c04b010e1e5c3aa82d5002209e441b83a3075200d41788151139501d6025862b0f2e00443aa8825072615f41d1802500aa0bc40b38075106d00463cb804b004a0ddc3f3837101820a041a48755059e25f431c85b70c6e22540eb8c53104a004401c804911a221ec41b833d006a05c45bd401186ee1f9c1b880c105020d243aa82cf12fa18ec2f486390b6e075c62982f700de1ca4412857d016a20dc58f8035055e2aa40b8886901da069c077801104b60c542268087013216940ac83dc809711540128837010e09a4178807d06920dc406083770f2e1f9c0eb804b0502314c01c833310f611442af80e310d1012e371804a80fb22440a0404b858e09e410882c509aa0a3c225804908aa021c1348bbf05ce1b62024c62b0eaa11344348025163e20da023c57d0726059c1a483710182009417f8047190a312c0eb8869050a20da023c7970f161e4c1b880c105fe157c17b802500de0de41a4857d0726059c025873b00921414287804680970f2413c82a3033e0a2c5fd80cb07762ccc3f886d70c7610b40ec81db014e189466586f480930a2c22a802506b6021c1d4826f08f60d241b880c10abe15bc37386ed1172086c62584250f25011e2ce80bb0896165c0b3807d00920d6c1d482f70102011a024c59d0176112c2cb816700fa012413c80bd00961cec5078739058e0c5c07d828e809716742cb816701760374088804a80930d1c1738049035d044618b82ff0eba042c06040dd8b3a165c0b380cb05160a8c5fd8279033e00940eb8b1f056620dc31b81b9112a1abc0f0828e817b21a43c981b90ea20a8c4198025051a092c1a480a300fe0d1c194407d88960a2c03e837107220cbc0e4823281071d2438b80c70f1501f606082ff00fa020a025c2a30096058406e40838112112c18582e70106054405e81110ea21e4c5ee81b9025e20ca088c04b0e76135407dc6291146009451e874880970a8c02580a301bb01fc3ae40bd90d21ddc3aa80a30839020e225830b05ce0a8c1d48349004a020c6258c8500fe18ec43487550bd20922041c73b0eba1e4c06581c280fb0224225830b05ce0a8c145845506b60ea41bd82f700fa020c023c0470a8102261f5814e80fb0374484404788aa0a2c29985350a7a14dc29d835b04d209bc1d4837106f60bdc2c580c1040e011c1ad807d01f6048c05e4047804a1154043847b06b60ea41b882f7008e157c2b38089004e0f1c0e280d9075a100c08883ec843709e40cf85fe840f0a8c06e41c59636239c3cb41678176059c0e28a771226079429a835b1649079648c8bd7164907163ce887d107a06e40e2875b08aa1144043886f08f6109466f41c5837209fc16a803501d61df410981fb0a1e201413d895682cf1f9c3f680bb038a021c22681670fc507163c181b902de11ec3ed8a4119be1ad42a3868b11ce264c0e2416f85e20c5c08f41678f0606e438587d90176115401287410fb605bc16a83c904ba293c0e881d5076e0ef40b385290526030412282ff12ae03ac28781c597c2047a0b3c3c9033e13ac0f286bb0d7e141c35786090c4a251c103407984f6067c2e0405180f2014205ac1c502ce014416e834101be112c33d8355017101460b3801300a2071405a821b0171014613981670026000c0e280b504722544028423980a2114413980250b3a06540b3801300a21dec441886d107621ec23e80f0846f1f5c3f080030e8108360ca820d0fd9071614c81c4841f083c42f41c58176014414e829f0b3a0d0a0b3c1c502ce0a2405d4167846e06540288c93046e06541418166846f001c0d08455004a113411e8a6100a207ce06281bb83ce16740d5c7eb04ce1d62062c3930e3e08e203fc76b0a261ce2028c31100fd00361e4855507aa0a8452786690cd603140d581bb001a228c35785a300a213ac3668963097d01fe0f980bb00fe0a4411b82df05060a6a154c3c9084a0ee421986830d1e228c1e785c10946244415487408537004c00187590e72120c18a87510e9200943aa80f1884a0ee4078426790da2c7c41d402d8772075c51e83c912360b0435d8147199e14344dc88a50d5e00b4204423783e60c441a0801305221b0c0018714841f083c40a41f380fe0b740f9832284031d24419878b059e099a0f4c2cf046d01fe188829104020b741a08315053207a403f86a283d3080416e81e885330b7414e420186ba02ea03fc35d01760a643cb80930026263c34488b105ba26ac5208505034a112c100807f02ed0a6616e8341062a004c0498363053601ac3ac8741183a1ce4241829913e50a6e18a836305ba0a6c0d280130126009458f87e7043f0ee410f436385ba0d04033435d86220a440f743458eb61fb4012844d163e21ba11cc9830e8107160e2800680af08e402b407980f2015a1a1c37300ad07ce0f98056800b001402b416782ce015a109c35d00ad01fe03f80568333) (q (ReplayFast.packedGroup 6 0x2e1c63c404b808e0044226814d070e039a023c011001202ec023844d0112012c01c8885004a0bcc02a834b00ae00f43aa88510ae614141748143022d015e642805b106d0156179857d0fb61d043f386db02d600f40dc8105066e04bc03f404b808e113400880090176014401281cb018a079c130807f02ca1b3c3ed87410fce1f643f18035036a18545a982d30306185c1a681d10bd201ec59783fa808f004400480bb046e0d2c14080250096014400980c505ea000c0f384f9008d012e0128009017608dc1a58039110a0bcc025874f007a3214107404b8012221401c8237017600ec0f3813d041d011e5ea88bc80870044004859d017501064a8800318f500ee3a48003106100ae0a484da802b06e403a401180220c4401c819f001202ec14883151782083c0128015000600f442d88310e3a207c0a281b9006a0f2411b8a4f04ba041c1db83bd03a2075406083b3159e08d431482650d1e228c1fd8ab507fd0056012831100120a44107801100720c543a386f90e9201ac3a8874f0eb21cec212819f037200b45208237079e1ab2008c00901760144148801500220094188820f062a004c287800301b61d42008c02b0522002405d80110eb100ae14880090176004403540158522002405d87490023000c1888012801300ac29e80150f1600ac01285291122005440e834f002201bc004883318be00ec3ed81d711121b04020863d0c321d2416780cb055a192c127824d0692088c01c83a306360302020c02b002a0e3c03e403b86ee01f40f24009802a002453b87da8057224400a82931226163c2c680c106920dec17787db00560e2c01280150f1606cc140803b06220d4c01c808706660a441008189107500ae00a878b004a0a4c489802b007209142c7837b05de0d240608891002a1f6c01dcc4b0c6e225416380150022002426a81f9065620cc17e80d9198900ae2c7837b05de0d2414980c10b1a244c00a822d004a00443ed878b00120d94476883b00ae018404d4015808e00e401d8891008609d4015858d19360e3400a81df00b100ae29b8054802b00540238039007622440218275045a004407b80c1004a07941d78057091a23b200ac0470072009401d8891008609d4008822d00de116c02880f701821e243c987010e761d7462d83c9009607943c185d50502032c03880910692055415b81db0dea0f7c05083bd038200ac02083ef002a04e2025c047007200ec448804304ea08b400883110366021c025835280b721a46638754809306d403a403b808e00e402880f70182224402d85370a7e244c2c68011045a01b401d8291062206cc1b0808706a623b4024406d808e00e402d853f002214dc48980f70182113422883150012021c17687411866018454c405b808e00e407b80c111320154489858f06f60bdc17780110a820e5c01d844d0012016a02ac0470072226444880f7018214a429e801100b201542268315001229dc02dc08700c21faa02ac047007208b4008889900a203dc060806d0622015409d808706ee0d4c024c05b00960bc461480490a2501b6023803900a203dc060802503ca015c3c9879b0eba0f240c4850f060611fc5d486e70add015e02881ab0606015a02cc047007208b400880f70182009422a829108a209a4043806100960f44436405780a206ac03f818908fe0aaa023c047002209d417b8382808f01b402381b9004a016402b8455010e01d438887e280eb290435a86090d5a1a3c1dc83c9084a260414883d30986337a02bc05700b201b40f2874080af01640368047004a0e4c2be80df17420b54043831103ca059c3f181ab00ae0604051807e80b301b4023802503720a8c163824b00e601d43a8808d014601643c7407580da011c01280730496024c4ff80bf058e06e422a8087045e009e0588027127e1dca039c1d7058e09e40dc8a3d03d6060c360834904b218cc1d182f109a90166308807f112a24dc0858c7d09a9015e1e481b9006a293c1de825d03aa07443ec805705e20a5c2e486310bd21824076807307f5015e0dc803504ba075438587d90726047c03a80570fd605bc04b829702a605743178059150901d61e481b9006a293c1db825d03aa067c12880e50626091431489570b92104c284815302ba0fda036c44d010e22440868275001229dc3c18ba108a21d02023c06d0f06079403687830742011a036c0250f2601b439d8455008e021c22581bf011e2902036c3c9033e032c038834903160eea005c4250015011e3c9802508aa01f404382690522011c3cd833901e211f43ae400988a2002202ec0b10129008e0558c25003a01d2004c2a3089a021c008802300720174012806d17f6002438b878b00eb06e40634009815609e45d083b90e021e24088809f115a2a8c31883db13d61a2c283850d047e0022036c73b141e1d24163824b148202c435b87390c66042c08980c080bb00e4226808700ba1cec3ac8025031e1d2439c80b10495017601c82a3089a021c5fd80ab0b86009419e81bf0106290445989b0804711340438315004a03dc0608061045a008c02e8c2900b50186028818908f60c0c15588e70f15017644c81ed00c1016e02887390e920174180805a8047014417883330096008c39c874900b701243ac404b86660bc4028879b0f161d74024c18905c5008e19982f100a206d40f4883b0406) (ReplayFast.packedGroup 6 0x149c060401980a211440128003009221bc0da8a410d6a1a2c35b86230d5a18fc410833311da15d4549846f0a0a146466f898d07da152c04981350a4e1dcc06080af035a0c041af8a3501f1004e1488009000602ec1108195107a1e74009845510ca0ee400c819700a2078c0124019837200cc06840138176000c0ca8c9280130a44012800900261e0c001823b08a2003c3ce87970f161e4c2cb879b00ea0ccc20d89eb032d004e0048003017600360ca879c801300340608009032a02ec009821506420d9a009c009032a02ec00680c102420dac49880d705de03d41d44011874a0da40954009802200240cb4011800600640098011107900360048197001a004e001800f01760654524400f88aa021a006c00d001e004c01e8019032a02ec19e845110d21f8c1dc823b04e20ce405887728033000c228886e802716742cb8166801f067c00183c90022292c0078ccf000d004600a887c801f0f240cf81950952292c05d8985199e1ddc3f383390475003613d8003107a20dc3ed81950372114405d8833047600341788339073e1daa006ccb5107900260018455041a114400980bb001220f43ed823b066632d2004c003041a02ec004886f0fc6165c11d833300790026001820d0176014402487e704760ccc003c36f10f9000e00480bb0022000c006801b0072014422880250112007462a88370e5220943cb8869079200ac01b85f30c1e19a43418947007e1f9c0748cd9029a1ddc060834902ca0c7c23e83c9000e07340e881d5057e0db405f80af013a05540fb40078432037c14f8093000e10ec08c811b031a003c1da81010032040c1b6852d161100fe028826103ae0b2c14281f1037a06946864037884a1a3c45184410946129405f858d0a5213c40e681d7057e1f9a015c59d10f5007600d8039000600442288089004a0144006800901760074015814b011200dc0b2876b0e6604d41f6403784320a7c5bc800701e603040d086cf057e1f6a015c051036a290403a86b50d1600ac07487730b7e2642015c59d10d90076001802508a2003400887930f1603c406d846f08f614142b9879a80370034008804100361e2c0158025000600fc3c980f100ea11bc23e81bf066e1b6200dc00901760104019802b004a0034001801105a206e401b83b907a2290435b863307660a3c4e980c10a9613a419684510ee5005e00e80170036051c38b403385e200ca01bc00900822ef43c580030e2e0094015800d01be004405d8451043a022402280c106760c1c01b80430fb501161028acf0ed614143998c750ae5010e5f782250a6a1002020c009017600440018041004a0034008802b001202ec2ce883b07a21e6a020c59d007900fe2288002807b1144436402b8f2e00f441b800d000600ac13c87e708a20094495822517de21a405f81cd073500ae01e8011001202ec2ce887b005633543bb402b801202ec008800d007a0b442ce887b06760c1c1308aab112e1944015846f0c6216e431488a305b21ca40cf8165016204641ce811b008204cc01f8109004a17bc12183e0805725042b9877703220594606839d005621a2020c03d001a004400480bb10f60cec18389cf08de11f44a08776807b003400888370e52000c00480bb018209ec1798451011221a4021887b0f2e0b4410287770e660fb401e8c37091e158c18e85731556098428286310c5e225c34586210ca227a40ff81fd05b60e740ad816d09920fe405983fc807b0304001845110d2003400480bb0f2e0b44212827b033e00f450b89c2807b002405d879705a2010c43d800d0006114443484250022022406080b10eee1ccc1f68c37063a27ac58b400d800611540064033860e0cd2006c193033e207c38e88310006002405d857d0f220b4400680c104f6217c0dc83b30c5218c4317868f114618242db88b100661144012885b159e24441e4841313421394552833f09ea07440ea840507fe03340be400d801202ec0c9879105a20c242be885f001a00940c987e104f2057c4ab400d9062000c2288025070224ac112885b0b2202fc0e684a515b5000e00480bb0022000c0068040805712dc511400d804a002400680bb0006004422681f2801b00ac0018009001a01440ce844d05f20d42006c0090176000c00889510022002405d8039178200ac0128003001a1294226858d0a520112006c0030072004400480bb02d62f040f3802b018209ec0cf8025153e15f42268047008620ec398882910f621b40bd803d006a255c006862904ca097c27a83b70d1e1042023c039008b167441d886d02f60f241ca403d907608d443d402b805603f4083403b8fb620dc41980cb03ae09dc26a402b889a000c0088009017600ac16681bb004900ae00180110012254405d4003801202ec02380c106763354001803b064e00e40228b710a0a00ac00087410eaa043c0df88b48057002405d8047018233540018045089a2dc428283eb00760c9c01c82f1067600440b587f713d600f402a83810056164202ac07f025e1f6c13c83f4808b011c0608cd5000609f402380c119aa000c21c80108077011c0608cd5185a000e004820f017600ec02380c1067600440258039008a2f040df81e700061d3c3b8816b025d000e001813d0451012e05c8526808f002405d857d008e0004001804b007600943c880350006064c10781b9020a))) (q (q (ReplayFast.packedGroup 6 0x3600887970022004c0158009017600bc3bb80070eaa021c012800d106e0054174800f032e005c00c80310fcd00560038755005e00543bb4031859e089c31a899c805f0ce461b81910ae900ae008887a8027004443d80110f2e002405d8937000e00ac21887770eaa20dc4768012805700443cb8009017610bc003848d03221d5412a8837002b0cf42ba83330027065c007c1b1001d004600680110026005401580090176021c226879309521c043c480250a9e001c3c583c9005e1e0c4b983f101821d740d484370066123421e8aad11ba13cc1368197014606fc05682470c5218c4347860900621042019c3c9095206a42b087010f12153c21888ed0602065c05181bf04f602b40b98a6f048e10b421586290c6218cc14a863f0d1e182453581dd041200c429582e107ed00be06582090d3216f401784990a3e2ffc476875d0492065a017c9370eba09240cb833311da06dc2ba402b80221e6a00ac0110f36002405d8011002600540cb83330fde02dc3c54015801202ec19e80ab001202ec0df878b0772290413886b501821a2c0fd8bf70eb9004e00880070e75004600480bb000e00443ac818f004a0cf439c81b50e92004c3a781a3089a030416181970002014a009ca410d6a1a2c07f8993032d0046006800901760044009843f089a20ec00a876b03f60ce4060802905aa0cf413d82fb11a60fd2014c00901761dac0fd80c10672009438b8087000e065c028802705da034c19283c50ce1009e0da856103ae0b3c28b835f050218dc31c83cd15da181c20c8660802b00942a780090176021c40e8717000e045400a819700a2066402581b50fb60304167851705720c041af863704c619045768286802b029423e8161103a06e416a8023067a2d9c17280e506260f0435d85e30c62221c03185b901aa04c446d4013801202ec0128003002608c40cb8011000e20ec19e80150ed60fc400ec42f075d005605188330e2e0b540dc80e5062618a4318862f01d600ec2f4868b0b6e22c4014802f12e6018c6608b8509ca03040648511078604dc32d83dc8027004400680090176001c0288025002a045438b881d107620cc00980c1003a06643ed401d8a9e06d40eb82cf054e0d7c15c82810c6e18e413186410b6e093c1204019822a01440038199153100560088007075e002405d820b0ed5004600480bb000e00440cb8051002a006400e8333004e23840cc807e804f001c1d7401d8ef6082c1d74019832e01440da80090176009401a8007089a04fc0f48a4105da1adc2de80190ef60cc41f486c48033002405d800706660c940a8830f1812021415e4015801202ec0088197022a0054226813f016e30a200ac115001202ec0088025032e014400680070026030400a8199105221b425483c903520f2401a806714c206340e6891115b61afc30483d5128e05d200ac009017600440128197000e06ac19980b7185a021a009c0c3063625b40d58c0f038e066c1354011801a002405d800703722e84043844d004a004422580150026058409782f105fa0e8c060836b067606aa00ac009017607ec10982e70182013c1af828c8027002405d833d0ef500462268ba105aa06e401a806507e2003c03f86fd0ed21dcc25483c9015a293c1de80690792067c13d856105f6255c0b9850900ed003e0b08313025d003600480bb000e000c3ad8883009a21f43ce833d0efa20f401a81b5001a065c16a831301d50036001883d009a1df419e879d10fa001c3ad8199016e0d140434009800e000c1c981950eb620f41108011001a0b5c01a859d1106003c32880090c26065c30a8050801b000c006401180060d72007c003032a001c0f7883d072608843ad803505ae220c1888025009a11340b583450efa21bc1e48009032e01440b48261061a2e0a004c003032a01343be80070eb60b5c0dc803301d5001e00482a300060a4400980150022030400780070032154c41d803d0f36220c1af809b0df6009200cc0030036009c0cb801908960eac1d181790692165c04d8735105620f400e877c804f006c00c805080370bfc1818051032d003e00a82910006001c17880110182005400982910012000c007819700a2009400c883b007a1e6c441804906be026a007c2f10022030400a801305220024001801b00320b9c2cb8735105620f43be800f003b0ee402e401b907600f43cd807300490066287855f0b2e000c41e800f077211ec3594011802a004c1488009000607ec0708455010e004418d8019032e21f43ce8883030e006c3be4011802204ac13a82ea80330bc418d819713d60dbc00c879b0eba006e287802080331354318868b0b2e0d5c41d401588aa002400980250aae11441488003010e005443e88370f2e1fd44344017832e0ccc0288567072603040b18c0f023a085200ac013010e114401282910012000c00b819704f200641638015107a20cc212801b018207ec07082170ed5006e1af8561079900560dc82c7002a27fc125822f017e024c01340198f261e743c584a9079201d44c289eb0eba0b9c4174017804a021c22880030666005c3c9879d0f1612a4571889f00e9005e1998051010e009422885570006005c0eb81b5003220f440e8833095210944768575152611bc282851907da13844608b6f08b61ab435a852b07820efc347868b019e10d420380931796) (ReplayFast.packedGroup 5 0x2ac1dc81bf0a1e2a8c2a58c26802b00341dc80250002004c2ad80090176065c02883150a1e26ac35686b50d1e182400a80190f261d745ce840f0249006601a82b507aa0bb41e4840f0ee5005e000800901760bc400d817701820bac0c281d2802b0c641714013801a002405d800700061d6c43e80130622021c1dc80250f3a00d45d0819700a20c540da825310dd004e00080090176004c226808708f6000c43e80070eb600343ce8ba1032e014428781b5167a024c0528a3f0ef9004e0018009017621f4003875b001a00044378013010e00943ce8b1f068a059c0cb80510416030c3be80c1060a11fc2af82aa8027001c00e400d800620f40008597062a20dc00480bb106600342128010801b002405d800d00230c44043400d801a003c00480bb03f603040018ca5000220f42ad80070e92004c00881968027002405d800d03f6030408a8001000620f42ad80070662103c0bb811f06920a041004011815609ec50b8128801f002405d844b05ce08aa006c76b1066000c6528001107a156c0038749001202ec1888087106e00040ab8683084a1704005831907c9002e00480bb00a2112c00285a9032d000600480bb00060034000883b062a00443b58001001a002c3ed8007022a20ec0128003107a003c00480bb0622021c38b87490f16008c0cb80510096009c060400b801e0034000883b000620f40038749001202ec18883150f16021c4198973084a030400580110ed600640cb81b9056218a4123401182fe0ce41ba8c3702ee049c00f83ec8017002405d800d0622021c000883b0f16000c41e80070e92003c05280ab00510006007800d001202ec0038311062a021c005800100221e6c0358025014a1e4c3c1898f16e62e72008c0010f3600040058009017600341888087062a003c003806b004a029412b87928003002c00480bb001a0c44043800f000e004400980010eb1004e5d08019032d0046007800b001202ec0068311010e0c54003801100d600945d080a5032e01440da81e9043e1f8a008c00d062a001c00a400b801202ec0068311010e0c54007800700160044009801583560092009c009017600340078011000e01ac0128ba1032e0bb402881b503d10046003801100d62e840cb8051081e0662008c0070eb21dec5d0840f032d002e012879b0016002405d800d0622021c18a800f000e01ac3c9875d081e065c05582568017002405d800d0622021c18a800f000e1e6c03587010f261d743c18375001623b40cb400f801a20dc00480bb004a21ec01787770f2e001c3aa800310fa0c4418a808710d2016c212801912e6065c06082d505fa158455f80790c51)) (q (ReplayFast.packedGroup 3 0xb466787410946095c1e782a901161a0c35684810575001600980010b2e002405d8011001a000400b8013001202ec00380250a9e00543cb8729104a00d4002800b032e0c5402d8869081e0f243bb8483014a055c5bb86830b022ea2005c0ab05aa27ac2e489750c6218bc2f4868b0b6e03b411f81f5054a04b40ea83e300be0d640104005801a00543cb8035104a000400b8013001202ec028844b0016003c0cb80050eee02ac16a80c10906073c5098a2f138a108c213866b0c52054405483f30c7e0ea427b834912b5005600680170002002405d83b9002a2e8405587890e020064225800f000a1d7404a80c08033) (ReplayFast.packedGroup 1 0xc18a80010b2e004a001c0130002165c002800700060c443a74003800a001c39d8003192a1d4400080130ab600340128755079210943a386f90772))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1717922 : (runProg 6 (evenMask 217) (s1717922,get4 s1717922 0) p1717922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h58 h60 h64 h66 h73 h92 h113 h120 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have good : Claims4 f s1717922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4060 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,(R u101 Z1941 101),Z3465⟩,⟨⟨(R u71 Z364 71),(R Z4161 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u57 Z1248 57),Z2346,Z3691⟩,⟨Z605,Z1508,(R u101 Z2736 101),(R Z3899 u84 84)⟩,⟨Z801,Z1592,(R u64 Z3219 64),(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1098,(R u120 Z2057 120),Z3531⟩,⟨Z451,(R (R Z1339 u89 89) u122 122),Z2378,Z3753⟩,⟨Z691,Z1530,(R u120 Z2794 120),Z3923⟩,⟨(R u113 (R u65 Z853 65) 113),Z1635,Z3318,Z4000⟩⟩,⟨⟨⟨Z264,Z4115,Z264,Z264⟩,(R u7 Z1148 7),(R Z2191 u44 44),Z3591⟩,⟨Z494,(R (R Z1392 u92 92) u123 123),Z2435,Z3792⟩,⟨(R u71 Z739 71),Z1546,(R (R u120 Z2909 120) u128 128),Z3943⟩,⟨Z883,Z1732,Z3351,(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4135 u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1193,(R u37 Z2290 37),Z3644⟩,⟨Z547,Z1473,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3861⟩,⟨Z771,Z1568,(R u57 Z3118 57),Z3962⟩,⟨(R (R Z966 u84 84) u115 115),(R u37 (R Z1888 u5 5) 37),Z3432,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4067 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z3486⟩,⟨Z386,(R u57 Z1254 57),Z2358,Z3712⟩,⟨(R Z625 u5 5),Z1512,Z2760,Z3904⟩,⟨Z807,Z1598,Z3237,(R Z3985 u84 84)⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,Z1119,(R u57 Z2074 57),Z3563⟩,⟨Z455,Z1355,Z2388,Z3762⟩,⟨Z702,Z1534,Z2806,(R Z3927 u114 114)⟩,⟨Z866,(R (R Z1657 u92 92) u128 128),Z3323,Z4007⟩⟩,⟨⟨⟨Z287,Z4119,Z287,Z287⟩,(R u71 Z1163 71),(R u108 Z2203 108),Z3611⟩,⟨Z500,Z1397,(R u64 Z2451 64),Z3817⟩,⟨(R u71 Z746 71),Z1553,(R u57 Z2925 57),(R Z3948 u100 100)⟩,⟨(R (R (R Z914 u66 66) u84 84) u114 114),Z1773,Z3382,Z4026⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4141 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1210,(R u101 Z2311 101),Z3652⟩,⟨(R Z568 u44 44),(R (R Z1496 u89 89) u125 125),(R (R Z2567 u52 52) u58 58),Z3874⟩,⟨Z776,Z1579,(R u64 Z3161 64),Z3966⟩,⟨Z973,(R u101 Z1896 101),Z3437,(R Z4045 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z3509⟩,⟨Z410,(R Z1311 u58 58),Z2367,Z3718⟩,⟨(R (R Z646 u69 69) u73 73),Z1516,Z2772,Z3908⟩,⟨(R u1 Z817 1),Z1605,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z3990 u84 84)⟩⟩,⟨⟨⟨Z159,(R Z4105 u100 100),Z159,Z159⟩,Z1127,Z2126,Z3569⟩,⟨Z459,Z1364,Z2411,Z3778⟩,⟨(R u7 Z716 7),Z1538,(R Z2830 u56 56),Z3935⟩,⟨Z875,(R u37 (R u1 Z1677 1) 37),Z3328,(R Z4011 u114 114)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4123 u115 115),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),(R u124 (R u108 Z2259 108) 124),Z3616⟩,⟨Z512,Z1405,Z2463,Z3824⟩,⟨Z758,Z1557,(R u57 Z3011 57),Z3952⟩,⟨Z921,Z1825,Z3388,Z4032⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4147 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u120 Z1223 120),Z2330,Z3658⟩,⟨(R Z572 u44 44),Z1500,(R Z2619 u52 52),Z3879⟩,⟨Z787,Z1583,Z3204,Z3971⟩,⟨(R Z992 u52 52),(R u37 Z1908 37),Z3449,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4077,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1086,Z2029,Z3515⟩,⟨Z444,(R (R Z1335 u89 89) u92 92),Z2372,Z3724⟩,⟨Z675,Z1520,(R u120 Z2781 120),(R Z3916 u100 100)⟩,⟨(R u65 Z840 65),(R u64 Z1616 64),(R u64 Z3268 64),(R (R Z3994 u84 84) u115 115)⟩⟩,⟨⟨⟨Z164,(R (R Z4109 u100 100) u115 115),Z164,Z164⟩,(R u7 Z1137 7),(R Z2142 u58 58),Z3577⟩,⟨(R (R Z488 u66 66) u73 73),(R (R Z1388 u89 89) u92 92),Z2424,Z3784⟩,⟨(R u7 Z725 7),Z1542,(R u120 Z2888 120),Z3939⟩,⟨Z879,Z1726,Z3337,Z4017⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4131,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,(R u108 (R Z2271 u100 100) 108),Z3633⟩,⟨Z529,Z1447,(R u121 (R u113 Z2532 113) 121),Z3837⟩,⟨Z765,Z1562,(R u57 Z3015 57),Z3958⟩,⟨Z932,(R (R Z1844 u44 44) u52 52),Z3410,Z4036⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4153 u114 114) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1239 57),Z2340,Z3666⟩,⟨(R u108 Z585 108),Z1504,(R u37 Z2716 37),Z3895⟩,⟨Z796,Z1588,(R (R Z3208 u125 125) u128 128),(R Z3975 u115 115)⟩,⟨(R Z996 u52 52),(R u101 Z1933 101),Z3456,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4063,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,Z1957,Z3469⟩,⟨⟨(R u71 Z367 71),Z4167,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1250 57),Z2348,Z3707⟩,⟨Z609,Z1509,(R u101 Z2742 101),(R Z3900 u84 84)⟩,⟨Z803,Z1594,(R u64 Z3220 64),(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4089,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1100,(R Z2059 u100 100),Z3534⟩,⟨Z452,Z1341,Z2381,Z3756⟩,⟨Z695,Z1531,(R u120 Z2795 120),Z3924⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z1654 u92 92) u128 128),Z3319,Z4001⟩⟩,⟨⟨⟨Z267,Z4116,Z267,Z267⟩,(R u7 Z1149 7),(R Z2193 u44 44),Z3608⟩,⟨Z496,(R (R Z1393 u89 89) u123 123),Z2437,Z3801⟩,⟨(R u71 Z740 71),Z1547,(R u57 Z2921 57),Z3944⟩,⟨Z884,Z1734,Z3353,Z4023⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4138,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,(R u37 Z2294 37),Z3645⟩,⟨Z548,Z1476,(R (R Z2564 u49 49) u52 52),Z3866⟩,⟨Z773,Z1569,(R u57 Z3123 57),Z3963⟩,⟨(R (R Z968 u84 84) u115 115),(R u101 Z1889 101),Z3433,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1054,(R u37 (R u7 Z1974 7) 37),Z3500⟩,⟨(R u1 Z389 1),Z1288,Z2359,Z3713⟩,⟨Z628,Z1513,Z2762,Z3905⟩,⟨Z810,Z1600,Z3257,(R (R Z3987 u84 84) u100 100)⟩⟩,⟨⟨⟨Z156,Z4101,Z156,Z156⟩,Z1123,(R u57 Z2076 57),Z3564⟩,⟨Z456,Z1358,Z2389,Z3763⟩,⟨Z705,Z1535,Z2817,(R Z3928 u114 114)⟩,⟨Z868,(R (R Z1658 u92 92) u128 128),Z3324,Z4008⟩⟩,⟨⟨⟨Z288,(R Z4120 u114 114),Z288,Z288⟩,(R u71 Z1165 71),(R (R Z2222 u105 105) u123 123),Z3613⟩,⟨Z503,Z1399,(R u64 Z2455 64),Z3818⟩,⟨(R u71 Z748 71),Z1554,(R u57 Z2928 57),Z3949⟩,⟨(R (R (R Z916 u66 66) u84 84) u114 114),Z1787,Z3384,Z4027⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z4142 u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u120 Z1212 120),(R u101 Z2317 101),Z3653⟩,⟨(R Z569 u44 44),(R Z1497 u125 125),(R (R Z2615 u49 49) u52 52),Z3875⟩,⟨Z777,Z1580,(R u64 Z3172 64),(R Z3968 u100 100)⟩,⟨Z978,(R u101 Z1901 101),Z3439,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z3510⟩,⟨Z440,(R Z1312 u58 58),Z2369,Z3719⟩,⟨(R (R Z647 u69 69) u73 73),Z1517,Z2773,Z3909⟩,⟨(R u1 Z819 1),Z1606,(R (R Z3262 u123 123) u128 128),(R Z3991 u84 84)⟩⟩,⟨⟨⟨Z160,(R Z4106 u100 100),Z160,Z160⟩,Z1128,(R (R Z2138 u44 44) u58 58),Z3570⟩,⟨Z460,Z1365,Z2414,Z3780⟩,⟨(R u7 Z719 7),Z1539,(R u120 Z2834 120),Z3936⟩,⟨Z876,Z1712,Z3331,(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4128,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),(R u124 (R u108 Z2261 108) 124),Z3619⟩,⟨Z514,Z1406,(R u108 Z2468 108),Z3830⟩,⟨Z759,Z1558,(R u57 Z3012 57),Z3953⟩,⟨Z922,(R (R Z1839 u44 44) u52 52),Z3390,Z4033⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4148 u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u120 Z1224 120),Z2335,Z3660⟩,⟨(R u108 Z576 108),Z1501,Z2700,Z3880⟩,⟨Z788,Z1584,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3972⟩,⟨(R Z993 u52 52),(R u37 Z1910 37),Z3451,(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1089,(R Z2034 u56 56),Z3521⟩,⟨Z446,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2374,Z3733⟩,⟨Z678,Z1527,(R u120 Z2783 120),Z3920⟩,⟨(R u65 Z843 65),(R u64 Z1626 64),(R u64 Z3274 64),(R Z3997 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),(R Z4112 u100 100),(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,(R u7 Z1139 7),(R (R Z2143 u44 44) u58 58),Z3578⟩,⟨(R (R Z490 u66 66) u73 73),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2427,Z3786⟩,⟨Z728,Z1543,(R u120 (R u116 Z2891 116) 120),(R Z3940 u84 84)⟩,⟨Z880,Z1727,Z3338,Z4018⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4132,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1183,Z2276,Z3635⟩,⟨(R Z541 u73 73),Z1462,(R (R (R u113 (R Z2537 u97 97) 113) u114 114) u115 115),Z3840⟩,⟨Z768,Z1563,(R u57 Z3106 57),Z3959⟩,⟨Z935,(R u37 Z1873 37),Z3424,(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z360,(R Z4156 u114 114),Z360,Z360⟩,(R u57 Z1242 57),Z2341,Z3668⟩,⟨(R Z593 u92 92),Z1505,(R Z2722 u49 49),Z3896⟩,⟨Z798,Z1589,(R (R Z3209 u122 122) u125 125),Z3978⟩,⟨Z1023,(R u101 Z1935 101),Z3458,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u37 (R u7 Z1962 7) 37),Z3477⟩,⟨(R u71 Z368 71),(R u57 Z1251 57),Z2349,Z3708⟩,⟨Z611,Z1510,Z2753,Z3902⟩,⟨Z804,Z1595,(R u64 Z3221 64),(R Z3983 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4091 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1102,(R u57 Z2067 57),Z3536⟩,⟨Z453,Z1349,Z2382,Z3757⟩,⟨Z696,Z1532,Z2799,Z3925⟩,⟨Z864,(R (R Z1655 u92 92) u128 128),Z3321,Z4002⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4117,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1151,(R Z2194 u44 44),Z3609⟩,⟨Z497,Z1395,(R u64 Z2438 64),Z3808⟩,⟨(R u71 Z742 71),Z1550,(R u57 Z2922 57),Z3945⟩,⟨Z895,Z1735,Z3372,Z4024⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4139,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2299,Z3647⟩,⟨Z549,(R Z1494 u89 89),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3868⟩,⟨Z774,Z1571,(R u57 Z3124 57),Z3964⟩,⟨Z971,(R u101 Z1891 101),Z3434,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u101 (R u71 Z1988 71) 101),Z3505⟩,⟨(R u1 Z398 1),Z1309,Z2361,Z3715⟩,⟨Z629,Z1514,Z2770,Z3906⟩,⟨Z811,Z1603,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z3988 u84 84)⟩⟩,⟨⟨⟨Z157,(R Z4103 u100 100),Z157,Z157⟩,Z1124,(R u57 Z2080 57),Z3566⟩,⟨Z457,Z1362,Z2395,Z3775⟩,⟨(R u7 Z710 7),Z1536,Z2819,(R Z3929 u115 115)⟩,⟨Z871,(R u37 (R u1 Z1666 1) 37),Z3325,Z4009⟩⟩,⟨⟨⟨Z293,(R Z4121 u114 114),Z293,Z293⟩,(R u71 Z1167 71),(R u124 (R u108 Z2252 108) 124),Z3614⟩,⟨Z506,Z1400,(R Z2457 u44 44),Z3820⟩,⟨(R u71 Z749 71),Z1555,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3950⟩,⟨Z917,(R (R (R Z1814 u97 97) u100 100) u115 115),Z3385,(R Z4028 u114 114)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4145,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u120 Z1217 120),(R (R Z2325 u105 105) u125 125),Z3654⟩,⟨(R Z570 u44 44),(R (R Z1498 u89 89) u125 125),(R (R Z2616 u49 49) u52 52),Z3876⟩,⟨Z778,Z1581,(R u64 Z3173 64),Z3969⟩,⟨Z982,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3443,Z4049⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z4073 u114 114),Z61,Z61⟩,Z1078,Z2011,Z3512⟩,⟨Z441,(R Z1313 u58 58),Z2370,Z3721⟩,⟨Z652,Z1518,(R Z2776 u56 56),Z3910⟩,⟨(R u1 Z823 1),(R u64 Z1610 64),(R (R Z3263 u123 123) u125 125),(R Z3992 u84 84)⟩⟩,⟨⟨⟨Z161,(R Z4107 u100 100),Z161,Z161⟩,(R u7 Z1132 7),(R (R Z2140 u44 44) u58 58),Z3572⟩,⟨Z478,Z1366,Z2418,Z3782⟩,⟨(R u7 Z722 7),Z1540,(R u120 Z2841 120),Z3937⟩,⟨Z877,Z1723,Z3333,Z4015⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4129,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1174 71),(R u124 (R u108 Z2265 108) 124),Z3620⟩,⟨Z519,Z1408,(R u108 Z2474 108),Z3833⟩,⟨Z762,Z1559,(R u57 Z3013 57),(R Z3954 u114 114)⟩,⟨Z924,(R (R Z1842 u44 44) u52 52),Z3397,Z4034⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u120 Z1228 120),Z2336,Z3663⟩,⟨(R u108 Z579 108),Z1502,(R u37 Z2703 37),Z3881⟩,⟨Z790,Z1585,(R (R (R Z3206 u122 122) u125 125) u128 128),Z3973⟩,⟨(R Z994 u52 52),(R u37 Z1911 37),Z3452,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4079 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1092,(R Z2035 u56 56),Z3528⟩,⟨Z447,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2375,Z3746⟩,⟨Z685,Z1528,Z2788,Z3921⟩,⟨(R u113 (R u65 Z847 65) 113),Z1627,(R u64 Z3280 64),(R Z3998 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4113 u100 100),Z247,Z247⟩,(R u7 Z1143 7),(R u108 Z2156 108),Z3579⟩,⟨(R (R Z491 u66 66) u73 73),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2430,Z3789⟩,⟨(R u71 Z733 71),Z1544,(R u120 (R u116 Z2892 116) 120),Z3941⟩,⟨Z881,Z1728,Z3339,Z4019⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4133,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R u37 Z2278 37),Z3641⟩,⟨(R Z545 u73 73),Z1469,Z2560,Z3841⟩,⟨Z769,Z1565,(R u57 Z3110 57),(R Z3960 u84 84)⟩,⟨Z938,(R u37 Z1879 37),Z3425,Z4039⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4157 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1244 57),Z2342,Z3670⟩,⟨Z599,Z1506,(R u101 Z2729 101),Z3897⟩,⟨Z799,Z1590,Z3211,Z3979⟩,⟨Z1025,(R u101 Z1939 101),Z3463,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4065,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1044 u5 5),(R u37 (R u7 Z1971 7) 37),Z3479⟩,⟨(R u71 Z369 71),(R u57 Z1253 57),Z2353,Z3710⟩,⟨(R Z621 u5 5),Z1511,Z2758,Z3903⟩,⟨Z806,Z1597,Z3231,(R Z3984 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4093 u115 115),Z141,Z141⟩,Z1103,(R u57 Z2070 57),Z3550⟩,⟨Z454,Z1353,Z2383,Z3759⟩,⟨Z699,Z1533,(R Z2804 u114 114),Z3926⟩,⟨Z865,(R Z1656 u128 128),Z3322,(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4118,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1161 71),(R Z2195 u44 44),Z3610⟩,⟨Z499,Z1396,(R u64 Z2443 64),Z3816⟩,⟨(R u71 Z745 71),Z1551,(R u57 Z2924 57),Z3946⟩,⟨(R (R (R Z913 u66 66) u84 84) u114 114),(R (R (R (R Z1762 u66 66) u97 97) u100 100) u114 114),Z3375,Z4025⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1206 u56 56),(R u101 Z2304 101),Z3651⟩,⟨Z551,(R (R Z1495 u89 89) u125 125),(R (R Z2566 u49 49) u58 58),Z3873⟩,⟨Z775,Z1572,Z3158,Z3965⟩,⟨Z972,(R u101 Z1895 101),Z3436,(R Z4044 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),Z3508⟩,⟨(R u1 Z405 1),(R Z1310 u58 58),Z2365,Z3716⟩,⟨Z635,Z1515,Z2771,Z3907⟩,⟨(R u1 Z814 1),Z1604,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z3989 u84 84)⟩⟩,⟨⟨⟨Z158,(R Z4104 u100 100),Z158,Z158⟩,Z1126,Z2117,Z3568⟩,⟨Z458,Z1363,Z2406,Z3776⟩,⟨(R u7 Z713 7),Z1537,Z2824,(R Z3930 u115 115)⟩,⟨Z873,(R u37 (R u1 Z1672 1) 37),Z3327,Z4010⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4122 u115 115),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1169 71),(R u124 (R u108 Z2255 108) 124),Z3615⟩,⟨Z509,Z1402,(R u108 Z2462 108),Z3823⟩,⟨(R u71 Z751 71),Z1556,(R u57 Z3010 57),Z3951⟩,⟨Z919,Z1822,Z3386,(R Z4029 u115 115)⟩⟩,⟨⟨⟨Z334,Z4146,Z334,Z334⟩,Z1222,Z2329,Z3656⟩,⟨(R Z571 u44 44),(R (R Z1499 u89 89) u125 125),(R (R Z2618 u49 49) u52 52),Z3877⟩,⟨Z782,Z1582,(R Z3183 u58 58),Z3970⟩,⟨Z991,Z1905,Z3446,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4074 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1080,Z2022,Z3514⟩,⟨Z443,(R Z1314 u58 58),Z2371,Z3722⟩,⟨Z673,Z1519,(R Z2777 u56 56),(R Z3915 u100 100)⟩,⟨(R Z833 u49 49),(R u64 Z1615 64),(R u64 Z3267 64),(R (R Z3993 u84 84) u114 114)⟩⟩,⟨⟨⟨Z163,(R (R Z4108 u100 100) u114 114),Z163,Z163⟩,(R u7 Z1135 7),(R (R Z2141 u44 44) u58 58),Z3574⟩,⟨Z485,Z1367,Z2420,Z3783⟩,⟨(R u7 Z723 7),Z1541,(R u120 (R u116 Z2886 116) 120),Z3938⟩,⟨Z878,Z1724,Z3335,Z4016⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4130,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1175 71),(R u124 (R u108 Z2268 108) 124),Z3632⟩,⟨Z525,Z1411,(R Z2485 u128 128),Z3835⟩,⟨Z764,Z1560,(R u57 Z3014 57),(R Z3955 u115 115)⟩,⟨Z926,(R (R Z1843 u44 44) u52 52),Z3408,Z4035⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1229 u84 84),Z2339,Z3665⟩,⟨(R u108 Z581 108),Z1503,(R u37 Z2710 37),Z3884⟩,⟨Z794,Z1586,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z3974 u114 114)⟩,⟨(R Z995 u52 52),(R u37 Z1915 37),Z3454,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4085,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1095,(R u120 Z2051 120),Z3530⟩,⟨Z450,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2377,Z3752⟩,⟨Z689,Z1529,(R u120 Z2793 120),Z3922⟩,⟨(R u65 Z849 65),Z1634,Z3317,Z3999⟩⟩,⟨⟨⟨Z261,Z4114,Z261,Z261⟩,(R u7 Z1146 7),Z2170,Z3589⟩,⟨Z493,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2434,Z3791⟩,⟨(R u71 Z736 71),Z1545,(R u120 (R u116 Z2898 116) 120),Z3942⟩,⟨Z882,Z1729,Z3341,Z4020⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4134 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,(R u37 Z2285 37),Z3642⟩,⟨Z546,Z1470,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3854⟩,⟨Z770,Z1566,(R u57 Z3112 57),Z3961⟩,⟨Z940,(R u37 Z1880 37),Z3427,Z4040⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4160 u115 115),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1245 57),Z2345,Z3689⟩,⟨Z602,Z1507,(R u113 (R u101 Z2732 101) 113),Z3898⟩,⟨Z800,Z1591,(R u64 Z3218 64),(R Z3980 u84 84)⟩,⟨Z1028,(R u101 Z1940 101),Z3464,(R Z4059 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1717922 ok1717922)
