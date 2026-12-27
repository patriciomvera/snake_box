import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2478313 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 3342667) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8707709976289488486540) (lf 5839167571) (lf 69826572574823)) (node (node (lf 14027071633) (lf 10200743943) (lf 14027071633) (lf 14027071633)) (lf 16577257623) (lf 68725987057693) (lf 8389566549)) (node (node (lf 2214846491) (lf 131952670539816) (lf 2214846491) (lf 2214846491)) (lf 17114341567) (lf 1859683) (lf 14093884496544902529086)) (node (node (lf 1417381) (lf 138551887888456) (lf 1417381) (lf 1417381)) (lf 128106595147913) (lf 136904835915945) (lf 3326223))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (lf 16040452267) (lf 120960574963908) (lf 8855513644349823500462)) (node (node (lf 1286293) (lf 17046683655) (lf 1286293) (lf 1286293)) (lf 855787295844155546) (lf 139103053717709) (lf 141303956300009)) (node (node (lf 14966579351) (lf 138550008840236) (lf 14966579351) (lf 14966579351)) (lf 96716463925156082222497824) (lf 130307766132963) (lf 141304359002361)) (node (node (lf 31338833174565) (lf 16912449615) (lf 31338833174565) (lf 31338833174565)) (lf 1925327) (lf 1925227) (lf 3277089))) (node (node (node (lf 1207006483456327693) (lf 3457387) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 62125695672337) (lf 6510272537) (lf 132507192107185)) (node (node (lf 84626873552489231146975240) (lf 16644243480) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953559227) (lf 123710025195735) (lf 16980599019)) (node (node (lf 123705863954589) (lf 12885450816) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 108203214755541699262988326) (lf 141303956250817)) (node (node (lf 128104447385737) (lf 16644751446) (lf 128104447385737) (lf 128104447385737)) (lf 15906611405) (lf 68726792478765) (lf 3391789))) (node (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (lf 132504104607889) (lf 16846151899) (lf 974931)) (node (node (lf 102265185861787) (lf 131951865233436) (lf 102265185861787) (lf 102265185861787)) (lf 35738356244527) (lf 6510321697) (lf 141304224768221)) (node (node (lf 8265006124671624741008) (lf 15033172035) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125908377247941) (lf 57731273498665) (lf 3416479)) (node (node (lf 128654538801323) (lf 138553901154406) (lf 128654538801323) (lf 128654538801323)) (lf 62128917192781) (lf 132507057823949) (lf 3440961)))) (node (node (node (node (lf 1220749) (lf 3211601) (lf 1220749) (lf 1220749)) (lf 4228259887) (lf 5839151123) (lf 69826438291503)) (node (node (lf 82814444134824463330082835) (lf 12482723847) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16510140566) (lf 123709890978005) (lf 8523800663)) (node (node (lf 4228112411) (lf 102266124582956) (lf 4228112411) (lf 4228112411)) (lf 12819325087) (lf 7181492323) (lf 115457101795695841518534718)) (node (node (lf 1368103) (lf 14362001487) (lf 1368103) (lf 1368103)) (lf 8560226109437932765320) (lf 132506789388457) (lf 3490067))) (node (node (node (lf 10268844169) (lf 3375461) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 120960574849172) (lf 62129856946281)) (node (node (lf 17044108140563) (lf 102264782405656) (lf 17044108140563) (lf 17044108140563)) (lf 1126004372998013082) (lf 8265136760400524181660) (lf 16712122600)) (node (node (lf 35736342749213) (lf 109963645616186) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238511067168) (lf 130307766132933) (lf 141304358969585)) (node (node (lf 57727649128487) (lf 117661971955796) (lf 57727649128487) (lf 57727649128487)) (lf 5436448837) (lf 15906726115) (lf 3227943))) (node (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 5704851481) (lf 9445818464107210014928)) (node (node (lf 84122707067016) (lf 94568469331996) (lf 84122707067016) (lf 84122707067016)) (lf 16980091067) (lf 123710025162911) (lf 17114816731)) (node (node (lf 88521223381137) (lf 116561118134336) (lf 88521223381137) (lf 88521223381137)) (lf 1613893) (lf 131407277777063) (lf 9482770506747171569856)) (node (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 663631) (lf 68727060930637) (lf 3457327))) (node (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (lf 8855301943827497287824) (lf 9224371956933029675162) (lf 1007667)) (node (node (lf 15944730714125) (lf 94569274638376) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956063) (lf 141302345490653) (lf 141304224653501)) (node (node (lf 3422904355) (lf 2031683) (lf 3422904355) (lf 3422904355)) (lf 56630687899719) (lf 62129454227529) (lf 3383707)) (node (node (lf 33538393350181) (lf 139654083887216) (lf 33538393350181) (lf 33538393350181)) (lf 101553310987325458780586000) (lf 139104127590605) (lf 3547567)))) (node (node (node (node (lf 1613973) (lf 3391829) (lf 1613973) (lf 1613973)) (lf 7449600047) (lf 119861130461395) (lf 140203907735787)) (node (node (lf 46731190509587) (lf 14227767303) (lf 46731190509587) (lf 46731190509587)) (lf 171527639466008) (lf 121510733455517) (lf 16712130775)) (node (node (lf 10805829787) (lf 13892943916) (lf 10805829787) (lf 10805829787)) (lf 17114325151) (lf 128658297356515) (lf 140204578693311)) (node (node (lf 10846892702916925472774) (lf 15301640271) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 647245) (lf 136905372803273) (lf 3424537))) (node (node (node (lf 13490266249) (lf 3506533) (lf 13490266249) (lf 13490266249)) (lf 35737416622121) (lf 999917328870719638) (lf 13577312605488510992464)) (node (node (lf 10671562903) (lf 10201194520) (lf 10671562903) (lf 10671562903)) (lf 68723839311931) (lf 53332690034775) (lf 8389615723)) (node (node (lf 53328528777241) (lf 117660227125306) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744817) (lf 1062977070778040484) (lf 141304358904001)) (node (node (lf 89464347826477860678582308) (lf 131955623329876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7315497029) (lf 16040943787) (lf 3424553))) (node (node (node (lf 253969) (lf 3408241) (lf 253969) (lf 253969)) (lf 132503030849705) (lf 6376087579) (lf 9445818464106941382832)) (node (node (lf 32437673631771) (lf 109961632350236) (lf 32437673631771) (lf 32437673631771)) (lf 12953559197) (lf 8265145767599913156766) (lf 2072701)) (node (node (lf 123708011454621) (lf 126456722931776) (lf 123708011454621) (lf 123708011454621)) (lf 11953868503918762827842) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 32438613270563) (lf 139653010145376) (lf 32438613270563) (lf 32438613270563)) (lf 1712335) (lf 59930162339885) (lf 3309881))) (node (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (lf 12684927125) (lf 53332555816989) (lf 2056439)) (node (node (lf 121508719763613) (lf 109962437656616) (lf 121508719763613) (lf 121508719763613)) (lf 11732696719620923834398) (lf 141302345474209) (lf 1153060609606910140)) (node (node (lf 55528357404707) (lf 13893173320) (lf 55528357404707) (lf 55528357404707)) (lf 126457663258823) (lf 132506789404901) (lf 3195149)) (node (lf 90673421184014633310388236) (lf 132506252353741) (lf 9298240007368016167084) (lf 3162439)))) (node (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (lf 12819243183) (lf 6241820693) (lf 140203907735727)) (node (node (lf 117108525703317) (lf 15435874311) (lf 117108525703317) (lf 117108525703317)) (lf 94905178124558541550600218) (lf 123709890928797) (lf 2089207)) (node (node (lf 10671579287) (lf 125355869110316) (lf 10671579287) (lf 10671579287)) (lf 35738356228145) (lf 107598382910851810972958756) (lf 9445881521099733975230)) (node (node (lf 15503581351) (lf 16107044943) (lf 15503581351) (lf 15503581351)) (lf 1695949) (lf 9150666052579048063176) (lf 3391773))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 26941055115281) (lf 6510272597) (lf 13577312605488242360368)) (node (node (lf 117658348617879) (lf 123155503644696) (lf 117658348617879) (lf 117658348617879)) (lf 35738221912093) (lf 69825498701855) (lf 8523833435)) (node (node (lf 53328528744465) (lf 131953878499386) (lf 53328528744465) (lf 53328528744465)) (lf 1153027620231151792) (lf 1892455) (lf 141304224751809)) (node (node (lf 97318121824421) (lf 123159664394326) (lf 97318121824421) (lf 97318121824421)) (lf 15906513101) (lf 62129722712165) (lf 3195179))) (node (node (node (lf 9961593105864873607174) (lf 3506545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833297) (lf 14832853203) (lf 958563)) (node (node (lf 50031738707987) (lf 117658213859356) (lf 50031738707987) (lf 50031738707987)) (lf 16980091037) (lf 6510338141) (lf 14020088513050138345532)) (node (node (lf 123708011454609) (lf 139650862661696) (lf 123708011454609) (lf 123708011454609)) (lf 13758963909) (lf 9076870067985174806694) (lf 3285391)) (node (node (lf 10994736881380318601250) (lf 138553766936676) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1712209) (lf 132507057873069) (lf 3326271))) (node (node (node (lf 10805715081) (lf 3408255) (lf 10805715081) (lf 10805715081)) (lf 1343636) (lf 68725987057749) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 117659019165736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691405471) (lf 1153045214564941984) (lf 2089087)) (node (node (lf 11611218085) (lf 125357748158536) (lf 11611218085) (lf 11611218085)) (lf 5436416069) (lf 136905372803303) (lf 3211535)) (node (lf 103915728511147) (lf 132505178546321) (lf 9298240007367613317292) (lf 3195211))))) (node (node (node (node (node (lf 1220745) (lf 3457357) (lf 1220745) (lf 1220745)) (lf 8707709974640019669132) (lf 6107603027) (lf 62129856897071)) (node (node (lf 14027202705) (lf 10469212167) (lf 14027202705) (lf 14027202705)) (lf 12752044182) (lf 68725718556749) (lf 7852564565)) (node (node (lf 4228128799) (lf 16644374568) (lf 4228128799) (lf 4228128799)) (lf 140200686117039) (lf 6913040483) (lf 14093884496544902398014)) (node (node (lf 15369347237) (lf 139651399532616) (lf 15369347237) (lf 15369347237)) (lf 128106595131529) (lf 128108608430249) (lf 3490065))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 120960574963860) (lf 9372026984762365821102)) (node (node (lf 14295474325) (lf 85772107743256) (lf 14295474325) (lf 14295474325)) (lf 1126004373065261226) (lf 121510330736797) (lf 140754200477928)) (node (node (lf 14966841503) (lf 139649520484396) (lf 14966841503) (lf 14966841503)) (lf 11806208975238779568176) (lf 128108474425541) (lf 141304359002353)) (node (node (lf 22542605918217) (lf 16913129596) (lf 22542605918217) (lf 22542605918217)) (lf 1925339) (lf 7449960491) (lf 3359011))) (node (node (node (lf 1207006484530069517) (lf 3162479) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 35737416572945) (lf 5839069209) (lf 132507057856721)) (node (node (lf 88520954929289) (lf 138548666662936) (lf 88520954929289) (lf 88520954929289)) (lf 106115557187741) (lf 140202833862875) (lf 16980599003)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 108203214782563847118569510) (lf 141303956119745)) (node (node (lf 792726454291169416) (lf 138552827412566) (lf 792726454291169416) (lf 792726454291169416)) (lf 14832738445) (lf 68727060930661) (lf 3440941))) (node (node (node (lf 113261375897744) (lf 3187075) (lf 113261375897744) (lf 113261375897744)) (lf 8855301943827497320616) (lf 14967070875) (lf 974899)) (node (node (lf 119857371906203) (lf 16644276252) (lf 119857371906203) (lf 119857371906203)) (lf 35738356244511) (lf 6510223393) (lf 141304224768189)) (node (node (lf 8265006124671490523280) (lf 15301640259) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 15369609413) (lf 62129454243913) (lf 3482023)) (node (node (lf 128655344124075) (lf 139653412798566) (lf 128655344124075) (lf 128655344124075)) (lf 62128917192777) (lf 132507057823917) (lf 3473729)))) (node (node (node (node (lf 1351821) (lf 3244369) (lf 1351821) (lf 1351821)) (lf 7449468971) (lf 14430150867) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 12885426183) (lf 1220629) (lf 1220629)) (lf 135252682260630) (lf 139103322218715) (lf 7986798679)) (node (node (lf 6375596059) (lf 105564659515436) (lf 6375596059) (lf 6375596059)) (lf 17114325179) (lf 15504023779) (lf 141304358985951)) (node (node (lf 56627600613411) (lf 14362992726) (lf 56627600613411) (lf 56627600613411)) (lf 1044945627757707400) (lf 136904835899593) (lf 3277079))) (node (node (node (lf 11342585993) (lf 3391845) (lf 11342585993) (lf 11342585993)) (lf 26941189365801) (lf 1761367) (lf 62129856946257)) (node (node (lf 47830433718291) (lf 105563317338136) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 9298167940976811278492) (lf 17181909224)) (node (node (lf 35736342749209) (lf 12482895930) (lf 35736342749209) (lf 35736342749209)) (lf 11806208974138999439392) (lf 130307766132901) (lf 141304358969569)) (node (node (lf 31339370061861) (lf 123159530176596) (lf 31339370061861) (lf 31339370061861)) (lf 7315529805) (lf 16846266603) (lf 3309863))) (node (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526761) (lf 6510157849) (lf 9445818464107210014896)) (node (node (lf 87971199107208) (lf 102265050841116) (lf 87971199107208) (lf 87971199107208)) (lf 103916399599773) (lf 140202833862815) (lf 17114816699)) (node (node (lf 106113677893785) (lf 117660629778496) (lf 106113677893785) (lf 106113677893785)) (lf 55530505183301) (lf 128108608413863) (lf 9482770506746634698944)) (node (node (lf 1044931881915941000) (lf 131956428636256) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 647239) (lf 68727060930605) (lf 3211577))) (node (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (lf 8855301943827363070096) (lf 1810525) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 102265856147496) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705583) (lf 123710025212065) (lf 141304224522429)) (node (node (lf 87650737709102135901454371) (lf 16912449603) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3227913)) (node (node (lf 59926672416781) (lf 16913465468) (lf 59926672416781) (lf 59926672416781)) (lf 101553901350691461298454544) (lf 139104127590573) (lf 3178821)))) (node (node (node (node (lf 1613989) (lf 3424597) (lf 1613989) (lf 1613989)) (lf 91277957943850287122169894) (lf 1744981) (lf 132507192090799)) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 139103053766813) (lf 2040055)) (node (node (lf 10805829783) (lf 116559775957036) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751483038) (lf 1876069) (lf 140203773386943)) (node (node (lf 10847144907794593103878) (lf 15302516836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 745551) (lf 136905372803241) (lf 3522841))) (node (node (node (lf 92919001391241) (lf 3539301) (lf 92919001391241) (lf 92919001391241)) (lf 62125695688745) (lf 1108007568553951382) (lf 13577312605488510992432)) (node (node (lf 118208171548823) (lf 13892780056) (lf 118208171548823) (lf 118208171548823)) (lf 33539064438813) (lf 69825498701915) (lf 8389615707)) (node (node (lf 35736342732817) (lf 123157785346106) (lf 35736342732817) (lf 35736342732817)) (lf 141300197728433) (lf 1044961022799544484) (lf 141304358772929)) (node (node (lf 89464347790445215167578120) (lf 16644735060) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5167947789) (lf 15772442795) (lf 3457321))) (node (node (node (lf 647185) (lf 3441009) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 6107586587) (lf 9445818463007429755056)) (node (node (lf 32437539397651) (lf 10469629980) (lf 32437539397651) (lf 32437539397651)) (lf 16980123837) (lf 9371954918371161129118) (lf 14020088513050675347548)) (node (node (lf 106113677861009) (lf 131954281152576) (lf 106113677861009) (lf 106113677861009)) (lf 11953940561512800755778) (lf 8781695141208057757862) (lf 3195139)) (node (node (lf 58827831877675) (lf 126459138850916) (lf 58827831877675) (lf 58827831877675)) (lf 1695943) (lf 68726792233005) (lf 3326265))) (node (node (node (lf 82209907429036952849055752) (lf 3539325) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12617810068) (lf 68725718605909) (lf 2023651)) (node (node (lf 121508719730829) (lf 11274936360) (lf 121508719730829) (lf 121508719730829)) (lf 11732696719070832476190) (lf 141302345375905) (lf 1153060609606779068)) (node (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 126458200178887) (lf 136904835916005) (lf 3244301)) (node (lf 90673421238057828838834188) (lf 132505178579089) (lf 8855504637150434525356) (lf 3227975)))) (node (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (lf 16040468655) (lf 102762974726246480931749908) (lf 140203773485287)) (node (node (lf 1253525) (lf 16107044871) (lf 1253525) (lf 1253525)) (lf 94905178115550791936065562) (lf 139103322218701) (lf 16577781975)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (lf 35738356228129) (lf 107598678058756990325784612) (lf 9445881521099197104318)) (node (node (lf 126455515512999) (lf 16107823216) (lf 126455515512999) (lf 126455515512999)) (lf 1794253) (lf 9150666052579048063144) (lf 3440925))) (node (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (lf 62125695672361) (lf 5839167561) (lf 13577312604388730732592)) (node (node (lf 1253401) (lf 125354526933016) (lf 1253401) (lf 1253401)) (lf 68723839311917) (lf 69825364451415) (lf 8523833403)) (node (node (lf 53330676293657) (lf 16644522042) (lf 53330676293657) (lf 53330676293657)) (lf 1153027620231151776) (lf 108203214782563847118798918) (lf 141304224686305)) (node (node (lf 128104447402149) (lf 125358687682646) (lf 128104447402149) (lf 128104447402149)) (lf 14832738501) (lf 68727060930667) (lf 3244331))) (node (node (node (lf 1302673) (lf 3539313) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 16846135515) (lf 958515)) (node (node (lf 10404369013426501148690) (lf 123155772080156) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905906333) (lf 53332690051153) (lf 114852565098911132447113276)) (node (node (lf 7084274890716363292816) (lf 13422362691) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 1908841) (lf 3293443)) (node (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 53331750395977) (lf 139104127639781) (lf 3350935))) (node (node (node (lf 11879456905) (lf 3441023) (lf 11879456905) (lf 11879456905)) (lf 12617810068) (lf 53332555767837) (lf 1859795)) (node (node (lf 8117414155484147122316) (lf 123156577386536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 140200686117051) (lf 9445746397716005126304) (lf 69826975227967)) (node (node (lf 1384613) (lf 126457259802696) (lf 1384613) (lf 1384613)) (lf 44535120437257) (lf 132506789404873) (lf 3244303)) (node (lf 103915728511117) (lf 132506252353681) (lf 1957999) (lf 3244363))))) (node (node (node (node (node (lf 1351817) (lf 3490125) (lf 1351817) (lf 1351817)) (lf 8707709976289488437388) (lf 5704933395) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 11274616839) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16510337190) (lf 68725718556701) (lf 2023543)) (node (node (lf 6375612447) (lf 138549740404776) (lf 6375612447) (lf 6375612447)) (lf 140200686117023) (lf 7181475939) (lf 14093884496544365527102)) (node (node (lf 15369347237) (lf 14227767375) (lf 15369347237) (lf 15369347237)) (lf 1044949476249747652) (lf 136905372803301) (lf 3358995))) (node (node (node (lf 9740205143287027277830) (lf 3490145) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 16040452263) (lf 117112082825364) (lf 9372022478413690945710)) (node (node (lf 1745045) (lf 92369177608216) (lf 1745045) (lf 1745045)) (lf 1126004373065261210) (lf 139103053717661) (lf 140754200477928)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (lf 11806208975238779568160) (lf 130307497681093) (lf 141304359002337)) (node (node (lf 31339370061863) (lf 17046683727) (lf 31339370061863) (lf 31339370061863)) (lf 128657491869900) (lf 109412288176133265261609002) (lf 3309861))) (node (node (node (lf 11611021453) (lf 3211631) (lf 11611021453) (lf 11611021453)) (lf 62126769446953) (lf 6510256201) (lf 132507057856689)) (node (node (lf 720660063086346376) (lf 139648178307096) (lf 720660063086346376) (lf 720660063086346376)) (lf 12685107373) (lf 123710025195679) (lf 16980598971)) (node (node (lf 123705863954585) (lf 12885549120) (lf 123705863954585) (lf 123705863954585)) (lf 680003) (lf 128108608643271) (lf 141303419248833)) (node (node (lf 1044931881915957412) (lf 139652339056726) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 8707854109071898083468) (lf 62129722662989) (lf 3457325))) (node (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 14698569883) (lf 1007715)) (node (node (lf 119859250970779) (lf 138548935098396) (lf 119859250970779) (lf 119859250970779)) (lf 69823350956091) (lf 12986944728738600452128) (lf 139105067180221)) (node (node (lf 2617548835) (lf 15435874371) (lf 2617548835) (lf 2617548835)) (lf 15369674949) (lf 62129454243881) (lf 3514795)) (node (node (lf 1417261) (lf 16644964464) (lf 1417261) (lf 1417261)) (lf 62127843385361) (lf 139104396091597) (lf 3506497)))) (node (node (node (node (lf 1613965) (lf 3293521) (lf 1613965) (lf 1613965)) (lf 4228243495) (lf 14698586323) (lf 110621361574202983892762670)) (node (node (lf 15944596496403) (lf 13422362631) (lf 15944596496403) (lf 15944596496403)) (lf 135252682260630) (lf 123709890977949) (lf 17114800375)) (node (node (lf 4228112407) (lf 109962706092076) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 15772459235) (lf 141304358756543)) (node (node (lf 56628003282983) (lf 15033172047) (lf 56628003282983) (lf 56628003282983)) (lf 1044949476249747592) (lf 136904835899561) (lf 3375385))) (node (node (node (lf 11342651529) (lf 3424613) (lf 11342651529) (lf 11342651529)) (lf 35737416622125) (lf 6376054855) (lf 62129856716849)) (node (node (lf 47830836387863) (lf 10201096216) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026797) (lf 9298154428528259072156) (lf 2056315)) (node (node (lf 53330676293663) (lf 13893058618) (lf 53330676293663) (lf 53330676293663)) (lf 106115691421873) (lf 130307497435301) (lf 141304358969537)) (node (node (lf 26940786647049) (lf 125358553464916) (lf 26940786647049) (lf 26940786647049)) (lf 5436448781) (lf 15906726059) (lf 3326247))) (node (node (node (lf 11611119757) (lf 3342703) (lf 11611119757) (lf 11611119757)) (lf 132503030849709) (lf 1549291054145536024) (lf 8892402629997261095088)) (node (node (lf 87971199090824) (lf 105563585773596) (lf 87971199090824) (lf 87971199090824)) (lf 139100906021021) (lf 140202699612375) (lf 16846250171)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 55531042054213) (lf 131407143526567) (lf 9482770504547611443392)) (node (node (lf 1400875) (lf 16644833376) (lf 1400875) (lf 1400875)) (lf 778319) (lf 68726792429645) (lf 3227961))) (node (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (lf 3959840803) (lf 53332555817045) (lf 811059)) (node (node (lf 85837127663781805736280076) (lf 105564391079976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216705567) (lf 141302345490593) (lf 139104127525053)) (node (node (lf 1351717) (lf 17046683715) (lf 1351717) (lf 1351717)) (lf 127008023060679) (lf 57731139051561) (lf 3326217)) (node (node (lf 59927477723173) (lf 17047683198) (lf 59927477723173) (lf 59927477723173)) (lf 123709085556937) (lf 130307497500845) (lf 3227973)))) (node (node (node (node (lf 882795696851353736) (lf 3490133) (lf 882795696851353736) (lf 882795696851353736)) (lf 11879702699) (lf 46734814781461) (lf 140203907735783)) (node (node (lf 10537345173) (lf 15033171975) (lf 10537345173) (lf 10537345173)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 17114783975)) (node (node (lf 12819112095) (lf 117659287601196) (lf 12819112095) (lf 12819112095)) (lf 1581121) (lf 107598678076773038304280644) (lf 9445881521099734106334)) (node (node (lf 11745435815) (lf 15435874383) (lf 11745435815) (lf 11745435815)) (lf 876623) (lf 132506789159081) (lf 3195163))) (node (node (node (lf 110511187435657) (lf 3359079) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446959) (lf 1108003719927611542) (lf 111225344864161882050265136)) (node (node (lf 14429659287) (lf 116558433779736) (lf 14429659287) (lf 14429659287)) (lf 68723570860077) (lf 53332690034719) (lf 8389615675)) (node (node (lf 53330676293661) (lf 125356808634426) (lf 53330676293661) (lf 53330676293661)) (lf 141300197728417) (lf 1062975421309026468) (lf 141304224751857)) (node (node (lf 89464347826477860678582280) (lf 138552693194836) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 100344827939109294114897932) (lf 9224444023324234498218) (lf 3522857))) (node (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 974965)) (node (node (lf 50031738724379) (lf 13892812828) (lf 50031738724379) (lf 50031738724379)) (lf 12684992669) (lf 9371950412022486253726) (lf 14020088513050675347516)) (node (node (lf 123705863905425) (lf 16644571200) (lf 123705863905425) (lf 123705863905425)) (lf 117111747322053) (lf 9076843046387410583718) (lf 3227907)) (node (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 1827023) (lf 132507057873125) (lf 3359035))) (node (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (lf 1540260) (lf 51133398294557) (lf 2023635)) (node (node (lf 6936696433977169445004) (lf 13892911144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575611) (lf 1153045214564942032) (lf 1139548160517701820)) (node (node (lf 1315075283132653602) (lf 117661166649416) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1646665) (lf 128108608659657) (lf 3326221)) (node (lf 90673421238059478307602444) (lf 132506252353737) (lf 9298240007368015970476) (lf 3342663)))) (node (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (lf 11745452199) (lf 121510330785989) (lf 140203773485231)) (node (node (lf 14295441557) (lf 2031623) (lf 14295441557) (lf 14295441557)) (lf 94905178124557991190806554) (lf 123709890863261) (lf 2023655)) (node (node (lf 14966579355) (lf 131952938975276) (lf 14966579355) (lf 14966579355)) (lf 35738356162593) (lf 107598678076771388835266596) (lf 9445881518900173848766)) (node (node (lf 1384489) (lf 2031695) (lf 1384489) (lf 1384489)) (lf 1925325) (lf 8855486620552901755048) (lf 3522845))) (node (node (node (lf 24740957921293) (lf 3539303) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 5839167513) (lf 132507192107241)) (node (node (lf 2214797321) (lf 126454038577176) (lf 2214797321) (lf 2214797321)) (lf 68723839311901) (lf 69825364418591) (lf 8255135803)) (node (node (lf 87046200935750735069642768) (lf 138550948364346) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1153027620231053472) (lf 108203214782563847118798886) (lf 141304224555201)) (node (node (lf 97318121824393) (lf 126458199326806) (lf 97318121824393) (lf 97318121824393)) (lf 15906480325) (lf 68726792478821) (lf 3309867))) (node (node (node (lf 1433745) (lf 3359091) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 14832853147) (lf 1007735)) (node (node (lf 102815008792731) (lf 125354795368476) (lf 102815008792731) (lf 102815008792731)) (lf 9298023808194401632412) (lf 6510338129) (lf 14020088509751603462204)) (node (node (lf 8265006124671624773784) (lf 14227767363) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14295834821) (lf 62129454243941) (lf 3326211)) (node (node (lf 129205167038635) (lf 131956831289446) (lf 129205167038635) (lf 129205167038635)) (lf 62127843418185) (lf 130307900350637) (lf 3375425))) (node (node (node (lf 14026940553) (lf 3473791) (lf 14026940553) (lf 14026940553)) (lf 12617810068) (lf 68725987057741) (lf 137455464104146)) (node (node (lf 8117414157133615890572) (lf 125355600674856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12953575599) (lf 1153045214564843680) (lf 69826438225983)) (node (node (lf 15369314469) (lf 131954818023496) (lf 15369314469) (lf 15369314469)) (lf 5436416009) (lf 132506789404841) (lf 3260687)) (node (lf 8707709976289488486564) (lf 8855446076609906966728) (lf 62129856929895) (lf 3260747))))) (node (node (node (node (node (lf 1613961) (lf 3178833) (lf 1613961) (lf 1613961)) (lf 1433647) (lf 6107619411) (lf 69826438324327)) (node (node (lf 1812127763) (lf 11543085063) (lf 1812127763) (lf 1812127763)) (lf 16510337174) (lf 68725718491165) (lf 8523800679)) (node (node (lf 2080595991) (lf 139649252048936) (lf 2080595991) (lf 2080595991)) (lf 12819325103) (lf 6778806307) (lf 14093884494345342271550)) (node (node (lf 1876133) (lf 14228774996) (lf 1876133) (lf 1876133)) (lf 936859236700815496) (lf 132506789388489) (lf 3391763))) (node (node (node (lf 9740205152083120300038) (lf 3514795) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16040583343) (lf 990909030104334484) (lf 1974385)) (node (node (lf 1237015) (lf 94568200896536) (lf 1237015) (lf 1237015)) (lf 1126003273486385306) (lf 139103053652125) (lf 17181909238)) (node (node (lf 18144022470681) (lf 12482797626) (lf 18144022470681) (lf 18144022470681)) (lf 11806208975238779502624) (lf 130307497681061) (lf 141304359002305)) (node (node (lf 26940786663433) (lf 17047347326) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 16040960235) (lf 3211559))) (node (node (node (lf 13758505101) (lf 3244399) (lf 13758505101) (lf 13758505101)) (lf 62125695639569) (lf 6510256153) (lf 132507057660081)) (node (node (lf 87971199107220) (lf 92369446043676) (lf 87971199107220) (lf 87971199107220)) (lf 12685107357) (lf 140202833862871) (lf 17114816747)) (node (node (lf 123708011454623) (lf 13893107776) (lf 123708011454623) (lf 123708011454623)) (lf 811075) (lf 128108608643239) (lf 9482770506747171700960)) (node (node (lf 1044928033423917192) (lf 125359358771296) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1695823) (lf 62129722662957) (lf 3522861))) (node (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (lf 8855301943827497320592) (lf 16846119067) (lf 1007699)) (node (node (lf 1286173) (lf 139648446742556) (lf 1286173) (lf 1286173)) (lf 69823350956079) (lf 123710025212113) (lf 141304224653533)) (node (node (lf 2886000675) (lf 16107044931) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 57731273269289) (lf 3547567)) (node (node (lf 26941055131685) (lf 138554572243056) (lf 26941055131685) (lf 26941055131685)) (lf 62128917192721) (lf 132507057627309) (lf 3522881)))) (node (node (node (node (lf 1351829) (lf 3342673) (lf 1351829) (lf 1351829)) (lf 7449468967) (lf 14698602707) (lf 132507192090855)) (node (node (lf 46730922074131) (lf 1695751) (lf 46730922074131) (lf 46730922074131)) (lf 35737953443865) (lf 139103053766869) (lf 16712130791)) (node (node (lf 6375858207) (lf 11543371820) (lf 6375858207) (lf 6375858207)) (lf 17114325167) (lf 15772475619) (lf 140204578824415)) (node (node (lf 56628003266595) (lf 15034081376) (lf 56628003266595) (lf 56628003266595)) (lf 1044949476249731208) (lf 128108474212521) (lf 3408153))) (node (node (node (lf 13490135177) (lf 3457381) (lf 13490135177) (lf 13490135177)) (lf 62125695688749) (lf 1108007568553951430) (lf 62129722499121)) (node (node (lf 10256777031044682629126) (lf 109961363914776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35738222026781) (lf 1826911) (lf 8523849851)) (node (node (lf 35736342732825) (lf 116560715481146) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744829) (lf 1062977070778040516) (lf 141304358904033)) (node (node (lf 89462576903014139050622984) (lf 126458065109076) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 6241755205) (lf 16846282987) (lf 3408169))) (node (node (node (lf 112711552966797) (lf 3375473) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 1794139) (lf 9445818464107209818288)) (node (node (lf 1269787) (lf 10469531676) (lf 1269787) (lf 1269787)) (lf 12953559213) (lf 140202699579551) (lf 16846119099)) (node (node (lf 123705863938193) (lf 125357211287616) (lf 123705863938193) (lf 123705863938193)) (lf 55531042086981) (lf 9076870068535266394310) (lf 3162371)) (node (node (lf 32438747504683) (lf 138553498501216) (lf 32438747504683) (lf 32438747504683)) (lf 909391) (lf 68726792429613) (lf 3277113))) (node (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (lf 3959840787) (lf 68725987057755) (lf 111830139851395718072385586)) (node (node (lf 85837127663781805736230924) (lf 11274838056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11732417495893935505438) (lf 123709890896033) (lf 1153060609606910172)) (node (node (lf 55528088969251) (lf 13422420040) (lf 55528088969251) (lf 55528088969251)) (lf 117661570236615) (lf 62129453998121) (lf 3178765)) (node (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 132505178579145) (lf 139104127393965) (lf 3342661)))) (node (node (node (node (lf 73735) (lf 3227993) (lf 73735) (lf 73735)) (lf 11879702695) (lf 6241820741) (lf 132507192058031)) (node (node (lf 10537345173) (lf 15301640199) (lf 10537345173) (lf 10537345173)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 17114783959)) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (lf 35738356260921) (lf 107598678076773038304280612) (lf 9445881521099734106302)) (node (node (lf 15503532199) (lf 15436734566) (lf 15503532199) (lf 15503532199)) (lf 12175328519692063703106) (lf 136904835670185) (lf 3375389))) (node (node (node (lf 110512261177481) (lf 3408231) (lf 110512261177481) (lf 110512261177481)) (lf 35737416605737) (lf 1108007568553853078) (lf 13577312605488510795824)) (node (node (lf 14429708439) (lf 117657945423896) (lf 14429708439) (lf 14429708439)) (lf 68723570860061) (lf 69825498701911) (lf 8523833451)) (node (node (lf 35736342700049) (lf 126456320278586) (lf 35736342700049) (lf 35736342700049)) (lf 869299194305052832) (lf 1062977070777794724) (lf 141304224751841)) (node (node (lf 89464347826477860678565896) (lf 139652204838996) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14832771277) (lf 1941613) (lf 3162411))) (node (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (lf 132504104607917) (lf 14967087323) (lf 1007733)) (node (node (lf 50029859659795) (lf 116558702215196) (lf 50029859659795) (lf 50029859659795)) (lf 16980091053) (lf 1843297) (lf 14020088513050675216444)) (node (node (lf 123708011454617) (lf 138551351017536) (lf 123708011454617) (lf 123708011454617)) (lf 125907840344261) (lf 9076870068535266164902) (lf 3252619)) (node (node (lf 10994736874783114616866) (lf 16644866148) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1958095) (lf 139104396091627) (lf 3277119))) (node (node (node (lf 11879456909) (lf 3383707) (lf 11879456909) (lf 11879456909)) (lf 1540244) (lf 68725718605853) (lf 2056419)) (node (node (lf 8117288054694580748428) (lf 116559507521576) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115691405487) (lf 1013431976714698912) (lf 1153060608667254972)) (node (node (lf 11611218085) (lf 123158724870216) (lf 11611218085) (lf 11611218085)) (lf 5436416071) (lf 128108608659625) (lf 3162383)) (node (lf 97318390292645) (lf 123709085524113) (lf 9298226494919463764140) (lf 3162443)))) (node (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 121510330785941) (lf 140203773452463)) (node (node (lf 14295441557) (lf 16912449543) (lf 14295441557) (lf 14295441557)) (lf 138001528627387) (lf 139103322218653) (lf 2023639)) (node (node (lf 12819095703) (lf 16644407340) (lf 12819095703) (lf 12819095703)) (lf 35738222010417) (lf 107598678076773038304034852) (lf 9408965512754617893054)) (node (node (lf 26940786663461) (lf 2031823) (lf 26940786663461) (lf 26940786663461)) (lf 1794255) (lf 9150634525732254580904) (lf 3178785))) (node (node (node (lf 42334217805837) (lf 3359083) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446957) (lf 6510272585) (lf 141303419363565)) (node (node (lf 3825475609) (lf 131951596797976) (lf 3825475609) (lf 3825475609)) (lf 68723570745373) (lf 105784551419033653416149022) (lf 17114833147)) (node (node (lf 87046201075363972919787536) (lf 139650460008506) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1153027620096835744) (lf 108202919607636519910162470) (lf 141303956250849)) (node (node (lf 128104447402121) (lf 131955757547606) (lf 128104447402121) (lf 128104447402121)) (lf 13758931085) (lf 59930565189677) (lf 3326251))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (lf 132503030800529) (lf 14967070931) (lf 974947)) (node (node (lf 120409073885339) (lf 126454307012636) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 6510321745) (lf 141304224768237)) (node (node (lf 8265006124671624773776) (lf 14362001475) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 15369576645) (lf 57731273498697) (lf 3350935)) (node (node (lf 102266259734699) (lf 16644882534) (lf 102266259734699) (lf 102266259734699)) (lf 44535388905489) (lf 139104127639725) (lf 3408193))) (node (node (node (lf 11879587985) (lf 3539327) (lf 11879587985) (lf 11879587985)) (lf 12819161239) (lf 53332555702301) (lf 8389566565)) (node (node (lf 1302559) (lf 126455112319016) (lf 1302559) (lf 1302559)) (lf 12953575583) (lf 1153045214430625952) (lf 14093884496544902529118)) (node (node (lf 15369314469) (lf 16644636744) (lf 15369314469) (lf 15369314469)) (lf 128106595147973) (lf 136904835915977) (lf 3293455)) (node (lf 8707655931444491223180) (lf 8855446076609906966672) (lf 69826572574827) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p2478313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28a60a28a28968f02d41444b458a161a6c1b685750aa92d0e56786d490d32864191482b8cfe20ac4348b418a2e199436a4ab58cfe2ad259fc67d0552103408c80e2967b16143a086a4967704ec52b86d49663123c5984b3982a6096c19e4b37858209d23a8c071036206dc10680590eee1d443cf8807027a008c1f44b3580b20bcc599c77d10921f5a1b0c36108412cc6206842694bf0b4c52f4b2f8a160d6c2ba8532965b05fc595c3650a652ca61af8388964f1b0c297835707492c863088b20964b0e14591c00707192c862eb8648963f183c287854e963b1304207842e96370d7c1c54b198162018a58bc40d08412c56128806296271754286852e962302742124b0f85a61bca586c26104a6018a585c5d70bca0e923fbc07f0436018a1a9c3530fee218c3f54b098ea21fdc1cb4b078c0212dc3824b0584922c0e1f3863a95a30dcc2c1836e8e0f1abc36a41638dee1bcc2eb85e515a105760ae805b02c51c16383865d0e092c0635d829495ff198c3348702902721844094aaf82262aba57ec6690dad2bee1ad852e95f3100c239841a95ef18043184a5f8e4e297a57aca9b0c752bce2e787c495e31fe41cb4aef858a0a92576c7210de52bae156893c95d30b6413b4ae78d320a1a572c72515c7131c34b871895c319e42194adf894a0be6205842285ef0bdc17c4add896e1c0a56dc2cd0de52b66185828695af165c3554ad58b221a8a569c2df064d2b4636183a4959f1c0c538c3bf10cd20d65388834959b0bd41434acb832a018a564c68d0e421a8a563c6930d512b16285852e8f3321ac3cc4ac389ea13fc08b815a95830ef41dd86ee957f0b5c13a4abd8d7e1bba55dcab10d512ae636582a8956f0db434d8434956b1abc2e786d495671ad436b4ab18d1e1a441b94aaf89e6057a556c2870ce20a923e2c1f50f8a1b52555c85710dd2aa61ad853285f30be40314aa3832a2a8a553c219154b04540314aa385fa0a0a550c3d107a60e323cec7670f391f1643788570f892a7e1278062953b18ec28f8a9b90a22a66435882a952f0afc159893c8f87173c0fa87c30a3d2a5634b84328f2b21943ca47c190d61f0250fca1f10552a4e2f586f08f7321943dc4a91943e1e62547c597151b1cd43554a8b8e6e1aaa544c7390d552a1e1fa84fe8f871f0c416c86110592a164d589b70e5626ca541c17d038d2a0612e865090eb195c32a8875064528d62ed8a348403080453fc6930d4d29f634785730d4529ee2c686aa94f320e41934a77823a038a53ac09f04ed29ce34886a694e321dc4274a6f8c0617f4536c059072e1de4535c8650ff129a61d184aa94cf0a14144811f017129963f3832a94c712642114a618b0a1a8a52fc6bf0de1297634686a494b7125c2114a5794320caa100c201130219fc4bc818714ad2096413882494b3102c21a4a5784022604340897314ab029413c4a53942e2142528c6330dfe293e1df884e948f060c13a4a31855609d243ac701107328c443a476990c220e2100c769149e250c100818704ea0b244bf89290e420b944c14769949e250c52389770ed2260c390897e949f1ce44bf4a4985a609da523c73712fd1da64bf8a490402195c32a87350d2225f4354857312f6180438088750ed21f745234a4992ea29244bf4a4d813e292e0c382789493195c32a84b70e0621d43b487dd04021cd44be8a478ec20aac16b82d9121a234411f8135064d1d860c382748403196432b865512f21a0c4bf89730e6a1c8439b873912fa260c4bb8943040219d42058a3712ea12dc13e88af013e09dc13c86eb05ae0b240b68429121a24a41a485c705ca146438185b390520efe43b887484fb11044ba420192f225fc341897304fa22bc349820084fb027c21184250dd6004c13e4201877e25e44bf873912861cdc4bb813b0e42260c39a897d0cae19542d989f305560b5c486823f064e1f743ef87690ec221d441587010e061804100897a948b20e4430887a8b670b7c17282851252065c36282c9054619f42d98510877f25fc39c89430e6e25dc09d873512fa23c4122828f077e0cac521c2ab148309d42a3c00f04ed0efe3ef876110561f743b4887512f225fc39c89430e42260c39a86570caa1aa42ce82010e060b7c17282851252151c10fc6c50cf908064bf86a9146e1cdc4bb872113061cd44be87390d0625cc32c8971095e12dc4ba8433085e02dc2a58545050a19f437186c10d861b1436f86e104ea0e94189842102da0efc10c821f0692080428c85c7121928fe28585770aa128f63008632947704bc1954a39881610ca51bc55b0d5128d62f483a49467103433e4a3190ee1f7242ec40b085d19be33786d710ba21dc4334a2f82fa28b604d82789457121436b4a2982aa018a513c0a304f51e063fa875f80b21d7c3c04a258bc620560c185308ecb1d9440a4a238b261a9250ec13b1439288650c8324943f21ac3ef4a1d864a286e36b8a198fbe285e4358868942b0fec27d4a13813e28460c08278941f03842344a0d9052282e43b8834941321843f04a0781d6034c0688757800201643a988650ef11d5600087570ea9281642b882e8fcf1d9c3f34a038622018a408c86b1021280600083970eaa217c3fd49ff85a61bc24fec6b50da927ee1fd825f0ca127e634c871493ef05dc13a49f5829e050403149f382f609d24f8c35b0841) (ReplayFast.packedGroup 6 0x154260ec99f183930be25984b914d930b6011856f036d30ae34d855b0ade153c1b6897e9853028413d4c27809a03f211cc239007a07d2612c7390e422562425c5c716bd182e02c884b0c15308e2bf897498430f845364c1f86ce10c260ec6f30dee1b0436185ef07492e1e3478b8681cb039407c4c1b86da153c60cc67b085d1ff611b87fc982f0efc3804c15888e25da609c7390e6e2532608c1cf0ead303e11d863a981b18ec3d8885296bb05cc3418b5c981708fc31d4c099812232415688ca98130abc15c8908980f15e43514bd780b609925d5c173036d2bc6240813501d52b4633c842295770fec39784fe957308d42dd8a6c95631d7c41148778c36143c2da486b85060a1c34e819a90cb1b3c2344863886210cc34d837090bf143433e485786162ae242ac03507f20212421c35507da12541e2484187820ef4213483f861620ee36582a2904f00ac042482191fa170c480481b8dba1b5423b84870d621fea40cc6790849154e2a986730aad1d460818750902f0f4c55d480d8d862eaa402c3d315a11f6e1e98ab086e70f4c1b9436f87a60dba1b8c3d306e10dae1e5834306d51d763ed875c8fb31f6c3ec47d38fb61f4a3dfc7db0f7d1eb63ed87ac8eeb1f6c3ba476d8fb61db21cbc821072d01664108058800320840004803904220323ffc85f102d1f3642f87cc8f53217c3d447f390be1fca3f8c86515e11d4e43287528ee321943b8477790c61dda3f4c86310851ede43187b68f93218c3f847b58fd21ed23e3c7e90f8d1dee435877a8f0b209c3c24783904e1e0a3bfc8270efd01ce41380728f0f215c3c343b590ae0ed2109c85704251e8e42b88548f13215c41d45a590ee169222ac87708a905ae43b816a811321dc04445a5907e16923c3c8410b49115640c84548f0b206c22a43b590060ed23c1c80507690e5e3ff839684271f24109416b8f4605aa044c78501111dfe3c480888ef71e1c04440738f0601ca02cc77f00b11dde3bb80588eb71dec02c40018eb600023aec75d00011d461e48750940f0acc5034bd197a22f5a3e1c67f0f851fe61e787f896bf1a0c5af4bab881a2eaa590c72316412abe0408aae95f31a0457c41938036064a0c8c01b0321182e1e7860a8c1b0f3c30644bf879a12fa1a8c34106a1009e00b8026804b005c012436b803a0daa1f4c3c907d10fae1e483ea815f00640574bc587ae2f12424c30b10912e8639f8ba08fef0f5c3fb43ff87a20ffa1fec3d107f918861eb862089a70f54269462387ae188a26ac3d509a913461ea84d08c4b0f5c3124bc184422f025ffc3d507a22ffa602c6010a0614f2601c69b06da153a3bec77d00b1212634c86cb0e3d08ce380863304661bfc319810f048e0bbe42482ee94d712fc1cb8a6b10391d4e3a98000980300ac0e14bff89ee263a3eac8770fa92a9e03f8aa697fb0fd427a424d84b2093403147f9872e182c3fc886510892fee37f8bf9895e10ba5fbc69f016e0a1a5fac4c70e3d2fce05a843097e31b340ee82a297df184438b4bed8d9a16b41514beb897a12ec5364be9869a145221bc43700b11e7e2fd8558886f1ddc431879e816702cc2648431886219d421b4be78d5e1b5a5f2c69b06da10da256c399073e12b21a9c353072d2cce58487ea90932ccc02c477d90921df222ec45b08ba0a925f1c933127e12dc4984be18bce193a5efc0e709592f7630885d90c9d2b8634b84c715c21c625edc36d085d2b2e143828501622b2a5ecc19505092f5e32886530782169c1d24bd588b2115c21743b787760edc1c24bd385fe0bf40314a9f84b62a7a2d7c6990e361c641eb85af050a065c3104a03861e280a38ec0b501951c6e38e86710e352f461eb83d10ca12f3e2e785cb13a92f3600280c497970f8c31d4bc98a16153a5e3c5870a5d2a0e0188a82978b142c286862497871a7c33e4bc18b6207820e4c03703912efe35787028e9f218c3a780008fdb217c3f6476b90be1daa5dec30b0e2d2eee21a8437081e134a5dcc59315192ede35a8bb589021b5a400c801072d2ece349828695fb196c57e4bb1858a09ea5d7c6a90d4e16443a5482b90d620aa5d6c73714fd2eae2478468975312642144aa585120a1c1118aa4974f001413d46698cfe19a433686db174b20bc28b4ba38b2e00e41c54ba18b221aaa5b2c34d16c92e7e3a186a69733164c2c68b9913d12e7636a8b9b94a618ea5ccc5c313b52e5e417851495571b4c417caab105d2e56167827490c319fc3c9c5c30da91e4643087908ecf1d9c3c947798ef201625c9c0a5136d2e461b48b8f8a0614ea5c6c09f171705ec13c46e3814609da2a3c5470dc609d25c4c11d01c92e1e2bf86a2970b060449147b3814209da2a3c5470dc71afc37186710d4e27b23b1c7630f652e0e16f8b8183120a125bfc059100e218c3bb4b7d832e0a125bdc67116f31ce43524b77941206da3d8c8610f612dd60be827496e7060c13d4b718e6a288a5b7c73713a12db60db8329141328243d84b69855e2da25b5c17b14591fee3fd839696d304bc1924b6795321eba5b2c5030a292d8e007827496c3165c3544b5f869a15a428f4b5d8a06171c28b4b5b816a0a1a5acc04f01f92d5e06181c28ffb0ab41914759872e1d643fe4b55831215025a9c04f04092d4610e81e2969f04640724b4d86be14ca5a5ca090f212d2636d86650a2d)) (q (ReplayFast.packedGroup 6 0xb4c16c88cc995f0f241e78638995309b43aa4139827232a2236c40308da12cc22a4cad820604143814cab879e0f3437f4ca98042091c1f3807283171aec25c818a85d71aec17586050e01329e1378752994311d428f834f0fe102a605489051942240a652c18104e5328634988f7114a32843534ca385b22902650c737193f111c47d47ab85ca3162054c0a9136a230c4f586930f56279c6138c9d8b221aa2649c6930e821a9a648c2ff16191eae349893d136a1a9c46187ab13de1cac3d34c8f8116292a645c0a111c91eae3d5823b048a24844ab8c81859e31d60c082748f571a4c46187ab12ae0a3c5e38c4513c230e4613c44913012f1e15582ad14a309d40c089208f57230c3a187a7888e273a372c58b0d511b7e3d481928153320405444cd8c021a1c37f44758b72141428b444f8bfe16e4319418b85da1c0a054c8c1136602a40c5844f13c90d5e1ab8bc6889f11244bf8447150e27320b1c99f02c5062e054893b133e23044d984750cee1b043618547074a290415582d305ae0b643728955123e238c147824505ca31145b489df0fbe1f8c3e08a990f4611244bf844f13ae1a0c2b585c702e618ec0fa818b0a3d11d64ce889d12d21bcc37782ab05a60b5c16c85b712aa247c471828f048a04bc049832b0fbe1f843f187990f822a643d887a3099a275c341856b02e618cc11c81f503de145c0d8820f007e07440e985030326281c3d384750fe113364aa82450de60aac097828f06561f8c3d18c930dde16dc4cf85e90bb60e9436f89df0aca311431989ed0bf61c542668c8c8dbf255414782451926142c647867c815302a46418954889f0d5c2ba852e84d315943008a50815323044d980a913ca1cec64a418b80760d241ec83c481532304147893b133a22744d98969048a062c4eb86830ad609a448f82ad1916171c0b987df0fc21f8c3f287c115321ec43d181f503de145c0d8863b075a01b40e881cf0cda19ac28181930f4e1eac3b8875300b2010404680a884d3062c4eb856b048a189c460828f062a24ec4cf89b305ae309c47182af025e324c19587dd0fc20efc3d8844912fe113c33b86790d5a1afc36086c30a8e1b7c3a683a505ca0fb4648826918ea15642fd87010e0a1a24257842f138131d61b684f7138212bc63a4269831206640d881e302da07f4101807704d1326e34489c0889f091414782af025e0cac3f187a30fbe2a643ee87d503ca15ac341899f133a22744b486f50b6e177c2f78633074a113c22389cd0e4a27b417286bb0bfe1814647867d0a02145c28a816f069e20043df875d03ae09bc14a4c97869e29b2644ca4f0c65309e16b80a1184d062e12288c1051e24ec4d98c89123e0ab40c5844912fe15d464b4c99889225fa593c6c10bb61bd20c5c9b31182062c0b68245055a0a3c59386e90a62142c64b4b27936623040c5816d051e09141568b27192f277c62289ed0e4a325622389cc964f09ec2858527802214ca0c5c28f048a0ab46498c8b0fc21ec4616897f164e15d44ef8c450316151c47182d90a4e1bd2649c6990d3a27b4648cc4513bd2c9e59386e905b2238c0c589df0a1630ea0c5c093025e091464587e10f621f7c3cc82ad051e267444e89690aca31140db81b113da00840c6818b0e4a3242593c28f048a322c3f087b1185a25fc4cf85270dea19dc3608b268a4f091464587e10f621f7c3e08799055a0a3c4cf899d113a25a42db86df0bd2176c0f783a503a2073c647867d0a16149c4ef827b0aca311404580a1036e27b447180210e4a04bc648c9cd08f6281a647c40f191b10f44e04c8b855a0a3c3fe832b05ca04ec4f687251399322616b81830bd609ec37a8677190f004429a4c8198263202642c2e516d1320e1698a40990324bc45a8c8114fd2cce599835099031a4c39c87370e421cd44a489ab136e26c4147813b05ca091419487dd077e31644d78c3918ff112c4b9477f8312029c14640a981a602a43bf47738fda1dca63ec6930d4931ee4a383a498d331a421a4c7985ce0ba43ad4c779612201a609cc1314fd31d6344870298e71aec1728adc98e305cc28b4c6f8b4e188261ac13b025e236a609cc350e6e1cd46098c4f888e272a609c737186a304c2238932982730d462784471825316e62d828898db05cc2e3851718d72a6c3194c69816e134c2174c4f8d26313c61a4c678b160d7e1af853698cb1aec56e4c638a1615cc2984c61855609da62fc18914cd31560c38b4c989f31546274c5d850e316e111819a98a7111c4e44c4f8e421cdc62982450e421cdc62787dd088e0efc4e889c918b31aec61b4c558e6e312c62a844702da271c0b98c57957e245a62ac73718aa1aa42bf8c1498ab0a3c12287210e6e008c2b781b70ec61f8c6278c5385ca314622389d0989f0a3c39b832306522da4155813b189b1ecc46d4c4b8ae61aa2624c54f0aaa08943114a9d8476171c1f18a9c8437086c3104c478b6e17ec3194c458d760b94621c323107230da61aca7f11521ce439088ab118a1aec1728c34988310e445b4c3f8a72066a61ac7390e6a1c8439b8c3f115622fc12288c511721a4c3008565186e21f43d186390c660f8c45786a90b1622ec2e38c34987f1cdc45c8693117a30e461ec445115d30ee0c3853095bb1a2456e4c398afe1aa261bc6870c021c0261ac8a71867060455f4c318afe) (ReplayFast.packedGroup 6 0x24226dac17b038936ce0bb8abe9b23364461c89289b63065c1444c139826318a6c8cd9114fe1cd449c8c83124a2eb449985370d52156c2b98581126a23ac14788a9186624240b98a9d06920d34497809f1ad610a26d7c7770ede01026d6c9311b5310fc4994d9f88162f8235bc6b71b3d369605a89309b43102c2104d9f8d7229b26cec09d1b37109400380c89b232eb4641892514fe1c8439a89390d261aa46ce8d9f127e24cc6c8857f1252112c6d388a90a962d1a6c8c55b126e18043438d911b42369c25789290e0a165c43f887d11d61f9c3d182451b35364649b855b06ce0dc46d2858b0b2e20f449a88eb0fce140c122832909c636426cfc93f12660b7c14589370c0224fc49982df051624dc34382e705d2156c44489271256367c4278da906ce0dc46d2858b0b2e1da449a88eb10f6140c1228d91089e13746108dab8d721bfa6d4c6870856156c4448927125636842578da71252162c2cb893511d6140c1228639089e0f9c610862b0d721da443d86fe9b4f112c22288a9015a24ba6cfc93f12660b7c14589370d0e156c50583bf1b4a36842578d9f0dfd369649b855b06ce0dc429d858b0a0624d26d0c4311a9e02d4497844711510a2e2bf892908961114454892f016a02b42a5828a9b3f199432e8d9e9b3b156c49f89331112249c49589310d1210fc494858b0afe165c49a893711d6140c30082451b3a0b7c17482e71b4221f469986b70d72308431c884f1b47282c6cf4b1186ba2c42610c3e71841368630085030d121e246cfcb810a7936763008b0710fe21f43f387a31b370ca427186389b3316446954d978b2e1a926cac3690a75364e34785810d4936466c586389b1f171c3194d8d85ae24226c5c8350a75362604d82729b0f0b4c4f94d818d821bc26bac737092e1a9c33a84210022296a609c0130a5d14de6ba853711d636044978681127a304c49d4d75813635d26c2c7351b0716143554d81814a35d26bfc0a7018114de29b893a9af7102c33e45379aea14dc2c68d7a97f7102c5fd45379aea14dc6bdc9350d0635ea29bc53718f935f629886730d5114de6ba817d04ea14dc49e86811af7029449745379aea1ba400885369aeb35d44978683149624d26bcc7e1064135de24b87370de535d65258935127619fc49e8d6f9ada09e413b8d6f1ae7004c2144d71991234ca6b7c6751ad135b66b184249ad71a4c13b8d698dd61a9a6b3c7210d4d359614782451859358e00982789ac328240da4b7796ee0caa69cc2b11a71357e11f85cb1abb0c9c31d8d5b8f461f8a6acc23f0b960c9c6abca190da9355649282b7056a23346a9cd1d1215353e348885c962b08740f0478d84be2c520d1c1a3120a165c61346a182ee0b1413a41a39a9e279c3d3855b14fe1a843a1872b12ae27bc22489810afe162c4f089d9051e04bc12285030c021a0c34384491302024c3c68d53014e03040d18a431475068e00f85030fba1f7c3f18a0b15321e8c29d863906ce0f640d18349070d354e5d9828905be0624194853d0f121f8a3c6c6870c0209143c6879114161f8429e8b8306511dc607580ef0212010c3b887789aa30dac3f987fa9a9f16446134781887a270a315c53d0a7606343c041a38a06146c28a81a30c5614f23c0c78106d5316e62d8bb29a9b0fd41c74d0f893202642114be188422c6600884228eaf20641dd8ad088132f4c142828703322c62203c5bf1a1d0fce2038409140102b634f80b514b102ae05680ab0ead096612c83f317c1352e1ad8d490a652fbe366872f06161a645f74d498cf610926a3ca570db9351603b80e49a870b444654d418dfe293c318461d8c3a1c5a69fc6af0ab6162c2bf8935126e170c28186d310ce21b44378a0b105a346e3d18d1b0a2d34f63838d3b94a618ca69cc2ab057631d44844d379a5a173c69aca0510de1b52699c689096e1bfa698c6d514a618c2697c257059e0cfa696c5cf18e134ae34886a29a5333d46264d278b9608ec5ce4d258b162b1a691c693173d348634886e49a3f028446f4d1d85aa290251dc2451475049e068812701d529be31d863307ce0f845374d19851e1a0423c8d1894bb1cb452e4d1b8c021a1c319819f0a79287634084791439346635a82b10276091468bca570dad345601f8a6c9a2703542364d11846e2cea687c50518e1343602480fc9a171ad415b8a2a9a13184436387149a0f1fec28387549a0b08dc681c13b065508c611882e7064534063dc877899ff060c5ca4ccf999e0a5267ec8a112da29b267dc89b12ce29b267cc243026e0caa67bc8e105aa247267ac8db05aa245a679c9d5138e1cbc4ed4ae786022b9a678c2d1059e2322677c0a111b533b624185c90da533ae40383e899d30f241e78630997b141c65e4ce78a1615d42984ce583060b546144ce39322258c44b8a6c99c308fc4744cdf881e19f266ec5fd0a75336e180871a99230cfc648833a99b300241024cd7836e05940da4cbb9976154266ac021032606d23bfc77f0369328623a8ca10b8a1fc2669c8450c1933460c18c28999f09bc3aa4ccd96fe0fa2665c9a3074933260c08c28998f04ec1924cc5930e0e92661c6c30d8222cc1d24cc187e213ea0f8c04103e132fe11d8245121532f60b78516997706240b681b099730abc09a8324996f06dc0da87a902ca064a65ac181123932ce17287fc9963))) (q (q (ReplayFast.packedGroup 6 0x46405c41d58ff607543ad4dff89861b2438c44dd90de1e8c43383bf0aba180457b84dd0dfd37f606380030195152e2a58370982f1abc34386010e0e34f44338319182d37ee0e2807b038d37e633f86af1769235646a83a498271a3c28585731892153c2d38c129bef1abc34485c30ad232242ff86050cfe1b54494886707ba0f941df8beb0e0537d634785810d5137ce205849717c128d64cf8a349617267c58545578d36160c1b685569be31b143678cca99bf1b2434b8cde9bdf0acc14b45bd8d6216f436a4ded8cd61452683c5051a0d2e965d28ab49b3b11dc6ce44098d3a10223a7c74f0fd60d426f5c0b1019537a63d4875a9bcf129c2f286f49bcb183c2878c028f931f244034de3898e1cbc38a4de18cce1b6a6efc00304f1377635885c10da9376e3958a729bb316042cb83708d471a3439586a29baf15746e54dd5905e1c1a6e9c839198d37463478c389a571cfc6954a638146298a644cc890e01023e04787529b9f0b545134dcd811603026e5cc370c0232226e4ca170f5d371e3488b609b8b1a443544dc38d1a1ca43524dbb8d1a1ca45114db78d1a1cac3534da9831205b40e24da78b1a1aa26d2c6750849367635986d6980f1a3c6034d3f8da6294c57b4c4b8d1e312a68dc73f1b05249e3008926996f1a3468d42338d2608cc3534c6d814a09da602c69314452fee2c686a497372e6c36e4be38cca1b4a5cac5bb17292ae611a8ab914da2e5635886d497230d742144b8f8c0a17fc536493987c6158c57b49358d26299a494c5c30ad22e72493cc37148a150a386c0b508621c341434007800e0332119c693046624e439f89330a6e1aa42c8892906e210fc6d389308a6f1a4c2bc86a8875f15743438601171d0a2e2ae8c0484670ebc499872b04660c5414588a90d261aa449389290a6e24bc21d8931016a24d421884c9050e0a241118312926b1a4c1b8854b051114de14588a9172a08cc1d789330d261aa4493892918da24f4395893f051622a429b85c30b9624d44848b33813e060c13c45378ab631b449e8d390a6e2ccc49a858d0ae623ac49b82451b712cce636893d1a7214dc383886d105a219c505855b0d5e24ac49b858111d609145ce83791b7e147a495c6890c022e42493c69318da24f461c858b0b2e24dc49a88eb0b8636ea1d7cc6d127a08cc69c828b11521a4c29b892712561aa42ad8be3125e16cc498843f1252162c2cb857f126a23ac49b85c30a0636a44288a99142e145436a86dd075e1ac43598b3297c7156c636893d1a7214dc23c84451252162c2cb857f126a23ac49b85c3048a140c36e886d10de20b43d18515160a18cc1a786031b6d08ce49282330e8624cc14588a91252111421f892f172b24c42d9c40b016a3672119c9250e8224e414588a90d261aa4492857f126e2f8c1198da485171a4c636893d0a6e371449c828b1a7224943968743127e24cc3578441089624c44948d210d5224d42ad85970afe170c47589371a7e140c343860109b216ca145c6931b8a24e4636893d0516170c49a86a90ae6162c1b889290892110c225892f126224cc42e840b111313a45f0428b8d261aa429b8c6d127a0a2c36e886d105a21cc3f386931b8a24e42ad8889126611042258931125234842cb857f126a23ac49b8503172a24945c0c13b048a0a3c19548898ab614dc636893d05161b7443787a310e61ed43f38867077e1a4c6e28939111224ac3a1872b124a24fc5fd88eb1a7e091414789290c660c8c67c82310046180465b8c7885171a4c6e2893918da24f429b828b124a370c5c0872b051e24fc4758707158e219c1df8bfa851711ac3498c6d127a14dc3968743127e24cc3838441088e112c26c886710da24c44978929077e20b4205828b1a42108416f86a9126a0d245df855b0cbe14525c0c6931b8a24e4636893d0a6e370c395893f158e1c1c2ad886710e60efc3f387b517f623ac122832b064602f416f8b810369371639f8933089632744944bfb98da24f435785970b0224a41b889370892110c3438601125e2fec4984dc388d624cc22084471262367c497428b9266370c454844b125231b449e893f0d5e1a4c69086a9126a156c14585910b2e24dc49c874b11d61a1c28185c30c0216ce5ca85b30dfd370e3498b5a9b8309e413b816d0556145c41786dc9b7f05b452a4dbd813e09e26ddc2450ab614dc69c8a7f0e5624fc6dcc6011a7936a612286330c0618ec2818b0507c236dc4168da89b6f14dc444892b1a5a145c484816d04f209d469c808b05aa232c09a84810dba21cc3f3879d0ee20c9a6d4c63b0a6e21b469c84df0db908ce3498c6d127a1a2c2c589350b86140c2cb88eb0ab622244958925172a20a441683bf10a608cc49f8d1b8e5a1a9a119c6010d5e08ca5cacc6d127a14dc6968517121205b45ca4be398da24f429c855b0a6e36dc498868b1b52165c2c588eb126a29fc28185c30e861cb449f8be30c021abc37f887910fa2a643c48d1a9b5314e46db8931125229fc3a18da89b6f1a4c636893d0a6e24b453f8d230e5a24cc5dd893f06e20e042cb80cb11d6052c69f8481119536b615d83229b2330dc332853a98db1a4c5d68d9118da24a46d6893306e2369a5ddc4311776048c5fb4c6d8d52156c53f873512721c8449f8d91126e180464189250a6e165c2c588eb126a09142818c3318da) (ReplayFast.packedGroup 6 0x2d6a782c2c904ed3c0e0c18bb0983330642ac4dcf8302373a780c0a514213bfe0518e2c9dfb09fc2ac4cdb87aa0f5c66d4efb892e13d277cc585158d01863498bc900c2066c1424ef795322d9277ac74118f93bce1ae8384955719fc23c8aab16c93bc634987290d4d3bbe12183269ddb0e7c1d083d507320f5c35a86af1d3e3bae42489a69dd3000c0e14ee78d3e2172550c03915413b9611e8a6c97930f4c1eb868f17913b8e16489f29dc3286438344178a2a105c3694edf8142235276ec737093e1bca76dc1891d992bd62b483e315e918be31789c69d0339d474080629db32d7c2b4882d10a60f8c3184ed785761a0423c8d469dab0aec6d68a1915693b4e340867f135931ae6358e1a96972d2c0604ed1812e09ca767c57f071d30c63478c309d833b347604bf994160efc1d784cd06ce2fe2766c693168d1b7e36f8c7899d72c246754ecb8c02393a764c9d713ca170c4f54ec7871e0e1c2bf83729d8b23ec12289ca9d871abc56e4ec186de156275fc43f12853af64df85c313753aee75d8ebd13a615944ea4ebd8ac215ac4ee4ebb91fa24042ae88fe9d733ae42b5856f12f13ae64ea856d12f93ade2e1851e9d6b1bc41e086f29d67247c39589229d63195432e86d49d5f228439588949d5b2564395894c9d5727b44e6872f13c929a61ce8a6890770bec41d4c6b8c0231aa754c49f0a8e1bca54ec683069a2a72325c6510772192a753c1831b9d2ffe16f8bbe8d9f19fc2e781730f89037e36780df05491e2e2eb86f0815f1df43c580ae895b12b45ff4e45812e391221bcbc7188904f621b813c9af31ec46bc4ea596ce2d7a5d5c56d17553a8e0ee85d90c1e16d2432c0df10c939de57d835b1a91356604b827689bb1a1c26e4a9d82e62a726a8c2bb1ab117e61a18d508be31b2c36386c91d3d154e1e983d70aa509ae2f8839d0bf1098e131805d04d52ae61248ab8882b1a0420a45a587921692537ccaf14dd370633f8dc099431a0c6504a9d8ade2a72610c3411ced2e3e1e78b8e97d70f2461049298cfe24a2055c019015509a63438268879b0f345f54d378cfe34da617c3cd185d30e634d8c389aa30f346a846dd8cfe1b72708c67b17c11d3e33f8e1087e70d043a74345868a0fca67ec9a519f933ee4cc8cfa9a5b06740544c698d3e31a214ec26d05392ede15b8bb6925715744954d138cfe34b2676c68119d933e61478cf88d7b1af46894af1857a2bc2600c255180116f633f85bc96cb157c5b240318b1e00c20bfc58f02fd398634c8e609bc71a5c6f14ad58e7e2b526aacd391aa911b635c846c86af17841ab4bc785622f1a70ace271c2937962bd8de490ef1b1c43b4ea192220e9274fc92d07493a764cf83a49be31b346f8493b846624ea14ec6b503a20a7266ec403080a1d743fa880106d6337274dc45709a93a66339858b15513a5e1ad84248bbf177c3784e95905e1b6a749c5930e7e1aaa687c6751a1d18be4bc843f1375169631785a494770a3c51d4e919366102c4e040ad889610fc22288c1138202b44d945318ce614c212dc99f0b1e3a0c12d862c9d1f0bd41424c0182f23002746c69f1c01354625b84b31aa12a0e2c78a829d17171c11786329d13176c3784e878b962762742c1e303fd3a0e5e98bf700c53a060ca8307050939fe01581ca9cfb29c462c4e7b82f609e400181ca9cf3164c5634e77869628020e3cddf038d39d6144811f050939ce35786fe9ce320b44368e529cdf028446e4bbd8d962ef2729c2ab058e394a6aec13b07c63572736c171140139967328e6b8d1a1a9a734cd8b0c612d963418b649ccb1a34390872d0e521cac73288c3115622fc45c8e691b4e22ea734ce37115e39ac354858106e239a2735cd3905761a844534e698b860f8c22288b51716028c4518481026a1b6421f8871116e209442e84af09c9394e72986d49ccf20bc36c4e659c6e05ec13c872b1cca029422584491355399613c872b12ee029422389729abf0aec6af4e639c02215a133c1c51bf6099a730c195061e0a1272fc08b165305b413c46dd8b8634d470e46d98dba195c36c403180622ca272ec5cb0e0d396e34386010b8615746eb863305be213c1428a0b0312382272cca530da535c62ae86011ae1395e34382e70c121c020bfc03102fe072a72ac2d91c8204d44514dd78d5e170c6eb4e538d6a08ca728c0a11c79393e33f85c31a79375633f8dd49c9b1e743b84e4b8bf618da724c8d71c8f34744894e45858e09da721c16d02fa386c4e34e4185560b241198c7305ca29e271fc6c505920a9271ec17b04e538ee4e78735139538e615d8ab49c6f165c5634e3593ce1c844f44e33936a1cd44d84e3192421c844914e2f929208fc4894e2d85a209da715c951047e246a714c94f047e24626eac5c31baa387270bce1712b21ca44a94e278e7e1d0c4a94e2593ba1d044a84e2392961d044df4e2192921ce44da4e1f85ea0ce270ec67f0b86386a20ac6d310da20b428e84150cdd386e281855d0a2d38462e186af1c213866343828a9c2f1cb43a089e89c2b25343a089ca9c2725243a089b09a171a046854e118da638363438e0c9c1f0b541394e0d8c02382e4338a0b1c13140c2ae853c98833104703ce05135611044d44e05888e10f44dc4c41916a310445c462d806e072a2d2cc210c5a1692701c2c905a624ec17289549c03)) (q (ReplayFast.packedGroup 6 0x1860308e809407018454f49f780c23a0a4fac0611775102603084088f1b01843c649a780c232421d2c0610749268e0308bd2933f0184553499b80c2280a4cbc06115950936030824c93270184552498f80c22c324c5c06114510bde03082f680c70184031455580c227d21acc1970b060db458e85550a1e0d6474e44a1891e128474e4987888e25c62248976928f16042bf88f0876f37942bd836d10ba0edc22b8e9c925b143c3668ea290cb103c43248f58cbe195447a49118ad6145a47ac5c70ad631c2459cc1d0936122c74e86c10bbd1e962c28d2a86b30d641f683848be32d9c6b243d58e7e29ca1e9c9df138225fc5a289d687a31fa4403417593be164c4ee4061933e05d44d183d107aa23d44c7873700c23bec4c3406187a623d44c7806102ea2a2c4d140618f4a22cc03085970be11e960ba89a30e6e0f441ea87a509ea25c424b843b130d23d61e98061087e38dc4b847a580c2165c55043d393163c2c1e9477196ca2a6c31843d3931622cc1e983d51a9e261c0308dc70be311244b8455385b23942298c7370d4d0e8616c8d5887331ea463c417582ea267a199c50b0aee2cb20bac69302ea251c1998399173e263a1cfc92b141a2d92199c333055601840ba8947073e0ad44fb89108733266c1cc806107a60f4435786010742262c21f8d3312e221e42cb8a990a62261c1c2834906b6264c2e1867f0a06157428a45318ee20e86357839900c2266c1e983d51a9e1a444c38da713260e846e3897087af0f8c2b184790d021abc69f43a18b862aaa1cccf17132d0cce349833302f60182199c399132619fc4cd85c300c205d44a38b37125a1ad4199855b0b02165c4cb89710742269c3008d3107c6348c4c743a182ea251c3968cda866705d44a3806106661a921ccc0610b1a05f41eb806102fa05d44a386d11336189c1d083990a6233fc2fa43d797f601840ba8947066709d41998e7a873f269c34985f082eb3b7c1cf400180021e940ba406180c223d21cfc39f1e32265a1cfc99b00c223d41d0839f0732154c74f86a1122208fc36886270bea3bb41eb83d51092269c72d899302fa267c2c68d7c9ddb1a4c4cf46a3847e172c69e45538aa6264c35188b300c223d40be827907a60f4401880a512e211244c346a380c228bc47a45538cfe266c77685c30daa21b44168867077e018447a85531e32265c2ae85030f5614544d3899f014a261c1a689710b2e371c351898b0872263a78ccf17133d154e33f899b1dda170c36a886d105a3c644cb869d0aa53c664cd8eed16521b722a9c06111ea0f4c1eb81970aa615642ad85011652145a78bc06111ea065c2c085529e2b172436c404d8142013407d4f1185aa3562775c245064517c61d0839f07323a7c1ea83d70be20bec38f4ecb8b961b52746c2bd147530e61428e8d0505223e07380e280c301844cf43c79bd2064a197c003070d018653f899b073e0e841cc8061128e091452082ab065e265c1e389a305b21cdc39082c911aa263c4d3892d026a0b94256ca7918b10f1e4cd832f132e159452082ab00c2251c1228a7f073e0e841ea839907ae0f1c4c984ad058e0b1446a89110b96223c51d88b3149a261c24286d910de1e8c31986011dd5223e4cd87df0fc6285c3d186d90c661204300898f0e56269a256c3c713261b445208061095a1a044c3888f05ba2f260518a4a911f12b43408987078e264c59983c7132624b42568681130e223c4c783d307aa353c4c584411165223e197899714820aac4cd8061128e091453f872b134e31141478b33116512b649683c713261b444cd832f132e159452082ab00c2251c1228a7f111e263c39589a70c020b946228c591a7a0a3c43f85cb11661f9c488832705aa2ccc09284ac911f1ad41e3899313360cbc4cb856514820aac349888f1222349c1f186e512e1223e1e3899314820aac4cd8061128e09141cf83a107320b540c188d5026a2edc43987e704f228ec19388b305be027c5d98987016a1dc621c898a878f266c19789970aca29041558061128e091453f888f078e0e7c1d083990a06170c33f8ecb134e1cac4c78bc9125a1ad469b86dd0daa2e74488816d10e621bc1f383e105aa1f9c3ce87a311aa18cc24081350c060c9c3b8808b04f12f261ea83d710910cbe52082ab133601844a3839f07420e645e48993065e244416a82d7058a23544d1892d0b8619fc35a86d510e61f9c51d88b301362842197cbc9132629044cd8061128e091453f83d3073e0e841ea8399065e268c16c87370e4223544c789a7026a39044c58d4f130e2a7461c8970865f2f244c981731336171c2b58a41055601844a382450d260f4c1eb867f1dda1b5469b8d2710e621b428087b5105a15642a7851f031215fc0d9837b12e101866408a4314fe1cb44d3873913461abc3a1898f0d2606744cd83d3073e0e841cc83d7122208ec2e58a41065e0b4446a84810db221bc3d18061132615ac33f8e5b1a6e349c4cb850107c63c442a7406193362f240308997147b156c51e4f1382da1b72716c0a11c592f262b98bc89e2315fc4b84edf873e0e841cc82ab057a3b7c13b4f0d858a31d24cdc99b133e3c342c88971133e266c1e983d51e221cfc4c78445130e353c21f898a9e2329fc4cf4f0f857634da786cac7133d3c2e1e983d517e53c2604d82769e0f1a7c1424b5b8d3e) (q (ReplayFast.packedGroup 6 0x288615e8a2117cd3d263f38e3a9df71abc6768b8e9dbf159c4bf4e3b846e36b26f5c34f07992d16038813c966714ac3784b1b9eba26ca412c0130849139604a84e513a2027c13c827702da27b434986a9149a2b742ad89db13de3cdc33f818113c6248c28185cf0a2e3704416848110da394c473462f83b6066a04ac4e5136e18bc58d84e513a226dc3178095158e0e044128b3287030e041b8409589ca26dc31780951637274421c8445138a260c1b68824812b13944e889b70c5e025458d8b338872271258dc693016a20945d980cb06e23bec7a88bae812b1394317869313a20e8404a8baf1dbd025604a8f668c5f27b4272c4e5171a2c6c3498b611b4e37d456383710d4e164c412874b0c5e1b446d98edf139226ac4bb89b9122e38ec7b285c7106e2a645a24b1b89ca2e347bd8f6b139929e63c6825f0162264c6f542cd859a1bcc3788bed1a55201e4eb858f16351396272869314f223ec4a68807139e1abc5638f37175e156c59989c912ee0dc42c28825138e26e42818f0f122e10ec50989aa9cef01a409e480794f2253447d84e50d261b4435386a91c760e8456e88db13563d4449988070afe3dec73b8976900f0abc17286bb048a156c44a898d139218043d58dcb10fe21f43f387890f460c9c31c813302520eac7a483750b160fa44e388071c1206343bb4f4992ee0dc44128e77887626e253cc4e50d262b1c3538a791e6e1d2c2c2859106e2209476f809f04f20604563855b013e09dc1558f491e961abc7be843f11e225ec73b890c9e93270c3578f489efb10fc4bc4f4b887e26027a4c9c311f226f44dd89151cef140c69b4a7989ca0e8456e8f5114f225246b78f491c6710e44a54d6f888a250a56ec09f1add29e627286930d4e1cd41d086d1158e3d4411986bb05ca39dc2bf8f4914f22b7443f87e71e9604d41578327087223dc1228e329e9710e446b4a7994f223e27a4cac7016a20945d983811df6032a73bcf7b1dbd39ce155876094f30b944de89bf11b21eac1228135055e29e26fcc9bd14d226fa632c2451cb52cce3a586a694d3091462248258d261d2605a89f489cb27344aa8e7713be240c7bd89c11eda027c13c827705563d2c3a489eb09ca24ec1728c6510f2285c7a4891f05aa2ccc4718df913ad13967bd89c1013e09dc7a589eb055609e425b869d1c8a0b14471891f026a120411b84e5064e0b7c14382850332004c2148d49103229a40f08b3e89cb1f743ef87e5077e285c4128e730db22ad427285fb0b6e172c4eb83d913ca15c43244f7b81363d9a208c46508213de66b184289eef0b144904e779cee27327a7c2311e9a0c947a7832a9cef25547b68e771206027c49d8f67138231cc43c8a1704ee09e47a589eb1e92247c16a818311c6275c33f8bb69e970e847a5813511c539de7b6809f1eda14e47b383731206270425b8f0513d609dc72282ab058a238c48f8135090202b44bf8f771c721b644eb85b70b9639dc4f24f778d5e219c4368871077e20b441284cd09ca27941ec8f711eeb275c7b9c5030ac2344a7b8c35b0b0e0e127b6c09b1ed93dbe16482749edb3d9c7b5c9b31ed310e44e04f678d3e02d4064c0c9018e01e44c94e778b0e39da7b2c58d0b26271c49589ca9df7045477d83129ec71c0472b8607185d3d8604d8a4a9ebf025c5254f45857a3d144714f5d8d06275a62ec0b518ba0a227adc9cb1d8a31127acc5d709260e927abc2a3043a0a127aac323064a090c09e406f80de04f27a9c28d0546087610e819a9ea30b247844f4f848631e27a6c12902661d6a7a5c2ab1c060b5c164891f127608dc53c8c729e9338e47a3c18713ad3d161d089eb012e3d027a1c00504f13d0615582bb1e7209ca5e6c11517993cfe417851e9e7b01940314f3b85ca32e441c8c729e73060448f4f37958e1a9c2bc874a9e6b0014009838895bf028c56f4f33936e1a244d44f3193061a244ba4f2f91ce1a2446c4f2d8af22a32795c94b051e23e264dcc9b13d90f1e00d83c69e53177429a418586ca061429a4f2782a6050c0314f2593d21a244df4f2393de1a1c4f04f21816a2b3278fc9ef0d12270a78ec91f0bce176474e4f1b8bc2175474e4a57946a339a514c7290e56272a388c13514ae28a2219c679050e1c4421941d58cba198c14b829501a60354068875503a93c661ae84249e2f125474e4f0b80c6266c5fb4b979336265a5b7cb9716dd3bee02e815e9dbf3b7c776c439088a25d276fc9a9087e25ca014c02901993ab64cd8285050e0664751c0b100c53a7e01a80629a7734ec36a44ed80ba0ffa0dfce9f016a371c56386a706e210c42768ecd037e032a74fc1971d992e5e1a68b969d070b9449d4e8192b21a244a54acb95961a1c34489bc9cf7231434388bc8ee71dcc1a84d7d9bfe3a7260ec489183934fe30d8e9c9a57124c2538e9c99b7176c29a4c9193821a2c4ef4c1d892a0e925fdc3651b412f763798eb5091e3a725e9c6151bc52eee5ee8e9c976b1b2c33e44cf93361c6438b84cf173f18640314b6f8cba19543c94b679306165c4834b45938e2d944e44b37961a3ab2596c9db0e56271a565cacb13c52c363a1872d13a12b2e34589c495572aac5b789ee95571c8439589ce954f26dc39089b4954b08fc6814aa192961a2c4a84a9f92f6110c4de4a8b88d60be2514c65d0caa2ed2506c40b13e1) (ReplayFast.packedGroup 6 0x265c3be4af382f6231a4cbc03d15e51f160b682330d26391414886a7132e1f3c39f88c7110a23cc0c3877d104200f43e2441584e21abc340831706320ba417382e505be11ec49d82c71b1a238c24286d710e621b43e387b5105a105434e89df1e8e3d662e78f398a0615846384415933a0a140c48187002600144eb86cf0b9e00f420a855b0ada15ac4bf8d4d13c93636340869317660a1435380b50e7e345c36b86d5090a172c4704d17958e156c34986a70e7e06240ce816d10e61ed40d9801f019a13cc4c58199030e34062ce80131d8d1f3651680da8f2b26fc60b89bc882b05cc2038cbd036607bc0ec80171a01036e06d88c082d31a745be40db8f9a05b418b86810d5e0b94454893d14820b1c45184850dae21b4416831906360b7c34982850312036c4528e791c6e05f445f88af109622ea06dc16d0d021abc24286d710da204c43987b50f8e1e7445888ad11020ba417382e5030e22ec36785cf007a07bc63c87790ed61e5406d80910eaa141c0b4841481b703ac06d8ac70836156c1a6802503651f3618b86810d5e0b94454893d14820b1c45184850dae21b441688730f8e1e7423d87cd1181114e00180111a99036e229840501b51f3624288b111021a0418b831906360ba417382e504f2022c077803d18f21de43e687b90522345c45d81730b9e07bc563855b080e32f40ec4d178d022b1c6258d1b0ab622f445f85cb182d24f61728d17148235a46c6893c9ad30b247bb4d1785ca29045e282e51a2e24ea4cbc997006605540664d17862e0c6416f847b058a0b1c464891f0d021abc24286d710e61ed434982850d4e2b1c0c4873f0ab6247404d827902da21d40d9801f030e033448c898b1cb6066448d4bc591520b144534a259e72362243ac17b030223a223dc6f9062a11ec272887511f622e44e689339c6e25c243ac47b139a11ec18a86f909ca22e4209828f126621d45128917033a2f144e782d911b605740498fb8978b1be418a847b09ca22e4147893310ea289448b82371f3a3b5407389c719de292a523c1370ef1289616b82d51f3a273a43ac87502da09d243ac6f9062a104c23d84e511720a3c4998875139e3e740738c4c92670c5437c84e508f622e414782e51266290415582c9058a0b1c4e7891711b630d434086af046e121468b45e3920636cc48f447b888e2f14223847b062a1be42728fac88f7111c18a86f909ca22b42f188c3110235a452382330d763e84512816d082609d413c8693157e0aac16c8fab0116229c451815d0fba1f7c0b9813508f634b41df86bd0f3222ec37580ef14c200f401f8f59117d35a652385e3144a05b418a86f909ca104c14788c304ea1a4c16c815d1ad234b2523c5e3144a05b418a86f909ca291a7d0c6f9144a178c18a84e51f42111c18a8fa49f7727ac7b7893a9f6f0a3c4604fa185ca08cc0b68a4784ea0b245234c3d8142238a2f1c4470bc62f1618a86f91f49178e22386d1062a1be427285e2975f0b1c7284a47888e230a512c6f9062a104c7d0887509ca111c2f1c439116e178c61e40af858a291a00cc019015d178e3488bae83fb060c2f18a250c9a07f40ed8bc49f6b0b1c3d94fb3857a228c0508c60985330a44724fa189ca379e22388c090eb13946f38fb31f6a3e84073812f02ba3e9c43a828f0d2623ec5b88db31bea272c48b89c9047e0ae419387dd077e3164771823290eb04bc43a8fb69c8707340f748758d2636cc6fa8b71122e27244e582b9047e31143008321046621d43ef82c9153209d40be8e430b8e271a7dbc0931f6e3ee6224897714820b2449986bb025e23ec11b82b906421f7c3cc87dd077e22544b086d101521c0423586eb1522049c07786ab01aa00f401f8591171e272a7dbcc33122d3e867d98fb6894f129c7d04fb791b60b646264fb59f662732558cab1097d3ece2238de69f6302844634a9185720cac54880ea9f5f0d1c1a0851d12c5219611b8baa8927124c4324de789ca22e44608fad09ca23046f388b90d26310422286a70d5222bc39a855b1a42374445f88bb117a09143418c6b0b8e229c0078abe9bcf22e46f38fad914a3cd671b8c3c9bcf3c14368827705b205746b58d2c99870b6439a8de71986129c2f286f682c3028445140fb80163cd407d80fd07f204440b04fab85560b5c1918fa9846e229a7d3c2e504662d8e1648b631e093e9627288c09f47083429e4fa18bd21bd27cfc76d101d2b6e3628ada9eb31c047ac87029dcb37747724f9d91b630d47a5c4851e953e6e3f6835088bb1bcc75a845d09513d6625c8b8e9bcf1cd46f386f31eb21bc27ccc4a70bde1bd2707c0971c1d3e5e15e8c61012e239a7cac16d0a313e4e0c38b2e9b23180450583bf1b213e262f28f8899b7143466d45778aee14ca7c6cf8d08161a446a78a590242134c2478b19963236827c8c6910d4e1aa42c9874a9da33b444714f8f82ee09ca768c1771da13e366ec8816981715a42e383e318153e2e4688dc711b12bd62e3823f15ea212a7c4c5d70749146628c86590a3d3e1e43386d6854f1a3c79b411b8546046c1534f858b162bea510c135090228827c1ce3b196624f27c0c9210562242265cccb91072316235bcb8f0d6e1c0208dc11b01c53dfe04d8ca49efb103c0714c1f983e15027b5c18117613d9635d893a80cf019c6d74f5d846e0ae41914f4b8d02))))) (q (q (q (ReplayFast.packedGroup 6 0x1abc1c68277087616ea43dca2d029a1f4e00280cc8fa31a041a685c31a6a3ada2ddc681137626fc0d2834d0b8639c475b438d812e10ec0d2c681137623644df834d089e20bc75b41a1873e003c0d281a1071a104c23d89eb16d625fc7b08c33123e240c11b83a111c60ae429c8b1b13ae140c2b081730f9a27941fa86130f963dec1b985ba8f971cec35686bb12760b240b186f109162c2a309c73b09ea13f424d848b13163a7458586130d82193c10b8219042a0a143b4c6730b6916ee1fa873b0df212bc381887f10f21f9c3da8a99064e0494543851b09160d2426a83870162048c00f8283031206ca1c6c1a5073e0a467bd86b88343069429c839f001e11ec2dd81a1052200e64bf89e5007216541fa838d02f60dcc0e5869f14f10a460d0839f145e06840ce86af034a0e7c00789d705221f443b4844f1c721e0e471891f05aa3b423b4c99d12d214e41ba83710d5e219c43683bf105a2efc3808b65095e181c2e68bf3072e12ec4e041a1801e0e7c0d281a10b761da435789030f960fae4f2897f0b0e1e0c48f86af0a72219c4398871077e1f9c3808e570c0e0fac1bb4783830628b21f5c2bd035612145df847b13ca25fc1fa899d113a1abc26b8237064e32b47a6875f0ffe203c1f58783085611323c1c89d12d227041b983cd070a174c01f83490f051da6007839f034a068435787690f97113c1bb47698a720dd41b8800f073e069443383bf177e12bc5f986b9887627021bbcf5f11c506864eb81a10ac2240a0d0c9d70d5e06842278e390829068628186af0d02219c439886d14160efc3f3882d177e1c0472b84af0c0e240c7ac891f0d7227041bb889d12d21a0415e81a1035617341e641ab82663bba0d0c89d12d212bc28185150a2e0d3c0d081ab0a820c9c1b3813317e60f344e046b98d3e02d45f9828906ce2d522ddc6af0d0230dc43c8a17089e16ea18fc55d0b860c7a2e4c8dd123205dc70745bb8d5e30dc43c8a17082a16e615d8e5c889f1a0415e8a2a882b247c1bbcf1111c50c7e3578c17063e372a0d2c39f001e11ec3498531034a06740df8b611b4e0a443e58377138610ec4c0437788f62b1c2ad86930d4e1cfc29c8681148610541bb843b12f90dde340899712c626442e48978834b11ec1cf8ac70ab61a4c353873f0a6214e400781a5089e279c48289d90c0234944c0837106ee19942dd870510fa1e2421d85b90a7916ee2578bf30876270a1bbc2450c021a4c23d8531186e21f43c487a30c7210ec4e18ecd03120ddc2a1444f801e0e7c0d2847b0d261a9c39f85390d021abc22789d51a4a25f41b88f5f11c20af42428f870d261a9c39f83bf177e12bc5f9843b137d113e357800f073e069423d8ac70ab6135c3008c3710fe21e443e87e7142e1e243d18ced0d72372c65786390b76113c1a1876905560af45188d59030e23723b4c6810dae0c9c239807119d50d0e1a183470a75113e23d86930d4e1cfc563853906ea113c2ce46b999da1a0418f82450dae2e5447788f3052211cc3e98800889f1abc61b887d0f461804563855b1b9618e42e583d91ce621e450b887f0fce1abc340847b0df20c5436b832708d6121409284f7087610b47b38ecd016a132404b8bb31192088c0578312885b23647888914834b11ec563855b0d261a9c39f85310a72135c28986830b3a0dd40d2889f12d626844f38905048a1f344908f1111ca31d4155842d089e0a2c2dccedb1385113e12286010d2610b41458189034206341428e7518d616e42e2844f18b21c1411983cd060e3cf2227c87f10fa1f9c3d183270c7204a40998ccc885b180441e8a0b0ed21f9c427887b064e18cc31c844f186e04cc2e283e90d7231da0d2c47b158e1a4c353873f0a061a0c2ad86af132e2404787891d1e22238415e84850dae219c50583bf177e12bc0d289bf1d9a02d40c48c1e834b1abc23d86930d4e1cfc563855b0d06265c2818f0f123a3c4447082bd090a1b5c43383bf0e02181c436882d1cae2efc43987e71416259c44d842d0a8206840d28517064e173409983cc932f396c2e1831f182d0e7e1cf88c087bb08fc2e38dcb18d61aec0b68fba873f003c23d83dd033a39e471b8291117e22bc3e58df5117a265c46187371b6629cc53d88a7116e22ec2e3839e932f22c44568fb30b931abc3408563186e305c43c85c90b76285c3f886b788e61b5a1eec47b114a0f745d688c287bb22c44568881001e11ec34086af1f66265c45e8dd1115e36e445f82450ade312c45d85c3069a24a4727870707ca0f74302886710e621b41df87e7102620b41938b5f195a05b435b827901162be26dcc73f180d265e7d986af0d021a4c007847b1b1a22fc1228c370aca18044cb8d3d10f222a42e58a171a16229c68e88a29b1b1cfc35349979f6609146eb85651176305c49ec0af0b96229a3cac6010aba393a20acebd0f29036e2e58db8801f036c17282df08f6105449e81bb1276003c78289ea83771a4c5d982850d4e02d4563873f0376026c0c38005019a13cc4c581991a0124f645488c3001e3c1220ac0db05ca28b420a47cf8d061f360b985c718d510564548f6f1185036e06d84151e111f160bd8902882b036c3578681127a0c5c18c82e905ce0b9416f847b0f9a09c420a87c50f9d23ae47582c7118d1f3e0b6893b12060a44722889d133a238c0be87cf13ae) (ReplayFast.packedGroup 6 0x3cf679e82bb05620af445388a31cba08ca79ec2450d5e1a3c19187dd0fbe1f841df8a170f621c0438385fb0b6e170c31488bb197715cc2858cbb18c50df62e186810da621cc43787b50f4606d431d837d00493bde72288dc9d7b0b9416f86af07ba068423d868f04660a140c48fb51d7a28b452082711b013af66e88245114622bc227856f10e61ed40d8816d04ea2f140b98c4b11751dfe09b8cf900421f843c887b10efe030272ec0a11ed5333601080231999293e6558a4f195d382647482d510ea09d2118c231064a04147aa4437858a3c221eec3dd120a23fc48086010d5e1a043498e5d14861b544338a0b077e1eac61b823305be0a140c48e0911fa349405788f111d2158c35143dd87ba068421b89e113ba1a043578d1f927a237c68b82c705aa08cc48d82e50ffa28642dc4d179a3e09da21bc3dd034210dc4f386af1d7a08cc1728eef11c2347468b4eef825e3d2a75ecf0d1a2f24746358d25196b11244be4c6b9d762754632c5031e1d10de1ee81a1048a10dc1198c6518d61f3c4ec8d25184d1f3e2b287ce98d735a45204c658c02159412286930d021abc72d893d0d462be64cb80af11921d861638760932f23741638e6f04ed1a8e15d86a2927b0af451d84539432113a1ccc39903210f762298279030e114c13b82ab04f205b41ee8905120223fc6ea88fc87bb11ec1ee83751d76114c13b82ab0d26068418d8f67127a279c4f089d9048a29a434187cd1ad208ca49ecebb04ee0aac13c8693034211ec34086af127a27744e98af9048a170c16f86d51a2e0a1249ec6af0556265c4ea85031a6e32d2229c1a108a624f46928207115e26044be88f10402025c12285650c02234421b82bd046634f405785cb121924f649e869301360c6a621c2451885265e12286010f2a29a469e82330b960b1448c445388f60dd41ee8453127b026c45244538342026c46188bf117a1a047d982450aca29a430088a9127a34f21eec693073d0c6e46188bf117a319445d41a188f6068414789971d7a25fc18d8903063e1654229431b932e068475e897f051e240c18d847b082627941ee89df0d3a0d6464643dd851e240c6d9891f047e1b44777823f13ae2c6c2e3855d18d60f740b682e51f753bbe0be8fbb04ea0b64471812f095b0b9415784ac9dd30a1473a817b1ede0c4c10c8ee89da305f413c858908a52ac673a878d038b1f140e2431b9d7a0c6c5584e798b2a1e343168195038918b62ca878d0c5a018a6f6c7c504e52ac60d08997051e0c7e3e282788637265c0d0831b13ca0a3c481897f0b2a114c23d431b834202ec4cb89eb051e240c23d84d71d7a25fc18f8e79051e240c0be8279011609d452186af0d02267444e8ded0daa219c43983bf0f3a1eac61b84cd1cae24ec174831b0d420b1c48f88e3090a03ac077843d08a200f45584ded8d5e172c48f80a1015e37b218fc99703423af44bf8627017627ac340828f120611ec4eb8ec9063e39e64ef869d032e0d64533431f8aba0c7c18b8c169bdb24ec6f688e2932f1a4c23d853103421a4c23d8e711cf238dc6fa8ebd12f625f44c08201132e369c4bc49978aba265a3e8c5690fa13af622481a09ce30a3c4828e711cef374422488f09ce30c541478e710e7e2e8453988f108863caa738c8ff14861a044808e5d182e3aec2b18d2511e1397648086af1042172c4748ce5015e231c1198ded889e0b9473e4deb96163a746ebc49b0ddd36060cc898b0fa502460b1849b09163a745858d80800315a42e1834d089e121415e886d0fa2204c41685150cd6141c20d809100021d547a68d5098371a6c60d4d359bda106a675ce390b9e32b6436882d16c9325e28f85c71dee214263ac0330199147e11f8d8e837f1a4c0df439f8d521a9c39f859c83430e7c5b5839f1ec20682103c9df1a4a25ea0d0c00f073e068428f8f7b052211ec2098c750d3a2d545af8c771636275c4bf89eb1866247c04d83a104f209dc7828c1f11c60aac49d820703321aec142822702e608dc23d802f0026033409283270fba1f7c1df87c115321c0c25d84bd192e15446a6850113ca171c4884c9782e6267444e89690ab615ec4f285c7194208e43bc4c779ba214c44c04c7593be2eb44f0451f873e3dec007839f03420a4457c847b0d3a2d7c04d8b55062a1abc36884d704f209dc630851f113a26744eb897f183e081c0cc8285060e060448f82dd1c7208dc36780e710ce21cc1df87e7177e0c9c25e8e76983f262c06380cd01623a7a28fc27902da318434e86af0d0211ec3548db91ba2156c4be895b111a25e443d82450b8634f42ff860511a21b54433887310da0efc3f3882d177e06ac6f5851e96bf240c4a386a896ab27046e8897495f31abc340847b11fe277c44c899512ca274c4de897b0d261aa45d0855b13ba09142e18c890bfe181457c827918c205b436a8b9d10ce21cc43683bf0fce20b45df83270a3e12ec25e8071192d2be6200896511321abc340808b012e237c15e8485089e219c439886d077e1f9c4098bbf035637ac20d4a878d26369a538cf7b0d723dec6fa843b13790a46538847b052229e6349853108763dec4e14a7194f20a44357837518960dc421d89bd1ece2fcc04b84af11be2efc538844e94f30e341484a2b9ef627022ddce390b9e05cc79f438d9ef611ec56386930d4e1cfc516816d0ab6)) (q (ReplayFast.packedGroup 6 0x277c5a382bb020a2dd44eb4b4791c60b1c48f8c3d1f1d203e09782bd089e21cc3f3832b047e1a8448f47ad857608fc43485b8878f0f1c0384417832e26f21e3c00116d62302038c00100e227aa0c9c49d16b101c600089e50002240c0388417078e1abc49e82450d0200040d0847b09ae238c05e81930fbe285c2dc82e999ca247a0c9ce3b06460ac465640bd93be142c357893d11c6267444e82450d020b7c17282e705d224ec65682c7057616e42e580df10e621bc3f387a319f20cac63c875f0f52203c05e855b03260e9c74e8bed1875064e2b783e90c6e17ec6158c8c817b21cc3da8cbb017a335c0c943c7848a1abc3408001034225a444e899d13ae3b242b5838d0f5a0f1a1c6c6af127a26741c68c3d1e8101c600080711205293e7bd88f880e3293c038406f802e01ba527c0011ec223021bec2bb05620af46564071882e00040d0847b09ae275c76488c113be3d142b5899d113a091435786811c9e1c1c5ce860510e61a743f3832306560b7c1748071050a2d1463c8189090a1dac1be44178002105c52789eb0002279400089030c021abc34080010342159449e86a3168e32b648f893b187a3c0a5a3c2b114d1293e00089eb082e00044f2800112061804340800103421594351891f015e1724534893a882f105c523c00113d5105e00089e50a723aec00089d70002240c2e185030c021abc34082450c66214454c8a17082d1ece34f8b468b930aac7848fb28733180472782450209071e39b8a7a827b16340be81c6800304f45438d8300010a2e16c8edc849316a42884001949e00020b2c12b148d04162ae86010b861abc3838dd50f2a34c44338249046a0f2450583bf05161c0400d81650731000609e81a1000204144f389d5195a08cc1728eef0b92238467b87b2995b275409e86a1123a17262e48c299bea27722e4c13d19d638dc4be4105800204f40d085c9046630a44ec8d39020a0b947778315188a1b7c7144c29827a06843418c29195a1a0c11982e50d7604f40d08d391dde325c43987e7064638ac2248e3711a2397616a8e509c570c546fa8e2a985308cc35d86010f56157443f887910fa1f9c50b87a3190a147c64b892111ca05dc16a8c28992f170c69c86d48b93172471b8c96995b37d44f04c97889229c66fa897a8b931a845d78e37192d000609e8a71046600045b588be800304f42e48001020b37d44e940018b9204f45b5868305ca1aec09e819d034211ec26b88c3110222b44588793117a3ecc43381051ba20efc45782eb0001172635d813d0f5621e450b85c90d062dac3c945c993b222ec34085b91a1617223c9c8c31f661e4a538c6a114e22dac6e888c3117e22ec45388bd1f6632b2538c6a11cba39146fa8a7113ce25f44ea89dd19d62472538cc9714e225ea64bcc97130225e44868a43195b08fc3ca4c97992e239446e8ceb1191325e3008563192e276448c86810d45325e3008c9712421abc22785c31959325e2b18c969cbb230c45788bb114e33ac522cdf5117924ae61b8a451255360e5d6847a99ab274c53489d4999b2474534891a981305cc11b82e50ad6171c3fe87df0fc21f8c3e087b10f4608e40fa81b70c760eb40128f9f07d129f639b8a9315b629f4224897b12fa091462282330d561b146664adb8e6e360a549c73705562a4c56d823318120ab424f8edd164e1bdc36185e91d412b6e15586c515b63352549ce5d15263af636086c307493a964708a6911bd39be2f283a4827b11ec5d6813c91ab1b0436188d49cbb126c2f786f699ab1bc43798eb50bb6122c46a82b91d4133367b782c916652b6e24f8ada99570f544e1462f8e7e29cc21d88f885430a147ab82a10d9a18bc58a413d827a293e23d83dd8d26363209eca4f027a0f7463bcdd1184d293e09e8a4f1185311e6318c470aa1293e23d813d07ba1a3c53c8c76880b0b7c0dd8a2c827b0f7409e85bb0809243e72e88e08b77374465a4405920222fc340868f0a72312c3548dd113aa156c4be834d0b76247421b823305ca0a4209ec3dd027a101473b481590ea23a47d88bb0880b1abc34083dd048a10141e483cf1956293c43c887d0ab615ac50b87a3132216e431b850b121e16dc40a4cbb90e61ed405e81b4878f32241948605025604dc1e38efb08e61b4a404c9191cde3daa3d6c2450ad61f8c3d1863b0d021f7c54c8cbd0fc21ec43578c890c0a0f1c369847319da17fc0d0847b09ae112440087f10f5a202466a83e8878f15ac12281a110e621b43f387b5105a0ca465e812b026e02f41e381b48c530d041a38514880b0f7409e8405148618a25afcea51ac918a6357893d048a1a040d083230fba1f7c3f083bf142e1ec438085b90e0e17ec31485b70b8632ec4cbc9190dbf347446e4405827a0f7452186de811f15ac340887310da21bc3da8813105a1e8c0da8cbd0c760084666877909060d3c0478753080a106a36fc1a10a720e3417282330d5e24f46258996871b170c12286af0d021b5443987e7065633e4436882d0f6a0b9c2b58cbd017a06d400d86de827b0f7475e838d11490416357886710e60efc3f38701177e0c8c1928605020a092409e438d8d1e2d7c625838c9e7b026c0664ebd8d020f740d08ebd1e7a3cfc1558f089e7f0914357868103420c8c3ef8a170b72113c38385c31e7d32ee3478cba9e7f312c46e8f111231) (ReplayFast.packedGroup 6 0x238c61e849f0aaa34320dfc5650c0202cc1478245025e112419487dd0fc62f343d1836b0f920eaa05ec04d0592018412281bf1c7e033c05e407185ca24ec03882df08f60184059804d071a087e164869d05b6142c0c3821f04f6103c51a8c8685b70b243628e3f13ae0f1c471849f01be1bd42db8bed1d3a0b6c1dc83bd123e05cc5af897f06da0e1c0508ba6878f1a74073844912fe0db458e80e3016e04745f2438d80c20c4e4e08233887a02ca038c2e512760b7c23d8061009a0b2471f80cf017a013416f807100c209140dfc2c90d8a067434f8f53016e38fc4ef89d70f9e247c5f881810a2209ec10f80a11ef901c616f804d059238fc067847b00c201c405ec04d0d8a02cc147824513be18042b280bd11c604bc08080930dea11ac24d848b15223a745f8891e820309142db85eb0c66247c42d82b90fce28ea05ec6c5093e037c2538b271d3901c6119819d06e60184313859b13be018412289d712fe1f3c48f8f6b0022000c1c540618166013434980010d0e01842988dd104663052030c53118a5013631380710d0e197c342865501661be418a810113d6326c4ef804d1206065c1428e7502f6018449d83130562089c10c8a3f0aae36d44eb8ec912fe156c5b74061832e01846fd8583193101363138071020227ac32e86630caa02cc122828f127a238c05e893b05ca0ac43d68323123e1f743ef87d5142e0a5c36b80cf08d6013205ec1010c4e01c4059865d13d624f41478655052602f43d681a5923e30f47b540bd8166189c038865d13d624f414782450d0e19540d28cad017a172c15d8b3a834b02cc147862700e227ac343838d13ad04060598101034a37d473b41a58202189c038868701661be456588ff1b8e11244bd41018c4e01c432e865501660a3c08081a512760b940df8dd1046623444c08d1d0f5a2432119c449016506fe49e8c76834b3ed4059862700e219740808dd1034a112446841a5927a309a080c0b3051e189c03886870cba195437c8d1f1e4502ce08083c70df229e41e3810101661a243438b44816704041e386890d0e1a1437c80b31936277c05a828916b6065c16f842d120502ce08083c70d121a1c37c8315037e04041e386890c4e1be412280b3189616e411981a48b73091434482df0df62d6c4e189bb0b9215ac72740b38c4e0c5456580b316b60b7c1194101878e1a1446086f90b72293c1e388c111861be43c28e7b0202197c32e865512760b945be87ad1a3a229a527c3c71182230c37c87851cf6197c32e86551f6a2df2080c3c70d121a1c37c8101149e29e45a2c6850a623dec4de89b9088a308c4114a4f878e1a1408086f9118216e62988317917211143c24101878e1a2434386850df20c540808317037e326c4ef8903016a36c20dfc1bf1bea293a0dfcacb11fe06fc7c8431782020c5c1e386890df210b65a282450c4e29e40d2c685062a02cc51b8c4b0cbe19740d285b9012e3d9c4e1842d1e1e26ea0d2c0e7034902ce3428acb16b602d476682230d4e2b1c189874b022a02cc1c080ca968b08cc53ccf7b193508ce72285b9046629462ad8ac68b733dec79742339c8a09143138233034b069415582bd054f0ae452841a58cba069415383270fbe285c2278dd113010a9e09285b916a9069618a81a514f20a9a0d2c65d089e21cc3f38327024a06942dcc0b51bf906961ba865d06de304c516816d034908ce342819d18ba2b2a080c317078e197c32e86630caa1be446188811cf623043c28fb316fa039c7da82331a3a229c2dc8d5110ce1f5414b8b010202073c5a28df511492d162b78d27088a2d125bec8a31bea22942b7844f10da20b462588bb0b862fa218bc2e512760c5c523cf51082f3e9c4604317878e0b7c34486870d0a1be418b8a4716b60a1420b88f8948f1a1473d8b7d11490c5e1e382df0d121a1437c83170ab615bc3c28b5b10471aa44e047859cf623046e888ae862f0f1c17283170df60c6416f86550f0a1a24343865516b6270c4e089bd1a7a1a8c72785b7122a26ec0c08c628f0b230c3518bc514811716201878489770d3c2e28d34889b11343af8823148e29b2226c4030976106c1a6844c948f12fc1a7840108350f1e1e38a470c4e01c40008c3a878f291c5b58001120606843138c2b12761aec15783c71886291c23d84d700e200041488b591ec230244eb466188021982680c22d1a011f3611d87cc80cf005c0334b978d322e5a66ec69f1e4119863308cdc9a030aec77242cb9a02166a0c9c2cb0325249e34389268f9b15843e642cd8d8a0b323b8c5630ee10ede34d83b6968319fc5a04b4587922d125e6c6871b210d1e1a38d06823f047c5e64711857a1c42267c699099d0d6634e835893eb1a7c4fa470d8d3e1c32048c73b0121360e34e8eac88671a642194d398cfe3ada16dc2db1f3115de2858576976b1a645da404d85aa0132672c68d1acd2b6634c8ad899af0b446ac4c7981423c1261dc3a111c530ae5238f5100e12d66619891e968f1a744ef4a47800223021d5c6330c720eac1f4480f816e018a1e3c07100022304125ce031e1101c60388a4683bb3dec4df4071800201c44f241db8496018a038c1a1078e203c77786810f5a01c4000891f1cba238a0c9c0df0546076c0ee855503263a72407c3c700e20b9416f86af0d02067400081a11276203c47182c702d2))) (q (q (ReplayFast.packedGroup 6 0x393c2e18dd10bf62e7436a8973145a21cc436816d0f6a20b469c891106f614040d981891d8102f604386d1001e1be418a88b5118222f434780bd1b723cda05ec8bf048a3ecc35786d11ba222bc625856f117619fc494879310da20b4052827902da0de469c40878d5e003c37c83150d0e021c27280bd07ba26cc04f82791426247c7a3811b8ac2319205ec6f9062a1a1c04384e5001e04a405e86931366343c47140bd810e026c5258087013604a405e811b048a396c4cb4129810e003c15e81290d2627944d985650c02091404f8e4f1e8e09e2094c0870136292c043809b057a14e40ce8ebb017a046c30082451c9e284448c411b9422247205ec5390d5e06740838c6a810f1abc00788b511821a4c05e88a301461b8c16a88a7020e22fc64e88af0ace31940434107846e159401240bd9f661a4c45688810d0e1abc05e8c9d115e159c6c688b90902029413b8ac70b0a22ec33f85031b82319436b85cd178a219c43982e5077e1f9c5df81ab1ec502f634985390da20c6c45f8565048a0094453818314a9009630086870d5e1a8c2e586590c66322442782df1b4500760bd8e788037007400d8540801f1be4007802514f22302012c00f0d12013437c80250a6e00e2043ca4b117500e63428e7b15961a9c563873f0b220dc43a4402583ba22fa007c0011182003c012893b010e00e45ac8f7b00022304026847b138206fc35d8001118201344f2847b0342240c3fe87dd077e1c0c25780bd12fe0fd430940bd80021ae2043c04d0002279423d8539052225fc2bd809b005e09e40098d4c807300044608a2b0002277c4f5802512761aec460804d08f6003c04380bd00721e0c675811a817b24ec35d800113d6021c15888c108f6068448180bd0e0621fc3f38f83082902f648188c113be267444e84d704621f7c1bb841515323dd2043c00113be1a044608969113a11ec0d0804d1e96113c0df813310ce21b448183bf105a1c043818e570c0e10ec1e683eb13ae140c2b0834f0b9a1452012c001009a279423d802513d60b2404840258002230423d800f010e0c1c0128539052225fc04d8c1e804b0004460847b001e021c183898b0612018c05e89c1004a238c04b8c1f020310ec4bf40258002230404383070612018c23d898b017a27044ef80650d5e1a044ce8969113a135c0d0804d057a3d2c242844f037e0094094886710e621b4481891f077e1f9c40980af0e021c0c72b8f4f13ae181c21d87ff089a25fc0458c1e817b1abc00080b501963d9c01a809706e2238c5f9844f095e2b3a043c6af000211ec0d0804d020e021c0b489031ec208dc76a89d6810f2d6c4e08107035e009622781bf10e63d24481400f801e0b9449d82df009a1be401281011ea2021a012c2df009a1be420b8e7b017a021a007c00f05ca24ec00088c1004a06be72288e2804b0b7c172893b000223040838b5b1382092c4f586af133a227415e844f10e61f9c3e387b5040605a47b0869d1206275c1428f4f046e173c0b981890ed608e40d7843b0049080e00082e51276230412589eb0d5e113c436882d1026121416f810716b627042008681009a279423d89df06e606fc4818f7313ae10ec4bf83f50b0e0e141a48c8f083506fe21d8038823728bc4eb4107923e0b14512400f85ca24ec52386f9001e0b7c08380878d0a021c18a831716b63cdc64d4107801e0b7c02686f90203021c05e8b5b193636e479240bd917e36e446040879cf62d6c5654019820e021c00c40b3825e28ec670832a80e31a746d84061814237b2026c071009a1be418a8061120602cc34286870236277a059c0b300c2013403889031946238c09780bd1b66247c11f86f9062a0684119832913821f7434f83bf0202046e0cb8ee9171504064ef8c5916c624ea05ec2e51dc624ea038c0b300c2325405e806100e21a1c4ef86f919361a24059828f048a013436880bb0826040408d849f1a5a04942aa832903321f7c54c81bf123e23d422483d2837f0b64664411b80e21be4059804d00c2326c34389df017a040449d86630d0a0a3c0ce86d10176104c4718b69055e11243ee87df12fe1f5454c836d16022c740e6811b13ae23d448f82d71166060413d8011001206fc10186e7015106fe279832e8237061c52b41018592040205ec07100c21a1c4ef86f919360134059862708260c5416f82e51c0624ec362821f0e9a0b3422e407180e211ec03080b3051e091402686d10176104c05e869d023624ec35d8313037e238c24f8d2d024a155419481990fba0efc3818701095e17ec64c836d183106fe0308071017a046c189893b0d761a74059828f048a01345b484490fba1f844bf83bf0f620db43818701095e17ec60d842f0ab615d433d89d70ab206240d8816d02e62afc48f411b817a018423d804d01660b241c68101843e040463c88e282030c1c362869d01ce11244bf836d163a046c08086f10dea126c2748e9d17ca143c2d88efc820316b474e85ef03c102f6038847b00c202cc1478245009a1b4405d841313be02f449d87ab188a21fc15787e711c60ca424f81251a5902f603089df00e211ec02680b30d8a0b241c6842b017a0c241838063037e0404471849f0dea28d4260849282030b2436285650c02040437a849b09163a740c38cdb05b7004413d41bf80ca013416484d7048a275c3e7891f037e) (ReplayFast.packedGroup 6 0xe7c205842b0df20c541e68cab14c6279c47282a7071a2412153c2a7158e156c4c0802307d50a9e15582a687d70914147812f1b7e2dda1dec23716ed0e7e18d8981001e0e6622189c2863705d437c831506360e7c205839911fa3e446e28a731bb210521ccc175073e003c37c897900460a3c348840b062a0f341cc8ac714c636342ad88dd13aa04bc51d82450fc22ddc3c887b102da06d413c8189011635fc144439f92f2003c22189ba86370c6c0ba8399814a3182197c2c70dc50c6e18d8175001e0e7c19788f114e225d4007853907320ef21cfc6f9062a0fac1e6840b0cfe1abc2028df51b72240420b82df073e298c6a8812f118d105e5398ac708161a4c142854b082b22246a74405871a23fa1f5c53906e2353c37c837708162224539432f863605d4007832f07d510060518b8a87d72a7c6fa83d3888623e21cfcf0111d10cbe0078539065e0e66349839f071b02945c5431b86360e344bd8175001e1be418a839908160f345318db911a20dec4be4399801e25d41cc83bd888225da1cccdb912fa0dec1de88d0871b003c0ba838d073205d4205800f051e19fc37c8315079a29cc39f8a6311c2170c12283ab0e0e05b40b9887304ea23243f382c51d060c8a1ccc56d00460a3c37c812f06f60c5453983cd07a605cc1cc43d3862a0f345398b77046e0e621e6c693078f0ddc79b837087331cfc780891c871b05d41c683990886003a1dec0a309323de21d5c67f0b8635946e487068733003c14788d90dc60b1c16a893b122a0b9404a438d801e110c1bd8693137e3634197437b8cfe170c7708a3a8637003c0ba853906e21be418d837706f30cbc13e897686ef102c6a78c6908ae2c62197c44b088626e218dc6930a7206741cf4317889626aa0bac1750497092c4c3800e8497092c4d54313851e19fc15d85cf1a21092e63f800e82eb092c7498174861319fc2e78ba482eb092c18486850d0e1aa46fa89af009a05d2184c00112e626b44d88569000226d433f89b11bea290c1cc89ae85231cfc6dc8a731595092e00783dd04960a44183c04d19690a460b689b5135a23dc4d886af0cfe05cc2e189131a3a28c446b8d571475092e12586550cbe1a1c14889b1059b16ec4ee4291809a25cc4da89ad11ee170c2f88910849700044b989b5135a23dc4d8867f0b8635943d78a170e0e38e415e8e4884671be4799804d1e4908c62448f16813b02745c8421f8842148c33e42038cf20d9421041dd8a1a175457d41bf8e7e29820ddc56b02e6171c7ae8a1f0a3106be15882bb11523c0c45341ab8b8e05cc3ef87e10fc62a643d887a30a3206dc1bd863a820b14c433a8a5a812b08dc76a40698cea35b201cc18906d2158c493400f801e01a4082803913662e344814039820a01a40078315007202545c68add1209025634986f911ee26d46fa8531135e1a1c04a40398d26003c08280690df20c5436886af148606ac04f8a7f0d5209e47b38a4d171a156c0b688fd007219fc41089010e961b54043886d11fe20b42bf851703020dbc28088e91b021e7c35141ab8df20c5447b8df5135e1a1c2728e93150e26c404389ac820b01a400786f9116a2304452869316c222bc08288c31aea22e47c68129887e22da082c693114a3ecc5638da70b2622ec45f8a45010f19fc343810480d3003c37c831500d2021c09489b313d6027c13c8f7b1936139424b8d728253021c00786f9062a1a4c094853109ca2b747bd8f328253003c034808702521a4c37c8315136a00e44f0809f14fe1aa452689e70b6609e43a5855b0afe27641228f1f06de060441284051242360433d85c70ab217ec28f8c8910a2195c3328a9918e104a634986f9062a1a1c27283dd0a622b1c4da89e70ab6027c526824504f227640c0892103761f342e382df0cae372a043c00f00d222d446088c3010e22f479688bf048a04a40528d6b05f104a66ba88b9116e029472a8276810f35d445c8087117e1cd46618a73114622dc09a80a504ee0b5c7d48e40810f35d445c8245158e04a445b8087087e22ec2c588ae82532b7c4518135095a22a405ec0a51e09021e7d38693116e2c1c43e878918be3862034c00f0df20c543688087017a04cc0948627007226cc2e4806914f21392034c09f04f21be45098f7b1382326c0c3891f046e05b44ef899d113a04cc35789d71b02173c55a86cf050a219c43982df077e1f9c3e38701177e0c9c0f7820b0b4612f4034860a80731be41ee84e51e6e00e2099c693168d04a605e86d10df20c5409484e50e961a9c53c4129817a021c0078129026629344d94133989629344d74129817a021c357800f0df204a44b489e5136622744ef8a1313ae091404f891f0cfe15ac2e482791ece3c3c55a86cf0d46349c6c089c11936141443383ad00da181414283bf079a2ffa094c6af0b922b1c2ad8129013e09e47b3813313aa274c4dd82451ba21a24412818106de19ec48c8d810b960a142ac82df0bf63222099c09f1ece09e413b86af0da21be418a867f0266374443d882503020dbc33d840d1b020b741428e750ab20b7c183806309aa17ec4c580cd00fa13dc23586d710ce21b41df882d0e021a2479288f5122904ce33f809f04f205b47b38ac70ab61abc0ce89dd073e09142e18b9d0daa0f64436882d0a320d240178ec682532b1c2ad86af136226b476989af048a)) (q (ReplayFast.packedGroup 6 0x26aa09bc0bd040e009437c873714e6364c1578acb000226a44d689af1dc624ec35d892b026d02f605e81ab004a0ca437c83d306ee312c1b84329835600946c2800f004a02f41e98400835706ac0078025017a0f4c478844b11f506ae01281ab0e6a29cc05e4291855a0a420d5c00f017a081c01283df082e24ec75c828f0df2100456f81ab12ee25f44688cb912f61a442058377158e29cc2a2867d0dc22f820d5c1ab0896272a0d5cadf08960a3c1228023186a0ca45b6816d138e06ac62b44178802102c7b780a5104910061458401089226c2200c04d062d0f7e05e802507a71a44298428b92e601344be40bd804a003c14580bd12760f7c1e988f0875726fc4e58f3b075623821efc37915b60a3c53e8d7506de1be41198c13152629a44d740bd87be23e43448001017a23da1efc6c505920de414787371aee29f43798eb50de2122c2ed8cc4851700940078b63051624ea1e3cdd318e50a2e145837887570b64371428b9aea0abc1458378855f1be4798800112e50a4611b8d79175508ce119800113610a2e39b86f907560a4400088f7135a008c2b682af05160b6424f86c10d861bdc2f28cc4855f23dc14789ad11ae04bc15783bd1866244a1d5c2330002110c4d442079f4e009209bcc05136101ce3578a1d0d020c94191812b026e08b43be875f103e113425f8b42804b00944bf84171366081c03980a782fa2952039c207004a240c216893b08020f1c249891f08ba102c215802513d60ac4172897f001e008c14786af133a22744b4812f16d21f743ef87e10fca1f541df8a170f220eac32a865b177e1c0414b8b01095e034406a820b0b46112c43184bf014e207440f80c10fe21df407483df048601ca249c401078e102c012897f001e124c471844b14c62732249c025001e27ac216893b12060a3c65987e10f221f7c50b87dd077e079420083c708160ac4172897f0046081c18a80e7025e0b741d58655177e12bc4318187014e373413d43ab881600941d589ea88bb3a9c471444d8ba61704400442d880200944bf800f04a2009410383c70d3e102c5fd82310d9a217a210c0a51e0510561638187144d100601283eb92fe003c1ccc44913650a8620088e2840f00944bf800f040e094622589cc840f0094150820707d626cc18a81c51482100416e41c582ee2952038c04d13ca067437c81a10d0e326c4ef81970afa01c412881c4840f00944818025054224ec17289d713d6003c1478095123e25fc158867f07d626cc10383250fbe285c5f3846b1b3e0e621f5c0251932003a150c3eb054101c60ce8071032e15f440787c51bf51016163806087d700944bf8417063b0e344d942a1804a240c4eb89eb001e0a3c18e8095078e10ac33f897f082e26cc74882a107d60c943ef8a1707572f9c2358be0863b0b7c1e3842b004a25fc00789030046275c2b6828f13d60f3420a89df082e26cc74883ab063a27941de891f125a10121dec1730779105e224800e882b00944f5842b0d5e25fc007811b123e0b145f8844913663a44202c23117c10fae48f82c5057a0f564718181144d0c760078023051e0c741508e391b922eaa1d5c00f06f60eac471816d058e289a1e6c2bb057a06921e3c025073f25fc1ccc00f060f110c4e042a1923e081e09781bf9b9e238a09ec2a1050d00960078025027a273c0bac44b130104f60ba8a87004a2414012824b136a26040ba800f0d2606fc4f3813d12760c1c1cc83710a16081a1ccc40b163a2fec24a8ccb1be2217a183c399130104f6122828f05ca2f1c534832313c21f843f187b10f4604f2125c6f9009a00044f383d51e3d00e62f0852e804b009401c800f0df20c5434983c706f1081e205867d0d9a307410141b58ac61594478402582ea2a1c012413d848a142c2b9868f004615bc0da8d64804b04f40ba8693037e00920dac1b502da062462340258d2600e40ba8ac71896156c1038f010049081e0ba8c4b12760ac401c800f051e081c7808ccc840f0a3c1b882b105ca0794659824b0fba25f44ee83bf0d0e2efc25784431a9e37e209ec03902ea39cc0078693037e04f45638c4b015e156c012820703120a2414280a705be092c4be83cd123a008c0978f5d046e2db43f0816d0f22373413c424b86e21abc1228c430646246c3ee87ad077e19545df8a9f095e353a012c0251201081e0578693001e092c011820712fa041c486424b815e144c12583cd123a04bc11b8d610655092e3498245036a1ec43f08a3b15f2041c68b82c711bd04f6349828f0d52312c48080af0ab6009647f88e9047e009201cc24b02ea003c09e893b05ca0ac401c831b1a360b341cf88f6859b01340008687059904f618383eb0073163435786f91a3637d46e28acb000225cc4d889a9135e00e409e43eb860e0c6c68d83eb11ee0fac1cf82bb015e244a1f5c04d1dde0f321cfc6af1362310c62589ae860f0b7c37c83150d260c1c2c68a7b1bea1cfc6e28acb000225cc4d889af0d42158c4898e2f00490c1e18d830711ee23c4026862f12010c1e1f582bd025e1a4c1cf816d037e0c1c4b989b100462ecc13c8a3b014e022c5a543eb8d26144c0df83cd009a235c1638c4b15f2041c68b43cd8ec22382150ce0105410e7e34981bf073e32d44d8439f809a091451d8973141230b218dc28f1ce223da153c1891c3105d60ba800f0636) (q (ReplayFast.packedGroup 6 0x36742de848702de25a44ce87fb113a1fe41058299052a034c65441d78002021c4f586af0032104c04a891f03fa01cc0d2893b001e0b544718c850fba0efc11685fb056219fc3ef8a170e0e16dc5f3846b040e27941fa81d70c9a07e40fd88431c222f8433c840d0b6a3a720b7c08713d619fc158800f190a1f7c50b8be7090e25a44ce85bd1b3a0e5c3de87fb0fda2a643ee83bf0faa006420986af113a00041ba85030ac205ba116c6f90e021c1434286870d12326c25789df1d222f6a0ebc08713d619fc158800f190a1f7c50b8be7090e25a44ce85bd1b3a0e5c3de87fb0fda2a643ee83bf0faa081c4f2801908261abc44e800106ea156c2bd81d713bd05be72b816e840f0914434824a834b00640438095034a247a0fec2e5127606960528f6a812b021c4f582bb156a21cc3f380730032003c0d28095064a240c09782a0834b021c4f582bb156a21cc3f3807300321abc00782e51276007415d82370d9e0cac01d8125025e238c0518499058e03f2039c087001e0064147801d871a240a00cc087001e26cc64a808713d600644d98087003a003c0388eef11c60ba40438001009a27940398071003a021c1be8001009a27942c386811c761f7c50b8707034316dc0b2c18706bd01c6043800f051e01c4481401d810e01344f286af0002003c37c82e512760fd400e80739da2240a00ec37d0b0e0a3c7da88e3025e113c43987e7065608a411b891f058a07f200cc0871366003c64a8087136627ac1038019000210ac04389b3009a27941fa89d7001e0a444ef86870a06068477788e3003a240c202893b00e6397448f40738562068434086af010e267444e8969001e2ad476a822d10ce21cc3ea83bf0fce2efc192807302ca11cc20184510cde0a74653401d801e1a1c0d08eef010e02541194019800210ac04389b3009a27941fa89d705be0b94173893b0522277c00c890317ee007200cc5030d0e021c1e686af133a22740008375001e0a3c2b0811b034a04bc2278093090a219c4398a0b0fce1d9c3ce8cf906563d3c07587f300320dac06081a70a810a461b6857b164908ce471891f05aa30f46524207810e270421e800e838f162c001c35b071600140018d4a837706ec0cd4087810e29020ddc69314ce017c11180bd81722eca043c0011c6e081c14882c912761aec1728315010e003c05d82d902ba30d416b8001017a1b441558ac714fe162c2c8857f0dd602a46d0834906fe353c25781c7051e333466a8ea5198e06ec3ee89dd077e1a1c38141c791d2231c48081c711fd081e043800f05220b2449d8001017a1a4415588fb051e1aa42c8857f1eb6272205ec0011c6e0b6c00082af0522021c155800f05920b5c5638fa7127616442bf83ab046602f410389c885b70a440438001001e0c541478f2b11f61a4c16b813b193a23a472082cd847e2402157c0871c0e003a148ca7f010e000437c83150e9616445634251851624ea125c6af10c1021e5d68086846729a46708c44810f08cc000808706b6092c1388da50dc9092e74c86e4820f2d840be8e98810f003c0008ba108260aac125829112761aec083808713ce259c4cc8cf713aa321433f87df142e16f436a8d9d0b9a200458487fb0f7e1fac6e88e371202003c64287df15321f741df87d513aa226c4b386bb05ca00041ba89dd1d76075e72b850302df0d4428d816f03ae333a043c107052224ec155800f00022e84125808712420b544728c850fba0efc3d58dd113c1021e00082ab001e09440ce8b611ba219d453182af190a237404388de855f1aec3ee87df077e285c3d5886113a5094635d82e505560944157824506461f7c50b886112320b5446e42af918e0b5447442518d7600040078c850fba1f7c1df8a170f5621841284107852224ec17282ab00022e84125831503ca0b740518a63175219d41a48b61020e279c4ea80951201041e0008ba1049608fc19187df1532285c08389d9120a171c2b581730a310a46155800117420b1c148828b11ba2394470823f0f2a374446f4291858a0aac0078001174204bc1488d69123224741bd8e3711d10a460008ba10522279c3578e371ba2240463589dc8523000471b80011742092c11f832b0fc61e8c3ef8a171532041c4ec89050b8e15ac0b983bd0c76147c28c801f07b218041a48ecf13c1041e0008ab511fa1a4c08382519ba2274a125c001001e0a3c71b8dd111fa2414410890111fe3aec33f8c1684672eb40008d250466094449d82e50002003c5d0824b052226d446b89b11da60b543d689128523003c0008ba10599092e35d82e5049632144da89ad13621f7c7698a17192d092e777824a84a30b24128428b858e0b14464425184a2349400042518d2609443498001001e0b1c56a82cd11ad094600082ab001e2d8456a82cd136a23dc4d6837b136108ce000800f1c6e0c6a012c44b12fd0006007800112fe009412841ab8d76034425c8aff1bdd04de0118290804b00940d58df3026d081e17283c6838f08fc25641ab80020e7a09bc00107d502f64dc89bd198e20e43d54001817a0e3405e8025001e04dc0e38a7b02fa1cd47b7893b000226ac4d881ab135e15dc63186e905b506ae2a988d702760c542568db31c5d04de05e8025001e04dc0d5869116e20a2c18b8001809a00043438c28835702f401282af177208cc02689a9087e) (ReplayFast.packedGroup 6 0x9e2318a76801f003c15d82bd004d01464af889314d9009e1458a40801f009c09d812f000210f400786cb1f6a239a013c447017600040288027051e022418c80c10d96241c4f681099c6e038e2248982818310f406040cf97821c5a060c4850126039c0f2829305be081c06085cb0db221cc437879d0f4603ac07780cf021200f41548b35042218cc2ad8bc105d103060d6869915b20a14060810d0552046407184630e3228a4755410d8b622c52060c1fd053902265208293058e23ac4738e6511c5009e21e84470112121404980510d020b7c0008027065608cc6a387df0b96173c2e08811142e077422786ad0cce030420d844906a5009e0288237041208f411f8089090a024c14982df0002081c0fd82e5045a077436c81a703d6113408680ef0eda1e6c2248791004d08b61048485012621cc3ce80eb02122cd2044c0510d0208b419587df142e02242e58ed70daa1ab421e8001001d0b964b4896105ca25b2007c2df001e2902174c2e9158e27b2174cac7053b27344e0869717e9003e14982c7001e239c46d82db11c5022621e808884671a0424185d31a8d0226223822d06561f7c50b80510d020b7c00082330112290214cca2914fd0a46755824395c62702119c6ad0d961b544e289d113d227b42e787a513b508b621e8051046e08fc0f28001088e08cc16f81fb035a0a8c1218bc1045a30f2121c23304ed069e34081dd034e174c36c4233852623ac16388e711c236ec471413d827a26fa116c69303fb28a438b41ad920e27144e889e913da1a440d641fb8ce21b2c48389d113d227b40d6c73f1445069e11b823d047e377467e8cfb034e340444e8dbb1109069e4b48dbb11dd04f64e08dbb11f103064b0896d12be07ec4b3408985260b1c00788e711c207ec46d4051800202ec028828f1e1a01ae491891f1cca23a2028c2df027a01ac3ef805104120caa035c0930002111c21e82a080a30a4c09e848501260b7c0008447087a081c15087df06560144439879d01d603bc084806b1669014600082df027a024c1498447087a0a843ef832b04521e3c1038449090a1a042278afd0db21ab433286670d6201441218245166a0a440fe8109021a0b1407580c105461e5c3cd81ad034e07340448813053a0ec420d4051890a1b642db81dd01260a4c34082df053208cc1628aef045a033c075879b1026106c1a087590ff61f5c3b582f300a20434013c02701810a862428799142e03ac22780cf0d5a2bbc4918917122a3acc5714299923e23a471b890c84670b1443a8cd8827b04f414782a1102904f616f800101760a8440a8447053230f421e813d048a0cac3ef8a99142e0b9c491891704662452173c28b04ea05b40c188090ad6170c5a0413d8d260a2c0fe890f19de1cfc3528a730af204f2172c95f05b71cac57142af8d6611cc2e242a185161a8472888c8853b077457e816b14010a661458276852325a44b6895f12ce256c3948d98840f227445088951d5e081c44942338e56081a116c1f90b9a08b2118cb730dbd08b60fe8b731376276c67989c7040f1b2c57141fd9246245c48e89150d9607ee3978ae283bb1a040ee41f989063c520eec6b30d6d071613681d1160106be7c081a185762baa043c02d039501ce46181af057a0582026c5e10baa0e92007c931058e2362000c073010e2734007804d082600040b7c4411d2203ee0528f188123091411f85e280e7000400c804d092e01c60528b90809b021c4d9804d13ca0064000800f01761be418a807111c60b64048847b0d0e01cc64d4071810e26cc0078c95010e26cc0078093025e039c00c80fb00e201344f2899d113a25a400080bb0df20c5439d83f50f96024415582c905ae24ec48f81a102de10f44e0829113be0714235849b09161bb474e81bf0b420c843ee87df077e1e6438480eb01de049c30480d5007a34520e2c73b09ea13fc56184c100ba01fc585864f0dde1b04312416f85560fd439d812f095e05bc27a87df0dda0c840dfc229046e194c2ca890283431be43438c9b0522277a0b7c79909ae024c4ce8969095e13d4235849b091610f409380eb01de3a7406a803f0b4229aa07dc087136601344f28019001e380c0488c9480e7277c2bd836d1bca34ac05080fb04f5006600c800102de0d6c04389eb06fa01cc4e68413001e0254481828f0342331c3ee83bf1d863a440d2c0a5084906860078087000200640b7809512060a3c4f5837d00e62734172893b0842247c11b8d030fbe1f8c50b87a3034a27942c38fb511c612040d086d882df021c4eb8087038a247c4f5867f00e6273400c81dd02de28840df416f810e247c00c800f051e05ba0eec087038a247c0fe801883af0edc4ef41c5810e27ac0078073139a00643578313003901ce04389eb00e60df400080190d5e003c04a81d712060a3c0e289e518863e4c4ef41d785ca24ec04389eb00e60df40008019001e07f420a891f11c604bc04a8903051e08dc19587df0fc6285c3d181a513ca07161fa85871ee207140ee8230838b28347c98372834b172c36c846b13e219ec0c38b2f155228f44ef40958b1e05f40528d4a80e7021c4eb8095123e0064039816f838a240a039c087012a247c00c81d707aa021c4f580730032025448f81fd034a24ec15882070cfe000420986af001e32143ee87df0faa0efc50b822d17ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28744e68681000227042638e3b0fbe285c36a86d70b9611ac4f28eab17fa3262015c9eb11c601840048001082602ec64a802b0856012449d86b501121cbc49d86b500c21a0434c804f06220c3c4cd8555008e0fec2618713011e1f7c50b86d50dae16dc2358d450c9d023e1918e3b045206fc5dd891e8113238c340800913ca091419187df142e1b5443085cb123e0284118404f9bfe24ec35a86810c4e022433b86c71d3a023c1f8870f037e0c8c3ef8a170daa16dc0fe891f0b9e275c1ab8100809301840ce86990d9620fc185812b054a3804208828d1ea62ed42878b148057270447180610d02002400084d700563aac397824506461f7c3f18a170f46012449d86b50daa172c7648cd1123d012647182930d960c2c06f80e48057270426388e300c21a6406e802b12760c3c4cd86b50aaa011c4f2824506461f7c50b86d50dae16dc2e58ec908d6247c0c184fb0092020c10240478aaa2854023848d1d3a1b1c09e402b91c6270426380dd12761ad434c8ae300561c6c6ff80610d8e189c1228e9d064612743ef8a170daa069c2db85cb1d9202dc5a7891f030e013c5a987f701f1037618580dc825702840c940e3864a0c8c09580e281bf172c6568ec881bb1b2c15282a301be037438c871b0d2a16c41108e9d0c42011c031413d8e2a18441d2849d1981038e0fc81dd157102a648f823f1d55002621e8001001204f44f782db01521ba452040a985b604f400089c5001227bc18a82e50e6e02a43758a40815327bc5b18547082602ec37a82d902ba02a46e380e285cb04f400089ec85c304bc04980ea85b704f400089c514e627b2158c44713822b944e6429d93d639944824291991609da126c45f0cf908f62d882210c4108ce4298634845b0b64754413d887a002416f8001082602ec223813d0a8e08b46208bad138108b65728ce5139904f64e189eb1bb6273a028c56b02e606c201dc11d08c61342015c6c70d9227944e088e3027a3a72007c98900a1002616f8001001e002433886ad005627b40008c51050a0624000803b127d08265d080e283fb1cbc265870f035b0934327413d8e5e131c047c3f1093a06b2015c00f12760b8c17080090d5a19c416f802b027a07f43138209050a062464f8d19127a236c68e808f1c0908264e68d19120507f609e81fd1de2313a103c8fb1202370c2c8844511e107f664a813d827a36dc64641eb80be02e20f1c0b9051906fe11482370c9e179c48f41ad8e3613ec30c8554827b00ac007893b05c60b8415880090d8e1b2416f84c71bb63a74481813d0d5a24f4471849d048a0a3c1d3899d113a25a433886790d021124217897f07da0db427b89df024a159419587df142e077436b8b9508321dfc53641a7898e19e454a413d898e135c00082b10d8e1b2444e899d1d3a27944818eab074e0fc4147871b0c322b8440780650eee1dbc02388e3025e024c685848510e611243f3879d09ea25fc19580ef078206fc02140478aaa127450a402b80120b7c20980bb0056310433881690cf232546e3837114fe1c2c217402b85be002433882870002003c18a802b027a376c4ce8046827b189c73080bb191a1cac2d784cb0171012e61e831e808f0b7c0048671050e39840ce800f12760b8415886c70d921b4418a8ddb101e227474e80650f8a29041d382790116028461e82dd025e342c24281e51c9a21ca015c19d0da210f409e84d71bb63aac4f286c90d8e3a743388e6103c60a1c0ce84c717ee203c015871b0f1a1f1452080e7008e07ac16e863d03fd00ae33882871cc21b1c3648ddb17ee203c74e802b13ca238c3c683fb029e012c04241778e5e1c6438b84cb173d002600782df00120004628800113da1a4c142818912761ad401dc2b1007602f621e89c4807700043408a731b8a1cfc2ad89e900760a3c49e824511ce347449185cb0daa21cc65d8a64807700042248b668013003c49d82e305c20b7c20980bb007602f40048c410d260a140c486b514fe1ca404781e5189e346449e8d28811f0a3c35a82b10d0205dc68c8245131a258444a89170b961b540478873138e1f9c690832b12ee15bc65d41778d6a0ac434089cb123a11e450d81fa801300ec05e81771c0a07945d98315017629fc43a872904ea09e416a815d0012327c6e38e61101e095441383fd07720e747424177807602f4368831502ee0b745204177993e02845c540bd8d2602ec16d872b0e32132c05e403b92761ad41588681000206b4471812f0126342c24288730fce1e74077843d007632544e084d70522069c14e86271476240c0bb81691cc23c2c31082550b4e16c40ff41ad835a32520fdc28f1a0907ae785817b1cfd06b649d86b5056206b40f58c8c8113135c75589e50e321c5c6ff84cb011107ae16a84d701ce1a04368800108562b8c03082910e5e09140f58ec9187a2dca0f5c6d514a603920d6c6b505621a040008c8d034f247c26b899d113a1b442158ae3053a0a4439785fb0b9608fc36a887310de1f9c3d186370c66069c4818cf916fe15942b5856f13be275c4bf83e90c36061c67383a70be9069e2ad81691cc2277c310855d0ac6169c4eb816512fd0396073842b053a17ec31980610ad6275c0c380c1987a09ea044c6190c2215540318e9d093a012c072400f85be003c4ce8089088e2632044c001134a1b2c16d843d1311) (ReplayFast.packedGroup 6 0x389c59487d08463250c222894c845b13947b38e80845708b40848707045625646db894c845b1a0433f8949149a253a115c22b02130aac0848437124a0adc6ac88cc84571b5436c86b5090208ac492410992161b4415f81090457391446642218b960afc36c42138fda202a104c3f90ca1081e34d8d7a809f1a64027410b85da0a5c0858702840b0b4c13a41ff826a0ae419541fd8d2614c44a68e330d2614c46908ecd016a3394354854b13e907e6137877a83bb00044db80091189072e37986f11d6a123c2ed8c7a83830e6c1d185f2837f04c424081bb856619fc2e786b50db621cc3ce87c70472281c0d7c1cf045607ba0d3c39b074617da028c23b00a1066e50583bf1c322e0c61b41938ada344a0c7c001123e1ce4485417f8b9e2d020bbc94f121605cc47640f9814603e421480a31ac504f633f81730b9e0c4c0fd86650fbe2a6428e412b846e0b32084c1af12ae242c15a892481f3128c2488109074a102c37180f105aa0b1c24c84a51dfe028c0958279000a061c06680f882572e2c34c827914fe2b1c00281870e5203341358a67025621dc0cc81de82570b2c276819a8213028c6b64101822602e207cc9550f8a23044e689d71276247c4f586b5062503ce417851881df05f42c481ca81cb0c2c17a89ef0002255a071c1551e4e139206fc71f0e561342067c6990d96033c42b40dd83c2215a05ec5df17b902a60528bb080f302946e0406b801200744d9403986ca00e2024c78b17b9010e2e580431549011e11f851f1d0e18ca01bc16d15e9002652180088057199448840098056000400489ed051e04244834009800200ac628802b000202f4015800113da135c02389e912da2694450800914e62b1c5558681006e01244838eeb0fbe285c22489831a4a37444ed89e30b86023c43086d912461ad424282e7127d0126349819d1bea369c5cc8b6713b62d944f14047800200ac4f68c5100560004104404394321b6201bc009106620b43f3886d01c500ae05d803700560a3c7328043087a23e2021c037017600ac732828f1bb6327a015c0431c0a111c01b804700860004349802b025e272c02489711d8a34845638ce50d4e2cb40d18683090a01862e18d468093010c01b8dc7130d011e02180370e5236644c340439b6e00de64a802b008e012414789031cc2267444e8093025e002400080bb09ae1c943978eab053a1a042428449087a25fc4e08f0b00ca00dc1fb87c504f200441c7855b0b1e275c76486d910e621b43f3879d102620b419380ef097602a411f823500861a843b7893b024e1dda024cc950126002409783250fbe01244f28a170002135c39289eb090a342c36c843d1276172c18582a080931cbc64a40478056024c00084130176011c1478903113a26744b486991cc2112421e8c9512fe27042638f0b06b2016c1fb803713be1f1427e84f50c5a09e403f807508d627942d781c303960c2c0bf8011031209fc2ad893b1636275c1c384330a060d9c38a85fb0c4216c4637853f0b4207fc41e883700d61e744088a990b8e0b8425d8e1b01a603547364047992a000401580470a8e1a640248449087a0ac44bf89c113360db41fb84c7163a13d438a849b1a7d01264b4899d113a00040158049008e151c3138699012604bc00489df089210f4158897f13820c3c185899b07ee131c49d80650e2a13d42fd86210b4e11ac2d086f101220c843ef87e30f32049c17080ef01a6035416b891f007e29b450081cf031e084a023c12f001227ac02386ad0d6a24ec21e830b048501264f280490056039c0008547191a018403c8699098e2b9468483111bd6122c06f404993ca012464640798d322fbc1858d7c80931a6401580e7062a02ec2638d09009219e436586c91d3a0fc427e84f5152a0f0c05b815b00ba01fc06e40498d32131c684802b15c6378c5e984cf061e0c2c1fd844909fa13d44bf899f00f201d402480dd8782039c18a80dc80933a7466f80e50c7a01246a640e58ca6161c28840df881e131c50740dd94820b740c08e84817f175c43b40618bca375a024c5250491011e22983248057002405d802b051e011c02487211cca1cac394829d118e23ec7048fb512021a0409d893b0d6a3542024cc95017600ac14780bf053a238c03082c712761ad400082d500d61a04023800909ae0124755404780560a3c05d8047053a339405fcca311c5011e015828f001202ec3408047017e399446388fb1c123ed409d893b0d6a354410340bf992a011e34c86a70d0200ac1478009000202ec48188e300c20b1c16a893b00d61ad402389e5009302fc6a8404791c639842aa80dd187a127424680f304f23a74023861107f6097c02489fa81bb13e42658abb00c500ae01580dd01be1c8464a40df94fe325206ec00100561c941168bad11c5011e34c8e9d13361b1c0bb402b8056011c6db87a6811f15945ae40898b22370a023c02b008e02246db844711b5022634080091b6e3bc47da893b0d6a287469489cb0b96355c3fe404b837624d2023c02b008e231c21e804a809f0c2c142404b88923e2a023c02b087a1a040048047058e24ec35a8a1d009633d447d8dbb139608fc2e583231432394a025cddb11f238dc2248974808f011c6ed84471899011e72888f8805700ac02389ea80930704042404791c60b1c49d82d5123e012c21e80090d6a)) (q (ReplayFast.packedGroup 6 0x7b40f486328a170cc450184f781620a0a276c69117f2114a10bc6911b8a376452c407f8676085c089807f00c513a61608a4089cb04cc14642a185660a82271c70d0d4d137e35586a7082e100a1b5c53906d5086e29c821a863714e418d423d8a7208f2057cc07015d081e10380ae809714e402542318a7208c2267c53918dd02fe05f80ae897f2c7c05744bd970e02ba124c539049112ee7c980ae870314e41c044b19b0602ba256c539192105a60b480ae89472b140574333866602ba249c947015d087629c821c892330c405744838a723aea23dcd93015d11be6fa80ae88bf300c057445d989202ba229cdd1015d114662580ae88131024057444f98c602ba226cab7015d06660cc80ae86db0db405744378c2e02ba219c549015d10b630f80ae8843186c05744198c1e02ba0cbc197015d105e29c859c882b15cc05744118d2a02ba202c69b015d100e34780ae880315f405743fd8b0202ba1f6c583015d0fae29c859e87bf15fc05743dd8aea02ba1eac57b015d0f4e29c8620879b156405743c78aa202ba1e1c54f015d0ee630a80ae876f153405743b38a7214421d8c50f015d0eae28580ae86e714e41b943a78a7218921cfc5390b350e6e29c859886e314e41b8437f8ae202ba1bec579015d0dee0c1850d1e51009e013885686ef286411043238d6a0c8a1b5c2270c490d7e1f382470c750d6623c8ab286af137c2718d4686a70cec19f826105ed0d3e3918abc86531acc23786d2864b172c6074323856a3b2a18fc0a504e50c6e7a886c51c7e0a8c771821d18710c6619f833b05fe280a0dfc173037d0c5e1698f0885e702941b28424815f02bc4ef42e9830e29520ddc0a51a9102be52080af1392348c6db81ba815f0aac05789af05e60b0416882d3059e24dc46f89e112360ba471b844512f50ba634086b5062a259444c88ff14fe2b1c65b8e250ab6278c685823b0b96349c69d860510ce17fc3ea83bf0d7a2fac0d5c2ed035502be05782d312a2000467289e2815f1a4c0578b6112f62e3422588bc8377278c0008950815f2784155869311fe02bc4a882c105a20b3c49b88df123606ec45e86a90d4e027c52683350e820334017859c8377120435a89510d2626544b28899037608ec13785cb10ce21b4437844b077e20b43d1897b0d52156c2c58cb70c7618cc4e989e307ce0f8430285ff1a2623d40c58c2f14da19ac17441bb8262120435a89510d2626544b2889913ba389464e8b3d1dea29cc4bd89d30ab626f433f85cf02e60a7436d866b0a0e1414433886d037620b40468519184212c4174c0d508a902be47f89e1055600044f18317117a02bc77889dc815f0a3c00089e301f2237c2408245008629fc17480af123619fc0c189d2862f278400089e301f2237c2408135062a23fc15586930d521a9c04f8a4d0ab61ca413c89d313ba05b462d867f048a170c16686d91b821f7c0c088730a020c9c48d82dd0f8e0b7c0f786cb039a2cfa179c951001222f451682711ece10e44de42e993be09e417488df04ea0aac00089e30e521c844ee89e1090228b445e8a3b051e1f7c0578a170cfe1b6422589d30b6e319c4bd40af890204d41958d470fbe170c2e58a1713a6246c5db80af126d0ba60518097135e002445e42e7964e0d9459883a485cb1ed43f38323036206dc081820d00dd0b8650b8a9902e605fa16dc67f0b8615a428a42cd9532285c5a442cb82122552158c46317110a961808b5a84df120411041638cfe09bc7b9404982c6012436084a085431aec14b8b0101a2034c608429d832609be2e78e9484d71afc576425f8d8e1872121c35103b21efc3f742358ba207d41d9851884631a4c116830b15b21b2c02780b10312087429e82a90bf6212423180de831b180c0c685428407180469e86330cb2362a0e5cac70462125c39b82030dde072c2f482348463339411842358bb614a43768b1718f508c656385730b1625344a18371087e0ddc4a5422d816a2b62084c10914fd08ae223894883fb0b1c46641d5905e3dca084c9531c2a1a4c64e8943020a112c455410583fa36dc4ac810512ae04240ea8949013e222c4a289410d260f747b38279171a254c526894b02da23b44a78dd504be25444a18a111b0232fc14282df1bed07f6082895703aa252404f894d045a1be434686a7149a385c4a785c3045621b44168f6704f2252c0b68e1d12a2374475f410583aa252404f8ce5020a08b20eac1d5046207f44ab423183aa042434082311b6e312c68d869312b21aa46d3895112a61abc2ad88ed0c0208d424288cd0486242c65f85cb1a75090e0c18e0e846b07541188c4b0d261b941b889431b6e25644a88d1b12a6180435786870d0204245f38867077e1bfc2578bf3048508c64a68d6f1a4a075644589451282253c341823106ea2dac6e888ed12a21584281823512ae042412f894d08f209ac04489530b8608ac433886d0faa282c4168d131c3a145465e890b02da0d3c21b8e0f0cc2249446686b503aa19bc137875d0fea10e41b5894b1db615020eac88b128a25045508b5b05be266c03281d484d7256434384e484bf04246e889511b6e2e844ac89530d0e37543ca86010496067c7054235846237444a88ce512b21a1c5d684e48463250c118823512ae1cdc53982438876252a11ac94f1286026c1188db712b2042434986af0d4e) (ReplayFast.packedGroup 6 0x143c4d3410788ca119c33e4057914e0024485400f801e267202ac9f713462f62029c3f702b200ea00cc36d0709003e00c8985020e25bc1e4810712de00644c2839507260e4402b805500a61a9c21d800e879311142bd400f8d22003a083cac70032261408389a1079215ec23c86810ab616442c583df133226441e585c30cba396467443c994e62624355855b0b22162c1ef899913221a2c1e54019803225bc2af83c9087e26221e4c01912de157c205844b1162022604f8d6c8033267408389a1079e0f2400c88b114ea114c1558a4d132219fc04486a9193a156c4cc85c30796197469840898d26267200cc99d072a0e4c1c8805700aa014c044801919c611441b981c6803326742298019133a1a4c5638c9d0ab60f2c4cc4089803226743488b6111e6022429789910ac20f2c64e89988a5f102c297408988a6267200cc99d0abe041c4d0868516c223cc2c0894500320a3c4d2808913320914388857e8b03267465b89a50d0e114a2bfc0f911a5157e2af857b820e26742a1853b0af50936230824c8afb0fd41b68ef28af7251400c89a48af310342448be08ae712241d2455f94fe267228ec3f1092a13d20d2c34903490f2e08389a1079e0f2c1e4851c810313e404084f48a6f1a5c2638d0888bb126c37b4107820e267422e89450e7229ca22ec99d000233944d24107820e26242bc857d133a165c2bd41078ae6041c4c4868b0afe2644281845d1416213c2af899911e6320c29b89448aff15f44ce85791312162c2bd457d933a2b244d28001151225122afc99d0af226242af85910af710fc4b7455f951a2672083c9890af2041c21c8984820f26742b9839507260e4402b805500a6157c4cc85630aba15944b78ce3020e23ca2afc99d0ae615ec4c8855f0ac225bc54788f28af736144ce4579933a15de29f8a7e8aeb0fd43294573933a15cc4d284111acd15ce4ce8001080625142b8c7390d4d15664d3814702b2263c4d183388aaf125c379455589ea13fc08b8159086f018c4c784370ca1154e0ab84fe82171aec085429d8cfe0a7209bc28f026d0b3633f82cc827b0aec09e40438576010a0c6c5650319033e18580ce83f70aec0fd4111822a04422a8c0bb1cc9038e02e80e289af135c3a544fd89ae1d1a0afc4d702bd12ae26b84aa8953135c25443ff89ae0ffa0aec4d702b9134e26b84d289a3135c268403b89fa00ea27dc4fb007513e627c803a89eb13d401d44ff89fe00ea0aac155007505660ac803a8283050401d4145828a00ea0a3c14700751306260803a891b123401d448b891600ea278c4f100751226244803a82af055c01d44ef89de00ea1fdc3fb007513ce279803a87ef0fdc01d43f587ea00ea275c4eb0075139e273803a8993132401d44cb899600ea262c4c50075130e261803a898f131c01d43f187e200ea24ac4950075127624e803a8937126c01d454f8e5e00ea24cc499007505360a6803a829f053c01d449f893e00ea2a6c7450075152e39f803a892f125c01d45498e7600ea2a2c7250075150e3a1803a8a831ccc01d415182a200ea29fc737007514ee395803a8a731cf401d4537848a32ba28ec5c30a0639a222ec3cb079e14ea227ce2f1361106e1e1845d0b4e128a015ca99005509562db844e83b709540ed43799e4e06545ab8aa285b70d3420d866b05b500ee01d89cc8223044c0888aac85e704cc747421387520d4410983e88533163c5a6426382a631d2118c0b11bf907de2378e6716c90376340834d0ada1464418882d0eca21b46f0841a807707dc45c803b1e11011e16f8b5a807707dc45c8a2d03ee22e41188271000a00ec000894d0812054c066403b846207dc45c89d1096211bc0c389c70532114c4bb8569080606040058005196e23ec48b823b00b6017431389c705561474368894d04c60b843ef8851008e0c942fd83d9010a04940a4832705ba0b7c11686cb1092146c06f803b07460372118c187138e147414c85c30cfe05b415581f711721b44281855d1baa38744e88693105220b4505886d02f61a9c5868e531d62060411882dc853329fc70a8a290a6d07de0fb89c708a20a644d582f3087a29cc4dc42f385e60a644d58009129a14743408b371c2a18042b28a4105560b3c48b85cb047634f20fbc299135600244a682f306f214740fb86af148214e428e41f786f20bcc14c89ab0012253428e89d10d262c340fb8a410a730aac16882cf11b6245c242816283ef1ab435a893b058209d417d883b06721c5c0fb8bc086f30a644d58453130d0bce14c89ab126623ea14cc3790a3a0bcc4e3867f05322744000894d0a7214fc3e68917059e31b229fc51d0b8600044a686af0cfe22544c688fb13e60aac16787950e0e1b7448b8241045e219c0b88a0b077e386461b84cd0322043c6f44539853227440008e1514fd0a6614c82f3138e0de405d8cb7129a399447d85610a06104c28e8961131a189c56380f9082e236c61a8375057a09142e1828f0cfe28ec6a387df090e2a6450b85151f36206a1bcc4030d520f7c0528279104a102c1bc453780022742298c2e10f5d0bce22882f306e6071c1bc42f388160bca297c35b034914764e6851d129a0004294caab14fd14960b9884a8a1f143c0a1898e8a470b4c636451d9906273a28dc6991779144622b83a48a1f269c19c82fd1e4d07b64d1833c83d3))) (q (q (ReplayFast.packedGroup 6 0x9744f28a03045202dc1b98091037a0a0472d8806812327ac4f280911506275a048ca430f29020e481808314060bfc0fb88c117ee0c1a041c1f71182240c4aa8001001227b44d98699012239d4041878d13c902460dc8a54810707dc4608955001226cc481800113da1a6473a81db014e255400089ed120600743138e6106ea0e6c0e4401d83ee23044818197026608cc313801d12aa000400489ed136603e40b48a411cea398402782df13360aac048822903b6267c041891f05ba0ccc4eb85c704ce25fc2b48d5d0a8a125c27d84c714cd099e48183ed03931f14133409192aa00044f681691336065c048897f07da0722048c8c112aa00244d98a41000227b40b4899b032e013c07c809118020b72048c8c112aa00244d98a41055605a416f800113da36cc04886bf123e0ccc4eb85c70ad2357424b82e505110076481825f003a25fa144c133032e299a12fc133032e0fb414282ff1346280c0e4401d803a07dc1cc88c08467240c4f284010266065c558422387b208ca016c02d1e7907de5b58902808b09fc11180631d3e01120bcc90704be26dc0bc8a7f1ec2276c4c1834d0ada1a0c0fb860312463c447bf88e7058a121449d8d0b10da1114409882d0a9627a469c8e5f05b505e61448b5b02f21eca144c69309e62ecc1448179844605e2279c6930d4e1aa42c88315013600bc5168013019a3b1c27985bb155d097e7b0809f14fe09e412f84f70b0700bc06644f78d263d8453f809f1ece09e4064825f14ea0c540618013013a3b1c0788aae84bf07dc5c24179987e114a08ac0b100be21ac08a823082ab171c70d8a9b0a3d032e06a80d10b0501160aa80ca802b3dec00a80338022358a00ac4f7172e182c4e08593137e20145d1897507fa28bc4dd84f7018a252c0198015122a171c02288d902f220b44298c0b04bd05e65b28b8d135101164df89bb122a252c30d8c0b10a2285c672826f138500560198179008a026c00a461b8d3214ec353460b89ee1a64411450b82aa033227bc0c5129600044e243798d321c7c42486c716a10c660ab80cc818b05ec0624263887e37544e140c584c60de427b80c484c70c641bc8263006606f40f644f786320654131850a8633098c1bc83190c36280c19684f68a1702c413f8b3900c50de6305837884c7142c0ca809b1e4e098c75180c68a17142c30e46258a9a2792062c09b018918864d889ad11ae26d42e184810db1187e22b84d08c3b00b40e1461b83860de401981ec828b05540a280628c2f266c38c461587ee13fa309c3f509fd183e1fa8648865f22d4454832f114507f630782c103f9183e6a189248c17093c79342e7814a0b9a304c54d02ae0cf22cdc5390632166c0a38a030671181e12e86070a9a0ce2303c54d0b3513b627688668c0727bc55585ef0e6a27a461286030c0e248c3048f7f03b9182653a844b1189181e54e8c0b02e626dc42d8a750f6a35944624603984a0dd428982d71246112c0fb88c48bff065c17945f19e4e03322f7c9070bc705ec5b588c50bc6002452a89b68bc7178c4f685eb966e29fa02ac69f00a9178e5b588c50896260c71b89ec8bc3173c36c458f8a9a34ba12fc09704bd038e38e80b501c6264a264c4970ddd13163d18a050a32084c31d447784a630fa088c2c1134e387c088898e85d7131401d429982fa0a6212fc14d019908660a384c90075085610c82150ed2097a150c2b513f9042e24d86ee80db0efc3ea82b50d5e171c0b9823b0ad6349c69b86cf11ea101c65e82351a7a19b4335806d05d6042c5c7858f0542034c23b86fd08a9177e76983228bb7356c193459b9346056418c40d381a603542cd45d386720cec0a38a028b9b29fc4d945c5828e05640314585898213d2057ccb7136e1d040578ef50ab6164c2c288f7135a140c274892f0d76290415582cf05a6244c69b89b48aeb16542ba45c19ec222d22decf43019916e601a89a316b516c635a816280330fd41ea836d1646006221bc54d02b2051c21b457d881a12244f8437d87aa15f2075c0d3011a03aa0fbc9830d26276c2d8854b0e6a16e44f7893f1f2e173c72288e703ee12044db86d90d522e34436837d120e20b47b945b193b6260c18a89e90ad2171c2d884d7181616ec42888e7153207dc4db8a75013e1bac21483491f2a09e22d8c98313b627a42b4823f0d262aac7cb86a90b6226dc04f8279171a05b44128907082e19ec20582e106de1ebc428851f0bf60f340c481b30026007c21484f1019916c67cb81f70b62239c0b68e450fa21ad449f45bb8742135a2dcc2ad0d261cd44f785cf0cfe1ad436a886d105a1aa42c9837d1ee6241a2d8c1f711ce025c13c41f7857216c44f485c7088a2aac242822103ee21b4483882d0a4916c6222854a8b5b1a4c33e459f826619f22cec3510fda1192172ce11040d003e00782e4837f003c0df42a1801e0a822cdc00f140101be007806e80cf003c0334347801e0d1a177c00f05dd16660078df68b1f003c6d74345801e0d12055c00f01551636007862a8b07003c5364581801e32821cbc00f072d15fe00787f08af7003c400455f801e1d7a297c00f0ef9143e007877880b3003c02c4467801e1dda232c00f0ff51176007875a879f003c50343cb87e213fa1e4c53908b90d8e0c38362872b017c5eb43639d7a19dc2f483630a690e4e25b84cc8723) (ReplayFast.packedGroup 6 0x14cc2a888bf09c62e344d844e388de02bc299868d0aa222fc5b0837109c602bc29986070a76182e21c89be8c0f02bc7358532815f182c05780bb0c0e29cc21e89be8c3b11144be40af871a02ba305c0c5117d181e4f288bf0012254c22385428c070b0478445ff82ae163e2c780568bf30fd42c386528beb19ec58845f1961e3ad425445bb918229fc2c8c7210e7216422d7c23b1b1d166e2e38c0e849b0ecc12645938aee23022c8c8c5000222aa21bc3f507aa10da12cc25900ad117e1ea845e8307060c02b45759902015a1eec18707ba2d322a9c0a5108114be1d5859e86f70dec02b40a98152015a16bc2d700ad142615f82e0880b0fe401a838e87cf0fd4202413f8a5e1e8409f418d8aca18041f183e707c212dc25c858d0a1230bc2fc818c8a6f0fd421b84f708ae00ea29ac1fd04ed02be05789b08a6727a4000810889f7276c000894e89ef0fd42a9441988323a72279c67f0d5e173c36d44e583ae384226dc48b09363a72259cf0100ad129e00488ba88d322dc00489a888cb195c6b840db8476036a231cdd91b8911362e5832514a61b6220dc105115510160a2803a88030eac20d43ed88f21a0436943c38b862f2a1cdc12109a108161d584150409095e12b80568287050c0908dfc863f120409a8d46832308cc0c8427591c6062c13a88e511ba238c1cd831f19e20f0c65b88e687871ad418f82ab10c2219c1df8a0b0cfe0f0c16f869301810f0e08c8ec307fa371446c431f833a0c7a1cdc8d7088a10e47c5427591c6237418a819d0e7232c423d831f0b9a0e6c52f86f70de2239c5bd88d50c0236cc13a85970936015c0b688d10b8e3b621cdc3151962166c2db873908f60c5465888dd0c4e0e6c1358b0f11ce2dec30082750b2e05b476c88d08737067418a8cb1063e0f042548db303810e6620580fa863f2bcc18f431b85ea0c6c2ff43818d8a0b242ab431b85920c6a199c4b31b5508461088fa2863b08340c842e793d611bc48241c585661aec6f781c501a50a9e1c688ec85330904581428b8d823a22144c363094e12941734283981a30b2140c67707621bc475a85f284b7136c3184251813e00d42f8411d88c60474268405b880a016a125c54f0a6d091e04f842884671ea422e422d875614cc29a837f0be9081620883c283ef1ac43598464837b153419d81bd067101fe03f83388227044c03141bd828e263a0cfc40b104905ee2a6857480b7102c02d40c182d20a9c14240a79c021392036c19d10e901ae5ad87b3022a011202dc36d089a217409084d280af290c02b89190182016c48f844b1a4a243202bc19f1216016c03688e9051e05ec035891d197e02ec02b8913018204ec05384d7124219fc2e18d4701f21204464419f83ee244c77f891f02f61cb44918693014e2484060805b119212040de891f02f601ac48e80a712421aa45b084530ab6162c47486011232393c6ea819f0e9d07de053892102f6247c39689230d5e1a4c035891d01821a0423c84390dae245443381f7121a3484229819b123107de224805a837b112c48640a78da2029c0bd418f86c60b4c59982048183247c060818b8a8629fa060c91f1216000430d892280b7247c0bd805b0182244c48f818b123206f4690818e831705ec053891f0316242c39689230d5e229c060891308f21a04035891d16d623a42e184450ad61b4c486886710da21bc505882d0f46114c3008e191c3a067c319418b914e247c349817b014e1b44035831509ae24745b588e90182244c0c581bd888a24320c5c8a7048a062c0c7c4391229062e35483df062a1a04271822d070224246aa871d06b2049443987e715a62d6a0bdca7f123d030648f8a7f123e1a4c35488a70182293448c40c182f6247c05380c11246020c29d806b123a027c33f85c314ea09e40b68e1b0dba20b435a886d12761b64240828a82f7247c2ad80a70182248c65b808316d623a4035891d197e14ec22883df1232243433f85c307c624a45cd86b514ea120412840c180d62474053891f16d623a444380011216150c53a82ab05822424563855b149a24640608453121a022421f840b12290306357886110de1e8c43383bf1416170c30086870a061e5449c8d330316091c2c640a7923e24840c78e3080d701ac48f4083855629d202dc53b0a86016a036c91f00021544491406b8e521d0402dc9230002242a02ac2b50cfe092c433887310da1f1c416806c803b240c0bd80831206029c0ca823300d627b40c4801d03ee230410289eb037a24ec060805516ea181c4eb81b913c9015610289eb01820a044e0805500b627b452a89b3059e0b4448f88e31a1621b4416828313ae096c64c42838372173c4f28b651cf225fa140ca55087a26ca133c8c1049f11044e041bd89d2020a060c2ab056e0302035c08312060c0403580a7032a06f4119c1f711821f1452a81db888e26ca0e4ce6315b106f62a081bc838715340dec5c5067906e6706824a823339f419140b78ca2194c2d3836a814f1f14481806b1bbe070a041c90303ee23044aa8009063901ae0fb88c1010601ac4aa4091823211a2041c90303ee0074041897f01221f141024091918202444f68a03049e097457382ff016e04844e085af08821502048ca0305fe09741148091050606e40de80a713ad06f64f589e514621e52053c2ff050e19cc14c409193d6)) (q (ReplayFast.packedGroup 6 0x1a4c4b688a1024e17c427d412784760a3c0ff87e30f461f843d887df15321f043cc82b9001205cc2b585c7181608d428c80510b5e07bc11c8351041e059c2d187eb07e616743db8467011a11c409381d88bdf27b434985ef13b617c622586e5130517be25b89ed0d261a9c2f1890703060b8c4f4873913de09bc225886d130620b47b984528a571a4c18d852b0b93335c013452b81ce060c34982e3062a17244f782d3184a2de453a85470de217c40e0852b1b1117260c185e3120e0b8c4f4823b0d26172c137886d10de20b43d185c913b61b944c185e18ade2f2a2e4c1830bc6241c17189e9047615ac7b983c308a6260a2a8c54314e512de716802688630adc4fe42f78a9a0bdc0de43938d5e0e4a128c05d04a1100615d85e087bb0eac1ee43f185be070a102ca171532344c2e78be283fb0fc402b406b885601aa013c02711c501ae00a806a804f1a4c353802711ca1ce43908204804f009c46e81fd08a109d620a840305c6205c20041fd94fe07f429d8543040b239c00088cc83fb0b8c4708275118e159401388dd0306172c11d81fd1146081447386930e5a23340fd87e30f462f2c37288d0840b009c46e82e311c2060c2e58275118e08ec3578269095e12dc46c8d2111a20dc41eb8d4f11ad07f601388dd05c623840c185cb04ea231c11d81fd11ce1abc13484b711b2348452688d107ae235a0fec02711ba060c17188e10d1a1cb452686e5119a235c46883710d0211e41f18204804f0b8c47081830b9609d4463823b0ad619fc0b981fd1c3a20cc41687c710da103c4738a7f0e5a23340aa82a1057617ec46581ef10920734013440f8cfe1f320fec275118e0b8c470856b0306172c11d840f08a623440fe88cd00020aec47382e10a7621445e541fd8862228c22988d1081e060c13a88c705c623844678883062a1cb42a188e7088a015446b81fd14e910c6218845311a110c62078275118e060c0b982e311c215ac11d8431185a1ebc3d882e110a60aec1e18543119910c62078275118e0a3c466844b0a85103e20186a6828710d4218840f0286134a200c365080100ae15d867f0b8605cc015454b85760b8213ac275119a0004473855116d6228a18dc5430d4d09d60c58a8705c6238413a88cb0636152c4688a8705c6238413a88cb11ba170c349846f05ea32dc47380c1106a24e22c8cbf9109d152e23782e311c22a1c46e85910b8619fc2cb83751f16297447386af0c02152c699822910f221f454c87891c3636a470c4591950e0b8c470827511960c6e18d88e4840b0aec11f85cb0db22e6c43785630f46392c102454b8d5e170c6b843538cfe170c430882f12210cd62b488f08053100c353827708120cd401442cd82e6173c15f82cc810b02144d142f785ee05641a942e38c4e0b8c64981088a531b0c58744b399062602171cef1000217bc2a58ef100020b8c46284b30a5207ec0c145299de2000434982e3193a260c462844b0a51152e77883151df213ec000869305c632744c188c50fc21ec42a58907051e008c43281828a973bc400085e289c70ad40c144b38a9629fa171cc9305c63bc43138109000217ba1acc2c107210b8e0ce8ef10c4e29fc3a0817902110b6e461800913690b162b38d9484ab22bc0048972816f02dc19e422b89c624020c1c6930d4e12cc16d8667030608ac2ba84470ca908ae33384b30306077416d88b50b22198420d88c3118a11e4340862f0d5e22ec2e184450da622bc26e84528307199c32c808b09660b6c39687210e52182c337822b030622d446180a10b92228c1628135114a091434088ad11020d6421c887310de22dc3f3879d0f460c9c578844505c603544578d2108a622ec2418662830712cc16d8009027626d447b8e47051e235c24082bd1d1a112c03087df12e626b450b81831a421b640258254845712cc16d822b083519be25982db0aa23cd445a466781361962331c5c314dd05e600081788cc3164445f865b0e52077232fc9430e72260232dc1090e82182a253c4a7135900ae147824517022cec01587de8a670b5c0528181830209ea030c67f048a018216dc61b05b5129e253894e85b729fc16d82c592760b1452042db8cb20b6c0008b9305b600042f1841302f2077216dc6590116152c2a185330a7e2564082841b12ae354c466865b1a161214433886d102620b421e894b05b613ec690844912850b6e34086930d5e0b6c0cd865d88a6250a32dc543014a195232cc18104f119560ee89488c9b279414086931c6a1a9c4f2428193ce279437c8c830a65079637885f1038307940e0422d83ca0a020d6c1e50459015e0d68056830b061402b439583ca0e52227c1e5089d069e0f281a682ef07940bb40bd817a015a067c1e5019d04360f2810c81670794059463783ca2c52317ccff00ad18760f28cbe8bbb177402b45f783ca17da2f9c1e50be509960f2826483c307940f041df83ca077a2f6c5ed00ad0b760f282dc8bb3176402b45e78bce015a162c2c500ad06060c0805685ab0b5402b42cf859e015a305c9e51362279c316860b13d214cc31789e5087226fc690861c8c5f2794563857513aa1abc23c868109c624042228bcf12fa1b4c0ea83de8c17279465b89b10c5a254c00488bf1ef6182a316c9e50c3627940c585328c570bd47478acd058201fa303c22707a5138e4f280af815e) (q (ReplayFast.packedGroup 6 0x25f212dc0a504b5098e000816684b7116c213425185820bda125c49517c108ce24a8360842b12541d241df85b6255a0e4c2c1067502fe17186270a9a033c7554033806602fc361854909162c3a089c285050e066408940bf817e00ce019816705c6033a05fc549017e175c36089fe8373055c19f41198a0a16fc28b40cb852a37bc0e780ca817f39bc16983c9074900ce05f803309360d3a05fc5e5006700cc35f8549074a130c24580810d32185a019c6bf0a9218444fc86bf0bae1844125854905c6132c08c8b210c9e08543c6806300f606e405f85b506e614341f58033070d06e626585490c22175c08c864f0d7e085402b851b03bd04662eb84e7069d03e6234894a81bf08dc30e8952819f00044aa40a38146009a034ca41009f240c08c88ed0002059c0278ce51209013e481811911da00040b3818300d223dc36881b91206046447680010d2601a447b804f149a23f433f86a90ab6059c30d818305c608ac2e5812b05560a4c4758dbd090209bc0b68b9b10da0f8c4168e1d0925013e11986d11206046447680010d26059c0c1806911ee03e416e86cb15b20c2c02781c91c0218dc0868379019e0e8c09080de84670464476800102ce08cc481806911ee102c475818305c608ac2e5812b14e6371429d855b04de21bc3d18bcb01f623c2119c06911ee240c0c1811911da1b440008167052606e607c82dc8233240c171822b030601a447b82ab05a60b441608905004e24ec35a825111e232dc0b3811911f21544690840b04de13b447e411985c608ac22986b5110a10ac1b981c711fa1b7433f81b90f2a05c408c831d041a0904176823284a3240c0f286f9000e2294225818a83cb32dc0b3419b84a210220c6c40b1d2d0536112828481330a9434f8098820b263c3044069920601a408288ed0aa223e421e88a50287186c003410592060004071c61b02cd01a6481818305c608ac03489050b960aac23c86d910da20b422288f101c623b40048693114a1aa4229858b11fa38740b68a2c81c7240c06284471149031665b800680d3240c16988ed000200a66728166800f059c00082e30052254c0038413062e182a014c1670052000405d8317083500a6014800700d2059a04cc5b901c502260a6802680d3000405d841b0316060c2e386830a260b8c03486af07da219c436886f14160efc41687a301122dac22984830d0e140c3008e1b15ee133461b801b06860844199863303ce12e42d240898306171c03486af07da219c21c84450176000420d895b111a25d434886a90336124c02a8cdd127501a60c185c70d0601a44c083e3153a0b9c041c6010ee101a60c18b6b08a61f3448240298052062c0b3800700d2349422981830106104c1718b6b112e258c47e808913b21ce42b882d30ce2335c0f2408984761abc2e583ed08ce09a2041c41300020b8c4ea858b0d562a2432d406980d21a4c18d802880d3059c0008105000e01a4228844512f101a600383711dda1a4405a81428053059c0008104800f059c00080bb000e020c04c841b14ea01a41698029149a2762023c981087e270a014c2e30176000420d8a7505a6279c0c1823b031a24ec35d81730b8e15ac01484531ae2372c02389c280530b8c05d8001083629d416989e70556260401480890816098a04cc00702ce000404c4083800e059c0008083013338842e64083800e059c00080bb083629d416980c51209001e0b38001020a001c034407d89fe3a6c01d40698a861734353809f00d1001e53f86d105c6135c00386031275001e0b38001000e384c4ae88910da20b8c26b86af0306172c06288f7047601544d684511e1209a4168846704de009a003c6d105c6135c0b386af000e01f4041822b0132114c0c6893b09c6058c0c1418d858229d204cc2e30a261b4426b80c50d261aa420b8028810701f436882e309ae059c12d8029813e00a203ec5b30da20b8c26b80c502ce063404189d508a20dcc1b282e3087e25f437285f51f0a162c33a8553070a0e2c03e83fe8107001c2388082800f0eb40038481004d001e04c814b000d020e041816710ce0efc1c9843f04ea114c4bc418d8d5e000471188f9137611440c684cd10f221f450b87a308e2020c49c83ad06b625d20c6c4510aca1804343889312be11c426c808310ce21bc50587a3031a18c2238c5cb0305119e2b286010d0e219c4378a0b0f46063431c446388c6353a041c0830db1096e30086870d5e170c281867f0aba119c28a8829105a0efc43688530dfe096c36944678cfe170c3578349075a137436943ad88d6120421482898132009a110c4ef0ca1087624c8026842708ec2e585e083bb08741424179886e184a0a8c151004d059e2f189ed02ce231429581790209059e4f686930176059c10989db0bd6077437285eb1792009c0c182b90bc6241c17189e9130629fc5558a3b0fbe285c110844308d62fec4e2421382ce27b43498213166e1a9a109c9ed05c627a42f189070ad6060c0b9816704762284004828f0aee27bc2a582bb0fbe1ebc4288cf91dd60cac7468d65064a1d4410983ad0f85059e05d89ed05c627a40c185e3120e17bc4ac81dd02ce009c051828913b600ac57489ee8513060c2f1890705c627a411d86930dca260c2b7828913de172c0fd8d5b17950a2616c828882cf17bc4ac85e3120e27b417189e90306) (ReplayFast.packedGroup 6 0x252c349840b16c223b43e683790cae1642247cc2514fd118e0ec87b919a5085e25583611c6e250c21f894b08c6085c09084b1091e367a21ac435024212c2017c02f012e03321d8c3b1084212641e6825b06dd12ae25e84ab0cb9130e0508276897b106c22384bd098638dc47644c38bd612f40c1810914fe14fc4ab840f1a4a253a260c4990c0e124a25ec9430957112420d42dd8bb2015a073c0e705b9057e073815e8953039c254415d81ce12aa0adc0e702b503d6073815c81c3039c070402781ea009a07bc0f7004d0b5616a802682830504013414f829e009a24fc49f004d127624e8026891b123401340f181e2009a050c0a1004d05260a480268297052c01344a5894a009a161c2c3004d0b461688026812f025c01344bb8df213f2258c6f909a50e9e37c83a689471be4311449b8df213520b3c71f02cd126638a816689271c640b3448b8e2e059a241c71b02cd11c6265816688d315040b344678a76059a210c42102cd0c361868166860b0c140b343038606059a187c30f02cd0c461888166885b10b40b342fb85f6059a180c30102cd113e30c8166885718440b343b98772059a211c71302cd1046398816687ff1c8c0b343f98e4e059a1f5c72102cd0f3e3968166879310440b343c38d92059a1d0c6c702cd0e4e34b816687231a640b3438b8d96059a065c2b301950e2600d858c82ab15740aa431f857a0c7a101c687040502ce15c80b281b7159406d438585c6137a089c13302250b1634582c486fb15ac2cd43798ad616ba0bdc25d02f50126171804885b7143416d42f789160bda1b6c2e31e39001e672800686d709d471040af85c602ba1b0c27512910d6e4bf82e312f90d3e44e82e311350cce2618166863b33e43b18245170215ac6b284c48637230417188be862f25a41718966861715140b3407f850a01fc14342f78a7214a20f0c1e1055109d613a89b2858f0b1c01342eb8fd61fa430642d985b2009a13ac00104ea2a142e642758306000413a8aa70b9909d617189b104ea0bac47b82f712e6084c42d87e703f6170217bcd2504e90bae13a800102ce1a346d342758002059c18a89ad04d626cc17189b1089e173455387210a760aec13a897318160f8c15b8851125205cc50b86b511ee18845d7893a84eb26cc00081670d1a09d45b088f684eb09ac4d980010b9a2a9c15d8ed302ce14ec3908275135a0b8c4d885c71e72046c41686b510da24ec7da862084eb26cc000816704ea1c842e6427584ea26d215bc2bb0b8e302c2b4882b10a109d64d9827508de23da13ac9b30002059c2e6853b04d60b8c4d889ad062a113c2b5854b10a20f0c229897284db0e84013426b830626ca131c30b02cd08ce2a78166807315f41ad858716260e9401c867b0465096e2638166837309742a681b88353275c13584fa82d705cc28381d104da32f40b581a903dd04fe222897e81fb255415d80230a62219204cc2370a961f7c6d6408b881a122421140038ac2000c149407d86da0e1a02dc0fd004d00d601a850a8007156c001805b013609e425880130809016e4f2856b07ba275a001c09900b6275c2b589e500fa02fc12d88c100063db203ec2630132255412d88c104ea009c02d89d70ad627942b08003136622744b4829302ce156c138848506b224ec15b82eb06da270421c843707ea163c27b8537007605cc2e784f300fa2f4443980ff024208a43ce87c7018e07bc11c808b039e074409f83ce85d7098c04c895500b6275c2b589e504b623042b082930ab610241fc8153006a098442a800d071109d604c826312aa0b4404c825b1182016c4eb856b13ca000c4d98275017e0a9621c8a2a84eb026412d88c104c6255402d89d70ad60e444f2425b8132000c4d9844704b509c664189ea84b7016c04c89d70ad627942b0800313660a4c00c8c8c82cb22ec2b588be81330b8c12d800700b6000c2ad809902ca15ac45d425b80b6098c4a9856b129d05960ce805b05c6120c14980030ab6026405b856b088e26b202dc55b00b6059417181b508061aa20b2ca4100b63b7c2ad83ab149609c4293405b8ab6016c1d58c54816f150c25e405b8006098c2ad85650596016c04cc2e31512182a02dc2630aca0b2c0b386870006156c4d989e500b602dc21c89c1088e026446040b7816e15340b283f51e36075c12d807c83af130401d40b787ea15340a385c5131e17e432885d506d6053202dc56513ca098c16580031366156c02d83f50a9a1a7c4e081d7016e263c0b2825b87ea0bac78d41d782ae10f4460418d8a9a156202dc00313661a7c7b440038ab6096c13a805b0ac2275c052818d06e6000a02dc27504b6016c0eb83f505ed05e62a6817883af09d412d805b054a098c4aa831706fa153421b807d00760bfc090828680b7098c13a895504b6066c13a825b1182075c02d824e83af09d412d8317081a23045f081d7049d0c5e13a825b05ef27942b584bb13ad0bb62728206854b0a9409942e785822fb2152c27504b6156c2b089d70ce6061c554427584b606741718a370fb6100c0e3848284b70a4c12d81b504ea0a9216dc5dd03090a964bf856f13c9096e149855b05c63b7c12d836509450a5615a893a84b70b8c76f813305260b8c76f855b05c63c6c1d582950a5a103412d867c852b0eac59542939d720b8c4bf856d13ad06d60ce8567036a))))) (q (q (q (ReplayFast.packedGroup 6 0x3b4c235842881933b1c01783d901e2349c2148ed281873bdc49d831504a609dc16c89d90d6a050c17189d504ae0ab413c869311fa09ac4bc84530d523d9c064837304ea0f6401780c300260e1a13acd5f1a4e11340928ed3075a0e0c066426b87c6357c270844c84af060c4eb4253812e028c253425187920c0c14a81ca84670f6c1da420784b6124a021c9d713b20b8c02189d483db27944eb856912fd075e1dc848a83970ee4208848a837b0c04234833c83632d6c4e14177836205da005c00b00b506e625280a305f1060605182d5030106c6006805a835b08745c8418d803e0332091c00904e904161c8830f0915031e12d8393093101b612d839310b900461e082e3017e041474e85ab0b4e01b400880458722072a008c03305c627ac082836d0022255415d806d009a275c33f83c11d3a16a42d385ab017e031c2db846b0c4e24ec35a86db10e61f9c091823102c608dc1ea83c90932122c1e3847105be0c84022831b095604bc10e85cc824716dc235803305c627ac082804d13ae19fc1b6801112aa0aec35a86db10e61ed403683c11d3a16ac05f80c7003a0aec0b1829302e608dc1e481b103120ec2008c06d05c604141e08e9d06da00cc09181210021048e17d82e680230b8c082804d13ae0db41288011127501b6171806c820b0b8c082806d819e021c036410588b6115c1358220810f02140828123010d004601982e313d61ad4008846b02b3058c00e41238baa15341e0826b024601b42888482824709ac2ea854d078200cc1fa80850b0e173432882530b8a131c5ef845703ae0f9c23241058a9a0fd413581050b0e1944196818c820b0214043c3c1006606b4265408584d6004404283f50a9a19444c7821906e63bca042c3f50a9a1914043803b067a048c1d58489010a102c24d408780720874244826b046600441e0846b09d6056404385d90749021e1288033152e268c2a6803305c606f4241804f13d61abc0b189d6810b03ec036c1ed00da1224082406d83da1534036811f08fe00442358033010901b62ff83c104ba06e401983a3034e01b42c4808683db00442a6846b00660b8c10385cd09120874042801c830f0b8c4f5408585c627ac17186af009a275c4bf836d0a060afc14e4011878200cc04280110746061a008c01106fe0f0401981ec840f0b8c3138c99063507b62fb84ca80231534042826b078200cc0f6865104ae00440d6c1a7030f2f7c258401184d615340f6865104ae0f0401985d5030e06b4008827883db153432384ef07f607b2042c2fd0b5216ac099859f040e107c20e8279000a002c247831906de299c25f81990c8a190c2e2808503850bf61e0857284d700cc171826b0782169c74e863f0912173422c845b0bee190431e86270a5e0bfc1d5818d020a0e9c22882fd044a3c1a17fc4890b9a0bfc255426b8b4e0f0417184cb1d3a199c255848904d5132e167818c898f12341d244ab85c6189c18d800912a901b60be85f700d906e601984ab03710c0e182830300c512ae1688b8d17bd08ce2ca83f50a9a2a02110c23304410eae2a68301067a070c275844f0905031e063827f833a08c6171801c84430e4424c41058a9a0f0401985ff023e0bfc5ef40c784420f04235803305c627ac05f8903020a25540678391022a199c15d82ff1d3a013411885ab0b4e275c04480970916098c187893b00c6031c35a803504fe058c1d842ff80663d840d342318cce033c1c883c11d3a2f7c2d585a714ea122c13180e6820b0414110411f82ae0b440de833f023e263a082c157017e04144d183fb0076041418082ff08ae3dec24d410582ae08c4082422180660b8c25583a308ae116c22c8489098e02fc48189b3051e25540c684bd059e11940d3869f0cfa0eac29082fd050a2fdc61f898f044a088419e44c785c6230217ec9a305fa0cb41fd83a70ca112f61c88301092512ae17183c100660e942558bdf11820b8c48182e3051e2554258c2d1031912ae2d485d90b5617542d082e30b6e11ac0198627043a27ac4b4889d13ae240c18d867f057e05cc147895504a224ec35a81630db604cc2cf820710ce21cc436841f083a1f543e3882d04f200145338239091e06641b7829312fe12fc3348519069619141f880ca891f0fd41ea838e88ff013c0c6411f812e047c139446585c6189c228c9c1087a0c6a14ac3c307420e92090c29513d502460908090876b174423f803f06960ed205ac41313823a4405a8d9a84130f54104441b92a600cc4ab43098726096c51c42a787aa183a14fc333098108f644782a88397098c245417785120874214410984c6059c11e82a281bf12ac1b082a70d26060c0e5895709560d84084817701be253c33f8f73081e20b44368a7f042e2cda06fc6e509560d8406f80a31495037e0bb8371128604242b2818305c6037c0e589570b96106c2558361057e112c53f8b370d5e080c1348369095e21744a5417794a2060c17180df033a072c4ab81090b96106c25583611282222c22984510d4e250c4a781771482008c15582e10f5e21440d98bcb03122cdc142830900aa0b7c28089250b320a7c103894a842f0c8c13780a30a69059e1c5826302cd072e25583610396106c53f853f0896250c2298a7f0a7e253c0c1848f02120b8c2588465042e23b2232c5c701be11943e644b18212180425583610306) (ReplayFast.packedGroup 6 0xe44097810509160b7c1888321026e018c3ef80650f822a640f782350a3207440e781d307e6034c1a280ab011a07e2022c18313d6151c18582d70aad00ee2338eab0b8e15ac11b8173077a0cac0108023098a1f8a008c0df001a02fc00580df057a01ac014800d01220c6c09780a900ae05cc11b807505c602041c880110ac2140c7b9837301fa20a4419897f14161f9c3da83f5064206dc16f801f070e0d5414a848b0bf600ea008c06b0016037c014800d012202a403a805706361b441dc804501ce0294058827b054e00446b9407594fe279202bc00b001a01ac0c180a913ca01d4188830f00c60fec02b842b084614742b984f480af0c3c188806307f60224199805680eb060c05489e5010227041c8831b018610ac221897f00ea147424983c3074901d6199821500e900ee25689c10722279405482c50a7a25fc0c483f5051a02e408084710075030e245848307860e84238836d03fa0e92054c4671d55024615e867f0ad6170c048846711823a343ef8a99142e152c5a0843102da02a449d40918b8615ac33f8a7f048a230474687df0fc6285c3d184310c6624ec2fd8044801b0244035800d092e030a07bc03313c90246368806b00160244007809f011609e407b80c309e21f4a048c6d100d6037c00580290122050c04f86671d56022c07bc09f022a09dc073888f01ed024615e856b048a027c33381730a961f7c3d7832b036e04940c6406b81be002c0148361001201ac18d8009048e0434081406b86c2002c0a1811500d627947558f7b0286270421d897f07ea024419981170856113c1dc8e9d028a3a7c1b983cb07760e1a08bc0330cce01140738f0880d7037c00581430cce08dc1b080290ad604344f58547061601aa086c5c70ad60ae411b81730d061214166844d10a2147c200887310da1f1c416823903de08d42038525011e082c1f483d10c1901ae086897f00d6050c0148667046e151c01989e5021a25fc3338029028600cc4f285c70a8e08dc08a81170bf60504047839f06e620b41118b24828310b4210814500c6136c30a4117820a051474f8f3c821b171c292882d10a610ec4e0839304b6031c24985fb044e18d40a283d90075000e001802881ef0e441c5804504c60434154409187ce113c10740758c260fd408b815b066601d4044842b074a0d742f383c48103096c184840b0a3a03dc1d283c30912024427c808102b503de1d0842b018d022616e82590749015e110848307860e8418880570bce0e92005c06901be002c04480bf81c63eda044c143012e3d9c4e0808906c208740614089811210ec017897e801f037c33381831f6d002e03480f70016003607189ea801705fc006800b0c4e02fc255831b06c20874051800f01630b8c014829301fa25fa007c6130282053c5688063089e0412005c00d01be05fc1588361001e028c10e82bb0052173c11b8173016224ec163838b001604940a0814f0656018c3ef830d0f82390c15140b18576173c33f81730d6a0a8408d887310de0f243f3831d01622792007c00f00510ac60148009001f059400742478b26230a107c30f090505fe006806f0207037c004818311810036006814313d603de2a3830b093e0b6437940df81be2552007c2bb02e608dc007883310e605fa037c18106c101161c58044801b022405d8029012e199c0a18955120601bc05f820f0206173410e80f7048e13e4163800c841f02ec03780bf046e05cc15d808907ea13fc246849d00223a7421582a71ee6158400788328207050c04b897f1ece1ae2007c7e7001e0caa037c23702e60aec2e789e50ad60b8404c87df0f5e21441958051036e18cc081820f00dd0a760148293066a08aa104c41107aa082432582508513150c56b428386020e445ec85c484370fd41ea82a7002215520bbc3a1043605a207bc21d051205da006c00d056203da084c11d021109d617d848a84d70ccc25e425785a60fe4021425385a6010a11ec41105a2052c19d833f060a263a0d4c0a5085100a601489d680870c041c8807e805300a44a7818b0052253c02182d10352084e0518276835300a44a781a91359010e02189d905c627540c1823d11fa08ec5e78029129e09bc43787a3042625e422985650c6618040f2423d8052253c06288bb0316112c71b89788353111c06288ba82931ce4169818305c62c3c3788eb5038212a2038c3e30505010e0148c83129d00a60388257005226ec7bd89d7000222ec53983eb08ce2764240844b008625e41478dc711f900a64eb80010d2600a445d84410163119c353402993ae0b8c4ea80010d2601c412b814300521f7c50b826f02922762014c9d704ae0b8c4ea823f00021a4c03882b9062a050c09a832705be2ecc058809b145a09dc0b68013005227640738bcf04de10e41c58873135a1f1c6a481ef1466073411e414987d61a9a061c09f04f2004c123400b801609ea038c3150186129c03889d905b212940d4407193ae000407189d705c6275412b86d1029223f406188bb051e0c5425381fb00861f8c23587a3042601c44bc4149862a094c5c540c396d6030a089c30f0509030e06189d681e329d404e80f1005d0436086828481930524031830f0225030e3498a371dee24ec18a825304ee0b644ec86b502860b8c4ea8257055a09e447e80c305be2d6c0098005019225e41f18d27089a)) (q (ReplayFast.packedGroup 6 0x29a01ac007000a037c004853306c100363778f890bae00d2003c005000e017418d800b011e151c048809f14fe279402482c9072204547b38279001a038404c86ef1f12175c126880c8133151c250861f08561262048c005000e0c6c36883610c9a3dec1718f690015001e06f804f011e0ae40058135000a16ec04c8007013e09dc1c881151ece0244375809d12fe0dbc05640918016189c2a380290122187c26881c10ddd026600285bb06c202641f582a500150266005804f0052037c002808f0b76189c15c81350a8e026437781c1072204540488f7b09a10266005804f0052037c002808f0b760ae409a8547072204540488f7b0c3d024611b8499092617ec16f85db06f1023e002826d0b7501be1e481d680cf0ee422f405d87d60ffc4f24035876628ca006c3910a8e0ee424584990622004c59884d0800b01a4002800b005200344ab889f12d600d402e812700c3061c4f3405d801a060c4f54035801a00144ab800b0176077c014803513d605cc11b80a3051e04ec00482e313ce15ac2e3807104ee0aac010cb8116ee1f7c01087c1153207d428c82350ee6010201ac0bb0302077a006c005001600a433f80df051e003400782370b9e0c7a007c00906c2002c0c1844b001d00ae176824e801f25fc004816e801b001406f800b051e04ec00480290cfe003418982370b9e0aec01581fb027a19946a383170fbe11f454c81f703263e6a006c00900dd00160078005001a2292002c0351186003c04f800b009e29d408a827900c2039c1c580e5002600142128429019a10340ae815f111e0e7402e81e080c3027c13c811513d60b8c34986a901e2105c06487d2806b037c007800b0052018433f8413009e230418d81730b9e0adc457845302363ce435a882d006a0cba030c00f013e09e40b68f6701be318413b8115001600a433f8413009e08dc2e780611276039c35a82a1023621cc436886f01921f1c41687a303de074c0e7802f052608d428c806706b60d441758d3a80cf302c21f89c105c626fa030c5cf046e0e4433f838b04c60b1c1428481080221cc43687c7105a07bc79c81cd00c20aa41db8107111d00d6436826e801f01a4007812500520d84341800b01be013c11b8173006a077c4f582e30c162a744c08453011e055441985fb0fce026c0d0832705be10e40d840358052037c0278173046e003c09283610d06002c23c85cf05761004439886d0fce1f1c416832703de3ebc16f81cd006a03d418d888100a2019c49d40358052002c23c840110de1e8c436882d1ee6017c15d8125046e21cc3f3832702e6173c3e381ef039a0b7c5ad8061127602447b4400f80d2037c01a802906c21a0c005800f02e602640ef89eb05c6182c54e898108a605542fd809b1482039c017409b872203940ee8060813300a401a80df001e05cc11b83610d06002c23c85cf05761004439886d10de1f1c41687a303de3ce47d7809906362204255816506f2019c65e81190416118a04cc029001611e4200886f0f46173c341886d105a3ce402f8173057608dc43987c703de0734030893b0122024e09f809b0b05019e0b982bb0b9e08dc23c840110e61f1c0f781cf03a621b441688670d0605ac79c886f0f4621c42b58066812300a40b9800b088a0aec2e7823708f2100443987c703de073c0e9886d105a219c341816b1f5e3ce443787a310e20b8c229860b053a2234033cb0506f218344238845109a1d542c0855f01b212d4157406187220e2c131816705522d6c08e405f8bf60ee41bc860a806b01a406f8361001600a40278237006a077c4f582e30c162a744c08453011e20cc3f381ff005d00d6027823708f200d4200860b063621cc17187e71b5a0b7c5ad8f6880a30e2c16382a2806b091402781730b8e15ac34182bb08f2152c04c840100c20c7c22687af10e604b41f08051036e1f1c106806703e9002e01a800b05a600d400583010a8e11a419d805f090613ac37940898de23ad42d385f2806b002c234803506020a0c0de825d140611c42418177097901961c9820680bf0cec19c81470fed010e24a83ca806b002c234802900be00d4032890313d6010c15f808901760e44315893b0d6a024428185611a6d0246005830107220a1c1428469033202942e28279067a067c05c839508e20ee4241408d85820e2c151408980ca00d400588c102ae020604f85bc80d712542448e9c806b017c0058469005201944818b1b13d626cc24280350126010c0b985cf057e03744bf8391060218ac142893b0d6a10f40b189c10332096c02989f68087002c23482cf008500d6242800b08d200a402788c102e6173c15f8157000601ac49d86b50db6058c436882d0a320d344bf8409013600d2035c2fb03910196005846914fd017e005846900af0b44021404f8306199c4604045814606b2005c04501be0d8400580090023038c460400b801600440a2802c808b0e34005403b86222fda008c391032a044a006c04f14e9002e034800b01be00340088247025e01ac05f80290826011415c803b008a091c53f89eb01ee0e0449d8547099229fc1c880bf082600a4313806500ae169c26784c100be0894113825b03c5015e44e8969018e015c4e040658c4e151c26483811276125c53f889d12d202fc209802905ca270402b85a70be62b040d440578b8e15ac15c823702e6) (ReplayFast.packedGroup 6 0x2e1718019136602947bc40038052002c1ad8007002a0b8c00c89b300560e340348009032619b4149867f080e000c18b834f004200b409980bb14ce06640c4854d022224ec2e780050d5e0afc0b9803500461b6c16688670f5e1f540d981c504520fc201ac67f090e0d2c07986da805b002c171801913660e340348293005205cc0048021057e001435785cf0cfe102c6cf846b0db621b441681a50a3100ae0048021057e0b8c00c89b300160d6c00180050d5e00a413f806902c611ac6cf83068033002c1ad84490005002e00380150a9a0b8c00c89b3001610dc0bc821b0086122420c400b8012001c00a82e3003226cc01582bf001601a41fa854d000a1abc014816308d6184c27a81471b3e15e424d402b8a9a054410e86128033001c00180bb05c6001400486af0052008415f848508a2056400c4021800e12c400a4003800e005417188c102ae000c04089b28007001c2a68021023e0b8c0048069000600a40b986d106b2048400286af0b9e1214279816310da20b428c8349069a25fc1ea84050811008600381570059005617180cf0009002e003854d006600141fa817b010a069c30984f506ba051c6d0849a8013001c00280010042106a003c0050052001c18d800913ca08ac00580150d5e0afc240816308a6112c1ad401580120a04002400b8012001400082cb05a2193436882130c150026003831b069e0c5c0028001059600240058231002a005e274893a802b00a400282bf156a21cc3e385cf02e608e4436882d0f3a219c1df87d5090204c433f816b035603ac3a981af0a1d002e002800105960b4417180368013001400080210595001e0028001059600d40028001059600a417180070012018435782bf090200740b1840902a6024c4d9809f03360d6c21f80b4801300140008c830595001e00280010b920b2a002c0050aea005c003823b005215ac2e381730012001418a800b002a19fc01582bf090209bc28486691736219c439886d10a20f843ea87c7105a0de40f78629122211d465e820b0cca19ac3068845109a1ee42bf87d903b2035414b8455096a0bc2015c00505a2084c00282d100560f3c01bcc3d04ed00ae003800b002a00a433f86d1002e08ec2b585c702e600241e480050b9a11e41028851064a0a641bc805f07c200ac49d82b50d6a177c1a986cf10e614143e381ef039e010430687e90edd005600483c9000a002c00a803713d61a94539830117660a14219848b09060f0c1cd403784a6001200ac3cf07f227aa006c2d10425001e00483c9000a001c4f283cf0d4d001e01480370b9e19fc368800d06360d3c18b801702e600241e4800500160b8c20883b9005624ec09086b5088e26cc0248015090204c436d866910ce21cc43687d50f3a1f1c41680eb047205ac63881bf0cd6001c3aa81cf08ba034414b80ed021e00fc22a8346802b0054002404980120ee40028411002e0f242ad82930412263c130830504a2072c1f786790aa6192201bc0050043320c030400d869e0c5c002800d00c2008401ac0c513c9008601485cf0cfe005c0b980090792001400582e3082208f41ac82bf0902000c49d86690d6a1b6c433887310da21bc3ea87c7105a08e42038519069200d44d9809f004225fc11980cb05be20640e540358cfe173c15f84810d6a1b6c436882d18e21404171813f00ce3da200bc005002e01a4004847b003900ae1c5827480430ee42088209131e098418282510eae01ba004c00d000a002c0148009004205cc2b0802b079e25a44f58ec913ca19fc7b98035047620cc41687c710da214c191832906f20a6431d893b0bfa0f8417d808d0af607343ba81f0805700a40058005001a00240108075005600d453f89ea806b0754137402b80ae0012010c01714fe007200bc3cf003900260068005001600a4171841113d608c400a8009022224ea00ac41100ad003e0508a48801b095c0024009856612042d8400783e603a414d400581be003c00682b9001604d40028029004200ac00a85c7047e002401a8361002e001c24088730fce0c9c16f81690a06157403c401782ea230a004c009002d00ae002819d1c6e0072010c00b000a00840158035071a0d8201ac413088a0952015c005033a007434983eb1b2d00865b58004802f2e341b04015833a0052007c00f05b22902007c005033a003c00ac0af0039003e06f8005033a002c00e800f002a028c5c5401586c2111471b8254801f00140ce801d01be002c0068029012e38dc0078c6106c209dc163893b002a260401b8278802b1ad413c8f1308dd003e5c68004801b013c00780de801310e400a400789020af436c400580d2001c0028547001600a406f800902760d8400b805d006a2794015800d08162f0c01082490ddd00862a3840b072201744f28049059224ec01084a10856122c16f813701f60d6a006c3910a8e002c00683910a8e128404c842b0622122a015c54701be04ec004836100ba00844f28049059224ec03782df026e00ac1ad403580ba29fa010c2d7030602f200bc00701be0a3c005813b000a00a42b58245006a05cc2e38021057207fc1de87df002e2a6409383410a31008606f862700120d8405d854705b2129437a839103720084156893b04c601440848e3e8043171c2b58245051e05cc038813b00120082028c2d904c62fb40288e3f0c6e))) (q (q (ReplayFast.packedGroup 6 0xfd4013401b80aa031400d88c3005e26d402a80230f0100be02a80138026205c017401b806e015400982e3096e060c0118817003600bc357860b0c0209bc43383bf1a6626a422388b680ab00f4133839903b62302025c03713e6012a00dc693079e1a92001c4270cf6103402a800300360e92024c973089622d201bc037007a00344d9804900b725fc22488c080b314e401f82f7005227fa00cc03f0032042a01bc037158d000e16d8002807300e4001404d809a000a02bc5f9000501560c2800280a30dec001404987ba000a021c18f000501061458002807f0d8c001403d9ec2000a01bc415000500d6077800280630254001402f838e000a016c073000500ae10f8002805328d400140278062000a011cd210005008642f8002803f161c001401b8bda000a00cc5e90005005e1b28002802b05f400140138b16000a006c2e90005001623483c304d5000e00280030001002e2a186248003000406f4003800615d2004cbd5000f10d42174003800a000406f80070012002c0ce8015001a001435780030052002c2b5867f00260f8c69382bf0556130a009c0050002037c005800300520034003888d12b6004a006c00b033a002400380050002037c00680158a860e12006c009000a000406f80c5002a0034007c44b11850036014800b000600141f1837d10b61ed4004800101be03142b5823b02e6067400386270e720b4c539836f0096100c11685bb004606cc0c483cd001a01fa005c009000a000406f8003005201a400786af002e150c23d85030aba1a1c0058a0b077e006c70c8c37099a0b7c108810f0ba60aac36e879502e209040c840178006001400780290cfe01a400480010032085c4338a0b077e001435780170051006600780690012001400080df000600a400c856907c6111444885cd0d26007c1fe8169032e0cc46da401f8006001435780290cfe171c30086870016396c6988d41077e08bc12082b509720bbc61b40198006001400786af00d2002400380290b8e25cc1f6886714160efc00bc69301820b7c61b846e801f001400080df0012003c0c54015800a000406f80070965003e034800908de001400080df000e0024034800f002e000c01485c712720054427840b0d222fe42748f64802b361c023400f800a01a4004800101be001c0078015002f361c4c04015800601a400483e308de00a400185c701060012004c0050002037c001802912d22274004801d0027015400b400993d6002400280010a46037a004c00712fe000c31381ed113a25a4002800101be00a42e389b3163600243578445003a103c0b9852500aa1f44416893b05560afc436885302a233b4369832506f211ac23983e5171e03fc17982f503320cdc61e806300ee016a003c013002a001400080df018a001c1ba80190042007c0c5402188a6004a00fc005000600a42b5823b0b8e180428186870f9a0de432b884f10b235c41348dcb141612bc08783af07120d9c01e8d4f027222da00cc0131c6e01a200ac013000e00a400185c7000a005433f86af057e2184439886d10de1ed441687a300320f7c0108173047615ac6938d1306f214641ec85010bf60d2424881890366007c1c74021800a000406f80150032097c0344019800a1abc0018029000e0afc430886f0f4621b44168867077e282c33f80130002037c2e386010a0615743438f730dba1e54266801b1a620d0c74585150482079c1d4878700d230bc1444015802600140018015005200643e68452803300a4341800e802b004c002800101be00541448068802b001400980070002037c06280691b8e165c00a89b50f02230a00acb7b0291004e00383750052000c2e3800512d22274004867f0d5e0afc430887310da21bc3e3882d0f46004c209801d02e608ec2b58055197a0de40f784070a3208d430282428027002400286af000600a400382bf10c221bc3d1886d105a21cc3e388670cfe22744b483750b8e26cc00e8173047615ac02a8d27047232f41bc81ef046a046430281d90f761ef43aa880300b20e5c06b846d07d100360018627000a022411386c109450026002800104e2037a003c0050002037c0018029000e0024006828900d2103c05b400d913a25a4002800101be00240a880070006189c01482d1003a067420780551276003409982f305ea2b340cc8337187a099403b807b04e60fdc013801300fa3802006c151005d002e01480030aba0014300867f0b8e20a4427886700290026002800101be00340048003000a001c014800b081e114a005c009000a001c00080df05a203140348dc70016097c00180050d5e00a433f85c70c02157422389a91a6621e443e8a99142e1e8c00ace1d03d21c1a004c003000a001c014800101be25a444e8009003a015449d82c3042500260018627000e1b4400284bb113a25a435780290cfe000406f85c713660fb4433886d10de0efc41687a3003a05cc2b5832500aa23d41af837902320f8449d8605185e2efc16f8de702960722003c0050002037c0068009000e003e1b585cc800f001400080df00060024003806900520b4434187cd07be100c5bc8290800f001400080df05a2001c0028001001e037a005c1611c790026002800101be27ac61e8a48800f322c71e40038006001c3164003800a002435780290b9e19fc01082bf001611ac36d882f0005) (ReplayFast.packedGroup 4 0x14e44f54005807a001c007846914fe001c0078469000a002402d85cc8013003c1c68037000e00141b8806d00120e4418082870aea02e408083950379002601b839106020a140048c3f00320e4418081eb050d006600384690602096c01d8483131e113c0e1400f800e062c00780191182112400685cc803300dc00786af000e15d400283710a9a12dc15f801d13ca06d411d85cb005e080c134868106d212bc4d98ee71381003e002897e800f00f400381e50031001e01e80050032001c0078c7d008629cc023400f800e006400283150e72003c32f401b85a20a42003c01914fe00dc00c800506e2006c003801f089604a200fc037000a0dc400c801b000e09f4457401b806e00643688575000a0c5432d80490b960f5c22388ae803323040028024802b00dc1d1829e8013005412e8ddf0069001e3498d4f08163714003800908c200aa005c01905a60bdc02083a4800b320c00d818b13d600f400d800d001611a42e688c1191a00dc00286270016006c234825b0726014c181806509060e840a683d2800b00dc006801b001611a4305801f06e6009c234830107220014142804d006e11dc02b400b801a12dc4d98681001615d4017c037057e036c00e400b801a26cc00d860b0016114400fc01f07ea08644c78653010e161402640278036)) (q (ReplayFast.packedGroup 3 0x230c01685cb179610fc42888b7142e09bc36c80a31515002e01b8003000e112c220800b05c60e34009812b00d206d4100835b12ea102c0078981007e16b400b81ba801f001c1478003057607ec2e587e306ae1e8c192400d800e0a3c00e4003801a001c027812303060294007805100d6000a007c04f000e005c091400d800e013c09181830017112c220897f07322702004c0010726102c12583a5052a0082003c00501bd00060008005807a00140038247001a002400585cd001e0b4c0258058801f002c002801b13d6068c63e400b800a001c29c854313d5002600280070aa200244f58007001500260038551000a) (q (ReplayFast.packedGroup 2 0x1400080e3000a000c00089eb007e0c2c01984c900520e4400a400380160294002800101c60014003808b0012000c00689c1088625fc01c804500622e444f280b308d60dda005c00100220016002800700160d8409188c10872111407c8023115d002e01b8003000e002c460831b002608fc45785630b76) (ReplayFast.packedGroup 0 0x7a001400380030246230400080e28007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478313 : (runProg 6 (evenMask 217) (s2478313,get4 s2478313 0) p2478313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h60 h64 h66 h90 h91 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478313 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3670,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1126,(R u57 Z2067 57),Z2811⟩,⟨⟨(R u71 Z369 71),Z3895,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1387 91),Z2345,(R u57 Z2952 57)⟩,⟨⟨(R u7 Z707 7),Z3995,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u91 Z1586 91),Z2488,(R Z3233 u64 64)⟩,⟨⟨(R u90 (R u66 Z907 66) 90),Z4112,(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,Z1854,Z2682,Z3390⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,(R u71 Z1171 71),(R (R Z2164 u108 108) u122 122),Z2855⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z3937,(R u90 (R u66 Z483 66) 90),(R u90 (R u66 Z483 66) 90)⟩,(R Z1494 u89 89),Z2372,Z3083⟩,⟨⟨(R u71 Z749 71),Z4015,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1627,Z2568,Z3291⟩,⟨⟨Z972,Z4128,Z972,Z972⟩,(R u101 Z1896 101),Z2700,Z3472⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3806,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,Z1198,(R u44 Z2230 44),Z2889⟩,⟨⟨Z567,(R Z3957 u60 60),Z567,Z567⟩,(R u90 Z1527 90),Z2409,(R u121 Z3136 121)⟩,⟨⟨Z788,Z4065,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),Z2618,Z3308⟩,⟨⟨Z1012,(R Z4144 u60 60),Z1012,Z1012⟩,(R u101 Z1939 101),Z2762,Z3528⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1228,(R u101 Z2316 101),(R u57 Z2921 57)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z3976,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1555,(R u44 Z2448 44),Z3187⟩,⟨⟨Z809,Z4089,Z809,Z809⟩,Z1755,Z2651,Z3331⟩,⟨⟨(R (R Z1072 u69 69) u81 81),Z4160,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,Z2025,Z2791,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3690,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u7 Z1137 7),(R u57 Z2080 57),Z2824⟩,⟨⟨Z410,Z3907,Z410,Z410⟩,(R (R u91 (R Z1391 u89 89) 91) u92 92),Z2356,(R u57 Z3011 57)⟩,⟨⟨(R u7 Z719 7),Z4001,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u91 Z1591 91),(R u57 Z2499 57),Z3237⟩,⟨⟨Z917,Z4116,Z917,Z917⟩,Z1867,Z2686,Z3408⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3775,(R u66 Z178 66),(R u66 Z178 66)⟩,Z1182,(R (R Z2169 u108 108) u122 122),Z2860⟩,⟨⟨Z494,Z3944,Z494,Z494⟩,(R Z1499 u89 89),Z2377,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z761,Z4053,Z761,Z761⟩,(R Z1631 u64 64),Z2579,Z3295⟩,⟨⟨Z977,Z4132,Z977,Z977⟩,(R u37 Z1906 37),(R u101 Z2732 101),Z3501⟩⟩,⟨⟨⟨Z287,Z3823,Z287,Z287⟩,Z1202,(R u44 Z2238 44),Z2906⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z3961,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u90 Z1533 90),Z2415,(R u121 Z3143 121)⟩,⟨⟨Z795,Z4070,Z795,Z795⟩,Z1712,Z2627,Z3313⟩,⟨⟨(R Z1021 u92 92),Z4148,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u37 (R u7 Z1962 7) 37),Z2767,Z3540⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1233,Z2325,(R u57 Z2925 57)⟩,⟨⟨Z657,Z3980,Z657,Z657⟩,Z1563,Z2464,Z3199⟩,⟨⟨(R u1 Z828 1),(R Z4097 u60 60),(R u1 Z828 1),(R u1 Z828 1)⟩,Z1773,Z2659,Z3341⟩,⟨⟨Z1087,Z4164,Z1087,Z1087⟩,Z2033,Z2796,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3708,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1149 7),(R (R Z2112 u73 73) u97 97),Z2834⟩,⟨⟨Z447,Z3921,Z447,Z447⟩,(R (R (R Z1418 u26 26) u27 27) u60 60),Z2362,(R u121 Z3028 121)⟩,⟨⟨(R u71 Z733 71),Z4007,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u91 Z1598 91),(R (R Z2537 u81 81) u97 97),Z3253⟩,⟨⟨(R Z938 u27 27),Z4120,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u37 Z1873 37),Z2690,Z3434⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3782,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1187,(R Z2218 u108 108),(R Z2880 u64 64)⟩,⟨⟨(R u91 Z525 91),Z3949,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1504,Z2383,(R u57 Z3110 57)⟩,⟨⟨Z771,Z4057,Z771,Z771⟩,Z1641,(R Z2589 u122 122),Z3299⟩,⟨⟨Z992,Z4136,Z992,Z992⟩,(R u37 Z1911 37),(R u101 Z2742 101),Z3510⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3827,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1215,(R u37 Z2291 37),Z2910⟩,⟨⟨Z602,Z3968,Z602,Z602⟩,(R u90 Z1538 90),Z2430,Z3158⟩,⟨⟨Z800,Z4074,Z800,Z800⟩,(R Z1734 u2 2),Z2642,Z3318⟩,⟨⟨Z1028,Z4152,Z1028,Z1028⟩,(R u101 (R u71 Z1988 71) 101),Z2772,Z3586⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u90 Z1331 90),Z2333,(R u121 Z2935 121)⟩,⟨⟨Z694,Z3987,Z694,Z694⟩,(R Z1578 u27 27),Z2477,(R Z3206 u122 122)⟩,⟨⟨Z871,Z4104,Z871,Z871⟩,(R (R Z1814 u67 67) u97 97),Z2674,Z3373⟩,⟨Z1099,Z2051,Z2801,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),(R u44 Z2130 44),Z2841⟩,⟨⟨Z479,Z3929,Z479,Z479⟩,Z1471,Z2368,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u71 Z742 71),Z4011,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1611,Z2564,Z3260⟩,⟨⟨(R u91 Z961 91),Z4124,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u101 Z1889 101),Z2694,Z3452⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,Z1194,(R u44 Z2224 44),(R Z2884 u64 64)⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z3953,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,Z1514,Z2392,(R u57 Z3117 57)⟩,⟨⟨Z776,Z4061,Z776,Z776⟩,(R Z1654 u92 92),Z2594,Z3303⟩,⟨⟨Z997,Z4140,Z997,Z997⟩,(R u101 Z1934 101),Z2754,Z3519⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3831,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1224,(R u101 Z2307 101),(R u57 Z2916 57)⟩,⟨⟨Z618,Z3972,Z618,Z618⟩,(R u90 Z1545 90),(R u44 Z2436 44),(R Z3182 u64 64)⟩,⟨⟨Z804,Z4078,Z804,Z804⟩,(R u66 Z1751 66),Z2646,Z3324⟩,⟨⟨(R Z1049 u5 5),Z4156,(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z2011,Z2783,Z3612⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3882,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2341,(R u121 Z2940 121)⟩,⟨⟨Z702,Z3991,Z702,Z702⟩,Z1582,(R Z2484 u108 108),Z3211⟩,⟨⟨(R u66 Z902 66),Z4108,(R u66 Z902 66),(R u66 Z902 66)⟩,(R u44 Z1829 44),Z2678,Z3384⟩,⟨Z1104,Z2056,Z2805,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3675,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1127,(R u57 Z2070 57),Z2813⟩,⟨⟨(R u71 Z370 71),Z3897,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2346,(R u57 Z2954 57)⟩,⟨⟨(R u7 Z713 7),(R Z3996 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1588,(R u57 Z2490 57),(R Z3234 u64 64)⟩,⟨⟨(R u90 Z908 90),Z4113,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1860,Z2683,Z3397⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,(R u71 Z1172 71),(R (R Z2166 u108 108) u122 122),Z2856⟩,⟨⟨(R u90 Z485 90),Z3939,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1495 u89 89),Z2373,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u71 Z751 71),Z4016,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1628 u64 64),Z2570,Z3292⟩,⟨⟨Z973,Z4129,Z973,Z973⟩,(R u101 Z1901 101),(R u37 Z2716 37),Z3477⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3818,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1199,(R u44 Z2232 44),Z2897⟩,⟨⟨Z577,Z3958,Z577,Z577⟩,Z1529,Z2411,(R u121 Z3137 121)⟩,⟨⟨Z790,Z4067,Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),Z2619,Z3309⟩,⟨⟨(R Z1017 u92 92),Z4145,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u101 Z1940 101),Z2764,Z3530⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3866,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1230,(R u101 Z2317 101),(R u57 Z2922 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z3977 u60 60),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1556,(R u44 Z2453 44),Z3188⟩,⟨⟨Z810,Z4091,Z810,Z810⟩,(R u66 Z1757 66),Z2653,Z3335⟩,⟨⟨(R (R Z1075 u69 69) u81 81),Z4161,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,Z2028,Z2792,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3691,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u7 Z1145 7),(R u121 Z2093 121),Z2829⟩,⟨⟨Z440,Z3909,Z440,Z440⟩,(R (R u91 Z1392 91) u92 92),Z2358,(R u57 Z3013 57)⟩,⟨⟨(R u7 Z720 7),Z4002,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u91 Z1592 91),(R u121 Z2516 121),Z3240⟩,⟨⟨Z921,Z4117,Z921,Z921⟩,(R Z1868 u108 108),Z2687,Z3427⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3776,(R u66 Z179 66),(R u66 Z179 66)⟩,Z1183,Z2170,Z2862⟩,⟨⟨Z497,Z3945,Z497,Z497⟩,Z1500,Z2379,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z764,Z4054,Z764,Z764⟩,(R Z1632 u64 64),Z2580,Z3296⟩,⟨⟨Z981,Z4133,Z981,Z981⟩,(R u37 Z1908 37),(R u101 Z2734 101),Z3505⟩⟩,⟨⟨⟨Z288,Z3824,Z288,Z288⟩,Z1209,(R u44 Z2241 44),Z2907⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z3964,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1534,Z2418,(R u121 Z3144 121)⟩,⟨⟨Z796,Z4071,Z796,Z796⟩,Z1724,Z2630,Z3314⟩,⟨⟨(R Z1022 u92 92),Z4149,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u37 (R u7 Z1971 7) 37),Z2768,Z3582⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1234,Z2329,(R u57 Z2926 57)⟩,⟨⟨Z675,Z3983,Z675,Z675⟩,Z1568,Z2465,Z3200⟩,⟨⟨Z833,Z4099,Z833,Z833⟩,Z1787,Z2660,Z3353⟩,⟨⟨Z1092,(R Z4165 u60 60),Z1092,Z1092⟩,Z2036,Z2797,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3710,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,Z1151,Z2117,Z2836⟩,⟨⟨Z453,Z3923,Z453,Z453⟩,Z1447,Z2365,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u71 Z736 71),Z4008,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1603,Z2541,Z3257⟩,⟨⟨(R Z943 u27 27),Z4121,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u37 Z1879 37),Z2691,Z3439⟩⟩,⟨⟨⟨Z184,Z3783,Z184,Z184⟩,Z1189,(R Z2219 u108 108),(R Z2881 u64 64)⟩,⟨⟨Z526,Z3950,Z526,Z526⟩,Z1508,Z2385,(R u57 Z3111 57)⟩,⟨⟨Z772,Z4058,Z772,Z772⟩,Z1647,(R Z2591 u122 122),Z3300⟩,⟨⟨Z993,(R Z4137 u60 60),Z993,Z993⟩,(R u37 Z1912 37),(R u101 Z2745 101),Z3512⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3828,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1217,(R u37 Z2294 37),Z2911⟩,⟨⟨Z605,Z3969,Z605,Z605⟩,(R u90 Z1539 90),Z2432,(R Z3179 u64 64)⟩,⟨⟨Z801,Z4075,Z801,Z801⟩,(R Z1735 u2 2),Z2643,Z3319⟩,⟨⟨Z1032,Z4153,Z1032,Z1032⟩,(R u101 (R u71 Z1997 71) 101),Z2773,Z3587⟩⟩,⟨⟨⟨Z360,Z3879,Z360,Z360⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2335,(R u121 Z2936 121)⟩,⟨⟨Z698,Z3988,Z698,Z698⟩,(R Z1579 u27 27),Z2481,(R Z3207 u122 122)⟩,⟨⟨Z877,Z4105,Z877,Z877⟩,(R (R Z1817 u67 67) u97 97),Z2675,Z3375⟩,⟨Z1101,Z2053,Z2802,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1165 71),Z2142,Z2843⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z3931,(R u90 (R u66 Z480 66) 90),(R u90 (R u66 Z480 66) 90)⟩,Z1472,Z2369,(R u121 Z3039 121)⟩,⟨⟨(R u71 Z745 71),Z4012,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1612,Z2565,Z3261⟩,⟨⟨(R (R Z966 u67 67) u81 81),Z4125,(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,(R u101 Z1891 101),Z2695,Z3454⟩⟩,⟨⟨⟨Z247,Z3789,Z247,Z247⟩,Z1195,(R u44 Z2225 44),(R Z2885 u64 64)⟩,⟨⟨Z546,Z3954,Z546,Z546⟩,Z1515,Z2394,(R u57 Z3118 57)⟩,⟨⟨Z777,(R Z4062 u60 60),Z777,Z777⟩,(R Z1655 u92 92),Z2615,Z3304⟩,⟨⟨Z1000,Z4141,Z1000,Z1000⟩,(R u101 Z1936 101),Z2755,Z3521⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3832,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R u101 Z2310 101),(R u57 Z2918 57)⟩,⟨⟨(R Z625 u5 5),Z3973,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1546,Z2437,Z3183⟩,⟨⟨Z805,Z4079,Z805,Z805⟩,Z1752,Z2647,Z3325⟩,⟨⟨Z1051,Z4157,Z1051,Z1051⟩,Z2022,Z2784,Z3613⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3883,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2342,(R u121 Z2942 121)⟩,⟨⟨Z703,Z3992,Z703,Z703⟩,Z1583,Z2485,Z3229⟩,⟨⟨(R u90 (R u66 Z904 66) 90),Z4109,(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,Z1831,Z2679,Z3385⟩,⟨Z1116,Z2057,Z2806,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3677,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1128,(R u57 Z2074 57),Z2815⟩,⟨⟨Z386,Z3899,Z386,Z386⟩,(R (R u91 (R Z1389 u89 89) 91) u92 92),Z2348,Z2999⟩,⟨⟨(R u7 Z714 7),Z3997,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1589,(R u57 Z2493 57),(R Z3235 u64 64)⟩,⟨⟨(R u66 Z909 66),Z4114,(R u66 Z909 66),(R u66 Z909 66)⟩,(R Z1865 u108 108),Z2684,Z3401⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3762,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u71 Z1174 71),(R (R Z2167 u108 108) u122 122),Z2858⟩,⟨⟨(R u90 (R u66 Z486 66) 90),Z3940,(R u90 (R u66 Z486 66) 90),(R u90 (R u66 Z486 66) 90)⟩,(R Z1496 u89 89),Z2374,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z758,Z4050,Z758,Z758⟩,(R Z1629 u64 64),Z2573,Z3293⟩,⟨⟨Z975,Z4130,Z975,Z975⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2722,Z3495⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3820,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1200,(R u44 Z2234 44),Z2898⟩,⟨⟨(R Z593 u92 92),Z3959,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u90 Z1531 90),Z2412,(R u121 Z3138 121)⟩,⟨⟨Z791,Z4068,Z791,Z791⟩,(R u37 (R u1 Z1677 1) 37),Z2623,Z3310⟩,⟨⟨(R Z1018 u92 92),Z4146,(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1957,Z2765,Z3531⟩⟩,⟨⟨⟨Z334,Z3868,Z334,Z334⟩,Z1231,(R u101 Z2320 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3978,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1557,(R Z2459 u64 64),Z3193⟩,⟨⟨(R u1 Z814 1),Z4093,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u66 Z1758 66),Z2654,Z3337⟩,⟨⟨Z1076,(R Z4162 u60 60),Z1076,Z1076⟩,Z2030,Z2793,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3694,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u7 Z1146 7),(R u121 Z2096 121),Z2832⟩,⟨⟨Z441,Z3915,Z441,Z441⟩,(R u91 (R Z1393 u89 89) 91),Z2359,(R u121 Z3026 121)⟩,⟨⟨(R u7 Z722 7),Z4005,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,(R u121 Z2519 121),Z3247⟩,⟨⟨Z924,Z4118,Z924,Z924⟩,(R Z1869 u108 108),Z2688,Z3432⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3778,(R u66 Z181 66),(R u66 Z181 66)⟩,Z1184,(R u44 Z2175 44),Z2869⟩,⟨⟨Z500,Z3946,Z500,Z500⟩,Z1502,Z2380,Z3105⟩,⟨⟨Z768,Z4055,Z768,Z768⟩,Z1634,Z2586,Z3297⟩,⟨⟨Z982,Z4134,Z982,Z982⟩,(R u37 Z1909 37),(R u101 Z2736 101),Z3506⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3825,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1212,(R (R u44 Z2248 44) u60 60),Z2908⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z3965,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1536,Z2420,(R u121 Z3149 121)⟩,⟨⟨Z797,Z4072,Z797,Z797⟩,Z1726,Z2633,Z3315⟩,⟨⟨Z1023,(R Z4150 u60 60),Z1023,Z1023⟩,(R u37 (R u7 Z1973 7) 37),Z2770,Z3583⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1253 57),Z2330,(R u57 Z2927 57)⟩,⟨⟨Z676,Z3984,Z676,Z676⟩,Z1569,Z2471,Z3204⟩,⟨⟨Z864,Z4101,Z864,Z864⟩,Z1799,Z2663,Z3359⟩,⟨⟨Z1094,(R Z4166 u60 60),Z1094,Z1094⟩,Z2048,Z2798,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3713,(R u66 Z87 66),(R u66 Z87 66)⟩,(R u71 Z1158 71),Z2126,Z2837⟩,⟨⟨(R u66 Z477 66),Z3925,(R u66 Z477 66),(R u66 Z477 66)⟩,Z1469,Z2366,(R u121 Z3036 121)⟩,⟨⟨(R u71 Z739 71),Z4009,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1606,Z2562,Z3258⟩,⟨⟨(R u91 Z948 91),Z4122,(R u91 Z948 91),(R u91 Z948 91)⟩,(R u37 Z1880 37),Z2692,Z3443⟩⟩,⟨⟨⟨Z185,Z3784,Z185,Z185⟩,Z1191,(R Z2220 u108 108),Z2882⟩,⟨⟨(R u91 Z529 91),Z3951,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1509,Z2386,(R u57 Z3112 57)⟩,⟨⟨Z774,Z4059,Z774,Z774⟩,Z1648,(R Z2592 u122 122),Z3301⟩,⟨⟨Z995,Z4138,Z995,Z995⟩,Z1931,Z2748,Z3515⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1220,Z2299,(R u57 Z2914 57)⟩,⟨⟨Z609,Z3970,Z609,Z609⟩,(R u90 Z1543 90),Z2434,(R Z3180 u64 64)⟩,⟨⟨Z802,(R Z4076 u60 60),Z802,Z802⟩,Z1749,Z2644,Z3321⟩,⟨⟨Z1038,Z4154,Z1038,Z1038⟩,(R u101 (R u71 Z1999 71) 101),Z2780,Z3589⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3880,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2336,(R u121 Z2937 121)⟩,⟨⟨Z699,Z3989,Z699,Z699⟩,(R u91 Z1580 91),(R Z2482 u108 108),(R Z3209 u122 122)⟩,⟨⟨(R (R Z885 u2 2) u26 26),Z4106,(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,Z1818,Z2676,Z3380⟩,⟨Z1102,Z2054,Z2803,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1167 71),Z2148,Z2847⟩,⟨⟨(R u66 Z481 66),(R Z3933 u60 60),(R u66 Z481 66),(R u66 Z481 66)⟩,Z1473,Z2370,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u71 Z746 71),Z4013,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1614,Z2566,Z3262⟩,⟨⟨Z970,(R Z4126 u60 60),Z970,Z970⟩,(R u101 Z1892 101),Z2696,Z3458⟩⟩,⟨⟨⟨Z261,Z3792,Z261,Z261⟩,Z1196,(R u44 Z2227 44),Z2886⟩,⟨⟨(R u44 Z564 44),Z3955,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1516,Z2401,(R u57 Z3124 57)⟩,⟨⟨Z780,Z4063,Z780,Z780⟩,(R Z1657 u92 92),Z2616,Z3306⟩,⟨⟨Z1002,Z4142,Z1002,Z1002⟩,(R u101 Z1937 101),Z2758,Z3524⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3833,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1226,(R u101 Z2311 101),(R u57 Z2919 57)⟩,⟨⟨Z628,Z3974,Z628,Z628⟩,Z1550,(R u44 Z2440 44),(R Z3184 u64 64)⟩,⟨⟨Z807,Z4085,Z807,Z807⟩,(R u66 Z1753 66),Z2648,Z3327⟩,⟨⟨Z1058,Z4158,Z1058,Z1058⟩,Z2023,Z2786,Z3614⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3884,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2343,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z704,Z3993,Z704,Z704⟩,(R u91 Z1584 91),(R Z2486 u108 108),Z3231⟩,⟨⟨(R u90 Z905 90),Z4110,(R u90 Z905 90),(R u90 Z905 90)⟩,(R u44 Z1836 44),Z2680,Z3386⟩,⟨Z1124,Z2058,Z2807,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3689,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,Z1129,(R u57 Z2076 57),Z2817⟩,⟨⟨(R u1 Z398 1),Z3901,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u91 (R Z1390 u89 89) 91) u92 92),Z2349,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z716 7),Z3998,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u91 Z1590 91),(R u57 Z2497 57),(R Z3236 u64 64)⟩,⟨⟨(R u90 (R u66 Z910 66) 90),Z4115,(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,(R Z1866 u108 108),Z2685,Z3403⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3763,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u71 Z1175 71),(R Z2168 u122 122),Z2859⟩,⟨⟨Z493,Z3941,Z493,Z493⟩,(R Z1498 u89 89),Z2375,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z759,Z4051,Z759,Z759⟩,(R Z1630 u64 64),Z2574,Z3294⟩,⟨⟨Z976,Z4131,Z976,Z976⟩,Z1905,(R u101 Z2729 101),Z3500⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3821,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1201,(R u44 Z2236 44),Z2901⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z3960,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u90 Z1532 90),Z2414,(R u121 Z3142 121)⟩,⟨⟨Z794,Z4069,Z794,Z794⟩,(R u37 (R u1 Z1678 1) 37),Z2624,Z3311⟩,⟨⟨(R Z1020 u92 92),Z4147,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1958,Z2766,Z3534⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1232,(R u101 Z2322 101),(R u57 Z2924 57)⟩,⟨⟨Z652,Z3979,Z652,Z652⟩,Z1562,Z2463,Z3198⟩,⟨⟨(R u1 Z823 1),Z4095,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1765,Z2657,Z3339⟩,⟨⟨Z1077,Z4163,Z1077,Z1077⟩,Z2031,Z2795,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3696,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1148 7),(R u121 Z2102 121),Z2833⟩,⟨⟨Z444,Z3918,Z444,Z444⟩,Z1411,Z2361,(R u121 Z3027 121)⟩,⟨⟨(R u7 Z725 7),Z4006,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u91 Z1597 91),(R u121 Z2525 121),Z3251⟩,⟨⟨Z930,Z4119,Z930,Z930⟩,(R Z1870 u108 108),Z2689,Z3433⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3780,(R u66 Z182 66),(R u66 Z182 66)⟩,Z1186,(R Z2217 u108 108),Z2875⟩,⟨⟨(R Z519 u27 27),Z3948,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1503,Z2382,(R u57 Z3106 57)⟩,⟨⟨Z770,Z4056,Z770,Z770⟩,Z1636,(R Z2588 u122 122),Z3298⟩,⟨⟨Z991,Z4135,Z991,Z991⟩,(R u37 Z1910 37),(R u101 Z2740 101),Z3509⟩⟩,⟨⟨⟨Z293,Z3826,Z293,Z293⟩,Z1213,Z2276,Z2909⟩,⟨⟨Z599,Z3966,Z599,Z599⟩,(R u90 Z1537 90),Z2427,(R u121 Z3150 121)⟩,⟨⟨Z799,Z4073,Z799,Z799⟩,Z1729,Z2641,Z3317⟩,⟨⟨Z1025,Z4151,Z1025,Z1025⟩,(R u37 (R u7 Z1974 7) 37),Z2771,Z3585⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1254 57),Z2332,(R u57 Z2929 57)⟩,⟨⟨Z678,Z3985,Z678,Z678⟩,(R Z1574 u27 27),Z2476,(R Z3205 u122 122)⟩,⟨⟨Z868,Z4103,Z868,Z868⟩,(R (R Z1813 u67 67) u97 97),Z2666,Z3372⟩,⟨⟨Z1098,Z4167,Z1098,Z1098⟩,Z2049,Z2799,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3727,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),(R u44 Z2128 44),Z2839⟩,⟨⟨(R u90 Z478 90),Z3927,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1470,Z2367,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z740 71),Z4010,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1607,Z2563,Z3259⟩,⟨⟨(R u91 Z952 91),Z4123,(R u91 Z952 91),(R u91 Z952 91)⟩,(R u37 (R Z1888 u5 5) 37),Z2693,Z3451⟩⟩,⟨⟨⟨Z186,Z3786,Z186,Z186⟩,Z1193,(R Z2221 u108 108),(R Z2883 u64 64)⟩,⟨⟨(R u91 Z538 91),Z3952,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1510,Z2388,(R u57 Z3116 57)⟩,⟨⟨Z775,Z4060,Z775,Z775⟩,(R Z1653 u92 92),(R Z2593 u122 122),Z3302⟩,⟨⟨Z996,Z4139,Z996,Z996⟩,(R u101 Z1933 101),Z2753,Z3517⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1223,(R u101 Z2304 101),(R u57 Z2915 57)⟩,⟨⟨Z612,Z3971,Z612,Z612⟩,(R u90 Z1544 90),Z2435,(R Z3181 u64 64)⟩,⟨⟨Z803,Z4077,Z803,Z803⟩,Z1750,Z2645,Z3322⟩,⟨⟨(R Z1046 u5 5),(R Z4155 u60 60),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 (R u71 Z2000 71) 101),Z2781,Z3610⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3881,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2339,(R u121 Z2939 121)⟩,⟨⟨Z700,Z3990,Z700,Z700⟩,Z1581,(R Z2483 u108 108),(R Z3210 u122 122)⟩,⟨⟨(R u90 Z901 90),Z4107,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u44 Z1823 44),Z2677,Z3382⟩,⟨Z1103,Z2055,Z2804,Z3661⟩⟩⟩,⟨⟨⟨⟨Z141,Z3754,Z141,Z141⟩,(R u71 Z1169 71),Z2150,Z2850⟩,⟨⟨(R u90 Z482 90),Z3935,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1477,Z2371,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u71 Z748 71),(R Z4014 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1617,Z2567,Z3263⟩,⟨⟨Z971,(R Z4127 u60 60),Z971,Z971⟩,(R u101 Z1895 101),Z2697,Z3469⟩⟩,⟨⟨⟨Z267,Z3801,Z267,Z267⟩,Z1197,(R u44 Z2228 44),Z2887⟩,⟨⟨(R u44 Z565 44),Z3956,(R u44 Z565 44),(R u44 Z565 44)⟩,Z1520,Z2404,(R u121 Z3132 121)⟩,⟨⟨Z783,Z4064,Z783,Z783⟩,(R Z1658 u92 92),Z2617,Z3307⟩,⟨⟨Z1006,Z4143,Z1006,Z1006⟩,(R u101 Z1938 101),Z2760,Z3525⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3854,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1227,(R u101 Z2313 101),(R u57 Z2920 57)⟩,⟨⟨Z635,Z3975,Z635,Z635⟩,Z1553,(R u44 Z2446 44),Z3186⟩,⟨⟨Z808,Z4087,Z808,Z808⟩,(R u66 Z1754 66),Z2650,Z3328⟩,⟨⟨(R (R Z1070 u69 69) u81 81),(R Z4159 u60 60),(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,Z2024,Z2788,Z3615⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3886,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1384 91),Z2344,(R u57 Z2951 57)⟩,⟨⟨Z705,Z3994,Z705,Z705⟩,(R u91 Z1585 91),(R Z2487 u108 108),(R Z3232 u64 64)⟩,⟨⟨(R u66 Z906 66),(R Z4111 u60 60),(R u66 Z906 66),(R u66 Z906 66)⟩,Z1847,Z2681,Z3388⟩,⟨Z1125,Z2061,Z2808,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478313 ok2478313)
