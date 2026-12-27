import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2472809 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 15033172035) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751483038) (lf 15504007331)) (node (node (lf 918828892453732493) (lf 3424585) (lf 918828892453732493) (lf 918828892453732493)) (lf 129205167055019) (lf 8560262142083443769480) (lf 16846282987)) (node (node (lf 84023517438318590189256710) (lf 3473791) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953460881) (lf 14161584277) (lf 141303419347177)) (node (node (lf 121508719763613) (lf 105564659515436) (lf 121508719763613) (lf 121508719763613)) (lf 35738222026797) (lf 1810525) (lf 1153061709118423230))) (node (node (node (lf 4630814725) (lf 3473689) (lf 4630814725) (lf 4630814725)) (node (lf 1315075282931302404) (lf 138551887888456) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 869299194305052832) (lf 129757942939812)) (node (node (lf 5436088337) (lf 3539287) (lf 5436088337) (lf 5436088337)) (lf 103915728511147) (lf 7315497029) (lf 16980517101)) (node (node (lf 31338296188951) (lf 1695879) (lf 31338296188951) (lf 31338296188951)) (lf 34638441930791) (lf 122610110881943) (lf 1024121)) (node (node (lf 10805829787) (lf 13422362676) (lf 10805829787) (lf 10805829787)) (lf 68723570745373) (lf 139103322218653) (lf 70926621089889))) (node (node (node (lf 1237127) (lf 3506477) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 136353804124246) (lf 15503515811) (lf 15503515811)) (lf 13758963909) (lf 66528037642343)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 909391) (lf 69826572574767)) (node (node (lf 972865490711134344) (lf 102264782405656) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465886920854) (lf 66526963769369) (lf 17114816747)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244527) (lf 123710025195735) (lf 141304224751841))) (node (node (node (lf 7379382255801213173892) (lf 3359035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554490237064) (lf 139654889193596) (lf 127554490237064) (lf 127554490237064)) (lf 44535120453641) (lf 1974505)) (node (node (lf 10268876947) (lf 3424633) (lf 10268876947) (lf 10268876947)) (lf 62126769446959) (lf 132506252353737) (lf 1974385)) (node (node (lf 120409073868947) (lf 105563585773596) (lf 120409073868947) (lf 120409073868947)) (lf 1414163272302936090) (lf 16711884953) (lf 1153060609606779068)) (node (node (lf 123708011454623) (lf 139650460008506) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 106389051217826615441096736) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 16643981379) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241712) (lf 15638225061)) (node (node (lf 1187975) (lf 3195211) (lf 1187975) (lf 1187975)) (lf 1053944579064430763) (lf 1679555) (lf 68727060930667)) (node (node (lf 118207768879251) (lf 10201653272) (lf 118207768879251) (lf 118207768879251)) (lf 8855301943827497320592) (lf 120960776290500) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 117659287601196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 53332555702301) (lf 70927023841377))) (node (node (node (lf 13221568645) (lf 3244315) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 15034081376) (lf 11611185285) (lf 11611185285)) (lf 1153027620231053472) (lf 1612349146718330950)) (node (node (lf 10805715085) (lf 3277151) (lf 10805715085) (lf 10805715085)) (lf 130304812884139) (lf 14832771277) (lf 139104396091565)) (node (node (lf 84628054252200188107210760) (lf 15033491552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1396149973103861798) (lf 972895731106496662) (lf 8121032761)) (node (node (lf 10671579287) (lf 15033172020) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 139103053652125) (lf 116061638510497148659695712))) (node (node (node (lf 40133852209157) (lf 3522863) (lf 40133852209157) (lf 40133852209157)) (node (lf 127005875298467) (lf 131956428636256) (lf 127005875298467) (lf 127005875298467)) (lf 1679557) (lf 16175145191)) (node (node (lf 14161207443) (lf 3441003) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 1958095) (lf 140203907735787)) (node (node (lf 32437539397651) (lf 13892780056) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136309) (lf 16711885015) (lf 16846119099)) (node (node (lf 53328528777241) (lf 138550679928886) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211743) (lf 140202833862815) (lf 141304224555201))) (node (node (node (lf 42334217805837) (lf 3522875) (lf 42334217805837) (lf 42334217805837)) (lf 32438747504683) (lf 99135754527523827993837576) (lf 136905372803273)) (node (node (lf 10268876933) (lf 3539321) (lf 10268876933) (lf 10268876933)) (lf 62126769446929) (lf 8265082710607389065360) (lf 62129722695729)) (node (node (lf 981886983952621714) (lf 10469629980) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399648923) (lf 9150593986187843141784) (lf 1720445434923434078)) (node (node (lf 106113677893777) (lf 13893107776) (lf 106113677893777) (lf 106113677893777)) (lf 106115691372703) (lf 106390194929469984315408416) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3195157) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 17046683715) (lf 12013854883) (lf 12013854883)) (lf 96718788228420168508112928) (lf 15906709701)) (node (node (lf 1433735) (lf 3342667) (lf 1433735) (lf 1433735)) (lf 26941055131685) (lf 1925327) (lf 62129722466349)) (node (node (lf 100615985488019) (lf 425991) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 120960776175764) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (lf 35738221977629) (lf 139103322218715) (lf 70927023808577))) (node (node (node (lf 13221666949) (lf 3440927) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 16644694136) (lf 1368103) (lf 1368103)) (lf 1614019) (lf 1612349146650951718)) (node (node (lf 14026940553) (lf 3408225) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 13758931085) (lf 139104127393965)) (node (node (lf 119307280507029) (lf 16644104312) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973036613654) (lf 53332287348809) (lf 17181909224)) (node (node (lf 14966579351) (lf 16912449588) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 69825498701915) (lf 141304359002305))) (node (node (node (lf 84122371432581) (lf 3506485) (lf 84122371432581) (lf 84122371432581)) (node (lf 11208532105) (lf 136354877866086) (lf 11208532105) (lf 11208532105)) (lf 1630279) (lf 136905372803303)) (node (node (lf 15944596496403) (lf 3408241) (lf 15944596496403) (lf 15944596496403)) (lf 16040452267) (lf 62128917192781) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 123709622509721) (lf 139105067180253)) (node (node (lf 35736342700049) (lf 109963645616186) (lf 35736342700049) (lf 35736342700049)) (lf 34638576148527) (lf 140202699579551) (lf 141303419248833))) (node (node (node (lf 95118293082253) (lf 3473729) (lf 95118293082253) (lf 95118293082253)) (lf 10994736874783114616866) (lf 128107668906183) (lf 1925227)) (node (node (lf 30238247673875) (lf 3391869) (lf 30238247673875) (lf 30238247673875)) (lf 12953460911) (lf 1761491) (lf 111225344864161882050265136)) (node (node (lf 85835946946058649289785356) (lf 126454307012636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 7010609527555859234970) (lf 14832853203) (lf 1720444884026638398)) (node (node (lf 123708011454617) (lf 131954281152576) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309487) (lf 9445746397716005191840) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3293463) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 123158724870216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 141300197744801) (lf 129757943185604)) (node (node (lf 927837191354318982) (lf 3408215) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416805) (lf 1053962173398220994) (lf 132507057873069)) (node (node (lf 7895918115861830975622) (lf 12885426183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094074901) (lf 1540282755513507862) (lf 1859795)) (node (node (lf 2080595991) (lf 12482723892) (lf 2080595991) (lf 2080595991)) (lf 68723839311901) (lf 15101305037) (lf 70926889590849))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 17047347326) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1613893) (lf 1044962122311188646)) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 69826572574827)) (node (node (lf 720660063086346376) (lf 85772107743256) (lf 720660063086346376) (lf 720660063086346376)) (lf 855784546461073558) (lf 48934106505241) (lf 17114833147)) (node (node (lf 18144022470681) (lf 13087719478) (lf 18144022470681) (lf 18144022470681)) (lf 1135011022429847708) (lf 69825364451415) (lf 141304358904033))) (node (node (node (lf 10268844169) (lf 3424567) (lf 10268844169) (lf 10268844169)) (node (lf 15637717129) (lf 138554572243056) (lf 15637717129) (lf 15637717129)) (lf 7896134315035445444742) (lf 16712016103)) (node (node (lf 29138736029701) (lf 3506545) (lf 29138736029701) (lf 29138736029701)) (lf 8781505959783715651750) (lf 62128917192721) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 94568469331996) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 16711950553) (lf 141304224522429)) (node (node (lf 88521357631641) (lf 126456320278586) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705567) (lf 1843297) (lf 9482761497348356702400))) (node (node (node (lf 112711552966797) (lf 3227973) (lf 112711552966797) (lf 112711552966797)) (lf 129204227498147) (lf 8560262142083443769540) (lf 1630363545496281130)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 11879686289) (lf 14430134419) (lf 132507192107241)) (node (node (lf 88521223397525) (lf 139648446742556) (lf 88521223397525) (lf 88521223397525)) (lf 9224218816401005428890) (lf 14967070875) (lf 141304358756543)) (node (node (lf 8265006124671624773776) (lf 13422362691) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866527) (lf 1892579) (lf 3227913))))) (node (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 15033983072) (lf 2885984291) (lf 2885984291)) (lf 9371810785588483047582) (lf 15772442787)) (node (node (lf 918828892453707908) (lf 3457353) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167022243) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 84023517546408279781031942) (lf 3506559) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16174817457) (lf 14832836805) (lf 141303419347121)) (node (node (lf 103914386137229) (lf 13087637548) (lf 103914386137229) (lf 103914386137229)) (lf 35738222026781) (lf 68725987057755) (lf 1153061708313116862))) (node (node (node (lf 78582687194285503361908741) (lf 3490073) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11611185315) (lf 139651399532616) (lf 11611185315) (lf 11611185315)) (lf 1153027620231151792) (lf 1892455)) (node (node (lf 5436219409) (lf 3277149) (lf 5436219409) (lf 5436219409)) (lf 103915460059301) (lf 7315628109) (lf 16175177933)) (node (node (lf 31338296188937) (lf 14362001415) (lf 31338296188937) (lf 31338296188937)) (lf 34638441930775) (lf 122609976533143) (lf 991285)) (node (node (lf 10805829783) (lf 647220) (lf 10805829783) (lf 10805829783)) (lf 106115557187741) (lf 16980353229) (lf 70926621089857))) (node (node (node (lf 1368199) (lf 3522861) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 138552827412566) (lf 12282355879) (lf 12282355879)) (lf 1646789) (lf 62129454243913)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 1712335) (lf 69826438324327)) (node (node (lf 972865490711117960) (lf 105563317338136) (lf 972865490711117960) (lf 972865490711117960)) (lf 855784546461073558) (lf 66526426767385) (lf 17114816731)) (node (node (lf 53330676293663) (lf 126456051843126) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 140202833862875) (lf 141304224751809))) (node (node (node (lf 1155085) (lf 3391803) (lf 1155085) (lf 1155085)) (lf 127555161342088) (lf 57729796874249) (lf 16712016073)) (node (node (lf 10537312403) (lf 3449251) (lf 10537312403) (lf 10537312403)) (lf 35737416605713) (lf 132505178546321) (lf 62129856946225)) (node (node (lf 837756402579759250) (lf 10469531676) (lf 837756402579759250) (lf 837756402579759250)) (lf 1414164371814563866) (lf 136904298930377) (lf 1139548160517701820)) (node (node (lf 88521223381137) (lf 12885450816) (lf 88521223381137) (lf 88521223381137)) (lf 106115691405471) (lf 106390194929471084095537184) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 16644595832) (lf 12013838499) (lf 12013838499)) (lf 96718788228421268288241696) (lf 15906660549)) (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 1053944578930204834) (lf 1794253) (lf 62129722712109)) (node (node (lf 100615985504407) (lf 10469212167) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 120960776290452) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939724) (lf 123156845821996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860085) (lf 68725987057693) (lf 70927023841345))) (node (node (node (lf 10000375941) (lf 3391773) (lf 10000375941) (lf 10000375941)) (node (lf 1417381) (lf 15436734566) (lf 1417381) (lf 1417381)) (lf 1153027620096835744) (lf 1612349146718330918)) (node (node (lf 11879456909) (lf 3318163) (lf 11879456909) (lf 11879456909)) (lf 103915460010125) (lf 15906513101) (lf 16980484301)) (node (node (lf 84628054252200188107194376) (lf 15436144742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1396149973103861782) (lf 999917878962077846) (lf 13872528070709319761976)) (node (node (lf 12819095707) (lf 15435874356) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 9298167940976811278492) (lf 141304359002361))) (node (node (node (lf 40133852274697) (lf 3178801) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 13758931077) (lf 16712016103)) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (lf 16040468655) (lf 1712209) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 117657945423896) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558553) (lf 14564384921) (lf 2072701)) (node (node (lf 35736342732817) (lf 139650191573046) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956087) (lf 140202699612375) (lf 141303956250849))) (node (node (node (lf 9887797121270329483268) (lf 3375425) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 99135754527527676485877768) (lf 16712081641)) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (lf 11215908654132681342992) (lf 8855378520966094717072) (lf 62129722499121)) (node (node (lf 1286173) (lf 13892812828) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 1794139) (lf 1720445434923434046)) (node (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 141302345441489) (lf 3375365)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 17047249022) (lf 15235080355) (lf 15235080355)) (lf 106115691421873) (lf 15906709669)) (node (node (lf 1433759) (lf 3440973) (lf 1433759) (lf 1433759)) (lf 26941055131661) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 118209782145171) (lf 1105972) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 1761367) (lf 2056419)) (node (node (lf 2214846491) (lf 138550008840236) (lf 2214846491) (lf 2214846491)) (lf 68723839311925) (lf 16980353243) (lf 70927023743073))) (node (node (node (lf 13221798021) (lf 3522847) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 16912449615) (lf 30239724199971) (lf 30239724199971)) (lf 1630403) (lf 131407143526599)) (node (node (lf 11879587985) (lf 3440993) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 15906611405) (lf 9298240007368015970476)) (node (node (lf 88520954929289) (lf 16912539772) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 66526963769431) (lf 17181909208)) (node (node (lf 14966841503) (lf 17046683700) (lf 14966841503) (lf 14966841503)) (lf 139100905906333) (lf 69825498701911) (lf 141304358969585))) (node (node (node (lf 9731907717) (lf 3522869) (lf 9731907717) (lf 9731907717)) (node (lf 15637733541) (lf 138553901154406) (lf 15637733541) (lf 15637733541)) (lf 56630687899719) (lf 132506789404873)) (node (node (lf 29138736029715) (lf 3441009) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 136349643374616) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 136903762043081) (lf 139105067180221)) (node (node (lf 53328528744465) (lf 13893058618) (lf 53328528744465) (lf 53328528744465)) (lf 34638576148511) (lf 8265145767599913156766) (lf 9482770506747171700960))) (node (node (node (lf 112710479126669) (lf 3506497) (lf 112710479126669) (lf 112710479126669)) (lf 96218878664867) (lf 119310502125705) (lf 7449976939)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (lf 16174686383) (lf 1794259) (lf 111225898279995991998988336)) (node (node (lf 85837127663781805736280084) (lf 131951865233436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224227824150620029098) (lf 16846135515) (lf 141304358985951)) (node (node (lf 123708011454609) (lf 136352327729216) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309471) (lf 9445746397716005126304) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 3375385) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 126457259802696) (lf 1351717) (lf 1351717)) (lf 141300197728433) (lf 129757943185572)) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (lf 90673421238059478307651620) (lf 1679437) (lf 16980484331)) (node (node (lf 7896026205551489900678) (lf 12886007872) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557072917) (lf 1540279456911376406) (lf 1859763)) (node (node (lf 6375596055) (lf 12885426228) (lf 6375596055) (lf 6375596055)) (lf 33538661785629) (lf 16980386013) (lf 70926889525345))) (node (node (node (lf 319495) (lf 3309863) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 123159664394326) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 42336097181701) (lf 1071984270166769830)) (node (node (lf 1204243) (lf 3539297) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 663631) (lf 62129856929839)) (node (node (lf 7969714099905612644488) (lf 94568200896536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465887019174) (lf 66526426882073) (lf 16980599019)) (node (node (lf 35736342749213) (lf 109963377180726) (lf 35736342749213) (lf 35736342749213)) (lf 1135012671898615964) (lf 69825364418591) (lf 141304358904001))) (node (node (node (lf 110511187435657) (lf 3473719) (lf 110511187435657) (lf 110511187435657)) (node (lf 96768164659336) (lf 139654083887216) (lf 96768164659336) (lf 96768164659336)) (lf 8486430125394151096454) (lf 15638257865)) (node (node (lf 29139004465157) (lf 3539313) (lf 29139004465157) (lf 29139004465157)) (lf 1450033) (lf 101553901283135817486237712) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 10469408796) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455803985946) (lf 15101272217) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 131953878499386) (lf 106113677910173) (lf 106113677910173)) (lf 69823216672815) (lf 53332690051153) (lf 3162371))) (node (node (node (lf 774704907479523460) (lf 3227975) (lf 774704907479523460) (lf 774704907479523460)) (lf 129205167038635) (lf 7969930299079227113608) (lf 16040960235)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 16174686381) (lf 14698569875) (lf 132507192107217)) (node (node (lf 121506840682651) (lf 11543150636) (lf 121506840682651) (lf 121506840682651)) (lf 9224227823600260169882) (lf 14698569883) (lf 140203773386943)) (node (node (lf 8265006124671624741008) (lf 13423370312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551833775) (lf 1925347) (lf 3260681))))) (node (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 15435874371) (lf 2886000675) (lf 2886000675)) (lf 1581121) (lf 15906709731)) (node (node (lf 385041) (lf 3490121) (lf 385041) (lf 385041)) (lf 837765199746654370) (lf 12175328519692063703106) (lf 9224444023324234498218)) (node (node (lf 87421443301523) (lf 3539327) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 14564237461) (lf 141303419314353)) (node (node (lf 6936696433977169445004) (lf 109962706092076) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 53332555816989) (lf 1148555359906676926))) (node (node (node (lf 10000343173) (lf 3522841) (lf 10000343173) (lf 10000343173)) (node (lf 1351843) (lf 14362992726) (lf 1351843) (lf 1351843)) (lf 1153027620231151776) (lf 61029942616103)) (node (node (lf 82209907429036952849055752) (lf 3211615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739125925) (lf 100344827939109294114897932) (lf 16175177901)) (node (node (lf 84628054252200188107210772) (lf 14362402902) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 31339772698647) (lf 999917878962176198) (lf 1024053)) (node (node (lf 12819112095) (lf 1695796) (lf 12819112095) (lf 12819112095)) (lf 139101174472891) (lf 14832738461) (lf 70926620958785))) (node (node (node (lf 1630343) (lf 3359023) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 139652339056726) (lf 15503581351) (lf 15503581351)) (lf 13490495621) (lf 66527500755017)) (node (node (lf 12013707411) (lf 3539303) (lf 12013707411) (lf 12013707411)) (lf 11879702699) (lf 1695943) (lf 69826438291503)) (node (node (lf 1269787) (lf 13087473688) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 15101272279) (lf 17114816699)) (node (node (lf 18143888220177) (lf 131953610063926) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956091) (lf 123710025195679) (lf 141304224686305))) (node (node (node (lf 24740957921293) (lf 3440955) (lf 24740957921293) (lf 24740957921293)) (lf 127555161325704) (lf 99135754527527676485877828) (lf 2040041)) (node (node (lf 86321931657349) (lf 3473785) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 132506252353681) (lf 70926084202545)) (node (node (lf 981871590655615122) (lf 13087506460) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 136904298930329) (lf 1153060608667254972)) (node (node (lf 106113677893785) (lf 13087801408) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117051) (lf 106390194929471084095471648) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3490065) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 16912449603) (lf 15235063971) (lf 15235063971)) (lf 96718788228421268288176160) (lf 15906660517)) (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 1925325) (lf 68727060930637)) (node (node (lf 118208171548823) (lf 10470088732) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 118761350267028) (lf 9445818464107209818288)) (node (node (lf 8117414155484147122316) (lf 126455380754476) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33539064438813) (lf 12839492372788972978204) (lf 70927023808625))) (node (node (node (lf 13221601413) (lf 3490077) (lf 13221601413) (lf 13221601413)) (node (lf 1351813) (lf 16107823216) (lf 1351813) (lf 1351813)) (lf 565315) (lf 1612345848116068390)) (node (node (lf 10805715081) (lf 3342687) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 14832738501) (lf 16980484269)) (node (node (lf 88520954929301) (lf 16107233392) (lf 88520954929301) (lf 88520954929301)) (lf 1396146674501730326) (lf 999917328870719638) (lf 141303956185305)) (node (node (lf 14966579355) (lf 16107044916) (lf 14966579355) (lf 14966579355)) (lf 106115557073053) (lf 1826911) (lf 141304359002353))) (node (node (node (lf 9739988966106397196292) (lf 3375413) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 138553498501216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13758931077) (lf 15638257865)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 53331750395977) (lf 132507192058031)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023607) (lf 123709622509769) (lf 14020102025498287898684)) (node (node (lf 53328528777233) (lf 105565599039546) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956079) (lf 122610245099679) (lf 141303956250817))) (node (node (node (lf 86321394720901) (lf 3408193) (lf 86321394720901) (lf 86321394720901)) (lf 58826892337187) (lf 99135754527527676485861384) (lf 16175145161)) (node (node (lf 702645114753925252) (lf 3219847) (lf 702645114753925252) (lf 702645114753925252)) (lf 11216124826914795126800) (lf 8855446076609906966672) (lf 111225898279995991999184976)) (node (node (lf 18143888236565) (lf 117658213859356) (lf 18143888236565) (lf 18143888236565)) (lf 138001528610971) (lf 6376104027) (lf 1720445434923302974)) (node (node (lf 106113677861009) (lf 123158187999296) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 9445746397716005191888) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013887651) (lf 13893173320) (lf 12013887651) (lf 12013887651)) (lf 141300197744829) (lf 15637979301)) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 1925315) (lf 16175177963)) (node (node (lf 118209782210711) (lf 12214919222) (lf 118209782210711) (lf 118209782210711)) (lf 837769598262853778) (lf 52232641372183) (lf 2056403)) (node (node (lf 4228128799) (lf 139649520484396) (lf 4228128799) (lf 4228128799)) (lf 35738221912093) (lf 14832853149) (lf 70927023743041))) (node (node (node (lf 7231862348606289805445) (lf 3178789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 16913129596) (lf 56628540137507) (lf 56628540137507)) (lf 1728707) (lf 1071984270166999238)) (node (node (lf 14027071633) (lf 3473761) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 14832738445) (lf 1957999)) (node (node (lf 119307817394327) (lf 17046683655) (lf 119307817394327) (lf 119307817394327)) (lf 100617327796375) (lf 53332287348761) (lf 16712007896)) (node (node (lf 8191210140627843104918) (lf 102266795671606) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864795044787617948) (lf 53332690001951) (lf 141304358969569))) (node (node (node (lf 10268778629) (lf 3359031) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 139653412798566) (lf 11879637129) (lf 11879637129)) (lf 98531217785703672605851654) (lf 16175145191)) (node (node (lf 15944596496389) (lf 3457393) (lf 15944596496389) (lf 15944596496389)) (lf 16040452263) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 66524279119897) (lf 136903762043033) (lf 141304224653533)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705591) (lf 9371954918371161129118) (lf 9482770506746634698944))) (node (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 119311039013061) (lf 7315742763)) (node (node (lf 30238650343447) (lf 3506557) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 1728659) (lf 111225898279995991730552880)) (node (node (lf 85837127663781805736280076) (lf 136349911810076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9224227824150620029082) (lf 14832853147) (lf 141304358887647)) (node (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551866551) (lf 9445746397715736690848) (lf 3178761)))) (node (node (node (node (lf 4630585349) (lf 3408153) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 131954818023496) (lf 29140078338083) (lf 29140078338083)) (lf 141300197728417) (lf 127558517031076)) (node (node (lf 3288473613) (lf 3473751) (lf 3288473613) (lf 3288473613)) (lf 90673421238059478307602444) (lf 6241787981) (lf 15906726061)) (node (node (lf 7896026205551422750854) (lf 1597575) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464596172608667668) (lf 12617996333166656798742) (lf 1728691)) (node (node (lf 6375858207) (lf 548916) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 15101304989) (lf 70926889525313))) (node (node (node (lf 581639) (lf 3309867) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 126458199326806) (lf 11745419427) (lf 11745419427)) (lf 1459208065340948484) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 647239) (lf 69826572574823)) (node (node (lf 972865490711134356) (lf 10200973336) (lf 972865490711134356) (lf 972865490711134356)) (lf 104465887019158) (lf 66526963769417) (lf 16980599003)) (node (node (lf 53328528793629) (lf 13893025846) (lf 53328528793629) (lf 53328528793629)) (lf 1564735) (lf 105785658228184424664121374) (lf 141304358772929))) (node (node (node (lf 13490069641) (lf 3506487) (lf 13490069641) (lf 13490069641)) (node (lf 127555161342116) (lf 138555109113976) (lf 127555161342116) (lf 127555161342116)) (lf 8486466157489704943750) (lf 16712081641)) (node (node (lf 10182836931262867980292) (lf 3252619) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 35737416622125) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 120407194820755) (lf 100066027552796) (lf 120407194820755) (lf 120407194820755)) (lf 1414164371881812010) (lf 16711885001) (lf 1153060609606910172)) (node (node (lf 106113677910169) (lf 136351925076026) (lf 106113677910169) (lf 106113677910169)) (lf 69823216672799) (lf 70925010329693) (lf 3195139))) (node (node (node (lf 918820095555379332) (lf 3375433) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082649251) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607917) (lf 14564352197) (lf 132507192074417)) (node (node (lf 121506572230805) (lf 100067101294636) (lf 121506572230805) (lf 121506572230805)) (lf 1548349) (lf 16846119067) (lf 1153061709118554334)) (node (node (lf 8265006124671490523280) (lf 14362001475) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551833759) (lf 1859747) (lf 3195149))))) (node (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 16107724912) (lf 11208532131) (lf 11208532131)) (lf 96716463925156082222497824) (lf 15638225093)) (node (node (lf 9961593105864873607174) (lf 3539273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 1695949) (lf 1941613)) (node (node (lf 100615582834835) (lf 3244417) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607889) (lf 14832672917) (lf 9445818464107210014928)) (node (node (lf 8117288054694580748428) (lf 13892943916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064504365) (lf 68725987057741) (lf 2105473))) (node (node (node (lf 11074084997) (lf 3195163) (lf 11074084997) (lf 11074084997)) (node (lf 11611185315) (lf 15033172047) (lf 11611185315) (lf 11611185315)) (lf 9445602264933595480224) (lf 57731273252903)) (node (node (lf 9731940489) (lf 3244383) (lf 9731940489) (lf 9731940489)) (lf 103915460059277) (lf 14027432133) (lf 139104396091597)) (node (node (lf 84628054252196339615170568) (lf 15033171975) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 34638307581975) (lf 999917878962176150) (lf 2039929)) (node (node (lf 14966595743) (lf 14362001460) (lf 14966595743) (lf 14966595743)) (lf 103916399599773) (lf 16980353181) (lf 70926084087873))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 126458870415456) (lf 15503646887) (lf 15503646887)) (lf 13490495621) (lf 66528037642313)) (node (node (lf 10403111059) (lf 3359083) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1827023) (lf 132507192090855)) (node (node (lf 32437673631771) (lf 109961363914776) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813337) (lf 14564384969) (lf 16846250171)) (node (node (lf 35736342732825) (lf 136351656640566) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 140202833862871) (lf 141304224686273))) (node (node (node (lf 24740957888517) (lf 3506491) (lf 24740957888517) (lf 24740957888517)) (lf 1400875) (lf 99135164195684672269221896) (lf 1908937)) (node (node (lf 10537345173) (lf 3506553) (lf 10537345173) (lf 10537345173)) (lf 62125695672337) (lf 8855446076609906966728) (lf 62129856716849)) (node (node (lf 981886983952629915) (lf 109961632350236) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559963) (lf 136903761928345) (lf 2089087)) (node (node (lf 123705863938201) (lf 109964048269376) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372719) (lf 106390194929471083827036192) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3522835) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 16913031292) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268019740704) (lf 15235326117)) (node (node (lf 1302663) (lf 3293515) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1794255) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 11543830572) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 120960373522580) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 131952938975276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221977645) (lf 15101305051) (lf 70927023808609))) (node (node (node (lf 11074183301) (lf 3522845) (lf 11074183301) (lf 11074183301)) (node (lf 11611185285) (lf 16643981391) (lf 11611185285) (lf 11611185285)) (lf 581699) (lf 13208364209916567142438)) (node (node (lf 11879456905) (lf 3375457) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 15906480325) (lf 15906480301)) (node (node (lf 84122774184073) (lf 16643981319) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835849238) (lf 1777753) (lf 140754200363224)) (node (node (lf 12819095703) (lf 16643981364) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 53332690034775) (lf 141304359002337))) (node (node (node (lf 9740205138888510980100) (lf 3391797) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 139653010145376) (lf 11879637157) (lf 11879637157)) (lf 1613957) (lf 1908967)) (node (node (lf 1220629) (lf 3375473) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 62127843418185) (lf 140203907735727)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136281) (lf 136904298930391) (lf 141304224768237)) (node (node (lf 53330676293661) (lf 13087752250) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 140202699612319) (lf 141303956119745))) (node (node (node (lf 95117487743109) (lf 3440961) (lf 95117487743109) (lf 95117487743109)) (lf 58827831877675) (lf 119310502125765) (lf 16712016073)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 11879702701) (lf 8855446076609906933904) (lf 111225898279995991999184944)) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (lf 102816351084699) (lf 14967087323) (lf 14093889002892771967038)) (node (node (lf 123705863905425) (lf 126456722931776) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 8302034753247350751392) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 117661166649416) (lf 15235113123) (lf 15235113123)) (lf 141300197744817) (lf 15906414757)) (node (node (lf 1695919) (lf 3359063) (lf 1695919) (lf 1695919)) (lf 59926403964965) (lf 1925339) (lf 139104396091627)) (node (node (lf 6715326495144419672198) (lf 12483354682) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638464533) (lf 1540282755513507910) (lf 2056371)) (node (node (lf 6375612447) (lf 12214255668) (lf 6375612447) (lf 6375612447)) (lf 68723839311917) (lf 139103053766813) (lf 70927023611969))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 17046683727) (lf 56628540203047) (lf 56628540203047)) (lf 1859779) (lf 1071984270166999206)) (node (node (lf 14027202705) (lf 3490145) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 15906480269) (lf 62129856929895)) (node (node (lf 119307280507017) (lf 17046757502) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 66526426882121) (lf 140754200363224)) (node (node (lf 1318945) (lf 105565330604086) (lf 1318945) (lf 1318945)) (lf 1135012671898730668) (lf 69825498701855) (lf 141304358969537))) (node (node (node (lf 13490004101) (lf 3408183) (lf 13490004101) (lf 13490004101)) (node (lf 15637815463) (lf 136355548954736) (lf 15637815463) (lf 15637815463)) (lf 127008023060679) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 62127843385361) (lf 9372026984762366017742)) (node (node (lf 120407060603027) (lf 139648178307096) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023577) (lf 15101272265) (lf 141304224653501)) (node (node (lf 53330676293649) (lf 123157785346106) (lf 53330676293649) (lf 53330676293649)) (lf 69823216705583) (lf 9371954918370892693662) (lf 9482770504547611443392))) (node (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (lf 102815948431523) (lf 128107132035269) (lf 7449960491)) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (lf 12953460909) (lf 14698602707) (lf 111225898279994892218925104)) (node (node (lf 85837127663781805736230924) (lf 138548935098396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9224227824150619963546) (lf 16846151899) (lf 141304358887615)) (node (node (lf 8265006124671624773784) (lf 139650862661696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551866543) (lf 9445746396616225063072) (lf 3211529)))) (node (node (node (node (lf 4630683653) (lf 3424537) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338053) (lf 136352864600136) (lf 29140078338053) (lf 29140078338053)) (lf 141300197630113) (lf 129757540286628)) (node (node (lf 5435957257) (lf 3490135) (lf 5435957257) (lf 5435957257)) (lf 97318390292645) (lf 7315529805) (lf 139104127639725)) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 1540282755446259734) (lf 137454121795762)) (node (node (lf 86441664369572614550798358) (lf 1597492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570810909) (lf 139103322218701) (lf 70926889394241))) (node (node (node (lf 1122439) (lf 3391789) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 131955757547606) (lf 12282290339) (lf 12282290339)) (lf 13758963909) (lf 1908841)) (node (node (lf 1234000593027235859) (lf 3424615) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7449485359) (lf 778319) (lf 62129856897071)) (node (node (lf 972861642219094152) (lf 100065759117336) (lf 972861642219094152) (lf 972861642219094152)) (lf 100617260679318) (lf 53332287234073) (lf 16980598971)) (node (node (lf 35736342749209) (lf 117659958689846) (lf 35736342749209) (lf 35736342749209)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 141304224751857))) (node (node (node (lf 13490135177) (lf 3522871) (lf 13490135177) (lf 13490135177)) (node (lf 1044931881714614408) (lf 139654620758136) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1646665) (lf 16175145161)) (node (node (lf 86321931657363) (lf 3375481) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688749) (lf 132506252353741) (lf 9372022478413690945710)) (node (node (lf 120409073901723) (lf 102265050841116) (lf 120409073901723) (lf 120409073901723)) (lf 1414164371881811994) (lf 14564270233) (lf 1153060609606910140)) (node (node (lf 123705863954585) (lf 138550948364346) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 106390194929471084095537232) (lf 3227907))) (node (node (node (lf 918828891648401540) (lf 3408201) (lf 918828891648401540) (lf 918828891648401540)) (lf 129204361715875) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 84022336846697872777953286) (lf 3441023) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833297) (lf 14832787653) (lf 141303419363505)) (node (node (lf 103914654638229) (lf 102266124582956) (lf 103914654638229) (lf 103914654638229)) (lf 35738222026805) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (node (lf 1335331) (lf 14362894422) (lf 1335331) (lf 1335331)) (lf 7084410014100092207262) (lf 15772475619) (lf 3162383))))))
set_option maxRecDepth 524288 in
private def p2472809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x303e18583df06e930360618c0b8aea0592604c1ed060210a2603c665180b08b41304c03834e3006059809897f71c545fd4bff89e6143a5fec5f90886193430e4bfb8a121cec39e844909312fe6116844f0c392fde36385ff0c692fd62e084f70a492fce085809897e306dc2054bef89e614225f6c2250c352fae340871e85e70bcc04c4be98d2a2f9e2fd861897cb03a42864be38c02090431c4be18e261dfa5b3c73916cd0c1e18382f501312f7e05982cb01312f7635e85b30edd2f6e195832901f62f6611b823515252f5e47687dc97ab136437b4bd388ba196c22c4bd186ea15e43c24b958356058a0fec7650ec21a5c3538b9483ef07dc04581fc979f06b42bc85d4813f11a404f8464979b0f541954bcb905a02645e4c15107e60dd2416c27510592f1e2218618978b1af43764bc39732254a5e0c7130ec522264448484905b0fc41b947ef8fde20b25dfc55d0e692ef61fb83f901312eee3d785c70f012ee6111825a976f1c844d84bb584ee0de25d9c0e70b4e13c42854bb18e7e1d145304baf86162eb61f9833c975709f41b943e387c20f8a5d4c5b30ed92e9e0d08b80974b1c8c4ad4b8186ea0de40d28b8097470bbc04c4ba187561d825cfc3f5067923e63f988f90ed92e7612183f1067119a6334872e97371c642854b998e4624f25cbc73b172b1cf424c4b938b4e0ec43b04b91871e0dfc4bf4b8f84c6081c1324b8d8cde1cd25c5c24301312e1e2b08b8697131eac3974b8781ce04fa5c2c38f0726264a5c1c2fb045609925c0c2cf01312dfe112826096fb17e430c4b7b8d5a186a415c8f310552de622186a10c412dde350861a96eb1a1c5b9c5810eb92dc61fe833c96df12bc256875c96db091c1304b6b966a1042597c565165d2da639c875c96cf1b2c3bf4b658e8a0dea5b1c4570a512d86221861c96bf08fc186833e96bb08fc12d4b5b87d61dfa5acc015086210cc23f43e387c602625abc24307ce0d025aac723143d2d4e11f830d06712d4639189f2969f0b245a6c1a501312d2e178824304c52cb62b38b2c905f1fc44174b49907e23425a3c2f101312d16354875e903313cc28547e78fce20625a1c5e90fdb1fb44594b298e3217f4594850c9683171c2934b3f8456097a59ec4570c712cee2af8140904f204c4768826967321b441fc8f3107d2cde356875e966b0c7453e886c9667157c070813e9663157433787378f7e1cda597c7c10e6d2cb63e187369657110c30c87190a112ca60708014964f13d406649cf939e245c00a4b258cbe26b2591c30304c52c864cd89b10f8626ba50eca1d08112c7e3b48b1d95ca22ba58dc6050e3d2c660d68164962f15243994b158b5a217e42f85190fe22282589c3d50ed92c46195812510ab215447d881a961f1afc35b8b0d810e121440088ed11112c2e24b85aa96130cec19f81af02312c1e38c84fd0c392c162058b03953a0caa580c65d0e5d2bfe2ac8afa95fb169c3b04afb8b36142a57cc64b0e610c6618c8a210e4a268257bc3cb153f2a7c2044af590e622de45c88b695e7158439a48f191e223cc4584aeb89e214a2568c5050e692b3e57288ce86330c644d04a1d957a1daa18ccaeb128e1e1c3918a1f0f7e1eac3e087c3143a288c50c89e715e61cd456783cb078a0c644dd830b13a12af655e88f8959f2bac4a38723143e1f0c4f383510f8228640ea87ab14461efc50e8787142a27ec39685491586285c56788758b6621d4568876c86330d440ea8723143e0ef41e589bb067a03bc57987350a5e152450b85b30a32225c44d87f30fda206c43588af11fe04942f3876906321b9c2084af38e46199450f48bf91c622fa2aac55515cd2bc63f8885e95df199430d4aed889e187a575cae914fe287a574c56115cf199439a4ae591f623e2571c73f0e3d2a5e2088a970e552b8647188e0917b22f43154adf89ea1c7a56ec86b10de1fcc3f6885511f22384194876b0c4a1caa56dc5f90c9e18da56cc1a9018e045a56bc7f3112e146256ac5b30bc52b4e0e3841095a31fc44824ac38e261cec39e8ac2959f103c20582e506fa0e444c289670d5a2b362d3876295970d2c1e580f90eda0cac564c8ff10b3238c42c4ac38e9e2b0c24c4ac791fe2b16471889a9587112430c4ac189e61c7a55fc6650e612af647d886a957714ec50b48538fe2214a55cc4f10a49213e42788f310392ade07084f50a152ad60f780989567021c02787ff11d61fd2404c07105711fa604387e910112ac62c585e2955f083c1264aad8cba1a9430d420985720ad4104828c955721b4554c8f311e12a9e2b08732954b1a843ae4aa389f61c7a550c8fb11792a7e1948a9d90d62a6e47d8854953319ac3984a9791c22a56471886e9527000404387dd11da20023f0c0010fbf1f843ef4a918fe221d2547c5930b461262546c3eb07ea0ed2545c5910b3e1262544c08b011a0ffa543c001090a1f7c46e888a950b1a84541c59b0eb92a0642a832a94ff1c8c4d04a7d91e6213a176c08705da1ffc475884a8cab19541238262892b125400a4a7b81f214d428d4a79846e1afc3154a7781fa16d428c4a7589a216242f44a738b0a16bc2f14a7194e214cc29e8a1694e328ec29b8a1894df14cc2a0894a94db14bc299853d142e29ae221850894d327744c88a5707020efc533c2e5081129961a2834d135d298e1a2834b1279) (ReplayFast.packedGroup 6 0x460088498802b281c00a48c994060052463ca0f002923064a280149173282c00a48ab9372005244fc9e50029224e4cf8014911f27fc00a488992ca0052442ca130029220e4c18014910327ec00a449389260052219c433002910d621a80148913122400a44318862005221bc437002912164558484810f22ac0434001915600023fdc8cd0ff520e646e8838902b237440a487b91ba21ea43bc8ed11111f7647687dc902323b440847fd91da1ff23f5c8eb0fd50b0e43b82c2833f21dc0cf40bf90ee02fa421c8771085218e4718880909323cc43147ff91721ffa423c8b9113d211645c8884900f235c40340a591ae0292419c8d711a920c646b88c0901f235c441480d91f62032405c8fb101519e64648678901b231c33c44a591261292242c88f09090b0e42482c2901721141614807908e0b0a0cfc833033d200e418819e817f203c05f40a5901602923ffc80d0149021e40380868fd71ffc04347e59006021a011c7eb004500063f2800098271e4c6094ceb8bf21c7a630c03918c12f2e1858bca9687191c5a14c47872a311a0fec43103f92f463a48bd0974f02545d34b29886e2ca2559c03715652a2e21b8a8a97bb1e4c5ee4c6989e631a260ec69f18392f4e2198bd2905b0c2c4164b9d86162e725c1c661170508e601d823881ff00e407f423b807608ea26dc4bb09b516fe25f85be8b7b12fc2de443d885a10f2027c037009d013601b804c88ab00f422a41038072040a080c0390201326e2648c9a99330fd46754bdf89922f7a601c4c71805018601f806089d7130c27544ef898613ba274c4c309d113b626184ec89cf130c27341198082046208ec0410239045e02081168237010408d4aaf859a2aba36cc4c90db10936021824c8bab131c2ea46d789921b5a36dc4c90db51b7626486dc8ba7131c2e945d7898e175a22ec43308b9116621984588dbf132436f445b8866116a606c2d1193105f60be8c0c979f131c5e74ad980822b625ebc3eb0f7610a2402c805010d204e0008bd7102533b635a878499d71d143c247dd8fba0002674c05304b5339e43188f311f921a643b886890c323ec4304b4f81662d3a5d1c2f9174520d62fe82188fb7044c19e4221800208843ed88eb106923e62d688f899cb09dc1b94ce38e8e0dca414c2f901311f7e0a680010fbe20a2670cae511bd337e02a814099bb16b42924cdb822a0cf266cc7170f0132ce65987810486327e38b833a8673327c04c830b0082010c19c4c9f93a6327a66bc7190e2a1a1266ac30b074e3342669c30b19a31d1c13d8372999f1a9431042138426084438f4ccd80b204e2665c16506e9332633087108b770bdc21545b98b7616e45864cc78d4a321e115862097c31ad437a4805919a20121bbc6cb17c2321a1b8c3770e2e0dc22b9c5730aea0dd2662c9d713c216cc4ea4cc386920d5449f48bd91f622f234cc6c90d321c32660c1090a4d32fe26484c50c752e2e19e833b02162e2a65eccb9067532ee121833a8ae315c42b7852499730fa41f38098996f010c022863a996b0c045a34cb38f061e0426487170d020cec12386d899630fec1fe8098995f016405c4cad8052096a655c4d30ded32a62fc8634994f015c6024ca581de149a651c5f9190d32861818428993f245c04c4c9d81de16b42934c9b8bf217ec36f4c998d060a1a64bc22d0c3532561118277055d324e13b8218992301741314c8f8b5e145a646c7890ed9322e03881e3031d21e646e887891c3238447188d2991303bc28d47f991ba1fe2643c6cb0c693216300871e9907190c22984651903145c608887c9137178c3f6c7ed113531fe353875c98fb14a429584f70ba931ee40d889791f6225c28d47378cd61cda63cc5a70a1e1444278856898ef0e4c4fb48919122121263ac66f177d31ce62a8c71953a102a62bcc5714c131be0948a95082131b6343876298d7169c2854c698b2615fa5a6c33f067a0b4c5a64c678e8e303a5a1c7a109a61cac5a188e098cb159c337805f08fd101e1a583bf080e318e54e8c5498c303d40788a9298bf03bc2d6852c98bb153c39945538aa62e3262dc72514c131663e68a9898af1c944d94c5581f20caa629c6650c393146229862c989f08fc5844bfb8a7e30ca561c5590f9e1cca40fc8e3103d2a3e622873914721cec5098a8f15862fec3968c4d9502297a412c6590e5d1fc63f88824952f0b941ab8a96989315643994c458e72311452f86651891312e1a889f690032004043484f909e04aa624c739188a1cc452f4c478a820d5c1728c3a988b1ce45404c4388a618a2620c72314bd2a0639189b2835b06b40b447f38fe603e454046578cae1cba54bc7a3152d30fe1628288987b091c19d4c3b8f4a073c54b4c398f861cc261bc6490c3530d63df8a98949f1f045274c3389a617a2618c113067d30be1c18c2e9117222c2424c2f838e102a616c10f0a5130ae327861a9853043c19e4c2786061c42612c13304b5308e11f833a911b112430f47e3890a1f8c4464c21859a083c14648239172208a545c7130bf62a2c3ae4c1f888e187254aca95103d30761d4827b056d2fb62fc864f17d92ad60ef8ab49837043c19f4c198a861caa60bc64f04b92e5e01c803b06592bde1c78af683fb07f43af84ad172d30561e5879508112ffe2c98bfe98271af42d986f50a2e233c608c8fb112d)) (q (ReplayFast.packedGroup 6 0x37544ee891713321c944ef8dcd0872110c22789d1040e13cc2c9873d15fe142c29785610a9225044ea84590c12276430a89db0f7e2a9230ac9d508a6275c2698643190611942d68cc510fa1eac5508d9f0ef918264cc872513be1cf448b85f90c9618e438f8231042236ac18a89b501960d1c07c857f162a0cb2103cdcd08862744224844f0872266439289df1baa27744e989171bb2340439d85fb0c1213c427a84ff13aa1164218875d0f561f043df8cc513ae276c29884d3190627643258d2f040e18e2304c9d31b9a112468085fb13321c944ef8dd91baa27745778dd513ba266439289df15fe274c6e684491a021cec6ec844f122e18542d38d450a161d741d885610a921e1c3d589cd1282275430489e1198a36ac56589b48c2b18544e984491a02266439289df0e76376439a85031a8a1d743e1822b076937364cc872513be37544ee8bff1bb2373433286189b9b2ffc4e987190bf637342874dd993a61a6c3558d009baf17e431c4dd58e4626626e9c71d0a1537466228aa4987714f461d4dcf889e2ffa6e6c5a31a01372e28786170ec52dde3308b769b93157c28646098e3e182430787310eb2143a6e3c37b06e60e8c0b24dc58792070e0e1840a9b430e146d04dc385ca1a3c2068dc18dee36fe41988709b7b0dfc4d84dbb8a922ae262ec7b518b9137626e84b8952b03645b5841100362a526dbc2cd1b6d33961888ce49b730c4c0aa83749b6f083c14342f3860a0bca6bfc7971afd36d6435886f10e22a8440f88330c5204ac23086f49b67068c08b4db19062216a5f9ccb906760cf41258bf29b5f043c5754dad850608626d5c30d061e10c2549c0f701e62a4a6d4c8470a31369e221861d1b4b1c642864da38ed22b3e56786ec9b430e4c4cc4d9f8d6a18a26cec5b30ed1153e2a7872e99e733cc1964b1f963e177a587c95b075a25ea268c6f70dde13642688b0e9b370f545d48ac918a936663db87309b2f32e421243d187a60f443f241938786102c0c9835e9b0b03d46c24d958d921d043be4d9384620cea6c4c5c71b1136461c2838b1335363e1ea876a9b1b24d45088b0c9b170fac19e4d898a9a17c210bc217055d361e2fe861e9b0b0f4c1954d83946a004c0048011118d36062d6876c9aff07542054d038e7a1cec4a480091a0535f635086ab1af728b40098009002200526bcc6a1135935de350898e9aeb1cec39e8d129ae703bc19e4d0392921cec39e8d029ae307342f44d6f870635b60e7840a9ad712ec26086f49ad310d421b871e9acf12ec25f85e69acb1f7441b4d63877a21ea6b0c7b10f8e296a6afc9b30f62266a0dfc6ad0ec5066e0df819b0249204e40981029aa3066c6a84197832a065c3b64d5d898212fc3b44d5b8b6e35426acc3d70d821daa5e0cbc10c3d355e35a86369aab0f1443d4d538d7a1da26a8c3d90ed9353e51887650ec21a5c353873d19f13536220864d0c31352e0a285ad0afd352635e887b159e1bba6a3c0470255351639d869b0ec5350e1e28c2e9a2327a46884cff801233fa698cd310a51346e3458d1a9a830f341e787e49a7f1aac34d8d129a7b0f145d44d13934a344a69dc67b0db134e619d833f035e34de06081189a6b07540e3896e9a6726f40098009002222aa698c1150baa1492697c5f90c96186a696c6350c720b5436d4d2b8762063a694c7691a4f2b1c28b4d2585961b62691c3c508122af443d4d2189aa133468c4d1f8bf2203c41986f70dea1a1c35a86190c6a10e468ec45108c921ee35e876a88ab1f9443d84549a371a4468c4d0180123402684c1ab036615fa67cc00919f134165188d091a0934662d885b71619341e0048d069a2f1f0c3d589f69a2b26943b287610d2e1a9c39e8d138026004400488929a23004c0088009113d343e564876a9a1b203c4104d0b89a22c32000c001107a09c2684c7610eca1cec39e86b10011341e0088013110534163b087650e761cf43588cf89a07004c00888c09a03004c00889ce99ff004c008888899fb16b43c04cfb83aa101a67cc013002222e267bc7c30f8227b267ac2691525049e0938855179933ce42e88470a3533c633d86da952b2a5409546518f7e19443974cef80ca13543ff4cd18352031c08e4c69874e01c41574bd38e2a142a5e5c2e10d122c32404c3a710112e9e3f488ac96cb1b442ff8684968713cc2e18a0e95ef0c2c111823f067e0cec08583f10132016417c825a95770384083810502722e7402c8098955f09dc671801294270c4c6688010941f1d242bf4a0b8e9205842e0857e940f281c55d8946940f14dc2a1894a940717ec38f49ff86160fd45b249fb86260c4424949e5896612bc28749b98e9224341ba499f80a602e24c1c313164d041618984f5020a056c066496587c602644a2c15106e124861888378923b050c09c854b0239243e38e850e921b058424948fb8e3a0c44479c4310a1d23b61a28af691d70e9c5e548e38a7a2d0a46ec08f174d00564968014919324a446448c79266231a460c909118122e649888b891572454455489f9236227a449c9131125223e492888e911324344444885926e2212441c90f1105220648f888091af1cf463448d5898a2f4a24cc921093110ce0228432919b010c557445d898a117222cc4c508b1116e262845a88ab12f421784548933247424c401380261262004c0090931) (ReplayFast.packedGroup 6 0x3b3c449830f1d960cf2611c30d18453b3e5fc80eb1d9b1c642874ecb89ea0304287420d8c32188438987190e3608341168d690a1e030419e4ec988a610e422784651b5621f419e8c1119113b1e26985e9116222cc55488630e9a1a1c347897b045634bc31089ab0872190c22984649d8b26a41a889ec8ac7158c719405780ae111c23e4ec380e2062a760c4cb008e11f2063c0c71d013afe74d833b04c6017465c4dfb93560d444f74c67848e18dc19d833f035e37ea4b2c30b07be0e8c19e833b048608fc75282f7060202644b281a918ce0a1a75ec72512a93aee1e686c50ed53ae6392893c9d6f015c75ac22d04c93ace25584ec9d6322cc53a4eaf93ee3a5c4fa4ead87aa2ea2755cac511fe2ea2754c9eb05ca262268bcea705ca345c4fa4ea793261eac4ca4ea58746076c2104ea39d461f343e18a589d4727c43df89f49b531c944e441218b6614d45d48e23120604846d44ea18b02388a74fc3d510f533de67b8a4c9d3b0b3c1434e9b807e010c1314e9987be108a74bc7ab0e613a565c7824c94c7298c49f4c4b989626ca749c35113e93a464f58351134d0cc607c83d506622b245d44e89861e3a22747c9bf068e269a744ccb91d113a2e4d2835113d13a1e7438e8b136d3a1e1a88e869d1b224c1a8889e9d133a2404c433187aa0cc2745c99b068e250a744c11106793a1e53189969d0b01741324e838f2e2ea2740c1a9023139fe073855f0a2139f606c804902552bee2a28afa9cf7170c3a187809ce70c342194e718116023431c863b1ce21f346fd4e6d8f3e1e9c52c40af84ba02bc1304cb7848e19647368e7b08e60cec1a0871b008218e463a845888e7196439a8cb715f2091c16b8e7d0c72011422c84730ace09841318b090dfe39ca73ecaf9048e19643198e7119fe1bfc1314cb7848e19646fe8637196e116438d8567161139ee32c82471cf617e431b4e7b848e0c3c19d833f035e002c73686590e6a2be465f80c905e619542398dd69cf3293473bc725135139d61cf839113e92fae1a8840a81930c3c19d82d70eee0cfc0648e7117d61b6a618c30f186139ce186830b082e10cc6fd822901160c22738c71b0bfe0cec3bb86da9cdf17e41168225086618e2736c6591c7133fe01f82470cb232fc6fe86390e261c6c300833f067635a40d782d700a60262239c47308b125ae4b58cfe93b7114c29885b313b5348e3ca8d229cd728c434d86ab19f130060d08c009cd328c4353869719f1399e39f87491b050b4e16782d3043139961c6835e9cc712640088013086a10cc44785c70a5a14942a881169cbb004c72e4e6189f6030c2bf4e5f802200240764e5d8022002424c83151ad1396e3278bfd0482305c130830100c139662c285b10bc5395e26985de9cab0c041788cb90132394e08583409ca3041c5994e4f821e39362a58aea9c9716142d885de857f0afc15e862a96cf1eb45b34e498c922df2723c5a90d4e1d8a0edc1e903b60262722c5f90d4a08ac30d4e438d2e1d7a5efc3eb084a108c66c8bde9c83007421e4ca38c92328a71fc5c70f721df271ec6cb0efa06cc3bf415382a615fa71dc05d08f938e62a487349c6f13c42a4850a9c6b07543cf84109c671ed43974e31836e10a2717c7cf03d610aa716c08d00c138ae3618b0c9c53152458b8c750e6a1edc32c845b1c41389e55e8d7e97970ba43468bca90ab215462a4e2598221472679c0f90a72114c6794e238eda2c742f14e2189e215246dd8aeb1bca06c42858e1f8ade175270ec0cf0255386e06887e09a1f18e431a82310d6a343c1944e1981ce144270bcae51b3938563d98a989c271edc3994e118b6a16bc58646698aba19a266cc1a3034e3362707c80f1bed11ee05a847a9c1b0f34705c3cf1619382660885168d831b0435c8b0c9c0f2b946464e05804a00bc1304e03805200cc1304c438c86310a700c4d30c8627626ffc1c9156137f632c863a9bf71ddc16b84009bf308c43174df78c86114c2354df5821e30b4295871d0ef20cf26f9c7ed0a2d37c635e86289bdf0cfc169840098871af46214ded9b3a2b1c28e4cd999b20cf26f5c6150a3937a63b187130c35379e26985e69bcb14a429281b10182045a6f1cae510f5378611882e511d9377e22184829bbb2bd42f34ddb8a5614a463e871d0366336a6cfc6ad1b3d37662078dbf0de537561e583289b9b11943148aa110f9367e1158d2e9b2f13c42844d0b88a6349a680c6590e6933162ff871e98f703a42868029027d304e2c9850a978b11145f24b4789b2342a58ac65d0c32129c388870705961b7a57fc5351afe2b5c4354ad18efa1dfc2d683bd0bce2bd42074acb8e7a164c3b046578aba195a4f0c3fb0db1276e31488c3108e145a4ecc7931789275e4ea8d971972076c5a3842293ab07a4180842a93a71cec3af49d1889e00bc310454f8f82153a103c2071baa27724e7c4f10e3d081e332820692ff31ec09249418e721c7a103c2070e61245e0e48124840f081c3c389990e4a277c3e187ab0f821efc4e689e113ae276c4a089170d5a1d546ec897f09e60b944e785090c3a14bc2ae85490bf227444ea89d909a6114c3218c12939f2b441034941819e086c017822b044a25fc5c889cf05ca03844a0835103aa2daa48bcad10c41192e5728ba883fb1a843af81fd0e26186230ac847118518266df8410840f))) (q (q (ReplayFast.packedGroup 6 0x396e4d5824708be244c08f8eed0c9e17e45fc8e5b1862116272dc64f1cde396c4494eed93563b861238dd69b2726bc32384d308be269448987930c461af43e5845b134e13c439089b11dc23bb443d8769077a16b46118eeb0a5a224c08a822d089e3bc43438d3f13b2164c39e857f17fe233c0758aa102c618ac1858d929de3113c30f8bc10bf6164c2d180089ddb1e4c4818901116e20cc2f485e713b216042d686871dd61d8c3898d750892187c1128ee5845a224a770c6bd122226744d18793074a0ec41d7820712b625ec7708903120222dc41888330bce29d431589d90dea0af434582e71a313b8627886bd134a244c488899d13461e4c43d87691ab2356c1de85ad0b62308c775852d11260454116844f02c6235c69f861f0e3617ec19d80090462090c24d862b1d562a8404d88cf161a1a2c4ec4dd78c9e375a76dc69b0ebd3abe38e83350a593a3e2d68da29bdf1c6c7554b4b9696090c1788eaf004e0972584c9191bde117c19886e1023e3a3c76b8b089d1f3a3c1a88def1db627ac3e58dfa9db7199476d4edf845a113c3104edb98723a4c61c87cb0e4a290a584c659048e2be431c863b0e3603247698b089daf011422c4eaf811a01845a54eab9972336c04c4e938e4a294a748c0af00c20982747c11f066237bc48c8e8e87e30c2c12183f106753a3e489845f0dc2269c22c87cb135619641238af90c7618e4064871b16113a1e07588929c5322dc6f34dff8b66379a6f7cc751d5e26843928cff1441275e3e183b113ad33fe3328c38989f0c0402982649233199471c4331901a31d41988ee0901b20341a38355138d20364d7834f132d0cc622f811f14c61764332880d132e244c48c8e291d1e1164370879312261d9c2fc8bf90c7234b431a823104821254340833109ea1c7c4f1c313040d24663328edf0f9638e4747480d823e298c3328c390e4a2032484c423084a0bc40ed480d9dca26c23e5c6430d7a276a37fc601048218da1ecc6650ab21cd2090cc590242298a137c6870c35048676d8a990f961efc3c38c590cd611cc63a8eed12123b147488c4b1d263abc29f873507ae0484282826f1d1a00bc0128ef104c909be2d9830f01c6030419e83bd1752240c45b8dff101904867768c5912120f5c76d847318962a643df8e930f0e31d475787cb1d8a14fc74885b30cd6048465b8dfb08a609bc12783d91d1a13d428b84530a7e16cc44e8c11158a203c45788ff1b3a1ad437f850f0b02178c0ea88998e4a266a37fc53f0872185c38584cb0bce048c23343d9845a0482137cc7518b23b6c7578eed1d222a64484847318961e1c3e58ec50a7e0f5c0908cb71bf6114c137830f045a3a32137c5b3067e0cec07783bd1d561472090ceed18b224241eb8c7508b23b6c54c866b04de04846fd43d7801e313a137c2470c761bfc12e41219db6316463a8eaf1dda3a442298edb18b211cc6258a990f7e3a4c3c38c751d5e1f2c762853f1dda3a441378e8d09ea0c3c4848e870cd60f64287844907ae1c7c30d87030d2a048413280110b16018405380ad0afa061c406c96106a2256a1ebc4f5061e1c4c2fd801107ae2c9c19e815d121a37ba1ebc0c70222175c2bf4121889213d418785b30d0e1a54305812100221c7c1de874907ae0cf21ecc30f0cd61efc74987870f963b1439a85b30b02140c30e8621199e1c4c2fd86870e061a8c090825d00220ef46db8575067a0dec1ebc0ef040e14746c8889907772aa43a6426f9db631642398c4b15321efc749878718ea3abc3e58ec50a7e3bb4748890908b23a1c335800519fe37ec7798ecf089e2fe43108ccf07761c4c38c871b0bf61a1c351850f001236dc76b85810ad615d41bc84bb099a1354090820707ae0f641e28d9113c624644c0874d161a23bc361826f10193bce3358a991c060974778c7030c4133fe1238cff04c13bbe27a850e9ddb19ac71c4eeb89f2044c2964edb95321efc76d4ee989aa179a76ac3a702aa06323f6c7ed0a393a2e19f81af0675242676a89089d0f3a2c4a44a639d0e298c4a14ee7979e14b2772c955068e2722771c3210c593b864dd834713413b7e4d58347138519e635b826f0cf137ae22980f91bd618a276ec04100860d02478c53f09a61e6c4784473957e11cc3d58edb9d72255276cc15513053b3e5fc844f1d9e17ec2d28595001111ce33284729daf3b5c4cd895b073223c276bc35112c20e7c4784e939d2626c276ac00b000600347464ed38082010c19f48f18392162c2f488f10e990d2e4e4834b13e90c2612e80af06113b1e12183fb06753abe4f38351134111ce3db876708e6266c3928eae8c2b185428d4e81808e37da738c25d004e098a239c7350a921edc3da8ec518ea0d444d087b3135a134c3d589b1134624444ce891303aa1cd42978e871d161e1c22c89a71d020fd46588da101363b1c2c0858b0b0e256c23984f501c6143c21c8ed31bf6091c7384ed389a6190c2298dcd08ca1adc35f88631c22370e4598de688e70ef448984731356190c6e1897b1da2224c627c30d189d3b4617c80531d9308a41324e818f560d444d887b71d0e3b241be8da107321d14185837512b60cf40aa8e809d931edc743835118ea26843d589b10f6626b43da8ec509a6269c39a81d50a5e1e1c76385810b16256c4898ed1089e36ac19d82471356190c7644ed19846) (ReplayFast.packedGroup 6 0x40e40288170205381e6bf8e0710d5388e2c581cf0b6614c47114e859d160cec10c82cf080139be35186951b05399e1de83bf0f021d141034c93862218041118c929aaf08c46ab4e5b82b20632724c7470cfa0dea507c159141d37ae38c86189b4b369430c4db5988a35de2c9875c962b1a8c58a4abb80162aea57bc00d15ed0586005816095f713c457d4d6b8c0635da690c6431b692d1e3c9887a89a335ac2684aff8b662bfa360c5391bd512fe25f8d208983130436044bb89762d1a588c3471621384625f8e10952700e45494a9586a22a522dcc4bf0b71346625f8d189c07002c7444d8d946e3632677c1cd19dd2abe1888aae969b3b4c5a64dbd8c9e39ba1ebc00d07ad33661fe8cd891f70c4c47d41618e92058265ec2f9197936be3338eb69b5b047c5314c378bf230da6bbc3111b5935362fc8d4c9a7b1e5c69e4d558f2a35521c2c3851b792d0e2c78b42941713e450548dd8116237268dc6a11c91343634d8d7c9a0f1ab46bb4b658e822d9267cc9871a0d33c65188cf8820b03840824c078e8e399a46ac04511a91176022845c88b7011422d44599472002422c485590aa04925a2c7bf16890b1e02a8c0704ca0b1c1264ce99a1a04a2638c27b06f1302e221850c967b1a7c3af4b098f361d324eec0f90a6a245a4dcc4d30c8611924bfcc71065105f60d5817c92cb022c02c811d02810eee34783ba917b114c29c897e88b328e4009801111090cc64d087cb134d0bae25384ea854b13c4520429f80de0014019802705460a7c1528375017212e40bd8164841b14bc29f853112a636bc520416182c20c4c0078005092e26e474e83788247114c44b40578716015c1ef89dc80af0df41ce842105ee2642014c6e10ece047c1988b0902460d441aa89f3126228c401489dd07be0c2c02b820d19b6308c19d833d12ca0fc452880990462044c45c822d189e212c31f8a1f05d6329c1d2873f06ea302c3b142eb89a61af445e405786622c240918355005227741a889f312621e4c2ec86e10ece290422c85b3167a117433383df00ae110c175822d044a33c2175c30100ba11f405a842108520e943e940299612048c1aa833112620d444f987930bb21b841758029148214d422c8667167a294422e86bd1aa6240c45b8057044a08b445c844319d2017423e84cb09ea2c7c2f385810392143c071897499d30d54116822511720d4467489f280af199c498811f08e2015c1eb8cf1917233a64988a3119722d2c1218e88994f1c9452e40578cce111c02b8eb30c412d2e653833b08df0c3c45c4459948224c450f84590f963b84528402985d62c24091835506620d444f987930bb21b843b3811f041a294401486bd1aa608c4121823f120220c4237884b143e190c315484b946224c433384711d123aac45c871b183d11c61808e8488df28c411688b9022618ac318864308a2287c2a38dda85d7048c5848355066224c41a889f30f2617643708767023e16b42d98a41041a00a411f82eb045a22e408984f91dd6149c2a3845a85d72c2419885d90f26048c1aa835113e616cc520811f0ece1b841068029048616b4518893105d63aac38d871d1d5e0cd4293845b08de11c430e42eb96120cc42ec879302460d541a889f30b66290408f87670dc20834014823f0462294435e85b70b5a28bc4978a0901360c045a582650c7e199c50f84d30c562a8445f88cf11fe276437a8d590fd6212c68d82ea917b1a1c4ec88bd119d2d2e498805d00a6116c77588b8805329441ac8a3112621b843b38029061a308c11285fd077a32e410c887b0602099c482825b10d2029c1ae837d07160e1c52e899105531ab415c4029986228c449888b9045a0a2c65c8341022a0cec04c871b169600a2145c30119d100a611682f107ce0b6412d80290c3e19f414586ad05521f4c2114b4b845a1b7436b82f10cf6096c014861e841b28c449882470bf208343278cf118622d2c31b88b91cde1b6c701867b0c4137be07588b89bdb0f7c185833a997b08a46744bb7917e23fc3b44b3d946224c4123865b041a290429a8b3d197201741808262967b0d0419d80ef0e3618e431b84510d6a37b2106c65b048e115c59e863906020bc46f7412396120cc44d783571336048c1064b3d848e196c65e8b3c841b26844d78bb7041933c66118225015e32e2653c667194d32f638d82470cb63afa5dbcbb71a7e13cc2c98a6b0a8e110c39e86670d0e32f45b08bf9044a224c187871e997b269c2d98667134a244c3c9871b0bf226ac22e86410d7a36746d18901099620c423e862b00ba08c465e420d92262c3c678866708862f9c5e38713041a164c6c9c5a31a25083610684150eb933c64d289130cce110c5f38bc70c421c4c2fe822d0ec610dc2c985a3002131e6333861897cf110c3338be6961f2edc4d745bb81d6038c4494123961226bc1ab899b0a820cc42ec8767023e117c6c981b70392048c4ad8cf11cb61a1c63c86e113621f4c347897b161e16ea63cc3b10b4e1d8c6ba844918f22f0407580e3044a224a72dc7cb134e244c22f862308b61af44d7864709a61e4c2ec89d91b46233c46985ad15ca218c775887b08da0ef421c8721184626c444980eb18f133c622f86e10ece26ac123864f0bf23bb45a58cf10c6d364e4d785411b26396a776c2471226193c2fc8dd717da2fe422c8c311125)) (q (ReplayFast.packedGroup 6 0x2a2a55ac09515692e0604a8b8091d7025447543e3812a0f8a04cc09501313646103837f1b2227d2642c74506223212724cbcf0a4d0e765c289f5073a2602717ce7512ee0e4c4b04c7798ee298236bc7611e121d7c36b859112d61a7c4ac4e29812a334c50980091ad1385e6de8c1687170e4c1c589f31bda081a6eac5f908921c7c3a3874919e128d63278a349a0f0eac4904d059c52214264ec125193a379a64ac5090062142a54fc5930b4633c251ac5f91b7a2fe47484a2b8bf235146964a29816202dc1314a258a8e29aa50ac73b0e7a33c24f4c4f7141d2756682859f0b2233c439d8b3c937b111c21849a586fa0dfc1c7820713221cfc0df49499a0e264c3528a58899327242d3895c898f25d42d38a5c893b178c24e85e6898725dc2d285951b05121e2d385930b4625aa13bc3c504ed0db6185833e85a70df41c9839106fe29744ba8921040d09de1bf840a812b02541698a350986131c13b8a290f821564243427784ee28ac1b684c512910db613b8a2b153e26f450a853501f20db2262c65915e50db64f4836d04ee28ac54f84c5099237f41188a15134a217e2d9885e84ef28541b689d504ed285626284c714490b6616c840e93d313142638a2505a628d43e18af914560db413b89e90cde28543e58c9493d30b4c61c8a34934b26f41b689e9074626926dfce1711bd35f63e0873294730ea43b14a259b7628921b6c2d3146a28e439c836c9ae31e8c1728381069a0efc2044d6d83aa2a5a6a4c4531371299e1c78a6699cb075c174841089b313646b84cbf869e315264acac314512eae3db8abe95df114c28b4a9f848e196465f420184020cb2518c73f0ec528b627a843485b336fc37a4277934a28b404a84c9098609dc32e87070f7e0b624c3c107067d24261df8d6e8aa70e446b6449184523bb2247c54b1571121e2cd85ec88e3011c573852f1ae604a21d1c3451ba909de13b82d314690b663928a3485a71c944d24277891e12446be420f838e101a04aca310e462692039cc9500e602541078cff13d1083e0068277041e0b4c4fb420f801a09dc39f83ab0dc20b641d18441041d0e8e39f83110c06273a16cc00d04ee1d9c39f83ab0dae1b844f58c7513d909de3e18908812b01cc64a83a3012a025e2fe8aee812b11c451585a70d7a1cfc1d586d7145226942478097012a124424387950ece10143b082771a66100c1e5834519ca261c172838f143909de3708225098a025c2638311000e08fc16c827704321c642a98a2513ab1f2c63a8a148aa7149460d85530e5a3a4216cc23f05b11b5e3e085a10ec111c6370840508e21a6c107447187561cfc220c5a90d561d8a107c82907561cfc188801302b20de4107827d05b10e8e039873f06220db42fe82250cca186c355869b1582004a169c3ab05a50db626484c714721eac3be42d38f562482039ca35105226c403983a313ea0b4c5d88a6113260b9418886e10bfa0894332871f0c36187425786b306da1e1c27e872e86db26c41d189f5044a35ac11f89c9068a08c41be836d077a2a7a1b6c2250bfa199430d867b092e0c4438f8e490f0a1dfc0a887b509e2174a169c99305ca1b843ca85fd044a199430d861d095e1acc6b58231047e23b44e440738bfa26c451a882913260c4437082250cca186c30e84af0d66338c6b583bd05a608fc4e4807313ea0b941c7834506d90f962ac872e86db2afc16c878704622a7a16cc2250cca0c22039ca3510522eac64a8a530dc200341d189090f0e1f3c3db8a4d14c211046a482db05b20f8c20c807307ca240441989d909a608943328471144101ce603836d00e616940c542d987460c440068ea5047a09f41b982d90e8e1b5a220ca3506221b84006863f0c862884112861d08e2110430d83e319c61aca484c3a313aa0f8c4844d4997560c4437082250cca187430d84af0d66338c1de8d4897571a1c577c22515dd0f961d18a350622003416d8e2f149a0f945d58ea487cb0ef41f28b4714c131a63ca8c68992b180412086590c722efe71c8bbf1dad31a61a28f0a97473a2c1f880989197134c37642ad874e0ab464a83a7001a09dc15688cb06222e8c0a8837106f22d3c60384b303152ed664e876c955f0b2c36d48cb874e09dc1568223056d1a4e24288cb0d250ab60068007176a0e9c03c82ad155d20a613b800d000e2ed41d38829155e0dc403c8151174700345d18c9492431cfc57e488d844e1abc4464829801a0ab46348b4f059224840d58828924309dc0068007176a0e9c0c589210b4a004a156c277001a001c5da83a7062201e4038801307c62ef430189210e8e06ac475840305a60b5c156868498d309dc0068007176a0e9c1888223192a31a403c80130c06248416981ab01313c4e3e58a5293db27b44f889e713ee1f2c4f74f11935a21ec4d54f0f887e16942844f0d81ae071c5b54f0b87962872784c75f09661d82783c189031a02a403f4f0587aa0ca2585c48d16153c0e2c985a31a653c061d986ad0e7a1d8a5dac3a702b21d244fd8bb49dff157453544a79a4e2ea223ac65d0c421c4439784a708ea13a277ec723138d3bee227890e9df30a0c4904ef782b2062a77ac723132d3bce18184209ddb01d415c43e187c20a041b949218e8e248275fc6950c353ade39289969d3b09d41574e898e9205641ba4ce38cfa338a660c4f91981) (ReplayFast.packedGroup 6 0x266a705c05501ca3f92490c1d9013105367dd852f1d3626bc5178a09125e29442af854b143e3f8422985b3029a03bc28e8ac511fe34f410388f312ea248465348f388a616cc28e8ac511fe30444578797039e3964774849d1b3a1db475d86c31c150536653854b1fc216cc7dd8a510abe287c229892f141228bc3cb852f029a3f8c0e785171a52304456286c30d8a22bc47f8e591dd21274705876c904f16cc4794701905e22ea0a6c5b30a5e0c7c08f816b0e02081c1e28d3d06fe24144818869108e0d7c28e8c8f017a06640a6882701fd3a6e74d8ee58e421c8c4d84e9b9f763a6c020810f020e042c09b855f0e4626ac19889ad0cc20bcc1328b7f1dc93a6e2af8e9b0b661c8c2a589a69fd31c8c4d34e9b8f2e3eec2978723122226744d189ab134219142a589a7175e114c4ed87011a4e145c36186c512b61db460881cf079e22bc24e8e591dd22c32380c0e71fce1c025d7c9a11332269c479c4531a4e34f2381c43511e51c062d38b9d0e7e0eac57e8baf0ec61f5c04c87030e023a6a7f3c05903c604e27f2c1391f1f07647c74f599dba3d641a04f8b8e7e3e2a7f1c56112e924861d589209fc315845204fdf8ec61d8435087d69f5f165c7d74fdd92e2114c4b34fdb9f861d827ecc6a71a253f5e3568d8692bf257c4cc4fd5872225627e9c2d70c793f46391899a99271c8c4d4416d82da0d7a04ac24707220e3c4af895906160db46498ed3012a041c65e88889f9f03944494fcd87663ca2774c1cd1dd13f2e0dd81cb0fc93f261d481be897b0f3c0e14455897a11527e2cfc50ec13f1e5218d3d13bd3f163b18fc38d521f5a5c2cb8513620e5c4bd4fc1972226641c0897a9f7f36846c889b09f7b1cfc3af4fbb848e152c2af8fb99dae375a557c6390c7617fc5574e578f26395a7dbc0df01ca231a7dac7bf0e6135be6b78abd1a7924862d3830b12421cfc3eb8bc90ec6175c73484f3141d113622680349c930c3c27c81131c9203327d9c5950b4a344a662c73b198931ee087854b1c9e31ec2194f5d8e363dcc7ae4fb1875e2cda7b4c37d166e1d7c3b0869b12fa3da41cd895c9f5f16a40044fad81621c2a714c4991c513eae26584649c0b091c7028dd71ce60cfa5f2c44f17c93ea61238e549f4f1d0c2e58784849311bc45c8249067508be227822f0c3d3e9612383409f4701640a04fa183da077404c46958d461a546784f9f8e86172c3be4f9d873e25d27cdc109027d3e661168f97844a22e25bdc22b16f53e562a58bb29f2704f40a1810d00b202627c8c3c705c210227c7c1e301312d9613d8b649f1b16547a44f8b87521d7a731c0091cc53e260f1813901ca037c45c465585e619527c3c931067e0d047b8846e977332f417c8bb9117138662d38e189f0b1c1c7c1c0b70e113e062cc8cf09eff1ab430f4f7d8e863d22676cced0de53cbe2af8f2e9ef73b4c6588b8a96ff08fc5bf4f7994063d227bbcaf508210146028814280b7016c7bac1e30285381602a824706820cfc7b38e05169e04e27b9c64f17f13dc602a8cdf027e2d3c017825a9edf1964337845a9edb1cec39e8f4880af24c41be805717be29725a5c46f0fb622e251ac24706760c3c6118b4b14693dae39c87af0ef918f631e88d50c6d37be0718dee92c31a7c678495f92c20e441bf895e97bf1ec439c8bde9ed3165c2d48d3292c327341c48960873f165c2d48cf087171a6c30f405792620e7c02b838b12ea090c0ed4f678e36091c31c8e711ce53d966f2850c9ec71d04501436386c6099c1574f618c9e17e45fc8f5d0e3d3d7e2d18f4c9ebb091c7398dd69eb7121c2614f59848602627abc7431e92187262fcc5f1bcd3d560c4818d034602a40fd4f5387560dd2787c4f10a8e3c3a739c30f1ce53d462a28f491b2d15362a685f49e9f00240088013111d3d360088009002623227a5c4310c393d2622784491e8f1264008801308613d162d186ab16d13d0e3d88b928a5714ac5204f418bfa1c7a79fc4490d5e188279ec5a30b261b246784f3b8b2a16946784f398ec23c242c98cf09c7f1b2c71f4b9f86162e7a0bfc7af0e72171c27885450b362bec2938c950ec217c4060817f01d93cde06080ec9e6b11142884f338e8a0c2c38f446f861a11ba798c7ad154926963a58391098e2692797c64d0bf22f1c73584f30b2629aa796c041008a14a25efcbdf16b53cae3ee88a50b7d3ca66228afc98671e9c6194f278bf208ac30e4f25877a0d02236c43908d9293e7928a4f14c13c963d587b514993c8e06383749e431e7452449418e721aac4a08011019615fa78fc2e51e3b07543d384109e370ecc59b4ddd83aa37742054dd98d6a376278cc71909fe187a78bc5110c221d7278ac67109753c2e2f4856d0b7d3bc618988c69ddb110c6f58efe9d9f16745d1c4f11449025604a8ba2996b025465a42ad812a0ab2414c0951051300604a8c009d5702547784e55812a39524ebc09513ad397e04a8e5e9cc702547314e5d812a3972701c0951c053a9604a8eaa9ceb02547674ddb812a376a0edc09503b507f604a81fc97e702545f942f3812a0bca004c0950011004604a8010942702545094abb812a2aea57bc09515ed004e04a80129973025465c4b4f812a2d3a658c09519612ef604a8bbc971702545c54339812a0ce25a6c095169931f604a8c7c860f02541834a8b812a)))) (q (q (q (ReplayFast.packedGroup 6 0x28842988efd10be32344bb80ef10d6039c5f8813c855b0d141e5856106fa0e4c717839d1b220ab452180ef10be14c463a8a209247021c04a8da88c7b38e431e8b168903021c58780871fa5100e7e98b0e810f2ba404343a39bb625b2043c095010e2b241d18797132e26bc4898a650796100c4ad81cf0902102c4d3886b10de13c454d8ae515c2248c4d08bc5088628945948c79158f164c69f492389e20f2c3cb853d0e56191c32289ad13561db468d85f9089216b46ba8ca50e3d100e0438095132e29944d78ac901ce2ecc70c89a70a66110c49143a386fa244c1d1895b12be0e5439f897b1f86164c2d18d130d3e09ec7c587d705f60ad415882230452125403e81050806284a1d1cb330b4e0e8c38a84f30fae1d8c7238ac69593021c04a854b132e269c56481cf175e12065328480975f2b24043854b012a14bc4cb89a7039e05ac2d983cb0f2e257c39f8ea11f852b26043895b012a021c4cb8a6501ce021c2a5855f012a14bc4cb89a7124716cc1e58ed70f2e40041d58999175e2b244d588758462375a240c3cb0f2e21d420543a38b4e039c57e87650e2a1cf439d89e51a25021e5748086873f270c15ec9c5137e1f2c4dd413b8ac2017c3378c65090210fc74a40878f2e2f3c1e58345010e04ec15e8723148214c450f8f1b12ea110c70c42bd810e0af45e7413b98f6021c5e7834507961e5c15e87231482217c0778f1b0e961e5c4ba84c701ce38647ed8bd31ebe0eac1038d3d120a2a44434840b06be06dc0a2813b030e015402c9008857b0d141e5879709e22ecc39189750aa63ffc4354087979e0d141e5874b0f2e14bc2a5855f124631ec3918a2f1fc2287c2d9885f01fa3bf47f184c701ce2ea44828903073e324c5488af110d2211c4c883ab08123cbc1d18517040e0af4043845306ba20ec135823a9dfb1e5c1a283cb1e3531ee3a5837d07220e3c1bf8723098e264463d8206979f025477e4921979e0dea31ec66b0fa90ab649982ad1f6e04fc09e80551242231c13a831302aa18f41bc50139ede1cd278dc5531d0721ac5728e829d2b13b404680b71d2a28a20ebc5fb0d36186a051c1d7081e028c2f44af585ca30cc57a840c873f08ac35683b320260e7c39d85fb1e362ddc3eb50139bd21d9433087d69d3b0bbc74e5011839e0e54205500f8e4a27d270fce370a1a110c22d8dbb0a5206c470f500d86261c7a805c5b30a62395a804c4b100fd40163009004a00f198c5e3500586222b8a801c1cf0732102a6b7c7971add3d7e28587610ec613cc7af50018b4e324a7ffca9b15ca2ed41954403811a100a7fcc5931e913f4e3928ee514b93ee6223862090bf217c1954b9789821daa564cf0515921db2551c31315452b1e34b8d128edf2b1c3b74923972e248a638c31302aa31c4008432f8f7e0cba7bac07518393d7e73487d69e5f075c171840e994b1c74652832a9dcf164c7af432f8cba07f201dc03900760cba649cfdf1a8a1c5439e8f490a1d31ee39f8fc4972f00e442f8b96936b0694201498f8e26343a32ac6ad1f1518f638a80cc84930f2c1e289b4829b13e477380cc812b05345738095189907e60fc8140812b02540a68ae6812b324c04a8249094f329c4d742499dca025674d863d029a129c1b6898f18f626bc5208975012a073c12485311e5e287a124ca410b66091c7c3810701de1e5c7ba886b115e178c2c086550676092438e8c948cab178c2c082471f0e042c1de840d05b6195402c812f01322e6c7e94655848e19541318a570cb6379c50f4f758b662b5a5b6c2470c9e2db263dc14d06da263c3cb8fe90b6614cc391895b039e31ec38e830f061a0c2c4498999192a0f147504c7b848e0cfc745833b020e31ec02a8059112602643008fd298f7091c19f81071f72196c5b6cdbd16d918f60a684a706da263c12380e70b4e2ccc5cd871d0c7a3a2c19d82d7013201647ba498f848e043c4c78c311f4a2d7c7b8843298d7017c5a6c4430cce11fa4dec9310cce11fc5bf89bc9667039c6354a7181d222e2253c36d029a3ffc253882708ba23ce02f866716fe120423f844716b236ac0838141016a2d32413c05f021e2d7c08784f1166631ea253c14d08b6263c80084a70b661e5c4d78911133a268c4d589a112b629c432284531a16073c4ed8e090d861b14457876d1dd20f3c7fc44a788b6129c3918a51143e081c1068826894f16cc22d879706161c8c5178a09125e294450f8975041a114c47980ef067a0ef425350019fd229021b6c0410086023c0488edd06da10027ffc14d1ffe40043eb80e70b4e38642858bd309e61d7434d8f48a003039c2d38e750a162f4c5cd871d09ea2ddc76982251ad13ffe0a686610fae039c2d38f1797a63c5a4c6cfeb135526164c2898c9ffb17ec3424ff781ce3fda6edc97112e61f2c4b3498f821e376a4c2c989130a1f2c4c74fdb81ce0ecc2d38ff717a63f6a7fdc9991a7a269a7fcc49d14e62c324afc38312bd3fde2d383b317a61d8a7e1c37d072a1d843b18fc312f53fd626585e8985b1c747398c2c9fe7301c5c0414d8ac205327f8c439137105360a689b3029a31027f7c22304b60bbc7f6c2f9013105362b0814c9be3190c6f84feb866226b27f2c38306fe256a7ddc7cb00293aee121825a829b0534649cc93149524867f38920991b2b946468e83148505360a68e9b96a2) (ReplayFast.packedGroup 6 0x1e546f1451f8b36156c44683110e7e17f450f89311a0608fc5208ed704323b8413e8a51156a1af432184531bc6233c28f4a398192254c3b38405010e156c6be859b111a0ef41e58c23138d25fe05b821b0ece101411f8e84911b339c55b88b88bdf3d7c07d8d6482db1cfc51c40b7819226bc05b89c714ca0f2c4a98767080a021c6be859b0ab62adc4d28ce7117208947128a570f2a17bc4c88fd70d5a1dbc5288ff7040e35544ba89051522214c434840b02da0c723b7c73f1f9117be0648d7d135e1d9c2028953010e166c2ad8ab719ce22e41128e2514ae1e544d280b7138e29941e58a6705ca21b46348a7d0d7a0c7452880cf17da2b24735438b9baa1cfc44640b78192254c3b38405010e35f42cd855b156e02dc5e9805f1172199c5bf40b78192254c4d78767080a021c6be859b0ab62adc50f8d0314823b5c4d28ce71dc211bc45c8a51047e08942fe84531c4a086452b82670c8602dc2f78207071635522f7c0c91afa1d9c2028953010e166c2ad8ab719ce22e41128e2514ae1e5450f8d0314823b5c7708a5108a6190c237823f0bfa086405b8de3119e1af4498873f15ee09f44c88ab505ca147e4bf86f506ca132c5a985ef01de16b43b7851e816f1af43ca823f03fe03244a9831f0ece1014043859b0ab624c4517892f077a0f141e68b8d16a6081c085812f025a09f412d8099016e026c2f78d410b5a20e411c8bb70c5d2f4e0748f34911b166c2ad8ab719ce22e45e989d31baa039c1da873b0e7a22346784dd58f8a2a92673c44f19cd35f606484a69a07393c087845b048e3e1a673c0e90a212e362ad8ce6962b375422d4939806610c2064c767080a032449c8ae6955f1c9452c46078a12181c38f498f8e2a1d1c3a4894d9e92142249dc0e90029014607480509273159404340c981923ae44aa8b8d0e6a34046be89470cd6253c4a6891920122542064c93d0ece10142ac85490aba25344a58ed70f2e3ae44aa80c914c624fc1e58efd1272169c332893b12a21efc55287131a06263c58a493b819224fc2ac894d0f2e15742a48ed72006253c7eb8dd71bc224ea064c55d0a923b5c2ac894d0ece30d41eb89512006253c32c8af9048e37f455780c91ce223025e9cac90b361f147348bd3150513ee27d90138b4a403e2ca8c70a0131f2c4a550038a9215744a587cb128d400612383429feb21ec5284d518012004c6b4483b8e7e168474484411a8a33c23f3cbcd1ab23d7c6a8883b0fce0d7c05e81009ebf3d7c7824fe3953606641954e239c4625ea7ebc64f1fc5388e31f86411fe925fe35e8c6d0ddd0a7e245829e868b0d144bf47898f12388a09dc22d0275342e29b8d0a9e1b0d4478646798d1619e24afc40512bd3d0e1138fd69da71ce47a14bdb895212ac3b2429f81160a7a01dc03b17b52bd63d38af492831a6c4a04e85861a3a12633ced318cd2e863278ba09eab0e9c7aa42ad891a0ab27b8c0031ee138163278e049e1b0e4478649d38f8a274a5e7c3ab179d3ffe3cf90029adf0f146b744bd8f2e12f2705c0031c153fbe0068fee9ee717e47b94ce58f4e3392107c383041d053e187814e8b530ecc2d44be387562f8a5f8c3a917e128962fc8a2488ab00f422a4bc986162f225e2c55f1789257e0b5895e98e30e9c6384f538e7e3d4a722c6491c893bb63318eec9e4f193c7934f018b2e3c02106c53d041933360f68ccc911b17f44464fbf880a3efa773c59b1dcd39be3508e6e9feb26ac7f1c5f916f53f8602c825a9fb734fc3b14fcf8082045404c41cb85d2072c2084fc38f2a299a7dbc6ad15162dea690c7c1157d307635e8d2092d71cec39e896a8daf0dfc60e87c106fa0e441c786d6901316844044b15891a2c527afc35d040a08ea7aac829031e062403a8155112531c66388747002107460e8804b18dd3cbe38787110d2e1b7a77bc02504b5053e088814f01992d2e6118b4a9d43167c3ae4e958aea059a4e9cd4f0b3e16446788e6913a538963e28e248b73133c2dc4e4780b2050a714c7c50cc21a84545861881bf037c7e74e258d422a2c5bb4de981860dea665c4970e8e332a6abc093050d339e76e8b8b00b207bc0a14cd595362b947828d570ed513ee0aa8f551daa033403c871509f631c2081c93d02060d5c4d74c87916e359a081cc87127900e601c8102990f00a409089ac98f71a94388470d9fea1c32633ce8b05e6096a632c6a10cc21c2a620c6650d5a321a475c22b11d527a62cb89e8983b1cfc1034ba18bf23d7463348eb8cca1ab46f441d78cca075a404c73f17410bfe32e86a50c361c4c47582ff1011304e07c885e97e31a7c13d82b097c7165c77b4bcf8e7e16a4414830b19aa3d4c0ac8e2897671e5c5cb4baf8bf6186a2d4c5a909031ac43b14087810e26cc574848093db371407e85b51c4a21aa491c0e916511cde32c8be28903021c620413b800e04ea1c5cce706b9021e04389a915d2021c163c723149504ee33282c6812b17ec1c54087810e266c8078087012a248c4f584810ac2131439b9013027627b2564c4f318252896327861c9247152c5738481810e2d42156c69f075209ec60e82b105f201f2043c087012a12042b084c50c7a11741568997079631ac3cb89a71752240c42385b3098a26ac4d0853115dd0ab624080870c7a248c1568725098a11742b08c6b148616cc1a283cb0f2e)) (q (ReplayFast.packedGroup 6 0x270c69a810307162bfc5f5878b10d621cc01b88b7073e2b543f989c0873f27f451d89bf147a3d3c2f185e9068a19c411b84be873b2634081838b073a23b458a854f0cca3b5c3b3839f0bf22fe468788aa873f23b42a7838b073e286c60980f91316263c115876f03ae121a476c54f1dae101451f89bf179e26245fa8ea91bae08c44764bcf988208ac3b7844903ae164c7a7439d8206153c57f838b134e26b44d4899703aa1fcc457839c931b040c1c586651dae2afc7708735186a1e1c4c68bcf109e0e3c5fa8a1b14923a0c6bf4a1b9f8621ac4398ae5116e2fdc0ea85b317ba379c50d4bf79bc6291a5fac405142e28ec51f8a3d1d52075426986430d7a0b625e7cc410a061dba4c6c98d13512e3633280cd0f820f925a2c38b134226a40ea8ffb163a0e724e1c797147627044e1896e8fcf040c4ad87e7072a0df45a2897a962b292460989c495ff26ec1c58a1718262862081c11f080a0d440818ec4938703e44c7c1c701ae2c424c2c67d06f125365728d810a4d19463df865d0ca2346c5fb85031e921cf4552489b935a28fc524837f0dad202638a873b0e7a25323c5cd35081621bc439881f116e04ac3c580d712da2b544b7478b934e2b544d4439f873e270236bce271a7918f626985b31bb9182606b863c8a9f1e5c3ca8a48873b269c6ff89a886db033405b811f0ece0ef41e283cb040e0e74332836d0a9e13c44c78e2108b617e48028bf907b32b8c189843286db1cfc1b683d9137626fc29c8609138207543cb85b30dae1efc6838aa51ed225742c08f0301ae178c0eb88bb0436214c18e46d79dae19943b3839f0bf22fe445546098e7e1f042cd86d710122a0c3c58655154a257434389c312fa27140e386430d7a1e5417286090ddd0f661b686650e7e047c18583d918460fc455f8735186a0cf44c28d35113614bc3c480ef018e0a3c1c780d7024a0dec40e828714fa075c10d831c931f13c42a4873f06162b8c2fc845b190e166c5fa49858f8215642cd8a830e5e1aac34d86051e2e2b0472f489b8f7e1f0439f830b196e0cf406383750752213e4c2898a8f1325b44ae896f196e376a1b6c997061630d461e898d06d918f6427831c87b32f3c185873f0b4e0eac7a9876306e6031c6718db706850e7608f835102060db669089a8819b033425342ff89e20bfc28f834b8e8e280a17fc54509e2365c58a87888243029c0c340cd816e1d9c20280cd14420f6452682ff040e18f41e2853f0f2e075408f8a431f8e16cc4828903152222dc6f38a5902420e146bf42ff8ece101431e8a21149a14fc2028a4305fe27241a5836c85ff293452185b31dae2884499811f080a3b841858b8d14a604844d8889b191a21ac6bf839d05fe38ba44dc4530b6614fc3cb81d5077a0cec19e823101de1474450889d18221fc441888af0252179c231862c8f1715646804789931e2fd2066c0b707b2033410383c5019a368408f8767080a2afc3ea863d024239dc6bf886b0e4a2b947fd40cd8ece101431e8405019a36b41c58e770e4a265c4d3836d8796304a066c6650f16047c3b38405157e1cd43ea863d177e14bc0908ee1019a226c392811f02421d9c202836d134e26842d987891c0e256c5c282ff84560bfa44dc1d515fe0c2c3c583bd079e0f3419e80ef0e4a269c488899d134226ac2d98453113614744508c11158a1fc445788ff025212746ce804b1c55033608f81210cca1cd429783d707e210141b6830b13520e4c6a087130e3217ec64d8d47077a0fcc1798099176a25bc73a8a691192055406683371d2228a4306870a976b071c06b8a390816086c5da4d4786160cf419d80c706ea0dec6db82a104561a945c18f3f0e1602c42744d4197f2232427a871f0e8e1d247a48f4d1a631a8c30c4d0389e23cb45758dbb1a62044c2b785771b2e32542188dab1e81321e2788f2d0616116c70f8aeb1b7634c4060856f0e92365c64a871f0bfa10c21c5c38b14320e2c29a8a1698d31d2438f4c438e923d22455c7371a5a22ac3a38c42955b08ac5564bf589e22fd45018f50988713d48064bb7880a36b25dac86f04ca207c6a34b8d949a28843b387d514b22be47894b7f90d6102a446c88d0a152cd6075818e95ff1e2c6ae8a27120607546434ab5987a291a01ec03d006e11aa538c3cd06a22a4c45e4a6981c603ac4644a3986a2071c06b8b35081525fe5728a9b176a2f32491cc1115dd226e6478583113522362848c9501c610c23f3c9a7132e26a41e580f915fd0e2e29f8539147502de3b384050192254c04380b714ae35f42cd838a8bdf17ec75f451f8b1e3e02080c0e114e102de05b821b0192254c3b38405010e156c49881010327110c3338b611246369a080c7950192254c4d78767080a021c2ad8a2f125e287c6be859b134a22342fe851f040e25fc1e289c714ca17bc7eb86ad14a23fdc6aa8d2312ea241448082e115222bc443488310816064c5e6835f1f96052440a8c43020117be06489af1afa26944a98767080a021c2ad859b111a17f428f897f138e299410383c503fe1e5437080b7125e28244c88a69043e0b944358d231536218457287e7179a35642f7451f8192254c4d78767080a021c2ad8d7d0b3622342fe89a50f2a1b8405b821b0ede0c444c882e51472147c4e38a6511da08c46b5821904fa1b6c55a8a510c9e1bfa55acc1510d6) (ReplayFast.packedGroup 6 0x136a2a9c0d7071e075422182e51e3e3c3443788730436207c45b8bfd0256179c22e8ec0819b00dc20280b700020f3425f8a4b0ece2e8c7ef8a410e7e033225fc4430b36155c25f8a6b09e639ac63c454f828a16b446b44db912a14d42d985e7093a136a28fc53515a9135622189310cce39d426a82251bde3bbc38144d588862c1c5b0850f0bfa37ba1e6c037079a26ba25fc5570e3217ec28f8a6a879b00dc7e9439d847e22e21b6c0f90a6a217a17fca5905a71c944d6429b9e3a2ce414d42c1992a142421f8f46819b0f6410340a58eae1d64776403798ea000605b8767080a033401b8a09125e28bc50f89af06a2000417f8207078a0dfc0528a4b03aa1e5c29f8d7f10d621b4437887310c22b9453e881f116e0d7c1ae8d5b0ed61db473e80bd0cee0b042d884bf0bd216041698203063a033c64942d38fbe1f842c4888a814b033400080a5006e166c2a282d3132220240df42d3806e033400089d314ae1e5405285450b3626bc17f820706fe0f1427880b706a23f0c172886b1a4625fc40482d314a10bfe3b38037080a02dc08f80cd014a000417f836d13221cfc7e28a9f0d3e3e2c3eb86e1135e1d2c263839104f6169c2d18a4b0f2e28bc49782fb05620ad410d822900fa28e4786809b079e0f34176436d806e02dc08f80cd014a000417f8a4b0f2e1cfc4d7874b0ece10141c78fdf0b262a7c2638e6b0bf61d7c3eb8b770cc2086c11682250c3228e445c85030a0e0f2c72489c685ff1cfc278859b0a8a2bec3b18c951cd6170450589e901d905364e98a56800302dc01b89af06a2287c4978a09019a10141be814d040e0f1417f8a4b03aa1e5c29f8d7f10d621bc4308ae5103e0d7c1ae8d5b0ed61db473e8677058216c405e836d132200041d98203147225d21b6c28f04d60ed40b587de817b034c05e812485ff053410383c5014a13c406680b7006e26bc1a8811f0b36151457d8c951012375452b879505fe26441d9897501da350c060894d10d50bfe01b80cd0b3602942a288091baa295c3ca814d040e0f14278837d016e26bc1a882e51f86348c4358a5112fe0b4e7b089c6829b03341be80b7006e26bc1a880a5143e24c43b3873f075625d40e380d705fe292c3cb853f06da35fc51c886f0436207c09280ef05a6295c33086a116ee188461b871b0bfa113c22d8d6915d614140a642d3806e287c05b80cd075625d40e389af01ae0d4417f8a4b0a7e0df41b68d7f10de207c095804b0f2e21cc45b8e5910d62b944978a090ece0b4c53a85b717650db601b82ff149626bc05b80cd075625d406b81c70752264439f80a509e20df41a88a1f0ece0ef41e589c706163d845718a0314a2116c2fe836d14ae1984350839d02263b7c45c439d86160d0c2968db712410db629f87971e3e0b9460e42ff816e00dc06683ab014a13c408f859b0a8a2bec64a80ed06260bfa155cad90a4d029601b8a1f145e282406680b714820294103836d135e0dfc1ec8a4b0556274c52b8795073a13544c8859b12ea1ab44ea8f011a8a06fc6788f49101201e42f584b887b30f1436b42ab806e26bc1b680a5040e03345208a1f145e282405b83d913221ab41d9897509aa1e1c3ca8a8b14ae166c541873b0e7a33c47a484df0c3e0aac25c44d581ae071c1bf83c50a7228e4617886b10de2184572881f06ba1dac73e812b024a0b04101804b15250f6605280cd080a0a3c1da85a1006e03341ce8a571baa3db4714439d814a081c01b89af06fe0db41e28ed7148202dc7e182e51a4621ac52887f31dc2271a052c037143e02dc52085390ece03343a584050e7e0db41ce8a4b03aa1e5c2d980a51fbe160454f84c70bc622ec54883d90aa626ba1ecc0b703aa16cc3cb85e3117620bc1de83cb138e0c2c6698375132205141ca817301ae26ba052c037073a292c3cb80b706da287c5208ed7145e2824066837d07520eac4d7899112ea3bf44e38ee114a23c6c29c87970b66029422980d703aa0f6418e821f043a29c2052c1d500960b8c26a80651dd2029445a43d98b663824426439d806e0db4066873f135e0f644e98a570f2a26942cd876f0ec6264473584f3073a18f47e1897510d623e4507439d806e03341ec89d314ae1cfc2cd87631cd613cc3b78991135e26943ca836d1482287c5178a09016e0ef41e589c7061620ec4ba8ceb073a29421ecc03706da033439f837d075625d41ec854f0c7b00dc4d780b7038e3b5c52080cd17d628e4435821b15ca1fcc71289c714ae3b847fa43d9806e033439f83d90a9f1e1c3ca8a8514ad0f6601b83cb138e26bc05b80cd075625d41d4899106fa0db439f8ed71482287c5178a091dc229441ce8a570d421f14541439d81ae071c29c82e51e1a104454a821d10e629c402584d700ca1ffa1b6c037016e0d444d742d394960d4420286e109a61f5c1698ddc806f246401b432fa00a0f6213bc5ad194900de1b680cd016e2e3401b8207186a00dc081838b1dae153c44d8b4506fe09dc57f832f0c7a0e721cfc4d31bb90e764e08c551536216443588ff1f8635544c58d9f148d0cbe1bf8a3b137e0cbc0ea8875068909de1bf854f0716199476b831f1dc21cd41978a1b109e310428188eb076634d43c482771ade2fdc435432f947628f46bf8abd1aa900de1c58ed70e7e26341ce87bf065e19445528d0706fa16042d185930fce))) (q (q (ReplayFast.packedGroup 6 0x1f8c451858c8423292c4d7838f1e3e21c4419886f103e1e9c0ea82e50b4e047c1088a410a6a0d2c54a831b05362dac13380cf0a1614445cd871d09ea113c45c823f044a086218dca410a6a086c10e831b024a04ac203866714d61c645b04407948228245178a1f1dae134c0258ee10de62a4c35f8a50869713542b4421189e22e8c7b08a1f14a207fe26986430ded05562d384610e721ebc5418155097e39ac34d8ed70b8639ec77089e11ed5055627885450b8e3b3c7b0845b1571006600c873902aa1eac0ff897d12f6169c6838b910eba081c1df87ab0e9619944a48b8907ca15244c58989040b07543d38c7283ff00640aa87ab0ece1d2c0b5820503fe132439c87ab0eba1a1c2308665138a2e241f282e50a5e15744e08f1d137607543d3887109a620cc490420586fa3ca20ffc01902aa1eac2d38d07040e1ce43d5875d1e8a1a6c72e81ff040a07543d58f450e721d7434d8e5d09e63bfc23083bf0d0e19945c4852f0a920d2c07c8c55080e269442e82db019e208c4238bff0252182c30b80471582097c1088315128216b428c434b942e28fc26982e50f4e376456842058cca0efc3d58b8907ca14bc2a48a3b01f2315442b885d1092211c1af854f0a3107fe3d58d790cca0b945c483e50a9226a467d89a682ab00644c88155071e26ba0aac155149607540b5874b098e271c39c8767135e0d2c2308a570f4e3c7c50d834510d603c407c80f510c2290423181ff046a0814528835d0bf23dcc51e820688c70b943d381d5141224bc2898ba3143e14fc57a839f152a15b479544618e723cc21a5c931077a0efc10383ab0ec639ac744831113f637bc6e7415582d61d2c26389c70e7210143d78afd1a0e2a0c353837d040e29041df8c5510ae21241af81451cd6170c46b401980323adc4e44019803201ce52389928033282c2538b85003205545c281d5023e01cc52180f918aa2c1442e87871cda211c3348a211dae328c529845314f501ce33289b1170a05ac2a484f107761cbc52c8e6d14360d1407782310a52149c3b987750ef201cc56d845b1746110c7ad850d0bf6280c0718b6104160c520aac11f077a0efc103879500e7199473a846102aa01cc18880970bfa29645608e6e82ab231c27a80e306260554593834b06f6355c08d44618cca39d4499816b0a9213c41dd888d14b23d6c0398ef11405006600c879f03aa102c4368aa910d62a6c39283290656315411880ef134e19942a484f10e5e0eec29485270eea26b456d868f08b61d342c08ba287771ecc5804019877e081c3a283bd0f3e19941dd8a8501f214d4392801908c626b478f868f05ca21ac438874d182220cc23044638a6a03e41df82070e8a0ef40ea87b30cd2399c3bf89a10b5a1ad436585191356228460886c10fe222bc09484630bcd006607c83c9078e23dc00c8a910b5a3c7c73387b31359118628c85ad0bb633b200cc5350f3e075447788f711ea304454887f1116e147471a81250252359c2f382e3003211845594a858e4a269a1ddc79f023e1524278872f1e5a1ecc44685810e4a26b478f83bb10d922365d184f10a1622346f28c8508b529c64f489c0948f1c944bd4a3d926237bc38188fb15bd286e5818a669417129c73c89e98f6a31224efc5ad0d6a1b024eac0ef01f2290415285451681054e2e7815287f7090c1fd834293a7274c7ea897a93a70e541c7895a938710e43dc49bf831a02a40c449a581f22c42248c829126233c4638849504523dd20bcc829122636e41b98e8906ea224c13a827b1a26054403a809905f2124425584af133e05e43dc498f89ee172c29348f98cca2cfa3dcc053045200d20aec76116d239a47cf84f70b961b3c2bf878106ce2e540ae83fe8d4f23e45b4454d8e4626b20d7cbbb0b8e3dac16b8d951c7e1a9c4c787b907fe15340d7845b0a5a1c7427b87e6931f1a9c2e38d951776144c1fc8e630b2213dc2bf83670ec11a9e3538ea0931b287c475812a930b07543d38bea91f32eec2e388f9034a3dac16b83fe929b1c8c52b48f99776171c6c48a891ed617cc37d88f892431bcc35a8ad091f312ac27547b9834a0ffa1cfc7a7073d15363dc84e10b8e1532476c72312e923ae0258049006d22ae3cf8f20913733a4234489587ea0cea43ac6b116d1217e5b786ab16f920ee6f3804b1075213e2d68ad6829b0534525483b974e16fa3ffc5a90fcd0b4634182d10db11f9e24c87e68df31be43ae47e7802235423efc06f05651e5e2e589e88f2b1ce43a289de8f170c2c80045638cde158a3c4c57916311b5e606877e8cef09ac1ae463d847a086226dc74713090f660c6818900f201c47f943cd9daa01e463841038e460002066c21f063902de4d58457134d00de194832b046e08d46304001879a00dc00080b70ece101425f84db13221ab44d78103134a0f6406685a3153e28542fd8b37178e197c3eb43d9806e0f34000844309b626444d789a5016e12fc0818a4b0f2e0ecc1d48975040e0f141ec8a391482086c5d185eb812a2a7a26dc037016e00041e684bf135e040c1c784db019a164c54f8e6b17cd136e01b8001079a136c5d18a9f0eb62f9a26dc037135e0e3c05b8001079a12fc0818a4b0f2e07542218a2f125e117c52085350b660f6410383ab12ea035c333855314ae1a84310821b1e1a0c7451c82e305ba21441e787eb116e) (ReplayFast.packedGroup 6 0x5fc52b81ff14961e9c0318a3904361ab45b48a9f1e3202545018233889e11ba031c019010a129c4d7817f14ae07fc52587a70ece3f344ba80d7038e1ce406a837d077a1dfc3c085ad0466290429a82390d3e1a0c5b485810bc622ec5488853105e104418e817705b6086c03182b2847300642538a9f0d5a2da2119c7390f021dfc49884f10b961744119869f0d061b4c33f80990e3e0be423782290fbd08ce54f887519e107fe39c86ad150505fe35482fb16d22a7c36486610e11021600c8767138e129c39c8fcd12ea071c0428a5701aa0ea44d7820701ae0efc0ff817f148107fe4d285350a72292c50f86671f6d05fe4e3873901aa0ea410383bf0ece3f344ba89af01ae0df40e3811f02fe292c3d38985147221bc439821b103e22dc3568f45041e2da46da8e5d0a06025206acb3d1e71021639c84050d520bec5b48f8b1506168c54f86990d921c2433684e915121dfa027c66d0456110c66740198032013c11c87b51a6a1ecc3d580d50ece32dc63a891913a609ac119807307161e1c172841110de21cc40f8863116e0a4c04281ff076e359c53a8a4314a628844d8868b14e6114c73e888b137221e421e42939cee293a135c7b30f560bfa11ccabf009d02161ca808484670c6c4b740858b160d2a027c0d5063e00644978a2f141226444ba8395038e08cc52084a704d61e1c3d787ad1496295c29a82e51e3e21ac437887110e62a8440f8833116e29cc53a89af01ae2a5478681250256086c10e80f3150e1f7434587f7106e101c22f866717fa154c0278a510a2a021435b82390c6109ae39c8a4112ea071c4c88395141228bc49789af01ae0a4c525853504d6295c17287a71e3e3c3454a886f10e221cc10e881f106622dc092812b14e629d40798a870ce21a2c79c8407151a199c67e855285271ce42cd8a830ec22a3473d8e6a84db3d246984233803225d40e38991072a035427884a70e7208cc3c387af0f5a292c52b8f1f05ca21bc439881f116e26bc06b8f0d04363d84107852f0a8e049450f845b18bd08ce00c80d5094e1ce42788975038e26441ca811f04d6295c17289af02fe035c52587a71e3e3c34437887110e6086c40f8833116e3d84528820f0a8e287c3218232841f13c42178a1f041e29aa135c7390ece0574546877f1e7a3742119c7a709a614fc5f08ad082df03e460887f30a3a16b473340d582de025c06a419b838e14bc2ac89a901ae03e44d281251cce213c40d414d9fba147206ac16f00321d9c4978a2f141226444e38975072a0354172814d14961e9c78f886f103e26bc06b8f0d13ba086c520819b0466287a0cdc3951e3e21bc40f89dd10e622dc43887a7038e14fc6198a750b0a066a119cba3041f110c2f5419b8f4e14fc6f382e5025604940cd883b009203c42df83c7114e22943f08877046609b435d8806829b0b940a687af0e72166c3b08a831cd62d0c1b38e7a835f089412e41718cce193c50f88bd14a105362cd87af138e1ce420282070d4e083c52040d592ea071c1ca89c7080a295c06a89af01ae19840a68a4101f214d44d289dd077a20745b38a7d14a20c7445e821b16f2287a0aece431e7105363d689310e7205742c98a9f1cd21b246ca87090ba20bca06aca570f5a071c4e38a09125e1ce43a58767080a292c0a689d51506166c0d78e69148213cc2e1857f028a03541038367135e2d9c3c180d714a21bec45e85ed0aae287a06ac1c7072a083c1df832b10ae2a6c415884910d60d6c205826b05261ea40b8890701aa386a0b7c019094e0a6c370816f0bb207543d3831b072e264c4e4839505ca3c7c4378873103e22dc4d880d71e1a277410d866514861524278842f14422e8c2218b0b0c4212cc359442f8a7e32721cbc3990b16291c1a5c68f1e3e2aac584431b8f4e25dc4ac83970d1e0b9478f8871106631d44b384d30dee1bcc31f86430d6a2efc654897082df0c6c0b789e9149905be538816f13d2262a0b7c68f0f3a0e640e382e5082221b4554874d10d62a6c63a89e91432280451389270cca38e451d838b01f20cac1e383c902dd0c6e4f4896e8537129c14d8e1514b10a6e2538e1505a508462a48a3a84031dfc4ef878082df071c1ca841110de207c436883f10d62a6c637812503a20124068816f10021f74100829c82ab1c4c7ab401982aa006404bc7ab157d006604b811f080a00640aa86651cea38e41eb888309ea0c3c7638f6309ea038c0a7800b01320a1c10885a50b2a33e204bc15500320d2c3438abf0cca025c70a87b518ea39d414d87130e861d047a4861885372e140b58405063610bc3478f1f0d161a445198a0d144221cc45b829a885f24b400a84f501c60c3c0a78ec71406026414382110b4a16546bd434b82aa006470a89e918ea101408f8abf0cca1e1c73a8bbf1c722e1477083d703fe24a453488c9063613d4187814f0e8a1d0c3a08ec701320a247a685a5042107fe1a58aaf05ca3c7c43888330e4a28840ff8a52876f10bc21689f9137228121a5c9a1135a26ac26982e51e3e190c6e0431b925229a446484f5061e053c5018ec701320a1c10885a50b2a3d32108c4f50a1e3d240ab89ff076e26fa0aac0191322129c4d7838f0b4e1ce43a58a09145e05ac2308a5702aa292c78f8873116e0844343868b0d220a6c50f84d50cce2caa14dc7a703aa14fc6f38c330ada)) (q (ReplayFast.packedGroup 6 0xe144d889a7135226844d688ab03aa134c08b80dd196e256c4d5858b0cca23c42298c330d0e22cc431822b1fe2188208bc913080a0ef4658840b05f221bc431822b157e19945d082651d0226aa06ece15135a27a44d48c751342134c0ea88ab080a045c0b8839f0b6a2afc5d080dd13560b8435f864305b105c608b8e15135a27a44d481d507820f0c06ec5bb02d631d44d0891313462444202811f04562afc3328ba115ce2c1c73a89ab11263a44321845301760c3c0a78243067a0264077809b05f220041328811008e037400f889a822f38544d689e9135231d44d084d303aa101408b416f8e2e1e1208bc5bb18ea2684489811f04562afc3328ba115ce2c1c73a89ab11263a44187814f04860cf404c80ef05f204941328821008e383a06ac38b023e1d1418583f5173e02144d889a9134226b4063895b1a6a27fc1ba858b05460a843328c3304ca22ec3f88470813b018c04e8207123226c47df817e813b027406780630032047c3a289971362045c4d380d512b605bc1de89e902e226a20b7c9a7132e018c0bc89a902de05c66318ffe82df162c4d385350f3e071c0318019078e06642ae89a11dae05c44d687b30cd61e041bb85ad1356178c229816f115d06661e3806300320eec4d6866502e226841158da682e30e642c585350f3e071c4ce891111e230cc343868d0d1222ec548822b1a5e104467289ab0dc61ba470886c081ab244c3a28829074e03541fc8bbd02360be40388171055e08a476c889282e30e9c13d836b1f6626fa08bc9b1023e045c0b8409d80c626c404e8199077a018c00c811f132e045c4d381ff13d226a20ffc0f903aa07fa08bc99707f20ef42a484f1162e31743bc89a90a4e03bc08b80c11c6e1434256900f12b62c0c7ff409d80c602740ccc2071b4224640bfc9e9132e26a44d383bf03aa1e7c639409d80c600641478745132e24444d1899d02e2269c06a895b038e0e640bc89a90f3e14d44ee858b1036207440f8c1110562aa443788b314ee05dc3a68fff082229cc04e83c717960bb20bcc9970f6a0f942ac8563104a18fc4d08201135503564898829074e36e406a817f02f21c0c7aa822900ea3a740c6836f18020aba0b8c4050a920eec4898c5d09e21d140b88e370a1a12b40bf8b0b0b56172c7d385751b763dbc0cc871b17f227ea0ccc71f06f618cc13a86d882ff244c41483a71b723ecc24a827b045201d41b882af1d3a05447f641718a920eec08f891318ba13c43a28de51ede03540fb817f01da32540188b0b02e2024c2e887851e4e1b620b8c0ed005613c464a8171022e02644c782f9133e12a42d5417f8e8a152418980c10186054c4c78375054609ec79f87e682e313c43a282ef04ea054c076811704523254015898f0b5612cc1594153862637a206ac829074e36e474340bd861e1f6a042c74506160fd45cf83a71e45018e00c8405023e24c40318787094e1d2c39c87af149607544d78085017a033c06b8975098e0ecc3b1817f09e6054c5648bff0ad2111406a846f0e3e05c403882f9137e055c45c8223042d05c60fd80990312031c1fd40d5948224c408f89c7023603e406a820706fe04ae1df8b0481ab20a40ac8983092502f603184a70f5e292c00c8085148214d44d781d50f5a295c3c38a09125e0a3c08f80bd138e05c406a820706fe2614435886d10de218453e881f063a04ac092801b01e60d74101822081ab0fd406a41718032018c3c384a70e721ebc52587ad14ae26bc0428a41017a271c1de81710eb21d5454f822b1e3208ca0b8c9af0f0e292c52080bd138e07540df87571496290429a8931023e3f5c1158a5102e22dec31081990bfa10e4221844f143e15a42498453159226e473088630b5a370a0b8ca41023e199c0b885690e3a3254237419984562dec79f85fb19e105c66b9817081ab1ce41d4830b105a334c1ba8a9f018e05b43c5817f0db22f4205ec53503aa1d2c504892f01f2269409283c707920efc40f820711661dbc2c084c7153e17a45398f14810b26bc39c874b010a035c1494085935e0214135820706fe0c7c28987af149607543d68a570f0e282449780d5130a21ac436886f10e6218453e881f116e0c7410d835f06ba080c107852f0a8e04ac09280bd143e01240cc881281ab26bc04284f10e72035454f87590eaa08ce1158eab08de280a089c22b012903563d687af135e0214135829b02d60ef4278873904721d5c08984970b9603547d382330a16151c7eb845b0db23bac04981628467125c0b58e6102c6024c7eb86d8822713c439c81130a1e08cc7bc4113877a08ac39c8fd717460ab42828f43012a187c678871b067a044c29088b90f0a00ac36c84b9011a13ba156c4f11b2e32542378f7885371ce43a5829392ea131c1d981be84d70ea41fa8cd3153e1dba042c7ad14ae1ebc525874b0f0e271c042820704d6035c4ba84c7076608e2135c3bf06fe261443988b710de207c4368a7d10d62a6c0ea8a09145e0c7410d8fd7041e29442978547131902163c3826b010a25d41c883a91472086c356876f1d560ab454f4085875213c408f83bd0ede168c2c98a9f0eaa284c13d8b6506e22b643c48527010a14b2135c7390b521e5c24842398e7206fa0ffc53510a905fe358896081ab172c46b40858a8e116a031c0190ece021425387391f9a03544d7897506fa) (ReplayFast.packedGroup 6 0x1de61cf8af312611b8e006800300160e7c00088850dc60c7c5db80188ee70e7c6cc89308de71edc1cf86f28ee30e7c498800d0006002c3b8889f000227a44424771873e2b0c498474d873e384c49846fb873e1d3449b80010df6246a3a6c39f1c2a24c237dc39f126219ac021803f16451ba61818cc882f705ec1b846e3922a1ba4371800d0006002c44283eb1db91ba636b86e90dc60034001800b0f862b0c58b8733119224942ae891f0e9a1bec496474d8f862a6237dc7cb15f224aa371c00d0006002c44f86e3073e0034001800b110a1ba449887ab0de72afc49846e992661c9448946e3873e000236bc39f12611b063928b0e8d77030c0d646a7874a1184212830107c51a8e6db833a8d331ce41f587b10f011a4e281850702851a361ef830b06e51a263e187328d071e9c7bb8c328ce72e2459680868cd30ecc566465b87661ffc34f8acc8c6708ac7bf4631844a2d7209acfa1026a2d5a304c55f18d517ae1d781be8b1b056478344bf874a084225cc58d097e253c52889ab097233fc74944bf8b1a12fa25cc9ef1bf612e22edc1511ea516fe1d28e988b57015475a41af847e06ba2cac4f10a96142a2c6c7231355158e3d68b688aa7197c5e3454f885610941f48cb48a2b0c3411f8fe11ef513ee083830f1fce3dea27cc075166913be22185a71cfd133e6a2844f17fe0022264c0e71a550f1e2848d87012a13cc1e344bf95d2294225cc00100322952259c7c70ebd12b60e486088933169421f8e7e8923017c32d826088eb17e461544718cce3ee20d6c5790359118e1168c4e821313e4084852885db162c3cd82ec82bb353c0ae873b153d1186215842303da0f8a217c35f06ba051c0a48cf4880f349c3b843d982b206341ec807513f50fe63308b7a87cb04b40608db28793064c3338c6b17f2089421943c78d560e621ddc72312f50ede1a8801887430b943d1872b11c21bda1cfc72312250e6624c80130012004421884350a110e5e56487e6871700645228b1714bd0c6e2ec87670aba279c19c854913d61f2c4f78ed70f26250c370891b0e5a1f542fc8d2d0d3602145be8cc5089e140c2828dab11f60c6c4e643858e3a322419f437787aa25fa1b3cd031c4104a602581d302510d9606b89dc86b316d40a3851d158a200a1a5c65f03f90ce619c8a9913e10ce644c8ea2863726dc6d68d9a85ff1d1c62142ed8d1e0e843a642d9823e11cc00c42cf89c61c3a156c5f917fa29ac5fc822514590a9e5cc8000854716cc28e42a1874a3ef214dc1490fc10a4e14c86f484df1adc314426b839e0e5420842399d9a187a119c28306e5085e1b282cf0509084639f8760840b15246cb41ff81d6038c44f41f781c6085a0ebc23f1fdd07463308c7a833700044c887c3130106662878f631efa1c7a0bfc1a3023105c6330826482ab1bd437b86730d2505360f78fa1010d037622986450c59036626784d7172d034e3a286d713fd031e3518710813b08ac0eb406381f204aa00cc019012e018a042c4fd1bd500660318019080a047c04e80d313d231d40428d9102e20f5c1c58725149a290c51081d5018e32dc4bb8a5301ae22f407789e9149a385452c87a7126608ac3328f3f02f2360c06a833d077a32c417c8bb481ab1c6c1878bf90925031e499811f0cca031c07180d4818f31d411586651e7e39d457380d502f23a44583830f029e00440aa8c2104861c7c2ca80990a1e0be4038860b0565021603180d31c2a31d44f48019080a047c1ac874506160fd41f88b9f067630f4077823112320e2c04280c703ee34d44ff837504f60a8415386d919321dfc2d681b10f0e0ce42e9848b09ce02e4238881b103e304455088b301b2178c06e858b14b2379c51040dd829a25b206ccab51476292450c864318a1034e04e840502e2034c1038d9101b203746d483bf0e4a296452682051485037606c80dd00c503664f4806281a705c404e806300321d140bf81990aba3b5c0cd8da901b2034a0cdc0630332156406ec0190f660bec335822b155a1a9472285fd0e2211d4058808d049a23e2069c0630aba156406e8e6d01a503762ac876712de03740cd8210833302740bf874502e2018c00c8767077607fc0cc84051c5e08ac3328da70e5e3b5c3c380dd01b2034c4ae89c9138a26ec06b88f1047209ba06cc665045605e479385f90c723d245608043089e27ea069c38b1a6a1014717823301ae03640698963121625a44b689731fba259c4b880f913da33cc0e88bd883ff018c1dd809d02fe1d140b88019023e033c0ff822b0cca3cfc11c81791cbe2fe4560831301d908e669a822b0cca17e422e8239046636a211cc443169a188423c805d1d6508ce3928a431442294c110c0f9117907fe03181998cca38ca0bfc745013a018c00c8405023e20a41d381ff0ab2066410b817f000608a403a8e9d041e0884004827b055e0be45de8945013108861d3822900ea3a74001844b0b4a1ee4487818f11ba026210bc3a7062613ea0e8c2e903a1083e2ca8e5a83ff027400c81ff00c5080e03a844f00690666075819883ff20a43a2822b0cca3cfc73a8179033207fc38e820189e61f9a0ffc50d1f1a142a0ccc0e302ff1c9446341798d3a2eba0b8c91900c5045e45b842e81bb1c9452740d5845639d421b8f4a813b018c00c811f013a27a463a8e1512320f5c1c580d5040e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397a04ec9cd0f0e0b1c18d80870e4600044ab81d514be284449a8c4b146e117c29f845b0e4a29843df8a5b09a6190c04e82e51e3e1a0c54a886f10e221cc4318833116e1bdc37a8de70d221a2c35f85ad0ada222c6dd8879148a10f4229809f1c2102760008a5f14c21efc52d8643058e134c4ab853f0f0e07545088a371d4e0274341841110e221cc41988b70dee379c251856d02a9027622f845b058e00044ab81d514be0ba41708a8f0d5a0274620866908723d244bc856b01ee29142a4836681ef035c32184d30a7e114c45e89b91b9a03dc43186b71d6236324e6c7230636000455f8a5e91eb0df41c88c771e5225e22d2c3d511e90c6e16389f70e4627cc043891915ce27ac19c855d0636279c3e5839e889703ac38a8c070b4a112c28749c586aa0d4c4a146238886157c31149c18f6e0fac21449ab85f20bbc04c49a9922a090c6128b56931f115c6f2498d937e18ec0c4498b820e2e7a4c4c0591ef5261e1878986856f09ec34e82b6858f0b1c4d449858cce307a4c1c1ed1c8d260618588948ee7144c76b88dc8327110c02f81930c120894116845d0ee613c4070850c858f1c94163497f8bfa10da4bec4431b4e2c1c28749738bf21c7a4b8c91b0a19200e3508802858f0b1c4d44927872a2a5a486c5470f110b1e49382c68b7f1cfc1d285bf07be303c21282f112190b0677382c092df110c3ff45ff8e7617fc363868492db246c656483b848e213c27a883a92d31a6c5f346778c921f1c18186970d8e1c22217c677085d259e21087590851258e38e891503da0f9c36b43c98abe0f224b0c23f1846242c1f38771171e245405380b1195d25763e38c7e92b318044ac40f19e0a2f3411d80f11ac92566186871e929f209c22d8e4e928b0eac56643ff8e7e2b32156c55f055906ee1e181bb08150b263bf877d0e123e140d986e305921bec1ff494187c60dd249cc3a508c124de3b884289267105c729858c801b2a8435e864108a637e4006493188420dd40a8858c8923091c248492d9c1624ae08580988c5f0c9431749278e4e249c0008cf7157d24a634d85fb200d249e5278abe8c7b00bc07642d38cca101439882d31d4509f6188827d0c7924961808cae92430c4418980148a9f153452b40038006153a353c0030d4d04d6001813488c3000c230414d80060532156c00305590f6600183d8923f000c7c7491b800624e21e4c0030791035600180d48327000c0c948f3800623ca381c0030e05245e0018bde9147000c451491580063e82489c0031f2520fe001883e921b000c600490b80063952483c00313ad23ee0018ea483b7000c0ed48f9800636aa3edc0030fb50bce00182f29193000c6b44889800624323fbc00313f51de600188fa8863000c2184437800610da249c00309251dce0018b58886b000c21a4489800612223b8c00319711d360018b4e8df7000c65846e380062ef236bc00317150c1e00183068cdb000c601463b80062e021f1c00307c5188e0018b288133000c04c458d800632d2217c38d085d1256120863a83f30eac2c640918f9a1cb4409408f8a8e1492044c0d7122d0116001849511123d6c07387028083000c202804311821d9c04384890926125402040438006122424984950086002c678404380861c9c00080191109010e2028e8c808317642ad8ee7073100fe33684e31c75003609180ef0f1a3c946f1400b8e46224a001c0910dae00340058003007e2304371889f0ee2232433788810112010c31181f9111d00fe36b8561001a000c0058771008222143a6803e80830034001800b0dae02443378881008602243b888c9011e011402087670f9631f44474091801a002c00180910dae1dc446480890ee6221402186fb11021f2c71c888e8df731d436b4091801a000c005877880871bec006800300161b5c0488045008619643fb86390cfe1b6c3b98779913e1de437188c08c471b5c02280410a922baa25cc6231a490b4631182d0855b0ab425c447588ea12e2248c491097123de3118d3a90bf217c25c432f865e12e2412c8250971194632884b891eb335425c48ef8c463cba37fc6ff0971238661e84b891bb3b8425c48cd9fae12e2455ca250971229e80284b88e6f1cdc25c43a38c460e8a09dc623027522965b684b891473ea425c489b95b612e2446cf5d0971220e51a84b890eb3d9c25c48559f4a12e2427cf61097120fe70284b8898b131425c483b9c2e12e241bca2b097120b63118f109057375c25c48219b7a12e240ecd0f0971204e69684b890232df425c4803986e12e232bc65709711ffe68d84b88fef37f425c47e39c7a12e23efcd0109711f6e5f984b88f67353425c47a99a5e12e23cfcd1f09711e765f684b88f2f2ff425c478b982e12e23c4cb630971092e12584b8848b091425c4241848212e222bc45709711b3636684b88dab1b5425c46d18da212e2363c6c70971180630084b8848f091c25c464f8c9e12e232cc6590971193632684b88ca7194c25c46f38c46233236cc6230db10936311824c8c7718ec25c46378c6e12e231cc639097118d631a84b88d971b2c25c46dd8c461b722ffc5ff097117e62fc84b888bb188c22e46df8c461b7a22dc62308b5192632484b8873f2be425c41f9873e24c4006800300161f2c379888481131bec496403f873e24c40478089007e01042b08b8703f1) (ReplayFast.packedGroup 6 0x8400f831c91d715643ae48a78b061f3a452c83f020e2292088c3e902220d02448c09b006d16762ce875c91171af4567887a90ef1cfc26448378ee207cc00148258292052c3e943c3870235b20e1c3c30385115e22b8570903f07840f980988eef0cfc552470b8e221ddc3854809815a0262402c74902b22632400c4f30b1e29aa3f5c33f1a8a110400847e9814e096a047c4f1011d1f9643c87b28fb309e434f82b08faf1e9c65547d58d6a18d2217c3490ea226da052c0a5085d1f4e0528a86806f029401b47d1814a383201cc0a500710f4605283d08f9f02945864485814a12123e4c0a510ed1f1605288908f8302943f447bf814a20123dec0a510011ed605287ea8f67029444547af814a1f9201dc0a500751d4e0528ab28ea323741238c311dad15f6123889a895b1cf439d8715005e00242d1850e867f0cfc25686670afa2682020cd110022004c00480408afb0cfc3d984ad867e1cec39e8f490e26186430e8bf90d561d4411280111012220469f855d0f5d0cfe39d873d1e921ce438a8713067e186430e8bf90d561d4c3508751044a004428784331a7e20dc3da84ac81db05ac076433f8e761cf47a487150e26193c330833f0c3e1aac3a880110026002428787b51a7e12b6076816b0af90cfe330864f0cca1cec39e8f490e2618cc116822504a60cfc25687b4867f1cec19f84ad8b462a7c3918d74867f086c31f873b0e7a3d24547873f0e2a1c5c28784ad0e4626644d68893127a1af43c680c1067e265c4068d8f19c23062256c0a50e761cf47a487150a1e033c404852f151e1cfc38b8a09135e081c4a988b9132215f4060838d067e20344e3831d07aa213454d865b11d6290425685448f6b1cec39e8f49151e1c54404850f0ab6152c0708fbb111d15f639d873d1e921c4c2be896b0d56186433288ec8afb1cec39e8f490e261c54243850f0afa186430e874f044a2afc3da457d8e761cf47a48715090e143c38986650f7a15f430f47bd844a1ed63918dee8f6719943338b548f5f1cf42bec7231cd515ee2bd857d0e3d1e263dd830308451cde35f82df0de91b060f080988d0719342fc8bc6811f115c0474673863619a61b38732814b02944d144d5822e13262ac8760885f0e342174359837a0d62048c7b7012107e624581f884db122c13643838aba13520ddc38303750d961a3836487eb079426441298a7e04a2069c3f501a5018e3a580628cc707b4492465b868e315208bc2c1022d0536046814c8caf198466346518abe2f4a043c7c7010d17de3a586c08bb317643e941f58bb207d20fdc5d903f515a62ec85688beb17643eb45f38bb21f62274c5d909d113b62ec84ec89cf176427345d58bb217522e9c5d90ba5175e2ec85d6858f17d416345f18be60b1a2f6c5f1058d17262f682c68b8f17dc16341ef83de0b1a0f9c1f3058d077e0ef82c683c3078416345c18b820b1a2c8c591058d163e2c782c683e307c416345458a8a0b1a2a8c551058d139627282c689c3138416345c58b920b1a2e1c5c5058d16862e182c68b3f171c16344df89be0b1a2ccc599058d16762cf82c68b37167416341e783ce0b1a2b3c5a1058d15963e882c68ab7156c16345598b360b1a2abc565058d128e3e282c688c31ebc16344598f9e0b1a1c5c7bd058d0d9e2ac82c683d707ac163431b8f820b1a174c7b5058d0b863e482c68583155c16340878f5a1f1404342ad8d362f1a0c9c6ab0f65055632682ac82570e943e3830308c1045e38a873b0e7a0b02031ce9718721cc43e08062814b1c9405240f78cde159c5978672814b1c8c51980a5058e348451740a594661c8c51785d9014a1f0c3d58086814b1c8c55f8a2e813f157c0c9409d8a6e2bba043c72500c70274391831b0002297c0438957189629840318657013e3b5c052865114b502964128c450dc219642fc88130d361d742818810813f0004289838a80c71c8c18d800114c2029404e8087058e255c625811712f2035c03184f1151e03dc0008a5f0a922a3c27887bf14b6027c32c85f9139e04ac4428c95089e1d54408412b8002255c1638a230a7e075452f830f062603144e582071c6e2dec1df858115ea2652031c00112ae075454785f9000229143c38a5f12ae04ac170804309ea018c38f41178e460c6c0008a6114be029404e808712ae312c16385a7022e38dc547815505c31efc04f86590bf2113c76b81f78c6a204c33d881082ab000452f8a610b4e38dc5478a450f7e1e1c4ab81d502aa010c27a850f0a1615743968ed703ee3de4031c00106260c3c1038063139507de24b85f91025055653085a71c6e2a3c530812b813e3b5c39b41178002298452f87bf14b61e1c0ea8c4b019e2a3c07580e3110a180407b871d09e6140432d8d1716d6086c62940f78002297c3df8a5b0f0e07544538959040e272c03183bf025629145f580ef0a921e2443788731446207c08b40a58e46021c18d800114be0df41c9838f06fe0e4463b80a511e9027639180870636000452f89cd013a0df41c9838f06fe0e4463b80a59d4e081c4bc873f128a169c2d4882903ee1a7c22c888501d60f6204ec7230636000452f809d1446029452d8b3118b50296391831b0002297c043809d1446273437087d5151e027e2ae80a51252027c3aa86ab1dfe13cc1cc409f9252110c331855d1dda369456685a30b26)) (q (ReplayFast.packedGroup 6 0x8b400a42518ab6050a11cc10701c22d5c48a8138825b005411c81071f3215841d1825103da1dc411c812d12c6041c00a8c2312e10e8e00a802700b209643b8873508de1b5a128c015028600bc11c810715ce3e5a11ccb57122a00c40a0856116ae2454018813916be0402018c01504a201643b8834080570e8c4bc4015802a00ac11c80310272104c11f841501c2105a20ac94f0f1504d633089ac802b00c411c802b0282156c00a84150057104c121802b02691056209823f047200ac20a84290ee2016466682650cc2145a20ac30304aa145c09c4413805608e400189370b1a104c729413582160cdc6048098802b00ac55382390056005449b8429047e1dc419b8135199a03a4070800a802b00ac11c8003002a0c0420986d6847302844d441358f1604d452f87cb143e017c01581ed0602302412d8337167504d601580151ef60fac604402b805604d4121823f082a08e420d87b70201106e0158135047e090c20a823908361164080441b805604d411f8243082a08e420d87c30201106e0158135047e090c20a8239083604043e68516883700ac3708ae70bb108e63c58015005604d412189150fb6117420a823f0472106c2558a448fb7043c7d188ec8957362c6fa8107082d106e11c802b026a090c20a8915047e005420d84ab020e1f6c07488808fb700ac3c5851308ba23ca255cd8b11ea050220dc2390f1604d411880150d2603bc6c58a8084731e2c09a8231083608e407784ab0d27114c29b861501b912ae09a8243047200ac20a8107083608fc3c580e90a2611744798880847304d412189150056050402f841b0a261e2c11c8ee4883700ac09a8243082a245411f80150836050466f805911da0384447441b805604d41218415047e041c087841781d2223a20ac915130624ac09e42398f8e0b840b8c7231fd504d6499825b006301643b880150dad00ae2af802b00621dc420b805904b6099411f83370e5a04046664031805600543c58c29006208c409a80ef021604dc2c682650e5a287c297858d04ca1cb452084530c2a1634132872d1482114c31f862c826b005419e403192660d0409b825a805700ac1708ee4805700540158301082e1b5a015c1710abe08e43938135002a10843b883eb00b2176412d823f066e04e419f802b01c22322015c0310056267c27384ab09522f020b8c239026a0c0c779877100b205c211cc4150836005411c826500b21b5a11cc015082a0cf43ed8661002a1054614841b0e4e04d43c58107021604dc098825b0c62090c2ad82390d26187c45189670e2617ec2ec86d90f09228e2b785d2847308e438147db8eae3b9200ac71b061e0c3400a87db04b609944d48335066610a4210814102721cb443a861f0eae17dc07488c690eb00c447c47db8b1a077400a810b027203a448582570e3623e430e4015802a09544854015861e0c3402a889300b21dc44d48429002a31640438fd2802b01643b889a908520c3c1868055112600543ed88850f6227047e947db861e017c186805511021e2c3ed894f111d1f6e35e8643061e0c3444989db08b20b847e9478b848e228c3c588a3114a016412c88750fb524ee49d87a10f26297a49dca570f1e296a49bc25b1352016449b48278cce25f211cc22d089e08e2250c4a1093e11921c2c1ef03be0262184c309047e114c1c2460980be209c304845d1149232e27a84348e530a3c1da464b8ab6055427585c88c4f0b8c16e87ae8a2f038449d449585c2132222ac55b0ab22ada196c0fb0a3104ae0238ee481430bc448a40478b6614cc3c7812b0bf2011c1a780f90a3222846088ac515e2237c47f832d0e563674118863f0d6a18da023c723008e0f5410383cb0f1e04ac313899b074a1cfc2d98513127a02842c087631fb61dbc34384f302c2055476b89a10c8e134c6d186b5064717e43278bf9092a124a0aac55f14d50286391893d008e0f5410383cb0f1e14cc095862713360e941ed83dd0b66193c05081550e560c8c28c8c11115e177c72b84cb1342017c2af8dde82ab055432389a0814316cc46f88e7182222dc28b80a11cae1152313c99b0e7e0e94259c9ad1af212ca0aac5f90c7e05545638bc68c4b08b44c240a18142178a095c12b069e03e42d985330f1e14644508c11158a2bc446f88ff065a1cac3128d9c83fb1f1c0fe412b808e0f541e58723040e144c22e893d133611b409587cb1359011e2d9878f0a26189c1a4834f008e11745d48d0b08db24f430489a0808f189c1a78349069a011a136c0e10b4e07940c481570fd5011e2d985330f1e1c843948ba9120624044228847116e20cc28c851701de11444d8893d133617e4327860917f22684325889309ea03844d0864f0bf2333402389ad1af219dc13687c7060613a438840478b66379c80584d3036e160409c850f008e11b2325c64f0f3a12543438d790d6a232a313c78f0c96237c2998ba9120a2bc419482310e5616cc48188470a2e1144313882a82ab24f40aa833f134224d432389ac92831f1c3bb49358d421d8a325c78f0c95028605085de925315940f88428906f0b84001883703c2163421149258e5a018a47dc2471bd9056e189894102b6026247ac05f144522361ef833a9077199c5b04309848e213c2be864f1076223474584f505960bcc4d58821061123b63b88cbb11f500860a68098803f) (ReplayFast.packedGroup 6 0x96c0598a1f0bfa20d404e80ff187d027608785131ef6016413088d5041a260412d88a50bfa20d42298c3f0e823d8c33e83090c3e227421c880f137101be09689f30002297c2378f7b00b2022c4c8823f11720404083898b1ca213d427d833d164e04fc09c8a1f12ea0ed44e983bd02ce15d4297855b036e02cc57a874304ca162c52e81990c0a1d8a028c6e1006204b44f9800114be001c02a80511ef61bec38e830b020201bc1218335013224b406f8139034233641da85f3034e235c7358eaa80df0d040858be5013a156a028c10f0a26014476b88dd021e144c01880511dae287c4c8806f041a134c09689f30f4e190c08784530136015400382e5125e28240808021071e00d4054806d027225d407781cf112e21ac45788cf081a179c53a8a730fae1cdc0ce868b0f9d01be0f7805501d20942028c12d13e6000452f816f021e144c248845d00aa157c222847b00a100c60a6814f1172015409689f300622e0c1148259026205340008a5f0202113c01a806f1ef6026438d8cd90c6617ca0a7c131029a04b44f9800114be0c3c083898b07f63dec5b8891f00b20be4054810109ea2c9c0b384970e860a34115826516360aca098c14d025a27cc0008a5f02620c3c0838f7b00b2038409c414d825a27cc0008a5f061a26240a641319172053c45c805503222ee41238a1f021e144c09689f303223b5c02a8031041a043c2298ed10c7e01540288101027203bc098889710f9064602a822904b2026408580e90271053e09689f30002297c0a7816f9ef61c745e2414f85f201bc7688caf08ee04043dc414d801e0c3411f8bb91ef500c6010814d03de077c391809904b208a412181d7000200c47ac86fb130e22120a6c14d029e0004018855b028100c6083810b0132075c12c8229006222e20a7c723004105362ad814c826314bc04581d705f2041c09888b900de1ee405c84391f55053604581d705f200840a1822b04ca1994391810081031c8c45c403185d22212010c02100620154116855b01d22f946738143006a13cc78c85990b3607bc004869d0101037e2ad80e9027d00c60a68107021600c44d6813501bd00c60a680ef0062000408785130c123b5c4d088dd0a6e114c30a8df0829b00c400087910042043c289811f107e11740a6846d08a63b946f88455117e224c47f8d6316a505360a68021135a04d40138893061e156c07084f5164e04f428582c503ce077c2c78166829b00840a34031804226cc018823f11260c3c0838f7b028f156c20d4031804226cc4c38893061a2d7c11285fd1d8e3dec44a883500b207bc018828901ff19f42ad8f6307e2187a010c10f0a260084077810702162ba44d786091dae268446e8693046203fc3308feb13660274449830d044a17f47638f7b112a145441a8059006206ba04ec10f0a260154074844f045a00d412d80ab01323dec165809d121d03fe08785131dae237406f8feb136603fc4498055180903fe1868225015e3dea06fc2f3004e16ac449409d91461bec0b78f7a8063042c0838059197a075c449402180422d4c1a08243013a00845a9803111260c3c19e4031839e043c01088550682090c118805501d204e409f852f0abe15844d089af0c8a1e9415d88b300620cf438d871701be3d640548035889e08b401a40df834e33643c28ee5089e08b43d688f70c3d00c60878a7310aa24444ce89b3029a16cc4ed8f59093a3ba436286c303221f3a010c3a3048608fc018809d02d6257c4e98b9f09560014010409d92b6037c70585bb0132224c27a814e80bf052c0a387ce80630e8c11f805f0df6037c0e7805901362e7c4cc824704620ef4488810f023e0c7c04e8893002e03a409c813f015214bc2af8561134226bc22987a500621a4c15d886f081a06940a3814901fe205c40a80dd0ff6189c461804d12f621144e18468834b0aec432835e813b0e8c11f805f0df6037c0e7816b00b2026c5cf899907fa043c1238333048608c41de8911002a047c18f80bb01c22c9c728813f028a059c4d0852f0ac215d42bc89af0f4a1a4c04e85b501fe205c3df81a5057722fc06e41a590de219420682bb06b502764d78e511342114c0708767034a02744598ab113621eb46e8409d958a02720d2c743092e26b436c8de70efa22cc2f988631fe22ffa02fc3a30666090c00a81a5004326cc00083a3048e08fc121889300be015407483f3004204e21d1c3a316be261c44941a581c22c9c0d58099082e100202fc10f136616cc00a8999080234f40d28d0b14fe017c59d44ab9fca26645cf8af707e6224c04c8417829a2aea1d1c05501d204e43a6822d04b5043e1d1854b0746043c60d894f048d043e20b83a3021e0ccc7b88c2c883701640f78140882f0e8c087894f10a910560db8de681bf256c06f8fe68827098412d830518ce1bf438286fb0e2e1dfa174c55705d21cca0d7c289016619f47b181af0c3d0fc628081428747269c3918ae914810bbe33085aa85a3050c1f8805901310b161878b9d175a026212cc2ef1d7504de168813684731ab411741af8a0213f40a141378f0a32643a08c20825f015476440318c8a29fa013c30d047e089441a81af058a0bcc17d810b06820fcc2f78288802b08e400a802704b22582013c015047200c40978137020e009c48d84350a1908e61d18239025a002c11280148747))) (q (q (ReplayFast.packedGroup 6 0xd403940af8cb22042036c0e301d6122201ac74b006a2afc4c8405786ce1cba029c59317dd00d64c8899303363a9a018c1e70ab6166c2f640198f8e23ba007c0af048603fc00c8031001e254c08383eb022200d402b80b300da014a059c38b016501b604588a30ba601b408c8d3710323b2c221856880db13cc6c5846f192a36bc2b44057803203fc057810707d626bc121809900ae069c21487b1194d015e07f810700a726bc34c8fd2806b090c278803501323f3c2e8852d0a4e151c22d4035935e00d448b8fd2806b26bc01a83af1fa500d61f58b4b00a6022c05e8a57135e015c11f824301a61ec41c58035077204b41858745193204dc36c84971b8d00d60298def00da00d2096c99114ba1a3c4ba83b911e22e7c50f85230a4226f2069c3eb017a2d2c65984290b96076c0b280d307721ce45ad822d089e39ac36c867f0c3d04463dd83eb0f12090c5eb81db01aa336404c80b5015a19840e8871104ca1a843068f330771041e018801901fe02bc4d7824300de1984088812d020e04c47e980870eee23bc2d184e8826319847e98087085202d4477412d8cc226bc11f83330ee2118c45c84f51fa6021c19f877714062a7a088c661088604443b8805d09c600fc241854708b9044611f8daf1172110c1218b4b08ba00fc70141078aca02ce40f84288153021c0ae406f94be003c018801901fe02bc4a98a570bee297405983af106e01bc21080a9169629043e58a1f067e1ab40df8be7153d02a607f83af106e00640838a4101521c6c11c40a9845223b4054810a820f006401887cb1b5e287a06ac71d09ea13c40bf833c8167090c2fb8a5d0dba295c52f8953020e01bc49d80b30762076c21040b3932226bc11f895312ea035c1cd80d501661c6427a84f311723e647358aec81ab25d40e4830b0e7e0e941ba84210d1a05140d08db71996338c00287631696160452081730e02147a059c6bd047e090c142833f0166108421181110d0e1d5406a863f0cce18443028a1f08b6142438f84d30ad23a3c7574111867e04b43b140b3867e08fc12180b3083a044406a875d025b3ff454f40d5867e39ac06a871f067a18340d1880904c9044619f86bd0c7e094c3338a1f08b61f2c2698a411696113c04a8a9f0eba1a1c3028da30e3e16b475740b3867e25d44a980290d7a26bc118896708521d5c059863f04a6199c50f853f0f9629045a5844f0c3e1c6c315833d118a03bc3f88088816702cc7cc830f0e3e0cf43078eca8167186c310871b089e110c19e8b4b0ad202ca083c24305c21564088881f077a0ccc3b88107067e1d7473584f30e3e1814306826482230b8408886c10851045611587e902170ebc15440af81fe0064018800f12a617dc52e810b068204b419d830f061a11bc098811512da02bc4b385a703ea1562098c46f061e1c741a0817f085210844b382e1076202bc05984450ad104b64a9810b06760c3c2378f99051504460f982e10851042e52e89af0ee2042c03780870cc21a84514871080df26bc1ef820707d6297c3b883bd14ba295c49d802900de24144298869022226441d78131071225d426381e900e2063c0968def028a088c1b14131875e0d741af8267028a04b44ba80d7063a086c35682b0825b0ebc2d381e91d8504461ef82070ee2026c1de8a5d125e28241c3835f028a04444ba84c7076207a40c589bf014e18c46f74111870e035c06680a482170fac3b883bd03e60b84083825b04c60cfc30988ea820f156452f80b100ba171c2f88a1f0a5e15142d68a41020e1ddc52b410788a61af420340b3992a3cdc285406f877a0fac43d8a5e8033003c4a9801900de287c01883030b1a0bc418084a7020e08fc12a824f04ae02cc70188b881670fa442580b3067e111c238862508ba11f43558e6b0e3213b42e1833d0b2206a42bf410780de287c2c680b31d1501be01880ff0606163418083e9135e01bc0888341022a06c40d18e8b1482295c22f871b1fa61a6452f87cb05c23e6408582eb09d61aac30f406f86060c042c6824f04ae01bc52b83e908be336c5208fd3020e297c3e582e103c204b417584eb0d561882096c33d0362042e2ac85f0820f362c0d8869881ff003c028c01912a500c60078953006200664f98019135d00c600780510062287a06fc033195902be237890f005e3bda028c2470c9a220c1f487710b1a3242018c00f08be091c441864f0ea21dc47cc80ae804f15ec2bf401980020d4400c8a5e801f003c52b803100a2009a059c71b0c4a11ba013c661004e04b44f9800114be261c7cc88b900aa104a028c661004e04b44f9800114be01bc7bd805101160164182833704ca3e247cc8101164e04e40b380b50af61834385406f8e362fe423740518cc204b44f9800114be3dec19e8059060a041c7cc82648063295c09689f30002297c18580b31ef60c14177400f825a27cc0008a5f00a2003c4c58f98801f0144007830f1f31003e0188991025a27cc028800114be3dec045805900de003c083833d1f120ef41da814712ea003c103838105ca000452f87a7039e10344368aa905da040452e84f5164e1ce474a8dca80df3e64028c03100a201ba059c46f025a27cc0008a5f13160e7444a406f825a27cc0008a5f08de3dec02c810f0a2601bc130898711aa22e4059855f137902ce09689f30002297c4c08f7b00b2) (ReplayFast.packedGroup 6 0x1c7a100c6e1035e07de2fc81f683ff19ec31a41f98a9213c47b241af835e2ba449e41af975606ba0f4c7ed1bcd076e229826f057e384457741af8e4e06ba0ebc2fd0069070634b8fd8835f0b644cd41ad8b4625720b8cf8b0069051e7c8814710d5059e1fb837282cb31d44d040a7981a0a14166863680df0ebc01a4019922e26cc03787c70606000c21183e70ee202d400c866b038101be48b89b30e4633fc037402b906e245c00a830b0b7e0f7c47d873f0f8e1f0c34680a7001e0cec0d68db70d3635142fd858102ca2f9c01581711366255c6b08a2306aa059a0b8c7c702e105961ef830b0e7e303c0538cdb017a15ec0b241ad8bd60bdc115810b096a0c2c1ef8c0f014e2fc42b98421034200440b241a5885a1f9421e419f91d61cec39e8041188906662a28ab882bb05742f441698b621da20aec56d0bcd045e3d2834d1b8903de2298c8e81b31f8c3658709060e0b2203fcf8309d101b606c86f680b7016c03683b11fa101b6018806d063206ba036c5a7024201b408b815d0b4e05340cf406d80da266c391805a80db01b402d807f01ed04e61738bd481ef1f1c2a6844303ae03ac2d38ba309de29bc6a287c71da63bd40838723127a357c01480f6820f0cfc32685f9102639cc100897281530894039407f80b6169c18f8ba3015101b602d8fd1087e126478787270b4e0574083807f172601b406ac1a5101a24f203fc48d027201fc24585a700da2b3425b80d508320fa40c7818b01c605a2036c7170e2a143c69c823f00d9035606a8c2300d9035628780d5031d04e639f807f0d1a0c2c1ef86a280ff1c9c0d2807e820f1264787815d14de06bc3e3819301ef1e1c39189a7135a357c32086bd1b7e1caa054c72300ff269c6af812b132d016e018807f01ee041c4f9805b12a60ec40548ed314be287c0ae893b0b4e04e41038ba31482366c0d341398e7e251450f85a7088639ac1c18bee820f00c40838c7513cd03de01880f680ff00c403f80f7935e03dc2ae89e7020f0ec40d640f78d12266a03fc03100b601fc00781a480ff31d44a389e7068e241c4dd405b8062016c2b0868901ee279a02dc0e70b4e00c44f98a1f07ea157c24c865100b601fa053c10707be0c2c49840818e763b6a018c08100620ec40cc80a7035a117c09c81a503831c8c00741a5901a330c4a941398762169c7ca83f503ca039c00a818919a2333409c805500fe12c40e0850f0e2a2b32053c3b103323b4c05381ad136626b44d78029127a00547ca809d932e04ac4d34031933602042d381a50062027470c856116a102764a18a63138a27cc239820513ee0f5c01481ff06ce1442018c5a70062038c27a850b013a250c4e289f308e60d9c01489f6813b038c2d384f50a16117c7ca84550ac227ac4f98349085e26dc3e584fb13ed00c6227889f0062250c53189c513e611cc4fb83d700520c6c58b403188be3e5476b89eb01ce076c57489f3069226dc47c833f089217f411288dd013a079c2ad803105a20e5c1d5894502a2136a04ec2250f9602744fb403180623a120edc23f136e0d2457489f2834b0ce45a84007800e25b2040c0810762266c5a8819d933606465738925157d02062d3845f02d61d2c0ce81a51da6020405381ad03223e54073826d067e11044d784cf13663f6c7f589a7008a13cc0958959132d06b62d381ac8323069404080a71da606742d3893b02ae0cfc5668687135e26cc7ed89ad09a6191c39588df11ca2a6c4198e010dda17e435a857d0c9e265c73a812b134e226c4e782310fee3c144cc41578a7e14f44a940ab8a1e064428840a78f8e06ba040c1a5033a0204053833f1599029e22f81af0f86169c3a781c11a8a133c78381d71e9213cc0ab8703014e3e541fa807f01fe334466640a78b4e117c0d787c30382133c7838d4503ae3d240ab870303f213cc30b86110e9e1f1c3c381db031e01fc05580a701fe1a1c769825f048225342698643040e1c8c52f89c707aa222a0edc5a708be06bc3e181c103ae133c30b861103d2107c030826483af169c2678d4517fe143c3f58013086907062d384af096e279428883f5032106be2d38120810306942d38081035b1f0c09041a98f860e7a040c0e301d602040d28ed3033a06a42d38207067e11046a285fd0622004c2798a0f1d1206cc4e785d6835303ac0738ed30e4602a452f81a91276295c19f85fd09a62b34343806f138e0f5444582410c9e226c2d286b5119e1bb20d4c63f08be02a452b86430482089474841a7801e271a0d2c99b0b4e04845a8892515cd067e2208d451a2106760cc833f15fa0c6c74d419b89ae1bda0ccc5a705c207ac24a88770e2a1cec39e8199002600441cc800906ce22e438187230b7506662d3876517b6279425b85f101c606b40c5419189e215a20bfc747062208ca050c0a10d4d03d60e083dd01e905ce1ea835f1a962c4a0b7c34f02cf0724471415d85c213520a7c4f10a8a142a0a6c2c11001051e5508a78828b1b0c3e740f581ea3f8c2db819e827f20e43d741378bfa0c4438f41318d0e184430587d50dd904b6043877682430cfc3b04111867e25ca083c68d0616076c166888c81ff0c347a04035877600d2069c5451b2d00c622a855b0ab2118426483b501ce2ccc01881e70e3a06b40a181211ef502ce2d685b30ab20b0425184e10b9101ce2fe883a806b)) (q (ReplayFast.packedGroup 6 0x39416b81430dc6074c0bd85950ba50a361468075066b08a419b42d783ce1d9c574891f05021c5c38d80070d0a079416b8d070d2e17d216bcee50301001e48f828105aa0b5c165817b000d060600089f282f706040bd400781ca0c4c003890e847b0cd411e43b985ce1f3a1dac4f10a8e302a1d9c48510790ebe0f38062875b01641298964875328843e58a42874f0ce4068438581ce018a101c0eb04050a5e14b806281b30cfc06c405b871e016a123c4430792038427a8dc880b70e6c02d80628287315c4d98191189901ce46e864f048e17e44278bf900e504f61c28143027a016449543a38d7617c21cec5311a9107ae0f58062826310e4472883311ce211468e8130842f085410b439785c223aa1c4c8cb1b9102de3d283570a82075405b43838ab2053a1b9c4f11219018e0318ba512e907f633081fc86cf17e43ef839f012207fc3d4406381ea19941ad806312ed0d8e3fb8374818f137c06343398dc20d8c62c833886c7385439380010cba3ed4530835b8e4a03d2021c013008509e630182790d090d3e33085ee851f1e6c06840438022002402188c0847b20141a74035847a00d2097c12f0069029e14780a6822b045401a405b851e016a018c28f0061042e085803486ab120401a43518fb200d2117c22f00690d3e1e68034856f0adc01a434d935600d21a3c4f90069085e147821686830f6401a433d87f200d20e8c1d10069080e1018034866f3a7401a4335a02600d2089c113006905e60bc80348667195c01a404f809e00d218dc76f00690c6632a803482db05b401a4309919a00d2182c5a900690bf65f8803485f70a3c7e042f99e8600d217bcf3f00690bce4148034853f0a7c01a4161851e0582177cc8b00690bb65c1803480e301c401a427384e600d2041c28f010509ee13d803484f309e401a42e9851e1aca16cc69f00690b4e34e803480eb01d401a42d1876600d2164c2f700690a1e1478286850b0a3c1424209841200d2159c2b300690ad615a803480f301e401a42c78d5e00d2162c6b100690ac6158803485730ae401a42bf851e0ee215dc6a900690abe3568034855b0ea401a4229845200d2154c2f900690a8e17d8034852f0eb401a428d874e00d2145c3bd11220f8a119c5510bd9052616b86d881a3153c16989f10e4e08cc16c8ae912a102fe0a480d1017e228428d428987a20d643d7427f858e17b425484ea847b0cfc7d842198c0608f413f821884eb024c0ee891284cf152c133426d84ea00d2133c4f11b2e2adc64a84308143028449c409f8cce027a132c2af0069098e08789b684af07a449e4255871a0a5c348882506c1094e0a080c1028508ae38c8bc50c4506fe78585e683672e644a981b3012e255a0d9cb9912a630d44a88153054e250c3e186890e620e7c33789470f9615244a5419b8bd600d2015c3a50055060e153894282a719cc5e1410785ce066a05bc37d11d2239c54888b708220b6c05b40d9837e00d2039c4f109ea232c76b882100e502de2c087590e1901ee3528034808f15643b1403f84c6036431f80f5135e26cc39089b1007e26b43238641134217e43418193016e18941568d3f020e05340238996807f0cfc350803f094623aa01fc0f5135e1a8419f89b30f2218fc1308405007e268432285f910060fe464b82251126232c4278997008e0f2c4d38255139e0c4c4cc8fc10b4a2dfa01fc6a1067e18fc221855317d237ac31085fd045608b4449803f1a26164c5ff8935174616ec73085d7076a024c0d9828702a500fe22186a10d060cfc2d184dd126a2e8c287818308ba00fc03d40d981ea26bc39089b10ece03643208645135a35e44d087ad1b6a2f9c12b8d1281b303d44d78721136218fc07a89af01b217e432389a10c4a1a0c22187971a7e2ffc11284f311260314129426384c203d44d7872b0f0e1e643d287a3136215643bb89ac84c303d44d78357127a03d44d7834d04b300844cb42578b46158a06cc739135a35e43d680d884ab03d44d78ee503aa073c49e8f9512b5094e39c897284a311ac7208464849f031418a42398ffe3fe43bb405788b2015a119ca5b00020ce2113c2270069088e0098009002210ca106c601086d08160f6896501c2260a100c22b006902c62748a29011a02c45c7824c83ef1e8425d86ec816f110c05b81f683f30f541ae41e981ea26bc2a0853b0a86269c4d081af0ab22e8a0e9c7450dc61e120d7cb0f01eb03d44d68727035e26cc0008c59133503d639381af136600044cd80f502cb116433440f58dc2059422f81af136603d449e81d30aaa3faa0e9c0f5098a24f207ac1af1366059422f8919066203d44cb81d3073d03d648c89a7035e26cc014879301f2366c07a820683a706bc4d98727000224640b2845f06623b5c4cd87df0e5a080427e872d0bf2113c048863511f21a0450140f581ea06bc4d9816508be0cc41cf40f5835e26cc3c981650e4e00044ce89111642074c43e888710c62b9407a87f1116604a448c89a706da367480583db0d72161c45341d3835e26cc3c981650a7e047c18f899d122208140fc87df0a92269c1b685b305460f740f48c11158a074c45788ff201636742c38583098107e6370816508be06bc4d98feb08b626e421c81f8840b1b840b2845f035e26cc10289191fd5081622887df0cb2080427e85050a0617e45fc82ff0ef2) (ReplayFast.packedGroup 6 0xf2c000864705ca078c46f88e915ca2a4460a840f06fa065c636806c818315ac39f899d1222000415981e30182268422d8645026a1af41728593028a1bd437784d7093e1a2c63687d106fa0bba0a2c00103c6233c4698ae515c200fc29e85371aa6269c2d68198826b000406089a10c8a1cfc4ce89110566078c4d681d90a7a164c01f893511be23a447383ab15ca2a4445b90110796265c09a823f028a08b40b040c1892e1cfc00081e305e626b46bc8b2503b213cc2c9815508862f1c5d18935127a2ffc38d85fd134e0df44e8812b04e2124c4448997077a03041bd8343059a0a1a179c0010e4e1014370864109e6164c0aa814d127a0fd462383ab042105862c984f3089e32543108bff0a5e35e407580e905e624f20a2c0010c8a15ac0f184931112058446b837d075616b417b80d103b230ec29e84bd039e127416e82e3028a1da217bc1e31aa505e610082f702f2344c20c8593063510667728000863307a439082e505e626c437783f707561cfc63642ff80021c9c202831906360fd42ac423f844a08fc6b585fd0c3a3d2417f84f301fd105e2788545079a149a209c3850b2907fe32c81ff015d017623f847900ba13b20cec19d113227d2206cc1101f216cc29a8518836313c41b9808f131e06c4203cac907e5050e35a85ad028510061fb876087ff14a41fec1b107e50fee35a83e6857f16b41f54149828605241f5416b82d61ca20fac16b03e9062e0b582be810705ac041407d82d601f20b1c16b02c5018e0c580628313062403142d185a2018a1fcc56700c501c6038806281d703ac03141e583ca018a1fbc5a700c50eae1d5806287630ec403140e381c6018a03cc07900c505660ac806287eb1d9c2fa43f38ece17521f8c7670db90fbe3b386de87db1d9c36d41438efa050a1f5c78102850fa63bf814287cf1e0c0a143e58b8a050a1c5c38b02850f86368814287bf173c0a143d98da6050a1e1c3ef02850ede1f681428727172c0a143918ba2050a1c7c6d502850e361f5814286ff1b3c0a143798d92050a1b8c6cb02850dbe3bd814286d71dd40a143678f5a050a1aac7b102850d363d58142868f1edc0a143458e86050a1a0c74102850cd63a2814284ab1a2c12a4187871a061a05bc0b703b103ce3c68de2801b14dc00640bf81e602fa08ac2c902290c162a083c285e7071c49342ef83c6287216bc33f05ad0b4e32c8366858f388c016429f867e3f6a147c007068909b60f18d4283430acc0d042638e922a8a123c0330959074615181d0831b1cec0c6423d86721a520cdc33f0335083e34b85fe84070ce414741e38f2200020d0c99b0692098a0c6c69b1ff906160ec80d082cf08ac123410f8ee6043a04bcae9012d032654e8a66812f02b475e80ad0192025c0a14105823e041411741518b42050a082c2c705a6010a081c2af0eb902b639180ac81cf1c8c05681b2816b14c461940ad80020edc0a140558b460d52003c0070206050a003c00700aa0e44031839306fe0e3c1be8795159a0b6416280430b2e081c179834101c603ac249400780aa0e44031837f071e0df4003808b00e2081c056827b05b20d3415a40ad8722018c00381e3071e01c402a837f040e2f8c39f8405015a01541c7837f0722018c103873f07263d6c07382ee800f0dfc003820680eb11840a1400780aa0e44031838f06fa001c16c83fe800f0e44031800700aa1cfc1c7837d080a01d40ac81510132059c056c143060a010203ac39100c6001c02a873f071e0bcc1c9837d06f218ec1368099020a3d6c1a3804480ab0e44031838f080a3644179839306fa0f6411e88c700ea112c05684c304f60154049808b02a22f241b881850dc626d202ac38f080a36441c98391015a130c13d806306fa0bcc1ec823d118e01d402a40ad871e0e4403184051b220bcc1c9837d07b208f44638075068e06340d08335015a02d402a82f307b208f4463844b00ea083c13d836f06d6360c14f8202866b0bcc1ec823d118e01d40c6834703420cd404c423d862608f21ecc0eb01c6231a1b4c9150a9604044894353841604041b442ef85a2001c0b382ef06a50f5e1df832886a7026437185da85670d4c130423b8de60aca09fc13f0475059e1368166879b167c0a141d3860615940e9403181ae00c4031407f80fe1c1a1e4c4f30ab6163c28543bb9d12018a0c7c18f00c5056e1f0815a87673cec03143a18b2604b21b4c20b1bde031431e435f9a1a39bc52c43378b2e018a174c30b18d10b5e47586ab0d3601da155c5c1055615fa146c5c11cc10a0608f872304ad09c61ab854103aa102c437872315c200fa132c35d06be09c40a583b28467163c40c41e78b8208ca0d1c6cd0e11053e1ea8cbe8237068c1f2814f0235076625185590eed074e0f8842a830f0d74732826900bd04ee16d8e3081cb1c5c3ae40778ab2156c1cc402d81ea26ba003c3130622001c38e802d117210c407385610a1900b618983110016001e00380e500ee169c487802d027501de03b84028277063c1b4818680ef1c742b08be480ab0d341148264800f247c146830b03a606bc02a800701ca08b403b81d905d211d409d8fd283b3074c0d783391fa501de03b844c83a7001c7d783ab0e2e1d8c072871d13ca0eac0038faf01ca00240ac818d005a2ffa0bdc4d30741001e48f8281000e125c0f181e703b2)))) (q (q (q (ReplayFast.packedGroup 6 0x50e2698de702861bb20c7c0e7127905b61a6836714ad005e1c581b1002e05b2031c3f9031e0e8c03141e1859207820f4c1f30ab60eb20f1c3450b1e13cc1198e6102c615fa0f0c1eb052e109a0e3c34107c20fa20aac0ef01f2105c520411b8a8a0f3420b811b0bd901de547807511d60b1416c81c700ee05440aa88d681f703ec11a87d282ab15642ad845502a9071e19a82ad099107060a9895483770f8434241af833a27ca08cc38d071600540f0881f04862d5c19d8c9f061e06c41e68118823b0f9408e4175871607ac1c68429060616341f283eb07ce1c5c1a084b911c105562f681df02c500661c68a8f00f206c40018019071e19b4211414b8b2207c40f3413587f20552082c73d1aed040e1b785f081cb0c0410740df805a039406f8ee481cb00b412b8537013e268206fc02d01be0764068878d0d7a1dac47f8ae1120220c4320803f067e266c314839708a634fc0a689a081bf00b4299878f0b662ea4685890311fe268445b8ae1013e00fc49e899b026a16042f181c907ed03661c581f100b2083c21483030b1a0bc41f283e70db20d041f54079871a0fa2035c4ff089e010e47c8f78804b1ef4348868b0f91005e1f2858c80170e4c2b4400981be002c004871702060024056802d008615343d180251332037c0f4803f11ce22dc4748a9104c21c5c2c0855907ee0754617826d0bc60ef415f400980f202b401680430a9a1e8c00580251332037c0f4803f11ca20cc47388b711d220bc5488911133a098406c81c7185e09b44af81cb037608241e0807508221ef44cb8a75058e1ff41878893002e01ac07285810b46164c2f4817500121bac373814b0ce207da072c0ad00f20094130802d008615343d1899903d200fc4748a9101b230bc1048997061e224c00b83c11222257c0e581bb0f8222b406f826d00ea071c47388b70fe21c7408f8c9501ca117c22287531c3a243a072c0f5134215a42698513037d036600580df016f0fdc16880d880f30094056830d132e08240f14043801602b4012899901be07a401f88e91522098408f81d90576010c1b3826d00f1010e06f800b057602b4012899903d200fc4748a9104c200b4202811f0382039416880b70b46164c13683790085002e05680251332037c0f4803f11d22a44130802d080a0bec082854d03b207543d2840b04120f144cb8367061e0c340e0800b02d606ba082c02505f602b44cc80df03d200fc4748a9104c200b43d18d7105ca3c7c4cb81710ab20c3c186800b01d63bea012c0df015a00b40518105004a15343d182e502e206be07583f71df505c605681e9007e23a45488261072a2b4a012c105015a0c2c4cb80a30622037c0f4803f11ce22dc4748a9104c200b438b81d903aa1e9401283bd07960d9c0b883eb07d209ac2d6837f06e20b6c2f1824d0b021be4738410581be02b4051871b035e164c08241af8636037e05681ae81470c4c1888892804b02b40f1831311260c7c5db81e9007e237c54d8c55134e23a45488025081607540e380eb0705009605681e30626224c18f8bb703d200fc46f8a9b18aa269c07a84050e2e1c6c1be8025089e028c069893507ea0842051c59307ee0e54082402586fa02b40f183131126005c18f8bb703d200fc46f8a9b18aa269c19580ef065208c447388b711d22a444ce87170e36105c0ea840f004a16042d1859307ee028c0048395006e0f8413d82d90d09009616d802d04220d9c2a682e50452096c06f8025121d078e18f8bb7015a0c44105802d03d2266401f88df11d22a6c5728a9118aa269c0f181d50f4a2424207840b05b60df47df838106a2121c06c41e3865603bc20b854503c609dc3b6424793d602b44d34209815a0efc4cc41fb8c6a19ec048416d871a0e2c21440c180020acc1fb8413054e01e40618d7f078a266439f80c081870df451882fa80f30fdc00082b30e4e1014168816d0ec626646ba83c500f20fdc1688763080a0004393816d03c60a9c0ea840f05b6082415a82b9011a024c139824703f6122403180c3031d05c61fb83ab0ec105b6156816d050e05c2174c9a702560962104c7630e7608220b8c73f00aa05c456582d900810b3e1ca90110812076417280d0859b0f2c00081e315b9023e22b808e850f0aec1fa428587aa061a138c18b01060f8c2728662847b1b8411e858f06bd08f6390823c847f07647724199879a066211ec58f04790836678820d1a65083e1e183b7013108361a48d128087010c68841b1871a0faa0d1c207070e00b20a2c0e117fd02ce05987c7151e0dc41f483c3060e0edc04c8145047105862a381b081672504138823f0ca61f1c3ad81a3016605820d1c2f5034502ce26581d9047e164c04785a30ca609c42c0806f074a0ce41438285041e2a7c7a78009044600443c780b30a6608343ea8b1e850f164c2d186770025023e1b983fd011d09c63e3834b047d070668a85a30b2635d40e0875e847f1f1c11cc1d9067e08e4350864910be1b1c03f419783ca10aa0b0c649184d05561d88764828b194c1674135805a1e3c4a089ad0c8200a4395406d80da2682060c3ab0ec501b606085f90e7e000403689ad03b2200c3ff803309e61fdc17489cf013901b606085f90ad61cfc4ce891100020acc279859305d2265c09a803f11ca20cc03641358bf214bc12b853719ce269c3fb89ce80db) (ReplayFast.packedGroup 6 0x34c1aa80e50ab607c4087c04305ad0396069810f0167100c1aa80b3010e0cfc00085f902ce193c5fc80a101ca3b5c42f8639010618d427382d50cc60f8410780991cba0f7c1f5411b810e100c19f85f90eba36d43af85a31cba0f840e382170d09043e06980010a9613c45f2840306aa02cc043833f02ce193c05080e510be139c0418663041e0a9c0e38e5c81a7100c059800101a615642ad819305c207c416b85c703ce014c1d682ea81a7100c39180d281e3193c059833f0bf2273c0578315044a03c2057c00101c2152c05740d38c9e0004059809d0a96034c34d8d3f0b26014c133861701e31bfc12080eb87da0b2c12e40d38002152c32785f908ea1e7430c891b04f602be6608275080d02462fc864f17f20e9419f80010f3a1d8c30c85930a0610c47a481f70626056a039c0010bf2152c278805717ca01ca043c30908050216043823880e700042fc854b065e07aa031c64f0002059c2fc86350c6e1bfc76b824506d1015e279826305e22f94249404382a2163c2f640338002043c013c167000300040ce802703520002013c001033a00cc013835b12a900ce32c83390bf21cc45df8735068e0b4c31a80910496125c33d81ff010a00cc0214027800206741268001033a009c32c85f9073e2efc0fd8734804f00043d480af006619640ce8057004e03d42fc839f074e1e7471c8bbf0e6a00a4465891b0c6a024424b86811ef20c4c39282071392366c52140278e4e080c3c9826080231aac34d87e680030004008840280370cfc1fb83b10ec5004619f80728017113c07580aa800317dc0008a09141a002c00d855900ea064c08d8ed70e46018a005c001141217dc0698a0c800317dc2fc8001004e297419f8127060e09cc062864f17f204c4008800b022239ac0a887f701e1031619f83b10485002e00080270bee29740958127060e09cc2fc864f17f204c408880111cd61fdc005831504823e64748400b8b26032c06288d700162062008c33f0c9e217c01a85f908ea1e741508f99014e0042098c5f90c9e2fe427988cb1cd61e72095c4430d061e5c73584f317fe0d4c0884127805a009e00085f91dca0cfc00d855902a601d40c984c911d6046c355869b1dae018c0568fd1097e0ec472e8151004e03c61f588d703560c2a031c33f00ea23ac2fc864f17f220ac69f824102a2009c24980cb11ad006e39180f100c61e8418482fb01aa268426986470e56239419f85f90c9e2fe400d82250f3e232c44982e50222357c05180c510be029c008813117fe34fa008c33f0bf236d40dd801081e31e5c34184431a7e13cc5ff8111005e082c051824e80c717dc03180d1014b0d9c11c406388861a0c4b7879706be13cc5ff8111005e082c490824e80970d5401a401b8c9e17e4179400188060cfc184812b138e24bc000818112a6006c2ac8193072e12540318a1f1cd60e9406a802d00620aac1038a4107aa03e429c865b134a049c42b81c500922124052401b8256100c0c080b314ae1e4c4a98001138e0c2419f85f901aa00b402d814f143e00c4327801b04363e6418e884d081a29044e785a513c5006e00080310a7e06040598a5709a6016c3c9892f067e17e432788ab08ea2fe421c8e6b0b26006c520840d01f20db46cd881b01120ef410383ab02fd006e27985f9139e1fdc10383d50b4a2074426887d08a20c74233801b043a012c09f81f902e609a44828af101e104fe432884910b223f46c2813e829f0c24016805b01aa254c4e384430d061e5c0b08e6b043629045ff840d019e213418e412b8806034e09580d302a6035477a819303b2053c06841938ab21a0c0a682c103260a0634d839881a7054c2ac833f0bf2273c06982ab00123d2434d83971fa1053e3c6828114fe191c39588df15363fa43f9814f07961c8c19f899913360e9424a42ab89e61514155412b85f6100c18780d506762e6477a878f02561c8c11285f90c9e2fe419f89a11126269c4e78313001226644cd85a50166237c06886470e550cee0b083359dea04ac7f4430f880622ac32785f90c36200c068879705f61c8c3c780d51342191c26981310e550c3633080d0833b067404bc09701e90c2e0658162860f254c05689f285f714bc53782f709e2263c1da42f78502055c4a342f589a6191c098408f811e2e8a179c47502621872178c749026d092e2fc86390c6a092c34083ec804f0d140a8858f09e6009a16cc365081a206a143c54b04f63e6c4494185830a26c20d7c001035d038e071828685a3374c43a8d96858f09644d383cb01bd0b162b881eb87fe14920bfc15906c504fe7828d59027d05f668c87cf0eda179c72583bd036e0ec42104135874a3be40be817e80c70b841d881eb026a090c43b8a1517b6018a15dc79317522c748054063896e018a15ac2d507d9004e2d18012854f0d141c983ea850f03ac45c427b81c203a444941498ade052213bc3bd1122083a0cbc2970592065a139c34706aa2972130ca5d06722962121c74b048509361a3839e8487131c3b04005800a03a448e42338cf222fc137403787a200da102c709020a0de468941f7802a08120f2ca8f06aa0c042c6820f03ed03960f2835507621094072819684533f440d7420980d2133425241f787220faa0f9c0ef1c9906c649f80ad132d02d63d3845b143e134c61980b50bca14bc1528cdd1481)) (q (ReplayFast.packedGroup 6 0xb142ca405b80020174068830d0f8e1a844a083030e2212a4058405580020cfc15780b700de0154164820102163aac158807d0de60452013c00100ba00b44ce8911132e268404e878f0a7a191404780270d7a134c02d808b013222bc4678e4b1c021bd439b86910d160b9c68c87cf037a379a04cc0010d7a1b8401686450f1e2a84572882d064218aa045c00109a61af4322853d0f1e1cac46f88e515ca03cc419816907ba0f6c70086f50d221a2c1dc405b800213c42a5805d08b60b140cd402780020cfc02e8d7901a20c343e38303035a02c4374400b80020354201805d0016009c04c892f1412254c50f89c70a7e035c0e4808b0d7a1e4c3e584d30c860a94057805b0166276437a87370d221a2c17382991a32341418e40b38002233c46d8aa115ca1fc4315876b064e0222057c00100ba287c3e58a410f26066c16482010b022a7c5fd82fd022622bc103850306ed022e000805d143e14fc19f845b01a2038c18687c70d42250418183a1035a0e940648711040e140c27483d501162c444d283f301de14aa04cc40301aa002c391802681270a4c700402780020cfc02e802d132e268449e8257013a1e3c322872b11be23945728833004e05bc0538e010b0226641d28c6c804f13c419f84b301a20c341d289410192140c013400b80020354201833f0e96017420283b101c61e4c0498a0912a600b450f89c7098e190c26980b70036002c02d80310d0e39ac4ec88cf11b62a6c5728853014e0c74103821f0fee0564069409380021e4c20183b101aa017417b86410e562394419872300020cfc4d083f718da3802019c54b04ce365c2fe827d1e9200cc04c409188a60942038c0010606017414b807b0666080415c844f056201c4379806104bd017663a805c80a7110c2af80531cd608ac11782f901650236000849702910176000809f00ba0232031c33f0ec2018c3af408d815e0b84040833f029a0b042ac8281072d0176057809100860d5419f805d12a600b40468a41034e14d406b81c901f20d944d2881b077a304415f8518811b110c19f84f117460ed454f809506a6280a02ecb99000202bc048804301960d5419f805d071a01e44b484b90db210a4046809303e90176000805d0a8202bc0488043019603443d0864101aa1cac47487f10e46110c4cb89dd12d2033c5ff8d93010d017605780cb00ba3fa2021c35507620104391804281c707f406840d385160dd2017c443067e13c45d183b50a8e164c2d182c5014a088c38f8095005e39ca065c443015e197c0644091888602bc33389690192034402e8091019600a45cc40cb800229bc32087930d7a1cac46f8ae50e4636744d340919482254c01681a705b2024202ec9690cce110c5d185470b26168c111805c81930cfc3e386a1035a186408280a4802f046400b40b382020e22057cc75080502a61a38abe814f3a7c00040a58e261c6c2fd87e681473b9400740878152110c04340918152038c1d98443104e143c27a8f98810f209c287822d1195021619f875f02421644735404380860482040c33f0d561672039c2e1074a0a8410880638b2234fa02bc2e1067e0fe41d88760808f0b8401a40458aca0c0c06381d3125216ac138404381023e72020c33f07623c2419f83b101021d8419b8d1280671d2427b8d0903ba04342e6815f0369009e4cb83771331000600084c50066100c00085f9008a156c0218001080601142ac855b19ce0104013802d010a11540c082e105ae052c76b80ea808b01140238041080639ac043833f0bf2193c0988475102204447cc8f490626029a023c041008a100c27981110002164c05187f7040e009c2fc80471dae00b40428a57138e021c059882b13e608c453287a7077e03241eb40458082271c022840300820604735801b004e00b40428a570f26287c504892f010e193c23a88111f323d240578671148202442d98531040e0f5475682bb120a240c2c48869116e3ba40c34045808a009c76b849700820604201802d010a20ac15a8062808b100c24b8041030201cc078404180660102008c33f0021010620180010bf20104022855b008701d416b804302a2015c0ef81e3075d028e0748efa808b034c0208403004e02942a680a31dae021c19f80010bf2193c5fc882b0c6a09041f088cb0222032c7a488110d56397410680448197010420185f90c9e2fe405180271dae20ac12088cb022218d406980a50a9a00042c987f7092629b40a280cb11ae0dac08d8fd10e461e844d082f5007d028e0008403011e17e40208047004e02942a584f117ca0cfc4e7851301a6021c0d0854d008a05ac05185a31cba1a6c053c3e10d0a17e4327879d014d028e6cb8d451e91023e1fb8412808b1d2c18880a306262204022889f00b6191c1728c3a808f13c42a585930726015c2098ab701ca235a020c0d30806023c0c980471dae00042ac855b19ce076422a85f90c9e03ac02084750f3a246c30c40eb8c9e125c24983230482089407540478002100c22a855b0ab2021c19f85f909e2273c2098267062205ac02380410b8215fc072c527021a058a020c6ab0d360102047c335080601cc000854b011e13c428980d3010e0cfc32781a101ca02141fa885f024e010434d80810eba05ac1fb41278b262b2c0b5841281cb1e3c4cd8997133226841bb853d11be00fa069c4030002) (ReplayFast.packedGroup 6 0x83c00e8df30bc10076000864308a608cc2d685af07ce1ad402d8001039a019417384d30c861fbc4228cef02ee0e7400e8317034a1a4414e8b490de10016000864309a6114c119806b0a62018408f86e100ba01bc03c88c311b2210424d80690d22139c044803d087601341e1820f0b1a01640f680b9000a020a01ec0010d220e74431820880770004370802b040e012c02e8a1f0c86114c1198531034e0d54062811f09a62824497803d0076017c45788bb11663044429882f1086218c6478df7073a10e400f8043034a0b9c03281cd09361a4414e81770436033c04a8bff19e100ee000853108a601841de820f013601bc42e88510076036c066406187a60182026c0010f6a1ebc3fa804d1bee21f4608808b0d6a1b941f3829d0b5a087419687e08117000422986430c5e048a044c00105be1afc3784079800201bc43388c30c86114c1198ee3030d01be000864308a608cc29884d3108a211c6fb839d191e007402681a50fea1fe434883d100c21ed416f82690d7e08dc40588cf0de101ae00084530a6216142c485dd0f6621e4640825080bf0004370802b040e012c02e8a1f0c86114c1198531034e0d54062811f09a62824497803d00be230c42886290d6a0f9c2d685e115de320c0e6889d003e010c707405f80021b8401582070096017450f84530a62069c1aa80c5067e047c2698a09125e21146fb839d003a010c0e682bf0bc1010e000804d0ff20f4403087af00760b7c13486bf046e201c42d403d8002114c2988a090b0a16242ee87b310f20944491887c806f004c00c800b006600c402080010dc200ac103804b00ba287c3218453046614c40d3800f06aa031408f84d3141224bc01b88af116622d460888631066323c6fb839d0e6e00740d28691027201ba01bc0010096190c22982330a620d5408f84d30dc2017401b88d90e6e00f402f83bd0786083c2c6805903da001403080430bbe384424d84e7010602e2030c0fd06b100f619f803c80bf000432184d311b21cdc119805f0d6a0f9c2d685df1bce16142c481bd0f9d017e000805b918618a2020c031002600640058040808716142c487ce808300041aa833f00ba116c52082a503ca152c726848f17ca04241c98f99117225fc73582130e3e1d746c3825b042a2a7c2838133031a0f64489403d82722dd426c40378002190c229823309a621144238df7073a323c00e81a50b1229d426c81bd009a1fd43fc87b507a20b7c13486bf0e6e08dc16188da80630004019805d0026287c2698643005a282449786e10016116c202895302ae006419f83550096010c018839b0392003c0d380d50056081c01e8a4109e2010442e886711b2214418e821f043a09dc12a83e90d6a1bc41738291006e0a6c1b0404183920cfc41188b7011203bc29685ad072617847358b72807b0884000402b86aa0cfc1d282a1042202347354019894e004e00980150026002c772803300ba0bdc02181b303920cfc1aa80790d6a0e341f585ad0096017400c802b06fa1c8c00086410f42267448889a11332134c6f388af116a218441987370dda1bd4348868b05ce0a5402f836080271c8c000800b1dca012c1aa80330c821e8402e89111342265c020853d09a600f408f80a11332016c00983c3041e163404d805903da001403589a708a6018443e88cf073a37dc39b801d00df01343fa87f90f6a03f4144406b867e13c414382250426096a009c00106aa02844cc805d1342134c29e8041009619043d08013134e114c119806110fa22bc467839d1bee00740358429036e29d40ae81a480d70cfc16d86f50d6a0fa2030c00108a63044550851b064a0372009c00106aa0cfc02e845b03ca0a9c2a584f107d239342148d3f17ca04cc48a875d050e0f64009405b8002265c0058ee506aa00cc02e89a1008200f405089990a7a012c32087a10e56237c5708a9b0cf2016c1de83c3041e0ca4195858d00b208c4077825b199a089413d405b8002239c45b884511be304402e89a109a614f41aa80410f42016c4d3839d1bee114c00e8c8f034a0004472883311ce22dc42284d30a7a19043d084a114ea04ec37b405b86aa0cfc0f283eb085216b420a403d800214f44cb833f0c821e8406a893d183205bc0e488e711ca160445b88330eba1a1c0a14033880600cc52b894100160d54350830d06061c241bc8a9e80671c8c06884031282002c1aa86a1061a0c0c37484a90409006e00086430f2621fc45888d111fa000435e816909a6380401e86f50e6e1a4434582e7168e1f3c68c81951bcd002e005801500160c7c0d380330016017417b8723000200ac3c7833f00ba116c4ce8911134224f44cc864500b61b8435e84d3066200a427880ff0e56237c47488e711ca2b8457287f1116e20cc4168d591ab6354c4ec86f5077a16b434382db017a14b400d889301de07241168eab025229d4037867902f9016e19f80d1061a35e43e389410192041403540558bfa089c30d40338146002a013c00104020ccc176807b069e113c03083ef1f59002e201800b004e000402e805b0d7a1c8c3c9892f1412287c4e386430f96134c02a8a41054a023c019820707aa029c445890512021a44345886910660a1417386f48067022c07081011f3200cc09a8a9e80670e942a5833f0ec635140198d97060201643088b8e811700042a5805d08b6))) (q (q (ReplayFast.packedGroup 6 0x240078013072a0acc3d28023013e0c344d086450a7a30ec39582db11d22a4480883cb0039003e39180051dca1534007800d0bee2524010830d06660cf402a8449014a09ec2c98595013a006a004c001000a0e1400982b3002e190400c8ee5067e023c1fb808700120df40038c6d134214f40bd400980121c8c011c2590009002639189a1001214f401f40098002239441988e91522237c60882b30c821e940a3899d122226844d380090a7a03da00bc54d1dca0014009808f07ee04b4174801a801b000c0ce400b8002134c048400980020b9432087a5022e339401284d0800b003c00b82b3001e025c2fb80010012002c00b800f000a070400680ad067e01d40318257007e0614475837d11d2239432082e50f461a1c69f8a91106610243778151006d00260058017001e1e94011800d00122e6400b800f000a02b40b882db05ca15346bc830d003b0d9c00d85a304090026011800d001e005c005800507ee006c2a68b9900020b9432087a5015a00242a081d5007e23a454883051e3e103c4cc837d077a0eec14f401b86ce1dda005c003000a002c011800d00ea0204157819e8017006c0078023001a0abc073818f004e00a40058201003900a6000800f002e1e9412b81cf007e239c45b8a750c8223a454888df15423044488899d000a2fec26985810636257c4cc81cb081610440e183c10f7e22a40ed81be803b110c00e4027801e0cfc0c78009055e005c002854d06ce1ddc6da820106663c647bc4023801e025c2fb401d8cce188200dc017003302dc772400d801a255200bc003001e025c028400f800608a2002c003030600140078019000606bc2a6878d002e0b940b84019800a034400180010306005c0d780ad000a095c01f88df15ca35544cc82ff1dc9003e0018001035e001406886410f1a1af40078183002e02b41ab82570e56237c4728ae51066355418c8998801f000c05b8ee5035d00160018183035e001400681d90a82005c056803f11ce22dc4748a9111be2b941ab81d50f1e1a8400786e1061a006400d82470b66147c2f385810996030c20882db0ed21ad4632401b8006060c0d78541015a00fc4748a9100321fc41ab800903aa1e3c19f831f0e4e144c01784f1018203fc38f826d02e20b3c4cc82dd05c60f3c0368f79014a18842d1822d0156224c06780bb0072049200cc003035e0d5c05680b702f209b44cc401780063f440d7400f8006060c002800d03b2000400181af03060014006801303620f2c05686a11b5a1e3c2a082cd013a0304808800e8027000c7e8400f8dc20c3419982a305da013c2278e2d004d003600189b1015a27d2005c003134202b44f3400580061c840d74003800602a40018ae900060594000800d00ba116c0018005001603d43928191075100361d38002801736ec27885491c7207ac162857705a2181a002c001000603d419c805d08b6001415e80d10d7a1e4c006800f00160e6c3e584d30c86252c4fe853f0052035c00d8a7d0166024c18e400f80020174001833908b6001406880f50e4a0ea419f83b10f861002006c00100ba000c19c845b000a034407a872507521f0c01a400b928e0b6450b400589e215241628de50a15000e001800f001a002c002800100ba004c37081f10716116c0cc855b01b207a40a08253023a09fa006c003001e0004001802d12a6005c06b89c701aa017450f800d0c861b840058a09125e001422d819902aa2904229853919e608dc11a8019117a06e40e287c10f7a22b42fb8a5d067e00ac1cb82071cd602fc119856b0fba1f142de821f0092019c21d851d1822008a00cc04b1fa5005e001800500ae129a006c003005a001452b81d91fa5002e001800f000a000c006800b0bee297437082e1010207c402e855b006215640f484eb0b8d002e0028003005a003400b8a57003a002a00bc0571fa5002e0058a56801b000c00780010006254c016805d143e00144e385f714ba0cfc0ec82e1010a295c1d286bd0c86081c1ea8559072e39ac1558a4108a6196c6d8862880071c8c002800d000617dc0f8838b136200562ad810e802707c41c5830d01a2004c6504003801a00142fb80150716005c0ba81190006006419f8bb1031500563918001132e00142fb89b1067e01744d080330c8203540e0800d002a0e2c22d8199072e269c69f845301f2054428d88a1113a2bc44188c550c5200de1de83fa80330e341c582c9023210a200ac00108b60664503401386060e2c10784e50dd21c3c11e8102801b0014009800d0bee005439180011362265c039899907aa037a005c00103ae01ec2b2830d03a2002c00a8201025e031c272825d00fa08ea006c013000a006401985f70e4600043c686410d7a01742898a07133a24444d089b1001a114c19f8073119e266411983971a521a1c37786ed020e0b7c2dc403381a2001411f400d800201742898a07134224f409180f9001a265a009c723002500760ec830d0089004e00289a700260074772803185c2052c16b401d934e0014772833f0a8a15641cb84f1192a142c69f828d01d9006600280471dc9004e02b8ee4801715940e884e5061a065c0f0877100e100160098019001600b401986e10056012c0d18031006e010400086e10056081c025805d143e190c22982330a62069c0078355018a134c504892f007601ac002809b039a) (ReplayFast.packedGroup 4 0x4422a8ce70e060cfc00982b3044a086409e83f119ae09e414182e504920bba003c0050002000c006800913e6001c0e7800f002e0b943d385f714ba0cfc50481a7013e299450f826b0c86134c437887110e6218c41988b70dea1f5c05a86b70d0e1a442c085850ec61ecc0b58879003214c40054019800a003452082a5026e099a003c00d0012069c00180050002003c00680090bee131c1c28087143e190c52e808f1482114c29889f3002e0b943d3802d000e28244978a65003221ac436886f10e230445508a7d10c620cc647826f073a1f5c316851b003e1a4407d4019800600141c2800d13e60b9419f800714ce10441df81b7040e0eac3b1818902b239aa00bc003000a0004007800d001217dc52e8053143e134c32189f3016e073c3d3802d000e28240d38a65028e005c10383bf12120a3c435887110e608d44308833116e0d7405a858904ca1adc33a86ec802f080415780b7001a0c6c1568a9f0b463aac15b82fd055201f2007c003001a17dc0048a5d035e295c0b6801b0d422a7c2d185fb06f2154c186807e801300040028009001e190400982b3002e0b941ca8c3b0e46059c4d040178e4600140008ee50012004c0e782b3001e1e84011809f134214f4471803f0b0223a418d8a9112122662007c723000a00042a68ee50d42)) (q (ReplayFast.packedGroup 2 0x3a41c282b30ab6008c4498225078e1124280800f079603cc43582cf0015003e00280070ab2076403a82d7002a05440f7864a80170004002809f08b60084003855903b20c6c03b8249058e20b44828af103e60caa004cee50002001400385590792156c2888f491a8a0df40ec854d05ae01d435e850b1ba6) (ReplayFast.packedGroup 1 0x16000c0028001035e001c004400b801a100a004c07505ae0204279800e80031c8c00280010026001c77281d90a9a1e8c2ac800901c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472809 : (runProg 6 (evenMask 217) (s2472809,get4 s2472809 0) p2472809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h84 h90 h92 h106 h114 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472809 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3384,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z814 1),Z4089,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1603,(R u121 Z2529 121)⟩,⟨⟨(R Z297 u69 69),Z3654,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1064,Z1869,(R u101 Z2740 101)⟩,⟨⟨Z515,Z3884,Z515,Z515⟩,(R u84 Z1225 84),(R u106 Z2152 106),Z2896⟩,⟨⟨Z694,Z4002,Z694,Z694⟩,Z1502,Z2329,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3436,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z4112,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R Z1653 u92 92),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u7 Z343 7),Z3724,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1104,(R u37 Z1911 37),(R u114 Z2790 114)⟩,⟨⟨Z552,Z3920,Z552,Z552⟩,Z1346,Z2203,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R u71 Z733 71),(R Z4022 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1520,Z2371,Z3281⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3533,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),Z4144,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u114 Z1750 114),Z2652⟩,⟨⟨(R u65 Z415 65),Z3789,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),Z2815⟩,⟨⟨(R Z597 u92 92),Z3944,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2242,(R u121 Z3142 121)⟩,⟨⟨Z765,Z4043,Z765,Z765⟩,Z1555,Z2409,Z3302⟩⟩,⟨⟨⟨Z189,Z3589,Z189,Z189⟩,⟨(R (R u84 Z1020 84) u92 92),Z4167,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z1825,(R u114 (R u84 Z2686 84) 114)⟩,⟨⟨(R u106 Z470 106),Z3860,(R u106 Z470 106),(R u106 Z470 106)⟩,Z1191,Z2054,Z2859⟩,⟨⟨Z644,Z3965,Z644,Z644⟩,(R (R Z1472 u25 25) u61 61),(R u106 Z2265 106),(R Z3207 u122 122)⟩,⟨⟨Z794,Z4064,Z794,Z794⟩,Z1581,Z2457,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4097,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1628,(R u114 Z2571 114)⟩,⟨⟨(R u71 Z319 71),Z3663,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1073 u69 69),(R u101 Z1890 101),Z2755⟩,⟨⟨Z523,Z3896,Z523,Z523⟩,Z1232,(R (R u106 Z2164 106) u122 122),Z2907⟩,⟨⟨Z701,Z4009,Z701,Z701⟩,Z1506,Z2344,Z3267⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3445,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z902 84),Z4119,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1657 u92 92),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z362 71),Z3754,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1111,(R u101 Z1933 101),Z2794⟩,⟨⟨Z571,Z3926,Z571,Z571⟩,(R (R Z1363 u25 25) u59 59),(R Z2220 u123 123),(R u58 Z3067 58)⟩,⟨⟨(R u71 Z742 71),(R Z4027 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1535,Z2375,Z3285⟩⟩,⟨⟨⟨Z156,Z3543,Z156,Z156⟩,⟨Z958,Z4149,Z958,Z958⟩,(R u114 (R u106 Z1755 106) 114),(R u114 Z2674 114)⟩,⟨⟨(R u65 Z428 65),Z3805,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z2834⟩,⟨⟨Z605,Z3950,Z605,Z605⟩,Z1398,(R u106 Z2252 106),(R u121 Z3150 121)⟩,⟨⟨Z771,Z4048,Z771,Z771⟩,Z1559,Z2418,Z3306⟩⟩,⟨⟨⟨Z267,Z3596,Z267,Z267⟩,Z1025,Z1842,Z2690⟩,⟨⟨(R u106 Z481 106),Z3864,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1202,Z2059,Z2872⟩,⟨⟨(R Z651 u69 69),Z3969,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1479,Z2274,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z798,Z4069,Z798,Z798⟩,Z1585,Z2461,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3413,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),Z4101,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1632,(R u114 Z2579 114)⟩,⟨⟨(R u71 Z328 71),Z3670,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1077,(R u101 Z1896 101),Z2769⟩,⟨⟨Z531,(R Z3903 u90 90),Z531,Z531⟩,(R u121 Z1279 121),(R (R u106 Z2169 106) u122 122),Z2911⟩,⟨⟨Z705,Z4014,Z705,Z705⟩,Z1512,Z2358,Z3271⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z4127,Z917,Z917⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z367 71),Z3759,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R u101 Z1938 101),Z2799⟩,⟨⟨Z576,Z3934,Z576,Z576⟩,(R (R Z1367 u25 25) u59 59),Z2228,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z749 71),(R Z4032 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1542,Z2385,Z3294⟩⟩,⟨⟨⟨Z178,Z3569,Z178,Z178⟩,⟨(R u84 Z999 84),Z4159,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1765,Z2678⟩,⟨⟨Z441,Z3827,Z441,Z441⟩,(R u71 Z1171 71),Z2025,Z2843⟩,⟨⟨Z628,Z3956,Z628,Z628⟩,Z1406,Z2256,Z3192⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,Z1564,Z2427,Z3310⟩⟩,⟨⟨⟨Z287,Z3617,Z287,Z287⟩,(R Z1046 u5 5),Z1852,Z2700⟩,⟨⟨Z496,Z3874,Z496,Z496⟩,(R u84 Z1213 84),(R u121 (R u106 Z2093 106) 121),Z2882⟩,⟨⟨Z673,Z3975,Z673,Z673⟩,Z1494,(R u101 Z2307 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z803,Z4075,Z803,Z803⟩,Z1590,Z2484,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3428,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,Z4107,Z859,Z859⟩,Z1642,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3718,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1089,(R u101 (R Z1904 u69 69) 101),Z2783⟩,⟨⟨Z541,Z3909,Z541,Z541⟩,(R u58 Z1307 58),(R (R Z2193 u41 41) u59 59),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z716 7),(R Z4018 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1516,(R u106 Z2366 106),Z3277⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z4131,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1712,(R Z2644 u123 123)⟩,⟨⟨Z386,Z3763,Z386,Z386⟩,Z1128,Z1957,Z2808⟩,⟨⟨(R Z593 u92 92),Z3939,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1388 u92 92),Z2232,(R u121 Z3132 121)⟩,⟨⟨Z759,Z4037,Z759,Z759⟩,(R Z1551 u90 90),Z2394,Z3298⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3575,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1012 84),Z4163,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z1813,(R u84 Z2682 84)⟩,⟨⟨Z454,Z3831,Z454,Z454⟩,Z1177,Z2031,Z2855⟩,⟨⟨Z635,Z3961,Z635,Z635⟩,Z1447,(R u106 Z2261 106),Z3200⟩,⟨⟨Z785,Z4060,Z785,Z785⟩,Z1569,Z2435,Z3316⟩⟩,⟨⟨⟨Z293,Z3635,Z293,Z293⟩,Z1056,Z1865,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z503,Z3880,Z503,Z503⟩,(R u84 Z1220 84),(R u121 Z2106 121),Z2886⟩,⟨⟨Z679,Z3979,Z679,Z679⟩,Z1498,(R u101 Z2317 101),Z3247⟩,⟨⟨Z808,Z4079,Z808,Z808⟩,Z1595,(R u121 (R u114 Z2516 114) 121),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),Z4090,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1604,(R u121 Z2532 121)⟩,⟨⟨(R Z298 u69 69),Z3656,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1067,Z1870,(R u101 Z2742 101)⟩,⟨⟨Z519,Z3885,Z519,Z519⟩,(R u84 Z1226 84),(R u106 Z2154 106),Z2900⟩,⟨⟨Z695,Z4004,Z695,Z695⟩,Z1503,Z2332,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z61,Z3437,Z61,Z61⟩,⟨(R u84 Z891 84),Z4113,(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1654 u92 92),Z2594⟩,⟨⟨(R u7 Z344 7),Z3746,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1107,(R u37 Z1913 37),(R u114 Z2791 114)⟩,⟨⟨Z563,Z3923,Z563,Z563⟩,Z1347,Z2214,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R u71 Z736 71),(R Z4023 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1529,(R u106 Z2372 106),Z3282⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3534,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z4145,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u114 (R u106 Z1752 106) 114),Z2653⟩,⟨⟨(R u65 Z418 65),Z3791,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1151,(R u101 (R u71 Z1988 71) 101),Z2817⟩,⟨⟨(R Z598 u92 92),Z3945,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1393 u123 123),Z2243,(R u121 Z3143 121)⟩,⟨⟨Z768,Z4045,Z768,Z768⟩,Z1556,Z2411,Z3303⟩⟩,⟨⟨⟨Z247,Z3591,Z247,Z247⟩,(R (R u84 Z1021 84) u92 92),Z1837,(R u114 Z2687 114)⟩,⟨⟨(R u106 Z473 106),Z3861,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1196,Z2056,Z2863⟩,⟨⟨(R Z646 u69 69),Z3966,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1473 u25 25) u61 61),Z2266,(R Z3209 u122 122)⟩,⟨⟨Z795,Z4065,Z795,Z795⟩,Z1582,Z2458,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4098,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1629,(R u114 Z2573 114)⟩,⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1074 u69 69),(R u101 Z1891 101),Z2757⟩,⟨⟨Z525,Z3897,Z525,Z525⟩,(R u121 Z1274 121),(R (R u106 Z2166 106) u122 122),Z2908⟩,⟨⟨Z702,Z4010,Z702,Z702⟩,Z1507,Z2345,Z3268⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4123,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,(R Z1658 u92 92),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z363 71),Z3756,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1119,(R u101 Z1934 101),(R u114 Z2796 114)⟩,⟨⟨Z572,Z3930,Z572,Z572⟩,(R (R Z1364 u25 25) u59 59),(R Z2221 u123 123),(R Z3077 u59 59)⟩,⟨⟨(R u71 Z745 71),(R Z4029 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1536,Z2379,Z3291⟩⟩,⟨⟨⟨Z159,Z3545,Z159,Z159⟩,⟨Z961,Z4150,Z961,Z961⟩,(R u106 Z1756 106),(R u114 Z2675 114)⟩,⟨⟨(R u65 Z430 65),Z3816,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1165 71),Z2011,Z2837⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,Z1400,(R u106 Z2253 106),Z3158⟩,⟨⟨Z772,Z4049,Z772,Z772⟩,Z1560,Z2420,Z3307⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3614,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,Z1843,(R u84 Z2691 84)⟩,⟨⟨(R u106 Z484 106),Z3866,(R u106 Z484 106),(R u106 Z484 106)⟩,(R Z1203 u20 20),Z2060,Z2875⟩,⟨⟨Z652,Z3970,Z652,Z652⟩,Z1487,Z2276,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z800,Z4071,Z800,Z800⟩,Z1586,Z2478,Z3329⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),Z4102,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1634,(R u114 Z2580 114)⟩,⟨⟨(R u71 Z330 71),Z3674,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1079,(R u101 Z1898 101),(R Z2778 u50 50)⟩,⟨⟨Z535,(R Z3904 u90 90),Z535,Z535⟩,(R u121 Z1280 121),Z2170,(R u121 Z2939 121)⟩,⟨⟨(R u7 Z707 7),Z4015,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1513,(R u106 Z2361 106),Z3272⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,Z4128,Z928,Z928⟩,(R u101 (R u65 Z1698 65) 101),Z2632⟩,⟨⟨(R u71 Z368 71),Z3760,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R u101 Z1939 101),Z2803⟩,⟨⟨Z577,Z3936,Z577,Z577⟩,Z1378,Z2229,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z751 71),(R Z4033 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1546,Z2388,Z3295⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3570,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1000 84),Z4160,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1773,Z2679⟩,⟨⟨Z443,Z3828,Z443,Z443⟩,(R u71 Z1172 71),Z2028,Z2847⟩,⟨⟨Z629,Z3957,Z629,Z629⟩,Z1407,Z2257,Z3193⟩,⟨⟨Z776,Z4055,Z776,Z776⟩,Z1565,Z2430,Z3311⟩⟩,⟨⟨⟨Z288,Z3618,Z288,Z288⟩,Z1050,Z1853,(R u37 Z2703 37)⟩,⟨⟨Z497,Z3875,Z497,Z497⟩,(R u84 Z1215 84),(R u121 (R u106 Z2096 106) 121),Z2883⟩,⟨⟨Z675,Z3976,Z675,Z675⟩,Z1495,(R u101 Z2310 101),Z3240⟩,⟨⟨Z804,Z4076,Z804,Z804⟩,Z1591,Z2485,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,Z4109,Z864,Z864⟩,Z1647,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z334,Z3719,Z334,Z334⟩,Z1098,Z1905,(R u114 Z2784 114)⟩,⟨⟨Z544,Z3910,Z544,Z544⟩,(R u58 Z1308 58),(R (R Z2194 u41 41) u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z723 7),(R Z4019 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1517,(R u106 Z2367 106),Z3278⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),Z4140,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1725,(R Z2645 u123 123)⟩,⟨⟨Z387,Z3764,Z387,Z387⟩,(R u7 Z1132 7),(R u37 (R u7 Z1962 7) 37),Z2810⟩,⟨⟨Z594,Z3941,Z594,Z594⟩,(R (R Z1389 u92 92) u123 123),Z2233,(R u121 Z3136 121)⟩,⟨⟨Z761,Z4038,Z761,Z761⟩,(R Z1552 u90 90),Z2401,Z3299⟩⟩,⟨⟨⟨Z185,Z3577,Z185,Z185⟩,⟨(R (R u84 Z1017 84) u92 92),Z4164,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1814,(R u84 Z2683 84)⟩,⟨⟨Z457,Z3832,Z457,Z457⟩,Z1182,Z2034,Z2856⟩,⟨⟨Z637,(R Z3962 u90 90),Z637,Z637⟩,(R Z1468 u25 25),(R u106 Z2262 106),Z3204⟩,⟨⟨Z787,Z4061,Z787,Z787⟩,Z1571,Z2437,Z3317⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3645,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1058,Z1866,(R u101 Z2729 101)⟩,⟨⟨Z509,Z3881,Z509,Z509⟩,(R u84 Z1221 84),(R u121 Z2109 121),Z2888⟩,⟨⟨Z682,(R Z3999 u90 90),Z682,Z682⟩,Z1499,(R u101 Z2320 101),Z3257⟩,⟨⟨Z809,Z4080,Z809,Z809⟩,Z1597,(R u121 (R u114 Z2519 114) 121),Z3355⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4093,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1606,(R u114 Z2568 114)⟩,⟨⟨(R u7 Z305 7),Z3658,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1070 u69 69),(R u37 (R Z1888 u5 5) 37),Z2748⟩,⟨⟨Z520,Z3886,Z520,Z520⟩,(R u84 Z1227 84),(R u106 Z2158 106),Z2903⟩,⟨⟨Z699,Z4005,Z699,Z699⟩,Z1504,Z2333,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3439,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4117,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,(R Z1655 u92 92),Z2601⟩,⟨⟨Z360,Z3752,Z360,Z360⟩,Z1109,Z1931,(R u114 Z2792 114)⟩,⟨⟨Z569,Z3924,Z569,Z569⟩,Z1349,(R Z2217 u123 123),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z739 71),(R Z4024 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1530,(R u106 Z2373 106),Z3283⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3536,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z4146,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u106 Z1753 106),Z2655⟩,⟨⟨(R u65 Z421 65),Z3792,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),Z2824⟩,⟨⟨Z599,Z3947,Z599,Z599⟩,Z1395,(R u106 Z2250 106),(R u121 Z3144 121)⟩,⟨⟨Z769,Z4046,Z769,Z769⟩,Z1557,Z2412,Z3304⟩⟩,⟨⟨⟨Z261,Z3593,Z261,Z261⟩,(R (R u84 Z1022 84) u92 92),Z1839,(R u114 (R u84 Z2688 84) 114)⟩,⟨⟨Z477,Z3862,Z477,Z477⟩,Z1197,Z2057,Z2868⟩,⟨⟨(R Z647 u69 69),Z3967,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1475,Z2268,(R Z3210 u122 122)⟩,⟨⟨Z796,Z4066,Z796,Z796⟩,Z1583,Z2459,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3397,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4099,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1630,(R u114 Z2574 114)⟩,⟨⟨(R u71 Z321 71),Z3666,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u101 Z1892 101),Z2767⟩,⟨⟨Z526,Z3898,Z526,Z526⟩,(R u121 Z1276 121),(R (R u106 Z2167 106) u122 122),Z2909⟩,⟨⟨Z703,Z4012,Z703,Z703⟩,Z1508,(R Z2354 u42 42),Z3269⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4125,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z365 71),Z3757,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R u101 Z1936 101),(R u114 Z2797 114)⟩,⟨⟨Z573,Z3932,Z573,Z573⟩,(R (R Z1365 u25 25) u59 59),(R Z2222 u123 123),Z3095⟩,⟨⟨(R u71 Z746 71),(R Z4030 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1540,Z2382,Z3292⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3563,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,Z4151,Z969,Z969⟩,(R u114 Z1757 114),(R u114 Z2676 114)⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,(R u71 Z1167 71),Z2022,Z2839⟩,⟨⟨(R Z621 u5 5),Z3953,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1401,Z2254,(R Z3182 u61 61)⟩,⟨⟨Z773,Z4050,Z773,Z773⟩,Z1562,Z2421,Z3308⟩⟩,⟨⟨⟨Z284,Z3615,Z284,Z284⟩,Z1030,Z1844,(R u84 Z2692 84)⟩,⟨⟨(R Z487 u90 90),Z3868,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1205 u20 20),Z2061,Z2880⟩,⟨⟨Z653,Z3972,Z653,Z653⟩,Z1489,(R u37 Z2278 37),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z801,Z4072,Z801,Z801⟩,Z1588,Z2482,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z854 65),Z4104,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1636,(R u114 Z2583 114)⟩,⟨⟨(R u71 Z331 71),Z3689,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R u101 Z1899 101),(R u114 Z2780 114)⟩,⟨⟨Z538,Z3906,Z538,Z538⟩,(R Z1282 u90 90),Z2188,(R u121 Z2940 121)⟩,⟨⟨(R u7 Z713 7),Z4016,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1514,(R u106 Z2362 106),Z3273⟩⟩,⟨⟨⟨Z87,Z3488,Z87,Z87⟩,⟨Z932,Z4129,Z932,Z932⟩,(R u101 (R u65 Z1703 65) 101),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z369 71),Z3761,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R u101 Z1940 101),Z2806⟩,⟨⟨Z579,Z3937,Z579,Z579⟩,Z1381,Z2230,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z754,Z4034,Z754,Z754⟩,(R Z1547 u90 90),Z2389,Z3296⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3572,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),Z4161,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1788,(R u84 Z2680 84)⟩,⟨⟨Z451,Z3829,Z451,Z451⟩,(R u71 Z1174 71),Z2029,Z2850⟩,⟨⟨Z631,Z3958,Z631,Z631⟩,Z1410,Z2259,Z3198⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,Z1566,Z2432,Z3314⟩⟩,⟨⟨⟨Z290,Z3619,Z290,Z290⟩,Z1051,Z1855,(R u37 Z2710 37)⟩,⟨⟨Z499,Z3878,Z499,Z499⟩,Z1217,(R u121 (R u106 Z2100 106) 121),Z2884⟩,⟨⟨Z676,Z3977,Z676,Z676⟩,Z1496,(R u101 Z2311 101),Z3245⟩,⟨⟨Z806,Z4077,Z806,Z806⟩,Z1592,Z2486,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3433,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z4110,Z869,Z869⟩,Z1648,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 Z337 7),Z3721,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1102,(R u37 Z1907 37),(R u114 Z2786 114)⟩,⟨⟨Z545,Z3914,Z545,Z545⟩,(R Z1309 u25 25),(R Z2195 u59 59),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z725 7),(R Z4020 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1518,(R u106 Z2368 106),Z3279⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),Z4142,(R u84 Z944 84),(R u84 Z944 84)⟩,(R (R Z1737 u42 42) u50 50),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3784,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u37 (R u7 Z1971 7) 37),Z2811⟩,⟨⟨(R Z595 u92 92),(R Z3942 u90 90),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1390 u92 92) u123 123),Z2240,(R u121 Z3137 121)⟩,⟨⟨Z762,Z4040,Z762,Z762⟩,Z1553,Z2406,Z3300⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3578,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1018 84) u92 92),Z4165,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z1817,(R u114 Z2684 114)⟩,⟨⟨(R Z465 u42 42),Z3854,(R Z465 u42 42),(R Z465 u42 42)⟩,Z1184,Z2049,Z2857⟩,⟨⟨Z638,Z3963,Z638,Z638⟩,(R (R Z1469 u25 25) u61 61),(R u106 Z2263 106),(R Z3205 u122 122)⟩,⟨⟨Z790,Z4062,Z790,Z790⟩,Z1572,Z2438,Z3319⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3652,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1060,Z1867,(R u101 Z2736 101)⟩,⟨⟨Z512,Z3882,Z512,Z512⟩,Z1223,(R u106 Z2145 106),Z2892⟩,⟨⟨Z685,Z4000,Z685,Z685⟩,Z1500,(R u101 Z2322 101),(R Z3258 u123 123)⟩,⟨⟨Z810,Z4087,Z810,Z810⟩,Z1598,(R u121 (R u114 Z2523 114) 121),Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4096,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1627,(R u114 Z2570 114)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3660,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),(R u101 Z1889 101),Z2753⟩,⟨⟨Z522,Z3889,Z522,Z522⟩,Z1228,(R u106 Z2161 106),Z2906⟩,⟨⟨Z700,Z4007,Z700,Z700⟩,Z1505,Z2343,Z3264⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3443,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u114 Z897 114),Z4118,(R u114 Z897 114),(R u114 Z897 114)⟩,Z1656,Z2604⟩,⟨⟨(R u71 Z361 71),Z3753,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1110,(R u101 Z1932 101),Z2793⟩,⟨⟨Z570,Z3925,Z570,Z570⟩,Z1358,(R Z2219 u123 123),Z3052⟩,⟨⟨(R u71 Z740 71),(R Z4026 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1534,(R u106 Z2374 106),Z3284⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨(R u84 Z952 84),Z4148,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u114 Z1754 114),Z2664⟩,⟨⟨(R u65 Z424 65),Z3801,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),Z2833⟩,⟨⟨Z602,Z3948,Z602,Z602⟩,Z1397,(R u106 Z2251 106),(R u121 Z3149 121)⟩,⟨⟨Z770,Z4047,Z770,Z770⟩,Z1558,Z2414,Z3305⟩⟩,⟨⟨⟨Z264,Z3595,Z264,Z264⟩,Z1023,Z1840,(R u114 (R u84 Z2689 84) 114)⟩,⟨⟨(R u106 Z479 106),Z3863,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1198,Z2058,Z2869⟩,⟨⟨(R Z649 u69 69),Z3968,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1476,Z2269,Z3211⟩,⟨⟨Z797,Z4067,Z797,Z797⟩,Z1584,Z2460,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3410,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z4100,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1631,(R u114 Z2577 114)⟩,⟨⟨(R u71 Z327 71),Z3668,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u101 Z1895 101),Z2768⟩,⟨⟨Z529,Z3902,Z529,Z529⟩,(R u121 Z1277 121),(R (R u106 Z2168 106) u122 122),Z2910⟩,⟨⟨Z704,Z4013,Z704,Z704⟩,Z1511,(R u106 Z2356 106),Z3270⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u114 Z909 114),Z4126,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z366 71),Z3758,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R u101 Z1937 101),(R u114 Z2798 114)⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,(R Z1366 u59 59),Z2223,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z748 71),(R Z4031 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1541,Z2383,Z3293⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3564,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4152,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u114 (R u106 Z1758 106) 114),(R u114 (R u84 Z2677 84) 114)⟩,⟨⟨Z440,Z3826,Z440,Z440⟩,(R u71 Z1169 71),Z2023,Z2841⟩,⟨⟨Z626,Z3955,Z626,Z626⟩,Z1404,Z2255,Z3186⟩,⟨⟨Z774,Z4052,Z774,Z774⟩,Z1563,Z2424,Z3309⟩⟩,⟨⟨⟨Z285,Z3616,Z285,Z285⟩,Z1032,Z1846,(R u84 Z2693 84)⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,(R u84 Z1209 84),Z2062,Z2881⟩,⟨⟨Z670,Z3973,Z670,Z670⟩,Z1490,(R u101 Z2304 101),(R Z3236 u59 59)⟩,⟨⟨Z802,Z4074,Z802,Z802⟩,Z1589,Z2483,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨(R u65 Z856 65),Z4106,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1641,(R u114 Z2586 114)⟩,⟨⟨(R u71 Z332 71),Z3716,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1083,(R u101 Z1901 101),Z2781⟩,⟨⟨Z540,Z3908,Z540,Z540⟩,Z1302,(R (R Z2191 u41 41) u59 59),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z714 7),(R Z4017 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1515,Z2365,Z3274⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4130,Z935,Z935⟩,(R u101 (R u65 Z1704 65) 101),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z370 71),Z3762,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R u101 Z1941 101),Z2807⟩,⟨⟨Z581,Z3938,Z581,Z581⟩,Z1384,Z2231,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z758,Z4035,Z758,Z758⟩,(R Z1548 u90 90),Z2392,Z3297⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3574,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1003 84),Z4162,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1799,Z2681⟩,⟨⟨Z452,Z3830,Z452,Z452⟩,(R u71 Z1175 71),Z2030,Z2853⟩,⟨⟨Z632,Z3959,Z632,Z632⟩,Z1413,(R u106 Z2260 106),Z3199⟩,⟨⟨Z778,Z4058,Z778,Z778⟩,Z1568,Z2433,Z3315⟩⟩,⟨⟨⟨Z291,Z3620,Z291,Z291⟩,Z1054,Z1856,(R u37 Z2716 37)⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,(R u84 Z1219 84),(R u121 Z2102 121),Z2885⟩,⟨⟨Z678,Z3978,Z678,Z678⟩,Z1497,(R u101 Z2316 101),Z3246⟩,⟨⟨Z807,Z4078,Z807,Z807⟩,Z1594,Z2487,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3434,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z881,Z4111,Z881,Z881⟩,Z1652,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 Z341 7),Z3722,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1103,(R u37 Z1908 37),Z2788⟩,⟨⟨Z546,Z3916,Z546,Z546⟩,Z1341,(R (R Z2196 u41 41) u59 59),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z728,(R Z4021 u90 90),Z728,Z728⟩,Z1519,Z2369,Z3280⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3528,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z4143,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u106 Z1749 106),Z2647⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z3787,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),Z2813⟩,⟨⟨(R Z596 u92 92),Z3943,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2241,(R u121 Z3138 121)⟩,⟨⟨Z764,Z4042,Z764,Z764⟩,Z1554,Z2408,Z3301⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3579,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1019 84),Z4166,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z1818,(R u114 Z2685 114)⟩,⟨⟨Z467,Z3858,Z467,Z467⟩,Z1186,Z2051,Z2858⟩,⟨⟨Z641,Z3964,Z641,Z641⟩,(R (R Z1470 u25 25) u61 61),(R u106 Z2264 106),(R Z3206 u122 122)⟩,⟨⟨Z791,Z4063,Z791,Z791⟩,Z1580,Z2456,Z3321⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3653,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1062,Z1868,(R u101 Z2738 101)⟩,⟨⟨Z514,Z3883,Z514,Z514⟩,Z1224,(R u106 Z2148 106),Z2894⟩,⟨⟨Z690,Z4001,Z690,Z690⟩,Z1501,Z2325,(R Z3259 u123 123)⟩,⟨⟨Z811,Z4088,Z811,Z811⟩,Z1600,(R u121 Z2525 121),Z3382⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472809 ok2472809)
