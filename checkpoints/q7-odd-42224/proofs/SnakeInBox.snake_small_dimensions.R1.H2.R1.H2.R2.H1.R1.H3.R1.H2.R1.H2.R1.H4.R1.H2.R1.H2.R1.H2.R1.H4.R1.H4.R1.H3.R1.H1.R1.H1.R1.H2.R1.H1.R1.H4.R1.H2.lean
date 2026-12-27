import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959840803) (lf 1941613) (lf 15301927012)) (node (lf 10134659219) (lf 4228341791) (lf 14020088513050675347548) (lf 11543273516)) (node (lf 2214846487) (lf 663631) (lf 3195179) (lf 131954281152576)) (node (lf 30239724216359) (lf 68725718605853) (lf 3506533) (lf 30239724216359))) (node (node (lf 10000343173) (lf 11437260579666835947558) (lf 132507057873069) (lf 109961363914776)) (node (lf 86321931657363) (lf 1613893) (lf 3162371) (lf 13087703092)) (node (lf 35736342732825) (lf 5839167571) (lf 3522871) (lf 16913031292)) (node (lf 11342766217) (lf 139103053717661) (lf 3359091) (lf 11342766217))) (node (node (lf 22541666230281) (lf 11585104751532957909034) (lf 7449927727) (lf 10469531676)) (node (lf 30238650343447) (lf 1646665) (lf 3227913) (lf 647222)) (node (lf 2617548835) (lf 121510330671253) (lf 3408201) (lf 15301640271)) (node (lf 7449485359) (lf 6913040483) (lf 3408255) (lf 7449485359))) (node (node (lf 1302673) (lf 16980123805) (lf 679987) (lf 11274838056)) (node (lf 84628054252200188107194376) (lf 1925339) (lf 3195163) (lf 12482953274)) (node (lf 55528894341157) (lf 48934106603545) (lf 3473749) (lf 835670)) (node (lf 35737416572945) (lf 1612349146651181094) (lf 1105974) (lf 35737416572945)))) (node (node (node (lf 1597573) (lf 11363716797751741530148) (lf 59930565189677) (lf 16107233392)) (node (lf 46730922074131) (lf 1581121) (lf 909375) (lf 13892943916)) (node (lf 6375596055) (lf 1712335) (lf 3522861) (lf 14227767363)) (node (lf 56628540203047) (lf 51132995575837) (lf 3424615) (lf 56628540203047))) (node (node (lf 13221798021) (lf 11437260579116744491030) (lf 139104396091597) (lf 10201251864)) (node (lf 99516339658901) (lf 46734143692805) (lf 3293443) (lf 116560312827956)) (node (lf 53330676293657) (lf 5839151123) (lf 3522875) (lf 13422477384)) (node (lf 58827831877675) (lf 6510338135) (lf 3506547) (lf 58827831877675))) (node (node (lf 79790579942186610048679940) (lf 12953542813) (lf 13577312605488510795824) (lf 116558702215196)) (node (lf 47832447049751) (lf 12101460473106039095304) (lf 3260687) (lf 15033172022)) (node (lf 1351717) (lf 120960574849172) (lf 3195211) (lf 16107044943)) (node (lf 7449600047) (lf 6913024035) (lf 3539327) (lf 7449600047))) (node (node (lf 1433735) (lf 16979959965) (lf 8389566517) (lf 13892911144)) (node (lf 87971199107208) (lf 7315529805) (lf 3473695) (lf 131953878499386)) (node (lf 99517145063587) (lf 53332287332425) (lf 3408215) (lf 15033221216)) (node (lf 106114751766673) (lf 1876169) (lf 12886007872) (lf 106114751766673)))) (node (node (node (lf 1597587) (lf 11363716797751741415444) (lf 62129722662957) (lf 92369177608216)) (node (lf 46731190542357) (lf 11806208975238511067168) (lf 1720442135247568958) (lf 125355869110316)) (node (lf 12819095703) (lf 1712209) (lf 3424565) (lf 15033983072)) (node (lf 26940786663461) (lf 139103322218715) (lf 3391851) (lf 26940786663461))) (node (node (lf 581639) (lf 35737953558569) (lf 139104127590573) (lf 131951596797976)) (node (lf 117110136316053) (lf 55531042021381) (lf 3449251) (lf 12080431156)) (node (lf 106113677893785) (lf 46734814781461) (lf 3440961) (lf 131954818023496)) (node (lf 1417261) (lf 1843297) (lf 3187075) (lf 1417261))) (node (node (lf 92919001391241) (lf 16980074677) (lf 958563) (lf 10469818396)) (node (lf 1253401) (lf 14027399305) (lf 3211543) (lf 16912449590)) (node (lf 55528894275619) (lf 47834326425623) (lf 3440973) (lf 14227783764)) (node (lf 1450033) (lf 13134604257418382426148) (lf 10470088732) (lf 1450033))) (node (node (lf 2214731785) (lf 4362592315) (lf 1024123) (lf 125355600674856)) (node (lf 50031738724379) (lf 100344827939109294114897932) (lf 3178789) (lf 109964048269376)) (node (lf 125906229469349) (lf 6376104027) (lf 3539287) (lf 131956697071716)) (node (lf 7084346957107568115856) (lf 1646761) (lf 1695751) (lf 7084346957107568115856)))) (node (node (node (lf 2483101701) (lf 34638441930775) (lf 68726792429613) (lf 102264782405656)) (node (lf 29139004465157) (lf 680003) (lf 925793) (lf 12080037940)) (node (lf 18144022470681) (lf 132506252353741) (lf 3359031) (lf 1597542)) (node (lf 10920724719606218145828) (lf 123709890928797) (lf 3342701) (lf 10920724719606218145828))) (node (node (lf 1122313) (lf 35737953542169) (lf 62129856929895) (lf 98966515908636)) (node (lf 6641530511650192507012) (lf 56630687899719) (lf 3522821) (lf 12885426230)) (node (lf 123705863905425) (lf 102762974726248130400632852) (lf 3211591) (lf 704591)) (node (lf 1433647) (lf 123709958095008) (lf 3441021) (lf 1433647))) (node (node (lf 42333143932933) (lf 12953493661) (lf 1007699) (lf 98967321215016)) (node (lf 31337759301641) (lf 1794253) (lf 3424537) (lf 109963645616186)) (node (lf 29139809902597) (lf 12617996333166656798742) (lf 3211601) (lf 131955623329876)) (node (lf 35737416605737) (lf 13134604257418382180388) (lf 11543830572) (lf 35737416605737))) (node (node (lf 14026940553) (lf 34638576148527) (lf 1007675) (lf 98967589650476)) (node (lf 51129237069845) (lf 14832738501) (lf 3424553) (lf 12885606464)) (node (lf 8412526040113757855876) (lf 1810525) (lf 3375461) (lf 138554572243056)) (node (lf 3557187619) (lf 7315742763) (lf 1106006) (lf 3557187619))))) (node (node (node (node (lf 1106053) (lf 3959840787) (lf 62129722712165) (lf 835591)) (node (lf 10403094675) (lf 4228309039) (lf 16980484317) (lf 13087637548)) (node (lf 4228128799) (lf 647239) (lf 3244331) (lf 138551351017536)) (node (lf 56628003282983) (lf 53332555767885) (lf 3539301) (lf 56628003282983))) (node (node (lf 11074084997) (lf 11437260579666835947542) (lf 139104127639781) (lf 10201194520)) (node (lf 99516071190675) (lf 46734412161093) (lf 3195139) (lf 109963242962996)) (node (lf 53328528777241) (lf 6107603027) (lf 3359035) (lf 13422420040)) (node (lf 1400875) (lf 9298154428528259072156) (lf 3391859) (lf 1400875))) (node (node (lf 40133852274697) (lf 11585104751532957909018) (lf 131407344681134) (lf 13087506460)) (node (lf 47830836387863) (lf 40136939708425) (lf 3162383) (lf 1695798)) (node (lf 2886000675) (lf 14765695172) (lf 3457353) (lf 15302516836)) (node (lf 7449468971) (lf 7181475939) (lf 3441023) (lf 7449468971))) (node (node (lf 1433745) (lf 12148121757) (lf 13651140117477859147826) (lf 13087604776)) (node (lf 720660063086346376) (lf 1053962173398220994) (lf 3277083) (lf 123157785346106)) (node (lf 55528357404677) (lf 53332287348809) (lf 3490133) (lf 16107044950)) (node (lf 62126769446953) (lf 1612345298024710182) (lf 12482723847) (lf 62126769446953)))) (node (node (node (lf 1204359) (lf 11363716797751741530132) (lf 68726792478765) (lf 16912449543)) (node (lf 46732801122323) (lf 4362592305) (lf 778303) (lf 116559775957036)) (node (lf 86441664369572614550798358) (lf 1695943) (lf 3359023) (lf 14228676692)) (node (lf 88859811084653856798556166) (lf 68725718556701) (lf 3457383) (lf 88859811084653856798556166))) (node (node (lf 73735) (lf 35737953558581) (lf 139104396091565) (lf 123155503644696)) (node (lf 117108525703317) (lf 55530236715013) (lf 3326211) (lf 12080300084)) (node (lf 87046200935750735069642768) (lf 1744981) (lf 3350935) (lf 123158724870216)) (node (lf 10994736874783114616866) (lf 6376087639) (lf 3539315) (lf 10994736874783114616866))) (node (node (lf 79791760533807327459983364) (lf 16980123835) (lf 16174948529) (lf 10469687324)) (node (lf 84023517438318590189256710) (lf 12101460473106039078920) (lf 3293455) (lf 15301640246)) (node (lf 29139809902627) (lf 48934106587159) (lf 3244363) (lf 16107823216)) (node (lf 91277957943850287122169894) (lf 1876069) (lf 10200743943) (lf 91277957943850287122169894))) (node (node (lf 1433759) (lf 864793395117523100) (lf 7852564565) (lf 116559507521576)) (node (lf 87971199090824) (lf 6241755205) (lf 3178785) (lf 138550948364346)) (node (lf 125906229436579) (lf 53332287332377) (lf 3424599) (lf 131956428636256)) (node (lf 132504104607917) (lf 1876137) (lf 1597575) (lf 132504104607917)))) (node (node (node (lf 1597603) (lf 12148056213) (lf 68727060930605) (lf 94568200896536)) (node (lf 29138736029701) (lf 106115624206496) (lf 1024113) (lf 11543560236)) (node (lf 14966579351) (lf 53331750395977) (lf 3473717) (lf 15301640259)) (node (lf 31338833174565) (lf 139103053766869) (lf 3441003) (lf 31338833174565))) (node (node (lf 1122439) (lf 35737953558553) (lf 139104127393965) (lf 138548666662936)) (node (lf 117108525670533) (lf 97926090784102505085681668) (lf 3457285) (lf 131953475846196)) (node (lf 123705863938201) (lf 51132995510293) (lf 3522881) (lf 138551887888456)) (node (lf 26941055131685) (lf 6510338141) (lf 3219847) (lf 26941055131685))) (node (node (lf 7379454313395251101828) (lf 16980074669) (lf 958547) (lf 131951865233436)) (node (lf 13745439023113) (lf 936859236700815496) (lf 3227927) (lf 105565599039546)) (node (lf 29140078370853) (lf 12617996333166656897094) (lf 3490125) (lf 123159530176596)) (node (lf 26941189365801) (lf 13134568224772871192612) (lf 11274616839) (lf 26941189365801))) (node (node (lf 3288473609) (lf 4362592311) (lf 8389615675) (lf 11275124776)) (node (lf 10404368998033204142098) (lf 14027432133) (lf 3309863) (lf 12885549120)) (node (lf 125906229436549) (lf 104576584825608357357961242) (lf 3359067) (lf 138553766936676)) (node (lf 8855234388183685070992) (lf 131956697792680) (lf 1695879) (lf 8855234388183685070992)))) (node (node (node (lf 2483200005) (lf 31339772698647) (lf 59930162339885) (lf 105563317338136)) (node (lf 46731190509573) (lf 811075) (lf 925761) (lf 102266661453876)) (node (lf 35736342749209) (lf 132506252353737) (lf 3408183) (lf 16107044931)) (node (lf 10920724715757726105608) (lf 139103322218701) (lf 3285391) (lf 10920724715757726105608))) (node (node (lf 22541666164741) (lf 31339638497305) (lf 7584211047) (lf 10469425180)) (node (lf 1237015) (lf 98530627489893313900199942) (lf 3547567) (lf 548918)) (node (lf 123708011454617) (lf 102762974708232082422267924) (lf 3227975) (lf 1695830)) (node (lf 3288719403) (lf 1013431976714698912) (lf 3473789) (lf 3288719403))) (node (node (lf 42334217805837) (lf 16980123829) (lf 1007667) (lf 11274731560)) (node (lf 84628054252200188107210772) (lf 1925325) (lf 3473689) (lf 12482895930)) (node (lf 55528894308389) (lf 12617996332616565440534) (lf 3375445) (lf 138552693194836)) (node (lf 26941055115281) (lf 15906676933) (lf 12080021511) (lf 26941055115281))) (node (node (lf 1543675923) (lf 34638576148511) (lf 8255266875) (lf 11543167020)) (node (lf 51129505521685) (lf 15906480325) (lf 3457321) (lf 123158187999296)) (node (lf 1368103) (lf 53332555817045) (lf 3391845) (lf 1368103)) (node (lf 3557187603) (lf 7449960491) (lf 15033171975) (lf 3557187603))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 62129722712109) (lf 1106022)) (node (lf 1220629) (lf 4228309023) (lf 16980476124) (lf 109962706092076)) (node (lf 2080595991) (lf 778319) (lf 3309867) (lf 13422362691)) (node (lf 56628540153895) (lf 53332555767837) (lf 3359079) (lf 56628540153895))) (node (node (lf 13221568645) (lf 11437233557518980268054) (lf 139104127639725) (lf 13892780056)) (node (lf 117108257235091) (lf 55530505183301) (lf 3227907) (lf 12080242740)) (node (lf 35736342700049) (lf 5704933395) (lf 3391803) (lf 13893173320)) (node (lf 32438747504683) (lf 1826911) (lf 3424627) (lf 32438747504683))) (node (node (lf 40134926016521) (lf 12953542837) (lf 1974385) (lf 109961632350236)) (node (lf 47832447000599) (lf 12101460473106039095364) (lf 3211535) (lf 14227767350)) (node (lf 87650737709102135901454371) (lf 14765695124) (lf 3490121) (lf 835663)) (node (lf 4228243495) (lf 6778806307) (lf 3473791) (lf 4228243495))) (node (node (lf 1695889) (lf 16980025517) (lf 8389566565) (lf 109962437656616)) (node (lf 87971199107220) (lf 5436448837) (lf 3326235) (lf 125356808634426)) (node (lf 55528894275589) (lf 53332287348761) (lf 3539285) (lf 16912449622)) (node (lf 132504104607919) (lf 1612349146650951718) (lf 12483354682) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 93091568007182266614972436) (lf 68727060930661) (lf 16912539772)) (node (lf 15944596496389) (lf 4362592289) (lf 8255299647) (lf 11543429164)) (node (lf 10805829783) (lf 1827023) (lf 3375413) (lf 1597526)) (node (lf 96218610196643) (lf 68725718491165) (lf 3506535) (lf 96218610196643))) (node (node (lf 188423) (lf 31339772813353) (lf 132507057627309) (lf 125354526933016)) (node (lf 99516071190661) (lf 55531042086981) (lf 3350935) (lf 123157382692916)) (node (lf 106113677910169) (lf 48933972369429) (lf 3375425) (lf 125357748158536)) (node (lf 129204227498147) (lf 6376054815) (lf 3252619) (lf 129204227498147))) (node (node (lf 79791760605864921497911300) (lf 12550840493) (lf 1085498367919390896) (lf 123155772080156)) (node (lf 84023517546408279781031942) (lf 14027399365) (lf 3326223) (lf 835638)) (node (lf 55528088969251) (lf 52232641470535) (lf 3293515) (lf 16912449615)) (node (lf 12819226795) (lf 59930162520101) (lf 10201653272) (lf 12819226795))) (node (node (lf 1695919) (lf 1564735) (lf 7852564533) (lf 11274993704)) (node (lf 32437673631771) (lf 7315497029) (lf 3391779) (lf 12885450816)) (node (lf 99517413531813) (lf 48933972287513) (lf 3473751) (lf 138553498501216)) (node (lf 106114751733905) (lf 1974473) (lf 13422362631) (lf 106114751733905)))) (node (node (node (lf 873787397950718084) (lf 12148048020) (lf 62129722466349) (lf 98966247473176)) (node (lf 46730922074117) (lf 565315) (lf 1024097) (lf 131952938975276)) (node (lf 14966841503) (lf 62127843418185) (lf 3506485) (lf 15302418532)) (node (lf 22542605918217) (lf 123709890928845) (lf 3539307) (lf 22542605918217))) (node (node (lf 1237127) (lf 31339772715033) (lf 8855504637150434525356) (lf 92369446043676)) (node (lf 117110136348821) (lf 125908377182341) (lf 3482023) (lf 138550545711156)) (node (lf 123708011454621) (lf 102762974726248130400632900) (lf 3547567) (lf 14227767375)) (node (lf 59926403964965) (lf 6510321697) (lf 3375485) (lf 59926403964965))) (node (node (lf 24740957921293) (lf 16980074653) (lf 958515) (lf 138548935098396)) (node (lf 31337759301653) (lf 12175328519692063703106) (lf 3375385) (lf 12482797626)) (node (lf 24741763391493) (lf 12617996333166656897046) (lf 3539277) (lf 125358553464916)) (node (lf 35737416622125) (lf 13134604253569890156580) (lf 11275395112) (lf 35737416622125))) (node (node (lf 5435957257) (lf 4362592303) (lf 1007723) (lf 131952670539816)) (node (lf 1286173) (lf 14832771277) (lf 3375401) (lf 13893107776)) (node (lf 8412526040113757855906) (lf 14967087323) (lf 3318163) (lf 16107044966)) (node (lf 3691421747) (lf 1925227) (lf 14227767303) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 34638307680279) (lf 110016824881924623630434348) (lf 10201096216)) (node (lf 46732801187861) (lf 1614019) (lf 794689) (lf 105565196386356)) (node (lf 53328528793625) (lf 132506252353681) (lf 3473719) (lf 16107724912)) (node (lf 10920724719606218145800) (lf 139103322218653) (lf 3457393) (lf 10920724719606218145800))) (node (node (lf 40133852209157) (lf 35737953443865) (lf 62129856897071) (lf 102265050841116)) (node (lf 30238247673875) (lf 98531217785703672605851654) (lf 3178761) (lf 1597494)) (node (lf 123708011454609) (lf 102762974726246480931749908) (lf 3342663) (lf 15033172047)) (node (lf 3288719399) (lf 123709957996704) (lf 3359103) (lf 3288719399))) (node (node (lf 9961593105864873607174) (lf 12953428125) (lf 811091) (lf 102265856147496)) (node (lf 84628054252196339615170568) (lf 1794255) (lf 3490073) (lf 13893058618)) (node (lf 55528088969221) (lf 53332287348821) (lf 3391829) (lf 15033172054)) (node (lf 62125695672361) (lf 15369543845) (lf 12080701492) (lf 62125695672361))) (node (node (lf 1812127763) (lf 4228341815) (lf 8255135803) (lf 102266124582956)) (node (lf 10478164982626875768844) (lf 15906611405) (lf 3506473) (lf 125357211287616)) (node (lf 30239321546787) (lf 68725718605909) (lf 3424613) (lf 30239321546787)) (node (lf 3959873587) (lf 109412288176133265261609002) (lf 15033491552) (lf 3959873587))))) (node (node (node (node (lf 1335429) (lf 11363446580124630417428) (lf 68726792478821) (lf 16107044871)) (node (lf 15944596496403) (lf 105015844126878) (lf 909407) (lf 11543371820)) (node (lf 4228112407) (lf 909391) (lf 3457325) (lf 13423370312)) (node (lf 56628540137507) (lf 68725718556749) (lf 3408231) (lf 56628540137507))) (node (node (lf 13221666949) (lf 11437260579666835849238) (lf 139104396091621) (lf 116558433779736)) (node (lf 117110136283283) (lf 55531042054213) (lf 3252619) (lf 13893009460)) (node (lf 53328528744465) (lf 6107619411) (lf 3440955) (lf 116561655005256)) (node (lf 32438613270563) (lf 53332690034775) (lf 3473779) (lf 32438613270563))) (node (node (lf 40134926082057) (lf 12953542829) (lf 62129856946257) (lf 13892812828)) (node (lf 47832446984211) (lf 12101460469257547055112) (lf 3244303) (lf 704566)) (node (lf 93469629776035) (lf 14295793812) (lf 3539273) (lf 1695846)) (node (lf 7449468967) (lf 7181492323) (lf 3506559) (lf 7449468967))) (node (node (lf 1302663) (lf 16980025501) (lf 8389566549) (lf 11274936360)) (node (lf 84122707067016) (lf 6241787981) (lf 3522845) (lf 12483084346)) (node (lf 88255274378863047984037892) (lf 48934106505241) (lf 3359063) (lf 125359358771296)) (node (lf 106114751766697) (lf 1974501) (lf 12885426183) (lf 106114751766697)))) (node (node (node (lf 1335443) (lf 11363716796102272647188) (lf 62129722662989) (lf 85772107743256)) (node (lf 29139004497941) (lf 4362477601) (lf 7449862207) (lf 123156845821996)) (node (lf 14966595743) (lf 1958095) (lf 3391797) (lf 15033172035)) (node (lf 1384489) (lf 123709890978005) (lf 3539303) (lf 1384489))) (node (node (lf 319495) (lf 31339772813337) (lf 139104127590605) (lf 10201382936)) (node (lf 117108257235077) (lf 55530505150469) (lf 3391749) (lf 125356405981236)) (node (lf 123708011454623) (lf 51132995624981) (lf 3408193) (lf 13422608456)) (node (lf 129205167022243) (lf 122610177917086) (lf 3449251) (lf 129205167022243))) (node (node (lf 92919001325701) (lf 12550840477) (lf 1007733) (lf 125354795368476)) (node (lf 86871553228934) (lf 13490495625) (lf 3522835) (lf 16107044918)) (node (lf 29140078338083) (lf 52232641470487) (lf 3342667) (lf 16913129596)) (node (lf 16040583343) (lf 13134604257418382426180) (lf 10469212167) (lf 16040583343))) (node (node (lf 927837191354318982) (lf 35738356244535) (lf 7852433461) (lf 123156577386536)) (node (lf 32437539397651) (lf 7315628109) (lf 3522851) (lf 13087801408)) (node (lf 99517145063557) (lf 53332287234073) (lf 3490135) (lf 15301656676)) (node (lf 132504104607889) (lf 1974441) (lf 13422878792) (lf 132504104607889)))) (node (node (node (lf 1409359877) (lf 31339772796967) (lf 68726792429645) (lf 10200989720)) (node (lf 46732801155093) (lf 581699) (lf 1024065) (lf 138550008840236)) (node (lf 1318945) (lf 101553901350691461298487312) (lf 3522869) (lf 835651)) (node (lf 89462576903014139050622984) (lf 139103322218709) (lf 3309933) (lf 89462576903014139050622984))) (node (node (lf 1630343) (lf 35737953542185) (lf 9298226494919463764140) (lf 94568469331996)) (node (lf 117110136283269) (lf 8412634141899923931268) (lf 3514795) (lf 12482723894)) (node (lf 106113677861009) (lf 102762089264516544363790356) (lf 3227973) (lf 14228774996)) (node (lf 11068532859376786243596) (lf 123709958095056) (lf 3416479) (lf 11068532859376786243596))) (node (node (lf 24740957888517) (lf 12953493677) (lf 1007715) (lf 94569274638376)) (node (lf 31338296188951) (lf 1695949) (lf 3408153) (lf 13087752250)) (node (lf 55528357437477) (lf 12617969311018801217558) (lf 3178833) (lf 14227914836)) (node (lf 35737416622121) (lf 107598678076771388835266596) (lf 11543085063) (lf 35737416622121))) (node (node (lf 11879456905) (lf 4362592287) (lf 1007707) (lf 138549740404776)) (node (lf 18143888236565) (lf 15906513101) (lf 3408169) (lf 116561118134336)) (node (lf 8412490009117514285188) (lf 122060556427418) (lf 3514795) (lf 16912449638)) (node (lf 3959857203) (lf 7449976939) (lf 14228185172) (lf 3959857203)))) (node (node (node (lf 78582687194285503361908741) (lf 34638307581975) (lf 139104396091627) (lf 13087473688)) (node (lf 46732801122309) (lf 1630403) (lf 7584096321) (lf 12080144436)) (node (lf 18143888220177) (lf 8855378520966094717072) (lf 3506487) (lf 16912449603)) (node (lf 10920724719606218129416) (lf 139103053717709) (lf 3482023) (lf 10920724719606218129416))) (node (node (lf 40134925950981) (lf 1531963) (lf 7449960551) (lf 105563585773596)) (node (lf 47830433718291) (lf 113263053914246) (lf 3211529) (lf 13422362678)) (node (lf 1335331) (lf 102762974726248130400518164) (lf 3375433) (lf 15034081376)) (node (lf 4228259887) (lf 123709823778976) (lf 3383707) (lf 4228259887))) (node (node (lf 1187975) (lf 16980123821) (lf 811059) (lf 105564391079976)) (node (lf 84628054252200188107210760) (lf 1925327) (lf 3522841) (lf 116560715481146)) (node (lf 29140078338053) (lf 48934106603593) (lf 3424597) (lf 15301640278)) (node (lf 35737416605713) (lf 1612349146651181126) (lf 442375) (lf 35737416605713))) (node (node (lf 82814444134824463330082835) (lf 4228341807) (lf 2072701) (lf 105564659515436)) (node (lf 2214846491) (lf 1695823) (lf 3522857) (lf 12885737536)) (node (lf 56627600613411) (lf 51133398294557) (lf 3457381) (lf 56627600613411)) (node (lf 3691405331) (lf 130857723322538) (lf 15301640199) (lf 3691405331))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51203fc53500fd007e29a801e89ff14d427f45098a6a1422277c5af09dd13b62db84ec899f16dc26744c38b6e130a254c5b7095114962db8524898f15dc26345558aee15ba2a2c5770a8912be2cf84ae8aa7167c2ce45518b3e162a2a1c59f0a850dce2df8372839716fc0e544638b4e118a2a6c5a908c5142e2d5846289df169423144ed8b46118a1fec59307f913a62ca83fc899f16441fe43738ae60dca178c55105e1132e2aa82f0898f154c17842d58a9a0b520e5c50b039505162778144898713b40a2410b89d2042a03fc4cf00fd0176265805c8973130c02e44b3898e017200fc4b9003d12be259801e895312bc00f400189520002255c4ab000120e601688388b4311ac2d041e980c207a240dc46b10351ffe23787fe907b0a6c41e482786d2209a41fc46b107d2096118882488af119422b480f88da203a3fdc44f0ff50136015804c8663114c198481f88d6207a3efc22b0fbd21e623488508feb11a43cc43af83fa1fd20c5c02f03150ace14a82b2809700ac02540498056012215ec03105790aee01882ba862f0c0418b40cd805a0332065c02d0195014e0198052863f0c2418f40cf806a033a15bc29d056d0afe18683ae853f0a7c15f4443861e110a43bc43b10eb0f041f044c989920172251c4a3000121ce15382c68a5314d429445238b7e148a438c5b9090112f62df84bc835b06b40a345e58dba1792437c61102b618b217ec2f505fa1132436c15b0ee121ae1d683ab0a9113ae02e84c30b6213aa434c06300c20a1a433c30d06120ef22cdc18508760f92264c59b099121960ad869090c707d440848618dc60ea4370485f80c204f412381e890bb083442dc4fb03310cc622e833107a92166190833890af092431d485582c2054c33842e183ea1e7a16dc2db05c1214e19083568827106420987708bcb1794037485183ee083a1d3c327074e0d4a250c5b10942000229bc5ad0a6d213e06280dc898316b4260484d82f214fa425c58509e9212610587a30671153e2a782d4908f0f04405882107a12116070850f041514462378510908707d411243a187420d12420c46508b6117c240857f07a120fe190835f054e0cec3ec83ce907b0f1c1e487828f2308cc13781fd05221e443c6483b88b20ce241cc0c1017a129a41bc15b106b07d4106455d8aba0b1c2db8540906708e410847c5854e1f12418c20d08c20ce23eac56709f71f5427d47f788ce12043fb83388f1b031411145bb85720f8a2bfc5bb0afd137e1b7878c89b316bc26c44bb8976137a262c4c500b920be0fb815b0476081c416c50f01c120ae15c882987820f7a25ac4b509f513e62d784f8904f02443c6482583fa09bc0c288110f6a06722a5c54b05a9208e07084fb0b3e136a410c57b09ed1f161e083ce8b430f04190833b0f8a156c2df85a0903f0a9c1ec4817813a0e1440b481d878210441e8481b87aa117419d481786d2205a40cc2a70fa5205e15383368f1b048c3c6481586da1e3602380e08a23025c19d44dd8aee1372258c2910f1a136222bc5110a2612c425a85b90afe120422b83d0902707dc3cf4811830a0882407c3cf07b20f040b0869283d3018c0f4828705252036016802f0449202e0c28198901306140cd4349872e0d222b3c46f012e08420bcc5bf0acd05d60ba800702f1201e234820883db04dc0f6829283df02bc1a341e583de0794037480583ee0822401c3c107a120061118221018e06240c384a680eb0b1c03a82c48fff025c1b6820b08c20cea3fec47904811fee22b845b07aa1fe63c582088fef16e42afc5af0abd1fd613e8222826305ec0a340e38262038a3f9c49d0cdd1fc61f886448fdf1e8c19d47ed88de11a43ad47e18fc21aa423586ae8fd7126c33a47e988760f823f3c40106f212123f2c2fb05f212123f1c49d0c551f86236846f0ea91f7e13782908fbb1e541f145bb8b3e16ea3edc3d50faf1f5c2bf47d98afe167c2b047d7841e1f5625a851289cf12ec27345078b3e141a2bdc5b70af51f4e190833a8fa30e2c24044e187821cba268c4d10b6613823e7c25b0ef11f3628984b50afe0f523e5c291040e1f263be852e8a0316cc28047c784ca1a12385c70b00291f16190846b08c51f0e2fb873700dd0c6e18d83be8afb16bc2be46d78dae179400a47c184b61cca3dfc13b01d11ef609d83be8f770f9c3dcc49b0e611ede13787928f6b1e3c27a47b383b21a123d8c4650e5a0f9c24987308a3314642df84d48a93017416a84c50b6615223d7c49d0e551eb61cb83448f570f741a345898b5e1622290c4bb0a4116f62df85bc8ad716bc2b547a988a21e9e0c283e08a2f12ec28b47a581ba143e28785b709ad1e8e25b8514897b1684231404d80ba013426185b109791e861f0845f0449133629e84ad80ba12b4266479f82a608223cec16104111e6e0ad82088ac707dc240820b0efe16e225bc4b70ac51e660fb820a8f2f0f040ab818507a20f843cac5790b0b16fc2c24793846207640c2829104421e46296878f8b7e14623c6c5af0a61129e000805d094616cc26244a58002129c252478b8a261e262cf857e8f0f07d41054533897614ca3c2c5b70ab91e0e00082d5094a16b42a54781872e1212170c2e107451dfe25885108efb16dc287433f8db21b9436f82a706690cde19b8453067d10f60c4843d07c11dee11582330c29) (ReplayFast.packedGroup 6 0xf3c1a983df058a01d41d583ad08820ba42a448f5897a1432478c321065602d436c835f067d239e1f688e891bf237c36940b5816a1bac23288e18dca0f9c3d5c4930dd102d63d586df08d61b941f486d90dce11bc34d80b50dd2239c32e845504b61b4c37086b7057223823d5c0b50dd21eac4788485072e23ce24c86e291e31a6c23686e511df120c411c3db06851eae05a86e90f5602c44778618816b239c32e87ab010a0f9c1f686e50db211b4235869b0dbe02d4058863d0c32011c132825b0cfa1b4c0ab823d02420764370819f06ce208a477c8e70cba115422886b70dce1b8411a80c511db061421d8225119a0f82473c3eb07de1b94374846508da1bac34d825b11cd23ae24e86e291d3126c37448e789361b4a472c12301b51f4e15c87d291c715542c647ab8f561b7c23586e508de1a6c23386eb08aa096c36983eb0cba0fa437086e70db20f9c35b82b90dd22386139843b0462233a46fc49b07ce1ba246ec5310521236e12d86d283c708f40f186d68f571eac37284650dd61eb4371846d0d36096c24e86d291b30e4c1a247ab8f561a6c23486eb0f5a0f9c1f586e70dd2197446c86d30d6e097c11681850cfa054c0ee819909ea161421d87a891b3127c37148d787ce235624c86e88f571eac10a4887892a1b8a29cc321064a0f8c251853905751a86350823711151ffe0fa82730445111e153846b07820db415c883f0aba156c2b085850a860f7c22382c48fdf1df43c287fe899b11ac11d815b099a117c22e87ef04191336235815b110d10f60c2855b0aca161425d843d07c6036c45180c50182133415d48d387de234624c8778919f061440883e5119b154428e48cb804e0ada464c39506320efa463c32706521e0a0d7c1af028d231606180bf094d230e0ab81dd0822211a306c1571016211c27a84550c191f4e461845f08ba20443e983529187061411883e30b1e16342908555102211841a948c184b218f2426c3b9077e0e941888353109a0b2245fc79f02a6144c25a8808917b106439048bb879e117419a4815847a024409088148fa7155428f455d86c21f4a14bc36d052e0a6414a869f0aba144245cc235047a1ae245bc36110b122d6192833a9167080c19284ec9163071c0e0819884f707f4060827a915f11741f145018a960f1425244c58a021312456c57b0f0a0ac40ae881a8b2f0b542cb48ab86460cd2406c80d0bbd224644088910a91010e02180e0915310e41ef45f3844217cc11148a7824a12ca452c03b02ba067a156c2ad083909ee13d822291431d3c00980090022167a35ec8a10d79228e020811f01c110ce2158433113d2286213842f113f1d2c00980090022005235ec7710e8610a400980090d79224e2158892913b1a542138690913707dc341489983ba078c33f46bb911e07f435d489784b6099c31f42e785ce0b9419b489584ca099c31b489388621dc21b9c33905d60cea1b8c32301e20dfc1b8837291230a6414a833a86e30c8c1b88338911f0a6414d84bc911b08040a683c5066212f2445c6690012004c008853a911311e425e440388060f0c1e8437b86460dec19c488787aa160c2c08517096e083423085108e0f0db438348858ace143c40a415580120552441c4b5033d21960a98864910300b401580dc90ff13ec0cf453582a61b5a0fcc53503f20aec10683df10fb1544289427784ea09dc259487b858e0f542a0c57b0a811ede2c183d48d431a9c350472182ae0f42094c1290242193238ec6c30026002400885948e33011c37847158ebe055c346471185420f521c1c09f0f050af61bd83830a9d09e606281fd046a143428a878f02f213743c6822506ae037413d8279030a011c02084b30a6a0af2386c1850e170f041f14707854e206a254c00909511bbe0fd820c824f010409380e08daf011c0cf41db83b601540db44af855212ba30fc0090c3d1af6008856e8d43004c00880090b21151e27f85468d0711bc04b820a8cc7104440f4001800214140d5464383521e0a30fc011002614aa306c78f102117f640887b5033112a600980110dad055600980110ae5026e04d8057055200fc0aa84a88be706042f945ab84f216aa2fbc1a5094d17ce0be88388bd711ac2ecc4110f2d174636986eb0b7f096c34d45b781ba13543c783ae8b67055c235881c8b6308c411986108b5f069c3fe41f380c207ca2d6c157033d16ae0fe8181044116a63338661094d169e0fa84f1041607ee3be851a83f307e40fd84a489e307d411144a183ea08820b3c4a1094a13c42a5841702cd16960fe87b6802b182400a45a38bfa168a2cfc60d0b3d16762e6859c8b2b17842ca45938bd2164a2c8c5dd0b21162e2fb870a8aef17e42c545758c0a15da2b9c5d10ae915be30085728a7717542b7452b8bb214ea185c5ef0a550b8e2f982e2853f0c2c14f42bd86060af215dc30305750af614b82bc85770a5c15d42e38bd60b8a009c01305c5002600482e28023004417140158e3a00522d1c7110029167e39080148b3b187c00a45958d7a00522c9c6ef0029164635080148b171c3400a45778e3200522bac643002915ce38a80148adf198c00a453b8d060052295c70700290a7614e8014895714ac25544e58a56139216ac57505a901762ba805c800315d400044d38b5a134a29ac5ad0a75128e2d984a2897316c425c41458a6a)) (q (ReplayFast.packedGroup 6 0xdc14f41cd839a073c1ff48a986460c94255853d0a9e0aec45446ef83ea11bc04b86ef0449151e290850a8593151c164493b8072218249cc3c108d60c8415c835f054e0f8c479c8f3067524c61af82b9064211ac1e082a707aa15e42c081790a8a12dc1ab82c7067624ae05d8039010a039a493c58f09fe0662492c4bd0af1013e00280af009e1b74086c10d019d248e2c2870a915f03141b288e48fab08943ea851d06ae1544457457f8afe1202443c185110d129e022803f094d01460308051019e03a222ac38f072a004a108c46d055605941ea4207840e1154108481d88da058440e491d92361a6411a8658923708bc11d865a81b319c4357822d0d9503561f783f1123624e449583eb1262035424c892481ab10ec493882b0572161c2c6857b0a8a155406a8923123a0bdc06c491d872e124c48e40d985720d9c1e08885058e0c4406c835906ae0e9422983b7079e0e5c206891c81ab0d9c23582a701a924e636782330e0124de0bc83528b770f042dd493584360f8a499c2a505561e0a484c2a708d60f5206ac5870b1a1e142aa855d01aa214a3bdc9090ef6186a498c6fd04661b2a497c633045e1b42496c79507bd24ae37f82330d9915361ab84398aaa15321fec43903520ff2494c321071602443fb49278df208cc36349258d9208cc37d49238d8a08cc37b484d8aaa1602114c84d0451248620881610fae200a48fc091088d22ee24085b90abe15f445d47c588d61f1217cc347068a0be415b491d8da208cc381491b8de208cc35f4919810a052410a491791c60d5a48ac46908ca1aba489c4990d9d1dee3bd861692171c0411c86b29213242448586b8921308e448449118d9e08bc359490f89321bea486c1fd04fa08a2485c69d045e186a484c77b0d31024e049803d01c1241e02980e88043039401080e8920b241432f82390c21241611b823b0c35240e480865f0456196a480c237045a1ae247fc38b116d12a61b684a891fb1db447dc4930ed523e624c870091ef0274047862682ab191c0aa4377808e0dbc070408381060dda424c46f10911b6636c822491e30cec22e83ce8a030f0c280410d81d6043407341c1868a0d0c04282a10f9a08420dec1c1037a0f82470c15b07b1237e45783528f4b20440c2845f07c10eb61b080c503ea025c3d2868281430eb405086e68dc306040be84a68db3065406e42f785420d0a050c2f70d6e061405082350db21b84443c0c506ce0ae43ea835708c21174112884d919a0f8a3eac5710ada14842a8822508be0f8a3d5c407029a1e0a32ec0c50572214a044c089012a128a050c0a10db20bde17b86eb07da1eaa143c111050d028605083ad875a19722a0c3cf0a820b121d6c2f70dd6124c1d6463d8b0e1e1419a40b5830a202416183e28143186437086e705ee1bac3ea82b905820bdc37580a10dbe221c0c7813b0c7a0e3c05a80eb068e0094029806100f20afc1de40b58d6e061405a808501621a6c11681f5041614343c78585102212241f2463d8d6e061405a83bf068a0d0c04280b1015e0bcc34d82b7045a07d41f3820b0dd2143421d858507c9028615c86b7030a0bdc375832106be237c371813b11c20de41c5884d077218f401c80eb0f7e028408980ce91c30ae416082f70dd623841e583c111e20f8c479c5510ac123ae11c808f024220b441948e9881a1102254c2a709511f5624b86d283c71f540f148d7817600e446b4829887620a2415c43b1055239e3be883291bf0bdc24a86ea91af045c074447781d203ac04080ce88eb11d423b48d586420d4a442c2c507be21ae2c2853e90c302ec074447788ee15223cdc35308ba0f7a36ec0af068e009407345e383b20a422ecc0971109174604784de8883056c40142f788821b4c17b88ea899b0f0426645bf83ea1e6a266c5690ada15ec2a1855107aa0b1c0ca83e288830bdc37186b710c21b9c26685d105ee1b8c22081850dc20bdc37180b50782176437483ed0db20ae41b183e30b1e163428b855506a6118412d879b0d35133617b86b70dc6133432e822d0b7d176617b88f28ba31974266c3ef11a9110646b86e487230e1419fc32106720d4c17dc7850ad10bde17d825f0cfa133437280b50d6e1b9c17b83f107da1974374843b0bb10bde37384cd0dca0bdc36f86e106420bec05a85e30daa1b6c36c835f07220a9c200848504be0de433e833f08361102266c2f70dbe0bec05a825b04c2097c373869b0c7a19f404e83e707d61ba432e81dd02a61adc0fa8185045a217217bc2fb0d6e11fc14483970ba20bdc30c822f03ea097c05a848506861eb420082a107b6021410586e50a26120e3c4880e85ef0e5c09d83bf090a0d0c3d682f707b60b344654427812e169a1c8c3c1064202d41af84cd054e0de41e787d906690bee373839109060bec36f86e108021b4c47386d9099a1b9421388e88daf13ec36b44cd86be0ae419080b507820a9c1e785790b0205e42a28353058a0e9418883b685f70e44369839706861eb41ed82fb004e239c15b439187221e0436f439191be0e4436944a9812e1332087c10f057d11062b087890a86156c2c2817907820ae41e7835307be01d41fb844110d50eb61f786e887231b8419086e5016a1b742f186d50db61214373837907360e441e088e711e212a436c855b0ac20fd4153835f057205e42c285430f12) (ReplayFast.packedGroup 6 0x250437e846d02b60f041ea85790f1e1614246822506a21c324a0c3e7128125fe481865f0d721be41d486ff030a126443187010a3a147c2a8855511be25161f686f091bf0d8c15c88de87a70f4c22883d8891b0f042c284bd091a260a334c71f08e2223a20ec2e908390ac624e865f09321bdc38083ed0df21bc4334897e813f11bc04f82b11289262613382690cf1261e05480e4930b0c944244983830a21d24bac1850d11165e0ae8974883b165c20e4981830a16ea07cc0f9066925fe24c87010dfe0ae439f84cd12fb0f9c37e497b813a1e1a113c02d005e089a4bcc2690d1d25de1108223018e1b824bac2b107a925ce34882a70d091ade13982710d6d25c617c8029068d25be0b08206903311ac40c496d89321cc24b5c03301cd0e8605583a08f4707dc3d14969829224c24b3c2530cf12596236880492c7056c498496189321a524afc1a3028d25661e0883690d721ac1634951865201ec1ab48f386420a9c479882a923f0fac1f7876710561daa465c3c108c720ac2a88462872311bc04e839090cf1264359485982d205bc2d14821815a0852266c46b09991e8e47a88048e9f0f9c3b544cd854e13323a5c07102551d1e15c86448e870e1404e8858898b13140d5473f8752235239dc49d0e491cde24b876c8e4b126c3b546f5892a1c0a361c21502de0be2024c2c700ea0122353c69704ba195215ac311058907be15a81ee826f04dc096806e8d43002400880130add19a6334835d06d21ca2334c75106c61c9a323c49b0d9d18963e287d902690e763a9839d0c91078e0a981e2826b0db409a45f1872e1132288c72f06ce1d82268c85510ca195a22ac3db09090196032845480130194004401180ca0042009c0650025079603281e480df019403740278686009c1a2444d86860d143f288ca887b137406e44378f461a0a216c2490141109e03e80f309a20332186c49b0ee90c2624d877085bf126c3ac42d789361d8a0aac82107a904d6153851080db0fbc3ba406580ca055416b873b00ca10b4213874f00da1d1c0328309061a189416f874307e21c9424c873f026a191c48f87810e6d10d62bd881c85bf0fac03642d7884e1d3c0368065088a0b7c16b825f07d610d2213c49300c90c3e41587950f890bfe062842680db01b433442dd85720d4a0f8c18510ed055624d86f480db055403686f482ab07c435382dd05be0b5c17f825902a90bfe21b86250e761b0c17f84330e8d0bfe21b8625089a1cdc048830f0e760d8436180650be20bfc184830d0e4a0fa41de83b70e8e1d0c08b837908d60f0421e88b6889b0c3c0328309061a0edc1cb84930e9d10de21b830f861e1cfa0f8c06500da1bd40f8823b089907c603686f500ca07c4226c625085b10dc4a8430f893201920f8c0650d8607d43a3873b08660314476872507820fa43a1406d8936019603286f500da1cfc0f884370c4907c63a583ed0e4a1d1c39d83ef0cd210cc361406d8e96019437a83ed0e4a1d1c1f7866912b21d0c24a874f0e760ae4361818510ce248c28640658e960fbc361874b061e0c24216874707da1c9422681d10cd201944ac8743061a09cc0c2849d0e7e1cec15c870b0b1e0ef4299811705210196144874b05ba0b7c16b83ef0d42019424b874e80cb10b43a5806d00ca0c24187844d04ca07c24acc3e70e9513060a982068097012c26084b2927b0614113486784b616fc353468983fa24f221bc13b10cd10b63a5842d07ce1d0a216c95908020b7c16b83cb085a1a2421b49558af61f12344c6c30e8e1a244af895504b6076437a495f8d4e11b411681f507752556361868904b61bd41188954908f11b41168846885b25643a582dd084a10b24aec15b045a066a3eec3c105721f743e24953845a218a216c2dd085a10043a3895d0d4e095c4a9495d8882160c28b85bf0d8525664ac866892b708ac0fa8273044125661f7874a92af04843c8495584e61832170c22d05c1254e24b86f48ff3056c220878b10090eee0ad87f9088104d609a839d0775254624c873e929f07d41158208929b041c06d494b88661cc24a4c7b51015251e3b7815b0d61240624986b28a1f143c06d427792021a74118869883f30f0411b819f114a01040fc8276928b0cec3d1861e90db19d443686b285a7124c24b8700806f00dc169494383ea1e324a0c8f90df524fe24a8776927b09f4110471d87260e7c38e48ad8a1e081a04ac095115924ce24a86d091e3106415388ba90631e1441844eb883211c4240415984e61b2a0a5c15902961292095c4eb025523a624d877891bb13e446e48c788a20f8a05ac22d02b611b41e081f5030a089428d851d0af612d42a880b507a922861e081850c3e21f41f1442d885a108445048c5870a0274190835d109114e614c8538913b08b444e47d384621f4a213c22f084d22fe23488e8888311b422045bf845a16fa30fc46d0c3d22f611c889a887b08d421e46d9846a1b6229cc45d0a712236235888c8be708d42f948bb88ce22ea44ec1f5117d0a5614a8932906311bc418489388d623c20f1c23903c51b8601786e0884f11bc213447d805a23121b8c47d06e11bbe11786ee8bb308ec2ec48878532231a2d4c5d30b510eb611783ac8cbb0d7c32e45bf88da16fa41bc4651179187e1168836886708d44434425884a10ca1ffc89311390a7e344861e806f))) (q (q (ReplayFast.packedGroup 6 0x1c1c0c88290808b1acc355882b057221aa011c08b052e064c1d9802307ce011435f872d0e5e09cc43181fb0b7d01162378205076203ec30187450e2e1dbc4a386cd054e16fc3fd827303ea1f3428685150a261dfc22e83c507861e3c29184b7096a1e2429887ff12b623840c08045013e1a4a022c2a708de07642d6841b05220114080812b0a92027422f40fb88de03ec13988630a361df42df894f0f0e134404e82690c9d03ee23786cb02b60a9c1e083d50b06145c1038805013a028412a863a80470ecc26f83e7052e022c0c981c30d621cbc3b786cd04e61d84011865101f6099434940fb86be0c84153846b03b2055c140840107b2160c2c08533096e0a4407d8818850312141bc8251066a02842ad856503fa1e3c29984ff04460a4446b819e8387064c281827303861a8c39687c704c707640ab893503fa0a020e1c19303861abc3af835f0572094413280a10d2207640c285a503fa209408b893b0fa9070e0c28273032611ac15383c109a6098c12980a108f207f4344851b0a3a14942bd84ed1166154412087c507aa165c14c870d1306070c1fc814d00620002131c67904c61a32281c6990d7e1b2c363893102ae099433d44df87660f9c14b861504ca184c31081930c5a11ac15386170c5e134e1e081d902ae055440543b3852e064c1d9849b08de1b3c3ba827303ea218c28d877d0f0e1e7c065c09d0d2a09a4329409f84a6028412082430356041403e850309a61294065835f013d117e1bf833c87670a5c3dc81930c8e09cc24d86b30eea09443b180a106be0ae40fe83b2889f126c35943fb893618c21f0c0470ace1764289828f11050a5e1bb84970eca0a5c319867707da1ccc36883b588661dda14bc37707da0a5a1d9c7d3090e233a14bc49706ee19dc14b87330eca0f9c3b989630eed0a5e3b286b507ce0fb43b986d10eee1ccc0c282639262246449c4177808e0a5a099c4330d95008e09980a908be261c10a8263004605dc029800f00c2033a119c11b114d058e023819c803f015c0b1803d003e1eda0c9c2890326049e11e8233024d0dde24b88e8836b0a9c1e085250af606d4120422b890e0f7a0c9c49b05120ddc0c9842707de08aa0c9c49b092e064c1f783f107d601b436787630ef21cc43b8837b854e085e1af89310292094410a844f0141064e24d849707c20ed41d9837b07da0f9c10b83fb054e0d7c498814904a20854050808508f2064a1bbc37707de18c222fc133015203aa07cc3cf1126117c22e80f9048506d63e281b507a908ae359822b0d9d1166357822b0d95113e042847903fa1682213c90304ee196210bc6bf046219920c9c9390b42064c10b865a87f71b2c118867087c31b341188672876b19dc11886d087671b3c118867486f71b1c118866c86ef16c430b40fb81f60cd216ec32106be0b721b5c35f0572214c47183e484ff0f04390408b893a022c392866e81171274144818b0c560cac04586ad047a0dac1bb868f03b2125c3b682670c9a04a4148853109b2205413f872a86ef099439b436b85121274195808b0d5a09c437182510e6d0d460fe80a0857b0fbc3b5428184a2028213fc49b02df0fb43b5416982de05a400a412781aa196a08ec44f1075022e1a886fb0dea0d441d9808a819b07141f0408b86a20dec380842706a20dec380811d03161bec15e86f708de186c1b580970bce1bcc1fd863f04aa1b4c0fb827d04fe0a04106851509ba12dc09384b309a6022c1da83771289022e2378097011622dc06680dd07da1c621fdc70106d6025c1c2883109ae137c4a2411d83160d4437d82bd023a0ece1bd8701084e1c040ad897c86f70d4448742bd8c36081424c890507de242a08ec3510dee11bc0c5861b0df60dac04b86ed0de612642b3850d0a2a148c2de84dd096e0dec08e83b5070a0ecc06d863f04aa1b4c23c81f70ffa090c24883fb020a01f415e411d8316186c38086fb023a109e1f7865e823b159c28a84b706d6025c19b846f116e0fb437882a906721164230837b09ba1434291878f0dda1bcc09388270bb2011c31f811d01ba17cc12a842704861b4a1a8c351093a1d4a1a8c18b093a126c1a8474f847207640a982910f9220ca1a8c74f06a103ce191832501e525e61f7866e86a31dac315876707de19bc2548350929325e432648318efa20c2177c2eb05de0f4a3e6c7cd129d1b8602286e0926b2524408418b83161bec158872587de1c922a6c2b9078213b42a68587126923e605182148d870fc40b844e5816205c610a81710d850af607984e50579062e158849d07de23e20a0c1410315022e0458984916b11bc04588b4891b099c31d42b1891a0ac44c586ad01621bec24d876b12e30f9c4b8498b85621b2437d866f046209cc24d876910c6146c3be85bf0e9e1d9a4bfc2b9119d230e0a98198891b0ac437d873705621d4c37d866f0d9208c4139875d09361dac3b488c30d5a099434783e7091a1d9a461c23108de07d4431851b0efa1e7c34782690c9a0274105448d82ae11ac46189310ed60d461f6872a85630ac424e83510d3a02c41a3848d09321c044b8c3ed128325c410a448d87ba08521a8c49d0d7225fc0fa89030df2197c37f8185128202144c5846d0c3e2284286878f091a0d44112498b8dfa12641f387009283127432f86b90dfe0614158897f03ea240c37c83470542) (ReplayFast.packedGroup 6 0x62c3ba87770e8a1c5c366825504e607d42df87810ca21d842868513080210ac3c785070d2613c40ed81d9019206dc02b897684eb125c0eb81df03f2089c144818b0782126c13a86750cee196c13d8781085210ac20f888b04d602ac46c427b872e11b412984d10f02253c20085130f120bdc1eb42758512109c1e0818b02b609ec0ad83c104ea0a062df81fb12a509ee13982758da20e5c0c0422785121abc0c584970d6a0e5c113826387e21132113c4970d6a1ac4144818b084e196434c8273030a126c35986ab044e1a6c344851d0aa226041f686a2844f259c3c081d9080218320fcc227004607e411bc3e705bd07e601186c50eaa07e41398023046716fc286878f12a61d5a113c1d700461aa20efc1d703be185424b8633044e0f9c1fd42278fc6008c31383970c5e18b40c7886f046e085e1e0818083c70f042a3881083af075c14481e3042e125c0c580b10f5a19dc05886c2842f075c0f18289031e0ac405882170f5a0dda10bc0b112e1078e01181e303f319ac1f782de83c71b141398231092e1d6c3ab849b0eb20f9c3aa826304ca1a2a0ebc1d703bf18441f783fa83af18bc24b86330c2e08c413983fb07ce18b413182650c250756018802f07c5070e20b83ce838308f411c8658836b1b5423c86ba833b09540c9c2530c6d023619088a8803f023400f414b88d6052a080c4050201032e1ae80ca83230d7439f418188da07020bbc2271001007e155801e82970d7c479412b85361402092c35d0721046e23683ba820311ec1fe40fb846e1e7a079c46b0b2d032e2378742813f056c423404584a2259a015c02b0e95008e01183eb0046011424d83ef0ee1011601183ef061a011407d8022808b027c0228193054e032c3f785690c8e197416b40cb854e11ac1fd82d706420d7c498816101e6028423c81f71196032c2d040f386be11ac12a82530c6e1a5404e88f2808b008c02283ef0619011604f802301e60fbc011804501f7126c1f88730808b064c16b836d008a03ec062865d0ae2148412883af014103ee1b6846b0d9e123404888f2808b0ae419082a708d61acc022882b11e6034c48b40f380460fbc011809f07e2126c35986310e621b3c1bd8762813f0ddc1f78022811707d4341408986be2062011c02307ce0222011c023052e064c338808b013e196404b80f30a2a12dc24d867507da19941b688190cd903ce45e85670142094c268409f8116008c338829701120fb412886650142099c31a865b0ce6099432b83c103fa0244090827108f20a9c2358193003e06d4297851b052209ec34483af03be07540c380bd0b51022e01182970c22196c338846b011219cc1f683c10cca0a9c04586590f9a134412980a1013e09a431a409f88f2008c32d81f5032602743cc850d097a0c84336408b854e196c10b866c81131fac011c02307d2008c1f68297032602240508271011611bc0fb830902b6126c40287750a1a1e3c40886ce8117022c227408984aa022404f849b04a61a5204fc09f02a602741038513096a054c0ec849b0eea202c367408b81e6099404540f381420c240ec827102ae126c36781fd126a1dd2044c251089d008e07d87bb01f60a5c044802302560284080864501e609a434240f383261cb40ad85670a1a148c23c827103ee090412185ed0e46025c237874f034a046c09284c909c603cc27087a282030a5c0448193004603ec396815b0ace1434291812b014211e413881f70482090c24d85130f1217b4391809708fe048407681010f96075c0f084ad0b32056c237872f07821fe41ea83f9055904ae07d82970046095432281210202094c342410181f6064c01180890e5a056c2b38513096a14340bc809708de07643a7848b091209d40ad85ed0e0a1c8c04b846f03261cbc452819f033207e4020817f06420d8423e835481f70a5c0448023012e11bc0c9836d0952011c07d83e7020202840fb88450242193c134802303260a5c04480fb07ce13441f0410184aa193c12984d111d503ee023836d012e11bc102817701f602840fb8479113609c4422850d0a2a144c29184dd096a090c44080dd093601f43a4877507c20a3c0ce814b030608ca07dc25504a603ec32981e30c6d03ee023836d08de23ac0a9808b89361a52044c023052e064c044808b01f30f9c227408b87ce1ee4133825104ca0284045809f8936194a045c2710242205426c849b0a62178c34a408980460a5c0c980fb01121a8c12880a104e20944050826704ca1914342812103b20a44296878f0d7e07f4408872e81130a5c0c9832b013e1f843578101014209c423c86a50bb61a7c222847f0112262407c8638811309c423c82a7008e0db40c9808b076207640ab85ad09ea13dc27e84f90f0a15ec2a285310e0e0f641658291111a022420d81250ab20c5a07cc2a7008e0db414480f50122205413584d509ae136c0d885230f0a15ec2a1833b06e203e41658461083a0fe41204101854e0db412a86390122205426b87850af60cdc3f38892813f09440508271020204ac23582a7013e099c44a84d30ca10406080812b84ce09943278691024220540ec84b08203099c132863b054e0db4048881509ae1e142bd88190e2a206a07dc7b90046191c2278309052e064c24d82510142027c1338652813f09cc0908091102a135426b84d90f1e1e142bd85310d12)) (q (ReplayFast.packedGroup 6 0x1bf41f6870104d6161c2bd85b304ca19fa051c6fd0de2028c37c821512d21bfa051c0850dfa0a4437c86ff02961c0204dc6b90df21bfc2f386f30dda0f9c380843b07d21bc41f582b906be197c0c283e506d6163c2c3858d0176031c29487850aaa0b741d58139010a02a405180ad0c7e164c09f82d30e06094413286d30cfe09f40fe84790136090425281a90a960e2420a82a300b60b9c2634139842a039407381730272014a148c6b90df21bfc1f783ed0cbe1bc40c28938851f0ea41ac428d82a607d4116818510b6201a145c67f113214d2139c4330df109c640e826f8f2a20aa135c6ff03e21ae2131c4930e0508f63ec808884730e5c1a1418183ba060211bc5850f1e10ec0c287a0821b0434073422b806a25aa111c0b101d5085e2b8858f0f350806491853e83c311a42368772839710640e0c161100504ae095878683270de40c941bb8122119c47f41b783fa06620d2c1a50395045e239811683332044466870c832707dc42441898dc609bc364418182ae0662081c1031299050e04482fb05b904ae062850e82530c0c46a8738824308042d740ff81fe04ac1ea87ab079d045e0fb88f50fe903fe1be88aa81f7002c001859c812708841118189030e20e2011c02301260fb439d40f7892a19ba011c09307d2024c1f88022805703142d340238936024c07b80fb004600ac11c820507da21b43ac87710eea0e5c10b40fb812603ec24d83ed0d6503ee07d809301ee00ac070826704a209941f680a109361dd433a86cf0ca61a5409085a481f7024c1f6823c81ef024c1f6837681bf2334415409381260fbc0db809301be1cec070c3eb0209037e04983ef0479024e0db8093046e0f9c11e80b3872e208c3c0409381f606dc0158193014204a40e0802301261994351872d0e4e056c24e872b072e085c39740938046024c33587f307620a62049c1290382011c04980ff093a1ab43b3815b08da03dc47581d91291024e02382630252008c0e084790326024c1cb827306ce037c08b8121051e23241df831101c203dc0a1864f01660adc1a140f782b621fc14640e18d5e1ac414582b9059216b206fc4790046024c1cb827306ce011c22280df03ee03dc3b782b90286021442280e108a2114c26a81790b0a08ac1a94143869223643f28781083e1a8207bc397008e056c138882f030202141e088d90d2610943c040df85121abc138898901ee09aa049c0470d521d543a887350e1207dc0ad828d06ce143428a85130a46137425a8241033e066c0dd81e1051e050c049847d01bd0a360ad89648517262431c42738ebe1aac3b0815b042d098e39d87eb0252070423c8047047a0e5c16b836709361acc3b886070e9221b40fb818108da20141e183c50a1a1454289852309ba12d4120819f03760a4414780c301bd08f624d8262825304a43328729047a09943d9423d84ce1afc4ab8644825309cc3f9823d008e099c094849d0ece09c4132868e84f707f43c6427384e60ec4093826704ca0a640238275024209ec14584330f220764349428b8d9609c433d427b8ebe09c434642758c9618ec219865084e709cc011872684e7008c3358755047a011c132868b04e20484133864884e3076446e85ac84c7008c3ac4193832617c43d7819304a217c412a812901fe070424e866f0d5a1d9c326804702b607e6047829683270944011866b0d5209d439340fb836e00ac13880a103260fac01581b704e202840c9827301f61b2424f83e70d9d03ee01581b704e202841288273032607e434c83e701f61b3211bc3e70e7507e601182368327064c011849b044e04140fc422787de1d620fcc3ef093a1daa0c9c49d0046064c39385f10e55064e128828d024e098c13d822704aa011c0fc819306ce023c14b825310c909d63aa815b04e909ee24e825104c6008c145828d024e09cc42a827504aa0a64023827b06ce0a5c047863a853317c43374297905a081a13dc0470ebe192c23685ad011e239c27b42758cd61f843a8804706ce0954475864884c709cc34c422784a6195a0fcc2530d19077e25c8557062d03fe07f872b01fe0d9439441d78e561d7436484330ed1049e1448126836f125c0eb81b70ced075e24b802b0da21ccc0cbc3b50ec9056605b80a7002903fe1b783670eb903e621d83de80fb07dc050402b80560fac015807d07ce0c3203ec1d703be07e401580f90512062c03e83e907ce03ee3f583cb09361b3c398876304e606144a982b90a3614743be8551118e03ea03ec02b092e126c1f38778805707e414481df0316125c03e877300560414338402b80fa1dbc0eb81df03f2089c03e82890316125c3b986cb03ea11640ac83b10936254c184851b0efa149413180a108f2090c120802b01ef10ac3c0402b92a6147425a851b0efa06140fa87410d2221940ec8793034a081c0cb80ff01ee00aa07dc1f501f60ffc3c042638f02094c20f88650d7a081c04288d880fb077c0fc8289031601f408281b787de0dda082c39704c501f60eb81df03f2089c24b82750ce60a24213849b02b611b4144818b036e028435b847903ee2014286878f0a46203412182410eea1ddc3668397094213c403e810502fa11b40ad88050a1a1e3c2d587450efe14c428984b503ee223c0c083c305221f7c0cf811704f60c6c397429183b20784262427b807e1b820dbc15b0512) (ReplayFast.packedGroup 6 0x6360ba86b1031a0fbc339815b032a1b9c0fb81a10ca211b40d682090a2a12dc26e80230dfe11142e888170c5e012413e86cc835b05d435883ef0ce608b436641a180461bfc24a82610eed065601186ff049624fa0c6c3e70edd05de1b7804703f105d60ba80b2805300a41ee82cf05f105d612d877701b605d43178445048a1b9c12d877708e6095c34982590ca21b341f383ed0ec21dbc397827d00920e2c1af88f082eb0914373825b0eee11cc12b869304b21944366817507de19cc3b083ed018a1cbc288804707ce1dbc20c89290eae16dc042894082eb08d41f78672828308f4331410389261dda06ec4990ee9036e24987748167008c37f40718e060176249824e809b048c0fc4019818a025c0fa855b0aca1e3c0bc85170976250c1128853041a037406d8103038a1b6400c8071009a017415c84f3028102ae0fb888880cb11940598958809f11e412187fd01da03bc2fb4049809e02ac009804907ce1d52024c66b00921aa43ab83ed0e4e1d4436289810b0e15ec03240f784b61d6a064c11100430084483406584ae096c34589590eb5012633582330d89004e1f383ed004a021405780a50162004c32d86cd0d8e1a642ca86cb08da04fc1e080490da211c424a86c90276232415b834306f2019406380c90cf5031e41b80b3883215fa024c6cd0d960f0435f82b90d82177c2f8825f089a1b2433d871d06c60ea41fa824b00fa0652009c3e707da009405280af010a06841a1837900921dbc33985750d6208b430f81f50a1a1dfc3c785230b721284278817b017602cc12f839f072605d40098147035e068c3fe80a081671dbc358846d0eee02cc23887bf0902014c20c885f0d2501261f383ed004a06841a180a5015e02140fd83c100921aac2c886a30cb20ae44c085870b1a15ec2aa80c701ee1ad409d8065106e19e4064c85f03d6108402982930f7e091c0e68286818f04fc35285db072e097c1cf83930d5a19e400983630752055c1fa828f074e0d4c0638453052a0f52024c3c103ea012407b825f073e0e4c14085d30cce19b414c888b0a76199432b82b906c60ea41fa813f032901262f88395071e012439981390ced0126238846d03ea0f0414085d30cce1984336888b0a76199415c83f5027e01240bd80c902ee15a40d6858701aa0f7c15282ab110e06320d6c149035a13420bbc46d0af613b4108817683f719c4396875f0d5e03640c28953057207d428d851d0efa15441f18451041506860578085056e0d043f282f30f7a02cc07b8773092a1d9a07bc0f70e6619dc09c86b481ef03dc0d04139845a04e20d0c4950d5903de14080f6816724fc3b4402585f20d1c002802481571d6405587750166068404283e90d6619d43b8886d08da1b3c116895303f620d20d0c0b30d6619d43ba81a112a61b3a0d0c0b30d6602ac3ba851b0af60fa43b8886d068e0f042368710816702ac33a80b304b6059e24a877881671dac1f4813b01661acc0588223059e0d1a059c7710d9e0a043ba40ab8cea1cc405587630d9e1dd41f9818504b61acc4a9813701661daa09bc3a90a3a147c2a8855511bd02ae3bc876307e61dd40f786cf0e6219d430387490e3602ac1a383dd042a1acc234822d0316054c34a84950ed604ec42f805301d502ae04280b10d6611a4116895303f61e1a027c29d044e063c1f8804f07de0fac03684e505f2182436787790e621c6c3a486070ec61dc415c83c10d66245404280ab014a11c40fa8653002a04fc09b80490192059c2c785870a2e15ec276820f042205240bb8147087e101c0d184ce82cf07d423883c10572063c1ef843f03420ca4193829501aa05840b2816702ee221c2be838d10e106861e082b907be11c42768569031b121c1ad417786520c9c4438295038503260fa83c105720324063821b0f0e143428a85130f1e161425e85450f120f7c1a58327042210fc0bb829500e901260fa83c1057216ec11485870b1a1624063857b09da15142e1821106960c9c1a784a3092212fc21f8295009104de0bd818d034208a409b886085af16ec3ca880285a712543ad429d844e0fc41f7804f0ec60fac03686cf0e621d2430384e50be20be43b8844d07820ae4359876b010a02941cf839303ea0d8c1d48015113e04fc1fa819504be1a520cac46d02c2035410782a5055614344438936814f029c0b84011850218b2004c2e300260024008829d068505060ca81408597082410381f7011e1b4c12a863e859302cc15642b191de1212156c6fb0537126412742858642103423482a7103e0d7c2bc85830b0222ec25e8517096e0e1c1be83c3078a083c45a838282ab0f04153846b02aa2022139c08f115d093e38083ef050a1bfc32f87010de20f9c37e82730df2197c34e815b08da1ae42138433030a260430d824f0b1d09ce04d861b04e61ae2148c5bb1096066a142c3ed0e0109ae236879c849f07d428b852109fe20d4112892b0335062e15c818503ea082428685130f1e161425a8811044a0f8c40482850506031c1e484a682e70f0449684408273187c2898789096a056c23683c11142202416183d481ab11b43ed40ad874a2352054c0d51172197a051c24f0c7d026e04d86f70162028c4b887008147028c1314025804a0432051c09b0dee02c43d6818a8137062c04d80a301521c0c1f682d28153028c37f83f10cbe)))) (q (q (q (ReplayFast.packedGroup 6 0xf04395883f0eb9001e056811d09260504315876b07da001c3a981490d91001e00380b1042a05ac17c41498eba1dac1f6872b015a17ec387873d02920f9c3b3414986be119c0c282b90782260426687dd12720a9c2c3841712a21e142bd80f301fd04760a0862b023a23e441085a2823b02b4249811d0ece02b43b583ed006e1cac3ae82b902921064347816d04ae093433786fb01421b240c48231036d05263ae876b006e0fb439580ad08ca052416b86c90ed600dc0c28978832b08d44ba418d871623c20a0c0ad09261dac1f683ef028105d624980ac8283075c337411d815a11fc1f388fc815b02b401186fa815b1db4056825b0d59013e090804e821b077446140ad815a1db2083c22d0d91037606283ae815b037401b86c907d21d9c05680230df60a04082c27d01f7092c05040dd80461bec12f868f0bf61c3c39e872b006e1b243ae82b901ba19bc1168153030a062c22883e30b1e14841258689014103761f583ef123e1d9c3b584350b0d02b61f8866e80e70ae4429884d0f8901be23681c080d30cac3ac80bb0ec61b3c0628631006a1b7410e821f043200dc1f583f10ee20be439884e50b760214359858f08da145c1054067840a0f2c43686750e92181c03384a900bd019e33a83c1045a08141e5886d08de1d243038067106a04e428685130f1e12d43c480f30095019e33a85bf0a1a019c289404b830a08b40fa822512a6041c405895d037e01cc02540678cea1e3c4a98585130607240c2822d03ea089408383c1040a0f2c436846f0e92181c38d84b50f12202c4ae844107aa0cc403982ed08ea12f202fc185078208b40fa846f012e1bbc41a88a110ba0314060850d0a260aec2c284b50a7a06f44ae8041095900d602486308007000c0f24033800601ba00ac08f11c900361d2849080170e2c233809d0016083c28a877f096e16e408e84808017116c23087f680070034001800b00d2005406e800d0006002c1f5857700ce0414249859e802b0034001800b0aee0034001800b015a017c00a83ed061600d401987bf0b3a14ec2f08433006d017e006800b000600d401980ad0f7e167429d85e100be0c2c01b84330aed017e0568003001a002c29d83e90ade00dc2f0800d0016000c01a80330f7e167411a805e81bb0fbc30440698b46037424c860880cf003400580030b1600cc01a80230bd21efc1f880fb0bde0fac01b8601088e025c04885dd04b215ca02fc5e1030a21dc2c784ff0a4201a4033805f001a000c00581810d1214ac12385e481bb1784034806700be00cc00583ef0baa03743e1803707da17bc0a085dd0bf210cc2e680b10219050601b83ef0baa002c2f0803302820f9c0868601010a04e20a0c3ef0baa050401b40dd8c0a0fb42f780dd07de17542f0818507ce180449c85f881bb02141f785d5001a178411580dc8283178400680dd81f610cc2fc40db84d61e2c40e40b3808e2022056c00d0016000c011859280db18c433a876312961b3a01bc0370d2603743b480b300461bfc09d825f04ba1ddc328806d01b60de41c583bf0eae02b4057834305e60b3415b40db80da1dbc0ba86b100461bfc01b869301ba1da405982470dce07dc12f877708d20974328813b01a2036c22283ef07da07ac339872f0526251c1368049013a0a9c43c80d50a2a117425b833c81b7008c37f80370d26097c06d877680db008c37f80370d26097c0364037806e0654036c77707ce036a01bc1750d621dbc0b0803702821d5c04e86510362008c37f8761032a1ddc20c82490dce07dc239806d0ce61b3411685bf031a144c199848280db05d435887450e2e180c1f8806d050a1cba0cac1750d6200dc0a08757013a194401182610dfd050601b8085015b02cc06e876900461bfc09d819501d60d1c1678024806f06c406e87690166008c37f813b02ea1ac4056876f08da058401b87570d9a07d410785130f1205043bb841908ae203c1bc82f682830e5c11c85f1059a0efa01bc0b301ba1da401186ff02ea1ac4056876f02c211b40d881ad0eea10443b081410e5e0fc433981dd0d9a08b441a850d0a261e3c25a87890aa6067c407803905421efc01b80bb0622068427841ad815a1dbc1f783ed0ce61cbc0d680890ec106b6056876f02ea1ac42b285170c3e1b32056c761015a1d5c0cac0b301ba1da401186ff02760f9c1f48775092607bc3bb8397047206541df40ad815a0fa439740ad815a0f9c3ba40ad86be0c840ba86b108de03743b480b300461bfc09d83eb0ce61b34116815303ba07d441a850d0a2a144c0bc84b7096a212419d819f06f20b0c05683b8832b0bcc22a82b6831b1064234845710821e7a081c1cf088502ce0598777020619cc1f780da820706343ba80b3020506360ca81750d6202cc3bb8469031a18bc1f686cd0e5e1e1c023851509ba1d84288884e832b18bc0ba86b1012e1d5c04280dd0ed2023c3288399068902ce05980dd0ed2063431781750d6206543ab86cd04961b9c11c87610f5a1e04062827d010a169c23683db0edd06563b081950d9a0fc4339862f02ea1ac404b846f031a1d1430183610642092c37382790f0d06862448448832b1b34397862f032a19cc02387610c5e05d41d686b0832b1d8431781750d62025c0c683eb04961dbc373808903ee10da0c6c62f02ea1ac411786cc81bb03740c683ed0e5d) (ReplayFast.packedGroup 6 0x7c41f9858f0b0e0b0429084ff0af603cc14a829784b619e214ac3cb09a2012a03dc29500f5053619086850d2225cc31e898080f719ec34a8697050a1a2c309828b0cae00dc0c286810bae0fb4342868d07ce0d7c15c8691099a24e43ee893105ba214c00d807b082e101c0a683ab04150a16309828b0cae19ec1428695006e0fb41f386850d221a3401281cd05720214450867884f3092c13c867c850b124c34b8285025d0a4621183db053e0e4c1a142858516195c12d8679093204a40b982b105090a2e01b83eb0d220fc434283ef0d2a008c33f896105161a2c148829589261a5a148c46b0cf60f04125867d0d1a07f423c832108c50a2e2498697050f04a4226402b8d22184c011867f0496098433e8637011e11b433d868d04fa08bc0154285806e1a4420084410b06145c34885bf0cf509e61f686850d1a07f4222802308f209f433f804906420d7c1f3869108d609ce2a681e280af015c02a81fd009d06a623285270a4615f42da83cf05d6120209ec43f035213a429487fc81c304f4070829284d7058406a421182520d1209ec13d052503e615c843b0922171c2e285550aa20d4c22e80f8831b0e94003414586da0632037c5bb0b1a15542c3857b0b1e145c15c83c102c207dc236806f0422083c20d840912a2075c25581a7028908f6236823c849b008c37c423d83ee248211cc2a508361502119c13b01d508c6249873284570f04484422789321dc2112c7710447124c3b94221892a1dca10fc4ef0201081e398875912721dc20fcc8170ca9028e0fc8245014507e646086d283bf094446d41db88e211e438182450dd5071e09d8292821304240e381de82e704a4242411982e6121207bc11900461bdc0ed80f683e703bc078820a83b7124c3ac411981da042e01186f681db00dc222810b009209b4362827d0dbe03b4149824b05a604ea076c10b088a0124362827d0dbe091c34583ef0cd603b40e8828d04961d6a085c10b07de19aa085c3ed0e4e189c076823b02161924124826104ba1b7c3ad87ed0d16204c28983e70f1205043aa410b8c4e03b447b8751008e03b411d82050e120ae41b383e70eaa1f840ad83c110f6081c1488297055614540c1817f023e07e421e40ed888a17d438486a9006e0fbc1f683e70cd61c9c3aa83c1043e1b7c23c825704b60964345875b0c92055c41b8419018e15e42c1878907020e342c285090ea2076c15c85bb07be060c244843f090e01240f9862701da030c08c810a816706140fe823501661ed4110421f848a1aa210ec4730ac5086e03c80068293023c0a4421986420d7c19c40ad8c42172c30e8617031618a2027c0ad009d012e056804a80bf02b402f418b815a062a00cc0ad003103fe05680fe841702b43c141df815a077a049c0ad01250236056808c841302b414a41fb815a221a0fcc0ad08f907ce056854883d702b444841e5815a0b520ebc0ad0a9d073e05684b2839702b441e41c583fa09f40c282350bf905ae05681f70a2e14a41078243048204840af80f101de190a07ac06b03e502e607a80b8829308ec0ee81530dae1302097c0230cfd03860978032815b02b43a684930e9203841f6872281c31ce4360803701c21cd4182830706060d7c16e81490ada199c2a8818507c905260708735029200da070c1c502d60384352803707de199c1f681cb039b02c401241cb8e461b0431184330e7107161f3816b82d61d220d6c18902ea06b20b5c16b015b00dc05686a50046096c37940ff88ca03fa0c5c22d03150066117801882ef08ec0bb41c184760a2a063c465018d04ae117812a837f08bc139404981a201220dec22f1285022e117808a836f04a41ce4007877a001a0d7c3b9000d06b61db800683430efc003413d827a001a097c12f000d067e1c78006827704ec0034199863a001a0c4c319000d05d61ca800682e70e6c003416d8732001a094c397000d038601b80ad81c204a43a080ad06061b04116866707de1d2441485870af62074343825f02d7124c3a64129815a0fac333822d0d8102b6056816d02520fbc3334129815a11a4183830300461bcc0b58741025205cc0ad858f0832145c343880502df091c050416b82d602b20b6c4930e9105ae24983e70e91039e2df887d130502b60b580e70e4602b43a6816d0e6a0d7c39c416d872e08e422a844c82d7039c39180ad000e0d8c39c40e78e9a0c1c18183f10cce0fb41f487490e8211b41e0817302b6039c208858f0d0e145c12988050db5038601186f2815b02b439a80e10cce0fc4056873501c2199c391814982920fac3a04149860e0c0c18083c1054e2212094c3c101cd038618281290ada1544183830307ca061436040ad8e9a03840038499015a1d2436083ef0cce05241f38740829307d4181810503310386182830700461bcc12586db0d8211e413e84910b9214844a980e10ccd041e27d810c81cf0c0c18383de815b008c1564007806e05d43b583e7020e02b4337876702d61cac0a480070d5a056c3648185016a02ec3ae8433052218ac01c80e682930524042816b0e561d9c056866f02721b220b5c17502dd041e056866f000e041c35640ad815a0fbc47d4149800e1ab20a0c469039504761e089251005003e23487d0800f00dc003866f057a0504315811d001e001c3378859042a02c404283eb0ea602b43b383f1081a)) (q (ReplayFast.packedGroup 6 0x1e1c28983eb0f1205043b8401f803e1b3a034c20301de021c194807f0ae20d5a00fc2950ca607f415d876300d2181c13e8479006a06f411786b302621e3448683f102f61cc41f583670ee2119401b80a70a9a061c1e0817102d205640a38257034600ac1208419003e04f40d481fa82631d8c28d851d0a4a15440f881a307e200dc05383eb0e6205c40b487710b7604c40ac422f811e08bc23485a6837b1d8c3bc825b0d6606f428c81bf02520fc41f5844c852b0aec0348259035e1acc11783af0a361df414a82610ef10a563fa8085092a0a520d7c6cf049202840d7827d006906be12480a104c21de412c86b304ba00ac36781f507e21cc408ec47308d20fac3b88413006e058415383c1023a09ac196832f11e105ae00381af05ea0c7a083c7010d9e0226044816b020e1dc440b873107e2019e033803682d707d4237855b0aca05e428b84950ef21d8c1d4816b0cea08b4166416b8ec60fc401b82dd0e61003e0b583cd001d022636780890ee2041c1f5803707d2156c33a87310ec61e3c0bc8585030a0b7415c8953091e0f92044c6cf0276027401b806707e21cc415387630112050c1af82b90ac20e942a182b5000d041e01183eb0cea041c11686ce820f19d404e870105a21de412f802b098200dc286878f0d9e25d408342d185a20e2c04e846f04321d8a0b5c55f0b72156c0a8816508de11cc0fb800f097a101c20b816a853b0a74168c3e90e610a7612f802b08de0fac01b86cf0cea011c44e4099855a11b438d86070812106420d8779049602840fb82610ca60a7404c827d0d9d0a7620082ad08321de412580a108f207dc0b0846d040a00dc1e087630d9e142c190827d057600d40b9891105390b3e30780c50c95041e3bc824b0dd103ae12f82cd020e00aa040c0e9010203aa00bc1851306056c2c785170a4213fc00b861e809703dc3544017802e012a166c25f0f3e00aa0f5c09111460ce41b9837f03d508e61898238858710e41a9406f864e07ec0bf806e84cb099401540118022008c30d40118c2e0044318826104b6092c12f860f0c2a186403e802b006e09f421d8629058608f431683eb07d21844310822d12fd0b0e042821111ed0046011861b04b618541258619006e0fbc308861707ce09f4008426b83ee09aa15ec77307d619da15dc0ed0eb10ac601186fc855b008c12742a984ae00aa14fc46509d50a760df808f1159065e4688677032e0fb43994197832e1b4214cc6d10e661d9433b80c507d200dc3b9829907da1de214cc185046e13d40c0429783ba054c2cd8185124d0a560b6834484e309c4399421b87ce25b2100c09b0c3504061e3810083e307f413e87fc80f70f2403d401b806e006c355412d840221ca00dc01b03e204b4359861507de196421986988037086c00d4191857213340c8421b825a0f9c359412d806e04b41f581f10436185434c865908661aaa10dc1f10876008c34e84990582006c09d86ab07d61a6415c8659030a166c249858d0d6a155414886a906d60b7405d83a501d2086c010429182520ac2145c09101110a161f8891c84e7011c0aa415d848e00aa096c1f1088a0572089c061025a044c010401b8d320a1401b80230d3a0fbc32c801b0d6a0414139401b8d5e008c34e86ab03e226042c3857b122a256400d816f805609f40b7428583e21acc0aec0230d3a00dc0ae84930d6909ce35781f100461a74355803702ba11141f7825f0092196401581ff82ae24c20aec6ab0d5e0b043598867041620ac143858712aa1aa200dc0370d5611c448083c103e21a7c2ed844507de012432c82a706be0c84498898104e605742c381ff003507c60f880230d3909e6208825384a600aa0f8c6a307da1a6435986a30d62124c35a81f108f203ea0f8c3f10cb20fa435784930d6a07c42c485c30b1e148421d81850932092c34d827d032a2434248861501760e9409d80e905a2001a00dc7850af6006a0f9c1f304f2124c32a42798512225a0f9c1f30c9d099e12f80db0055082e20881c883e718e424986550fe200dc325882b0b0e15ec40e81c984be00aa0e1c08f12dd0676123825f0dd505ae1928323041503360e480cc813311e4294816b0132048623c8243024207ca0a6c14d04c21bda0a6c261029a099c34e414d829a08141d0877a83370b2437e414d80560984133869d04aa1b4c0fb824f05921bf406d8036826b0f3c3c58786808b01144bd819c8037070c07f4017802e006c0cd412f8552082a095c185117e1e5443b402b8056053434b407b82fe1fa2015c12f052e19ec14a868d00f6023c0158123026a1a442368365025504d614c802b826a053434b812f00f6034412d802b0cf104d6097814d0d2e19ec346827900f6092c12d867d0cf209f417f81350d1509e60a68697025e01ec0b9824b0d1619f412d827d05fe19e209ac42f0521006600c8134829b124c3468695029a0fbc32b414d8d2a19ec03d803707da10cc342407b84f201ec142828b004619fc0a6829987ce25820a6c68b05321a341ae867b0cae1a442358961006e0fb40a64299870a0a56130863684f319ec309807b052a1a5401b828b0cae008c13c867e852b184c03d82850d160a2c32b80230cfe04ec01b867b0d1a10ec0c282950d220fa434282b906d60f940c6c0bb0b1a0084074855500f2063416e4295888a195c2eb83cb0782) (ReplayFast.packedGroup 6 0xdc00a87b1000618841f7866507ce1afc11a872d018a00e40a0816f0502006a01cc3c1083220dc018c7970af21e3c244893c802b0fb40248729009200541f686bf0e6600dc001862100760f2c2228023049e0fbc14382bb06c217b431086650062006c0a0825100720282024c3ed00060fbc01b8049009b03fc33b4049888a008c127803707de00ec1e5801507da000c008828703920aec026822b0b0212dc03a828b009101d633681470d8d01360b080c88093096c130801b0c76173c00c404181c604ca00ac015007700dc001816707da0f9c0c1401382a6004a00ac015007601041f684450046093c1f7866d006e199415c865b06ca031414785710976098431a81bf0191010600a83ef0ced00ee00a800307de184200ac4450046093c00180150c6600dc0e4815707da096c00d846d015900e60ab8479078211ac0c2823512ea09f40fe851b0a3a078c04a85510a72069c261401587da1114011824f006e012400d80390e66072400a82610c890056047872906ca17b41e0823b08da056c4b7850d0a2a144c02684dd096e12d43c4803b0082092c00a80cb08820f5405080c308360acc03a8537039d012601c84450046093c1f687c080731114011824f007200dc00d82c10006096c07f4039888a008c127815b006e00e40378013009101be222802301de093a024c4450046093c0e4865480730f04254823b08da056c023836f031e065c09080130b9e190432583a9057208e443d82ab01f60ae41e0846d03ee11e408d82c3081201ba009c12302ed000e1f383ef07da000a005c1410035000e00980030442002c0508013027e000c05784450072006c0a08037092a1ccc3b2867703fe09f402440398026000c05784950e661d9433b805f006d002e009813f000602bc222824902ba00e415d82450036215411080b50cca19dc31a83690832002a05ac5bf0a2a12dc24a81f90e6500e609f815d002602bc01b81cd004a006c04281f503c22154107850d0a2619a43c4803907820f4420c87330eca017c33b40398e5a17fc338818b0ebd004e09f80af01a200e40828012807302bc09f80370006111415d80390e5a19c43af8185057204dc05a80c984b6006a05ac3a9045a0494344842d0c9d00e6222813f057600dc00180af08d6096c00d81f5019208b401c8729064202d40508249118a191205ac27d08f2078a01cc15b045a258c05a813902aa02ec0428038819319b433283a9057224c4092885501de18d2001c445055a034409d8003038e09b400980c9033221a400381a10492092c1ba82db0746040c17e40c98006071c09d80c90042033c002c00500a60202057c445015e0fb409f83ef006e000c0e3826d0092061c36586bf0cb6006c0a081ff0d8d061e36586bf0cb6258c36340c980c20322001c13b0006112c0898006815f00dc05783ef0cb504fe22282ac815f111405780a10046093c1258932815f0fb423c86cb0d7e177c36383c105720d8c1d481870d8a0734012801b010a02bc05281f708da056c06a820f0b2a0b0c15282ab0a2e04fc0fd843f042d061e1b1819082ff061c0bf865a8307038c39641698782075415c85bb07be05fc1fb81fa82cf0f9c099c3ef0ce1038e3af81330c5900e604e803901c6192a02fc9810b1e145c2df401986ce11b419080188063025c450803102b6017a0acc6110c6a19b4062822e829b007c33a40ff8da203fc319412d8c8a09d430740ff8eca10cc399403f854e06144c082b90fba24e42c3812d099a105c4a887850af600fc07f4141855205020a3c23504e5050601181408287124c33b4141849e0994131413d81520802098c77904b60ab2090c1b1029900ae0ce802a81eb06c407a411d83620702084c1b1113103960f4802a819b09a4015408b83ce00aa03fc431005500763bc84950d9e0ab43ac801d0c6201fc043c245014101fe00f8675046a1d8c06283af0a361e140dd82590ca500761568763064211c4233801f0cea1c6c303813b04ae00ac12c80370ca606141c580650ee20fa4122873101420d7c15c81fd04fa01fc2ad85b504320cd42408085003a0a8c20580e5024202ec293856b06ad01fe15c81790b0a0b7424383e480eb161445881d3030603340d2401f855a0a2400f80750c6206bc32981070d661f3c00f80750c620a240d78653020e1acc367847f0716119c1f8803707d61d8c398877106420d7c0ed82a707820cd42ad824506a212f203ac07507d61dc203ac07f0d66007c12c8653006e02441958607079611ac1e080870ef20e2c04583f10ec61cc41b08321116e081c0a182b9054e156c2b0883f02f216142a1841706ae0f7c03a81090589022e0b3808780fe096c359407f87d61dc403f80a1003e021c1f8873106da025c153824b0ef20e2c19b85650a2e022c367407f803e021c1f8873106da025c38d860700fe00ac1f58771054e003c12f8778801f11bc239838b066e15942af85170b72003c428407f83ee007c1f8873100fe04743bc407f803e025c14e803700fe1dc2043c01f012e194c1f8808681df0974015408784920284398801f07d600dc12e8771005601fe1e082a704d5007e36782bb003e028412286b303ea00dc03f863107e2091c12583eb00561de40f08771004a05040b080850fad01fe00f80a10492194c12286b3011e244401b86cf0496091c3bc802b08d2))) (q (q (ReplayFast.packedGroup 6 0x80200bc80302c2077c00d40078932003400280070036000c2498021006e19dc30583cb01a210ec1f982c1002e1b42010c00d000a001c00d802309261c0c010815d014207dc23c813b0e3e182c235800301160fc401b86d101ca0a4c0b78733078210ec0b586a7054e0e9408a809d092200cc06a85c90b8206e40b281510a5215ec45981f10f8a0fe40004021892600dc002800d000e006c0b08411087611ac36887650f2e24c40328676800f11ac0a08411006e10ec24987650da21e5c33b83f1061e1cca002c005000e0fa41584007800a0034195800707e200dc1f4867100421dcc365818504b6092c00d87e101b201f407540218926001e00183e90ee10016006832b0046000c002847f004a00a40a6801f003a1c04398801b027600dc083800f0d9e1d8c0038185045a0d7c15c8113057e1f541ba80bb034203a403c80208053124c00240078276000c0b5800700c201e423b4025892a00160068003004a001401489130932000c098801b011200d6130803880530014011829a800b00940068023000a1bb42f3809b049e1bc4158869d006e11bc21d86f907d60ae432f86b904ee166c0fa818b119e163c0a9827d0a2e01143694005804a0034001813b006e001400f824b07d6028439686cb0ebe11e413e835f01f20e940b5886903d9001609d8003039200d402380cf010200a4002404780d6044407a80e0806b04ec01080e90053018c03b80e1049621a2012c00d0046000c3bc87030ee61ccc01b843b00ea04ec1f587650da20af415c818500910036011800301a2017c006801b040200a412d88d0801b00941e58035058200340c7802b80060fca012c03505820094006818f00be000c068804700a6025401b8913045a01bc0154095806a0b04012800d031e017c023805300eb000c4684035804a003402f8035008e01d439983e90ee501d6001803700ea0a441f4821a80eb08140c787710d960364037c43b039201460c2810d09ea13dc2c2877d0f520b82023c02303361c0a01ac037001a017c0688035008e012e00186ce808f008c02f80d1001a00d435c800d004a017c368815b08da082c40185830a2e092c0508851093202141084035878208b40fa802b087623b401680168057008c0018701006a04143bc4025801a000c06885f50eb2012c01282c1006e0fa421d87550d8a005e1168016804b017c3ad800d006e000c39380230dee1d44025875905721b140e4822d052d003602f802300060534006875b0dee19ac01b83f10ea21c9c1f587551056161c2bd804703910036001814d00be008c00687030cbe0b241f88499050d00360378003029a00340e4824b006e028421d8479004a196c336827d00560fa4338846d078220742bc85850b7a02ac414834d092100ae001814d0932014a012c03700060fc41f58025050e021411e8226801b017c0378003029a19dc01b86d1087601d4015847904fa0fc41f58765057a1ccc01288d31056029409d858900a2170c006816a80eb19dc01b8003029a0fc43b28271057901be001814d0046034400d8201093200a2032c3f10e65017e24a849300bd014e09d800307e607bc03280a500a603a40678061022605aa029c05300c201e40d08007033e0afa032c13b04660d14029819f00c201e415f80068053006c02580b104660854014834680bf008c00180d1029a1c0401a813b04da1b3c01b829304fa0744050815d048a0a3400d404780061d6402583eb006e20743aa403f81de00e201dc6330eca09ec37540398006194c24c80230c7e00dc01c86550006194c01d8649036e092c1a18345014205cc12d808503920f6c00d823d0c9d00ee01c8655004618fc32580030ca600dc21d803b0c6a00fc09d863b030a011c32783e90c8a1d1c024c36b031a166a023c18508d621d410585870f2e15ec0a08441003500fe01b803b0c6a000c329860f0c7604b411a82cf030a00fc11b801b09ea0fa40a081810c9d01060c280ea807f000c329803b0c6a00fc32a812b008100fe011863f007e01061f4864e807f07d400182670ca500ee01d83eb000607cc329403b804618fa01cc0030926194a00ac27d0501003e0fa885700f9000e00a8495001e000c1f786110c5200542388039058200ec31380370c2e0f9c31680490782017c1bc801b018e050201dc00f00060fbc3088629002a00e401b803b07ce18b201dc35f0c3a172c01f8616801f005424a8039000600dc1f38041088a008c127800f01da00e416083e7009205b40ba819f06f20fbc01b8015000611941e08065028200ec00d804702ba0284037841700ea04b40ad808f10a2035408b81390a1a0aac363858502d101d632d816f02b101be232811b043a023c31a406587821194238841900ca0a7c32d888b0ba619b42da85b907ea0d9c15c80c502f216142be870b06b20d5c1e7817f07560ca410440498686009c15b82d9031206b408781a0808f0fbc48e400f8072000c1f383ef006e003c0718670801f00dc1f7803906da00542228023049e0a9c02384a9012e19842e9804900de057431a800f0141012604b83c1054e058420c80d508c21892023c039054e00dc1f7836d002a11c42228023049e006c0a084190f8a16042a28145008e096431a4047808e0b1c15c82590c9500e61f680390e5100ee2228023049e05040ae807d003500e62228023049e) (ReplayFast.packedGroup 6 0x2c00f4013802600dc00580650876006c35f800100a21992009c00b00ca0724118400789320084001800b0c62001c009803480430724003401d823e010a00cc3a50105003e007811880271cc40a680130d6500061f58000802f108c000400f885e0002005c3e90003003c01981c90001001e24a80748003001c02284990001001e24a800180660014003800f0002012c00c80a100160056154801a8017005401b40018926003c005800f0006005c000803e802f07243bc40018022023c003823b005211b400780170c3e07d428685130a2e1e3c2918789005a006405081b50001005e0e486d0800300a40ad846d080611e411d800f04fa0ebc34481f10b5602f40be8001002e103c15782ef00c201642654019801e0572003c019000e006400781c9003a19da00cc3f1000a008c010800f003a0064154801b039224bc007815d014200a439986d1006e09f43b280df0075003e007818f004a00aa007c00f0926011c00680230032009400780290062001401b8011078201243e080a702e20a1c05b824504261d94368859f014220ac15c80c503fa09f42c782290a5205ec4af81f0809300a40078047004600640188037000a004407b804900da096c3b24049808e008c00c80250f81011e00784930036008c00c800f0052001401880110092011c125808f014208f401b4049805205842368025001e10443998037100609bc3b24047804600d400c4025801e124c0118019000a0094160800f005201240c780370062004402a825b0da208d4023405580360a1440e878b038501260118019000a003c014803700620fc40088677001a0a14125801b00ee0282020c25b0da1009600784930046006401a80250092006a012c3f1006e003c014867703ba104401240318932003e0148003029a055c007841908ca001403187630d9e00dc062823500620102007c023049e003c027c25b0089003e0078029003611b4001802100e60014031805f0a261e2413f8036802b0054014400f8052006c011824f0042013c20c800500c608ec007811b006d013e011824f006a011600187788083200c0144011802218ca019c023003100a6001877104460ac4014804f0932019a014c1c9000a18b4027803700ce0104200828900521abc38985ff07e21cb43af803905720d9c14387550fc20c8412586e5006a07dc0348479008a083c0af814f095601541d5805b0066075a02dc38900b60a8c1b983150abe0bc202ac321067e0b0c1bf8389039501161b382b900d20c8428685150efe02ac25b8101079201142ae8373025d013e36586710392000c3b881dd000a18b401486af10aa092c37281c5006d010600280290d5e092c37281f7090a0de401a81c90e2617fc316808f00ba1d543f080410e5a0db401b875f064222dc15c833f1092156c2b2852302f2145c2738853041e035c0af848b01fa0154027404180521abc31680030ee200dc365828507e20104338405d80061dc424c81728067072c10f402980060894014825b0df900a614482b0803301c41278499006e00a434e8019021604a416486fd08da00cc1e08343068a05cc35c82a1010a100409a40298032042c16486fd00ba1bc437c86b9006e0f0410080c5027a1ae401b824f04a21b4c0fe88ed0051017637e8201049e00dc37c882b04a2163c36985210d7204f406e4033800a01ac30d401980ba1bf400c865f00661a74237824f00f61bc403880050c36241404b836d00f201fc190824c80f3054c03c84fb00f901fe129807f0da6064c242407b810e017604480190cbe00cc34e815b049e11bc37685e7012e12a411d805d081a103c381827901161b4c0fb820d0a1a00dc1e080f30b0a11bc055807b01010176019869d0032197c0ad805d0e06022c2208036811708ec23785830a2e01f200cc6b907e21bc41f586fd00661a742f386f900320226002861a806700dc0198029049e050421d80330d7217ac043c3e90df901b620887c50b021514153836d0572111c03680d3058d00ce37882010282093c35c80330dfa10443e2857902f21974126403387d6197c37882010282000c019824f08760db435c806b030a058c27a84f709fa1e3c2c282370f0a13740ca87a50f521e9c060828308ba0f1c0f580a280db1044036408188ba0232028c22d00a101f601182ca80d302fc03440798046047203bc1f701b501ce208809880db0d7c039401f803e01b2037c46f12f5017e11d805e80d7049c05440678006007a032c0030e61018e0018630805f067c1a2402d805a00bc42185de80c30b9417483d28073023c04b81210071017e04784c080a708d43c78975010d012612c8038808f0a6431940178482090c0d580f1002d01160488370806707640848700804b1b4404f86768043000c0a6401d8006124c0a6400d800e000c0a6825b0285001e011865e800b00340028007003a006c001801f00ce1b3a00ec0230006001c380800d0656096c00e4007800e00da00bc1e50a09001e003802301a2005c010801a802f00340028007002e028401281c9019a00e404e843b00461be40a586b90de2039c014c3f10cbd00961e0846b0046207411e8579013a02ac01c832104c21be200bc007001a00142358023047e09e412980170af2160c2c28517004a006c12582550df200e4415809d0de225bc1f88902804b008c068802184b6)) (q (ReplayFast.packedGroup 3 0x18c00782450011003e1548002800f124c0034009806e08d40c280a1032a09f428d851d0166149425a81f10366058a003c00300ce0032001c005000e000c010801b0012000448d4009806e002400180130036007c0118025006a05241448039000219ac32d85d30cc20db403781f50a1a1454289878f0a46137400e824b014209f4049805702be00f42574009806e000c009801b003e001c0118025006a0524007812902e6092c00080170142196c004847904fa00bc013866d01720d9c00c80f8804b002c01280ff006d009600086768047124c00140218926004200fc03700020724001800b09260132001c0370006) (q (ReplayFast.packedGroup 1 0x81400081850932004400a823503ba002c0b1805309e9002e001800b0f810006001800100190026003804f0005001e2498005000e000c00580650096) (ReplayFast.packedGroup 0 0x6600140038003008200dc00480070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h60 h63 h64 h92 h94 h108 h116 h122 h124
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u123 := (R (R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124) u128 128)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1253 57),Z2753,Z3928⟩,⟨(R u65 Z415 65),(R u63 Z1569 63),(R Z3183 u30 30),Z4003⟩,⟨(R u7 Z710 7),(R u37 (R u7 Z1962 7) 37),Z3519,Z4075⟩,⟨Z922,Z2339,Z3782,Z922⟩⟩,⟨⟨(R u65 Z63 65),(R Z1363 u59 59),Z2783,Z3948⟩,⟨Z467,Z1712,Z3317,Z4021⟩,⟨Z770,(R u57 Z2067 57),Z3579,Z4100⟩,⟨(R u116 Z1006 116),Z2374,Z3833,(R u116 Z1006 116)⟩⟩,⟨⟨Z158,(R Z1469 u30 30),(R u63 Z2824 63),Z3966⟩,⟨Z499,Z1818,Z3353,(R Z4039 u91 91)⟩,⟨(R u1 Z814 1),Z2161,Z3653,Z4120⟩,⟨(R u7 Z1139 7),(R u57 Z2490 57),Z3882,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u94 Z1542 94),(R u57 Z2928 57),Z3985⟩,⟨Z572,(R u101 Z1901 101),Z3443,(R Z4057 u107 107)⟩,⟨Z882,Z2227,Z3712,(R (R Z4142 u107 107) u115 115)⟩,⟨Z1199,(R (R Z2616 u52 52) u59 59),(R Z3906 u91 91),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1310 u30 30),Z2760,Z3932⟩,⟨Z444,Z1606,(R u64 (R u63 Z3220 63) 64),Z4007⟩,⟨(R u7 Z723 7),(R u101 (R u71 Z1988 71) 101),Z3534,Z4085⟩,⟨Z935,Z2347,Z3787,Z935⟩⟩,⟨⟨(R u65 Z71 65),(R Z1367 u59 59),Z2793,(R Z3952 u107 107)⟩,⟨Z478,Z1727,Z3325,Z4025⟩,⟨Z777,(R u57 Z2080 57),Z3596,(R Z4106 u107 107)⟩,⟨Z1032,(R u63 Z2388 63),Z3840,Z1032⟩⟩,⟨⟨Z162,(R u94 Z1529 94),(R Z2882 u52 52),Z3971⟩,⟨Z512,(R Z1843 u52 52),Z3386,(R Z4043 u91 91)⟩,⟨Z864,(R (R Z2169 u108 108) u122 122),Z3663,Z4124⟩,⟨(R u7 Z1149 7),(R u57 Z2503 57),Z3886,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z328 71),(R u94 Z1546 94),(R u57 Z2953 57),Z3989⟩,⟨(R (R Z597 u92 92) u108 108),(R u37 Z1908 37),Z3464,Z4061⟩,⟨Z892,Z2234,Z3718,(R Z4148 u115 115)⟩,⟨Z1222,(R u124 (R u116 Z2687 116) 124),Z3910,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1314 u30 30),Z2766,Z3940⟩,⟨Z453,(R Z1627 u30 30),(R u63 (R Z3237 u59 59) 63),Z4011⟩,⟨(R u71 Z748 71),Z2011,Z3566,Z4090⟩,⟨Z971,Z2358,Z3803,Z971⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1399,Z2797,Z3956⟩,⟨Z482,Z1732,Z3333,(R Z4029 u115 115)⟩,⟨Z796,Z2126,Z3616,Z4110⟩,⟨Z1076,Z2435,Z3866,Z1076⟩⟩,⟨⟨Z184,(R u94 Z1533 94),(R u57 Z2916 57),(R Z3975 u115 115)⟩,⟨Z546,(R u116 Z1863 116),Z3424,(R Z4048 u91 91)⟩,⟨Z873,Z2185,Z3674,(R Z4132 u107 107)⟩,⟨Z1182,(R Z2563 u52 52),Z3898,Z1182⟩⟩,⟨⟨(R u7 Z339 7),(R u63 Z1557 63),(R u63 (R u57 Z3106 57) 63),Z3993⟩,⟨Z609,Z1931,Z3488,Z4067⟩,⟨Z905,(R u37 Z2278 37),Z3724,Z4154⟩,⟨Z1229,(R u124 (R u116 Z2693 116) 124),Z3918,Z1229⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1347,Z2771,Z3944⟩,⟨Z457,(R u37 (R u1 Z1677 1) 37),(R u64 (R u63 Z3272 63) 64),(R Z4017 u91 91)⟩,⟨Z759,Z2051,Z3572,(R Z4094 u115 115)⟩,⟨(R Z992 u52 52),Z2368,Z3817,(R Z992 u52 52)⟩⟩,⟨⟨Z141,Z1406,Z2807,Z3962⟩,⟨Z487,Z1773,Z3338,(R Z4035 u91 91)⟩,⟨Z802,Z2140,Z3644,(R Z4116 u107 107)⟩,⟨Z1129,(R (R Z2484 u108 108) u128 128),Z3876,Z1129⟩⟩,⟨⟨Z265,(R u94 Z1538 94),(R u57 Z2924 57),Z3981⟩,⟨Z554,(R u101 Z1891 101),Z3434,Z4053⟩,⟨Z878,(R Z2195 u59 59),Z3690,Z4136⟩,⟨Z1193,(R Z2567 u52 52),Z3902,Z1193⟩⟩,⟨⟨(R u71 Z367 71),Z1564,(R u63 (R u57 Z3118 57) 63),Z3999⟩,⟨Z659,(R u101 Z1936 101),Z3510,(R Z4071 u107 107)⟩,⟨Z916,Z2329,Z3775,Z4163⟩,⟨(R u57 Z1244 57),(R u37 Z2710 37),(R Z3924 u107 107),(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z1254 57),Z2754,(R Z3929 u115 115)⟩,⟨(R u65 Z418 65),(R u63 Z1571 63),(R u94 Z3204 94),Z4004⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1971 7) 37),Z3521,Z4077⟩,⟨Z924,Z2340,Z3783,Z924⟩⟩,⟨⟨(R u65 Z64 65),(R Z1364 u59 59),Z2784,Z3949⟩,⟨Z469,Z1723,Z3319,Z4022⟩,⟨Z771,(R u57 Z2070 57),Z3589,Z4103⟩,⟨Z1023,Z2380,Z3835,Z1023⟩⟩,⟨⟨Z159,(R Z1470 u30 30),(R (R Z2858 u115 115) u127 127),Z3967⟩,⟨Z500,Z1822,Z3382,(R Z4040 u91 91)⟩,⟨(R u1 Z823 1),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3656,Z4121⟩,⟨(R u7 Z1145 7),(R u57 Z2493 57),Z3883,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z321 71),(R u94 Z1543 94),(R (R u57 Z2929 57) u59 59),Z3986⟩,⟨(R Z593 u92 92),(R u101 (R Z1904 u69 69) 101),Z3446,Z4058⟩,⟨Z883,Z2228,Z3713,(R Z4143 u107 107)⟩,⟨Z1200,(R (R Z2618 u52 52) u59 59),Z3907,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1311 u30 30),Z2762,Z3935⟩,⟨Z450,(R u64 Z1615 64),(R u64 (R u63 Z3221 63) 64),Z4008⟩,⟨Z728,(R u101 (R u71 Z1997 71) 101),Z3536,Z4086⟩,⟨Z940,Z2348,Z3789,Z940⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1395,Z2794,Z3953⟩,⟨Z479,Z1728,Z3327,(R Z4026 u107 107)⟩,⟨Z780,Z2117,Z3613,Z4107⟩,⟨(R Z1046 u5 5),(R u63 Z2394 63),Z3841,(R Z1046 u5 5)⟩⟩,⟨⟨Z163,(R u94 Z1530 94),(R u116 Z2904 116),(R Z3972 u107 107)⟩,⟨Z515,(R Z1844 u52 52),Z3388,(R Z4044 u91 91)⟩,⟨Z866,Z2174,Z3665,Z4125⟩,⟨Z1151,Z2541,Z3895,Z1151⟩⟩,⟨⟨(R u71 Z330 71),(R u94 Z1547 94),(R u57 Z2954 57),Z3990⟩,⟨(R (R Z598 u92 92) u108 108),(R u37 Z1910 37),Z3469,Z4063⟩,⟨Z899,Z2236,Z3719,Z4149⟩,⟨Z1223,(R u124 (R u116 Z2688 116) 124),Z3914,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u94 Z1331 94),Z2768,Z3941⟩,⟨Z454,(R (R Z1657 u92 92) u128 128),(R u64 (R u63 Z3266 63) 64),(R Z4012 u115 115)⟩,⟨(R u71 Z749 71),Z2022,Z3568,Z4091⟩,⟨Z972,Z2361,Z3805,Z972⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1400,Z2799,Z3958⟩,⟨Z484,Z1734,Z3334,Z4030⟩,⟨Z797,Z2135,Z3619,Z4112⟩,⟨Z1077,(R u64 Z2438 64),Z3868,Z1077⟩⟩,⟨⟨Z190,(R u94 Z1535 94),(R u57 Z2917 57),Z3976⟩,⟨Z548,(R Z1866 u108 108),Z3425,Z4050⟩,⟨Z875,(R Z2191 u59 59),Z3677,Z4133⟩,⟨Z1183,(R Z2564 u52 52),Z3899,Z1183⟩⟩,⟨⟨(R u7 Z340 7),(R u63 Z1560 63),(R u57 Z3112 57),(R Z3994 u115 115)⟩,⟨(R Z621 u5 5),(R u101 Z1932 101),Z3505,Z4068⟩,⟨Z910,Z2299,Z3733,Z4156⟩,⟨Z1231,(R u116 (R Z2696 u115 115) 116),Z3920,Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1349,Z2772,Z3945⟩,⟨Z458,(R u37 (R u1 Z1678 1) 37),(R u64 (R u63 Z3273 63) 64),Z4018⟩,⟨Z764,Z2054,Z3574,Z4095⟩,⟨(R Z994 u52 52),Z2369,Z3823,(R Z994 u52 52)⟩⟩,⟨⟨Z155,Z1408,(R u63 Z2811 63),(R Z3963 u91 91)⟩,⟨Z493,Z1787,Z3339,(R Z4036 u91 91)⟩,⟨Z803,Z2141,Z3645,(R Z4117 u107 107)⟩,⟨(R u7 Z1132 7),(R Z2485 u128 128),Z3877,(R u7 Z1132 7)⟩⟩,⟨⟨Z267,(R u94 Z1539 94),(R u57 Z2925 57),(R Z3982 u91 91)⟩,⟨Z569,(R u101 Z1892 101),Z3436,Z4054⟩,⟨Z879,(R Z2196 u59 59),Z3707,Z4138⟩,⟨Z1194,(R u116 Z2579 116),Z3903,Z1194⟩⟩,⟨⟨(R u1 Z389 1),Z1565,(R u57 Z3123 57),(R Z4000 u91 91)⟩,⟨Z665,(R u101 Z1937 101),Z3512,Z4072⟩,⟨Z917,Z2330,Z3776,Z917⟩,⟨(R u57 Z1245 57),(R u37 Z2716 37),Z3925,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,Z2757,(R Z3930 u115 115)⟩,⟨Z440,(R u63 Z1572 63),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4005⟩,⟨(R u7 Z716 7),(R u37 (R u7 Z1973 7) 37),Z3524,Z4079⟩,⟨Z926,Z2342,Z3784,Z926⟩⟩,⟨⟨(R u65 Z65 65),(R Z1365 u59 59),Z2788,Z3950⟩,⟨Z470,Z1724,Z3321,Z4023⟩,⟨Z775,(R u57 Z2074 57),Z3591,Z4104⟩,⟨Z1025,Z2382,Z3837,Z1025⟩⟩,⟨⟨Z160,(R u94 Z1527 94),Z2859,Z3968⟩,⟨Z503,(R Z1839 u52 52),Z3384,(R Z4041 u91 91)⟩,⟨Z833,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3658,(R Z4122 u115 115)⟩,⟨(R u7 Z1146 7),(R u57 Z2497 57),Z3884,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z322 71),(R u94 Z1544 94),(R u57 Z2951 57),Z3987⟩,⟨(R (R Z595 u92 92) u108 108),(R u37 Z1906 37),Z3449,Z4059⟩,⟨Z884,Z2230,Z3715,(R Z4145 u107 107)⟩,⟨Z1217,(R (R Z2619 u52 52) u59 59),Z3908,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1312,Z2764,Z3936⟩,⟨Z451,(R u64 Z1616 64),(R u63 Z3226 63),(R Z4009 u107 107)⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1999 71) 101),Z3563,(R Z4088 u107 107)⟩,⟨Z944,Z2349,Z3791,Z944⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1396,Z2795,Z3954⟩,⟨Z480,Z1729,Z3328,Z4027⟩,⟨Z790,Z2121,Z3614,Z4108⟩,⟨Z1056,(R u63 Z2401 63),Z3854,Z1056⟩⟩,⟨⟨Z164,(R u94 Z1531 94),(R Z2909 u128 128),Z3973⟩,⟨Z519,(R u116 Z1856 116),Z3390,(R (R Z4045 u91 91) u115 115)⟩,⟨Z868,Z2181,Z3668,Z4128⟩,⟨(R u71 Z1169 71),Z2548,Z3896,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1553,(R u57 Z2955 57),(R Z3991 u107 107)⟩,⟨Z602,(R u37 Z1911 37),Z3479,Z4065⟩,⟨Z901,Z2238,Z3721,Z4151⟩,⟨Z1225,(R u124 (R u116 Z2690 116) 124),Z3915,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2769,Z3942⟩,⟨Z455,(R u37 (R u1 Z1666 1) 37),(R u64 (R u63 Z3267 63) 64),Z4013⟩,⟨(R u71 Z751 71),Z2023,Z3569,Z4092⟩,⟨Z973,Z2366,Z3809,Z973⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1402,Z2802,Z3960⟩,⟨Z485,Z1758,Z3335,Z4032⟩,⟨Z800,Z2138,Z3620,Z4114⟩,⟨Z1083,(R u64 Z2451 64),Z3873,Z1083⟩⟩,⟨⟨Z261,(R u94 Z1536 94),(R u57 Z2918 57),Z3978⟩,⟨Z549,(R u37 (R Z1888 u5 5) 37),Z3432,Z4051⟩,⟨Z876,(R Z2193 u59 59),Z3679,Z4134⟩,⟨Z1184,(R Z2565 u52 52),Z3900,Z1184⟩⟩,⟨⟨(R u7 Z341 7),(R u63 Z1562 63),(R u63 (R u57 Z3116 57) 63),Z3995⟩,⟨Z652,(R u101 Z1933 101),Z3508,Z4069⟩,⟨Z912,(R u101 Z2304 101),Z3756,(R Z4158 u115 115)⟩,⟨(R u57 Z1239 57),Z2700,Z3921,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1353,Z2777,Z3946⟩,⟨Z459,(R u101 (R u65 Z1692 65) 101),(R u64 (R u63 Z3274 63) 64),Z4019⟩,⟨Z765,Z2057,Z3577,Z4096⟩,⟨(R Z995 u52 52),Z2371,Z3829,(R Z995 u52 52)⟩⟩,⟨⟨Z156,Z1411,Z2813,Z3964⟩,⟨Z496,Z1788,Z3351,(R Z4037 u91 91)⟩,⟨Z804,Z2142,Z3651,Z4118⟩,⟨(R u7 Z1135 7),(R (R Z2486 u108 108) u128 128),Z3880,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u94 Z1540 94),(R u57 Z2926 57),Z3983⟩,⟨Z570,(R u101 Z1895 101),Z3437,Z4055⟩,⟨Z880,Z2224,Z3708,(R Z4140 u107 107)⟩,⟨Z1195,(R u116 Z2583 116),Z3904,Z1195⟩⟩,⟨⟨(R u1 Z398 1),(R u63 Z1566 63),(R u57 Z3124 57),Z4001⟩,⟨(R Z678 u30 30),(R u101 Z1939 101),Z3514,Z4073⟩,⟨Z919,Z2335,Z3778,Z919⟩,⟨(R u57 Z1248 57),Z2722,Z3926,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1309 u30 30),Z2758,Z3931⟩,⟨Z441,(R (R Z1605 u91 91) u127 127),(R u64 (R u63 Z3219 63) 64),Z4006⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1974 7) 37),Z3531,Z4080⟩,⟨Z932,Z2346,Z3786,Z932⟩⟩,⟨⟨(R u65 Z70 65),(R Z1366 u59 59),Z2790,Z3951⟩,⟨Z476,Z1726,Z3322,Z4024⟩,⟨Z776,(R u57 Z2076 57),Z3593,Z4105⟩,⟨Z1028,Z2383,Z3839,Z1028⟩⟩,⟨⟨Z161,(R u94 Z1528 94),Z2862,Z3970⟩,⟨Z509,(R Z1842 u52 52),Z3385,(R (R Z4042 u91 91) u107 107)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3660,(R Z4123 u115 115)⟩,⟨(R u7 Z1148 7),(R u57 Z2499 57),Z3885,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z327 71),(R u94 Z1545 94),(R u57 Z2952 57),Z3988⟩,⟨(R (R Z596 u92 92) u108 108),(R u37 Z1907 37),Z3458,(R Z4060 u115 115)⟩,⟨Z887,Z2232,Z3716,Z4147⟩,⟨Z1219,(R u124 (R u116 Z2684 116) 124),Z3909,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1313 u30 30),Z2765,Z3939⟩,⟨Z452,(R u64 Z1626 64),(R u63 Z3231 63),Z4010⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),Z3564,Z4089⟩,⟨Z970,Z2356,Z3792,Z970⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1397,Z2796,(R Z3955 u115 115)⟩,⟨Z481,Z1731,Z3330,Z4028⟩,⟨Z794,Z2124,Z3615,(R Z4109 u115 115)⟩,⟨Z1067,(R (R Z2434 u107 107) u127 127),Z3861,Z1067⟩⟩,⟨⟨Z181,(R u94 Z1532 94),(R u57 Z2915 57),Z3974⟩,⟨(R (R Z545 u91 91) u107 107),(R u116 Z1860 116),Z3410,(R Z4046 u91 91)⟩,⟨Z869,Z2183,Z3670,Z4129⟩,⟨(R u71 Z1175 71),(R Z2562 u52 52),Z3897,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1554,(R u57 Z2956 57),Z3992⟩,⟨Z605,(R u37 Z1913 37),Z3486,Z4066⟩,⟨Z904,Z2241,Z3722,(R Z4153 u115 115)⟩,⟨Z1228,(R u124 (R u116 Z2691 116) 124),Z3916,Z1228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1343,Z2770,(R Z3943 u91 91)⟩,⟨Z456,(R u37 (R u1 Z1672 1) 37),(R u64 (R u63 Z3268 63) 64),Z4015⟩,⟨Z758,Z2035,Z3570,(R Z4093 u115 115)⟩,⟨Z991,Z2367,Z3816,Z991⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1405,Z2804,Z3961⟩,⟨Z486,Z1761,Z3337,(R Z4034 u91 91)⟩,⟨Z801,Z2139,Z3635,Z4115⟩,⟨(R Z1102 u30 30),(R (R Z2482 u108 108) u128 128),Z3875,(R Z1102 u30 30)⟩⟩,⟨⟨Z264,(R u94 Z1537 94),(R u57 Z2923 57),Z3980⟩,⟨Z552,(R u101 Z1889 101),Z3433,Z4052⟩,⟨Z877,(R Z2194 u59 59),Z3689,(R Z4135 u115 115)⟩,⟨Z1187,Z2566,Z3901,Z1187⟩⟩,⟨⟨(R u71 Z366 71),(R u63 Z1563 63),(R u63 (R u57 Z3117 57) 63),Z3997⟩,⟨Z653,(R u101 Z1934 101),Z3509,Z4070⟩,⟨Z913,(R (R Z2325 u105 105) u125 125),Z3763,(R Z4160 u115 115)⟩,⟨(R u57 Z1242 57),(R u37 Z2703 37),Z3922,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z61,Z1358,Z2781,Z3947⟩,⟨Z460,(R u101 (R u65 Z1698 65) 101),(R u64 Z3284 64),Z4020⟩,⟨Z769,Z2060,Z3578,Z4099⟩,⟨(R Z996 u52 52),Z2372,Z3830,(R Z996 u52 52)⟩⟩,⟨⟨Z157,Z1447,(R u63 Z2817 63),Z3965⟩,⟨Z497,(R (R Z1817 u107 107) u115 115),Z3352,(R Z4038 u91 91)⟩,⟨Z811,Z2143,Z3652,Z4119⟩,⟨(R u7 Z1137 7),(R (R Z2487 u108 108) u128 128),Z3881,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u94 Z1541 94),(R u57 Z2927 57),Z3984⟩,⟨Z571,(R u101 Z1896 101),Z3439,Z4056⟩,⟨Z881,Z2225,Z3710,(R Z4141 u107 107)⟩,⟨Z1196,(R (R Z2615 u52 52) u59 59),(R Z3905 u91 91),Z1196⟩⟩,⟨⟨Z410,(R u63 Z1568 63),Z3158,Z4002⟩,⟨(R u7 Z707 7),Z1958,Z3515,(R Z4074 u115 115)⟩,⟨Z921,Z2336,Z3780,Z921⟩,⟨(R u57 Z1251 57),(R (R Z2748 u113 113) u125 125),Z3927,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
