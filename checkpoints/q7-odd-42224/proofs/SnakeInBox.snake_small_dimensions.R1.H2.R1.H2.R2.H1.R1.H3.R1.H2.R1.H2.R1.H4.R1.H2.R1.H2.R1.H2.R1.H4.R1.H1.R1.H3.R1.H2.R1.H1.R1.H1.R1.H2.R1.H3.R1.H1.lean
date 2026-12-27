import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 1925339) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 131952670539816) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783085) (lf 5839167513) (lf 16980476124)) (node (node (lf 121506840682651) (lf 139650460008506) (lf 121506840682651) (lf 121506840682651)) (lf 136901614280857) (lf 6510338129) (lf 3424553)) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (lf 105015911309471) (lf 128108608430249) (lf 3457381))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (lf 26941055131685) (lf 778319) (lf 111225344864161882050265136)) (node (node (lf 116560313417877) (lf 131952938975276) (lf 116560313417877) (lf 116560313417877)) (lf 8855301943827497320592) (lf 68725987057749) (lf 140203706269886)) (node (node (lf 6375596055) (lf 14362001475) (lf 6375596055) (lf 6375596055)) (lf 104466155389082) (lf 1925349) (lf 3506487)) (node (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 106115624272048) (lf 16040960235) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 94568469331996) (lf 112711552966797) (lf 112711552966797)) (lf 4228259887) (lf 132506252353737) (lf 974899)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 12349513892) (lf 139103322218709) (lf 3326217)) (node (node (lf 53330676293663) (lf 139651399532616) (lf 53330676293663) (lf 53330676293663)) (lf 8389140509) (lf 1892455) (lf 3162439)) (node (lf 56627600613411) (lf 125907840344261) (lf 132507057873125) (lf 3383707))) (node (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 62125695688749) (lf 14765695172) (lf 16712007864)) (node (node (lf 720660063086346376) (lf 16644489270) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 69825498701855) (lf 3473689)) (node (node (lf 123705863938201) (lf 16913129596) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 57731273498697) (lf 3375445)) (node (lf 8486322024707362447494) (lf 44535120437257) (lf 9298240007368016167116) (lf 12214919222)))) (node (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (lf 10994520702001000833058) (lf 7315497029) (lf 140203773452463)) (node (node (lf 29138736029701) (lf 98967589650476) (lf 29138736029701) (lf 29138736029701)) (lf 132504104607919) (lf 6510256201) (lf 69827243663423)) (node (node (lf 121506840682645) (lf 13893107776) (lf 121506840682645) (lf 121506840682645)) (lf 136901614182553) (lf 6510223393) (lf 3195179)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 136904835899561) (lf 3424615))) (node (node (node (lf 40134926016521) (lf 10201194520) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 1827023) (lf 132507192107241)) (node (node (lf 30238650343447) (lf 100067638165556) (lf 30238650343447) (lf 30238650343447)) (lf 3557187619) (lf 68725987057693) (lf 3195139)) (node (node (lf 10805829783) (lf 2031683) (lf 10805829783) (lf 10805829783)) (lf 8389140539) (lf 1925283) (lf 3277117)) (node (node (lf 125905424130211) (lf 16913465468) (lf 125905424130211) (lf 125905424130211)) (lf 106115221553312) (lf 16040943787) (lf 3539315))) (node (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (lf 11879702699) (lf 8265082710607389065360) (lf 1666398940255895602)) (node (node (lf 1677910025) (lf 102266795671606) (lf 1677910025) (lf 1677910025)) (lf 1499191) (lf 139103322218653) (lf 3260687)) (node (node (lf 35736342700049) (lf 14362992726) (lf 35736342700049) (lf 35736342700049)) (lf 8388976669) (lf 13208400238713586106406) (lf 3408201)) (node (lf 56628540137507) (lf 125358017413317) (lf 130307900350637) (lf 3539327))) (node (node (node (lf 14026940557) (lf 100066832859176) (lf 14026940557) (lf 14026940557)) (lf 35737416605737) (lf 120960574849172) (lf 8389615675)) (node (node (lf 828750302635262088) (lf 12482797626) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297269) (lf 123710025195735) (lf 3522845)) (node (node (lf 106113677861009) (lf 123159530176596) (lf 106113677861009) (lf 106113677861009)) (lf 96111964126363120197550110) (lf 57731273269289) (lf 3178845)) (node (lf 10920940892388331929636) (lf 128107132035271) (lf 62129856929895) (lf 12886007872)))) (node (node (node (node (lf 73735) (lf 16912539772) (lf 73735) (lf 73735)) (lf 129204227498147) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 46732801122309) (lf 11543273516) (lf 46732801122309) (lf 46732801122309)) (lf 106114751766673) (lf 6376104027) (lf 14093884496544902398014)) (node (node (lf 990879889489084564) (lf 125357211287616) (lf 990879889489084564) (lf 990879889489084564)) (lf 1531963) (lf 123709890896033) (lf 3375413)) (node (node (lf 55528894275619) (lf 126459138850916) (lf 55528894275619) (lf 55528894275619)) (lf 1581121) (lf 136904835670185) (lf 3178861))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 130303739076749) (lf 62127843418129) (lf 132507057856689)) (node (node (lf 84023517438318590189256710) (lf 109963242962996) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691405331) (lf 105181121531399715726917660) (lf 3326211)) (node (node (lf 12819095707) (lf 116561655005256) (lf 12819095707) (lf 12819095707)) (lf 3959791645) (lf 1603340847951945796) (lf 3375425)) (node (lf 99517413531813) (lf 1613893) (lf 68727060930661) (lf 3219847))) (node (node (node (lf 1302663) (lf 13892812828) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 6107586579) (lf 7986798679)) (node (node (lf 84122774184073) (lf 12214460470) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503578646) (lf 139103053652125) (lf 3490065)) (node (node (lf 87046200935750735069642768) (lf 15302516836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823350956091) (lf 15638257863) (lf 3195211)) (node (lf 127004935774371) (lf 98530627489893313900199942) (lf 132507057823917) (lf 10470088732))) (node (node (node (lf 11879587985) (lf 109962437656616) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 14899929286) (lf 2072701)) (node (node (lf 120409073885339) (lf 116560715481146) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 140202833862815) (lf 3326241)) (node (node (lf 7084274890716363292816) (lf 16644735060) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691405471) (lf 62129453998121) (lf 3277151)) (node (lf 10920940892388331913224) (lf 1044949476249747592) (lf 62129856897071) (lf 1105999)))) (node (node (node (node (lf 1122439) (lf 92369177608216) (lf 1122439) (lf 1122439)) (lf 129205167022243) (lf 14832738445) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607913) (lf 122060556427418) (lf 140203773386943)) (node (node (lf 2214846487) (lf 138551351017536) (lf 2214846487) (lf 2214846487)) (lf 12752216234) (lf 1013431976714698912) (lf 3359031)) (node (node (lf 29139809902597) (lf 139653278580836) (lf 29139809902597) (lf 29139809902597)) (lf 106115691389105) (lf 9150634525732254580904) (lf 3375473))) (node (node (node (lf 900812294115631238) (lf 16644243480) (lf 900812294115631238) (lf 900812294115631238)) (lf 1062946280693907596) (lf 123709085556937) (lf 1085498367919390896)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 3557187621) (lf 139103053766869) (lf 3547567)) (node (node (lf 14966841503) (lf 126457259802696) (lf 14966841503) (lf 14966841503)) (lf 4362510365) (lf 1603340847750348836) (lf 3506497)) (node (lf 1026919682631049378) (lf 55531042086981) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 1695919) (lf 125354795368476) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 46734814781461) (lf 16712007864)) (node (node (lf 88520954912905) (lf 123157516910646) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552431766) (lf 9298154428528259072156) (lf 3522835)) (node (node (lf 123705863954585) (lf 16107823216) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956079) (lf 128108608413863) (lf 3178833)) (node (lf 127005875298467) (lf 1035945575865442438) (lf 139104127590605) (lf 11543830572))) (node (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 122060220711062) (lf 16980476124)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 8265145767599913156766) (lf 3309863)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 132506789404873) (lf 3514795)) (node (lf 6789194545579406164104) (lf 1794253) (lf 110621361578709332567638062) (lf 14362001415))))) (node (node (node (node (node (lf 1335431) (lf 15435874311) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 128657491869900) (lf 140203907735727)) (node (node (lf 46732801122323) (lf 16644374568) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849709) (lf 6510272585) (lf 16980476124)) (node (node (lf 86322065875085) (lf 12885450816) (lf 86322065875085) (lf 86322065875085)) (lf 106115288604825) (lf 53332689952801) (lf 3457321)) (node (node (lf 11476983971) (lf 139652339056726) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 136905372803301) (lf 3539301))) (node (node (node (lf 22541129293829) (lf 105563317338136) (lf 22541129293829) (lf 22541129293829)) (lf 7315267629) (lf 909391) (lf 13577312605488510795824)) (node (node (lf 1237015) (lf 16644407340) (lf 1237015) (lf 1237015)) (lf 8855301943827497287824) (lf 53332555767837) (lf 140203706269886)) (node (node (lf 6375858207) (lf 15033172035) (lf 6375858207) (lf 6375858207)) (lf 4362559541) (lf 1876131) (lf 3522871)) (node (node (lf 88253503491431971867082756) (lf 16644964464) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115624272032) (lf 1941739) (lf 3539313))) (node (node (node (lf 112160656195725) (lf 98966515908636) (lf 112160656195725) (lf 112160656195725)) (lf 7449485359) (lf 123709085524113) (lf 1007699)) (node (node (lf 13745439023113) (lf 16644472884) (lf 13745439023113) (lf 13745439023113)) (lf 12349513876) (lf 123709890928797) (lf 3162383)) (node (node (lf 35736342732825) (lf 14227767375) (lf 35736342732825) (lf 35736342732825)) (lf 3557138461) (lf 65428391780391) (lf 3211591)) (node (lf 30239724216359) (lf 125908377215173) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622121) (lf 120960574849172) (lf 8523849851)) (node (node (lf 828750302635278484) (lf 138550679928886) (lf 828750302635278484) (lf 828750302635278484)) (lf 106115288719541) (lf 69825364451415) (lf 3490073)) (node (node (lf 106113677893777) (lf 17046683727) (lf 106113677893777) (lf 106113677893777)) (lf 69823216705583) (lf 57731273498665) (lf 3391829)) (node (lf 8486322024707295297670) (lf 4899512329) (lf 8855504637150434525356) (lf 12482723847)))) (node (node (node (node (lf 4630585349) (lf 2031623) (lf 4630585349) (lf 4630585349)) (lf 96218878664867) (lf 14027432133) (lf 9372026984762366017742)) (node (node (lf 46730922074117) (lf 100067101294636) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 6510256153) (lf 69826438225983)) (node (node (lf 121506840682637) (lf 116561118134336) (lf 121506840682637) (lf 121506840682637)) (lf 7084382990303170461848) (lf 12986944728738600452128) (lf 3178801)) (node (node (lf 24741763391523) (lf 16644833376) (lf 24741763391523) (lf 24741763391523)) (lf 140200551833759) (lf 136905372803273) (lf 3457383))) (node (node (node (lf 40134926082057) (lf 13892780056) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125925) (lf 1958095) (lf 132507192107217)) (node (node (lf 47832447000599) (lf 102266661453876) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 68725718556749) (lf 3227907)) (node (node (lf 12819112095) (lf 16912449603) (lf 12819112095) (lf 12819112095)) (lf 3959857197) (lf 128658297356450) (lf 3326269)) (node (node (lf 99517413499043) (lf 17047683198) (lf 99517413499043) (lf 99517413499043)) (lf 565315) (lf 1925291) (lf 3252619))) (node (node (node (lf 1302673) (lf 10469531676) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 8855446076609906966672) (lf 8523800679)) (node (node (lf 2214797321) (lf 105565330604086) (lf 2214797321) (lf 2214797321)) (lf 65425170161703) (lf 139103053717709) (lf 3293455)) (node (node (lf 53328528744465) (lf 15033172047) (lf 53328528744465) (lf 53328528744465)) (lf 11658900732827557789724) (lf 108203214782563847118569510) (lf 3424585)) (node (lf 56628540203047) (lf 125358554316997) (lf 139104127639725) (lf 10200743943))) (node (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 1761367) (lf 8523833451)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 140202833862875) (lf 3359007)) (node (node (lf 123705863905425) (lf 125358553464916) (lf 123705863905425) (lf 123705863905425)) (lf 96114251527134608856825886) (lf 62129454227529) (lf 3277149)) (node (lf 89464347790445215167578120) (lf 1044949476249747652) (lf 69826572574827) (lf 1105987)))) (node (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 15906480325) (lf 1974385)) (node (node (lf 99516339658901) (lf 109962706092076) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 14967087323) (lf 14093884496544365527102)) (node (node (lf 990879889489084556) (lf 126456722931776) (lf 990879889489084556) (lf 990879889489084556)) (lf 94905178124557991190806554) (lf 123709958095056) (lf 3391797)) (node (node (lf 29140078370853) (lf 131956697071716) (lf 29140078370853) (lf 29140078370853)) (lf 4362592305) (lf 9150666052579048063176) (lf 3195245))) (node (node (node (lf 110512261177481) (lf 125354526933016) (lf 110512261177481) (lf 110512261177481)) (lf 792728653582860428) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 100615985504407) (lf 12080242740) (lf 100615985504407) (lf 100615985504407)) (lf 3959840803) (lf 123709890978005) (lf 3350935)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 8389091373) (lf 1603340847951945764) (lf 3408193)) (node (lf 125906229469349) (lf 55530505183301) (lf 62129722662989) (lf 3375485))) (node (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 1744981) (lf 7986798647)) (node (node (lf 101715094462613) (lf 13893025846) (lf 101715094462613) (lf 101715094462613)) (lf 11437512780695877238806) (lf 9298167940976811344076) (lf 3358995)) (node (node (lf 106113677910173) (lf 15435874383) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211759) (lf 15638257831) (lf 3244363)) (node (lf 100617059377319) (lf 127008023060679) (lf 139104396091597) (lf 11274616839))) (node (node (node (lf 14027071633) (lf 11274936360) (lf 14027071633) (lf 14027071633)) (lf 35737416572945) (lf 122060220711062) (lf 8389615725)) (node (node (lf 102265185861787) (lf 117660227125306) (lf 102265185861787) (lf 102265185861787)) (lf 136901614297257) (lf 140202699612375) (lf 3359011)) (node (node (lf 8264866511433774596240) (lf 138552693194836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117051) (lf 132506789404901) (lf 3318163)) (node (lf 128104447402121) (lf 745549) (lf 69826572574767) (lf 1695879)))) (node (node (node (node (lf 1237127) (lf 94568200896536) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 15906480269) (lf 62129722499121)) (node (node (lf 98966516727957) (lf 123156845821996) (lf 98966516727957) (lf 98966516727957)) (lf 132503030800529) (lf 1810525) (lf 17114710238)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 12752216218) (lf 123709957996704) (lf 3408183)) (node (node (lf 55528894308389) (lf 131956831289446) (lf 55528894308389) (lf 55528894308389)) (lf 106115691389089) (lf 1925227) (lf 3408241))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 1062944631225090188) (lf 132505178579145) (lf 1085498367650955440)) (node (node (lf 819742003801809030) (lf 123157382692916) (lf 819742003801809030) (lf 819742003801809030)) (lf 1387137825643986964) (lf 121510733455517) (lf 3178761)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 8389140533) (lf 13134568226422339960868) (lf 3522881)) (node (lf 1026919682631073957) (lf 55531042021381) (lf 68726792429613) (lf 3473789))) (node (node (node (lf 927837191354318982) (lf 126454307012636) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040583343) (lf 5704818709) (lf 2039992)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 104465954168998) (lf 1826911) (lf 3211543)) (node (node (lf 123708011454623) (lf 2031695) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956063) (lf 1071984270166769830) (lf 3211601)) (node (lf 127005875364007) (lf 1646665) (lf 139104127590573) (lf 12080021511))) (node (node (node (lf 82814444134824463330082835) (lf 123156577386536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91880723694654925561987088) (lf 122060220711062) (lf 2072812)) (node (node (lf 85837127537679366701088780) (lf 131953878499386) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 136902151184565) (lf 9371954918371161129118) (lf 3326247)) (node (node (lf 10699336765825203077155) (lf 126458199326806) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 140200686117039) (lf 132506789404841) (lf 3375461)) (node (lf 8560118009301034123428) (lf 1925325) (lf 140203907735787) (lf 14362402902))))) (node (node (node (node (node (lf 1327238) (lf 15436144742) (lf 1327238) (lf 1327238)) (lf 1400875) (lf 1679437) (lf 140203773485287)) (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783081) (lf 6510272537) (lf 2089087)) (node (node (lf 121506572230805) (lf 109964048269376) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184553) (lf 6510321745) (lf 3506473)) (node (node (lf 1368227) (lf 125359358771296) (lf 1368227) (lf 1368227)) (lf 140200551866543) (lf 132506789388489) (lf 3359079))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 97318390292645) (lf 1712335) (lf 13577312605488242360368)) (node (node (lf 17044108140563) (lf 138550008840236) (lf 17044108140563) (lf 17044108140563)) (lf 3691421747) (lf 68725987057741) (lf 3162371)) (node (node (lf 86441664369572614550798358) (lf 15435874371) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4362559533) (lf 1925351) (lf 3522875)) (node (node (lf 95119098552483) (lf 138554572243056) (lf 95119098552483) (lf 95119098552483)) (lf 106115624206496) (lf 15906726059) (lf 3359091))) (node (node (node (lf 112161729937549) (lf 100066027552796) (lf 112161729937549) (lf 112161729937549)) (lf 7449468967) (lf 132505178546321) (lf 1007667)) (node (node (lf 18143619768329) (lf 138550545711156) (lf 18143619768329) (lf 18143619768329)) (lf 101167217803412) (lf 139103322218701) (lf 3211535)) (node (node (lf 53328528777241) (lf 14228774996) (lf 53328528777241) (lf 53328528777241)) (lf 8389042221) (lf 13208400242012188368966) (lf 3227975)) (node (lf 56628003282983) (lf 125908377247941) (lf 132507057873069) (lf 3441023))) (node (node (node (lf 10805715085) (lf 94569274638376) (lf 10805715085) (lf 10805715085)) (lf 62125695688745) (lf 14765695124) (lf 8389615723)) (node (node (lf 828746454143238280) (lf 139650191573046) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107974313) (lf 69825364418591) (lf 3522841)) (node (node (lf 123705863938193) (lf 17047347326) (lf 123705863938193) (lf 123705863938193)) (lf 69823216672815) (lf 62129454243913) (lf 3424597)) (node (lf 1384489) (lf 99135754491495030974873608) (lf 9298226494919463764140) (lf 12483354682)))) (node (node (node (node (lf 2483200005) (lf 2031751) (lf 2483200005) (lf 2483200005)) (lf 102816082665643) (lf 14832771277) (lf 8855513644349823500462)) (node (node (lf 46732801155093) (lf 102266124582956) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 5704851481) (lf 14093884496544902529118)) (node (node (lf 121506572181645) (lf 117660629778496) (lf 121506572181645) (lf 121506572181645)) (lf 9150418326558640242840) (lf 123710025212113) (lf 3211569)) (node (node (lf 29139809902627) (lf 138553498501216) (lf 29139809902627) (lf 29139809902627)) (lf 9371810785588483047582) (lf 136905372803241) (lf 3539303))) (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130303739125901) (lf 1712209) (lf 132507192074449)) (node (node (lf 47832446984211) (lf 105565196386356) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 68725718556701) (lf 3252619)) (node (node (lf 14966595743) (lf 13422420040) (lf 14966595743) (lf 14966595743)) (lf 3959857181) (lf 1876069) (lf 3277119)) (node (node (lf 125905692565667) (lf 139654889193596) (lf 125905692565667) (lf 125905692565667)) (lf 581699) (lf 1941613) (lf 3449251))) (node (node (node (lf 1433745) (lf 109961632350236) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 5839167571) (lf 8523800663)) (node (node (lf 10330320810210796666888) (lf 12214362166) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579116744491030) (lf 121510330736797) (lf 3326223)) (node (node (lf 53330676293657) (lf 15034081376) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 13208400242012120989734) (lf 3539273)) (node (lf 88859811120685952352403462) (lf 1630279) (lf 139104396091621) (lf 10201653272))) (node (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 62125695672361) (lf 47834326425623) (lf 8523833435)) (node (node (lf 10404369013426501156891) (lf 12482895930) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288719513) (lf 140202833862871) (lf 3522847)) (node (node (lf 123708011454617) (lf 126458065109076) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405495) (lf 62129454227497) (lf 3211615)) (node (lf 10920940888539839889416) (lf 936859236700815496) (lf 62129856929839) (lf 13422362631)))) (node (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 102816082649251) (lf 13758931085) (lf 62129856946225)) (node (node (lf 117108525703317) (lf 13892943916) (lf 117108525703317) (lf 117108525703317)) (lf 132503030833297) (lf 14832853147) (lf 14093884494345342271550)) (node (node (lf 990878240020267148) (lf 131954281152576) (lf 990878240020267148) (lf 990878240020267148)) (lf 105015911211163) (lf 1013431976714698912) (lf 3473717)) (node (node (lf 24741763391493) (lf 16644866148) (lf 24741763391493) (lf 24741763391493)) (lf 4362592289) (lf 9150666052579048063144) (lf 3285391))) (node (node (node (lf 110512261243017) (lf 126454038577176) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280693907620) (lf 62128917192721) (lf 1085498367919587536)) (node (node (lf 118208171548823) (lf 13893009460) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 139103322218715) (lf 3416479)) (node (node (lf 12819095703) (lf 123158724870216) (lf 12819095703) (lf 12819095703)) (lf 8389091357) (lf 13134568226422339960868) (lf 3440961)) (node (lf 125906229502117) (lf 55531042054213) (lf 62129722662957) (lf 3391869))) (node (node (node (lf 1433759) (lf 117658213859356) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 51132995625029) (lf 7986667575)) (node (node (lf 88520954929289) (lf 116560447045686) (lf 88520954929289) (lf 88520954929289)) (lf 11437512784544503480342) (lf 8265136760400524181660) (lf 3424531)) (node (node (lf 123705863954589) (lf 15436734566) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211743) (lf 131407277777095) (lf 3260747)) (node (lf 127005875314855) (lf 963883583378350214) (lf 139104396091565) (lf 11275395112))) (node (node (node (lf 14027202705) (lf 13892911144) (lf 14027202705) (lf 14027202705)) (lf 62126769446953) (lf 14899929238) (lf 8389615709)) (node (node (lf 119857371906203) (lf 123157785346106) (lf 119857371906203) (lf 119857371906203)) (lf 136901614297241) (lf 140202699612319) (lf 3326245)) (node (node (lf 8265006124671624773776) (lf 139652204838996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691372719) (lf 136904835916005) (lf 3342687)) (node (lf 128104984289417) (lf 12175328519692063703106) (lf 69826438324327) (lf 14227767303)))) (node (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 1053944579064422562) (lf 663631) (lf 13577312605488510992464)) (node (node (lf 116558702772373) (lf 125355869110316) (lf 116558702772373) (lf 116558702772373)) (lf 132504104607889) (lf 68725987057755) (lf 17114710206)) (node (node (lf 6375596059) (lf 13422362691) (lf 6375596059) (lf 6375596059)) (lf 104466155389082) (lf 123709823778976) (lf 3424567)) (node (node (lf 55528088969221) (lf 16644882534) (lf 55528088969221) (lf 55528088969221)) (lf 106115288670369) (lf 7449976939) (lf 3441009))) (node (node (node (lf 15944059559941) (lf 139648178307096) (lf 15944059559941) (lf 15944059559941)) (lf 1062946280693858444) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 963857191877664902) (lf 125356405981236) (lf 963857191877664902) (lf 963857191877664902)) (lf 101716973625493) (lf 139103053766813) (lf 3211529)) (node (node (lf 35736342749209) (lf 16644636744) (lf 35736342749209) (lf 35736342749209)) (lf 4362444829) (lf 15906709733) (lf 3547567)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 110016824881924623630434348) (lf 3539325))) (node (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 16712007864)) (node (node (lf 101715631349897) (lf 126456051843126) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168982) (lf 69825498701915) (lf 3277079)) (node (node (lf 88521223381137) (lf 2031823) (lf 88521223381137) (lf 88521223381137)) (lf 34638576148527) (lf 1908841) (lf 3244369)) (node (lf 6715398561535624495238) (lf 40136939708425) (lf 130307497500845) (lf 12080701492))) (node (node (node (lf 1220629) (lf 125355600674856) (lf 1220629) (lf 1220629)) (lf 91882494649641645491191824) (lf 6510272597) (lf 2072796)) (node (node (lf 88521223397525) (lf 16644522042) (lf 88521223397525) (lf 88521223397525)) (lf 101716973658265) (lf 9371950412022486253726) (lf 3375401)) (node (node (lf 11208532131) (lf 131955757547606) (lf 11208532131) (lf 11208532131)) (lf 140200686117023) (lf 136904835915977) (lf 3391845)) (node (lf 8560081976655523119240) (lf 1794255) (lf 132507192090799) (lf 15033171975))))) (node (node (node (node (node (lf 1409359877) (lf 16107044871) (lf 1409359877) (lf 1409359877)) (lf 32438613270563) (lf 7315529805) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 139649252048936) (lf 46731190542357) (lf 46731190542357)) (lf 132503030849705) (lf 5839069209) (lf 69827243663455)) (node (node (lf 88521223348365) (lf 12885549120) (lf 88521223348365) (lf 88521223348365)) (lf 136902151184537) (lf 53332555735073) (lf 3522857)) (node (node (lf 1400995) (lf 126458870415456) (lf 1400995) (lf 1400995)) (lf 140200551866527) (lf 136904835899593) (lf 3408231))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 97318390292621) (lf 1695943) (lf 13577312604388730732592)) (node (node (lf 30238247673875) (lf 139649520484396) (lf 30238247673875) (lf 30238247673875)) (lf 3959857203) (lf 53332555702301) (lf 3187075)) (node (node (lf 10805829787) (lf 16107044931) (lf 10805829787) (lf 10805829787)) (lf 4362559517) (lf 1892515) (lf 3195197)) (node (node (lf 99517145063587) (lf 139654083887216) (lf 99517145063587) (lf 99517145063587)) (lf 869299194036617376) (lf 1958123) (lf 3391859))) (node (node (node (lf 9961593105864873607174) (lf 102265050841116) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 132506252353681) (lf 679987)) (node (node (lf 2214797335) (lf 139650057355316) (lf 2214797335) (lf 2214797335)) (lf 12148048020) (lf 123709890863261) (lf 3244303)) (node (node (lf 53330676293661) (lf 14362001487) (lf 53330676293661) (lf 53330676293661)) (lf 8389042205) (lf 13208400242012188368934) (lf 3342663)) (node (lf 56628540153895) (lf 1026937276964864197) (lf 139104127639781) (lf 3473791))) (node (node (node (lf 11879456909) (lf 98967321215016) (lf 11879456909) (lf 11879456909)) (lf 62126769446959) (lf 14295793812) (lf 8389615707)) (node (node (lf 828750302635278472) (lf 105565599039546) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974297) (lf 105784551419033653416149022) (lf 3195163)) (node (node (lf 123708011454621) (lf 117661971955796) (lf 123708011454621) (lf 123708011454621)) (lf 69823216672799) (lf 62129454243881) (lf 3473751)) (node (lf 10920688686960707141640) (lf 128106595147973) (lf 1957999) (lf 12885426183)))) (node (node (node (node (lf 4630814725) (lf 16912449543) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 15906513101) (lf 9372026984762365821102)) (node (node (lf 46732801187861) (lf 105564659515436) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833321) (lf 6510157849) (lf 14093884496544902529086)) (node (node (lf 720662262378037388) (lf 123158187999296) (lf 720662262378037388) (lf 720662262378037388)) (lf 9150449853405433495704) (lf 123710025212065) (lf 3309873)) (node (node (lf 55528088969251) (lf 139653010145376) (lf 55528088969251) (lf 55528088969251)) (lf 9371806279240076607646) (lf 132506789159081) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 117657945423896) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577765) (lf 62128917192781) (lf 132507192074417)) (node (node (lf 47832447049751) (lf 12080144436) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 105180088500219139439820828) (lf 3285391)) (node (node (lf 10671579287) (lf 13893173320) (lf 10671579287) (lf 10671579287)) (lf 8389091381) (lf 59930162274341) (lf 3350935)) (node (lf 125906229436579) (lf 680003) (lf 62129722712165) (lf 3187075))) (node (node (node (lf 1695889) (lf 10469629980) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 5704933395) (lf 8523800631)) (node (node (lf 88520954929301) (lf 109963377180726) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578662) (lf 139103053717661) (lf 3457297)) (node (node (lf 53330676293649) (lf 15301640271) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244535) (lf 16040927463) (lf 3162443)) (node (lf 100616656707747) (lf 56630687899719) (lf 132507057823949) (lf 10469212167))) (node (node (node (lf 14026940553) (lf 11274838056) (lf 14026940553) (lf 14026940553)) (lf 62126769446957) (lf 103367511432038389123694614) (lf 8523833403)) (node (node (lf 102815008792731) (lf 13893058618) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184567) (lf 123710025162911) (lf 3244321)) (node (node (lf 123708011454609) (lf 131955623329876) (lf 123708011454609) (lf 123708011454609)) (lf 106115691405487) (lf 57731139051561) (lf 3244383)) (node (lf 10920940892388331929608) (lf 1044945627757707400) (lf 69826572574823) (lf 13422878792)))) (node (node (node (node (lf 581639) (lf 85772107743256) (lf 581639) (lf 581639)) (lf 129205167055019) (lf 15906611405) (lf 62129856913489)) (node (node (lf 117110136316053) (lf 116559775957036) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 14967070875) (lf 115457101795695841518534718)) (node (node (lf 990879889489035404) (lf 16644571200) (lf 990879889489035404) (lf 990879889489035404)) (lf 104466155389082) (lf 123709958095008) (lf 3522869)) (node (node (lf 55528357437477) (lf 138553766936676) (lf 55528357437477) (lf 55528357437477)) (lf 1441187619047604256) (lf 8855486620552901755048) (lf 3309935))) (node (node (node (lf 756688309946753158) (lf 131951596797976) (lf 756688309946753158) (lf 756688309946753158)) (lf 8707655931444491223180) (lf 101553310987325458780586000) (lf 1085498367919587504)) (node (node (lf 118209782161559) (lf 116560312827956) (lf 118209782161559) (lf 118209782161559)) (lf 1482805) (lf 123709890977949) (lf 3482023)) (node (node (lf 14966579351) (lf 125357748158536) (lf 14966579351) (lf 14966579351)) (lf 4362510381) (lf 1603338648727093284) (lf 3473729)) (node (lf 1026919682362613922) (lf 55530236715013) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 1695903) (lf 123155772080156) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 51132995624981) (lf 2040040)) (node (node (lf 101715094462601) (lf 117659958689846) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 9298167940976811278492) (lf 3490067)) (node (node (lf 106113677910169) (lf 16107044943) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956087) (lf 131407277777063) (lf 3342667)) (node (lf 100617059360931) (lf 1035941177416278150) (lf 132507057627309) (lf 11543085063))) (node (node (node (lf 7674638256168252833928) (lf 116559507521576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 14430027926) (lf 1711436586065690716)) (node (node (lf 119859250970779) (lf 125356808634426) (lf 119859250970779) (lf 119859250970779)) (lf 106115288703145) (lf 140202699579551) (lf 3211559)) (node (node (lf 8265006124671624741008) (lf 123159664394326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691372703) (lf 136905372803303) (lf 3490145)) (node (lf 128105521160329) (lf 1695949) (lf 69826438291503) (lf 14228185172)))) (node (node (node (node (lf 1630343) (lf 100065759117336) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 647239) (lf 13577312605488510992432)) (node (node (lf 116560313385109) (lf 126455380754476) (lf 116560313385109) (lf 116560313385109)) (lf 7084346957107568115856) (lf 68725718605909) (lf 17114579134)) (node (node (lf 4228112407) (lf 14227767363) (lf 4228112407) (lf 4228112407)) (lf 12550750362) (lf 1892581) (lf 3473719)) (node (node (lf 55528894341157) (lf 138553901154406) (lf 55528894341157) (lf 55528894341157)) (lf 869299194036617376) (lf 13355992209000642732074) (lf 3457393))) (node (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 3288719399) (lf 123709085556881) (lf 1007735)) (node (node (lf 963870386419851398) (lf 126455917625396) (lf 963870386419851398) (lf 963870386419851398)) (lf 101167217803412) (lf 123709890928845) (lf 3227913)) (node (node (lf 53328528793625) (lf 138551887888456) (lf 53328528793625) (lf 53328528793625)) (lf 8389140525) (lf 130307766132933) (lf 3178821)) (node (lf 30239321546787) (lf 117111747322053) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 3288473609) (lf 16644276252) (lf 3288473609) (lf 3288473609)) (lf 1450033) (lf 121510330671253) (lf 16712007864)) (node (node (lf 6789122479188201341064) (lf 131953610063926) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352037526) (lf 69825498701911) (lf 3375385)) (node (node (lf 106113677893785) (lf 16912449615) (lf 106113677893785) (lf 106113677893785)) (lf 34638576148511) (lf 62129454243941) (lf 3342673)) (node (lf 8486285992611741450374) (lf 44535120453641) (lf 139104127393965) (lf 12214255623))) (node (node (node (lf 29138736029715) (lf 126455112319016) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 5839167561) (lf 16980476124)) (node (node (lf 88521223397517) (lf 138550948364346) (lf 88521223397517) (lf 88521223397517)) (lf 136901614280873) (lf 1843297) (lf 3408169)) (node (node (lf 11476967587) (lf 16644751446) (lf 11476967587) (lf 11476967587)) (lf 105015911309487) (lf 136904835915945) (lf 3424613)) (node (lf 8560118005452542083208) (lf 1925327) (lf 140203907735783) (lf 15033491552))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b140234b6f879e15125b6c3090cb52dae04c82c281ef04cc07b4b698afa195a5b3c04104751ad635a87328d6f1adc381477d808e1d643d786c28d6b1ad43be4b6585f61962380c7ad0e012d8e0da82c696c307c44efc39713be1c023a9c75307e92d7e54386fe96bb02dc23b4b5b8aba14ca5acc3b50ad614ea5abc02103e12d562da853296a702dc16e476b8b0e195a06ac0d503f11d560e782da832b06540f846af8ed60fd4357875496a3028c5544b4f83860d741674b4d838e15225a5c12f01ed1b8e3bc86e293b305644ec4b49816e0b7a5a3c653038e0b3a5a2c55d0a611df63be85329687158c0e381e89683071c2b481ec967f0db418d4b3d892a03d2396c6c90f2a1cb259dc07100b52ce62ff863b165e0df427886a0966f13a42384b358166016a143c28700b52cce3e88b318a4e0012597c29d0512016a596c37b0d392cae2e18b298ba6100a593c84d164b0f4c238474f80e2093c02d46a78d4e1d3c1fa4b238bde137c3494b2184f210d43134b1f8636125c3514b1d8c9e17bc2b389b88d2b04cc24b84fa8d271a5431f86929637190432286909633230c0cd8994962f180c143863a8ecb1eb43b24b1585162bba589c64f06c20b42588c20f06312c3e57f805b01de0e0418d4aff841a2bfa586c3070cb52c2e12b8200961317bc30e4b0787a611ea582c09d05852c0e0d8809d058d1d463a883f49603026455e4aff86fe0c6257ec5ad0cf12bee19288fe95f3263419f889a95ef0bf41614af591920cac4454af3870a0e1c02d4af189da1a7a577c1a503f12bb6077831e95d7083c18f4ae9812a2af2573c16101c12b9623b87fa95c7085418c4a9986de2a62570c4df0d2128265048318956f049c18d831f02562ada56fc27f00b52b7617e8adb81260b0a56cc38506312b5e1848a6695ab162c32b4ad3899219f24dec59113792b4621c851c959f0cdc191888c959b0dec1be805a959708040be8202947b28f43c24ac98b222b1e182865c958b0cec41d4ac3812a0392560c20f04692afe19b833b11492af62678464957714a42014ab9869a0c6a55bc25300b511e62768478956b06ac1634ab383560b02341c5d50d052ac620984110cf12abe184865c955b17fc34e4aab81f20282554c3d308ed2a9e1bc82dc954b1e843dd4aa3854a0aea550c3790d392a7e0e78004953b0aec4ea8536953708cc11a841b00852a661b8805a952f007400242d983a60b6254ac24d0256016a549c7e913c92a460e782de85b30dd416c4a8f8d6e1c52546c425084e0fc2374c6b90dd12a2e142805a95131e6c543c7b70ef92a163ee89e49507069c1604a818a761df435a879b0c4d29fe1f883ef08160f2a53ec0a101c129ee2ea867a94f3147c41a4a7789da11d2373c7b10dcd29d6404800494e720340024a718fba0012537c49b08c129b62ed867a94d7161c32e47d98fb20012384c7b10e1129a62ed868094cf16443304a6586120bf44614a6386120c0c48b4a618fee251402d4a5f8882147252ec7e900091dfe3d6877e94b71f940024a5982da039a52bc2990401295618082fd1105294e14c863a9423171c5084a518aea195a527c2ff149b16243304a4b85a6292638c86fc948f04cc07a4a4588220f22521c005148306041604a3f82fa001251ec7c10f3128ee1b086909473011c1fa86c50f621d4251bc3b108cd28d626184649467160c32b4a31899e19f2517c5830cb128b62ba86588eef1de43bb4a2b86021972514c7bf0f31289e0da82c08f131eb43c44a25812e0b0a511c4c108c91c8e35c87228f7f1f043df4a218f121eb43e24a1f830e001250ec7850a8d286e09780ba943303c424c4a178bde187a50ac4cf0d01284e3e2871d8f5a1c72508c5d9080527be2d6867a80d3174414a823d00d218f238bc6b90e2d27660b5805a939b27342ae89d9127e24f434f8659060227bc4584a0f860e19623d2c7a50c9127364e6893c941b03bc18d4a0b81320b1a504c20f0009281e24d8676940b00fc11e46cd8e8e1ace02386b30d9927be197833b13dd27f60c181e293f30a4c1d249cd93f2233c4ec893f0d3617fc49c87ef125e0f5c2f3869f069a2734482837311d60ab44fe8a0390e2280618289e093fb194c50049cd8ca627f4413833b116227dc43881c713fe0d344e682d493fb0d3432989fd0cb20c0418488b110e20a94500c1c7059e27fe38f86b70f16151a4fec34d0ca6163443881c70a8e1e2c35b871f059e0a9445889fb8602196a4fcc9d9127e1a7c1bc8383120a0ca447549f78b1a26f23dac7b70f6927d617a865a93e70bdc1d049f185d219624f7c90506e623aa4f6c653032e071c299854713d71dec4f4c7c10f09279e39887198f821c624f2c5230009278e0c0852a93c3163432c49df8f5a1cd24eec2e90cb5276e00080470d521ec436249d98d3624f432b86ad8c5219ea355c0010d5a1aaa4ebc53313ab1c544e9c7a10f01273605180ab13991cee35c873a93a312e42658402939f173433d49cd88f624ca3b1c7b70ec5272e00083f50d561eac3a949c9898219e24e3c40109b11ac600086b30d611c4e3db87128e171b0c3d7870a938b06c41604315862a08e24e1c16502aa016a4e0c6030d3926fe0d38004937b0bfc32e49bb82fe00124dcc1c70a8d26de25e84d1080526d60e585f10a8d26ce1e18460936323f44d7c3251145) (ReplayFast.packedGroup 6 0x325629387b09917147c4cb4c5f869e0ab441d8c8b168e123462f4c8b9076322c4d6848b1927263428b84ed192312044c04c8b8e3a1f141a7864f0cde322c348898d09b6145a647c48b13193236246893e9917122c41d4c89956629d2643cab30f6d321655987aa990712042734c81885e28e263fc3cd08e531f62bb865898f706241604c79891622ea63bc48b131d31d61eb85270ee531ce185865a98e31efc3474c6f968e29240f44c6d86c2193c1568b1318ae0b3a635cab314b531a655987a698cf0c3c632cab314e5318e245885698c3122c49a4c5f8cae19f462ec99f0afa24fa62dc48f1261315e0e18c5698b30d3434f4c57837e2dda62ac91918a72314628c2fb0cb5313e2f785b513d931360cb85329897065c5c14c498cfa23fa623c6270e021e72622c91505f62302621c19716a931062be885a987f09bc3134c3d8b5a14ca61dcaa9130d30e661c8841064a211a61cc327067a223261bc5770cad30d60cb81f09867193c1674c3185f60b0a617c12f017d30b60d281cf05be0b6c059837f00b600bc14681f897530db4176839f17521c2a615c28b06060e7a614c7130e35309e20b841308d1309607783810639308e1c1831898430a041488316983f21f42d88880862f2a6418b805a956f125418f49fd907e066c42c47ff854a0b423fbc2a5059d1fc610787aa8fd70834107872f00b51f4611c85c508051f060288ab68f6f1ffc00247b1902200123d7c7cd00091eb63f080048f571fdc00247a98ff600123d3c7d100091e8640080048f3f205400247938faa00123c7c7ef00091e2e3f984028ef31fc40024773803e00123a8c7eb00091d2e00e89fc87b3109c1ec43d5884e0f521ebc42707ad1cbe3f9800487a3107c1d683d08e571cbc39546fb8e5e1bea37ac72f0de91bc639786f08d831cbc36040478ee6011a3a2c7ab0e891d063d8875080031ec4000473d8f621e4a393c7b10e4d1b0e3d786c28e0f1ebc3a041258e7a049203dc73d00f51bce39e87068da31eb436846ed8f5a1d2a36bc7b70dad1b3e3bc86ce8d971de436540638f42018a375c7a10f3d1b663d0878a8b3f1f042cf417b8f8205ea36ac7c10da91b4e3e086d28c931ea432446d78f4e19222cfc78f0b3d05ee379817a824b1bb409246d58dd6049203dc6d900f51b4e369807a8da31b5403d46cf8dae01ea031c6cf00c51b2e3688062808f1b2c02346c38d86011a363c6c7008d1e5613a8794978f2ed45e34b7780262dda55bc057156d27b62b189ec936b194c4da4b13855a2c4a52cc30714b1073600a81cc8bf3108c2fc44e78842139a1dec3ab077900b6008802c87a3005c1e84437883a10da058c01301611d3e215874e8073006401c4037803200da224c4250891112e212844a817b006c05e40bf803602fa05dc01b017527f612889fc83c300740f041df803a077a306c42b0c19077600e81dc83c700740f144fb885213ea305c42b0c15183e215860e89fb10a427e44f9885213e2308c42b0c212e7612a8b9c81b3006406c4b3d820a2cf234ac4290d29286e00d8a1a983b110c02d4c1b86f20e9a396c4ed0a2d1b2636e86a98d92011a1b4c68f0c3e0994346861f024609dc396836880031aa40004c19838e07b260bc0a308ed30560e38c138bce151a392c73d0e492a560388a94982313ac34f4c0f89da11042894283852a0a0c02d47a58f821e92606c7e9141117760c080048b9317742e484029817136c2384c0985da0b72603c4930d3d301620b84190471300e00d801d05c12eae1788baa8f0b1f043c28544974723bc5d14c018bf61a725ffc819033620ca5fec19b13252fee2d0869c97f30d1c197884697ef0dcc18c4bf5879a11da5f9c6050d392fc62f7854697df0cbc4644be797ce23e25f6c429084a146a5f5c6a70e7d2fa60e3851f113d1e56132827706d70dac396c72d008d1b263ca86c897cf147c47b4be5833622725f1c2a5168d2f8624a831a97bf0a4c1d44bdd869a0e925edc37307492b9e00d80190fa22b9c3e64bd98af217fc31d4a1d8f82287226cc0f909b12f5e566805b05020e925eac21306312f4e4eb82ba97a30aec38181e888b3116429b4bcf8a3e21f25e6c42b084e156a5e5c80500092f2612a8320978f18ec31e84170b42100a5e2c13500b52f0e24984709783104420683ea977f086418f4bbd86ee0dd402d4bbb833e064c43e4bb9803a007c2ad4bb786e60c6c1d280ef165d2a2e276847087170a5c545438987120e2c02d49c787f6271a5dac42b084a18ea5d9c01b00092ec62198626975f00840f64bad8a3e261a5d5c2db03a6016c5d4c0b305b92e9e28f8984974b028c23a4ba38fca016a5d0c51f12252e7e05184db08e92e762d4821a9737069410782329733198c34846a58f5e1a940004b97806a080235fc7ab0d7d0b6617582d881b301ac06c8036972b268432988e497270bfc15f4b91930619544724b8f85160e825c6c549171727a437e47578676246a1fac75707e92e262428982970f066c2b681f0970b0ba416e4b838ac62d0c5c0cb5f0a652dfe15282d296fb074c16d4b7b8b2200d41f74b798b16197a5bbc0a9014e276a5bac19b15452dce1da8530951f136c23d4703951e1c0a5b8c0ab0caa0b4218bc0ef062d2a961e785488e170a44140805a84f709ec38580468f0319dc372caa50f011ae635c86e48d8b)) (q (ReplayFast.packedGroup 6 0x37ae33e867b096a37726f4c5a10cf5379e2d3869c9bcb0ba41614de384ea32c2522ca4508c9378655883c89bbf0fe41e44ddd91de28426edc9e90a913766260867c9baf0cec19488aa98d70ca463540a181ce03940ae80a09bab1bac39b4d399a720c8c4624dd391ce360c1998d9f111d374617f89c484b3095c12c869c9b9f00046e6c74307a106860d082ba85372c443d8428785360a1a6e4c6570aee162c1eb4dc58bde2a2c4d64c5398a622142c88c8c9b33192c0e38357072e151c36c873698a7314c4cb85871919314e629899f0afa3232629cdc5134a323c043855d1b92238c32981c71b3224646e6854718a6066c6e58b750c2a275a6e6c78d0e2e2dd462946df84ea071c32986df0dc21c644f486b7136a07bc0138b7705a60b546d983550d89372e0cd82a517a1372632d82e905de23146d5c33912313666240898112be24ac407814304ea0ce4462865b05d2238c32981c71b921bf439881ef1ae203240138d990a8e1e3439182d305aa36cc6d54d998bce17bc4d6839709da36626e4c1c70ca627a458e8549135a0f345454dc793ba238a6e2c58b19191b3636683d09b8704a405d4dc1812a11926dfc1c7168e152c6dec6d90e3d36ee1e48460983b145c28e84f1183936e625984eb0a2d2cd6322868e83b70bb45de82db05ba076c59a4db785ce0b7a6dac19704da16d45c14db3855e0ac40004db1812e0b1a6d7c3c308cd199633b86650cce0fd2303c6070d3936b632981c70a8e179c6af82ce9b230bec6c84dab86aa0d4c3624d33869a34ca635c33b067e22ac635888c9b5333546d3c1ab0f55369632684df0d19368e2dd8c4c9b430ed42b7853099b70d841568cdb14262dc26cfccd51b3b06ac52e4d9b916215f445f435f855a0d845a38a1319ad0d761af835d0d8d36661a686a09b2f24d41e989769b2b147c2918bca9b27356c62b45fd8bfa18e26c8c3a307520a445664d8f950a22f2122c245048607a25a7c2ad169d35b615680a91ad936362fd869a9b171f3c4258a388ef3148c3bc4c7f814631fa6c4c7530e8a28e427283d09b0f2a1c6c2c3bb033a14da6c1c329065e22b26c0c3610d1d1c3e387827c9aff340c2948a5c95272a4c4884d7d8a461eda357c5eb0d1d12be35784ae8b6f12ac2db8676836b06d40d787d89af71d6421b4d79831214ca6bbc187046534f617183a91a7a0e8a0cac0250329315e1678c5705a135d60a486c69ae71d141e885489ae300940ce81f09adf009c0e681ee9adb0d7c168477d8c3e189c12287698efa10da258c769096135ae4b084029653251420145cd8b9a2ca26b4c26b03e1359e68185d3122935962ea85df1ac517362e685d91ac725642014b29932625445944d6184be0e926afc34d0d3935761368275111d356e1b383650d8935660cd85329aaf063c2994d5585c60b026a9c18903d10ad615a844f0dad00260f4800903dd17b600086ab0d8a17b43a94d5183120b1a6a7c2e30585353620e84230c4935261398149072d052e0a58d489a97108c210868c875f0ebc3d24d49804e09dc21a86ca86c719bc1b185f30d1d26be4d7867d1109351e43a84029a8b122c40c4d4387de0fac03780369a8316cc3a94d3f891a21c269ac35119ad26be4d7867d1a6a26a269ec377165d34d647189dd1a6907ae5af81ea9a7732ec6464d39864a335469bc8a503561ec269ac8e311fe23146648d309a6706f416d4d3186462462697c571176134b619588a29a5717bc325868c96ab1c544e9819316a934a624588389a4f0c8c48b4d258b5e14ca281c6250a061a4a691c5eb0b5e187a690c56d17a5347e12281cc9a3b15b46264d1b8c9a25fa68cc05500960a8a68bca290c3d34562938a729a27171c3404d118a4629ca665c71513a6332a687c323116d2fae5f583bc9a1b33244644d0b87520e8c1bb870a9a1333244454d07891a224a5aac56d16a9341617786589a0724242014d01819607c267fc48d12752f960c98be499fb12342408932817302e423b4cfb8e621efc3494cf98db21c5267bc5630a6533d60f88cf399be1bfa678c9d30a6d33be45a840299db16843064ceb85b60b7c09a80bc99d305340a1885699cf12344674ce591a6100a671c17d03bd3386544861e817302e427d847099bf2a1c29b4cdd84ae077a66dc66f15c13366245898699af19bc6494cd585d20b02669c48b11b133460108ccf87de33361d8853699972bf42994cc985de196a540c26d0b6a10cc5404cc793ba2072662c62715122d62661c47d105d2b863268ae0997715f432e4c938c9617bc3474c5583561eba4d7c9af0cfa25cc41d88ff1352315465d89ad193a324a660c653038e158c2a44c9d993a20ea65fc19b191532ee0468cbb191d32f62b783b50a6d32ee1b0866f0c9e0ab428b84db0d221f243918717168e0aec4cf819b14a2265a65cc48112fd32de4ce851f132932d661482ba996713742708a38996300ac2b881f0995f147c4ce4cad956a29ca103c56d0a6505ee103817a995700940f64ca98bce27b2369c44f014e1b4a653c989186e261a652c89516522282651c48d11613286246890498cf122c4854c5f8c9e070c2f982cf14261a3a4d7cc5f11fa0c8c62f88fd18ce26ba64fc48b1315319e62f88c305920e446334c5f8cfa317c47f4c9d891625ca64dc48d1933267c5b4893e98bf317c4b94c97933e) (ReplayFast.packedGroup 6 0x314447347e38fca11e47268e331192223447f87e311da0a9473588fb16b623c4736807d08ca119c24d83c311ee16c46ac8e530ef61dfc13b82650e321ee473186630ced39b673588fb1c6623243f2888d11fe39b46f54b5b9cd623ec23c8b5b11cd39b65ba89d51ab139ae56a87e49cd31c644f482d30a92399e0518bf491d70bec16047e59c9a38cc475848711e615043f283d71ccb030470f4e63838e194c1698b4701520daa72dc5771cb539866498e5f94422c7272ecdb30d89389e0e38e2719252f1e22083f1006e01ac0368a5f0a36124c5e34e5b8bfe2ab42ad852704ae0772717c49309f5389e50982d488f311e432b4e019c4e23e268bcd170d1d35260f78a4905a9022e040808b000111e61c88e4d03ca223447f847911f215f44758341108e123c47a8e2f1c9a03047198c138cb60c2c474c099146911e62ae8e4d1c6623243f188e911da194c0e3847911f6162c2c188eb11ee00ac6098e010e761c8c3798d49059e0b540f681ef055e0ac4054819d04c6276a700c55d08f223ec2c588eb0b0623dc60985410fca0f5c71988c9038e194c44688ff0f1a1f242a385490bce0f3c4798e01120239666058b989c5f12344784e018b1623ac7268e010d35304e726802b1c6623240e386530fc623a4476834d06ae24045c6878d182538062768e00971b0d541a987230de607b40f7819d031e09cc5bb86c50dbf36cc16944799c9a38cc46482750aba071c36f88eb005607bc37e871913d22c7448087010e6a15043f283d70ca6151c2a485e7079e23cc34e834d05aa385c051847911e91b7e13a8e331192071c329855d1c9a223447f87e311d223b41ed858711ee16c47298b83115606240ce818f0dbe38bc1a983551cb21c7c5c682d31b661b141ca8027058e01f40664b8d838e194c05380ab16ee0004013874303de0f445c64e2f8b0e23dc44688ff0b6209d471988c9038e194c2ae8e5b0c8a2d1c38d871f150e1adc36c86eb03de152471786269cb7223447f858711ee16c413a8e331192071c329855d1c9a395c4808e590e6e1c7c3dd83971c2e0b5433b813b11ea02ac24d872d11e539662c388f7111a23fc2d882751c6623240e386530aba1adc4e986d90dd607bc29885490c4e00841d883cd085a0fb272bcc930bde345a72ac6eb0c3d394e0cd8b829ca31efc6494e4f911a375c47f4e4d9042223447f865b060e0c046eb88e69c97194c0e38b4107ba15222abc55705b538ce6648e3311cd35662d88d589c9318bc5504e4782520b72722c2f31a19390e2b6819b03d139061ac835b147138fe1d884689c7b17cc2f58a389c7710cc2b28b089c7316ac10e4e379442152a71ac55f0c9638725f8c55f17e12dbe32685ef16dd38ce4468e2b11fd38c61fc84931b752d161d88b4496b7223447f865b0cae3324182830705f6232443588211156023424688eb0ed623dc2d88b7503362d6a717c3cd0042157421683df11d6161c47b83ed1c5b0ec42984e2b9bae0ba46354e2983b20b82713c52714b538962b189b89c47177c3404e2187a6387e23b80bb88e204dc05d4e1d8bde151270ac66b1c2935061ac8267072d16be2d78d408413355c1044e1b8bde324c349866b196538563368a389c1712e42324df18cda1a32640c435190137762c686569b331e143bd424f8c7a18d4127861099ef066c67b488d911a23ec6cc8ad511d5366644688fb1c2a37c44784c1398261a72624c2ff0cb52236446886b18922db44104d0d8afe1962624cc4911ea382c446886b17cf164432b49d18b6a187a446cbe7119234344738c4911ea366447889d10cf616b444688f71bba381e25c867c911b223413a856d1b6a23e45b488eb08663816313879b150e31326cccd0d11ce2f9c4648c4911ea184c477867b1c2a23ac7038847028e386c33e85cb0bbe100c24986570afa23e46cc8e051201386e70a88eb1bd614b470d4e078cf6381c2d18e1b11de19f42ef8dfe9c3719ec2d186130bc6386620b867c9c2b312424488f497cf38542b6856717cd38564f786571c2a34344738275189223d424788eb0b0e15f447b88f91c36187c2f385ef12021a741a68e171c321cca70dc79b1c332a1c2998189033633544554e17829a0e5a70ac9f51041384e182865a9c230dec3064e0f8bce1a6a686cd0d161a2082686c657189223d4686886b0b22382a706c1631b970a5c1d44d0d9b963432703c67d097a377433d4dcb9b9631444554dcb9b9601f4042808d108e2af44784dcb8cae157462488f51c1a23e432981c71c0e23ac2c3858b11ee23ec5ba819b1b961c4438a89e913a6151c30a85329c1b15f4705c48f11d538260cd85369c0f3124700c48f11e937fe25e84029893312432d4deb8ed623da624cdff189223c41838821060a21ac17d88ab05de2324703871513a623bc33d8deb0cfa16b447b84c5096a100c2e58e010cad381e0468b751bd623da624c4c10ce23122702c69f0d36380e12d860c96b727545ad4e01911a15745a283b511d61644626886a9bff19f433d88e711de131426484b50806172c61c4dfd898211826fdc3b108c137e62e584029bef1e0c3798cb09beb375430f49d18cf619f42e589d09be71c644f48dac9be319ec2e189d10cf937be0d782c093ff159c0e385ef13fe0b4a6f6c9b516ed274647789d093cf2d1c4f383969b33159c13a85ef1b31))) (q (q (ReplayFast.packedGroup 6 0x71c7938f230dfa1c4472e8b750312065c46288a5138623fc1a78dc4938720444b082c713861ec4107831f063204c459e8af301ea110c275851293870b1c40889610f620a6c1078387070a2bcc18f89c308863ca659e851c9b8b071c32982ad168e1c7c36c85470a920f346e28981064e2184474848112e53c9e3b589970b1626942be899f038e157479186fd1cba066c462818900fa0b1a792c32711fd3c8e329871913d2151c2a485e7079a37144c080ab1abe0b52790c9811e37121c49f4c358c9e071c2b185490f1a1e2439187c5171b2c6c5a349df8ade30d2370c9df03dd169e32b858b0aee0f5c2d388c50cb60c041748e1e84c7071c329802b171a098a2d3c6570b06265c2bb899f0b1a22142c583d7127e157478d80a30336392c47180b7107612344b9865b08e233242d382d7123218b437089d30a6e0ec4230850d09261a7405c46e18dc201f4232850d1e3f123c4c645a78cae16344428577133e160c4cb858b127e157478d80a31c96238c66482f50b4d392e0cd82a50ca6071c169871b0e3e2a1c35b86d91c9614da2d3c9190cae16344428583056e15dc2c583d7127e157478d80a306160b5c4cb883b091a25cc238802b03360adc4cf8f1f0dc21adc4e981f119ee14dc12f85ad076218e423384610b4e124c6b584cd01353c7e238807d010a119c23288610822124c2618d6b1bce02e2370c7c70e2a1b8426d802b091e033415d898d072a13b458d89ac99f3158c67c4f1d8e461e0a78dcad51e3533e632981c716ea33e42a44f1b9e3611da131c1c70ca600ac39186f3168e0b545a081ef055e0674139826316ed3c6e61b83d69e33175c2e28d6a9d130c244f0477d802a1df24e3c04d138d36261d68d88985b192c7444a81832e2a02369c0031859020604086d286d3352c1b44619883a18623becd4d0ef9271e00f89c69b1310846c445ed884617b2725c5691c952a062b88a80804b00440124e118802384278bc2f713892236182888c9c7b108c71e4c81883a32023f2c0150fc93c5632989b893ff193c4ff4dbf8ca636fa60ecbed183932ce2108cb29e27159c6ac43bd87560ef26c5c84f1b153c460f289ae985b0bc46164dc985e619725b7c55f16dd2f1e2c58bc68567007c6e4417b856605ea369c2b10da52dce2b08b729d1b0c247464dd39c56374a69cc3291a7132966b28ca48f83012c3e04f0f81321eaa786c0930f5d35962e58d649e1722542014f0992ba100a742c01d1d090f6600f83d887af007c1eb4f078306077a72ec56704ea07a2012c027004a397265ac2a5011a32d41694f0596e21c8c3244a3d947a152a781c6f303d13c063bd85368727158c0e382a5033614dc3bd87830e3227a437982d30fee151c0f481ed015e091c1c9832f00be0daa77fc5cb0cf53bf6025802f017e039a77dc96508053be6458848311713bde49b861b890625e230cc61b0c313bd639a8396938f18341eb84430a36144c0b289c69de71d545394ef19a2a2672777c319041e29ca774cbd50a551b362f7855f1db23b843bd877f086a27a43ce8e351dd21b32776c1cf14e53bae0fd81a514e53ba62da82610c3d3b9e2e3867a9bbf377c2304ee58036007c23b4ee38f121f1466b4ee18b6a3b645448b0887ab007c1ea4edf86da0b6a76ec1d306fe0b6a76dc4d10cfd3b660cf85b51d353b5e32e85890afe0f5c718c4711c6202e276ac3a107460a147374ed39d760012768c56115493b3e16f813505b53b3641d881d0676208a765c6630d193a5e31e8e970c753b261c1869c9d8f0ea41d0837b1cdd3b1634f8ec38d36096c6f4860c953f2a7c16f4ec195061ec275fc5550d353af634e869b027213e2522ca4508cd3aee00d801d05bd3ae619a88489cfb148c48842a183f639f41504eb7947a187a75ac03f02252a7e00e8a9e9d6704a405e4eb18c960d642fb868e9c03198c2d88e009d5f2a0c3db4ead951214ca755c2c1034e1f62754c41307953a9e486826f11313a961cf825d1cdd3a8e1b683a09d43169410d49c186f6270274fc5b11d353a763278d5b0d8a13843484e9b8abe14ca74ac5b10cc63a5274cc64b17e13a5633b864b1d293a5e2d086109d2b17bc3d989e91d27157c2a34cc399863a467478969090a259a747c48b090225da661c82d198620c2746c5911d1700d41014619990218642cf412f825e02f2744c7bb0dd61ecc3df855f0bde2c24280868c9d0f076416f4e858ab20f5a741c77f0a653a066cb88311cff12344b44e7d83f601b40ff4e7b811e02144164dab868e36aa73cc851080539de2608dba942325745084b3b824e2cea595c95d165539b602b8059071d393e3c58004855710ac214869a80ff066c155807f057523f623c88fc9c5b38b42304aad9c9e2ab45978e6c999b3334230473f946e14da1dec6a50e7e0ef2596c6091659090e1e98a8a847f090c11f85469ceb066c29d4e7389a2174c3404e6f82c639ba738c29905ee07ea383c7070eb139be0a9805a9cdb2f642228acc9cd7170c33d4e6386f20e8c1d08e470e9d38462498c071c221a6a727c5ff0d3604e434e4e4d950e368a719ca8b0cae15fc2c883d69c03157c72b4deb82ce0ea25adcc6b05fe375a23cc65b08f221ac18288e705fe393a446ca670cba15fc1eb8e1e8fcb070c0df89da8fc7126c71f44799c021f9423c85631bd511e63f188ab08f2) (ReplayFast.packedGroup 6 0x22b2377c4a11d291b8646e88e51d3e198c728877a8da31efc38c8be31eda239215fc093057d17b622a833b117a380446344559322066c45f42d587223ddc19d88be82a322dc2d882750ada054445d84330c4e1e6c5438da082a3000c7948117082e100c2d0869b09da22e461786551e8e00ac0558d488103128425585b104ea15b4040877b0f061dfc38c86f30f3a07bc00486271f0610da040c4a1093e12ac2d882750ada0eec16a86e103de1bf438087190f3a0b34313861f0026046421b85ed0ebe02043788150877715b40ce83bb1e850b5600882d50f46189c21b875d0eb63e0c35f86ab1b661c84016844f014e1b3a16ac0110e761c8c1cb853108aa3e0c21b86270f321e7436886a50d7600b406282cd85aa190416646d185620204368802d02321afc37781509f0700443ae875b0d7e1aac6d9802d014e0b327c0c6ff03e13dfe3e1868e9ecf193445c478189361e02117c041041e2bac1178f831ecd08be1078041045e3d726e6c2ef1dbd2bb62b6839f19ed270e5438cf6845f2bac1078041035a04147c08df9135216b411789c315d9285e20b81129387097c4cb8973134a079450b88c519aa0b1c4718093107632347c889c31b9a01b401b49c3918a33544718527133e071c4e14dcd8caa194c4c0899f07a615f453f49c3918a33544718c8d1b9a26942b6825f03de3dfc38f86d90a4e267c74985ef091626b44e1898c9eff032416a4dcd84be26942b68f7f033a0f6c495880f0dfa1c644f48527133e071c3298b470a920b546d980ab1b993dfe5c18f7e942f15b4107819b0a661dfc3ce8527133e3e2c50b89ac9f230d345884f8f93d21efc71a8d2b079a302a7c6c3571f093e2e611831911c60d347c24f8985ea2d227c3c08d1071140e39a879d0a060e5a7c2cb4314922f8a7c1cdf91e313e0610780411ecd35ee3538d7a95db22145768ade9eff149c4cf4f7d8676232a56fc00317360a3456f4d79847208cc2d68d789ef704642fc4bfd91022ff44604f79932a268c2d889a89eef3ddc48d833b118d3dde3318c931cae1f0c13a8a871d3e24427bac8671ee7221419d886c872719541c94f71922622b448888cb1e9e3c4a7b7c33b1181172643e8881110e380443f41ad835a172411d4f6d8cc6324a7b5c8c104ea219a617c131152a093402d806d01c203a416b8c2e8fa3083c18c831f026201040018aeb05061f427b4c87b04ea26227b3c18104753d963318ae09ec7184c7a5856b10f93d864c688bb1ebf0cec4874f5d830208ca020caeb00813d6e4878483120937e62ef8df89eb309d45c1404180822aea3e8c2390bae1f427abc1ab1415041657581051e822aea7aac8c1192622fa7a6c24d1e993d467a88f531322159c4c94f538ac615b44cd4f5190fa22042af887e9e9f0a9478e8b469e9b30841c641058a46083c5228f4d08c2041418f4f4d841e0f24209818116cd3d2e7a5856d0ae224da7a5c9930ade24ea7a3c33b10393d0e2d8853a9e830efc26684609c330bfc68647979c3219ea2fcc4230d8a011c0008797001209d42fc4c3386c230ca79bc0030f1d3cc625c84cb19c92bae0788aea95033d04160439f8bde33821b8c3b515010c56470831506e20e6c32d4371873e3cc44548af5073e232479888a906e21a0c19788e29e63334c18a88d30fc2054c59783a095c718ec2078636873f1f84469831515c639ba18ac39f13f23cc41cf829306e21f844698a99007e044c18a80f10bae17146724f3191920dc41cf868311c63d0c1cf8f3119a60b0210cc21919c90e7e1cf829d1e6e0ea21cfc39f1e6f222c79b8f4711c53cde1b88f370cfd3d1e1a28cd311510e7e3f088d31e8e232454c839f06353d1e1d488d30fc2222c1b88b2f074604c4089804508363b6c19988e2873f2a640778b2f073d2b8e57187ac9e5b124c34d421786de085a669c2fb11c12fbe1d483a3053a2b321b8c3711152334c61888e086e33cb45f788d511c2195c3f088d30b16233c246881f060e0ea41d18b2f05260dc457a4f3f96f20c1c5e34f338566387a796cbef1e663cfc3f088d3065e0d14464888b052627e42e282131e5a2a6210bc21706312fbe79987e111a639bc08081631e8e2fbc54c821706393d2624788ce9e8f059c46c815f103e3cfc24588d484330c6410c87ac9e7b0a641d44cd39e7a026404988d5103e1eb47a38f49098e334a7a4c52919c93d1e79e8093103e026446a84b719a53cce79988e29e7b22a479e888b1e663d161a288e29e8306043d64f3f899a12ec6724f3d9e7a23247a08f3e9e870cbc4544f41882e171467284b711b212ec46a85d511c60cbc45480930916207a79fc293021a08e411e817f0f593cf6149810d1e7e3cf411c4f3f882e17146728ab71e7b083c3d64f3b81e20c6a79cc5a506313cde2e985c319ca3cd625e867c9e6719ec73984bd0b8633925e2c01907520e8c126806d17893cc60d587ac943f11dc238801b0d2a287c1904f2f95aa25ba796c03f04713cae0cc818d0d5538ce2ad852715422cb40ee4dc78b9e17046b549c39386314448c49c39022270c49f8f210cae38cc27685a70cb6157444289a505d200ac13a88e318b2371c793cebf1515371e4cf83d70ca6071c23980a31a91270e32b89c31b8d3c8e243898096b32d7c5ac4dc5930211fc49f49c38aba162c3b5857d0b2226944cb899f110a)) (q (ReplayFast.packedGroup 6 0x101602b82c7167a19f2126c1970f061bcc12689091b9a234c5a0802b062f2c34415424d8de6065c1348b4311a60cdc66a88b4835b01641ff81ad030e086a0d6c24d035909c615880a705a50936107872e843b11c44a441ad80b20ffc0c3821c83530bdc54141018c26149c18b845703520fdc1ff8909060a19ec33e8a4d0bc6083c145831f02020ea20d4c45102a2000c2fc88ad1206241c3f38081111e244c569890f0c2617bc13882f3039e3b740d68755035201741a689110abe3b641508ee10ef609841264271800617e448985ef15a6243c0a888ad1206241c3f38081111e232c2f6846b0a52142420284d10d021764488855f1db20a84770877b04e2098421987bf0d9a0d9c70d424d8f7e09322f6c0030bf22b4c1ec890d1eb617b42c884d10d02104c20783ea8bf30c1416a4457862e17e422b460b897a28622fcc5f915a625340a888b500b2015c34283910c160e345888649866e2252305c42708520bcc23889490906299c49745f98f2e17b629485088b9317bc2e488bb113617a613782a08b9317bc77c85e90542172444c45e9872209bc75385c98906224a29dcef71309142620180f10a0f061c18f4457862e11461cf87970cfa12f455d439f885610a434d8964854316d4150431782a223144b08081114a149c4cf892b101e000c29181870a52265c18c831f1db2157c1a680f101de1dec20189e90f7e101419b8919060a2fdc1b68a99071626b4471805d1bd617bc6498693136a26343358cb285433b642af8ce0835306a42c482a085ab383454c8ed4849b10bc70d41ad9d9e3b7402d41a3886618720a8c2ff15050206293800e80ef187c4ce85ef135501061cf8e9a801f000c10780411b42003c61280811f2201da040c2830bae08e203bc041041e003c6128adf184636841fd822f00062bac0d68f510c16020403b81ab046608ec66a825f0b5a268c4d586631cae267203bc15100ee16b411c825f03462444489891b1c0224520d1cf6f0b6239420a8c18917fa08cc12f81510bda1bc203bcf510ce23dd403b82d51edd02061b681a280ef244c7bb8914801f36841fd822f020a000c575820f008206b40078c2117ee2e6c11c8233180a16b42eb840f031206ac30581a3069a2a640b18077022e01f404f80310102237c37088da810302047a8824d117a264c4c882a505761b44388424d849a230445f88c70bde3a6c329866318e21dea126cb750e221c5438c89d317c614ec4b683b51271068e10780410006308411981ab02fa368411c840f180a0414752825d062e39bc03b811701b6027a040c88710fa21dc43f88691102219c331864b1d360a943bd87830efe1e9438b87b90cee115c551400f9b42000c10780411622114454a800f034a2b7c11d80ef142d003e0018b1100822bac10781ad045e36840408451152a041443b886d001e175c11d81ab0676219a007c87d10fe21a443687d310e61144126825f069a1014107821f02f23d444408c1f0b920a8c02e8075030208ec20b81170676219c0498819001e1ccc3c3879b072e26d4313814d027a1acc43d875f0e5a10dc23f8878801f21bc4398a870f6a3a6c298800f0346147437a887b09421992228c20f1eb9054612f82830b9102060408151162102060408da1045e083c02082390466175c0d58f6f1229054604081e51b42000c575820f008206b412f8a9502a2114411d85ad082e175c08b89931336237c0498bfd1705114612f834d01022bac1078041035a06240d587d1185d05460018a9504be0d340408da1020a2bac1078041035a054411d81890356027c617810f01de0a0a0a8ca95082e175c207896f106e122c28e8988810307946d08405045e04140018aeb041e01040d6817901f2184c0a881ab046608ec12f8d190b5a105c20782c706320c7c03e80fd01263d3457980eb00ba0204411890b0a3a122c4874119921a0296243890481030d340f286131ea2029404085330f061dfc39d86f30f3a0e5c0f484511c2e0462228c835077b2e0c40f41199bc604f43be40a5906625ac245851d13090206040883512da147466c4081833a0d34040881f11aa122c28e88d88103071c04087310e661cd439b8719150e1ed438086eb168e0b3429881ef1a9a189c158801307c20ef2040c653038e38041cb80810e361e1c37f8b47059a3c542a489b50562004c08c85e9075a17e2040c397038e2a1c29883ab01021c644f48b47059a3c544da82b10026046421189da81032a1c29883ab0f6a0e5c32981c71c021bf43cc81ef1a9a187c313801107c217a42f885090e421c8c3ae83bd014a141c0408675095e114432440a5802219dc33286430d821acc36780a500590ef61d583bd0d620204332475d87561914158867701020ef2284c1c7168e0b341588f7a82a308bc0018aeb041e01040d6875d0de2115413a8e51033622a40a888c706ae38020a8c00315d6083c02081ad0eba115411786f11ca2066c4548653038e04146d081890476103c20b8ea90b5a079430982331a3209d47a8867106320c7c1a68a9515e6045c0368f291ec2054445883ed079a15243c689e90e761e641cb85090c4d394619d88bc8ebb2bac1078041035a08bc728827506761d72728cf911ee136865758aba985f266c46f89931f0a23023d1ca4916851d7645e88bf115216c45c146f1831208cc61089110336) (q (ReplayFast.packedGroup 6 0x1b865af8de2878f1b842298b6914a22ac41e346e1986e0ec41fb86cf0cae2da4528855d0da225bc498896b04ea00ac0cd8cf3170d1b465588e768d9f149c3db46bf8c963bc2332c57908820faa202c33714d2228a1fec64b07fa10144cf833910c2131c25b85251ad514e62d389a4880b131425a84c109921012284c48d1279101632584050a0f26742928f08880b195c202833918822132212cc370afa24ea202c02b084a30dc2028275085312344b74425891a25b2202c6570aba294420281f10dfe0ce4543867b187a2162202c1e5067227f21fec3f70c9a193c32586850182261c4c688d907fa101419c8857099e25dc74080b8880b12e473f43fd87ee193c46c864d12ee192c4c386851b2e2f0c05c43f7809e122c19d83f706720c8c19b885311fa225c11787aa87ef0cec245848f09fe1934327864b0d0a0fdc19c83fd080212e41cf43fd87fa10942678981133e101449f442587fa216c42a884d080b0f4c05c43f78c96193427f848f06760fdc0608461080a24e449f851f0792104c34044058c9a192c34286411366118423283b100fa0c8c47e8405084a25e40cd8c37057625f438a856d19e1109655483d31976387c16b8a1e880b0adc3208455133e264415d871513a62bf429c43ff88ca25b21fec8e311aa133c42243f7933a25fc0dd893c873f25cc43084cd097635aa126c4cf0972132c73c41dd88ca25ca0ddc52717662aa20d6c33b067226a4518885e80af26742c6899a809f25740278961084a10a4126894d00ae06ec4a24057835a09344a680571212013c4b081dd05fe22d419c8ad310a106b635f824d129a19840d6882b03ba1644246892e835b013c4b08425085206b4289892f098211fc4a242ab8afe2aba126c6bf090624bc12681ad83ba1644284410196e62a2430e405985560e5a02bc40503ba0c140d6861307fe0fdc02b8b8f149a178a02bc101073e1a1402c805719920e3a080c72f009e07740d683fd00ae040407a8506880b013c202464982be30aa228c2eb05b5013e4ae81dd009e384c484404f88a206b430983ff07ee19c42f0832906760cfc1a088ef116a225442881dd03621fcc02b804f058e1fac18f8103820608ea0eec1dd10e918d621886268bdb1f9416941dd83ba2572281c2f9144910ae0e38bf0884f132457e431781f203d2126c485105508763e2850283bb077445a821d129a09342138948843b0c5c10e81dd116a015c02789fb02e22fb210ec21d129a09344a481dd116a109e24289fb105508762138429043a077445a865b060220ac21284290a26130c21543178cca07760ee8909062e07744848cc9073e234c1528427085211c44a485ed015627fc0d6442b890225120eec39f035a07742f7856704ea0cec4b0842b13de187a215c1dd067625843cd8a870c9219ec2d685db19ee2542155cdd50c49077619d81dd069a0d4447e87f300ae013c19b83190fd622520eec96112aa0ff41ff83f703ba253419c8ad31cf107764b081dd11a606b419b88950cf616b42ed89510ada066c74181ad04ea1cd43ce8e170c4e20ac21982f5197624ba0eec1ad04ea07941fe83ff07ee0b241cf82ab12aa07742ae85750afa2544497819b06760ce44b08e7914622b4c33d8945129a16b42198cc485570d5c0d6827507fa0ffc1fb85670bde0cec5f1833912c21c7473c8ad30f8a140c4a641ad884a10ac4ac81ad12ba1b3c4a886d10dea242431a882b06120c0417a8875116a234c378819b12aa18e412f82ab1f1a259231ac95d035a2564212842b0c6a162c497824d0dc11bd6368895d035a25642138425085210ac18386351056162c497848704391bc64ae89590aee0772370c48712911b4632d895c8d9f06b44ac8425085625742c186348d9b024c16346bf849a2522318c02d0d7e1b1a0a7c14f0d6517e60e382cc8b9b0b9c56d44058cf6258214fc2ad18650936213842908e106b60d6895c8377130428941ad92b20ff41ff81ad12a217342e88dc7112a06ec1a288b48377160c19f8b65121106b620281ad0b5a25641ff83f70a5a17e444a85e5053e18c40dd89dd0499115e5438b72849b22d419588fd06320db419b8908837715dc4aa88950da206ec4778457112a1b34134890903c30bec1d041bb83ca15dc02c81e10b1624bc4aa889500ae06ec36686cf04d224220ddc8950a5a079445a81bb049a33da368c8d3055615dc4aa805900ae0d341c68e6d0d9e22d47a78cf68d9f19f418f8b3d18611b364698c4b11290a7e44a819703ca16b402c804f084a10ac31d825f053e341446981dd170625520eec059179a149c0ee45f9880a25641fe8d651e3217e42f64675833607b22fcc1e50bf222d433a892f0b1628ac0278037151919d61cf8675121217e445a85410a5a109c21486cd128a11c44a483cf0d9e253426f86d111a60d5c61a46d187fe278c66a46cf80ae013c212842913f6144c5f684c302e11b364fd848d105519d62fc866598a222d22fcc427084a10a4215833b12120a4c31d858b125e11c45868949090e20aa202c95910ea10144ae828f0b1a2ed22f6c9550a4e1cba202c40510e9142601a8a8c88af0cac45a4405912a10141ff83f70bca1146291872e880b25640d6840511de1144192890888a323bc19588b503521cba202c451116a0c7c20281a70e5d1146212842b066e2424529858d12b9) (ReplayFast.packedGroup 6 0x255625e85cb1df50e66293879e843702e406082b712aa285c185839915762864197834511fa222c1b986530d3a227c30286090a4e086c5fb4a1981722aec4718885114a194c1958343133e23f45b48373127e1a743028a190cad2aee45384f7868a26b21ccca1712aa13dc47e832f065a0e644304a198aba15d44cb819b091a25cc1cf84548733013c4718653133e030415b830b017226b44088a1907322b3459682b70a4e00fc71c823314a206da50cc0b9157626b227bc0c1056e285c18580b909ee0dcc40a88e50ca62cc44d044f7942e25545888a1915760d1c3d380c1056e0c2c58884f700361f84329865517961ea45788aa90f6e123c79b4abb91c62a343298af1133e26345b48aaf891e24fa54ec8450caa2152546c8e30caa260227bc69f1622013c3d686530caa2f2c3d48b2d09ee39bc3858bda94332c4405c879e942f25541778a19142e287e55f8919068a223a50cc8fd1ba634c250bc04f12aa0bbc4ff80b90eae0e0c0408c030009282619d829a93ff36ac430833b10911d5e3ab89ac92ab25544ff8a0911fa2bd4195832d0ca6227c4208a3116d2341c44b4a0993fe030415b8955061619ec3cb867d14120dcc0278bfb180e100a504c0b9114e23941a1865310c626845188b6912ea12344a049ff809e030415b8955061619ec3cb867d0baa172c4ff8a0911fa100c19684b91c2212f4429848d16d22132504c373180e2c4472749ff81723bec25a80b9131e3bec25c848b12e925965f08e4e92ab02e4177895512c9276e33e87970cf62b4c25a8e790b9621024b2c91b0f2e19f433d89651a06172c2d2888f1846272619588fc92cb301c25e838312c321244aec32d11f9255605c8337064623f44aa88a70cfa1e5c33d83831846301c2d28f0a92ab02e419188fd067225541c18959809e218c040879e92ab0c8c47e8c031411254677588a2929323f419b83391146217c26486810b96177c78484e9143102e605c86be91df01f40428abd10bd225625c84cb1e1107766f0846081730774327864b11de077432580b911291fce19d89128efb122c4b6407580de01d410040b98c96193c32681dd0efa06ec05c8e451a7e21da3c0c5270f5902e6325864f03ba02e43c088dd10d215fc32e830511961fcc2618945867221123f9c7810c9e0774325864d0efa237406087f28f03192c0ee88950172077472287811992130c4368339107d1e06722864b03ba193c326877d0f020774247887a8173192c32781dd017223be46e8869116b15fc32b40b98c96077405c889590fe1b46179865a817302e466480c10c96193c0ee864d0efa22541ed88b50a5a1b4432b857f1ee5234e19d888481730304342864b0c9e0774326877d112a0f6c05c887f07ae0bcc23b801b1dad02e6325864f0c9a07743be84610d0a030444a83db116a14b41e483f90172154432b48b583ba22d42bf857510f922d60ee8dc9179d22563c0894511b91e063c0887f127221461798a668f031e046e481bb10e11e062bf857d10e11df643c897b1c8a235a332c347065e217c1fbc6f511f9077635f88510cca0774327864b116a0fdc3c0877d0c9e332461b88de8f0319343258913121a24440cd81bb120a15bc22a84cd868e212425d84cd0c7f149468144558c821194230807d07622a721fbc8b510a2079432582b70c7e184c469845513223d4444a85b107ee1e0429948d383ba199442888b511de0794327863f12920f6c7b1895111b6066c46949518cca214445a81dd199223ba4a6c48f130925263278cc916d2233a4a2ce21119d24be19788fc91df18fc488819b0ada234e44a85b100fa14cc3c08464916b192c32781dd0cca234c42888b507b623bc49789451992238c26088d8928b193c32588d3116a0f6c49784610792104c66488e313922362497c919121e242626086d18da21182477c64f03ba192c469848f1169234e46e8cc9122522d65b4882b120921463258caf03ba192c5d08cc90c96193c52888dc8fe7236470f83d31e911996327864b0cca1fcc3be87f30cca193c4288cc911a921463328b6910a12256320819b0ada21d62d88bd290a31fcc332864f091a20ae66488ce8fe70774326864b12262434485848d037624123f5c48d18c11f46499848d12cd1df666488dc8ebf10a449d466592e2327c3aa89a90cca1d763ae88a28ccb02343208193057619344bf864b133a1c544e98cb703ca0304246893d0cca268c2da8d1c8ebb19f426284b51dfe3c223aac32f068e0d14397c8fd0e43217c381c8a30deb013c0408a728ccb0f4c2bc852508822cdc3328f0907e21044568806b006d109e0ec8a7283bb0cec0ee43fd87a62f1a1e3c52714e90776326864b0c820ff41e389a91302267c2d389a504ea32fc0ee82bb0dea1c5449f86b713a60f4c28f857d132e15b46688b8683bb01f404681dc87ff179c6fa43c787fa192c35f83c70cae0fdc1ff89910ed6160c49c899b0dea064c534889e87ff192c1e383f70cae1574320819b19960aea1fbc07d011a0ffa1e3c3f703ca193432580c10c820f1c61b8461084e25a46538f69011a147c4c28e81033615b424682bb126a1c542be83ef0d6e2d5a213c3c708c2195c5b48a510aba109c19c8ad310b11bd632082bb0e06378a213c64103361bd4498808d06720aec426871513a6109c29946f5891a0ce4378cad310a5))))) (q (q (q (ReplayFast.packedGroup 6 0x195c33d8ae915a633842ae85ad19663314617853304ea1e0c3bf87170de61e7415d8e4303e22c8430f80830122005401685430d76249446e81bf0d49035e06b8a7e942f30942928a1714321e5c7c6cccb0cf92d7e5af8cbc9f170adc6394e4f8172393c41c8f8d05e23e2c05b8eed05bd2cbe1788b2e95df0a345778a729f1b393c48b83991f1a3e4c05c8839016e3e527ccc5291e113e5e2908d3e9f2b0ce419b832310be228c47e800f15fe077c7754f939c9e34527c8c4bf1e113e367278f8b9a2a3be27c4c48914ce209a7c2c5cb08052cbe75d8389165d3e0e01a8a7e9e4f13b479386569efb1224416455985ea15627bdc48912093dde7bb847d091224ca7bbc967090624c24a4c03100b50e664a48399172b2e54325864f11b90e661cc864f0f012e465c8864f0c9a235a7b9c83d0c9e207a7b8c0b708ee37247b6c57f0b220f5a4a4ce4f122e3db46f589ab0c9a25fc19189489edb393c48b898b017220e44d5864d12fe02dc325899d035a25c423b8a0587a6122449e4405866e29b445142958ce2203415b8339066e0c8c42f88a311fa08bc2ea8aeb052a00fc5028239042634fc20281b69ec3244c7aec52714b93d3e1eb8b5c9c9f196c05c8e4f05ea2b12727ce4f0cb53b6e19c833712ab19f43cb867b10c625544534e4f81720bd44118339066e0c8c40b881b1042020433e87970cf612f42e58e4e958b2b144114559816e19742ac84769d532d742acc5591f1126864d0864b0c9a25ea731c83d0c9620d26c8c33906760cdc191881710362084121c22f0f5d086e2ef8eda8173398c121821b017226ac7548d911df13d360b3885e962f2c5c02d4f498b963c225d9c2b717653bce48b833b1de525864b08f4786720c8c4234ef39de6245a479c981065e23ca798c973065e23c2796c6cf130d3ca6485833b12e5296e1918a5a9c73242c19188f08487090c71c4ef386720cdc191885f114623f4741c22f14e534fe25e84d11e11090e10d8e831a7e3aa4121899d0ca6238417583791de53be64bf865113392ee633e867b1116172c798431397722cc2102c313040a08ca77bc4cb08053bae1c182e09dbb114c126839e9daf0fac76ac3bf08053b1e242897e9d53086c68a4ea7899612e477d42438486086c4414ea586e624ba121c24304361d52568c9a313f2228a332c66511450f161e2846088ab12fc568424388aa398c741821b13523a944bf8dd915e225c41bc848d11c224f4329824313393a9610d86510caa26744708379154230443028f09098a19f2741c21b017226aa740c32d10c136464ce8af10ca60de44704aad8a4e1e821e2c3c5080523be2ec867888ab086c4c5848b0436262c4b88e811b56398c10d89711d063b9405c821b13560adc3208d9111de265458c82bb0e2a274c75289a3155a2674329856311c2115455084cb097217ec7844ea58ada27bc2994e81843625fc740821b1d0726a41a3832f068a378642f88fd1bc2228a740c0b9043626ac731865511c219444ce8aa10c0a39fe44a867c9cef147c1eb4e6f8df20732731c21b122e398c6f54e6d951625fa731c21b122e398c10d833915a6217a731cd3f1c73086c706c98b1c03122c4b84dff9dca00126fcc1050f6137ae19d89a89bc304145394dc7864621aa6b3c9150b86359a6d5c48f1279368619c88569a7f086c69f89169b2326cc6c1c4cb097214847844d3f843606b2657ccaf10fd34f61eb8470938f271c02d421b8436196a698c48d12e534764a08591110d342e5508ebb1cc5341e4b484c910a533c633e85cb097a2ca2670c6130cf619f431485c31e5a329266cc93f14f6224a668c4bd0b96351a3f1c07d0fc526864d08651130528261a68a08999712f42014cc5930e32fe32988d8996f267c32988e299672354329896c995f194c4344ca79322194c46d4c338996340a612cc25186531c648782ef11b13186243897898833104438856110fd31062b78563127130f625c81dc984b194c6124c3391ba19544bd4c2f91be194c4cd4c258ca2235a5f2cbbb17ca219205dc9351b2e02ea611c9211c42249205dc0bb1551308604087ac9807123c4824bfb81021e4a5f8c48f10e12fbe267868108c2177c1e449b781021e7a027c04f136d0b5602782d48103013c040400f809e003a5e2c04f17890e2e027838a97db013c6fc4bd7809e3b1a5e9c04f17dd08be027822e820b013c0824b3b809e2cea5e7c04f1cdd2ab60278aac979b013c6c841db809e076a143c04f050d2ef60278d3c976f013c685470b809e1c2a369c04f0da5100e02784029753013c5d44bb5809e2ef254ac04f15290e2602783889757013c5eb4af3809e2bca566c04f15992ce60278bb6965f013c5d54283809e0a0a587c04f165d276602789d895eb013c59c4aeb809e2c3a54cc04f1531016e027805a8c7f013c04080048437086c179830515d6287c3cb867d15ea232c44786530686244c42484bd0c7d2bd633e8797066e0ce444588410ca612f444f85251e152bae10d830505e60adc5758af5176723f41918ba19b0624625abc04f010229723f9c7f3133d2bd6027821b060a0bcc57589ff01022bd459ec04f01021ec257ac33b14b92a367be88e2942f2a3419d8a1695d7013c3cb867d0cf6172c6ff88b5153a0ce456fc8cb0ca6244a54ec8450ca6216a50cca9d0672285e46586551219) (ReplayFast.packedGroup 6 0x12e42658f9496df2acc0024b5d939e262254fc30105820c640bf8a5c95230c0416149bf828e0e5c1348275112e29ec4b7414f9f1629ec7b541418282053a464c013002a0b32369cbfb10c9150e2a1867c8b93198c2db8e3c82433e5c33e40e593d21c641ab81c7168e06cc2fc8f15055e0ac409085f701621b6c36e80e5000107ce0f988928a77223c6ce82c685bf045c340841b008906be0d782c6858b3084445427f835629ca0f9c0810f1d06ce38c87bf1719039e1ab8351119103963548273001102ce0e383970e6a1c046a982c6814327d44d580a105e2196c05980a105e2039400c81b31662039a0d9c035012e0b140d98a4481cf0284072803507ae2d744c580351eed039605980a105e2039c04b80e5058a006c4df40e781422a7c7dd898a81a305d407340b381423f4c05982f114ce39147ad40b381423f4c72280b31ee225dc1788a4d130a261c32e8a670b1a24d44c48b6f0b921e243e28d350da623d2059c0a105e23f4c52680b3006a09fc32e81f305be0344522427f814202cc01a8fce816702841788fd31d76293432e8a67153e163429d8a9101663e8c24189391276172413f878e9f470bc45268a670cba16344bd8fa30f5209fe0e7827e95230bc454887a909061e3a7eac67b0bbe172c33e84b908053f4e4c589171fa637ae6f588c29fa73f4c48b45e98bde17a27e9c8c31f56028454f8ae91f753f46643889a9f9f0f5c5ae8f76836b06d466a4ed39da6060466a4f5b87ae3d6c5ae890c9f9b11f44864fcb867221727e4c32308f13f1e24488b0814327d40504fc58c7e210a7e1c33910a53f0623e88b89f7f0cec4c64fbd8a4a1194619c4b9186502860508ef09f6f0ce41a088c49f5f227c727c00f179536be72788be8143262c050891683af36bc48840a18142075c04b80951f56230a0ebcfaf03ae26a416182949b6f158c6d14cdd878616141f542958676230a0ebcfaf0a820b0c0eb40a181420a544a4c8fd065226a214ac9711f7202dc7db8a73030a36da0ebc295118502867d785411f7602dc23b8ebb19ba0b7c16e83d703ae05f41c0805b12920b040504fbb92e23ee623e897e9c13158c7044fb79186150414ac29511053ed6421800f14e13ece19b88969f6309344294faf922e0b9c461840505ce230c2a08fab14e6003c7d6c33711453eae19c885e9f530c8c4614fa78a42100a3c2c5230ee50a362f7878484ff06940fc827f051a016a70ec5651c392dbe2c4858d130a2dbc4c44fa5864e0c8c4214fa392f217244be46d38da61eda7d0c1a70f553e7e10a8a728d0f1a1c2a34a9f816e0bc454f4f7f867a225a783c5f50dae3dfa665c5c31995337616f8cdd05b9101619188fc84a309447834295933a0a544d18275080a26544f78aec9f3b01745754f9b801e1ec27cac5211a053be62688efa8307060c77c4f9391720ce442a4949803225220c1c2e103060c627c5cf8111120cf44214f81866e3d9e19c88409df30b8418c825103bd3b4e1738ed29c9f149c5384dc7866e356644d8d3f81021eda68dc815120218fc4534cd1912e331604087aa997b02543d54cb7876a2a1c7044cb3957e231419f888891a7234c4334acf959e22ac192888894b7296c5384caf9bae2ecc4624ca79b8e219a213c0b7084e36da01cc04b025600e406f41af835e29ca617cb3d1149309644c8c0981021ea25ffc47d12e12f660d38a7295bf2a0c5394aad8aee27c254ec79f0c9a1ea235dcd1b13551a9605c8f67118d155e77289e4835b08bc3db41a3888a2f6205cc0b9034620e40d685571df226743258653135623841bc80b71811155e0d18d14848b05a40ab805a834706b458680b90346332435d41a3961a196c2ab80b90a3e20cc122830510321a9441d86570aba15dc2be8837104e16c46ac877f0f3a0cbc23c837315e21a7441885e703451a9605c82ef103e147c1828bff1032155c419824516d2209c32b86a5105a32f43c1871716ea39ec244881715a620c2352c0b905de387c5188555102e1a741b9832d08f1155e05c82450d4a0bbc1bc86610aae1a72122c0b9048a196a396c9ad0c96267a1ccc9ad0c9a2602122c30705de3dca0d6c245073202e441c8e4f11c219544bf81ad1316245c19d83391352217c26481610e59286645185d70b8a3c2250bc5cf0b823c22502cd3f10bd06b61228e4f11c219544bf8653133a245c1cc833b066e06b44d488a312e219ec2ef85cb1e1213cc45aca0508e11b0e1a788fc8a87149469f42459c9e02e4122854316da1aee40f8653106902d607180e9016a00bc02d46a5903e19544174543916a0916727824515be150c1cc833b06720cdc65b8a9d0cae1e5c33d867d19c212f42cb8a6d0b8e3c2a122cf5d0a860e64727833b1f16285c19c8337064611e4122881113fe1a944c684ed15e2058428d869b15e61cb421f8605096e35aa352c33b142e0ce419b824513fe24fc2448f291f16294404a8a44848b30dc32b87970cf6294433e8641048a217445084bd1ac9190641f8cd110c909162d6855d0c8209d4556819b0a661e0c3bf8a870e761c5c379879d0576390c12286a50a9e1a6a352c4ed09e60b2e7c2889a848b09d405c8f810c4e2c8430f8d4d0022001c219802d048a233c35d82cb0d8605041cb45439c9e2da465783991f162b7c3b58ca703360f6c05c864106760ce419b8cb7153a)) (q (ReplayFast.packedGroup 6 0x244c2ae85830b16244448283d7182e392a251c46b0016242c30b834d0142232c1b088e710da0d941b387e909461f9c4818907038e17bc2b38489143a1e645f48625181a35725f4c5ef086a10bc3638e150e8a34ac1e88e36943b17bc50e4b5192320d1c4248a1f16ae2eca591c6871aa1185e090800b0c2e2c764568a43860228863f48a42937f17bc5918567144122d63888b748c2f0284090800b0c2e242c43688cb09b6137c4868b1d0d0e26fc45a8912963b245461b86571226160c7ec8910937f122448546178242002c4858489120a185c3b1cad51229185e00580a1119621b43f48d5109472cc4489400b8242002c251833910ce0c0430b46c1879a11c230bca4300061e4a280c1891d35128e090800b107e128c56088668947002c41f800b066e219415b8bfb194d035e24488708017048406b8b5100160ce41a08fb88017002c19c89fb116d002e00584df09b6051c19c84a30c2e1b04180865d0a0210964cd84890849140619c8489028e0d5c13a83970e6e1bac180865d0aba14042be8f37148514061808939163a264428086270b6a227c5598bca8d830d5c45f88b91ed60e5c3988fd71f8d185e26f84db06ae1a1c460897d0602185c239801f1485185e180801b1485128e19c800b186e27ec45f84df1172195c2c58d3c80170d5c00589bf0e621ccc39a81b3150e1c044b68c3712de09d419c88b70602197451682c10aba15f44b58189126214dc1f181f080170ce45f48c89001623044cd83010912109432e400b8672128c1ab8147018209d41cb87310e661cd439c87190f7e1d8c380877716361a4c348847d0a160b4421185eb0c2e190c3368489086a10bc0518cd906020b0c160807d031211740f883ab00160fd4360802c99b33bdc45c4c898ffe230419e8301191222825f4c33913f6195c2c58fc696a3035c5a88120826304c407a4b5181420ce445483010fc20cf45b7888a964f09d42f78cfb072d035e0908b5101ae214c5f48b2710c20cec66c4b27964e3362343c6871cc219145a34b2789b6137c42a8f1510b612245934f1586ae08747ec885d139e21625f4c0d716a204845f48cd993f6210a5f4c85317d211f442a4be990a60cdc420833b10c229ec42e87ff10b612240dd884c9443288478a40d781ae2fa40908fb9067e0ca466c4fb993f62312758c8c51a230cfc7584cd988f233465608eb097d30cec19b88a502420c8c59e847881af048406b8be908f20c8c56088b697d3035c0908ac1116e0cdc6684b1d94d6147c18088be81af2fa406b812116a20d5c5608d1111822c743438dae963b2b046888b1d1b5d1a1e38e87c50e3e1b640e385670d0e324a58ec8c106ae15045a38b1d0c8a1e243e28f5497d3035c5a881211f920cdc26f8be919b225f453d889899b30d5c19b84db1f723f0466c8fd9164a227c53d899a9fb3066c15281c717c6158c38d871f0e262a1c36c8b750d0e1c9a66cc3370ce2122466c893a9a7b136c2a08d3c9f83264c53d889c9f73273c4508c25810229d25f4c33709be309426d8be9164a0cdc24481f297d3087419b8fae843b09d41ab8be30bde159c38e821c81af04845a8835701ae11e4156866f0d221f243918b4717d20c8c5608fa2945715f45154fa3917e30dc4604be986ae19bc34887c90e462c4c05182ad168e1cec13a8323072e04ec5f48fc11def22fc5548fc697d3024c18080e281af2d4409080d7158234445f488c09d63222472fc08114e13446739867d0cf612f42e18cee97d336bc3ffc3570bde397c34940d782420cdc06b847d1849035e1ab833717d212243ff808114f629d41ab8d510102035c04084890f1d1ffe5f2889d11263e8c44f8c3715522284051856d0ffe1c6c38e87c51a21035e3b98bcb197615f406b8aa89b1302043d04be9939e0d5c5f4808114ea147c5e58d519aa22f8a5f4c357066e228428f8be9113e1fdc6a8c5ef0e3a1f143494b518242028442280a115822d444544d11950e1c4c58d8f9505752d4619b83231116308423c4ac181262a4245acb251209048609089168e4f116436b4703838e0a7a090c1211105150e59a82ce824325c423e8d11132a048477b835712e2202c49480c112fe122449e87030e621c6439384db09c23f5c2a1899c8e4f1efc38c81b3163626745a882d08e070d5c0a38341135206bc193833d072e23f4451825f04ea268c2ea86db94e6018e0d58ac08047008c03141af8672230a090c85f12e23ee44418121035d0fde38188fc835f26a40a0c33f11460ca41fb41219dee25c40908093018206bc0a084db116a138426e84db132a25c4405892906ae26740e385630912150c38d871f0e3a2a1c35b86d90f8a1a1c2a385491d6217d46a885330a6e07a420482731b11150e2b181c708d62d1c2fc82b1014602c423986db079a36cc2a489eb1b0905064ca8971101624a44ad846b0126150c33882b706ae071c2b181b3186a1dec24483d10e861d1c3938d851b662d1c38f871d0db21f142a386910bee19bc0a080b304d20d2a0d7c093035d3f5e3df871907a62c1c0518c0a9fa72e7c5894121824237aa7e7cb3d176504864418ef706ae25c44618121132a2c642a18fa38ac62f8c38d8f978e262a1c5ba8f9588b614da7b8cfad1185150e2a1899c9eb70f4c5a88c0b85a2302c58d4ef7814223826cec4b91ded354e0e38ed0971b) (ReplayFast.packedGroup 6 0x90e24582428d8339cc33e8ccb0cf5090e34a800b0646090c23c46b584ea15b435a839684870ce440b833704851a560058e0d1071090e40d8671048507461a088628017002c48d81d1135a0d0419f83291a36218a343c00b03a21d5a30bc617114d09364db88a683a3002c48d824d118e07441808ac110c61e7c559833d114d185e588879e85fb071c72e424d80163b6c48d41fd8f462d1a0e8c00b1355008e0d281d103f9002e011800b049a22ec17e8eae849b008c487824d064623d2126c023121e36840118dc7121d08760a887b6816719f40278e6b1311008e00580230c2e008c12688ad043a287c4ff80b317650876126802315d20872126c0230016185c12686870d1723141a088431d62375a343c24d06760afe4ff8fcf143d09360058023049a0afc30bc09715ed0afe5748843067a222433e84b909963bfc677424d80460ce419b8ae91082028633e8eff0499008e050890b0046002c4b9834110a60cec19f88b7057e225a050c61700161a1c050468993fe287c31f8bb28c2f002c050802309121a54266834100161a2430b868b15ae22c230bc6170d111a56244800b06762b5c49f468b812606c45c94689908605443d34617958232ca266c8c5054305443d840a18046002c48b80a1068226a2050c9a910be0cfc45180a114ca217c15088c2857f0bf4150c1b1057d028637a8bb28047002c30b846d0c2e242c45b833900160a8418489e11a1a185c05088530046185c429800b05420c244f08d0d12da25bc45b8a670cba2934498855d12d610cc7708897099a38e230bc61700160a84343c30914ce3dea32fc56b0b6a10cc61f46178542002c18480a10912343430b83390cbe0544533878e8cbf299c458461789120c2432f8add0c2d197e533884c8c2f0c244f084890046299c30b88b080470c247bb83d90045185e1848a67066e224c2668fc8804700d42c88b7b07e2102c011844a899b0c2432e8f6d08ee006c338822f845e0012150c9170542002c253c2fd15bd0a8646181af1f5a217c1508404894702440d0446d85fa2a0c3d542a18ce23a0a0d9ce8310bd06b621184210d2505763758624820b17bc150402382ba3bf2005c00b121e008c08281ad11760c046438af8835b3d7c4c640db86ae036a082c0230016243c08288bb06023f44180833d15b6215a082c671066e226c191833911ea06b442b40db8d0e1ffa011c98b0017002c01181b301b62464082865b060222b430b84cd08c9075e2d8856d0cee1b9473a4105804606cc58e802310da0284465891301b624640058105121a075c1b088e7143e02cc4ff41058142232c489861708ce11b41d889110336158c29b877b020a27fa236c46508ce0f0c1eb847108ee04dc71741d79eca284c5f140db801606cc01180db152222b206dc0231eba008c05088cb001606cc25180db054a24344368913038e075c03e8a5d1cfa2dd467c87110e32129c23682d283af008c43680a11196244c0e3800b0366128c06d82a5121a119c1d881d71222066c2b185370ef61c644f484a705a611b45a641d7971a119206dc86d11963d74486891307b2071c4df8be3122a1c6c38f8713150e1b6428589050b16197c0eb807d01b62dd41f783c31221075e23381d707623822285c5691549129e2b189e90f4a1a244dc44a3801606cc011886d0142232c54888ad09460d341b088e7094e01f452e85270a46061c4898911064233e434a86c0894f119425c84cb1afd128e011886d0142002c0d98a91115a232c251807d14ba149c291891312222e7c45a44a3804621b400581b301422a444568ae91092232c1a1888f14f624545918fbd1225087652e884906862584447867d041e12e409841b38046245a082c919020a0d8447380b3143d04161528afa8167041452e40ad868220fa011c0230166002c05681b3043a2a44462421d86822a4442141b38166008c056800b03660cfc10e83af865211e210ecac1094622220d9cac1118902b601189ff0016008c056414f9256198c1d740ad86761a2a011c023001602cc5748a91107e0ce44334023843a02cc00580a116662a4445c88a90fb622bc45984df06ae2ba40a788430e621cdc39c81470e321efc0d9877716362b843498fa3059e0b44335866d0be609d40df80ad015e320428584a71c7a1d4c355803d00452cce10e800b17d22ba47c0833914f6215442e84df0ffe2cca098c31902620c7a5f4c00b01422fa2606c4130bc50876059800b043a2a4604b8a90843b002c57480a1043a22a41ab814f0e6236bc5cfc71903662e7c2fc414f9086051c0a78396843b02840058be915d2087419c8ae916672ccc42d421d843a3e2c53d8fca97d32ba44a24ba583021e4a059c0b3153d2bee38c87bf05a22e7c5cc4a9f935205061a0814110bd287619f8afa8947041453840b39106002c25180a115d2230c04b8465112a28744ca80b30a4a2672059c85f028e025c47083570ac602cc451809719590e36026838c943b025c6c18464816709a405944a38016128c15b833b1f6e2184345c337056e22946fc8cae8c2f02544ff44a380162ba47d54121897a0d0c424400b8016242c7e6800b0242185c1a680a111960d844738a9f115a21b43f48a1d09461a2c59889130ace232c0e384db11ce2a7c4568ba50d82152a5d2c4db054a1e343918ba505a5287648a8c370cae))) (q (q (ReplayFast.packedGroup 6 0x6ac3d0405980f60d04007835106ae11e419f8aa500b216c40ae405982ba0d4423c8395067e0d6c1ac8357069a198c1a082750a8202cc27f856d031a22bc3ee87db1966210c04585b70cee127c7ce8058811715b43de87b9038a1ae43bf81bd1aae0b840e680a30dee1be40458047004e03320e2c56d0f7a1ee43dd86f30eca1dfc3758d7103de355c31380270ed21b1425583b901160004227845c831b0ba416d8cbb03b212343c7415d8a3e0d3445e82e905b607643d0407b80f60cec19f8329068211e466880ed908621041808c68818f1e94444407b867e0ca41a0881b163a205a02cc35906b61b14384835104ea390471e8d230f321e6c2cf8a870411003e05984ff0722196c0078885101e24ac4af8811134a267c13a80db0ace17bc47182e905ea34e4462883b08f232cc19c89ff14120634575805d018e071403d813d072e016439b84071ca9031e2a3878d0e761bcc1cb80cb03dd01ee13a856702ba190c32283f3011a17bc36286b30d8e1b9c3ba80ed05720aec795808d0bde12042738b270d261f24063807a85731c443df8c830d2505762f78c931cae1f1c203815c831b0cdc2f7856704ea02cc27f818d0cd619b457586a70e8201743ac879105720714362813d0f5a016215cc567187e151c2df8eb6831b0cdc2f7856704ea02cc27f8c931cae1f243e3873b0de61bac1cb8625027a0524661819b0332063415c8c890eb61b1421b81c5005607ba644c73d000216fc2278f069413003c32d89a5110a267c06d88e305d2231469c8479141232ca007c00f151b0d0419f8329075f1b4c23c400f875e196c0078a8d1a7232246594cc38ace09d472e81f1038a1da2644c47906760d047da4c3b847a08ec10682a28ed3009c01587689453352c5148d4c8f5b123421b400f85d2003c1a0885b067e0ca444f8e4f08f1003e06d833f0682222c422832908f2003c3d64a8d872230ec1c880db151a22a21d7c34110ba0cfc45083af001e29d2643ccd5179606ac19f889e990337bc53a49b98ace26e2635c3911d99319e659833b15b931566048854987f3a4c5c58e4298771fcc45f4c2186822162605c4c50cf1115e5d685b508ae1e6a5f5c02f01d12eb613789d096bb0d0442d4b238cfa19ec25a8b2a8a8b0eb42a24a4d82fe0c624dcc1970b6a010213fcbd9110508762b18c4c83cf05f4539410d84fe228a059c10d13161a141c884530486043445d80b3043a21ea05dc1490d8902ce086898b021a02cc05d8197130a1a141c88453048622ec0c48cd511b20cfc4c68b5d01b62eb205dc10d03ce263444d86850722114c12188bb0166062466a88d914f6262406d8987021a1a141c88453048622ec059818919aa002c4188481091a02ec4bb41e7821a1edc08687a3113602041d740b3821a1a141c88453016626341d783910d0a043422980b3131a0cfc342839108a60434059898d1ab21e8a086c6850722114c121800b03ce122c1c88685001620e424589b8809f043425e804f17da084411d49b987221a140058c0b05fe2064591883b05d229342298beb106e122466189b9104d2fae53d89cf17d5302e63d8a4c97d720cc0cb881a97d31e946eb4b2389161a141c8800b107219c41c8868516452e9e69b82c097270cfc1a08c6b138a1b4a526c6850722114c52649c5938a3aaa5bdc859169b362444e475181021d42599c5230fb12c8e005883b0682205c41d833f0652206c58ec47915ef02043d74ae999662b761a087a59cbe210a15ecb3d10c1079e245881c8167002c15e87a5149a2b740598ac503ce0cf417f89c51135079e57488d903ce0cf444d41e790f6050c0f38a7b1ed1079e1cb848d198612040f34ae981f202746f240b395ba29343d28ac5043a02ca562c34d06ae0d4446c8479158a0c62059ca4d0f4a2b7415e800b15d22bdc46c887b04d2215c661848d0902079c1cb80c701962c7405986fd01b607c44c3856d174d079e49a87310e6a1c0458e80a30192079c0e38c3a963b1efc38c85f9130e365c6054afb8dfa1bfc38c8d8714f123be26888ee95ef33540c087b695d321ec44d8a7b190e26247b482e911b2036c4c38cc3091a12046cb851f130a15b45748397018e032c0f886fd0e321efc6054ae98e621cd438c87bf0e02302c06481f095c307a40f88c570386009256eca4d13152b6e0d68c5714f2191474e4ac585d2335475d89ba954b222c61088448da71b4c41f4a838bba335253ccdb318ad0b9617289c494cb0b9456f4a4d89160af2395c66f0cd619b41a5872b07e926fe13489de8f4b0af41218c78857b002c15e88370f4a20c44dbc48915aa209a3ffc81f01b6149c41a42bd84861e940058831103a330c2448827137a20643ff8833136e0af466a89b99032207c06d8e21106926de4db83b1137a20646f2881f01b620d42be83d31a8526de4de8819106615b413a8de5103e036c41a857d07a629fc0108cf48fff206453582e90ffd0af62b6827500160af465d8835008216d445acc5510351ffe40f80db14f11e9600588388dcb177c68142438016090c4878c671045048648a867d14f619ec44781211acd090e12186e51e511e8e1a088568dcb090c0058ac509163efa121c2431f86090c71c86e5048633123bbc66d0a6e14cc2d98bea8dcb090c7d946958b96084c11a42438d2a090c19b889b06720c8c23c8d3f10ad) (ReplayFast.packedGroup 6 0xd0419f87208d4f0ca44104643865223f20e2c323038a23fa06ec341067e037442e44b1867e0ca41a084b08b1303b447c452f801e06444d440dd8652037445044b18da621aa0c8c00f0281037661288fa801f0374007813d8b12195a06ec0dd001e04f45f38936827b123406e800f16da20ca072c83516d2209a06ec0b3027a0d8c00780dd01ca064222ec48d103906462db82ff1c32299c49c40e5801e12340c88e190dcd037609e800f01ca037424689f715aa22c206ec0b3001e195c32d859105fe230445885ef01ba0ad222bc5a30a550396072813c889f0c2417f881c855716344f88e45117d04f609e8ddd001d06867338e34827b113c09e8f6f134904f62278391027a32ba0c8c81d055622fa09ec44f027a39444cb413d88ae319c4628c9b027a0234495880f001e17bc2f488a50df6238c152870908ba120434987c90f8e123438b87230db20aec0d082d11c6a06440538dce88bb19b43358643054a157c2f7808d12be24ac05984ff09b612044c08c8d07b61ca438887610ef61e6415d872b067216cc29786a709621172395c5310c3e18741dc82791af51ca638c828d18fe0b42384c2a519261f243e387230db20b445b88e3501462fd44c046fb8a8237246298f9b10c104f6007835711c6214464640bb827a02ea37cc3b50d1f15ac2984457801e115c1848c6a88af003c1c88c67118a34344cf85e9114a3e6c4ff444f889e003a1a5c2ff0695113e17f8ec106970cfc4e240dd8aca115a007c34b0ed602cc1a58453001e0374117400f801e02cc347844f08f11b9e4fd88348d7327ec41b468f95a619f433d87970b9312d47c285bf8bc6169409845b79b36195a1acca6d06b1167e2ec8f0a86b32b4c1ac444f864e2b4c227434b8166003c1a584ab95a619f433d884d096a0cf424fcbed1125113e61c835b87e619f41ad867a87e7131471143c78bbe33921a5c48d06950ebe33d867d0f2e170c25a8402872b09a40cb8cf316850d2e059800f06960d8e19c833713b50d6e2e584b51cf10d6633d867d0f2e171c25a8e79067a3c2a1a5c00f01cb03944fd80b305730ad419e8ad310850ad6444867b0bbe172c33e84b519dd0396059867b0cfa1e5c56984b5102e100c19e85cb103500462d38980801f003c56a800f0022169c6e240dd856611042c58b7907d60fc406e83cb1782297a008c33b001e02cc008886713f608bc32b866313f620644ee886906ae0d042bb83d7067e039443c86d308f211c423b84db01462e645098b1281cb113478282ad075d00460078c3700220304059800f01ca08be1598bc68413121c45c41cd8f4a32ca072c01101ca33f41eb8e64831b1c8c05185f881db3ebc42d40e5802227746514011801e28cc0078c370022032e19f888906822fa2008c00f15aa004419f8329068211e45bd8c4101962b0407640cb906a1f2c4128829103e209c40d8817038e0ed40408f0d058e062429b877b0f0627a43798ed101c9022e23f882e802327744fa881c801f003c0088885134a022c06581cd0a3e023419b88a504ea20444af892b101e02cc2298391132e34c42b6893f064611e44ff822f170e35c40108027031a082447182a516ea30a462b422f833615b404682750dfa1bfc38087bf0e262a1c03f82bb0c8a0aa43478d850d5617cc77a813d1ae908262218aea839b032c008835108f207164088391157e08bc4ff418d8afa0fc41e98c908197003c0088c8b0022003c442808b118a063406588e3134a09d40e681c5072d073600889a5110a15b4007808b118a063406588e304ea257c495880f028604f40a482090e361c7c38e86b70f8a35c415c818f039a11e433783630d8a0ad400042b98ada09d468042098ada257c495880f041211e45a78c6d0d8a2bec6b842098ada257c495880f0622073410486fd0dfe1efc54382070b6616d4395834b0d1e1ca42f986a8841335c457041cd90c2065c61741c5891a24fc39887bf0e3212047ad8980831b23141ab88e301970ba469d408b80220e4441d808b056e2afc4ff8b3d195d022e00888c506022b04430833d174d00460078011078d01ee612885c80b30ba465d8cfe80232a34331800f04ea0044514856d0a3e253a008c33b00f6003c2a08059067e0ca423c808b0a3e0d045bd85b10cc60d0413a856d1a2e17ac2f981c5019616dc33b849f031a0e5c09e81491b161d442e48013002200546a487de831b15b439887330e322a1c0f9818d11921f7a0c6c2750ada1cdc37586270e662a1c6ab87350e02198c68b85f3019619dc24f85b70bd602cc27f848d07ea1d043a986fb0eb606346b78436819715b413a87bd0f721cec379877f072e355c09e8149019607bc00a80470df207340ae81f3875614c20e2c56d04ea222c44887d702ba16dc33b849f0ea60fd40c68397027a0524359418d8ada1cc43998719150e0eec6ab86ab014e0ac4168415d8f661ef438c873b0de60e5c6b8813d029229e4362408b801e01ec02c851f067e05742d888bd011622720aec2c9065211e419f8663068209d42a080b309fe057445787db1966210c45e856d1a2e17ac2f9818d0b6e19dc24f848d115e1a9c3ac87db0fba09d47ce8a39086e04f43138dd5072d06362b682750f7a1ee439d877f072e355c09e8149008e39bc0e2415d85d2335465d818916f605740f9884c82bb2d646f1408b99aa)) (q (ReplayFast.packedGroup 6 0x16627f82370c96193c13c896f1182266c02c88de84f300f4498897312d621dc2d886e1040d08de00788b71286247c498897312d621dc4b787610cc616c46f186fd0dfe1efc54387b51a4a3d0c19f867707660d0444b84af092236a45cc835711a906ce2598f9081c310541e48413046d02fe05f80e08017002c13c88c3080a0f840058279118619c419b83390366228a1f0c279001637aa059c4bf0a4235aa005c52f04f20f84059800b072202e4342868706720d8c4308095146914be13c83e101660cec005c685072214bc00580cb1bb22312069c0d308ed14be342864b0c9e1562273cc671bad02ce1f080b30172003c1c886850d0e0cec1b18972886f225c218ccc510a502ce13c80b3116d0f8613c83e0884f195c7b68e1e87c3364440e438d91fe206a15acaf7104109e615b80b304f20e3441c82e712e21a141c888e10c9e002c04b82b5067e0ca41a08de0871b0c044168301071a20ec17f881905d21ebc1f08837080f19f426584b91cd6100a1f0c6851ee61ffa1c6c301067e0d0440d88171eae1eba15aca23135109e632d82b5056e02cc13c43818b6a065c39987350e6e2a1c38086eb0a6a07c41f08626856b196c41c429f890620ba13cca2512e108c63dc877f040d070e19488f683230ca442340f5802e00542a440b38d0a02cc325864f01ea230c41c84270d7503d6059864f0c9600f407a881d118222a445f82f518f903d6059864f01ea0c04174881e81eb02cc327864d0c9600f434280f503222ab473189a113e2162c7a74191906e25f44cd8ea913e102ce00781911352003c059803d1646268a0d7c10d0fed03d64708b9518fa237a01ec03d035e101201ec03d046214bc07a81c2835f03d4297803d046206bc05c81c390862b4c63c41af81ea00f400788c3071a217a07ac03d0a5e06bc00780b903860cf415a88ba814f16ac0c3852a807b00f41c084071a2900f635f846b0702101c470864f01660d5c118895b101614bc4ce803d10be132424680a711fa34d43e487c70e761c8c36c8149136235b414f81cb0d661d1c1e88a691c6a2652053c85f099217bc1ab87210d0209bc57e80f50f921f1c39d86eb072e187c311813b0abe10b4053899481eb17bc1ab8c930d26191426d860b142226542af8bad0e521e62053c437142100f6118814301f20e04203899d11c20d5c07a88830182114c01e87c90e761be201ec231028603e42f786bf08d60e0420388e10c9e02cc27f835701ea220c4ad89291016030464986930c8a19ac336870705a20b3c05480a7019207240e584e70ede1db43b886ab0e821aa401e843104f2052436587388e0f114c38c87310df30e5c1378b0311451afe1c084071425176e32787190f7e2cd45b8440781ea1a14007864f0e5a2e521c0c9dd01ea0dfe53288828387122c11840f581ea08c434281c30c9e2e5447086570afa339a0e1c0f5001e070c47040f581ea277435f40f59412271405989dd046209d429786710182114c4ce80f511fa34d43e483270e76217c1cb84c902763c4207ac9dd133a20344e280b30a5e28a423586f907020dfc02d840701ea217c2648681142213a430540f5901a03e42ed8681098a12d478480f5177e0012203c05d09fe09d44ca89b90e42159c2f7823104ea050c24683970e621cdc09a86eb07a21c1c20346f993ba09d437c896094532774509ccb9046127164e28a0993ba34524edc12f1c522a5c17049c586a223f41a680b313ba1be41a689dd04ea25864ce89951372228c3a8cb111dd11be629786f910be176c34084c5096a0cf47848bd51145176e2ed833d11451be62648f3b11de344c78445438b621be2297c5430eca150c29780b9118a0d0468888428e5b386443445438a8614bc32788e30c8614bc327854311c60d0419f8aa48a8714bc3258ef105d23aec2a18cbb0e5a24fc5b7833f11251cb624682308a8714bc3258685190e1cb2118c685046202e4325864f0ea2150c4618559915222fc2ac86a48a871d44118864f0a8627ec47045438ea208c432586850a863b4c3a847598682210a3a8c2310c9e207c05c881d13ba20e2213c99d084e23822a1c6bb084e267228ac341102d0e3637a8fac85bf258442142318462150c007883910be23f44d883231186024c65642318a861454059852f001e1a141c8883910be08c437a8f70846313240b0809304620c6434082c70dea3e7c0bf8ea08463024c3408117058e044411880ef071a0b7a2e6c32711f9150e19c800f0a2a238425381c381b63bc208ec7bf0e3217cc0e1854282371efc38c811d02362c6c16844a7910620e425388c28a2b1d643a88515001e23f442f85cd1f5123fe57b8816919309b44dc40db8c96036a457c6531c491ca6325872884c715bc131486b8ade32da32ac6551e0915963258e268083157c020450b8ca2142a1b2cac5131d04062b28100851b0d9462f41358c960a3201cc135007121462af8ee08fef0b9c16047df8caa354a320c4170c8110ae325842a8f5b15a472547a5817232d23c8c6511da11dd65648f3e8ed302e43fb4765872232ba3b0c3db1ec51d6e2ea8f18882b10541e447598ea214bc00785150ce2217c2e688c31d063eb23a8c515001e0ce419e88a311860b9c6324515801e20e221bc4e90a29101e30f8625080e10da395ceef114505260a48279072d1c261a087208df7) (q (ReplayFast.packedGroup 6 0x387c1e683d30f0a267c0c68996801f0374007833b1bae0d0432642198a520012007c0dd001603044ee800f1c3e1e14194833f068223f436980570016030470f83d3079a0c4c04c8f4114161194233818909760ec410c82c51f5e2d342b18b9f1e010c4e42c884510b60c4c0c6cc351982136c3c6818d08e908661a683570432039a189c34d01ce1d44352400f80ae03744ee800b0182388419488fd06820cfc34289dd172a003c21b417d84a20c6206ec17d01ba1ca44c640dd81ba139a15fc6fb10f50736242897882fb002c06e805701820e44117817d061632ec1cc88d3067623040e688a882fb03741c8817d057e23120bec0dd06762ba471540dd81ba002c0be800b06520cfc1a086bb11f905f637c898c82871cb446c40dd87fa147c06e84b11109037602b83fd0d0a002c0608257172202cc0be80dd12be24ac4078981134a265c471827506ae0ac41cb814311d22182158c56d056103763428b910016030402b80b30cc60ca419f834101ba23f45528b7b04ea0d5c2b685b11a2e179c2be831285631cc439a87370e321efc2ed811d0e021bac5b885eb1ae20abc58d82b10d56138c27286c70ea616cc31a43fd8016030402b825701660ff40be44318b0e0f0c6a143fd8732198c0058329067e0d0447e8aa50b1219b41ab80ab01ba1594369439987fa269212bccd505d232ec675825719c505f61cc817d0d0a2e44007833f112e0ca41a0843111f905f600580c119aa0ba4675817d0f561a1454e800e84af0ba4675805504ae02f45c244af8be612ba1d7c3af10ed1cb624288d68e531be4005470780422a1c66746fb890a21e237cc48513011a9619f834110810e6634289730732003a1fec885133e036c471427980ae002c0608685116e00f400788c10c96193c3528b79117e22a417983fc81672de417f822e80af09e4005893d016609e440680050a4609e402b8b23134600f448489708de32f6450545dd84d2065c5b0435988d2309c1e442798016030413c83590b4b196c17984268ab305443d545518b4a0c7a1d7c00f075e02e4433427986b2155c13c447b807a11ec00744af92da25bc06d88d4878b15442cb43af807a003c440864b0c9e21fc556886884f30d6400580c10d0a0e4413c83af095e0f1432d8c3706160f5c71843c5895e0ebc0058391078a1234121c8b70172090a257c27906b2002c060865b186e0ba42d3447b8172192c7d14429891a22da1e2c8b1126202e400743af80ae0ebc13cc00b06b2015c257842904f211ec1e2848f1b4222ea214c0c11dca17747728cd50ab109e637c8429007a09e2257c057001612bc47e86f11212343c24686f88de3196c17489090be60c9c37844af8cb612bc37046f9926200f449d46e186c60ae2257cad305d2376433e87970cf617cc25a8b290b9616fa1acc057001612bc1ac834a8d97171c59444af80ae12bc00542438d0a090c45b46bf86462302305c48710a912be257860a878b0f14458460b8d0a182c35286be8c17030434286cb05d2335475d8a3f19d5169e1eb8e1e895f24241a5447b9dca133c5f780050d0211842948c0c878b0ce442641c588f6286c24c40b3891e262a02bc05701662522076c77f1c5902ce02b86fb1351015e00580ed038a03b4257897300ae002c7908e77166e02cc1e244af8d0a00f400789a50b4e0e62076c0ed00ae12bc0054491892222c2257c55706950aae155893481db0cec07643c5966e14841e243e1912606d6243889881db015c0768b5b149e2ba2076c643095e015c0da833f068203b20e6c0db117d03b6552851f01da1b4c06d8a3307c106d602b833f068206d40e644af80ae190c19d84af1466182a365cb910d7f003c498848712cd182e2f988b7067e0d0444b885301023c3c5b145f3807a003c32788de895f28cc25788b705d20cfc5138896895f00f446082e91901071678f893e80af12bc0e280568ab331d470f452f90ca18fc41f44af8676015e00580c1095e015c46289dd1c3e32541eb44af80ae24fc791800a82bb1054231405782ba22f402b8937001625344748c2082bb0ca447e815d068207341a0833f17260bfc369415d865223f41a0833f00ae002c305852f1dca15640ae84af109a123c42b415d8182387c33182b3154a23a47a583e106ae193c3e7884b1082213c2d882751a2e17cc0ae86770936118420a83c90f4e104c0d5820f047514be1a081cd06820cfc29786bb8d761afc2428d3f15f11afe24288568d77315444c452f868219b4243852e8cdb23a442a464d9966210c311c0811bfd182e19488fd0682196c17481cc8ab33f14659452f91d22132257c09914890f861f088c08923123c45d43e191d221721d9c487128d0d2e1a58935090a24ca1a5c48f0557121c4bb40598136119202bc39100ae02e40078f2880af015c155805912d10aae3f5800a84f3123c4b4405998b6002a02bc68500b2015c1a5800f0c96193c13c82ab11510d2e4fb88b680af01641a5864b00ae22dc01e88c080af0bfc32e8d0d12da00f402b434b801e22dc1a5897280b3002c34280590766002c02c800f116e1fd44a1891f126225cc4b588770566277446a8357186e25b413184870f9239644b343b38c9609e461b88be84f3277461b8b9480b3016413c803d19fd09e60c488b712e625ac43b8197112e0ca41a088f110a60b1c11bc0811e1d) (ReplayFast.packedGroup 6 0xca447e85eb067e139a2f5c4811811139e2408898886f122c57c4011802210dc0e5cfb7039510de00884e684af2b8c20140118022095c64742b38bce22ba12bc141086e00460088341067e0ca447e8141018202cc159825715160f84040822f181117a62438892802300444d443f38cfa0fcc2e584b51df517762768ec315e1176e2d18f088b67016c1c486090d3907060e084ed1b1a100c25a867c8393071c329864703922d1a2d5c3d907d516a625e82ca8acb0e0c1a84557803e2a2a0e2c4f30389147e28f860c8a9b100c2e189888a5f168c20144f589160b2a272c84d16d2216a1adc35b1081138e240885484af0acc5458256897713d434f44b18cae196c2c8830a87fb159c62143cd910a238c32b84ed15160f341fe899708623afc4cf44af88a60afc6484011818200440598f1a88f70ba475d8383063226ec66a4257818202cc12b443795aa1faa218cb471b7a33021fec76b1ced0e661c182da857f2bc432b84ed15160e1c1c2869b003e15544e3421980160d3415f8219135a0e644638337064619f43cb867b114e240458885cb12c90ebe192832712a90e661cc82bf001627744d5439980160afc63b800b057e23941a78901043226b41a6867d0f2e19ec25a8f391df50afe1a68351057d0e362e9840286cb110c28e42bf84320d34240848b057d0d5e42f898b067a1d7206ec2c701ba0b0a1a8c69d0cfa301c189c7970cf6168420142d18b52095430641c18ba6302a0c5c56d032e07a20bdc18b038205ea162c861098e263215fc98115e2263214dc29b11490af600184810f510ac62b18db7032e3c0c3c142198432190a13cc47d0f51095e305884c84870c6c34f823d892e291a10cc48b069a120419f800b043108be243878e8433185c10c8b110f522c4457887b68433226c5788898839b352c331895e834f069c16341cb99660af43b241c98e3e06ee36c854c836314a420141ad9b1223da0c6c58f0c75060e19c88b6829720ec19f83410719052646280c78682031a0a1c2e716a504d616782d1039607245bb411d867a217a02bc33910be0cdc45186f50809002e00780570016203433e82191129039e44a852914e500f633e8eff1129002e0078971007a268c02b8b23001503760d8830e81b70cfc4d4407b9f3229ca005cc9f0015015e54f800f80ae2f9c02b800b0182037403d8ad501b6387c1e683d3001e21ec43483570aae0534440887f10de1f4c439887d1ea238d409a87890e621e643e281491a82386c21785b31611003e02b807b0016030406e822f01b6387c1e983cd001e2b541c8814301ce0c2c535865d07ce1184267814b023a3e9447e414b91be0d5c0a5411d829a04741ab89451151039e03d8ee513ca002c06e800f045e015c03d8b0119d22b5406d80c10d0a387c1e98143172a0f347a880e7029609d408e8e1711fa1cc433787190f7e04d43488fd311b9052e4c988df031a266a08ecf510d0a2e541c882751c2e1cc439a87370e721c643df81350e021bac492880311ba26446b8811d15b60174013814b164217745b0803b0b5a227c0c48c3a828709e44c440db845e01ec02b800f15aa06ec06d814310ce155c02b800b018206b42024143974a335206dc07b0aae002c06e8057001e01ec56a822f0182036c0a18183035a23f433786bf04ea385c39887bf06463d520d6cee5035a133c7a08681000a168c04085e2835b06b429581870136382c09841ad880216ac098414380f63b94541412f83022f2a06dc34d06a2090c47e407b80ae002c060839101b601ec1858cbb00ae003c11783910016030406d807b06162de406e82bf07b210c40d68357028501ee06d807b194e219c3ea8337067214ba03dc12f0a3e015c56a80db00f6002c12b81cd04ae002c242856d04ae003c117823d001609d470b8733150e036c45c8f930336133c6664257825e0374367423d801604bc060834d06a223f44ed831a825f037402b800f045e2b5400580db01820f64218812f035a1f54433887d10fe22042f48865067220fc31f8ca6835b3d442298183035a01ee46086bf066e23f4450833900f506b602b83db001609d470b87310e661cd439b87bf150e1c043758485035a24844bd88b912f2324c0cd8d711a461dda0c1c9891ed2261c45d898515da16b419c8a1510ad04be00580c1069a0d4447e831b025e060a06dc05701ba002c060868504ae2e4415f80db186e0ac41628313090a25f428f848504ea385c39b86eb0e6a1c04398811d0f7e1c6439c89790ff2248413a814d072215b46b88adb00ba009c0a58b210bba2d8401d85ad1132062411d823d04920a8a189c72d00150b1600580dd057e1b3c06d42b186ae1e0206dc05715aa08bc0078b010016030402b822f07b210c434282571722037467482c501ce0c4c06d848512f9036e13a80db1c2e254c4bd892510060ac44c8431391ae237c46e84df164d0b163428b9112ee1ff4491894b06ca26247b4898511b20ac41cb4279930e036c46c40e7869a039c121c0a7063108be06e8391045e277423d8242845f037402b822f15aa002c1d785f3095e25a446a8f2f06ae193c13a8e170e621c643df8f5a845f002c74880dd801e015c00580c109fe08bc5b48dd9075e12bc4ee847b04f20ce4683867c801f0e44007881101ba1a2446240dd8016003c442805701ba03044ee88e306ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7d656683730fba24bc40840959bb202fc0d980330cae164403d8b0d013501ee32d8b690ed60c2c04a807b019f2d44456407b9f6e216441f885d10c2210c4fe884510b621242d88f58806734546ec81f51bb202fc0d9803300f610e46dc8f090886230c40680cf01b31a7c303850d1839033e4068af3159a349c47e407b83ea146c28e84ed08be16aa019c03312fe39b4276847507d2146c0678dc280670a54019816d02ce026a019c033087236e403d403388d60f6446189a901b200cc1f6845f0a3a07d646189a9052a0d1c7a6403383ca203401a81f703ea00cc41c822f122e2b341d040d988d60f642ca83c307da036435a851c836702fc03e8dd908822b544d488c31016256c47081b312fe1a444ce83d919ba265435d855d0b1e220c0e3839316ea2c641d8871507da1adc5d746bb95aa110466e8995036625fc4ad880b101a37644d483eb07e20ec422f83930a3a144c441806b09e22c5a348cad51a2902fe6ec80bf08822b5440686910af22bd414a4691817e2b540d988c31bb223844d48441133a0f6466e89950d221ad626186a5868e217a348c1b312fe256c405880d1bb226a422084630a260ec427584f107263b5444185fb050e063205fcdd9017e1a444d4875511851a465b485c90d2102fe6ec80be8d271fa4258c7dd0676204205fc6930d6a0a5425886a5018202fc3f48fb715cd1ad647e8765174102fe1c28af3070e276405f46a59516119c1f38657052b26a414a89168d270dcc348c8fd146a1a445fc8e808d23231419a8842817f00c405f468988c20efc0d8466d84ee07ba326c66f1b0113d60c981e88243245432d8121115a290c17488230ec6241415c84f48c8f17fc76446438ad21e445c581ec8c6b172c372462396be2d022f6c2ad1ada17b2127c43b049d091e05c85631b3233da036c06d009a111474b4025838e17e445782d3048e00921eecb750e2a274c35b856f033633e45a083dd0a6d04860908bb313fe2d5c0908a1e8c2f290c2f9c48d104517ae70f84f48bbb357c2fc45c986320b4434e428f888a18ea0ffc58b18b506e60ff8201051e06e215ac81b056a205a2acc5591c0630422d3ca0b102d1566275869a8a9f002c4ba81c1107914f604680851216133c42444f5890e2432273c8af0c2a2d0a271cb8d0cf913361fc84010bc512ae1fc84010bc9062e136818a892327a43df8e991a66324a213c68d0d26090470a441194e600141748eba87ff282c0c080991bca29ca1f9c38306da26b4005891883e30b8c16d4183833607c209ec4030822119a08ec187047a0c82056c13d023a02b40e088770f2e19ec33e85cb0972351a09ec13d015a04747ea81c1079a060c42943cd843633c433d40ad879a221432183cd110a04745fd80ac879b08bc368813c845f0f341c88bb3079a0e444ff811d027a0f341f98081056e0e4406084b1045e1ea21f9c3cd07222ecc1e6811d0722188c4ff43cd827a13345ad813d023a374456e424d89e6093424c42a18bbe3d22126ca1b054104f608e8a9f038200f44b8411d827a0474126865b05d23e2a0c1cc4903050c4e6ec867d06a212e41c38312875f121c438424d827a093441f833d10c90ae661b85a6849b0474624824d0572226424386570b22224a15cc2b90cae164419b848711610ae619b88b8849b030421342199cd639fa08ec13d023a228a0d9c4ed181e36340d941bb8ca606ec3b3413d838204f412682190aca0ae45674219843204f412686d110c90bce24788928433086419f8884843332cc126813d05e62dac0e0833f12e504f60e08219049a0f3444b8865099e04f41d743cd8382086412682b9066e28c445b43af97ce077215cc67d099e156443b424d8382220c4b888a3066e1bc4461421984320ae465981c1075e093443243af867e221417f835b94ce2aba15cc1c10722030410c82b910ee304c43d42b9838232cc126c2ff05822dac7d0421981b6228a0e0c00b002207044808329075e26b20e0c011001631dc00580110382218c1a089ad067a229c1f9867a83830704569800b002231da0e0c011001626b419f824c83230cf419b884282830d040c840b3941a016a02bc3850632095435140118432004402b867b0b5a0ae40a080b306720cdc1b1883f108233a453d8a6d10ba27f435a885882830ae4008867b0b5a19f43cb8057043223f461c8325064e29ec53685cb06b620fc42e88591cf233a413a856d09260e5c1ff869a8167004405986e118f102ce15c8011028219f43cb845301820f340e08e8f0cf619f43cb80b30ed617220e0cb6903822b5426a84931d890f360088141057219ec33e879700ae114c1e684d50926195c34d853d0c5210de2a78596879b004424684aa8383070479385dc86af359465285c311410c4e27c83130d350ae6008867d097a19ec3cb852e828300440a0848b06ad015e008805706720d8c6318363066e19ec33e8797097a13d202bc01100ae2f9c33d83cd057212421e6c1511c32293c22b405780ae230c0a0885f067a228c22980c1160505060088ad3193d0046008814103950a862798474802305044d480111a7211ec47e4011828226a400888e3086e23f415682a1079a3242257ce0f115d0f3610c83cd191d10de2578c8e857f2a1c103414182820ca447e834118c610dc2458d3e8283004419488fd02820d0422982bf09c6) (ReplayFast.packedGroup 6 0x14ae2ff80b28a4b154c05944b18a82278a239c5410a55104e29280b287b315041ec44118a8218421f7c5410b250f5e2a083d6862315cc059424f8aee02ca0dcca2d01650076001801d14ba0c443d581b90006002c3cf85570ff60fbc2ac401d80a20fe40dc801d081e105c40680030036006452c87af0a260fbc3f7824f1dca13f20dcc0030f6e0c443d581b907df00742078413003e00641f64311803a0af6209841708c106e624487ee81a30144024801900362b0c068401d803a1f54406800302eb05d452e800b0f3e2db405687ae82eb384c406401d901a000c00e8a5d02ea06e43e689fb0c4d06e602980510092007c00c81c114c20efc1f6840d08c105d61f7880d0f9a27ec00e83fb00a2012400c801b037219e42688411099605d453e41b9800600742588a5c803b00743e68b0d1019007618887ef025e203400e868503720fec1fc82c900a60144024801f00360af45308b6918a211dc30680331d790af677282bc88770dcc34f439386e61a72188c003003a093c24787b6849f155c333401d837220241fc880d000600741c988050afa1fbc12783110f5d0e4e09788150c9e2034028801f0032000c00d85ef038e10ec3e68a59049e1edc27d87ef0b0e20042398e990ff61e2426f87c51d960e4a21dc815101a0f04400858707df1fbc188c48706210e4e33d8810803b0fe400f8003003600743f7824f0f5e121c572424f901a014400f80190006006c52c87b709f6120c1c9401d80a606e41fd860f003e00742ad80b3102a20241278801078304bc0e38e990f0e2a1c406867b10223a7c789818911d61f72127c01f00320f041f741b9901a06e421d824f0fde205400587e9101a2c34343443b986e20321c9c4730ff5093e1fd858b049d06e60dc87ef0876181a0dcc595003e203409782c90372396c05987d507261a3c51988008d1f0fe4097880d00a2007c00d868706021f7423b82a50ff613e462c80d88d0f04bc164801f00061ebc70f8667890e1fea313c7970d2506e6406801d0032000c0f289f70b1a189c52e80ad0f9a0c2451781b88c4f20342c6801d00320c1452b43938aae1fec1c9843d0c0e16ac3f74607901a007c00c858b07e116ae0018a5d101a121c3e689fb0fba0d8c34945958cb620321c9c80d003e0064001801b14b21dd41c987ae8ab311fc3f74411896a13143c543e980563062188cee50ff504be1f4800314ba04bc18887e10822296a1f4c7e11d760bbc4064393890e1fba097c7e100a601440248ba300360074775881500060b841b6800b14b902ce09788bf07d219f40598987025e22fc264885b06860e4a297c30303ee0e8c14b8a9888ab10042ac4393913e02cc22a8986846316c4118436997522bfc12240b3825e22fc1f480b3106a26741c9812f117e19ec3cb8b0d06d2244c2018339097a216a059c0b313390da609788bf12261fcc19b85cb113d02ce1c9812f117e02cc42d877d099e267c197834506d1143621a850b84ee189a059c50b0166266c09788bf068e0d0c19c8085133e227c489867b14da0c1417785ad132221fc46e819b06ca2dd2285c65b13390d2e27f834a82fb37341b6817c87870ea41d1829115310e4e1c988f9025e22fc19783c2872704bc45f8393113e19f41a2899e88bf0db418c43939c9e216c09788bf0cfa0e4a059c12f117e02cc47c845f065a216a22fc45f0d82267a22fc12f117e02cc19788f88167117c48988050b5611142ca80b30a19111610b8163179e2a6428542178746199c1d440b388be244c402852f0b56181c2228a9901660a244ce858b042d02ce22f8913100a14bc2d58607016611160978805009a0a740b1844507520e9459c836d061a162c74b460788be244c303899c81672a640594667853a2a62303c30716f116ae42d85ab025e22fc22f891305260d0c44f45ab90b6117c48988050b5607dc41a848f12722b544ce45ab8c0e16ac41a460788be165448945ab825e22fc1a3899f0cfa1e5c33d85c3080612e43be4595860e2672297c45f122628044ce4257860607da10bcf3b0632085c12a82568a1b24e4247883488bf0e4409788bf0fe60cdc53d889e825f04bc4ce44558cfa1e5c286412f825e244c2ca845f08aa267a22fc67d0f2e19ec25c852e88ab04bc489845508be2d7222ac12f12260cfc22a82c68b2b25b40e086e6825f04bc17d899c8b13199c24e86768a7b19bc51d450d8cf612d47c24231846219da285c28907410dde1d483a306ee0e2a097c12f058111d63dc877f0551115622a889e88bf0264049896d038220d222ac1ab17950fa64cf8345068e0cbc2c443c38cfa267a1c9c347133d0da67d788f886cb1c544e98206855316c434741958b6a15b413688230172087c3f38903189a1dec3c1877f0f7e1c5c379879d00fe0cac0c5819511ce0d9432282a9054a000437b8369143e246c2b288ca86d316d42b688c91a3e0da21b2c5b50ada31343c1819310461c5c10f8a1f057601f429e808d08ca242a14ac121122d08be05c8471166e13cc34340f7892e03da0fbc3a9074205a454c41f58aee17fc71941b3814611dc4b340d9879e10c205fc1690751025638f86d90a1501ee16982cf023e02c2019cdd9017e01f40d980330ed6195c5b4859100f6025426181671b7211541b2851d080607d406c87dd1012200440887e10faa20145ba89d51e25)) (q (ReplayFast.packedGroup 6 0x2e72111c223131e002c155cc51121d088e79680c107fe088c1eb89dd1c3e0aaa1ffcd7d130a3cb4628890f0de221ec10d854d11b20ffc3d1454d9b6a226c48787b704363d5c3d142cb93be393437f421b843622ec4c586e1121e002c4c7854d0dce20c4378887b14661dac4c482cb1ed224d444d802b0ae227742cb88d907ae32fc1558325038e11dc47e80a314362ae46a446e79316086c4fd88ba8a9b262c10d88bb0dca1b8448786e70c2607042a689688dcf262c370890f0dce263451882cb113619f43cb867b097216fc19284788de3079405646e793161b84487821b117625a40e086e593f620c2165c98b0dc2243c4c6821b1176087c33e87970cf60b2c25c8969038220c418086468dc3086c45d8c5113151b5e09c83a28da7168c33d45a98b521b460ab80508d231a44002418183020012364c52b0d351af6053831884cf099c1a983968a9b263433e867b0f2e12e42a644bb825e12ec00f469387a6387a124c2eb04911a1e6ce86808ce70d342e4421b8436262a2a0c049063509261b68319167e000c75182490a8116a62ce83a106ea09122cec2ed07460ea414e82a289eb097c5a1440984da13d210dc98d081216746d0889b043619f42d4867a8b3b0cdc204c40912d216744878b0d1062123449a89850ffa252c5f3887b0336196c638862395aa17fc34386c28b3b243c4b4859d0ed61faa2cecb0d106111661828604881326347ea889b14620d0c42b424b838e2d1c5248e5c84472b544c4411f9f1e1822048c65b03ca0c141848915106e002c05689a680f701ec53a40838746092c0948071003d01ee197869311f500b615b852d17fa22044ab88070d0e00b424686c2805b220434382b70a5a2ff44ab8807005a2a8c1ee87110e2a1c6435b89d31b0a18c2016c8810d0e0adc2968bfd12ae201c041802d038e0a9405c87ad076a188c29b80290ef61e0c38c89e90de62f8c3ef8b43023e0904364807a805b024444081c70d0e0a9415b852d17fa02e44ab88070da21adc4e986d9168619d43188cf70a6e1164457822300be1c6c2ce84090dae00b433986bd0b7b1cf42de46d18122220434382b70a5a2ff44ab88070e3e18c437f8a871f2918c60e382a501720b4c5f1811f168619d4120805f0c611b0e0e382a5017202343d28aa319f22f4405580a90e221c541e889e90d6e1d1c11f8675004e1aca34bc3c303ee055c1c44131841e02040984693868e0d1442e808111410dde58880048007000c1bb452f800614ba1b4c00306d10f0e00183c2888b000c22242178006085a12bc00304ad07de00181f68b67000c2d9463f800618fa323c00316dd181e0018692848b000c12240b5800602d216ac00305a90e2e001838a8b57000c5eb455780062f4a2a0c00316751406001888c88ab000c5e7444b80062f320edc00303b50a1e001828687db000c5de43c180062eda1c4c0030e150c560018ba88547000c5da428380062a5213cc003071106de0018baa82eb000c579412f80062b32068c0031671016e001828280a7000c3a7405180062c3a024c003153100ce00189e4803f000c02d401d882e12f46b1401b9196211418a88de8023136c34b4005800a000e00180110066203200cc2ad069e279a008c00300323b943d480110f6e12143d74019800620340088051161a03441808a7114ba006c3c78793003a04bc024801f003217fc3b58ad50f42199c53a844b03360fb417e83b119e5006e00180110f6e007c00d848308ee1ea2028c04900a60144530800300221edc7728278802320340018011006707940ba4011825e0b24406801f0032000c00d801114b200cc70f87a88067000c008801f101a00cc53a87750f1e006c00c8a59090e1eba019c003101a006c00c801114b21ebc019878f025e0b2400f8e1f090e1ea2019c80d0022000c3c980330f3e0a8c3d081b70bfd0a8e3b5880c836f04bc001880d078210ac2d68787150e33dc538850111d500ce001880d003600640088a590f5e1e4c09782c900a60144024801f0d0a155c628876b0f5229c401987a10156066c5308a7f0f4a071c2b94011800620342a0878f036e29d400885fe836f110430340118006203452e800b0f3e1e4c2a0878f0ed61e84097801d00a60144024861304ea0a8c00887b11bb21154530878b03821ebc6da89fb0fb229c40db819b054a1a5436181fc802309d4097800300161e7c40685b11706394c0c48a7113f61ebc16380111e1e0d043d3454180062974005879f0aae16ac3d444558a8211520bec54102f9029e2a080a680db150403642d18a820b42059c64701651b3e63e80b28d7f28ac05945c98a8217220fac1f501651aee2a08cec8b6716cc05946b5964a02ca22bc54108ad008e01180b28d272cc405946919d0e02ca0d1c1a301651a3e5f980b284a3150412840778a8201da343c5411ea5199e2a08f508c4f2c1c05946119c3202ca307cb2d016518362a08e108c1332ec05946059a1a02ca0edc1db0165180661b80b28bff2da40594599955202ca2cbca51016507660ec80b287a70f4c05945958c0202ca2c9c6090165160630280b28a4f149c05941d583aa02ca2bfc5410b2d15562aa80b28aeb15d4059457b8af602ca2bec57f016515e62c080b28aef15042cc45738afa02ca2adc579016515662a0874a83bf15040ef45538a8218320f1c54103c5) (ReplayFast.packedGroup 6 0xa8a07ec2ad06c2071c63740f793ea196c18388ca80e316a42ce404f8126107402781510126208c2458a5d035603f40388103083e020429484030836103c08980f70a2d040e26285291a0503f604988230916041c4368a5d0102239c0d5815502ca007c105823300b60a0c02985270d3a245448d835f1196367c48b407194ba06ac0498423121a040c08480fd00e213a424c407181fa041c0848499025a05dc0388d768207108c049882308a6122c52e8081012612dc23781030c260a52081c90d09d212dc20083f914ba06ac2918527014e12642f0810288df19c44d744238126120441144218902243220fc5230a4e029c2948b67080505460278a5d02a2245a027c093083a07043d781ab083e20ec027867c883f070404987af01021a9a20ec81b0382223a1f5c4c708e10ece221836382de074a16bc3d307d506ee4ad865b05ae22cc0dd894305f60c0439941bb8376257c211841d0ef2253c4ad82d711662774468870b076615744ab85b10c3a1e643ce89e90dda196c4fd82fb05fe20a44838873115e0d042ff884f125a0264015836287670b5c45989dd0b1627ec496882905720eca10ac4bf0a1d05c622084e907a6104c76b41278966144c002846500e6126404b8099024e03cc0b8801f042a2fda1a7c4b308050c4e4d984bf09663e9a039c51300e614420e6c4c30cfd0726735872c837706ec30381cd116631244ad41bb90e6181c0e4895b0376255c32d81cd1166108c20f841d05f60ba448388d104ea194c0e38a3d0c4906ee4ad81bb0c0e0734459865b06020ba479941c98c0e15a42b3895b125a2b544ab41bb8c0e073445989470376256c23e8943090a2a4441441bb92b6251c18981bb0c0e07344598c51120d06ee3038651039a22cc2108423083e256c00589630d3e0d344ee89fb11a220a405580ad038e07240dd846e86270c4c4b18607039a22cc4ad800b120e0bec33e84b509de1b5c27e43138c0e251c32881cd11661084211841f12b6277462889fb11a2241c41480ab015a07040e3894303760c4c23788ed069e0722399c907038220a2396c67d0e531e5c25a84028def0f9433e46e58a22143c096816f0b2b007c02885950c751b0e0b6850e804b194c01240778ace01da326c5630d8504d63298134870315ac1c043e98ad20fa208dc64f0235035618180d484870dcc12145a985da16a22bec64b1c3908962c782248a970bbc60d453d8256391a28ec3030dc9146e327864c8a33193c29e400385d6000a27fc3e51a0d05ce27f817282ef13fc0bb44d789fe135a26ac4ff09a9134e27f84d2889313fc22444fb89fe13ea27cc4ff09f1074e28d81d28a2f14640e945138a2e074a288c51303a5143e28e81d282d705ac0e9416f82de074a0aac15503a505660ac81d282b7056c0e944e989d2074a25bc4b703a512d625a81d2896712cc0e9416d82da074a278c51103a510fe21f81d2888f111c0e944438886074a220c44103a513be28781d289db13bc0e944eb89e2074a264c4eb03a5131e27681d2887b10f40e944bf897e074a262c4c703a5130e26281d2887310e40e944c18986074a0b0c16103a505960b281d288cf13240e943e58982074a0b3c16703a5034606889c108a90d8e20f841d146e0f9216bc3631052152c0e68467120e17fc496800b12c6196c15b830b090e123c4a382d703a5119e1b188290afa24b4233848d1285119e32d82ef06c620a42a588730afa24b401588d1054a073420f841d0c02195c2cb89570aba253c0cd86f7091e0f940e983b11bfa119c4af807d10e91bde2a58873039a165c4a7819b0cae1574300895711a20d8c414874d0e921c5c5438b7500fa0214233884f07622af47a1895e8afb07342ff43638cb60c1c48383630676257a1b1c307120e07342ff892d06c6250c19c8a31109d0d8e244836303a5152e0e6857d0cb20c2441481e5060a241c00580ad12c5073637b872912b62c3437b8729039a074c414854b091e24b22a5c6f7105207342a5887312b6195c4ad8423083e162c2c38957129e16c4123454b92b60c142a58a671259152e24781d2839b20a437b867112b6108c20f80b90e5a332446882a50e66196c32b83050aba21cc0e3854b0f121f140e6473399922344211841f12c6195c32d855d060a21cc0e38dbf0a960d343c6872305a602ac57889468e5b1bdc394c33b120d0b5e53b82d715e11bde4af86f7125a1ca4414848f091a074c6ec89428e531ca44af895b0cb6256c1838363120d1ca637b892d07ae256c211841f0172074c24189470cb627d423b830911a2195c0518873054a071c2ae854b1b7a0b4a385c65712b51bde4ad895f0846107c5f3876b10e6253c4f782468deb0d5c33d46e187ae387a112c29904490b6645188a115aa224a155cb891079026e07c809a84470a940cd80b900fe32c400082771b25086e1b985c883a7074c4c582230dee22ea0e9c1d3055623d20e9c21b0dc21bd206ac24503a6035416c46fb851627ca37bc34704351bd619788ba8dcf0e0c2e442ab8556215a017c02f165d0ffe2c78e8a855734fc155424393820ffc12146e582d22faa2abc557074205a409742ab855622ec370c2231315076e0b481da8a9b1bfc5438db687ff115406842ab84360d1444d422586062e5a111c6e5044625a40e082aa82ff0bec475837317ee0e8434e817f044a))) (q (q (ReplayFast.packedGroup 6 0x2de05b869083d7158c1fe819703d51d2e65e88528e9316d474d8a89175909fe34c89cc81d30ce419b833b109a224c49f84cf0d0503560b680e8800727d406a88fd03ca000c13f88c314e6069469640d594e60db45268003800609cc06a474192fa260c74c89788e7b124c27c4735898237020acc16b02b2007a399c443003d1c2e233867c8d77096c35d45a782da0c0c79e42858b4e20b2139c285048906a60d48004830700a41398182879b0bac00183cd02b60e2c1d046c9950222a20eec9ad07b614b40ee466187c6337a292c2eb03aa3b7a0ccc671065e0d1c55d8959120102260cc80891545092605580a91ae605da101c24501d101961e1828b04922e3c024806500d608cc0fc82030ab21492311c0490749150601f85408a7b26b433d85ad0a7a229c1ed86230ed62b542ff89990cb633244d382fb11ca09b472988c68a7b26b41ed86230a4214f44ba4623910e3474563453d935a3bfc536853d118e0bec3308ab308e615ca29ec9ad0cfa19ec2e5853d10c61e5c77d8495096a29b44cc8813033612244a08b0d107a0cb44808b3f0c462392290ceff0a411b160ce8caa8d4f3d5c0024679815219b446382cd06aa314448d466d81722dfa2eac189033623ac46345d3804e19b22e7c67d1cd614f22a5c4410a1d14f625e8ef88a433a9c33e451f81321a9a0eec3e503b914461f2867889df11dc4c141c597860712222c5fb1b1a13ac222417f8bde34ac30e816589b605fa0a6c165003d00260a68567038e0d340ba89e71c2e017415787310e6a1c644f48701059a002427744ff85c60fb4751853d00a103f636280fc88f71a3426d851081fb03f44b8446d896a130c594438182b613b40e943518a2610340e9426f837a2d2207ec9fb01f9077e0c281de846f07a45c5879081fb08dc036890b00ae225c4fb8877105a09bc4b58351126200ac4df86ff150e36dc4b980fd0cf50d4656a823684df180411bc971046e25ac02b889704de0c94478426f801625d44b8896f00ae225c13785b508da21dc28f882d1efe11ec46a833f12e613fc1a8814d069a0e5c1c08c4b03fd147e4fd897088db002c4ba86f108da20b222ac2f707420e8c3e0838a87f30e2c1d343cd854605bc001436382b605bc1c4812f0741094e095825280af0d8c4b983cd10a625c402b88f1190a0bec193890a86c70d8c485897105f632121b1c057065223c2160c5530d35098e1fc84010bc1091e1e98bc280af25c402b823798a2242a034c36d00d105fe216851080d30b8c1e183a10a7a0e2202bc057001625d202bc36312e21a6c02b869f02ea369c0bf896b00d2148428f40698b0601a20bfc9711b4e0b04180882d02fe242c6e8887706c61a7c1c188d50d36179c3fa891f046e25bc36488af0f1a098c56a8930846f25c46d382c7046e214c0bf890b1ba221dc2b6834112e2374443b817f121609d46d382c1060220b41b1869f069a1a6c2f38973048e1c2c33e85ad096a37d470b436386c61fc418f444580b618e21f8c15b02de007a1b1ccc50479091e4b9867b0f2e172c59441b389d2144207ec5ad0baa087444b406d8c0203f432d82ef11aa0c1443b8307105a28cc4b58ad512620f5c0d9403787e201b401b41ff8bfe24c2094c2a50172292c33a40fd86c623c4123858b1262163443b81ff12ea22dc17d86cf0c9603f41d083a9069a2c34416844511aa31ec094444586ea379422a809c8253071c15683e914920b3a07ec36311e2091c2c1896b0b1a21dc2ae88b705f61b3c0ff897504be0a4c0288897032e04a41f680fc8253097c1418129170a03f607e88d486c7091c2c58931116e0bec222821705860d8c028815701390d8e1d081f7009220b4247816e848f2d9445b41ff83fe195a0d9c48703661eb20ffcb0d105a07fc4e085cf06c613243998897048e152a1b1c9c10b9e1a7c34d812f0c560d8a2e7c5cf0d3e04bc0b7844703a5173e27584c700a2007c4b3816f088e18e431e86990b160e9c4988307090e20b22a5c9c1043e16b42e9873d09d6014400f816f088e152c31d88d50bce14ac2fd869916520e9c2e7830512d627b443b473d8d3e363434d812f165218ac0b784170a2d174e2e98a330955174e33d85d30b862ca439cc4b50cf9091e12389730cf618a42e985c30d36132459442478b0625ac2c589310b1a21dc12785bb048e314445b4247848e1cde19588f0848f0dcc34e872d0bce259c1e782468e67175c2e28b2884a7094c00f472d898e1a7a385c67b12e51bb64858f29066e0ce436bc897079a214a363c3c3074205bc02446c58a461eaa27fc4ff0cf90f2e04b82f901c50b5e220855b07a6165416b850f17820f2a2cac16f02b61652359c689000905c61e984710ab605c2354cad512811a9e2608464801f0c3c007886c842308442e58234878f172c1e34651897e12cc672422389c6242a0ddc1bb0445188e0dd86228c6306ec318464d837619322d7c1bb0b5d00960dd80248bdb06ec2f644278376109a312c1bb139504d60dd8134817706ec05d427b837609ea131c1bb04c516a60dd8e9c8b3b06ec70d44fd83761f921b5c1bb06d513be0dd8dec86bb06ec1ae446f8376315a211c1bb1ab5107e0dd874087eb06ec1fa441b83761aca207c1bb0d510d7e0dd86c4808f06ec023417783761b1a0a8c1bb0f2904260dd8b76820f3e1c4b8410382de) (ReplayFast.packedGroup 6 0x1dac45e82491152219c2b38f6b13de06dc2f3818a836f1a6c62580090cf619f43cb85cb036d031e4588125115a002c46382490c263dac0638d8e84931644378844f0cb9031e09288ad0016231c124865d065223f40638867015a113a063c8ad115236d406342499162164409288ad1152219c19488fd038e0ac406341b7892633ba0c5ceb7115d04964588ad5116204943b588bc824b196c1828867118216dc66488a9060e207409288c50316231c0db8db5001106de77f87970cfa1834677418b838e10ac3c686f30316002433e8eff0f2e33bc25a84b9091622da092c8c10cb60c1443385b7199222a42d88567060e207409288b7036e2a1c29883b1049223f446081c70436231c5378e9484931ed43348a0708c106de3ed878708560922092c8c10cb60c1443385b7199222a46da8307103a22c40db81248493092446341b785aa06dc4634125838e3a54463848b0902049445c42498ace071c329871b0f0e1bfc45789b50ba6179c12485dc836f002424d84a1095a0f84421804d00aa059c0db42d5838e1bbc0bf42bf89ba37c20aac5fb06ae36320a6c155029901de518890b00ee25bc036897080ef0afc0048077126217fc4b840779216125c4b585b501fa22dc3098ed90f061dfc379879d065623c416a887704da062c6da81bd11aa1b9c6e68076857f28c400482d510ee242c4b88497001201b44b780fd116e064c4b585b509f20afc3cd44f9801201b44b7896b0b6a09b42b8867d1762119a16ac97112160c1407e82d50e6e22da24bc67d11de19ec25e86ca88a3123c41c441d8b6a09ce6238cb084af00bc470420384ae09cc297413f8a322c4c26d80a30c4d0496263872d076604ba04bc13f06ce0492018c2f9012e00c410143fd892e04ce09984f887c30fc4289850f09d61cca092c0a9023613840924399943616621abc69d027213e2006c3570cfd001e003800d03d9018630f80610c390dfe055866c85e7136c28b427b874609ec1d0408381060e8213dc15b00a10186030827a840b16c415f41d5837a151c0ea41b5838e3c4c4f58e988013228c00488a1036a081456a82f280130dfc452820511461f5c004888f0732224c3a6830505de0bec432888b111202e43b585ff113a2f942af81c71e2616c45c1877b04ca09dc4f482490012223c451874d05f62224177888b060a21941cc889306fe22943b585ff113a071c7898f1d0cd90f360e3866c84330f8432d4009836a081424782050432219413a88a30016229c0da837f114a184c44888930bfe196c659832905d223f444580090b910e66102848f03690dfe1bf888f040a030420e8897146219f43cb867b097215cc78585c30b7e30e21bfc8a306fe3144444437f914634241bf8841040a06d42458a31112d0dfe1028b33113a228c0da808506fe21945f28b750e221c544f486b713a6123c44985ff15aa22bc5a18cf70c2a22821bfce13114506d6451837f114a06d42ff8893040a12341cc41b5836a228c1bf88a51992222c10286570cb6114444e858711260ff41e645738b8e167a1fec5110bb20ff2228c2050ae6224c1eb848708a115ce45181b5060a219417d888903360dfc45282050fae0f6c326839886ff1d3445181b505de222c17d8889054a0c14432837f0bd215743a988930b0e15cc44e817f1e26229c6f9877a8ea7228c10281b505de0c14445837f05f617a42ae8753090e22641ed857507ae39923a9c86507b622245f2848d112e22742d888890ea2210404289d716e91d460b384c10e4b11846dd840b0a1d17a632b88a286ff228c450837f0cae228c127858b07ae11464518899036a196c10280c111460f861778e1e879b123444b437f9142228c32b82051146162c2f442d99836392432c41b5840a228c447800b114e195c1bf88a105b2093c2c581b486ff0f344478cb3079a22941bf85b1111e081410c88651aba228c060841d112e195c2ae865b05d2222c1a088411416130404c818908c62e0c1d885ff1e8637dc44943cd840a030420e83998dee225a0dac3d707d606d21bfc205111e002c45388a3113a165c3b583d707d60f82102c399112e206c1bf886511461144392820511160f343a683011112122432b88930ed6162c2ff889d1142357429f474f8d3604e439e474d8cb6228a1e6c3cd1035081610288a28e4b206c45184510cb627ec1838889111e19f42338f668a7f27bc729417f838e16c42b6866308563a544f4878909361e643e2817e88a3228c40d8b0d111e27ec65943999036228c1cc88a5079a223c4fd8a311f150ff62e3853f1e1612e423043cd961a228a1ccc81b11460e64586888e873319c440d88a3152232ca1bfcb6d1145086600586f1114d08164fa881a839f220c17b8ade805f220c7768883039e00bc10289711072122c1e6420586fe220c0e783991de21d3422889a90432230c1b688fd054e0de44d5866f05460d344d489a307fa1f24392874f11460cb442f803f0ea229cc07581a504091d4626781631d691d3e1b689c88e9b0dfc4618883039e11441b6892e8d230ccc47e43fd869a0de466b89aa8733220c0e7838b1dda220c1758ece839f245c01781cf10710bc619789a8839f002c05689aa805f00bc44188a30006245c0e7832511f9073e0018917001626ac1788eed073100be4418a730006245c00589ab05e200bc0e78aef165d)) (q (ReplayFast.packedGroup 6 0x2dd227ec0fd116d001e003863089f309141d34047808e1c3a064c0c903d9137633e879709a904ce18d831905a22c7c09986a2886f20e466488231072331c005883d0aca10da24bc26d13a10dde1bb800885470a8c1d044759192181a224c67d0da61ca221bc3231041022e045835f801219ec33e85cb0e51022e04586f71059022e1af8823001620f40e488370116209c2ff876b0cae196c4198591103236d440f82e9103a0c8c2b288fc81170d7c411800b107a0f6c0458d9507ae11fc218c3eb105d022e21883db01160d7c411800b107a072426386570cb61a6c227843688630d7c19b882286bf19f42338729102e3bfc004834318a2207206ec0dd00110b4e3418008836312fc0d842678ba20022132c341104507be22081b6816f02dc4bf41ad868e21641a28009065e06b20c7c18f0926074a036c06d12dd07a631f800883c326640058910831f11043614177896a130c784415182ce12dc078854102250336426857110b903160e08832817715b405589210152004c0e380bb0dfa1c442e986c5018a0d7c0bb81091b661d140c78b4305fa07b41f4825f121a030c1e88b75086222e41a681e0818b02ac05d86fd038e1cc42b682651c8607bc0f488b9018a062447582671219031e0e3856d0d8a174c2d88d57021209942f8861e817702ac05d8025130102ee4f488af0bce071c74c86130a5a1d042b687191b6a1a740048dad055a0a9447e807306e61124486805d838203f2012c5b10ada194c0e389e90a920eb44da8e9901ea1c6402e89830cf202ac24380250cda0b4c2fc80c7055a05445c181ef031206742ea8705058e36cc48d86e300fa02ec066405d93d222bc2f387190bba16c42b68653038e27a42a483ad136a1c640558475069a2d1c15682af11fa0dcc0ba890d00ba09d4084819d170511d638c852d08ea2d1c15686bd11f911d605580a90b62071c4f4856d0ca615241d680f50e3209c429681e50c2611d40398497170606740c786b10e8e0f441ed857f0cad125e12f827503c2243223ac5b1038e3a64329856d01ea394c19781508893148433e869d0e9e1bda20ec6531cd100de01b83cf9992238a01bc93f0d0a260406088850ed617fc4cb83d9189e26942c58037090a1102094c1290e0e1c6a03ac1970ade09b4219841c80df18ec571844900ea013403781e39596078a142c3051f110536134881f08a618047998569038e20bc1e7814d0dfa07a419e818905090a7e14f8826883300141078ab709ae105c20c823a88bb0c9c43043e1815a20621e0c90507ae17aa1cfceb912310d5e1948327073d0b16521882284f309e426182c484f335ac2338e7884330f5c1f541b782b2074a065c8c300b3016446080c707b601cc463800b115a032c40e8cc9092d016610c8d95018e01cc46381b7117a01641ab42198196207406383db07ae01cc463800b115a121c10c88b884930f0400441b7849206da12cc4a10ced08263278367084613f436f41c5876a198c2d883e080e701cc0dbc81d01972a14065414d8ca6376a039c0c7091e05340db88b9098e1a7c097816f03a601cc20683790d36030432b845d0aaa16040e28cee836f121c063414d818e0f6c32b814d0aea0f5c2478208829b031c2478475018e0f6c45686f10382195c2bf80c10cb60c2c45e8357036e1a3c45b825904f21a742758cef0b2616cc25f843f0a1e05343ac4475818e28cc065881d091e11d224bc487057222e2226c44d0ca911d623a881c85270a4c004445d818e0f6c22e881c88eb031c1ed860108bb0f5c104c3eb041109e626484b300e609e434f44298a9a26fa1abc8c50dee22dc29680cb08b9016606580c706ae219c00588ad199222f4454817f103a0f6c214800b115a1d4402c84b3097e104c67743e188ea19da0b2c6630f721e743e286770c3a1a3424d816486af002c70988ac8493123c06340cb93ea032a0a4c7c50f72193c1b08b990cee136c24d85128197032c45488bd06ae18041248ddd0cb6219c18388ad07c21d940e388c5031605221f0c8c70cae1ab434e43578492031c06580c107b6195c32d8307089e22b42bf868b118e1a3c063869d0b261a7c1ab867d180e125c677435782b213ac264801f19de10fc261850e8197030445e80c707b6032c4628249118e195c32d844f06ae15fc06383db07c21e5c2098cef187a122445b44978912132c45b43e188261e5c33e84b519dd0d5e060865b089e219c4548357032e33821abc0c7069a157432d8307115a030422788670c020d5c45c83e1168609a4222ca7b00110f861ed83d70dfa1c6460b85f886af071c53d800904d2065c11b424980160922065c0cb04932c34456418b84d20ac2092c5c50889031e2db8125116222b400588c715aa23041248f6b018e1dac45e818b118a06dc2d888670ace1a742f3861f0f362a1c1a08db71086002431f8dd2836f22b400581b7118d096634f81b78706374a0c5c125115a002c06389f5103a231c0c58383115619f409288ad038222dc2678fa48317062c09288ad0016379c463418b824a22b400580c713ea20740e088b71162231c56a818b0aa6015412c825b0d3e0d5c76a81b719dd0d5e27980bd05c1062e09288ad0016031c4fa881d038222dc463869b06ae062c6774357956206de26584608317124c33e40c791620494456800b118e2b5446080c7118a) (q (ReplayFast.packedGroup 6 0x23f401481410b06273c31b893f0666099a0a0c69d072623f40a08073154200a446781c5104e1fb430981b104320cac752832d00da028449f41c586fa0144183855682831a741be839311fa1a6c550802905f62de446781fb0e7a19f40e8893e81a325e42438832805300a40e240af946606c2014c0af060e0bbc0148033028102be0148a2f0361011e31786588053196c1ed820107aa09340f281f50ade066c1c886850c260c1c12d82a5038e1eb400980d1105e036411b8643015e0904014836b0656011a068c201049a0f6c1ea81e503ea096c1ee87ad060e184c24680ab010a01b408c8a3101a223ca12dc30705de080446b8487103d080632d82ef060e3cca0f1c1e3040109365008879090e2c3440c41fb961a07ea11ec08d19f2005c10cc19b0c9907ee1648f3283a30ccc01241c598a201ca0d8cb0d10662b5466489371e663182099c9c10265068e164814190663ccc4bc848715aa24da099c30709f102760fa81a307a9016e1778aa71d660b62027c09111010096628805b01fa009402e804f14860272012c05b01fa070401289fb106e11140a0402593f606c4012861300b603f40e0805d009e153c40b883b0cf6051c2a687970cfa16b42e188330806124c603869b18b2179c12d85530c22206413a856d026506c6338814180b603f40e0805d009e27ec0a04187919623540e0881e82ff047c4b340c5818a25aa0a0c83b04ca205a099cdf5072d031e33d85c31865016e02d86351b3a19f402dc1b900b600940638a0b1b6210644758cd5058a1214486865708c2387c1f38c02818f23f4002805b0bca23ac1cf405b80b6002c06389ad000a17940e840e1866a23f2063c05b0016148202dc05b00bb1714002405b93f6181c2298025013200140d585290cb60ba433c805b018e10641ab88fc80b7001433c81870a52148c0d580990c0e009402e8ad50cae04cc34e869b02721cf402d80e108c104ce31786290469017602e8133063e0e1411e82c0824f3c8441d4119909a182c40b40c79c3e0f5c126868880bb23f40a0845c804b071432d8301004a1bdc045805d0a5d00960128119018e03f428f88610b9a05fc06380fd024e06c208cc17f018e03f4093811911fa06c60988004824f132409341198652009606380fd038a246430381c5058a0094488876b04320462012c1c50cb60ba446582ff10da0b14090817f03621dec4f4802506c624320d8c1c5024216c432b855d0a620ec452e8461096606c2012c46b0049031e0e281fb03822464210865b05fe07140e0886d05d2232c16a890302420c040bf8219018e031210cc17f0ed60862063c567038e194c30983630f1a1e1c4f487230de61e641388a870ba61b1406385ed059a19cc47e4363898e12ba16ac1c5038217fc65041fb83f6196c180883b0cb60c040e28823058e013c28a41fb8cb60c0445a40c5818a24420e2c17f05f60d8c225417f8cb605fc00583010a9e147c43183410dee26b20bfc2fb06be24640bf81c512160bec2568849009e14ea0e2c2fb12160ba446582ff10da0b1448d8301038a07ec0f041c582420b542ff81c5120905fe17d817f0dee24620bfc2fb1236048417f886d05d2232c1e0817f03c11096107800487830bec17482c5060207ee2cb876b078105fe0bf8606837306ac002401d88a6268c4d282b7012222040fd89a70d1620dc0e08915188a19ec685867d0b5a237c21281b9190216ac00e899304be065c5c18412884b114c4d182b70382311448a86590ae21374212468b93f6268a0dcc67d0f2e19ec26a821f0926301c0dc86bb0d3507ee53a89a3056e002c6228a40801307ec00446838d4e0022297c52f001119e67ea80088cdb27e400444cd8db600220a8c1510011106620c8008843f087c2664077843e01da050c0a100110d8e1b18008878f0f1c004465d9e2e002232ace230011049609280088c931b1c00442118422002202bc05700111486290800880cb0194004406980d20022323c697001104c609880088c7f1bec00440238046002231aceff00110da61b4800887870f0c00446278c8e0022255c21f095500f601e800885430a8400440e181c200222fcc695001117c6632800885cb0b9400445eb843e287a040c081001117a63ad80088bcb3d5c00445e39af200222efcb11001117765c780088897112c00445d9843e35722ebcc2b00110e261c480088bab30140044315862a00222e8cb9b0011016e02d80088b972f5400445c995fe00222e3cb150011171655a8008807f00fc004422d845a0022105c20b0011089e1138008845308a4004428185020022109c2130011170e2e580088b7f087c2f2422b845600222dbc21f0bc5083e107800885170a2c0044045843e011211dc23b001108e611c80088b67177c0044235846a00222cfc5c50011161e2eb8008834b069400441ab83560022148c2910011160662889a28aeb268c4b78c51122a070435c4027804e35a2031c063001115ce12d855289bb19f430684dc8ae33cd437a40918122268a2a6ca6d0011055e58689a2816b3b8c74c4055860601540ab80b4841b083400441fb8ed20d343248c2b02d22a6a0fcc1f903f600d41f74233846600222a4c66b0d5d151e4c08db712f1150640b80ab10a914be33d867d096a18d2296c16d05f2145e5ef8008800f071c457819b0f1a1c5c39186f3000e) (ReplayFast.packedGroup 6 0x484005854f1466266456a894106760772045c0290026184c51980ab011604840f0800b0a9e0774354408b95aa180432d82ef00520f5c058808b1c3e24ca045c0b10cb60bbc014808b0572235a045c0d1016218046ee8a330cb60bec02c8bbb01160fa437f8a8701a6151c37b87d081a7196c1eb82ef0052387a068c0b11bba196c1778029057221e2058cddd01160ebc014865b05de1804055846b024e28cc17d80590722022c0588937119e0d0c11e8077023102c6243808a815f12d413c40ab8c0228cc6ee865b0026184c1a2805905d20bec09081e10016239444381c70315022e32d8613002600a441e800b02420bec02c808b10760d14014865b0c26004c41e800b02420bec02c808b107601e41a382b4814701240b78216812b122c036402980663a2456a802880f30cbc199806f804a0162023c04703ee0a7402440298052004c3098b0d02420784005888713f6016430086130242004c005894107ae1eb405181c70ade01bc277404787461b440fb40298026184c5868121001627d44724013815e004c4fd80728027184c0148121024a184c01481210026034403c4013802611f402340798a722602009c11d015e180432b8013015628cc4fa88db038e27ec03982a515aa24dc1eb865b00f22d1c04a813312f101e608e80af0c02004c51989fb00e62b5449b83d70cb6011c014834d1802186c069822f027a1192009c0af023a27ec0398ad50c2600a409080e9023a02bc3008ad507ae196c51989f5025e004c09988d6802702bc4fd807302822b5430083d70cae15740608613005204843d683dd0026028c03c847701b20d341a983550d3a02c42f386dd115e103c3c686f30305050656a80af0c020f5c32d8a3316da21e4099c0d3148904be2418046824b0cdc222411d805202ce37684fc815f184c0148121008e02cc057882d15aa04ba057c6130052048405980ae81a30cec19f802500e502f62cf8402816702cc05e80471e662b5408e829e816702cc09288fc817b02cc47e86130052048405e8d38816702f456a80470c2600a40908133070602cc600869f028228cc0a581e901a1052e19f8aae828302f4309802902960482099c0bd0c2600a40908133107605044f0833b089d05067998133105e207c56a88270052180440c8569038e0504039830b145e01bc0d141418c2600a4090813315aa209c0a6802482673ccc05e8ad50c2600a40908127023a0cfc012411d8c2600a409086f118e502f656a86c1023a273c61e86c1023a02f41c68686817b02f423c80470bf605547648f32823b18040148a33018a184c0908ad5023a15842228133032227dc07e82e907c20ed41ca8186826700a43098121088a2c140c8412f891e0472092c6130052049409040bd8c2600a409080bd024b0c9401240bd8c2600a4090832300e502be56a811d008e07047be40ad907607044b940078ac6001a023cad50c2600a4090804700e602b40578601017a196c0f2830b0706101208ec827038224c205ec029015e011c32d80ad0d3e1a7430184eb0e5a079418580bd03be0b82068c11d08e502be0238073005202bc600869d0d3e180c26484eb02b2007c223850f0806131426189fe815f011c03986130052048419b804700e6184c014812101a202bc092844702ea101206cc2a501b20cdc19d844513010346264869b0c06056428984b5096e27fa057c0af087a100a057c0af0c0228cc32d82f5015a011c039861300520484068816102b20e147a340d1869a143c0e984c701a225e420184bf08fe25aa068c0d111ae194423f88d481a30a9406c8f93098a100a057c6011466196c17a80c1015a011c0398613005204843f688cf126e158c191800708f2179c34d869d099205d40b58447066e0ce419d850f024a09e2056c65b0c2600a409080ad015e21c41848826815f180432d86130052048405680af01a20c2443b8657025e300434e869f0266180c2648159042a351a097c12f0266050434d81d30c0605620a0c4c90d32351c25f82bd0a1e0a0c31c41338c5a10f434d84c91a8d04be294879281a3377440c40af8cb6184c0148121015a0f5c23f843106120fac43c40ab8b06163443e406f83361e4432186610f0d016e1f18536808f011c02d865b13f600944fb82e90c2600a409083e104d218047998a3301a2065c21485bb00560ef202dc44913f6180432d83d705d2387c093404793f600944fb861300520484438882704d2070407e86010cb60ba451988cf126e071c0cb8b83031616b4288893e80532b54037805b053a270425d85fb0052100c02382fb00e6090c3cb88fd065e24fa023c06f008e016e014805b15aa280a02dcad500b502762b1823d0f96001a02dc06f0a56179c014809d145e06c4057893300b6233c0e388af0f1a04bc391882701560b341a683a0825f01bc014827f0265016e1bc813300b502be01481fb1055027601482ef119e07ec037852b00520bbc46781c70bce24cc04e871f0db222bc057409d860e0bec413837f00e501be014839315421a7447e834d06fa04bc02881c5119e01bc15684470c7618e42c1858d049e16b40d888710cb60bec5a3807313861c6a037c69d025e0df402881c5154200a404e8871060a163403786ce813b00a4550869d025e0df402881c5119e07940a081fb013907162c5828e82830e4c34e837d00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae13681ea82e305c416b423d891a08f2048c56d092d00b6048802c82370d9c08d4275804a1c82133c0131431003e17f800e84cb004c50b425b80262caa128c01318890066012801880db01b405941cd99ca0f1c0e6424f927a004c49d424d9016004c403424b9072004c41b42459252004c4934243899619520f8c0730cf6170c2d98f8c83d30c8c47e833900e60cdc0f4408385c607c404182dc848309f42de870c835f0d14065418f888205b40c74175866e032a0a3c08b041a2b62086c4c701150066086817505421ce40ba85f105f2245c22289a3035e238412088fd14aa09d453985c50a4e024c00c814700e509060ba810d054229cc11bc20f156e19f2110c13114e505d62f882f902ea23f44d48709122d05d64d485f105f20ca448b410d821a17c417c81b5011608840ba8a72845f12b43904175841e177c031823b00ce05d2110c5f105f2245c47e83270d9a01ca08bc11700e5086e6db8ef0808f0be4023421989d2074a10bc2e307da040c13d42158cca032a102c07303d223f2100cf4b002624f42b7899483f712f403941f789820cd403941f58a3e01ca0f6c0ad1231054618283f881a70d141a3832f01a601ca06cc013039226a419788fd068a0cec06c8151122d07861f884f10bf9077e1f2846c83bb21b40e0887683b709a42ec891483b302e432788a8837706ec47141d18b620d920e2c41d0df9035e06b88768377394c44241b58016245a0d8c8830347004c027419988ca026604c80728327220c0c5c65b0602003e17482fb001e062c43641918b4616da0c5c3e10115061e1a289a8830714bc0b5c34302cf1c2c039416188ce0d0c0394159860e191a011c035004600120aac5ef000d0536183860881c72f14071414b8442138430c413d927e120c4c0412f85160ea2091c12300c102565d981e913fd01e603c88fc8117025404588c7033226b4097883d027a246c0458edb118d04f658689aa825f070448d808b118e26ac2468941027a04ba074c30501d1025604a89750a42022c46384f70116231c03bc33700ed02060408072828328c40394077868601dc039413d8ce214f2099c4c100e504be0cc89ac82531cd40394095935a022c04a412784da16e4697412584a20b6a08ec16700e504662598130819b130c32a40af83d201ca051c68300e5022e4d5808b13f620f2045c0c113560094051891b0a9e022c039833f160226b2045c0a31236022c4d540a393560bec520879e80e701cc42f40a1814609ea018c04d006102760ec800480eb0bb4124824506ea0a041d040738cb601cc183884906020164009885d023a20fc13a8075013a19c405088590ada02bc2ff884d13de2ec43cd886b10a619f42098edc815f01cc18080590142216408e809d0026217441f8307109209d417a853f1089028603983071092002c431809d0026217408e883f0602016417a88450ed63654066854d038e0a9405c81930812092c37e834d13d2305434e409d80e60c1c18089ff00b101d60398307060201644ff8073060e21243388301032219f433d85c3015d01ce03a807305de0ba402c89ff0aca0b7a039c11d107e004c42e809d10b215b403988170142214c2ff884d0232009417d826d032e212465886ff0e021e7432f86f71c9a218208cc11d102e01cc05088530bfe213403a80590616123c37b8861068a2fe421d860f09d60fc41c48bda814301cc050409d9b2a01ce03a809d00e60094422811d107e004c42e8db510b21dac08c409d908a01d408e883f0026217415b830b013a2fe4430867d0f2e183473c8ee70c6a36d442c409d8026086a03ac863001621241778075013a04663708118813b218c005884905de211403a82fb00b2004c42e811d107e027443081b50ed6216204ec3db002621742f7811d107e19ec33e85ad0ed6216404e89ed0c6a3ec203ac07510a6028640b848d09c901d6431800b10920bbc42282fb00b2205c08e883f002621742ff884d019a365442c89fd024a218437b80750141049608e883f00560a94009885d10961f3c33185b1024a1c6c37f81ed037e049c24d8dfb1cea1e0c38b80890375049e2d8866303ae19dc1db87bd0e2e06ea092c713150e1ed415d8e750fc619da08ec65b06120c1440b88490de2002c43140e98516192206cc0130d49034e00983f681a315ac43840b183b60c52055c19b040902560cc88c6806f0c3c3134029896636ea009c029012a004c3098121001600dc431833900b10256009861300520484005803710c6022e19e8024806f184c01481210026002c2e7800b135a0cfc012875700b100a6045865b0052004c1778f33055602c404a80370156133c16940ab8156034432d802901160bbc79986f881a302c401486c1107502ae05880370cb60bec02c832f015500de32d82fb00b20d14058809508a60e4403b80290cb60bbc7998305011620ec2478036816328cc0588ad50052196c1778f330cb60bec02c8095011600a41a580d1068619e2058c0290cb60bbc79982fb00b20c14422885913fa150408c865b05f60164058858b0bfe071c1e683d90ac604a2068c34710750256014861300da022c4db808b0c260252058c65b060a00a440c808b15aa2fc2055c1e908f1022e56a80290cb602ac177808b088a0ae4093802500b201e41a3847903d20462055c08b004a016401480130c26) (ReplayFast.packedGroup 6 0x8741c4801f02c60e92041c29f01050956124815302c60e24151423782c6007a10fc3a107460a041f841c382de372a0c0c29705a9017602e8c511221031633e867b0f2e087c1924081886609ca02ec05d067a0e440628181058d017602e80810385087616c821c81031e8402e8341010101764cb805d0f420c9c47b8237026101761c8805d018b024c04c80c4843b03bc18d41ef934626542b5893c836f0a7c170407d80fa1cfa0d3c03f00920a6a0c7c1e91179063618a8198827302640d38004826f34dc16340d9813204cc2348415022d02f613181308073105c00980390bb5022e1558f388073004c04581b5017a00e406c80ca821307a4065408b8392004c4d4831f0926022c0db80c9868e032a05ec1c9002626a43098441017a032c06482650b0a0c4c2498495031e25c4125832f090223f44bf821907660e041f8804900a22f2431d40c98392004c4d480bd0196110430980c9092a12cc255818f12e20a4c125832f090223f44bf864904322cfc1c083f107360c345e4818c8193004c0e489a9017a032c1a28266817b072400989a9082e06dc09b80bd01920c040848883132a085c47081c70272099c26c82b1023a358209cc495063e0c6c0704109807206dc2e084170392110405e858501fa18ec14483f106aa1364249821903de0af2064c441036e03242c2863b00a20a0c09c40c9836e0c0409b80130192220c2b1899481930324050801303920424149830b01c226a2084c0a103920422064c34d0736032415580c9036e105c0e481090b3e0ca420141098026088a064c2f905c602f400981b70602110409b8391082e16b40e486130c960b1444182190192136400d89290496099c4ca81c713da312c6db85f704d61dec3c187190de60b3c16686c5055e0422064c5ad1076265c2f488e3032e08740e3877b0f061c6437980c9059902f618984b3082e0a7405e403986760be42d38038826f104c09b827b0622095407e8417039216fc2968226826f06dc20b81c90882156c31d8137052509ee13d82f90677095407e82278026184c113429d8392168c2df427b836e0a7431d859500a209ec09cc13903a50a7612a8417039218cc278830b0a2e13646ca84aa84ab168c1a541b78b42105c0098f09067606dc18f849509260a7431581d307360fc412a831d01c10a760e48013135106de1a7862b0b42105c0098f09036a124c14e81b6869f168420b83528697105c1a7433b882e16840e4833b06950d5618f840286a7100c25980fd0026184c12581c1122d0d2e00985f0867700cc2df43298926022a185c11d07510b5616b82d5003d0c062c7844114a504de2098d950b7d00e60b68417039200e41d480510c6605b40e98493026e0f2c26c403982da09ec1d4828900a204e40f7809300710b1607e82f9057b004c309897f0902092a113c93d091a092a111c6911351076e47e832b01950686181815f0751065648a81c91231060e01f81128247044c113831c8243025448b40cf8b6219dc2af85050c3902962f787b30f7627a43df86eb136a34ac0918c92812b033c45680a50129033e0678a43001e2882067c025014a246406780b30242181c019891106760ba41a480990585058614782de823f17bc28d87c90f8e1c8c36c81a11625031e15e8dba814b047c46589dd019e02cc45684e31222047c46589f5014a21b40908195018d047e052886d0242004c08f80cb004a076c0b089110b6a060c4828c4b0bfd060e08f80cb02c2029400982c9058a290c1ed8657090e24341e28e1e82c3033c111411f819e01dc06340a5823e208c2d2890d17ce0292063c0cf0166031c33e411f94c6196a07bc477026e0c02067ca93069621b419488ad0242060c0678cf71e2616b433d8918819f060c08f8823019e0f6c1a5886d024215b4194877b0f061c6438b86f302c20b2407b41838bfe033e7bd80ce82c322b43f388cb054a128c13f40cf82c20ca406741618652060c456411f865222b4090811f0b62058208fc329115a047c0b0c9190cfa122c0b0852e823f0ca4456834b10da1234482808d03360484245830b09022434690834b10da0ca4456819b0242191415382a5040e239c465877b023e0d4a185c42106520d2c456886d0242066c10380c106520d2c185886d024222b40cd848b0ce21234482808d0ef61e0c38b82bb0c8a2ecc2ff8f8f06a7043414782f486972f9c482865b14c617ca194c3291ec106463cb81910cf50ca61948025024226f43b589dd10da244419dcdb511950cde045857305e90ca630b8904850f179c045418d850e06320b9c29d05c103e607c8172864b03e426a410f81f2135a021c0f9008503ce07c80f280e7043c0394113822601ca08ac11500e5044608880728647119c039431f896e01ca0a9c15300e500fe01f80728217042c039416382c601ca0afc15f00e50c5626780728127024c039430f89a201ca078c0f100e503be077807281ff03fc03943098d0a0e3a180c68509f50bfe342841081171a6c04542f58d3e022a170c69d01150b7e350808a85bb13ac04542db870a022a16cc38701150b5e1be808a85ab0dec04542c189e6022a15cc59301150aae1b9808a853f0de4045429d8c06022a147c38301150526334814884ff066c3184037804a00da05bc2ed016d037601280dc84fb157c3a440958bd6025213cc00302f9)) (q (ReplayFast.packedGroup 6 0x121400741258242042419e80810566003c09281378ce219f433d81fb062a096c00e80b2824b02040848613032104260c782b2805b00b446f4081810221b40f4819310cd0206092891901020cf4092891903d203be46280251351020609281091232003c06081ed00ba04dc4d481e9118a02646f28013032e26942b685b504d2020449f81e9118a02644718a370a6a28740cb82690f061bcc5a1826901821e0c3bf873b0f3a385c048834d1572179c23280ef1436166439e82de826f246406081ed03d2231404c8136824b04841a0810902420cfc0e080b303d2028c0654109824a20ec084812103962a444d4412582420a7c15941098212064c7ba410983160484059800f00ba05840f6810905ce063c4d48197002615d41b8893f0d7e09f42f381251439058614f81088287238400988de824b0fcc092828f02c20c840a183fc83170acc090805d001e062c14f89a8831702cc009818b004a15d41b8829f127e07b44718db50d7d0ace0848120853f0cfc0c7429b80ba199c29941f7813e045a086c343019501166f4867b0f2e16da007c449001e043402281c39c2626a2086c1c3021a0bd20e1c045001e0b540e182ab11fa0bdc0a8c32f019504360868045001e054419988fd08aa06ba0a8c00f008a043416e838b0c7e03240c1410d801e0aac47e82d502de05440868045053612042438e13127a25c422181f70a1d0a6e709897e82a30b74022800f053e05440b6829a853f003c022810d05ba0a7c16a816f057220e418282b285730c0c77e429f853e0b140a842b382de3bf414dce13107105461c58151074e0c0c41c4183823a0e920a3c95d11550116022818313520d240a3427f85da0a7c1d14147830626a40a38044830701140078c5101960d0c02e8183110a003c62880cb008a2c3417580851992238c5ba871113d2257414d82b30455060e0078c5104fd051e00780e10556051c1f8818284ff032c1a380448493053440c415d8bfe034206ec5ff0ebd036e11e8c9a81ab361413f4045801e047406d80d50266037404c811702ba143c22184390089037606d80cb030e036c0078cc91e8a003c06d8b0d00ba03741248281868a2212124c6570aba004c0cf8345134a16d41368db50bfe24fc5c08cb081bb0d1441d40d5801e035406e82b7010608b666986c881bb036c06581870196035406d800f068a238c17780dc81ab003c11680fd18a2035441c8509049232e407e40d581260be406a422d81b6032c0c380cb00ba036c009822d050222144b989a5011a2d545ba428181960d1406d422d8196036c00781af05d60c1c06ec2b91391036e06d800f023a04cc289850f05ba0e24116828081b7003c06e82cf01b6009404188e0859f26a415188e281bb037400782cf004a03f44d4821d11fa0ab433482e505d20926086824885d30b3c01280dd0a1203f2172c00f12fe0474226834d03050876155821c859f037402e80cb01b622144d48973047a34c464c42c7847a17fa06dc0cb001e047406d40dd831e037212ac2ed04a9063e012801910710376007811d01ba20ec41c818f00f10376065800f023a0a744d4800f01b7063c49740ad85ca037204ace3f0a69003e00786f7059d003e04a82c7024202b40f281e90196003c06d4095824202b40f2809503d2032c0128256812b0b2416382cf0242025406583110682037604c80dc858f04840568b6d13520cfc16342cf8892048405982cf05d2070419f82ea801f003c32d42e9859e02b41748b6d13510ba619f8120859f0b6409082cf01650b661638120819b033433e84b503bb170c6a340ad815a048419e82d905d202b409081dd0dee0bf47924311804a0c0637b89a883bb02b409081dd02120cf401b42fd851e0dda174c121016607040ee80ad06820baa16dc4b5093d07760ee8121015a0cf400c42d982420d0405641dd824202b419c80ca835b0a3c2ef40ad835a02b4436881903d207740fa8866815b017416d8197035a04841348167060202b44d482eb0266004c32d865703d20b644d280cb0b6a0264174846311c60ec429a87830de632c417e8c5c8603048419f82da85d7112441d42db835a0b6a0ccc19901950b6e090810905b607d405942db82420b3e0e08839004a04220d6c121035a07a416742d980ba199c100856d0bfe268a167c0cb13f60b360b389a8858f006408441ad812a032c00c89fb067e245a04ac0951de5034602e820101a2013a04ac1e9012905ce01685fe82070b6c0b9405d8206265c02e81ad11790b1614f82eb16fa0fc2124c3b304910a6e115829b031d0ae608e82ab07450ac61558318855f0b5417042a385de0952039c03f022e01cc07884d3084a175214ec15f060e0ea41d182d70711048e0778122845b04cc21f84431b75063e155818385ea0e9416e83888207040c488805d031d044e078818302260124116831c85370ae41f8422b85560b82032c06504562ada144c6210bce06da140c2d50749092616a82f48207265402e88bd161a20cc0818077068619f424583228207265458688330cf618d42d984031c0e0d7c245896a81c70c8c33f40df8492040c10f40bf82be045c06f807303f62d2a028c051017d03560b680e301a909ce17c827284f70d24139c0930585099617c815f07460ea416b805080bb01744ca42638c7218f42f385771d961554547421d828e) (q (ReplayFast.packedGroup 6 0x3f6586829481bb05c415e401d81960d1400e40219346101c4b8401d804200740a1800f0016332414a4021804200c200ec01d028200c201bc06d12e10076164800f00160a54018805d0042004c0168b0d01ba092a007c037003a03f4012800f11c201160dc8d54801f003c083801d01fa009402282c90182123c49e810f890a1a4c4bf4045806e0114087833511fa0aac35e410f820e007407e8025001e380400e80a301f9041e00e818f01fb032c022834701f9040e182886881ff03fc18e40fd808a007401b832f043a23f2077c5b10ada066c75640d585de00ba062c61300ba157c0ae409381a6268a02bc81d065e0ad2025c02710320c1441c4045803a011401289a9003a003c025818f0916015a047c65d03250116022808f118a00dc00789a900622c3441d809301aa021406280db80ba02fc1e740d5808a023c462803713522c3441d805d001e00740498031059e02ec062c5ff155d02ee152856d0336071c05f80c5079a030c05d81c50ce9031638d871f150e1adc36c84e7040d02fe0e382a50ada066c5ba8bd10e221c544f489d3115e185410340939352384c442408f803a19e2022c037008a25cc045883b0916003a041c88510760b1c47140458106007401b80450196023c33d85b30b8619f4594849305ea0aac4ae408f8c0e003c00e8d29002619ec2d985c30cfa0c9424983368107011406586070106030401b805d011e005c048cb0d12e1023e01b801d00ea060200bc08f0ac62dd41ee8cf90e221c5400b87190d6e274c06a4083803a00dc0138175025e17740b482d481030a2c0d0402d92de00b4460406783f62ca2022c01d006e0174065804500ce26a44b982cf053a036c41d4067803a07c2022c037003a019c44289a905160112033c635010219f41458a05008b0c1404940319352004c4d2402786060c1c441401d8c0e017401b8031003a009c02280830121011615b80be804f064c07e833103260bdc049829707160b540a983a2803b0114018801d006e01743098013049626a42dd80c51b6e1dec3c186f3004e0cc447e82ab09fe050c65482e0804f1c642b181970c26093412280830286194c0e38b83004e09c4362825f00ce23f40bd86ab01dd03f647e82ab08a903160188013001e184c00e824b008a064c24580c512e103be156835d0269031601b82f70532024c309800f091e093c2c780c507f6100408786b2818b12c423981851ce1024e1d083a902c60b52022c0370062020c33d85ad056e01740228093017e09b40628c4b11c103166288036817f00dc1c889a304a2196a049c05d006e00c404180450cf616b433e861304b6050c249828713d902466da8053856e08b2022c037006206a40c94031806e01740658031008a061c0298ed90efe1e7419588fd0456179c048405380260582022c0cb068600dc01880cb00ba011401086131b6a0cac47088fd036e0b4415840218042268a018c0cb00620a040188883006e01160098045026d00c601b80310196024c18289c9055608ac17a83a3074204b40294093830e032a033c2ab02060e9417a812d046d00c600e8037001e01740188e13019624f424480768063032c018804f15920d0c0658ed90f061c5c0cf814100a3032c12b8107154500c620386130496004c70040218cf619f40fd825a803b017401b800f004200c400e806713f624f44d48db70efe1e7409389a30322099200ec03700620be415b800f00ba19c4041805100ce024c07e801d016736d436440938a0600da033c03113f60adc06084a680a301441d086d1074500c601b803101962c340c3403180ba00c42b181e50196008401b800f00ce024c49e85b51db209b46da84330efe23843ce82888127032c12783430125019e01b801300cd024e0af80cb033e268c203807112e2050c43581250dfe13d41d2408b961a26a2018c0310c26008401b808b006e032c018809304060cac0a340938c26008401b80b30117220c033c57f141d00c606580370362013c14c83430341008601b813918a20be4010827b13510086077803702723144441818b0c26003c02e867b0f2e01142db808b0042031401882ae8043020c47081c705f2057c04983a3075207ac16a8067004202fa0c5c139031600dc62889a30323011c19888fc80a30b5c02882d4831700dc6288265134504e608680ef006e017409c815f04fe05d46da8181961a23820bacb0d110504e601b80ef027201720b0c345134904e61ed824d02ae004c44180130196030403888e1000e179c09bc2e1024b0aac0ed4109800605a415c40ef83ca00dc56b80c1094e0d0c059c15f06060e8c0c081a0806f00dc09040ad9616078a01bc037067a02b201bc037024203bc08481c1027202ca084c2b703ca312425340ef824205d4056c121001e02b401b82d901de07a402580ca81df02cc0e0883909122f9c41340ad824207a40778121021200dc0e080b303d203040658341015903ce0c480e783ca095c74688ce814f16cc0ee40818cf6190433e4037824a0204007812103d2070406580b3006e04dc19e804b804a00f201bc1250242020401b833d0242070405981e9031a032a01bc1210c2604940e080b3010207a406580c1006e0094051824302c225fc30380a701ce1a042e182a108ae12c416081ad093203cc0258d19008608ca073c1e9019600940734161824a) (ReplayFast.packedGroup 6 0x7414586130032032c007805d03123a3407381f9037a156474c878d0e460022011c00f001604840138051003a014c0118019019602e402085ad00ee16444d4832d11fa2aac02a851d003e0124106831d0d02125418b4077806a003c0058121003a0a2c53f8acb0ee5010602e800f0bde3a6c020877b0efe27a43df879d1c6a151407a823f057e2c241e8842f086a041a028c121003a0202011c01d00a6184c060805d0aba157c03b828b0046014449e407781b20342029c0270346013c0d8824f005e0a4c2c78607006a02b41d0402b8136119200ec00f00ba00ac23a801c8057003c005812100a631440154053835e023402986f70129014e007801d0056002c09080530196017403b8885127e0c1421988510c0901de03b808d811a003c00581210056037432d408d819602340b58095910a003c00581211c2600aa046c0cb06860074007800b0242014c01580cb00a2017404a843310a2003c00581210056032c22c8877161a023440c4095803a003c005812100a600ac0288871060a045430240518c2601742af845901a100ae007801d00ba014c30981ef012a0264136809d0196014400581210a0624f441c802b059502761a280948133003c0058121039e06bc04ac0511352025437b407788a601da04ac05d003a16d4029893d0866184c0f7809504da381204ac0511352114c007800b0242073c03bc07701950146303805d00a624f44b8801d0c2607bc00785b50bde2dcc3bd87830efe27a4379879d0afa0144136862107be277a028c053127a25c402882b7091a129a028c01d00ba003c4b885b500a624f45b98883001604843c187170196067c028820303b5014e04a809d0132014c007800b0242182417d810c813b003c04e801c812b003c0058121013202cc04a409d9192017204cc00f00ba02640cb801d0b6a09b40208ef08133003c0058121039e0256065834300a7003c0058121003a017404a8053159204940c981ae80a7026404a805302660d140cc4053801e002c0908095003a0174082810311920ccc47e810f025a014c04e8ede825b003c005812112e2041413988391972041400e800f00ba040c464800b02420f4c13982c91c3d043e007800b024225c408282f9107232e4007800b0242041417182f9003a017408188c90d2504160d7809481330074007805d08ea02640078095001604840d780b385f6299c0c94099803a003c04a805d00160484059810311920d14065809904e6353c087883882070254007800b0242073c0d740b3803a0254007866300ba16d44b882590f721dfc059856d1b4502ce007805d003a16d404a866312e20964405892904ae3bc4007864f0f761bac3dc877f0f661efc4f4801d0cc601742da85ef0abe3a7c69589b50c3e187415f814a812b003c0058121012a007402e81031592059c442810501960bec4ee80b30bfd0416007800b02422b242ff801d00ba2214136800f001604842da8cc90375040e1668095801e002c0908095020602646188103012a06344d44103801e007402e8103020a049646485fe820b003c00581210206032c05c801d07b601742ff88510bde157c0828ed9086a10bc12f82610ef627a43df80f51c6a151415f859d020e0f4426f8da5084e19bc1b388fd01ba049a081c0cb012a114c03b89a8812b003c0058121012a314402e801d001e002c090809508ea073a04ac0cb012a01dc4b940958916025206ec0d502050236046805d033e00742da89d71545025600e800f0016048404a83db00ba0374303800f003a002c090805d1192012c08a40dd8ada157c06cc249110502561ed800f001604840f2804b01b2045406e83db03ca003c00581210096036408a8579008e025208ac05d0196067c05c800f003a002c09085b510a217bc74d8105086a10bc3bd825f04c227a43df8e3501ea151415f810707a23694337812711f9041e3a18747083e106c33584e11a550366007800b0242007402e855d0abe011c06c80dd88b220e206cc05d003a157c007800b024202560a68fba808f003c005812103ca012c1e98f830c0a20e200ec1070692025400e804703ea15d2023c10706920074009804712e2037404a8115023a0362023c04701ba030411340dd820e025408a801301ba25c41a48117823a04cc2a540dd820e0d2404a8115008e030400e8217023a050c08b819301ba01740cb80950882041c2dd89ed1706179c12f86390072143a08bc2f705320c2a023c115002620e400e8013020e19c40238222822b003c00981b4820f0254007800b032a007401881c90b01025e3df8719027d025604a800f00160a542c0801c812b04941a4800f024a198c02e85bb0026041c125824d048a002c14a801d025a065c09a89710132353c0a18097027219dc161849b026e04543bd8094822b003c32781e50f7e121400989710132353c007897f0d2611a41ac84150792045408b840b14360e74131413980ba1ee43bf8da3026f043c100409780ba065c00786630b7636dc4f68b830ef61e0c3bf85f70bea09ac04b87b9083619dc2c484a507e904d6096800f024a198c02e85bb002609643dc877f043504b600e800f00160a5400981ce824f0ea41d08163009104960098107049600c42458020820f003c005829502ae041c007800b052a064400e4107803a003c00582730529007606583430039)))) (q (q (ReplayFast.packedGroup 6 0x74007800b0242004401c8167059d00e6175801d001e002c09080650022047402e82c9007200ec246816700ed00ee1458305075100e61668011803a01bc040801100de019c47080c9001e002c090801d00d10046037801d010201bc064883900e601bc033801d002200ec041803904ce021c22081b30579021e01d806700de01cc41c8011044e020e41c800f0c9e12b43318671001a002c090805d0aea120433b897f0f661ee43df877f0a8624f40438551063617841b7841707e2020a043c05d001e27a421582c90731020e1a680491732110c179403b80ce01bc03988390022003c0058121003a017401d8293044e110402686390c7a1e1c2ae855b150e14cc0c48235041a084c17f403b810e003c32784ad0cc619c4006800b0242007402e8575090219dc4bf87b30f7a1ee44f487bf0dd21dfc2158543127a00ec041824709b210341a8838109b60e245ee8b988107144c28784ed08860e24311403b801e002c090801d0276056c1f8838906de083418d823901d600ec07d4011801e193c33186710016048400e805d0b5a3de414980a1091a24f4220804d0c721e242f387c50106023433681d3069a0042046c29307e20e6c0f0820d17c217547844083801e198c23d407380de00740398081804a0d1c02c4073801e002c090801d11060d1c32e80ca80df003c0058121003a019c03780730102238c33e8635096a0732040c2ef01bd01ce4d488e10b920db422f83f1074a172c11481770cfd01be02e82eb003a003c005812100ca019c037848d03ca0b2411e8073010219f433d85ff05b50206164805d091a079403bc083127d01ce03282b7061a192410f8283078501be007800b02420074037807301d203344424073803a26a439c82a080df003c0058121003a01bc074867b110901be33d89a880cf23f419a806680d71c640078703012d019e00e895d00cb032c0128061935218d40bb867c807f00fc0fb40538e4e0aea026c4410c7218f42f388af0ab5010e007805d0c4a00042a48d2304ee108a014c01d001e17bc4da8060801b003c02a802902520032014c00d161a0c0428180c8801b00a40fa80cb003a014c0064029801a03840218065003a00a4065802513460a4c02680390999010e00680e1003a00a40658025001a184c032867100d6007400284610356083c1df806700c608ec148804280cf007405e406580ce032c00681f501c20074012806500d704645394067801a0cbc47e8029008f00740574029868e003600e830100de00741808013001a332403582eb0052017402380bb0bfd011e00e830100260034664804700cd003600689a4808f011c4ae406b91c60f94471867f1c0e0f1a023c2eb010a00a402e819b003a1bdc4d4893f11c6036c2438b7513021c5432b865b1c3e1adc2aa8e851962097c0238725096604c43b9404787e20e6c0234065803a00140d5820f00a3007423080c7082a08ea006c3e51c0e0032027c2e301bd00a600780510052002c436402980520174028801d00ca22142d8800f00d6220c027808f00b217fc0ec80c50bde0d1c0b2813301d901ae028801d00ca2214441808f00b20d1c033c133023a1c92032c3e51c0e029c33f405580160482029c0af125d0146007800b00a2048437b81c280a30074090808f003a032c1a3832f11fa03a4390404f999200ba026c1170526152c00283f102de06ac1058233046a161c02140298362068c00780290369011e106825c8053013c2d3804f009a068c01781cf019600a41a381168053093c028857b008e00a4283405190720f5c2438e1f12fd013602781a3039226a2023c4bf087a1b92011cbc3001303dc23840038006008c00a8003001e002c090801d001200940d183050196011c02688d500a2014c292892e80a701742b580b90b62003c33885ef1c761e6479889e903aa3b7a028c047159224c2026c009001e000c0058121008e20b42478009001e000c0058121002a011c18286051262068c007801d0fea01742d886630016157c2f780a5019e1e643df8da502fd011e2458284802b000c00a80239a8a21da00ac00f0016048400483050c0a00240d18003193a003c0058121060a00742ee812f0c6a04ac00a882d0cfa011c07c848f1262008c2c88d04808f0c3c0334015801e002c0908305003a1774097812b0bde017400a80f91992008c4f784330201008e182801d025e01ac02685dd02560a2c00781e30612164433d867d00ca127a00ac305003a04bc2ee834d00ba157c007828b024e058c47e825319ae1f0c54385e3021619f2004c9711a52000e007800b024201740048663000606c444188770b62096406b8c2d0299000e007800b0242009c01186050012008c0d1800f0016048400e828b0ce200640658003068e057c79885d7009200fc03985d10e95000e02e855f0b620484001801d0516003c33184a10912096474a87b9002a1dfc05280f31d3d008e0078009001625c430382571016011c2448022808f01740078663003a16c42af80a504b1008e49e801d02420a2c013804f044a079c1ff4009801e002c090800909120242004c00f0016008c004897117ce21da004c00f0016008c0908027018211f402880090af20534023897e80a3196c441400988fa003c005800900470484586893c8013003c0058121004e0074029800900462f9c4bf40098006) (ReplayFast.packedGroup 6 0x600e802511c2181c000803d1351000600980e1003a00940c7800d1b56003c02a801d004a004c00684a900ba073c0e38e9513460a4c33180010f6619dc2d684cc80030f6c0078055003a0094009800d095201740e781c71d2a268c149818f101612142b1864f0e3227a41388cc107a21d0c002817900c600042d6819d17021b1200fc01d0cf100661a38013801e0154008800f00ba004c1d6891f125209145868141125600642d8801f0abe38d44f581f2803f2c34412800d0076123c48e4019803a009402c88cd054a017405c8825001e00341d5892b029e16c43bd85310552157c48e84851845004e0168012802b123c00640138032003400e800f00ba00e400a89a900620114009805901720134442856d0336010c00f829b0efe1e7471d84850081007e02e8043003a00e4008801512e601144d48059003200c40268885033615b400782ef0b5a007c23c866f054e1244388877b00fa0aea00fc3f3003e172c76e404d801a0bbc1ad4043807200544d480430031011e17786048087003401d8aae803f0fcc00f4015807200740228015019500ee1778608803f069c00f80690f62083c11c403980320034007805d0072238c4d48031192e011c23c8cdb023e260201cc01900720054065801d0145007e0a981630712012400f820d01fe08e201cc011001a0074007805d0fea23544b98971006e000c3278663004a01642d8819b0ada0a94077828d0a1a01bc24e84a5007202ac0448b7500fe1c6c37f87c3008611bc10481bf018619d201cc00d001e017438887150f7e274c2d48d25083d00660168019107600740c78056803300740c78017003a0062016c1410022007436b4015865e005200ccb0d0429005e045883a802b00741024011801e114c005801d00ba048400c8013004a004407e824b0ebe17fc664802c80230034245800f0016048400e8015002201d421b4011802a007400c802500b200e4008800f0016048441d895d04f202c200ac01d0032009402c803912ba003c229800b0242006400e802500b200e4006805d002200540ac881f0912005c0724039801e002c0908019003a0a8c01d801d03e2007400c802500b200342298011002a003c005812100ba203c471883b007224fc0aa814c8077122c0064019801a122c00e818f0196006441c800f0016048401d803f86d2257201dc011003a063c065800d08a6005400c805d11c2005c3034019801a114c008801500ba20e4007800b024200644708071134615b400e818f01960da447e82a70cde02e458c803b0e262a1c029403b9072003c229800b024201c44d182ed001a01743c38bff12fe02dc1378e98803320e40078453001604840af801d031e032c05c800d0022005458c89a900ba0a9400c89a305260b4c3038a050ac6071c1d2859b069a07f45f1871b0e3e2a1c35b86d919ee14dc33a823f0772017c1204019801a114c0088015003a063c065803900ba15b458c8f97003a003c02e87870f8610ac00c85190e5d00e6244800c803324f4006800f09b6137c03240118022017400c801d004a01640cd8013001a1284035807a80230044694800c80230064007800b0022048200cc45300060032008c00d0942003c331805d003a006458c80cb068e034c4d181d103ae0954470845b1545003600e800d002200e44b9867d0c6a077a01cc011001a00744b8802500b2003c00581210ce200e443b80e91e6100e6006801112e201b40078039003a009402c800b024201740cd832f11fa0d1c01f849b00d500e60068011004f25c4007800b161a0482008c00f001604840088b0d003a003c0058121002205b401c803b009a26a400c80cb012600e400e8011001e002c090816d007601344d4822f0032009c58c806a809b0c8c0718113054100ee00e80110032032c1a3801d00c1009e00e8011001e002c090816d004e04bc4414039803a004400c88fd01960bc40b3801d002200644ae80ca80370d1c4d4401180ba003c006800b02420074008811d007201340128059054600ec027803f0936019c0cd807300d6006a039c00f001a002c01c804d0242007400882a3023a00ec012804f007e126c033805900260174039824b02e61d7a039c01d004a0164037c05d033601aa033c01d0026003c331805d10d2068c60f87d30cee1ee43bf854310e217fc33380a4807f0474033803f0091019e08e80690305013e02680790071013601c800f00160484008811d003a013412b88e1009e0db4033827516322b44035c00f0cc608c402e4067801e00340058121009e004408e801d0936019c13a809e80d3048c1c4404f809a238401c88fd02a2003c0058121003a013a032c6b512fd0136164800f00160484008811d003a01940f2804d078609d41864067822203c4110404d9072003c00581210022047400e88fd00ce013413380690882086465c406991fa089c033c03900ce0542026c8fd00ca003c0058121003a017414982270882013431e878d0ab61c8c381406780ca20e400780390cc619c47bc806700de25fc03580690f66281a037c2ad001e0d842264069807200342ba806700ca01742b6800f0ce23de415683610c9e24a441c800b0242004408e806b0ef61e642878149077610b438e850b08dd019e284883880cb004400e872f1106003c00581210022047400e828b07520bdc065832f0073)) (q (ReplayFast.packedGroup 4 0x25c4006848f03fd0006009800101960014003834711c5001e00e8bb8800b181c00080cb001e015400e8005161a001c005801300ba0d1c018883b010a02fa003c01d000e002e7038635080600741214007801e01540098007068e005a003c00f00aa2c340098347005222142808980800b017430380010196003c0098011101600140cd8563068e26a401080bf085617bc042878d0f0e001c3798a8700b62d02002c607001e015400e88830516006c203800b009600141f78a73034a25441088559112a0142002c00b1072003c02a804b0c0e007400d80110042220c02e8035000a23f41b080b5037a171c5394005803a003c02a8001080e181c0ec8005021201243954005803a0f6c008802108d600ac3bd800509720882002c01d001e015401a828b00ba00143408461159616b45a2402b80ba157c00785ef001a015400e828b13d21efc71a8e99057e0f440de874503f216bc0c480408017181c007801b001a00040ec80c1005225fc01588fd0016114449e402b80260cb40654029890a0032005c3db001a004c0a2805d003a003c02a80110042157c2f788830516202c005846b00561c4438a89e90f7e1bac71a82bf07a21d142d7802909c20d9c054811b0da900ae00980cb010a030400e8aa3031217e444a802a80370004065801b0025) (q (ReplayFast.packedGroup 3 0x1543038003003a011406581e500262574007817d00a90016000800d000e20e424780051279001e007801d00aa0114065803f002500163038001000e26a4006801100423b1c1ed800f001a01740018563003a015402280cb033602e4009846b008216b4002895c800f000400e800f00aa011400c80ca800b0074007805506da1a042e585df04862592001c01d001e015402280cb002600bc06a8003003e0d1c006800f110a299c1eb813d0046377c0044003801e01540178b0d008e00ec40c801510e100060098011001a007402e800112e200dc00188d5004a0164003882d1cf602fc00240078022009a002c0110002) (ReplayFast.packedGroup 1 0x6600740088001123e002c0008929003a009402c8019125500060078055002200040018cc912e1000e0008005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1021,(R u101 Z1901 101),Z2839⟩,⟨⟨Z444,Z3995,Z444,Z444⟩,Z1210,(R u44 Z2227 44),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z682,Z4064,Z682,Z682⟩,Z1436,(R u44 Z2440 44),Z3510⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4145,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,Z1591,Z2683,Z3780⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,Z1077,(R u37 (R u7 Z1973 7) 37),Z2882⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4013,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1232,Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4087,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3578⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,(R (R Z1654 u94 94) u128 128),(R u101 Z2729 101),Z3830⟩⟩,⟨⟨⟨Z293,Z3961,Z293,Z293⟩,(R u7 Z1137 7),Z2054,(R u57 Z2922 57)⟩,⟨⟨Z546,Z4030,Z546,Z546⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2367,Z3359⟩,⟨⟨Z768,Z4113,Z768,Z768⟩,(R u30 Z1516 30),Z2594,Z3642⟩,⟨Z921,Z1750,Z2780,Z3881⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1186,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z594 u108 108),(R Z4047 u60 60),(R Z594 u108 108),(R Z594 u108 108)⟩,(R (R Z1393 u89 89) u123 123),Z2392,Z3436⟩,⟨⟨Z797,Z4129,Z797,Z797⟩,Z1566,Z2650,Z3707⟩,⟨Z968,Z1831,Z2800,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1044 u5 5),(R u37 Z1911 37),Z2850⟩,⟨⟨Z454,Z3999,Z454,Z454⟩,Z1217,(R u44 Z2234 44),Z3226⟩,⟨⟨Z691,Z4069,Z691,Z691⟩,Z1440,(R u44 Z2453 44),Z3519⟩,⟨⟨Z864,Z4149,Z864,Z864⟩,Z1597,Z2688,Z3787⟩⟩,⟨⟨⟨Z160,Z3949,Z160,Z160⟩,Z1106,(R u101 (R u71 Z1999 71) 101),Z2886⟩,⟨⟨Z499,Z4017,Z499,Z499⟩,(R u57 Z1244 57),Z2345,Z3319⟩,⟨⟨(R u71 Z736 71),(R Z4097 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1504 30),(R u121 (R u113 Z2532 113) 121),Z3602⟩,⟨⟨Z894,(R Z4165 u60 60),Z894,Z894⟩,(R (R Z1658 u94 94) u128 128),(R u101 Z2742 101),Z3841⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3965,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1158 71),Z2059,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R u44 Z555 44),Z4034,(R u44 Z555 44),(R u44 Z555 44)⟩,Z1341,Z2371,Z3386⟩,⟨⟨Z775,Z4117,Z775,Z775⟩,(R u30 Z1520 30),(R Z2618 u49 49),Z3653⟩,⟨Z932,(R (R Z1761 u66 66) u97 97),Z2786,Z3886⟩⟩,⟨⟨⟨(R u71 Z364 71),Z3982,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1193,(R (R Z2168 u105 105) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R Z598 u108 108),Z4051,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1424,Z2409,Z3458⟩,⟨⟨Z801,Z4133,Z801,Z801⟩,Z1574,Z2657,Z3742⟩,⟨(R Z992 u28 28),Z1850,Z2807,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3936,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1056,(R u101 Z1936 101),Z2858⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,Z1222,(R u37 Z2278 37),(R Z3234 u64 64)⟩,⟨⟨(R Z701 u94 94),Z4073,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1447,Z2476,Z3563⟩,⟨⟨Z873,Z4153,Z873,Z873⟩,Z1606,Z2693,Z3810⟩⟩,⟨⟨⟨Z185,Z3953,Z185,Z185⟩,Z1121,Z2027,Z2898⟩,⟨⟨Z515,Z4022,Z515,Z515⟩,(R u57 Z1251 57),Z2353,Z3327⟩,⟨⟨(R u71 Z745 71),Z4105,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1508 30),(R (R Z2562 u49 49) u58 58),Z3614⟩,⟨Z901,Z1712,Z2764,Z3868⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3970,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1167 71),(R u57 Z2083 57),(R u57 Z3013 57)⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,(R Z1364 u28 28),Z2375,Z3397⟩,⟨⟨Z780,Z4121,Z780,Z780⟩,Z1557,(R u113 Z2623 113),Z3663⟩,⟨Z947,Z1787,Z2792,Z3898⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3987,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3158⟩,⟨⟨Z635,Z4056,Z635,Z635⟩,Z1428,Z2418,Z3475⟩,⟨⟨Z805,(R Z4137 u60 60),Z805,Z805⟩,Z1582,Z2666,Z3754⟩,⟨(R Z996 u28 28),(R Z1869 u108 108),Z2813,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1067,(R u101 Z1940 101),Z2869⟩,⟨⟨Z485,Z4009,Z485,Z485⟩,Z1226,(R (R Z2325 u105 105) u125 125),Z3257⟩,⟨⟨(R u7 Z710 7),Z4077,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z2485 u128 128),Z3572⟩,⟨⟨Z878,Z4157,Z878,Z878⟩,Z1637,Z2697,Z3826⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3957 u60 60),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1126 u94 94),Z2048,(R Z2909 u128 128)⟩,⟨⟨Z538,Z4026,Z538,Z538⟩,(R u30 Z1293 30),Z2361,Z3339⟩,⟨⟨(R u71 Z751 71),Z4109,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1512 30),(R (R Z2566 u49 49) u58 58),Z3618⟩,⟨(R Z915 u66 66),Z1729,Z2768,Z3876⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3974,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1174 71),Z2126,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z583,Z4043,Z583,Z583⟩,(R Z1388 u89 89),Z2380,Z3410⟩,⟨⟨Z791,Z4125,Z791,Z791⟩,Z1562,Z2630,Z3689⟩,⟨Z958,(R Z1817 u97 97),Z2796,Z3902⟩⟩,⟨⟨⟨(R u1 Z389 1),Z3991,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1202,(R (R Z2221 u108 108) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z652,Z4060,Z652,Z652⟩,Z1432,Z2430,Z3505⟩,⟨⟨Z811,Z4141,Z811,Z811⟩,Z1586,Z2679,Z3763⟩,⟨Z1017,(R u101 Z1891 101),Z2830,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2841⟩,⟨⟨Z450,(R Z3996 u60 60),Z450,Z450⟩,Z1212,(R u44 Z2228 44),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z683,Z4065,Z683,Z683⟩,Z1437,Z2444,Z3512⟩,⟨⟨(R u65 Z849 65),Z4146,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1592,Z2684,Z3783⟩⟩,⟨⟨⟨Z153,Z3945,Z153,Z153⟩,(R u30 Z1091 30),(R u37 (R u7 Z1974 7) 37),(R Z2883 u64 64)⟩,⟨⟨Z493,(R Z4014 u60 60),Z493,Z493⟩,Z1233,Z2342,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z725 7),Z4089,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1501 30),(R u121 (R u113 Z2523 113) 121),Z3579⟩,⟨⟨Z885,(R Z4162 u60 60),Z885,Z885⟩,(R (R Z1655 u94 94) u128 128),(R u113 (R u101 Z2732 101) 113),Z3832⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3962,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u7 Z1139 7),Z2055,(R u57 Z2924 57)⟩,⟨⟨Z548,(R Z4031 u60 60),Z548,Z548⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2368,Z3382⟩,⟨⟨Z770,Z4114,Z770,Z770⟩,(R u30 Z1517 30),Z2612,Z3644⟩,⟨Z922,Z1752,Z2781,Z3882⟩⟩,⟨⟨⟨Z360,Z3979,Z360,Z360⟩,Z1187,(R (R Z2165 u105 105) u108 108),(R u57 Z3106 57)⟩,⟨⟨(R Z595 u108 108),Z4048,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1421,Z2394,Z3437⟩,⟨⟨Z798,Z4130,Z798,Z798⟩,Z1568,Z2651,Z3708⟩,⟨Z969,(R u44 Z1833 44),Z2802,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3933 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1050,(R u101 Z1932 101),Z2853⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,Z1219,(R u44 Z2236 44),Z3231⟩,⟨⟨Z693,Z4070,Z693,Z693⟩,Z1441,(R Z2459 u64 64),Z3545⟩,⟨⟨Z865,(R Z4150 u60 60),Z865,Z865⟩,Z1598,Z2690,Z3789⟩⟩,⟨⟨⟨Z161,Z3950,Z161,Z161⟩,Z1109,(R u101 (R u71 Z2000 71) 101),Z2888⟩,⟨⟨Z503,Z4018,Z503,Z503⟩,(R u57 Z1245 57),Z2346,Z3321⟩,⟨⟨(R u71 Z739 71),Z4099,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1505 30),(R u113 (R Z2537 u97 97) 113),Z3604⟩,⟨⟨Z895,(R Z4166 u60 60),Z895,Z895⟩,(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2745 101) 113),Z3854⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3966,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2061,(R u57 Z3010 57)⟩,⟨⟨(R u44 Z564 44),Z4035,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1359,Z2372,Z3388⟩,⟨⟨Z776,Z4118,Z776,Z776⟩,(R u30 Z1525 30),Z2619,Z3654⟩,⟨Z935,(R (R Z1763 u66 66) u97 97),Z2788,Z3895⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2170,(R u57 Z3116 57)⟩,⟨⟨Z599,Z4053,Z599,Z599⟩,Z1425,Z2411,Z3460⟩,⟨⟨Z802,Z4134,Z802,Z802⟩,Z1577,Z2659,Z3746⟩,⟨Z993,(R Z1865 u108 108),Z2808,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R u101 Z1937 101),Z2859⟩,⟨⟨Z478,Z4005,Z478,Z478⟩,Z1223,(R u101 Z2304 101),(R Z3235 u64 64)⟩,⟨⟨(R Z702 u94 94),Z4074,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1473,(R (R Z2482 u108 108) u128 128),Z3564⟩,⟨⟨Z875,Z4154,Z875,Z875⟩,(R u30 Z1608 30),Z2694,Z3811⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R Z1123 u94 94),Z2028,Z2901⟩,⟨⟨Z525,Z4023,Z525,Z525⟩,(R u57 Z1253 57),Z2356,Z3328⟩,⟨⟨(R u71 Z746 71),Z4106,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1509 30),(R (R Z2563 u49 49) u58 58),Z3615⟩,⟨Z905,Z1724,Z2765,Z3873⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3971,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1169 71),Z2117,(R u57 Z3014 57)⟩,⟨⟨Z575,Z4040,Z575,Z575⟩,(R Z1365 u28 28),Z2376,Z3401⟩,⟨⟨Z787,Z4122,Z787,Z787⟩,Z1558,(R u113 Z2624 113),Z3665⟩,⟨Z948,Z1799,Z2793,Z3899⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3988,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1199,(R (R Z2218 u105 105) u108 108),(R u30 Z3167 30)⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4057,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,Z1429,Z2420,Z3477⟩,⟨⟨Z806,Z4138,Z806,Z806⟩,Z1583,Z2674,Z3756⟩,⟨Z1006,(R u37 Z1875 37),Z2815,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u69 69),(R u101 Z1941 101),Z2875⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4010,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1227,Z2329,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4078,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2486 u108 108) u128 128),Z3574⟩,⟨⟨Z879,Z4158,Z879,Z879⟩,Z1638,Z2700,Z3827⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,(R Z1127 u94 94),Z2049,(R Z2910 u128 128)⟩,⟨⟨(R Z540 u73 73),Z4027,(R Z540 u73 73),(R Z540 u73 73)⟩,(R (R Z1312 u28 28) u58 58),Z2362,Z3351⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,(R u30 Z1513 30),(R Z2567 u58 58),Z3619⟩,⟨(R Z916 u66 66),Z1732,Z2771,Z3877⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3975,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1175 71),(R u44 Z2132 44),(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z586,Z4044,Z586,Z586⟩,(R (R Z1389 u89 89) u123 123),Z2382,Z3424⟩,⟨⟨Z794,(R Z4126 u60 60),Z794,Z794⟩,Z1563,(R Z2645 u123 123),Z3690⟩,⟨Z961,Z1818,Z2797,Z3903⟩⟩,⟨⟨⟨Z410,Z3992,Z410,Z410⟩,Z1203,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z674,Z4061,Z674,Z674⟩,Z1433,Z2432,Z3506⟩,⟨⟨(R Z833 u49 49),Z4142,(R Z833 u49 49),(R Z833 u49 49)⟩,Z1588,Z2680,Z3775⟩,⟨Z1018,(R u101 Z1892 101),Z2834,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3930,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1023,Z1905,Z2843⟩,⟨⟨Z452,Z3997,Z452,Z452⟩,Z1213,(R u44 Z2230 44),Z3211⟩,⟨⟨Z685,Z4067,Z685,Z685⟩,Z1438,(R u44 Z2446 44),Z3514⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4147,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z1594,Z2685,Z3784⟩⟩,⟨⟨⟨Z155,Z3946,Z155,Z155⟩,Z1103,(R u101 (R u71 Z1988 71) 101),(R Z2884 u64 64)⟩,⟨⟨Z494,Z4015,Z494,Z494⟩,(R u57 Z1239 57),Z2343,Z3317⟩,⟨⟨Z728,Z4093,Z728,Z728⟩,(R u30 Z1502 30),(R u121 (R u113 Z2525 113) 121),Z3596⟩,⟨⟨Z891,Z4163,Z891,Z891⟩,(R (R Z1656 u94 94) u128 128),(R u101 Z2736 101),Z3833⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3963,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u7 Z1148 7),Z2056,(R u57 Z2925 57)⟩,⟨⟨Z551,Z4032,Z551,Z551⟩,(R (R Z1338 u89 89) u122 122),Z2369,Z3384⟩,⟨⟨Z771,Z4115,Z771,Z771⟩,(R u30 Z1518 30),(R Z2615 u49 49),Z3645⟩,⟨Z924,Z1755,Z2783,Z3883⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3980,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1189,(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z3110 57)⟩,⟨⟨(R Z596 u108 108),Z4049,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1422,Z2401,Z3439⟩,⟨⟨Z799,Z4131,Z799,Z799⟩,Z1571,Z2653,Z3710⟩,⟨Z970,Z1841,Z2804,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3934 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1051,(R u101 Z1933 101),Z2855⟩,⟨⟨Z456,Z4001,Z456,Z456⟩,Z1220,(R u44 Z2238 44),(R Z3232 u64 64)⟩,⟨⟨Z696,Z4071,Z696,Z696⟩,Z1444,Z2463,Z3546⟩,⟨⟨Z866,Z4151,Z866,Z866⟩,Z1604,Z2691,Z3792⟩⟩,⟨⟨⟨Z163,Z3951,Z163,Z163⟩,Z1112,Z2011,Z2891⟩,⟨⟨Z509,Z4019,Z509,Z509⟩,(R u57 Z1248 57),Z2348,Z3322⟩,⟨⟨(R u71 Z740 71),Z4103,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1506 30),Z2541,Z3610⟩,⟨⟨Z897,Z4167,Z897,Z897⟩,(R u37 (R u1 Z1672 1) 37),Z2753,Z3861⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3968,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨⟨(R Z567 u28 28),Z4036,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1362 u28 28),Z2373,Z3390⟩,⟨⟨Z777,Z4119,Z777,Z777⟩,Z1553,(R Z2620 u49 49),Z3660⟩,⟨Z943,Z1765,Z2790,Z3896⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1195,Z2185,(R u57 Z3117 57)⟩,⟨⟨(R Z623 u5 5),Z4054,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1426,Z2414,Z3467⟩,⟨⟨Z803,Z4135,Z803,Z803⟩,Z1580,Z2660,Z3752⟩,⟨(R Z994 u28 28),(R Z1866 u108 108),Z2810,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3938,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1060,(R u101 Z1938 101),Z2863⟩,⟨⟨Z479,Z4007,Z479,Z479⟩,Z1224,(R u101 Z2311 101),(R Z3236 u64 64)⟩,⟨⟨(R Z703 u94 94),Z4075,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1487,(R Z2483 u108 108),Z3568⟩,⟨⟨Z876,(R Z4155 u60 60),Z876,Z876⟩,(R u30 Z1609 30),Z2695,Z3823⟩⟩,⟨⟨⟨Z187,Z3955,Z187,Z187⟩,(R Z1124 u94 94),Z2031,(R Z2906 u128 128)⟩,⟨⟨Z526,Z4024,Z526,Z526⟩,(R u57 Z1254 57),Z2358,Z3331⟩,⟨⟨(R u71 Z748 71),Z4107,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1510 30),(R Z2564 u49 49),Z3616⟩,⟨Z908,Z1726,Z2766,Z3874⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3972,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1171 71),Z2122,(R u57 Z3015 57)⟩,⟨⟨Z577,Z4041,Z577,Z577⟩,(R Z1366 u28 28),Z2377,Z3405⟩,⟨⟨Z788,Z4123,Z788,Z788⟩,Z1559,Z2626,Z3666⟩,⟨Z952,(R Z1813 u97 97),Z2794,Z3900⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3989,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1200,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u30 Z3168 30)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4058,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,Z1430,Z2424,Z3496⟩,⟨⟨Z808,Z4139,Z808,Z808⟩,Z1584,Z2675,Z3757⟩,⟨Z1015,(R u37 (R Z1888 u5 5) 37),Z2817,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3942,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1962 7) 37),(R Z2880 u64 64)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4011,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1228,Z2332,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4079,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1497 u94 94) u125 125),(R (R Z2487 u108 108) u128 128),Z3575⟩,⟨⟨Z880,(R Z4159 u60 60),Z880,Z880⟩,Z1649,(R u37 Z2703 37),Z3828⟩⟩,⟨⟨⟨Z258,Z3959,Z258,Z258⟩,(R Z1128 u94 94),Z2051,(R Z2911 u128 128)⟩,⟨⟨(R Z541 u73 73),Z4028,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1328,Z2365,Z3352⟩,⟨⟨Z764,(R Z4111 u60 60),Z764,Z764⟩,(R u30 Z1514 30),(R u113 Z2568 113),Z3620⟩,⟨Z917,Z1734,Z2777,Z3879⟩⟩,⟨⟨⟨Z334,Z3976,Z334,Z334⟩,Z1177,(R Z2142 u58 58),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z589,Z4045,Z589,Z589⟩,(R (R Z1390 u89 89) u123 123),Z2385,Z3427⟩,⟨⟨Z795,(R Z4127 u60 60),Z795,Z795⟩,Z1564,Z2647,Z3691⟩,⟨Z964,Z1822,Z2798,Z3904⟩⟩,⟨⟨⟨Z440,Z3993,Z440,Z440⟩,Z1206,(R u44 Z2224 44),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z679,(R Z4062 u60 60),Z679,Z679⟩,Z1434,Z2434,Z3508⟩,⟨⟨(R u65 Z840 65),Z4143,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1589,Z2681,Z3776⟩,⟨Z1019,(R u101 Z1895 101),Z2836,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3931,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1028,(R u37 Z1908 37),Z2847⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,Z1215,(R u44 Z2232 44),Z3225⟩,⟨⟨Z689,Z4068,Z689,Z689⟩,Z1439,Z2450,Z3515⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4148,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z1595,Z2687,Z3786⟩⟩,⟨⟨⟨Z158,Z3948,Z158,Z158⟩,Z1105,(R u101 (R u71 Z1997 71) 101),(R Z2885 u64 64)⟩,⟨⟨Z496,Z4016,Z496,Z496⟩,(R u57 Z1242 57),Z2344,Z3318⟩,⟨⟨(R u71 Z733 71),Z4095,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1503 30),(R u121 (R u113 Z2529 113) 121),Z3599⟩,⟨⟨Z892,Z4164,Z892,Z892⟩,(R Z1657 u128 128),(R u113 (R u101 Z2738 101) 113),Z3835⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3964,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1149 7),Z2057,(R u57 Z2928 57)⟩,⟨⟨(R u44 Z553 44),Z4033,(R u44 Z553 44),(R u44 Z553 44)⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2370,Z3385⟩,⟨⟨Z774,Z4116,Z774,Z774⟩,(R u30 Z1519 30),(R Z2616 u49 49),Z3651⟩,⟨Z926,(R Z1759 u97 97),Z2784,Z3884⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3981,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1191,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨(R Z597 u108 108),Z4050,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1423,Z2404,Z3443⟩,⟨⟨Z800,Z4132,Z800,Z800⟩,Z1572,Z2654,Z3721⟩,⟨(R Z991 u28 28),Z1847,Z2806,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3935,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u101 Z1934 101),Z2856⟩,⟨⟨Z459,Z4002,Z459,Z459⟩,Z1221,(R u44 Z2241 44),(R Z3233 u64 64)⟩,⟨⟨(R Z699 u94 94),Z4072,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1445,Z2465,Z3550⟩,⟨⟨Z868,Z4152,Z868,Z868⟩,Z1605,Z2692,Z3801⟩⟩,⟨⟨⟨Z184,Z3952,Z184,Z184⟩,Z1115,Z2025,Z2892⟩,⟨⟨Z512,Z4020,Z512,Z512⟩,(R u57 Z1250 57),Z2351,Z3324⟩,⟨⟨(R u71 Z742 71),Z4104,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1507 30),Z2560,Z3613⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),Z2754,Z3866⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3969,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1165 71),(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨⟨Z573,Z4038,Z573,Z573⟩,(R Z1363 u28 28),Z2374,Z3395⟩,⟨⟨Z778,Z4120,Z778,Z778⟩,Z1554,(R u113 Z2621 113),Z3661⟩,⟨Z945,Z1773,Z2791,Z3897⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1197,Z2196,(R u57 Z3118 57)⟩,⟨⟨Z628,Z4055,Z628,Z628⟩,Z1427,Z2415,Z3471⟩,⟨⟨Z804,Z4136,Z804,Z804⟩,Z1581,Z2663,Z3753⟩,⟨(R Z995 u28 28),(R Z1868 u108 108),Z2811,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3939,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1064,(R u101 Z1939 101),Z2865⟩,⟨⟨Z482,Z4008,Z482,Z482⟩,Z1225,(R u101 Z2317 101),Z3237⟩,⟨⟨(R Z704 u94 94),(R Z4076 u60 60),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1494 u89 89) u94 94),(R (R Z2484 u108 108) u128 128),Z3570⟩,⟨⟨Z877,Z4156,Z877,Z877⟩,(R (R Z1631 u28 28) u64 64),Z2696,Z3824⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3956,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1125,Z2033,(R Z2907 u128 128)⟩,⟨⟨Z529,Z4025,Z529,Z529⟩,Z1288,Z2359,Z3335⟩,⟨⟨(R u71 Z749 71),Z4108,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1511 30),(R (R Z2565 u49 49) u58 58),Z3617⟩,⟨(R Z914 u66 66),Z1728,Z2767,Z3875⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3973,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1172 71),Z2124,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨Z580,Z4042,Z580,Z580⟩,Z1373,Z2379,Z3408⟩,⟨⟨Z790,Z4124,Z790,Z790⟩,Z1560,Z2627,Z3670⟩,⟨Z954,(R Z1814 u97 97),Z2795,Z3901⟩⟩,⟨⟨⟨Z386,Z3990,Z386,Z386⟩,Z1201,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4059,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,Z1431,Z2427,Z3500⟩,⟨⟨Z809,Z4140,Z809,Z809⟩,Z1585,Z2678,Z3762⟩,⟨Z1016,(R u101 Z1889 101),Z2824,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1076,(R u37 (R u7 Z1971 7) 37),(R Z2881 u64 64)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4012,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1229,Z2335,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4085,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u121 (R u113 Z2516 113) 121),Z3577⟩,⟨⟨Z882,Z4160,Z882,Z882⟩,(R Z1653 u94 94),(R Z2722 u49 49),Z3829⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,(R u7 Z1135 7),Z2052,(R u57 Z2919 57)⟩,⟨⟨(R Z545 u73 73),Z4029,(R Z545 u73 73),(R Z545 u73 73)⟩,(R (R Z1335 u89 89) u94 94),Z2366,Z3353⟩,⟨⟨Z765,Z4112,Z765,Z765⟩,(R u30 Z1515 30),Z2579,Z3632⟩,⟨Z919,Z1749,Z2778,Z3880⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3977 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1182,Z2161,(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z593,Z4046,Z593,Z593⟩,(R (R Z1391 u89 89) u123 123),Z2388,Z3432⟩,⟨⟨Z796,Z4128,Z796,Z796⟩,Z1565,Z2648,Z3696⟩,⟨Z966,Z1825,Z2799,Z3905⟩⟩,⟨⟨⟨Z443,Z3994,Z443,Z443⟩,Z1209,(R u44 Z2225 44),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z680,Z4063,Z680,Z680⟩,Z1435,Z2435,Z3509⟩,⟨⟨(R u65 Z843 65),(R Z4144 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1590,Z2682,Z3778⟩,⟨Z1020,(R u101 Z1896 101),Z2837,Z3926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
