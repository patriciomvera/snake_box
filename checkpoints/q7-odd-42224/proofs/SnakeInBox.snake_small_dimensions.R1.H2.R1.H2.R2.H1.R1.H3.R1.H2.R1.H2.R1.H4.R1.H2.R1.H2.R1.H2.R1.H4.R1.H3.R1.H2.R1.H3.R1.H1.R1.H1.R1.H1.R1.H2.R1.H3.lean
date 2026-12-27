import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2462620 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117661971955796) (lf 286739) (lf 286739)) (lf 4501284810151336230954) (lf 8389369941) (lf 68727664902236)) (node (lf 5570224147) (lf 117111747322053) (lf 1876069) (lf 3162383)) (node (lf 2214846489) (lf 14832771277) (lf 68726792478765) (lf 11543085063)) (node (lf 59926672416781) (lf 972894631594852500) (lf 132507192107241) (lf 12482895930))) (node (node (node (lf 22541666230281) (lf 126458870415456) (lf 22541666230281) (lf 22541666230281)) (lf 8389107771) (lf 53332690034719) (lf 1153060608667254972)) (node (lf 18143619768341) (lf 117661570236615) (lf 531485236082262086) (lf 3195179)) (node (lf 10805821584) (lf 1695943) (lf 132507057873069) (lf 524312)) (node (lf 7449468967) (lf 122609976533143) (lf 1007715) (lf 14362001472))) (node (node (node (lf 647199) (lf 139654083887216) (lf 647199) (lf 647199)) (lf 69823216705583) (lf 8265145767599913156766) (lf 140204578693311)) (node (lf 6241345549) (lf 8560262142083443769540) (lf 9076870067985174806694) (lf 3342663)) (node (lf 1876133) (lf 114912724066449) (lf 69826572574827) (lf 524328)) (node (lf 62125695688745) (lf 6376104027) (lf 8121147479) (lf 983107))) (node (node (lf 3288604689) (lf 35738289143856) (lf 9445746397716005191840) (lf 141304157569248)) (node (lf 2080595991) (lf 1925327) (lf 7181459499) (lf 3195235)) (node (lf 1400875) (lf 14698586323) (lf 140203773485287) (lf 11543273516)) (node (lf 97318457409680) (lf 9224371956933029675162) (lf 8523833435) (lf 14362001487)))) (node (node (node (node (lf 1351817) (lf 131955623329876) (lf 1351817) (lf 1351817)) (lf 105016045559979) (lf 139103053766869) (lf 68726725247036)) (node (lf 46730922074131) (lf 14295834821) (lf 59380406698052) (lf 3293455)) (node (lf 53328528793625) (lf 15906480325) (lf 68727060930637) (lf 14227767303)) (node (lf 3984766960640735870988) (lf 52232641470487) (lf 141303419347177) (lf 123157785346106))) (node (node (node (lf 9740061028098951421958) (lf 139653010145376) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 8389107757) (lf 69825364451415) (lf 69826975096895)) (node (lf 17593863946248) (lf 44535120453701) (lf 131407277777123) (lf 3309873)) (node (lf 3422855203) (lf 53331750395977) (lf 139104396091621) (lf 1695768)) (node (lf 16040468655) (lf 9076770979996205891734) (lf 679987) (lf 16107044928))) (node (node (lf 1433745) (lf 12819325103) (lf 53332689952801) (lf 9445881521099733975230)) (node (lf 6241624097) (lf 8560262142083443769480) (lf 132506789388489) (lf 3260747)) (node (lf 56628003282983) (lf 132506252353737) (lf 69826572574767) (lf 1695784)) (node (lf 62125695672361) (lf 6376087579) (lf 17114783975) (lf 13893173320))) (node (node (lf 11879456909) (lf 565315) (lf 1859683) (lf 3227907)) (node (lf 6375858207) (lf 5436448837) (lf 16846266603) (lf 3342701)) (node (lf 58827831861283) (lf 46734814781461) (lf 9372026984762365821102) (lf 116559775957036)) (node (lf 1378133375235407890) (lf 6510321755) (lf 17114833147) (lf 15301640271)))) (node (node (node (node (lf 1613973) (lf 123159664394326) (lf 1613973) (lf 1613973)) (lf 1126003273486385306) (lf 139103053717709) (lf 141304224653533)) (node (lf 1237015) (lf 15369609413) (lf 130307497681093) (lf 3277079)) (node (lf 6509830169) (lf 15906480269) (lf 68726792429613) (lf 15435874311)) (node (lf 8707655931444491223180) (lf 531476438915366934) (lf 9445818464107210014896) (lf 12483231802))) (node (node (node (lf 13422952585) (lf 138553766936676) (lf 13422952585) (lf 13422952585)) (lf 16980091053) (lf 105785658228184424664121374) (lf 572024230804963390)) (node (lf 3959644179) (lf 40136872591368) (lf 131407143526567) (lf 3350935)) (node (lf 1351717) (lf 53331750363153) (lf 139104396091565) (lf 15301640216)) (node (lf 12819226791) (lf 119311441764553) (lf 2023635) (lf 13422362691))) (node (node (lf 1695919) (lf 140200551866527) (lf 53332488618016) (lf 141304359002353)) (node (lf 414364153214615572) (lf 745551) (lf 131957033566408) (lf 3211601)) (node (lf 15436464295) (lf 8855378520966094717072) (lf 110620845065368920025317422) (lf 15301640232)) (node (lf 35737416572945) (lf 14832853203) (lf 2023655) (lf 125357748158536))) (node (node (lf 11879587985) (lf 1613893) (lf 7181492323) (lf 3350935)) (node (lf 14966595743) (lf 6241755205) (lf 15772442795) (lf 3285391)) (node (lf 102266259734699) (lf 46734747664404) (lf 62129856946225) (lf 126455380754476)) (node (lf 1564839) (lf 53332555767885) (lf 17114816747) (lf 16107044943)))) (node (node (node (node (lf 188423) (lf 14362280022) (lf 188423) (lf 188423)) (lf 4362575931) (lf 1135030266232471756) (lf 1153060609606910172)) (node (lf 10256524826167014998022) (lf 98530627489893313900199942) (lf 1062975421309026468) (lf 3211559)) (node (lf 35736342700049) (lf 647239) (lf 110016824881924623630434348) (lf 17046683655)) (node (lf 4228259887) (lf 119311441748119) (lf 9445818463007429755056) (lf 13422362688))) (node (node (node (lf 11611021453) (lf 138553901154406) (lf 11611021453) (lf 11611021453)) (lf 35738356244511) (lf 140202833862871) (lf 141304358985951)) (node (lf 12483543195) (lf 119310502125765) (lf 9076870068535266394278) (lf 3342661)) (node (lf 55528357437477) (lf 101553901283135817486237712) (lf 130307497500845) (lf 16912449560)) (node (lf 26941189365801) (lf 119311374647496) (lf 137455464104146) (lf 15033172035))) (node (node (lf 5435957261) (lf 35738356260913) (lf 123710025179345) (lf 1157564759124345056)) (node (lf 1302559) (lf 1695949) (lf 7315742763) (lf 3244383)) (node (lf 216195324652584968) (lf 5704933395) (lf 140203907735787) (lf 16912449576)) (node (lf 91882494582086001678942224) (lf 16846151899) (lf 8389615723) (lf 138551887888456))) (node (node (lf 3422724115) (lf 55531042086981) (lf 15504023779) (lf 3326217)) (node (lf 12819095703) (lf 6241755149) (lf 68727060930667) (lf 3187075)) (node (lf 33538393350181) (lf 121510599237781) (lf 62129789829168) (lf 139649520484396)) (node (lf 12819161239) (lf 6510321741) (lf 16846119099) (lf 16912449615))))) (node (node (node (node (node (lf 548899) (lf 123159530176596) (lf 548899) (lf 548899)) (lf 4501284810151336230938) (lf 8389369933) (lf 68727664902204)) (node (lf 3025491222364862709779) (lf 125907840344261) (lf 59930162520133) (lf 3211535)) (node (lf 4362346527) (lf 15906513101) (lf 68727060930661) (lf 12482723847)) (node (lf 59927477723173) (lf 990909030104334484) (lf 141303419363565) (lf 13893058618))) (node (node (node (lf 40133852274697) (lf 131956428636256) (lf 40133852274697) (lf 40133852274697)) (lf 4362575917) (lf 69825498701911) (lf 2089087)) (node (lf 18143619768329) (lf 126457663258823) (lf 531485236082262054) (lf 3309867)) (node (lf 15033704606) (lf 1827023) (lf 139104127639781) (lf 548888)) (node (lf 7449600047) (lf 9076798002144061571270) (lf 1007699) (lf 15033172032))) (node (node (node (lf 647215) (lf 16912449656) (lf 647215) (lf 647215)) (lf 69823216705567) (lf 9371954918371161129118) (lf 140203773386943)) (node (lf 2214764557) (lf 7969930299079227113608) (lf 132506789404901) (lf 3162443)) (node (lf 1368103) (lf 132506252353741) (lf 62129856929839) (lf 548904)) (node (lf 62126769446959) (lf 6241869907) (lf 8523800679) (lf 16912449603))) (node (node (lf 5436088337) (lf 35738289143840) (lf 9445746397716005126304) (lf 3162371)) (node (lf 4228112411) (lf 1925339) (lf 4501501009324950700074) (lf 3228003)) (node (lf 32438747504683) (lf 14698602707) (lf 140203773485231) (lf 109962706092076)) (node (lf 131953275027600) (lf 1810525) (lf 8523833403) (lf 14362992726)))) (node (node (node (node (lf 1220749) (lf 14228062292) (lf 1220749) (lf 1220749)) (lf 855787295844155546) (lf 123709890928845) (lf 141304224768189)) (node (lf 5704425491) (lf 15369576645) (lf 59380406698020) (lf 3326223)) (node (lf 53330676293663) (lf 13758931085) (lf 68727060930605) (lf 14362001415)) (node (lf 3984766962290204639244) (lf 47834326425623) (lf 141303419347153) (lf 125356808634426))) (node (node (node (lf 9740205143287027277830) (lf 126459138850916) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12685107373) (lf 52232909938719) (lf 69826438225983)) (node (lf 17593863929864) (lf 40136939708425) (lf 128108608643239) (lf 3195187)) (node (lf 6644080675) (lf 62127843418185) (lf 132507057823949) (lf 14227767320)) (node (lf 11745452199) (lf 9076798002144061472918) (lf 549504032302579762) (lf 983104))) (node (node (lf 1695889) (lf 12819325087) (lf 53332622934096) (lf 9445881521099197104318)) (node (lf 6241624085) (lf 8560262142083443753096) (lf 131957033582820) (lf 3293515)) (node (lf 10846892702916925472774) (lf 123709085524113) (lf 69826438324327) (lf 14227767336)) (node (lf 35737416605713) (lf 6107586587) (lf 17114783959) (lf 116561655005256))) (node (node (lf 14026940557) (lf 581699) (lf 6913040483) (lf 3252619)) (node (lf 10805829787) (lf 6241787981) (lf 15906726059) (lf 3162479)) (node (lf 10994736874783114616866) (lf 51132995510293) (lf 9372022478413690945710) (lf 117659287601196)) (node (lf 1548453) (lf 68725718605909) (lf 16980599019) (lf 15302516836)))) (node (node (node (node (lf 1613989) (lf 125358687682646) (lf 1613989) (lf 1613989)) (lf 1126004372998013082) (lf 1008927827197329612) (lf 141304224653501)) (node (lf 17044108140563) (lf 15369674949) (lf 1062977070778040516) (lf 3326231)) (node (lf 4362346513) (lf 8707854109071898083468) (lf 59930162339885) (lf 16107044871)) (node (lf 8707709974640019669132) (lf 531472590289027094) (lf 8892402629997261095088) (lf 138550948364346))) (node (node (node (lf 3020038157) (lf 139653278580836) (lf 3020038157) (lf 3020038157)) (lf 138551150198956) (lf 105785658223678075989245982) (lf 572024230268092478)) (node (lf 6107389979) (lf 43985364631560) (lf 127008828350631) (lf 3178821)) (node (lf 24741763391523) (lf 62127843385361) (lf 132507057627309) (lf 15435874328)) (node (lf 16040452263) (lf 123709622509769) (lf 2056419) (lf 1695811))) (node (node (lf 113261375897744) (lf 17114325167) (lf 123710025212121) (lf 141304359002337)) (node (lf 414364153214615564) (lf 876623) (lf 1925227) (lf 3244369)) (node (lf 26940786663433) (lf 1728595) (lf 110621361578709332567638062) (lf 15435874344)) (node (lf 62126769446953) (lf 16846135515) (lf 2023639) (lf 126457259802696))) (node (node (lf 14027071633) (lf 46734412161093) (lf 6913024035) (lf 3178761)) (node (lf 10671579287) (lf 7315497029) (lf 9224444023324234498218) (lf 3309935)) (node (lf 128654538801323) (lf 414377900465750036) (lf 62129856716849) (lf 131952938975276)) (node (lf 1564823) (lf 68725987057749) (lf 17114816731) (lf 16107823216)))) (node (node (node (node (lf 319495) (lf 138552827412566) (lf 319495) (lf 319495)) (lf 68723839311931) (lf 1826911) (lf 1153060609606910140)) (node (lf 10256777031044682629126) (lf 98531217785703672605851654) (lf 1062977070777794724) (lf 3227943)) (node (lf 53328528744465) (lf 778319) (lf 110016824868412175078228012) (lf 327704)) (node (lf 7449485359) (lf 122610110881943) (lf 1007735) (lf 647232))) (node (node (node (lf 253969) (lf 139653412798566) (lf 253969) (lf 253969)) (lf 69823350956091) (lf 140202833862815) (lf 141304358887615)) (node (lf 14631026843) (lf 128107668906183) (lf 8781695141208057757862) (lf 3211591)) (node (lf 1417381) (lf 101553901350691461298487312) (lf 139104127393965) (lf 17046683672)) (node (lf 35737416622125) (lf 123159866687688) (lf 2023543) (lf 15301640259))) (node (node (lf 2214731785) (lf 35738356260897) (lf 141302345490641) (lf 141304291885296)) (node (lf 2214846487) (lf 1794253) (lf 7449960547) (lf 3277151)) (node (lf 22542538801160) (lf 6107619411) (lf 140203907735783) (lf 17046683688)) (node (lf 91882494649641645491191824) (lf 14967070875) (lf 8389615707) (lf 139651399532616))) (node (node (lf 5570207763) (lf 11953868503918762827842) (lf 15772459235) (lf 3178765)) (node (lf 14966579351) (lf 7315496973) (lf 62129722712109) (lf 3219847)) (node (lf 26941055082509) (lf 119311307415701) (lf 508967238280806448) (lf 12482773050)) (node (lf 135252682260630) (lf 8389402717) (lf 2072701) (lf 16913129596))))) (node (node (node (node (node (lf 1161964990027153414) (lf 125358553464916) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 4501275802401721630746) (lf 123709890978005) (lf 68727664771132)) (node (lf 1220629) (lf 13758963909) (lf 55531981545509) (lf 3244303)) (node (lf 6509830175) (lf 14027432077) (lf 62129722662989) (lf 524295)) (node (lf 2213825486369090469900) (lf 990910679573102740) (lf 132507192107217) (lf 116560715481146))) (node (node (node (lf 40134926016521) (lf 15033368672) (lf 40134926016521) (lf 40134926016521)) (lf 68723839311917) (lf 53332690001951) (lf 69827243663455)) (node (lf 17593863946260) (lf 126458200178887) (lf 531481387455791142) (lf 3178801)) (node (lf 15033704592) (lf 1958095) (lf 130307900350637) (lf 13422362648)) (node (lf 11879702699) (lf 8191327264458147414166) (lf 811091) (lf 15301640256))) (node (node (node (lf 9961593105864873607174) (lf 17046683768) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11732417495893935505438) (lf 9371950412022486253726) (lf 9445881521099734106334)) (node (lf 4093911061) (lf 8560226109437932765320) (lf 128108608659657) (lf 3195211)) (node (lf 25841275035683) (lf 123709085556881) (lf 69826572574823) (lf 13422362664)) (node (lf 35737416605737) (lf 8255152219) (lf 8523800663) (lf 17046683715))) (node (node (lf 5436219409) (lf 35738289045536) (lf 9445746397715736690848) (lf 3187075)) (node (lf 4228112407) (lf 128657491869900) (lf 16040960235) (lf 3178861)) (node (lf 32438613270563) (lf 119861130461395) (lf 140203773452463) (lf 11543371820)) (node (lf 3959840803) (lf 53332555817045) (lf 8255266875) (lf 15033172047)))) (node (node (node (node (lf 1613965) (lf 138552693194836) (lf 1613965) (lf 1613965)) (lf 1126004373065261226) (lf 139103322218709) (lf 139105067180221)) (node (lf 5704458261) (lf 125908377247941) (lf 55531914428452) (lf 3211543)) (node (lf 2214797329) (lf 15906611405) (lf 62129722466349) (lf 15033171975)) (node (lf 130303739125925) (lf 52232641372183) (lf 141303419314353) (lf 126456320278586))) (node (node (node (lf 9740205152083120300038) (lf 131956697071716) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 16980091067) (lf 69825364418591) (lf 572024230805094494)) (node (lf 1269787) (lf 44535120437257) (lf 131407277777063) (lf 3227955)) (node (lf 3422871587) (lf 62128917192781) (lf 132507057823917) (lf 14362001432)) (node (lf 12819226795) (lf 9076798001593970114710) (lf 2056439) (lf 16912449600))) (node (node (lf 1433759) (lf 17114325179) (lf 53332622934048) (lf 9445881518900173848766)) (node (lf 270233571573268492) (lf 647245) (lf 128108541542600) (lf 3342667)) (node (lf 10847144907794593103878) (lf 132506252353681) (lf 69826438324271) (lf 14362001448)) (node (lf 62126769446957) (lf 4501428942933745877018) (lf 2089207) (lf 117661166649416))) (node (node (lf 10805715081) (lf 680003) (lf 7181475939) (lf 3285391)) (node (lf 10805829783) (lf 7315529805) (lf 16040943843) (lf 3211631)) (node (lf 102816082665643) (lf 50583239802948) (lf 1974385) (lf 123156845821996)) (node (lf 1351829) (lf 6241869909) (lf 16980599003) (lf 15435874383)))) (node (node (node (node (lf 882795696851353736) (lf 126458199326806) (lf 882795696851353736) (lf 882795696851353736)) (lf 1548349) (lf 1135030266232520916) (lf 141304224522429)) (node (lf 47830433718291) (lf 1630279) (lf 1062977070778040484) (lf 3195163)) (node (lf 6509830161) (lf 1695823) (lf 68726792233005) (lf 983047)) (node (lf 8707709976289488437388) (lf 531476438915268630) (lf 9445818464107209818288) (lf 139650460008506))) (node (node (node (lf 5167751181) (lf 131956831289446) (lf 5167751181) (lf 5167751181)) (lf 1564735) (lf 123710025195735) (lf 572022031244836926)) (node (lf 10404369013426501148690) (lf 43985364615176) (lf 131407143297191) (lf 3195205)) (node (lf 55528088969251) (lf 62128917192721) (lf 139104127590605) (lf 16107044888)) (node (lf 16040583343) (lf 123709622493385) (lf 2056403) (lf 14227767363))) (node (node (lf 1187857) (lf 17114325151) (lf 123710025212113) (lf 141304358904033)) (node (lf 414364152811913228) (lf 876635) (lf 7449976939) (lf 3342673)) (node (lf 26940786647049) (lf 5839167571) (lf 110621361574202983892762670) (lf 16107044904)) (node (lf 62125695639569) (lf 14832853147) (lf 2056315) (lf 131954818023496))) (node (node (lf 14027202705) (lf 55530505183301) (lf 7181459491) (lf 3211529)) (node (lf 12819095707) (lf 5167947789) (lf 1941613) (lf 3342703)) (node (lf 128655344124075) (lf 50583239688212) (lf 62129722499121) (lf 11543707692)) (node (lf 2023615) (lf 6510321749) (lf 17114816699) (lf 983119)))) (node (node (node (node (lf 581639) (lf 139652339056726) (lf 581639) (lf 581639)) (lf 4094124077) (lf 53332690034775) (lf 1153060609606779068)) (node (lf 14429708439) (lf 98531217821735768159698950) (lf 1892455) (lf 3309863)) (node (lf 53330676293657) (lf 909391) (lf 132507057873125) (lf 11543085080)) (node (lf 7449468971) (lf 119311441649815) (lf 974947) (lf 1695808))) (node (node (node (lf 385041) (lf 16107110512) (lf 385041) (lf 385041)) (lf 69823350956079) (lf 140202699612375) (lf 141304358756543)) (node (lf 2214813717) (lf 119311039013061) (lf 9076843046387410583718) (lf 3227975)) (node (lf 15369347237) (lf 123709085556937) (lf 1957999) (lf 11543085096)) (node (lf 62125695688749) (lf 123159866671304) (lf 8523817079) (lf 15435874371))) (node (node (lf 3288473609) (lf 35738356162593) (lf 141302345474265) (lf 141304291885280)) (node (lf 4228128799) (lf 1925325) (lf 8255299691) (lf 3318163)) (node (lf 26391030841352) (lf 5839151123) (lf 132507192058031) (lf 102266124582956)) (node (lf 132503030849709) (lf 14698569883) (lf 8389615675) (lf 14227767375))) (node (node (lf 1812127763) (lf 11953940561512800755778) (lf 15772475619) (lf 3195149)) (node (lf 14966841503) (lf 3984911095072614285324) (lf 68726792478821) (lf 196615)) (node (lf 59926672416805) (lf 990910679573217476) (lf 62129789599792) (lf 12482797626)) (node (lf 1531963) (lf 68725718556749) (lf 68727732019293) (lf 17046683727))))) (node (node (node (node (node (lf 1220745) (lf 126458065109076) (lf 1220745) (lf 1220745)) (lf 4501284809600976371738) (lf 139103322218715) (lf 563017030879117372)) (node (lf 1677893651) (lf 125908377215173) (lf 59930162274341) (lf 3260687)) (node (lf 35736342749209) (lf 14832738501) (lf 62129722662957) (lf 1695751)) (node (lf 3984766962290204688420) (lf 1761367) (lf 132507192074449) (lf 117660227125306))) (node (node (node (lf 40134926082057) (lf 138553498501216) (lf 40134926082057) (lf 40134926082057)) (lf 8389140541) (lf 69825498701855) (lf 69827243663423)) (node (lf 13745371906056) (lf 1646665) (lf 531485236082032678) (lf 3211569)) (node (lf 2617548835) (lf 1712209) (lf 139104127639725) (lf 647192)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 811059) (lf 15435874368))) (node (node (node (lf 1302673) (lf 139654889193596) (lf 1302673) (lf 1302673)) (lf 11732696719070832476190) (lf 1843297) (lf 9445881521099734106302)) (node (lf 6241394701) (lf 8560262138234951729288) (lf 132506789404873) (lf 3244363)) (node (lf 56627600613411) (lf 132505178579089) (lf 62129856897071) (lf 647208)) (node (lf 26941055115281) (lf 6241869851) (lf 7986798679) (lf 13422420040))) (node (node (lf 10805715085) (lf 35738154827808) (lf 9445746396616225063072) (lf 3195139)) (node (lf 6375596055) (lf 1679437) (lf 15906726115) (lf 3309933)) (node (lf 58827831877675) (lf 1744981) (lf 8855513644349823500462) (lf 13892943916)) (node (lf 3959840787) (lf 68725987057755) (lf 8255135803) (lf 15034081376)))) (node (node (node (node (lf 1351829) (lf 139652204838996) (lf 1351829) (lf 1351829)) (lf 1126004373065261210) (lf 139103322218701) (lf 139105067049149)) (node (lf 1745045) (lf 14295867589) (lf 59380406452260) (lf 3227927)) (node (lf 4362346521) (lf 14832738445) (lf 68726792429645) (lf 15301640199)) (node (lf 8707709976289488486564) (lf 531476438915366982) (lf 9445818464107210014928) (lf 131953878499386))) (node (node (node (lf 13490069641) (lf 15301804132) (lf 13490069641) (lf 13490069641)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 572024230805094462)) (node (lf 3959676955) (lf 43985364631620) (lf 131407143526599) (lf 3277119)) (node (lf 3615787041520735256611) (lf 62128917192777) (lf 139104396091597) (lf 15033171992)) (node (lf 16040452267) (lf 123709622509781) (lf 2023651) (lf 17046683712))) (node (node (lf 1695903) (lf 140200551866543) (lf 53332622835744) (lf 9408965512754617893054)) (node (lf 414348759649124364) (lf 745549) (lf 131957033582792) (lf 3178833)) (node (lf 15503581351) (lf 8265082710607389065360) (lf 69826438291503) (lf 15033172008)) (node (lf 62125695672337) (lf 14967087323) (lf 16577781975) (lf 123158724870216))) (node (node (lf 11879456905) (lf 811075) (lf 6778806307) (lf 3326211)) (node (lf 12819112095) (lf 5436448781) (lf 16040943787) (lf 3244399)) (node (lf 129205167038635) (lf 50583239802900) (lf 62129856946257) (lf 125355869110316)) (node (lf 12617810068) (lf 8389369947) (lf 16980598971) (lf 15436734566)))) (node (node (node (node (lf 73735) (lf 131955757547606) (lf 73735) (lf 73735)) (lf 35738222026797) (lf 1135028616763703500) (lf 139104127525053)) (node (lf 47830836387863) (lf 56630687899719) (lf 1044961022799544484) (lf 3277083)) (node (lf 6510092321) (lf 663631) (lf 110016382146554406048989228) (lf 16912449543)) (node (lf 3288719399) (lf 122610110882003) (lf 9445818464106941382832) (lf 548928))) (node (node (node (lf 1207006484530069517) (lf 15436021862) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 35738356244527) (lf 140202833862875) (lf 141304358985967)) (node (lf 120409073901723) (lf 114912455614661) (lf 9076870068535266394310) (lf 3227973)) (node (lf 55528357404707) (lf 101553310987325458780586000) (lf 139104127590573) (lf 983064)) (node (lf 1450033) (lf 123159866687700) (lf 1859795) (lf 14362001475))) (node (node (lf 1140957193) (lf 1144019321196232862) (lf 141302345490653) (lf 141304224686305)) (node (lf 414364153214566412) (lf 12175328519692063703106) (lf 7315742819) (lf 3211615)) (node (lf 26391030841380) (lf 6107603027) (lf 132507192090855) (lf 983080)) (node (lf 62126769446929) (lf 14967070931) (lf 8523849851) (lf 13422755912))) (node (node (lf 1543675923) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3227913)) (node (lf 14966579355) (lf 7315628109) (lf 62129722712165) (lf 3252619)) (node (lf 1417261) (lf 121510599237843) (lf 62129789829200) (lf 138550008840236)) (node (lf 1368215) (lf 68725987057741) (lf 16846250171) (lf 1695864)))) (node (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 68723570860077) (lf 69825498701915) (lf 1139548160517701820)) (node (lf 14362591383) (lf 127008023060679) (lf 61029808365639) (lf 3326247)) (node (lf 53330676293649) (lf 1712335) (lf 139104396091627) (lf 12482723864)) (node (lf 4228243495) (lf 118211661586583) (lf 974931) (lf 14227767360))) (node (node (node (lf 647185) (lf 138554572243056) (lf 647185) (lf 647185)) (lf 69823350956063) (lf 140202699579551) (lf 140204578824415)) (node (lf 6241345557) (lf 128107668906181) (lf 9076870068535266164902) (lf 3260743)) (node (lf 15369347237) (lf 132505178579145) (lf 62129856929895) (lf 12482723880)) (node (lf 35737416622121) (lf 1794139) (lf 8121147495) (lf 16107044931))) (node (node (lf 5435957257) (lf 292768064666468384) (lf 9445746397716005191888) (lf 141304291786976)) (node (lf 6375612447) (lf 1794255) (lf 7449960491) (lf 3342687)) (node (lf 26391030824968) (lf 14430150867) (lf 140203907735727) (lf 11543248940)) (node (lf 132503030833297) (lf 16846119067) (lf 8523833451) (lf 14228774996))) (node (node (lf 3422740499) (lf 11953940565911115702338) (lf 128658297356515) (lf 3326221)) (node (lf 1318945) (lf 14027432133) (lf 59930565189677) (lf 327687)) (node (lf 59927477755949) (lf 990910679573217428) (lf 62129655382064) (lf 109963645616186)) (node (lf 67624193466427) (lf 6241820749) (lf 68726792364093) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2462620 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b1616b85510d8a1bec37649d187a60f3c32449cf8bee27360b7820c9397156432349c98bae1802180c301061a16524e3c52d093527162fb84eb0419270e05d820e938310b42148894937f0da41b649918a8a1e321d5c5610c8d0e961d285b107551bc62e7829f07551abe35780448d0f1bc434348ff8ab623fc4c849bd87a60f5410749bb8f121e542118786937314cc2ca49b7898e156c2cb49b5803e0b22468c5cb08720ecc468864893670d541b643698b4a0da424649b187a20f3c1d1487b8a7a21ea42fc5b50c891936129885e8c9719342d6864a935f18144d6c5a306d926ae1aa839293530cbc2bf44198992124a20ac41905b610524d3c5d70c09269623c89909347024420d83a6934311e423d856a933f174c2dc499d89de05ca4cdc35b083a0e3a4ccc5d70c61198e37c86630009265e2d2838e8d6f1bdc35b4995898a12da33bc6f70ced264e1268646932317242ad84b6931f0e0c1c2835f077526362ee898b87f61812366c6cd05ad262611581ee930f05cc1094985842a260e27a861e930305440fd497f86be0ec41bf497d926221024bdc21b10ad25e609c88fa92ef25743bc497588e211cc42c49738b460dba4b8c2770fb5253613b894c92df09c427a849892db106c1d6496b828e12924b4c29709491a96352804492a704442284931839a099a341c683008923262f4833d011e203a307c5e90ffe17ac19e880f10c216d43078916915307344b1460f8bd2183c19e880f0ffe232418488a9042a08c43d7877912ba1d6a497c29710bb11ac250460f8bd21cec306c10f0f5d0cf62f4875b0f5e254c3ed87ff119217bc3ca85ed12d6217410a860d0c1e08c43bc81c512c620a419e87af042a1d6c3bc81c512c620a4498892f108124c63bc875b0f5e1ffc4b484c9106604e4498496b8c162172498c9310e7525a62c7859903520784023807110ce119c1d9844490bb17a43ad87af0bde1e5410c89530ffe232417387190ffa24bc420852f10ba20a41fa811712c607440df826308a208e44b3c33912cb011436786f90d0124be10c81d3125d258e08b826690bb195c42e430386060c04310496186aa0dba4a9c5e90f5e17a44a9875a92bf04f40f7430b861612624a9c5e90e76009c4a9810f015525760e2826692b7130c24a4959811a24fa4abc02702bd2556197845092a717a4046873a92a308644a746c78d8e0b5a4a7c10f04c525362358488929709dc24749498286055a4a3c11d0149251624685a506e1250e0e98266928309dc1ba493f822224ea49ec27106e924ee01380aa92730a140058312926f0734364c21704c119b616b866d0d910a062da828107620df249ac1ab02e924ce01380a69263043c10a8267042a1f1438c87fd038a07440df8779046208ac42387950bba098c49186050472143c27e83ef112924be133810f0e7524b614584969257181c494c5a10915249e19782b290bb188430d85eb10b9249623c85cf053e131425e492389161684301492181e602ea48ac4091229247e1ea80ba848f011412386af8d0e1bc4357491d8a06180a48dc0f100e2014a48cc28d06f9245e0478382922b0d841c1491388f20a1c262849692231734324490f8a5e163a486c5591217147c2c749098aae11f425b4907886a0d8c1d1490581fe098a481c36106f9240628e847b092523fe2d98646917b17a445e48fd8a3e1b0e29782e48ccb199436182d691f711ac24548f98df6199a47bc1d711eb0cd42bf48f3841e0f6c32748c78bae180a2b4c4e50ad206d40d7820c824b188430e851f0a5e231a091c123008e0492478c0f707b6110a477c355072118d6158805f055d18ce31a859b0c6523b64048657100523ae32b88aa91d30d4c1d348db82da236a473c287092523962a2857691c716cc30f48e1853e0eb246fc6c505ad2376115820e91b7092410648d9842e1e4a128c827044a1db2127c24f04a2014a46bc7a50a521ea246ac65311a710e42e5864891a316d41d348cf8bde17d442348cd884618c2465c5b706fd23262f588c78bda0b92462c4790925230e09e85370929230618483070c3122fe2f48618917b156c32348bb8ba60e9a35fc6f10d7d22e614f85cf075122de2eb85110c0522d62ee8604916712d432748b18b5a083a457c46b091922b62e68646915714c430d48a98c3618842f58860914f0d541b848a58b960e9a451c3f506e91a5637d8694914314dc30d46a18df61a8244fc5b706f9227632987a291371ce4329872e9133172c32248778a4621da44bc0f70175225602282d70d061bec36248938bd2186a448c35f0751223e1498382911b0fd408b844c89e313c423f488b8bde16e2444c2930931221e2a28578910b0474441c423089922060e2887f821e099a43ec08f03dd21ee20d862c90f30d7c1d348778a6a0b9243ac3610b7121ce1af83a290e313d4301486f88021812339c045005a1a0437c86728d171b04338c0450ce21a2a436c3fb089921ae296813d092921a608e826290cf0d34231486588fe16e2335c005008a199c37d86828cd30014335866890c70d8c1d6486188121044172485f84aa014a42ec407081e0b9242dc08503dd216600282d70cd21bdc36348578bba180a42ac5cd0c891a9634086f90d49214e09e84cc90a309dc1b6484f865a0fe4228484d87d21074226484b850e1f3a424c28706f9) (q (ReplayFast.packedGroup 6 0x1ad24cac4ff0d6913862de8aa1048629042f18a7f0c4629d43418aa709c2029449d80ab003e29cc34386910d021acc341856d1542197c4ca809b0cce25844538aa9150526563cc8091154200041ac8095150a0dc42d587a104e211ac1d987a7053e0b0c22d83a489c316f412185e314fe290453a86870d221b6c3418aa114e616f42f18a41154229fc5578a6d0f4a090c27089950ccd13861ac84e1019303241b74aaf86ae02cc1f68a8f079926562de8a7f155a0d543d0809b085e174c499862d0f3214f42a287a708f20a7c4ca4aad95420dbc2d583ff08ea1ad2270caa106b202c41b785ab040a0fb41ff84e10d692aae547842e95532a84536846f06ae16aa553c56d154b188c551c4470cbd2a86136826906e129a649d8a410d021acc34185e30b7a2a2c535896114d2229a54fc1070472098a54ec7e50cae1fc254dc1bf046e098254cc7af0ca21ea254bc5370c3d2a5636b842e8487178c540824301492a4e0e8811904c92a4608380e701492a3e1ab83c106dd2a3611d85e314fe188c223811d1476251c32f893b04ca15b40df86870d22026c00081e706b201f454285ab08d627f2545ca5914d92a261ab83e5083e0f32543c35506b223e647c809a8487178c0738242950b1a0434186b30cce0d641b7837115070bc413e4a8181ba037c3184a7f863a0c6c3164a7d84da09bc2d54a7983ca29e2535c0a514b2283434186870d5a29b43488a6b013529ee2f18427048529e609a846f06d216aa53bc4fb0a1a1ad253ac5e3048215243174a6d94da29ce0f281e70ccd29b65388a5d14da2512538c1350cce0d642d5848506e129be52e848f14db09e435a4a6b86b20dbc1b88a6987e209f2471c8e30931106620c875694cf1d2417244198832210a532c1d302ad298e34d814c94c315142e1862c94bf113c2b9863294bb13dc236848a94b30d5c1f2836e889315f4224863294a7150427b85788487090c31844198e6e294c52c883d024a085411887ab11021dd2141c283083104963fb812494b3294c3c8873714b2183c52487aa94b708ec3644a598c3a08543d58a5783a621fa529ca530f55295614184c50925294e3c8873714a620f43288845047625443c84a5383a61cdc3c88193843221fa034c143029e055c0ba8131031e064c03481e294a3171440c4a4f811a0fd451880d1089a0d4c056841b07c12936245815708d2050c25c4a4b809a011c0f14a29847628a2524c23b12a1291e310861d09ea221c3074a45828602440fd4a438f3a0b92520c019002e029a51fc23d047e19ba51ec3390cca1b3a51dc5e30476233251cc139091528de0428091014d28d62728566946704741324a31811a28be1fa836e945b050424b4a2b8bc62332514c5e31435289e2348271091928960e485071351288e1f28a2187e21b3250fc13b0e3928760a08494919b17144664a1b8b8615143174a198cde1af414d4a1788d6129250ac14302b5284e13b8944942314c43104a0f883e109c44a4a0d8042046c0554a0b82ca11cc0974a09838e00cc0c54a078ece1b0c3b94a0586b20dba501c79d13f128063c189f893ff141c4a549fd8bc618bc103819d09be0114379855093f70cb444a49f98c3a18842f585ed0a760b92364c1c50d91249e013892693ef07242bf429d86321a2c14e49f5839a15fa4f9c21904461d724f8c13902bd27be3a387430cd527b62da837e93d71ee43f2870d0cd527a60e184f91129279e2eb899904c6098430280df078210bc03088df8ce21b7a37dc56108fa13ca37cc5d30176027407b83a68def0e941d385cf05451bae23d85b886130c3418483828dc709342fa820c8dc311b42d546dd88de16aa365c6090c060fbc20185d90d8d12fe2da8380897712ec2d784be8d631f7c0b782e4854b0c8415242a186420a82151c32105450a7618c829c85370c6414d429986320a6214ec26b05390a6e135829a853309ac14c40058d62001234fc6b10d3d1a4e35886928cff1ac433f46798d6219e216bc6dd05ad011636e804483d31bdc0f444778dee11da34dc6f70d351a3e37b868e8d7b1bdc35e46858df61a12344c6fb0d111ad637d88de8ccf1bec33346ad8df61ad233ec6fb0cf91a0637c86808d571be437544778dc611da344c6e108ed0b5e36582d683d31ab40f446858d5607a2022c68900891a0634080448cdf1a1402240058cde0012362c31d0d8925d613789749153088c4544569864a15a2479c5f911e519ce00b8672921b1944486414d803605320a5c01b0295026600c809888ef09bc23b4553863a154a19cc317067109f6134827c8aa30c742a84555863a1552219c31b086510be18d842e88630c6c218427f84d209fa13dc26904f500b600b802c8057005c0154029802e00a214ec01d05390a6e00e829a8533007414c4337862e0cda19dc3170675026e00c809a93430c944d049dd849a277248dc32312350d4618f8350869f0c7c1a74567864a159a221c32308851116191844488830c8c220456b864a15aa4cec1af133923c619188f093cb151423584a293c725cc30249e18b9e0a7c25b49df8d221a1e343804491f3001447c868c93bb17342fa864e8d5f18bc2bc81c10c5a15e407481d5048b1abc12249db8b5e1262333c6670009276602f815e93af106c32749d587e61802459c8b303f5274e1a483b308bd07760ef81dd00a5) (ReplayFast.packedGroup 6 0x29242f18aaf154229041218a7f09ea235c09c8ace843b16f45508a410486178c53f86210c3a13d42f585ed15621b0c5578a77140e04e410e8acf9426251447d848b141209e44fec5a70b4a11b435a81ff0d0602c412089fc94ef14c429d8a76956314a429a8a778fe60b92361c82d0fd61b0a0b2c08d007a0592539c531156129a62e088ee94071dcc294876e82cb0cf430c84f50c3a08c45208aa102ca280c3d4879b0ebe1e8c29487a5027225142458a1304f2169c2ce85a10b4a11b43cc8aaf03fe0d240588083012a119c1d987a0940708c410a833d021e25441338235038a1de43b9876d0b9a147c3248437140d059610a8a030f521e7428f852f02220592501c231042a047443f81c50ee61d9c28f852f02cb293c172403d82ca02342de85e314fe090c5208a75007a19c436f8683154229a4539823b140608c4034875f155e29dc5674a038c4213d45018ace94e72a8453f86310c5e2a3c217854106aa29ca501ca0300d12b3e52086831542178c2bf8579156e150455786b494d316f453a82430bc629fc01e8aa1022229a2566ca030ebd0596046816493bf074c44cc11d04cd150e11a864682cb2a84520833d0c3a186410a823109ea01a42bf8579062e0c9c29e8899156e277c3ce87af0f461d7c231841b08721e842e088ef12c2025404b83ed0b9a191c32680550a8604cc0b2818693bf2af44ef4899842a0cf443f87af02220fd44b0844d0f42106c44c40698392074c3af40638832018c034877a94db04d424549678212127e07280a480d31c7c0348215046207a6440875c80d31c7c566808d0b7a01a43c786570f12047449d89470f1e2af43c087030f0607a40e281bf0eba14c430f85eb0bda0b9417383f5089a1144548896683d3024452c87810e06099411a823d047e28fc3418a6d0c3e16b42ea81fb093e050c03f81e90252055a536c7810efa13d429885290eba1e2c09c894504f229b424540698c4615b432f844700d226460878aa680d3074c2b68abd0f021c0c3c18235047a08fc33886d5159e13d430f85ad0bd617b417282e7021e099c052893b13e6024419b81fb0afa01a44c84acf847a074c2bf8579156e15145674abd80422af2567c23f03a628fc338869b0daa0cdc0138957159e0572566c7950ca619443c4878f0e3e074c08e8267042a2a9c19e87810e06187c27a88f70af2068c04680a501ca091a031c063159a1c8256ac11508a12b36566823b15aa1cd432b872f15b3086456bc11704c52b56566823b15a7074c568c21904c12b3e093814c959b1cec32986510e421cbc39a81d3159708644b145438cce19a434185430d8d018e046806295931db409e881e958f009c0ad4ac587ca1132561c09b01512b0600c801701512afe09881ee82570ce422840638832018c0958021141a227455ec119015504ae0958abb13be227644e87ae95772ad4420865710512ad632986511045277e0e98ab513be2ae618b831d0af92ad611c8107154d277e55a8689021e277a55bc2eb05d20dd24efca41014a2a9c11b89df09052ad619e810f1482074c49d8aa704ce08dc10a86810c3e1b3c27a83370afd04ae0958ab38b3e28c2558c53710592aa635b827c954f074c1324a8d8f362a2e08e848494d7047449d8a21944228ae34086870d9e1b6c19c8433089d081e0e0819f0346055c2438578825704ac08480a501ce0fd4226416986721b4c36886690d6a07942f28169040d07fe3668665000a1acc0f286dd04f904ae095811d03fe28860df868d846e09920ffc11d090a24ec4a38a41067a07fc23b4485862e0c6c2274477823a296455086810d061a1c33786b30d9e1b6c34884830d1211dc2f286b489070d541ac809a88ef296455083710d121ad419c827d089e11b421985ab012a079433441ff823a24ec5208aa103a6099c132821503fe187c27a85790afe0c7419686810d0629ac3598a8b04fa229a095ca5915420cf43cd8a991456070423b812b0d6a0cb41f8857f028b0bcc1ba412b8256168c518412b8dae07045208a5902560d541ac84330d1a051223bc5430af213d427d861f04621d7a0a2ca5915421b3433286b3154200140a2815d02ae009c09a8a20825707045208a5915420dc43448483025616ac0f286690cc61b1c35985430afa15e419784f704f904ae0e08477028a04ac0ab4483838200040f385ab08ef11dc26d84d70af111de0e086650d8e1acc23b857d0af20cbc241827c88ef07042a381a108ee12140ab4a2b9482296455086831456168c2f28a738d121ad2515ca410d0e1b6c34186810d6629045508a8b14b228c41aa84330d1a2564510c27d11451a3619683f10895018e52480628d130dbc178837089c308ec5498aa104862904546406389c22834510803d8b7a0084055806300c200f45508a410afe05742be815f09aa1514093868903ce1a32344c1271542178c344868d8cce1a640a64689824e0d641b885ab029a121c344869889c313843468a218f46195c3d4468d8b7a2a841218a410bc629fc52c81111276029453982410c5e28ac0ce854d0d1a081c2d481e503ce0dbc0028a208d1b2964550807d01361a3435a83f111462a0e174845094e72a842f18a7f0d0629cc24fca7f0cde1af4343869114b22a0c04d835508460e3c2d5862d093e0a6a541c683154200041ac8a8506e216ac13c8a6d88da))) (q (q (ReplayFast.packedGroup 6 0x11e456e87ec960705040f74aff8d8e11bc33448678ab6219a57dc1e504092be6110860494e3177411086028257085452b410995f229c43bd871f0f0a1e043be803d15f60424095856d15fe269c30289af0f2a17642ed82f30caa2bc43c48b01838a226257fc4010f0904ae3bd871f14ae1e3a084cae50f021df428184fd0a1e1e3c57f89a70c0a26bc3ca85db0caa1ad43c486d1023a04ac0844aff95ca1e043be870307e60fac3c486550f2a2bf444a8107047e098a57ec1bf047a098257cca710f0a00f457c878f15f6231c304879507e619543c44afb94e22bde57b803c8d431a843414af98ef61c7c3c0877d0e06074c2bc8af715ca180c304826704c217642ed83fd020e068c44a4af7844e1dea538c03d14e22bae3958aeb0e412bd62ee886e94e300f45388a6b10121f743da87090bba1e7c10d8a9b153e2b9430186050ce20bdc57a86cd07ce0f044018655101e16f411d899895eb1e7c10d85dd0c06181426a8aad101e19541fd880295e71aa40ed4af18a2e2bbe16b86e695db0d5c1b6410994b2258450689410d6a1b4436b833908a2112c08484328a9b15343174aeb8bba086c4374ae98e321f1444a4ae78e1a1ee444a4ae583a22b8608c8266956720b440f865510652ab62de823b0c5d29c601e89f914d61e7a536c5410c5d29ae2ee822110dd293e18b831b0895291e136826906d924f62378a6c8bff13d42ff893d0931290609d81ee944311e4262849493df2904550889491c31fa43dd870f112900f601d803d0e7d1a360e6873c88ef0d8c2dc403d807a1d2c38d875908ee1d543a08a490eb60cf430e8619042a14bc28f8a67021e254452782350e9e10dc48844778e3600f43ac874108ee188430e85eb0bda183c533823b0a7624dc39e4477842a08c4181873c807b1d2c38d8759007a19443a08a490eb500f601e874088eb008c055436b8b9e238201ec71b011a1d543ac8a490eb60cf4329874f023a2acc3468477007a0474055894714b21d0c37f87470d061a1c33886db06d619cc1978955089e0fc421986b506aa02544f781e508ea16aa4c2c53f09411a360eb88f7130a099a01ec1c30d1900ee01e87ad007a1ce4406808d0075138608c866e89072b7c054403b807a1ce43c9803b08ef08e44a844198532129201dc03d0e721e4c5248419007a203439c8793007613845108477148e203439c87c30ff21c5c55e867106d61a1c3488683021e2abc49d80a5150a120c0f28aac91df002c0ca44778e2e1fe43c9856d144211dc4138847157a23bc523c1bf032523be3fc87c30e2e19c433786830d820dac5388a130fb20d24231841b0872206c1aa838f11de025414d866908d607942d54477957a04744a3893b08ee06fc3464a218ff616ec2cf85bd0b8216fc3448847103620e42ad8a211276047441388678872219c326864a9443211c2ad881b157a15b43fc87170fb2131c14f84b70b66191421c8827023a296451044e18e721e4c4fc883e86d7168c2f285e70d121b320b4c15f024e057201dc419007a20343c98a470e721384046803a825709e413b836b025500ee01d883f0ff21f0c38b8a6b108e195441387ad021229644b3894715222b6c49d80e1089a113c175816894d716f412144e18e722b84046883f09c2209c32a87ad1492211a270c7f90e2e283453587ad141a04744a381bf09c224ec23b4ae195c21ce2346c11d0d192b8e0a6815c95c3064c3d64a71826a26545384a6b94b21fe438b859f0b7a17043448a6b0f592b7e522815c948f00f452387ac95bb16fc2504a6f94ba29bc28286b495b7022404980a4948f00f439c89fd8f2627e60e981929377141427b84870d9a00141ac808906e126560f3866891af15e42bf81a10577259419b40638ff60b9201ec03d0f0a1cac031872b05760854118879f0d8722043b44303821e24c215dc3030f3e1f7c4fc82ba8607183c30e42bb94b61da2031c78500c6203c0f4ca490f3d03063ef82e480c7194c328879f1006202410c89de807b018c01e871f01820aec11881e885771c7c060872913f207a638e8a5b0e41031e2f685eb0e520b92060c73b067a0304063873102ca186439a84f50a6e1c740e485790a7a1c8436482351159031e10a82310c321c8438e84f502720714565872f0d92099c0c582350186031c46989610e59030619e861c807b018c20c803d0f0607a42d985ad0bd217ac2f6860f05ca16f4060862114020c0c27a852f0a6a1d743c7878b039204e4523857912ae055c245878d0a7a1dfc0a185a5149a130414a829f05761e1c23389bb071d07a6060861c82cb14a430c40c1842a08c40f4877a807b00f40608164843b17ac2f68a428183023406041c7838e057a0c4ca430a5e1ea2060c5bd1542290412185e314fe087410a8231155e29243d4875f0d8618642d985eb0bda2b3c46b87a5132a27f43418a4305ce0a0c35a80c10f3213544ac862d0f46106c1a18462818316f452085e314fe090c56789fd0d0629243d28aaf042a2a8435a816703122b6c1b883750b5203041024adb84e207ac24c49958b7a2a845208243026204cc24c849504e213241b88799150e24ca46bc5bd159e178c5578aa11482090c53f8139142625144fe82790d06265446b4acf8042043405549fd8bc609040dc862f0342055a46bc1390b7a178c53f88fb091628244fe46c38b7a) (ReplayFast.packedGroup 6 0x1944ec4c1385460eb25fec383131e13245fe4c1184ee2eb2607c5590c95303631881a30c59302e01080a88de7011437949cb8be2272a604c6870d22026a603c5d7175e231c302850f07ce2252602c0270151300e299852100c530060b785210aae13ca5ffc5f709d6084a5fec5b709252fee30784090c3115ce18b857291af006c46b4bed811a2fb2599c17716652c7e1358b1e950f09b45434bf98bea17c42f98bf297b30c8419284ba83ff09a40ff46af94fe1aba4f4c1d713d12a165508a8491af2ae446b487b8b9e21ea5d0c48517412dd61348bd896cf0c745b3456b862e15aa58bc31b16e919ae00c866a955f0c6c58b49c1863627022f3c5e7155d283e18d8a0e968f171c5a34b1f86362c7a5fbc5b71639198e134866296e717845b94b1984da2c62543c019150d2ba63fe8ae8973708844c648ff8b9223fa505c1e51415256e23c895a951317845444a5588f22952141c52b05050a7600e829c940f29dc5034b99898e2e62558c529173529de2938a7694e7148c5584a0394e6280a37dc5f10df52fd63b382e497e71e0c1724bf18fee0b925d9c5f717652fbe3ff82e4930b0d5c1ac80050d821b3414c898497db10041b74beb82de08425f4c5270c352f9e116861c97cb202c1af8818968f2d1c1c94be38b5e125258fc423083e2c7a0dec507037a15e2430c2930932238c23d886097c3148c30d4bdf8662047c2284bdd8662113a5edc46b12d12f6613a8858932717d44c94bd78a7e059c2714bd58c9e07e41d64bd389da16e243dc29f13c221ec1d14bd18b8608f42a7862e979f175c50d4bcd8bde08b41074bcb844a22da5e4c79f039a1da21e4c3c901692f1e2e189e4978b0c9419186449787073438e4bc1845a1e4411d87aa977f03cc04f4bbd886e17cc3244bbb88fa155c2604bb9880225825dbc5d71315171614b85c5084612842d0862c976b0ebc2068b1c90ef1fdc43b48fd8fee23f25d9c5ef0bf2018a23bc5f30b9611da42fc32106460c942e5885f07590c2e188830a976325cc3004baf8bb213f43014bad86e22eae2d284889753169c2454ba787d2107c2264aff88da2bfa5d2c54509452dee1f78b7a9747031406584508cc7198c359827a97430664228844d00ca03a43374b9f8d3619ba5cec19b032e128a45ec6510b9222f25cdc4c311890f1e26183c69733155c23e89e0972f155c23e84b8972b017402f857e934b130c4d24b938ab6172432280fd0c8d016e02f805b089d2e46333869902952e3e0468960971b1764280860297170a5c1ca44318dae10c25c4c4fd026a21625c3c08501552e1628185789707140c2444b818112199a5bfc0870cd12df61f38b7b8bb618125bcc11f11292dde0e8811f04cd2dd6212841d11292d665ac848896e710a42e28b718a8a18b25b7c27f05692db611e823f11292dae27c8b6a93d3070c4f4889516d717643014b6985120e125b3c5490a8222525b2c11110d92d8e1f18b61810a268a012c02506662d725afc23d1435026603b809896bb0a5c159492f8b8a15144974b5b87c618125acc5a10c012d5e112826096ab18742c4861e96a70cbc22745738ae615ac2ef862e9693177c5a44b5186aa0e3a5a7c23d038609925a6c35f06f92d2e2a28a1b0c66177c5074b498bc22252592c48d003e2c925a3c5a509412d1623e85b8968710241bf49fb8bc218b22b5c33513f506a62cc858f035215aa5a0c29709412cfe197857c967b141c2bc4b3b8bda102430e4a0194021d7259cc2310eb92cde2f5861a966b06d42b34b3393e60c0a598c11d12752cbe1af85b8860f0c1c24d4b2b8f062cbc2f685eb16560b942078620965f187430d840716552cb60e9895696571e0c43b4b298216098a0d8c1b10366191a593c6bb05312c9613882c29647034406b80e3164300dc33e8682963f0a6435e86c68d17128c25081490d15268e05289a308991a2e3458298963b0df458dc01106fd12fe25f830713d9145e27f851696330d6c1ae8858962f1b1c215866e8cd7025c04a866a9373077c1a389b8962b0a1c24b8b138b6e0e02588c5630c8d2bee2e284230c592be62888a38938f04f44e34af7891216941b64aeb811a2b9e087893a89b7136c2d540af815e04040684aad8a062752515c21b0c09265620089a690cf08d432547df87e61812349c7e515cd17f627a814114410f1e23c886a821304243c2803d0e3e1a4c2d183c70bfa1a8e046836e878f042401e83c70f0a1004304469382120f1c3c2886f0079145e2368a38878f2bdc084c03d02122baa06dc0db01ce11320c9c6930dbd042657c8109007a1e7c4fc879f0436202454f8ae5153617743018605078e145c0e281928a2f20143cf8a9f0e121f745728a9b008a1b9c27a82f70cde1ed43b48517027a0b5426a84d709b22ab43518087017e2bec33446a390122b9454f8a9b0d46200c3ef810f032602ac0a9802709461f2c51088068d471f74384811d04ce02ac0a980270f9628ac51085c10946201a1e3c7090fba0114351866f05ee086c3da85dd09fa144444a83e707860f1c40187df10ce1b760f286dc90cf05ac4ca82048fbf1f7c2de85c10b7e203c4008867100d079e0f383590b552c3e0d0819b02ad2c3609e84989617036c0534b0983361b12582c46d09112be601e85dd160a2be2583c5590be21912582c40100792b7618e831908d2)) (q (ReplayFast.packedGroup 6 0x6400e89ab0e1531d63378a3f037e0992639c40908220ddc63182e4937f187430f85310cbd250613b89bf128131c6085844c92b72ac4294801312b531be1168a3b0f2131b62eb8c6b87f6089c3024c6980aa014a633cc0d0d8a18b2632c23b15b109262e8814f049207ea631c5eb16893186004801305892946528884498bf0f8c22642cb85960b924f3c01b13cd0ade32882b698bb149424c43ab8be20eaa62dc5f3087a193a586c293161931663ba85330a422fc262bc5f3087a191262ac22f0c35314e29382e48fbf166c3ef4c5185120e0203ac58f00ea1642627c40b17e10ade4d2852915620a8415b8bf8989b106c3254b3f83a62cfa428c59f10a1312e26a8b089893103c3944c478bd2194c3224c458ac211f42604c438a461262620cc410b7e170440a4c419032171c41b4c3f8a7a264a61ec5f10dd50ae61bf82b9070530ee328861c987310441724c37849a07ea61ac4f5091130ce291853505c930c62088c2d88122fba612c40f184930ae1938594984f1044612c535117d0a361468539093528de4488a370701301e30e8c1b08122fc2600c6530caa20fa5fcc55b098e163a5ecc5f50b7106263d4851f03112f16328816496f314bc19f858e95ab19343248647087e23fe2af805290c706c40a8486181ca02a2429cbbf041d1ffe21e88628fd7171c40047e78ab612e23d9c41114851e76054809111211e0e47f855b03e212ea3b3c451078210ca3a4c59b13150c961af83248097012c43042e580960b92326c04b0c99093e025824e83bb012c0ee40538096014a165c02f050a0d041654729809626f41724707881210445f846c188fa17dc600432587622122191c59d0a0e28e218fca030eee14b441f4315889a0bac22742e18d1e026a16cc8430eea20f42f785310c3d085e117861e83c704744984175866a2b52028c0050d81012e0258748809f0a5c1c7404b8f3a013c39482e105b207f45e2804b042e15b402881e30b6630c430184f50a06142c3f58767027e12640ba800d03210b665e2821703a6013c3948c310bf615b43d98707062a0c7c19182d917f21ffc32d86030a1213e4130826715fa181411f80ff07c6118c3f383e716f1013e394879d044e085c3ce81d30e5230c40278323064a180c285876704c208d446e87830476214c3ff4bc5844e1ca25cfc1d304c123be28484030c110b7e1138a56809f0b7c02747fb821e0992065c0cb018a1132394c79d0ff61ca411a82e105be0b6447787ff04762fcc5cf85ef041e013e02780ba973f0b8416f82d9047608b45f94ad1842a0982394c21713221ca24f3cb9f0299032606280c891df0c8c19285e910a7173432747f381220e523f7c1c512c516261fd8229134d0c86112887e842f16243f9831f064a085c2c9879d0e5206dc43f8321184e1fea190c2170b121fcc18f83250b26163c32886570fce1ffc3ce81b706421e0c11d8a330e510c8610b85890fe60c7c19285930b1e195c19087e70f3a06dc394811d04ca08d42f7820f0b12013c48f861e86431f9c3ce81b7042a258a10bc79d06421fec10b831f0b120c943f986570b2a06dc16f82e105b2214c3ff87ef17e61fde2f7822d0c351fbe11d8ad0842f0c843ce82170fe61fec42987ff0fce1fbc3fb87830476301a429c5cd17891fde3fd87ef04321e0a3f7c2310b121fcc2f7861b0b1a04ec4778988842f1e7419087fb0fce0b7c17082d90ece1fdc10a821717e617bc394811d0fde08d413281c50e911fbe02882e10fdd1fde3ce87670fce2f643a447ef82e608323e4c13d13110c863fb88530f3a089c3f987e706421f243a443218b7a0c8432a87fe8f931f9c3f98c250ffe2bf461886030c0a0bdc3d98707062a30ac0e889e7047e19c436f8b7b112a13543e4842f0c591f2626b84d509fa1fac26484c30f922d043f749e78c0a0bdc3d98707062a18c431789e709aa2702615c87f0e5130962c487f3063e0c8c19286550b2a192c0db823504c1214e191832510a61ffc4ee8b9b0f05301e131811d0e512f66580872894e7047c338494980260e0a42fc277135d214e223879d0bf616243f9831f064a188c32e8595036e0144025885f0fd61324261874903c21f24429896305be0b8416c821b17e626240428c3290bf06dc3a482270f661c1c18a826715fa047c0858c068b131fcc16f84f50e9225242c4885f0a5a29cc3b387fb0f3a07141128c2c90bf1d243f5879d10be1d9c09c8c2490bf1fcc27a82df17b11f8e10d860286430c8419183250b7616f42df85c10ffe1fbc3f1864b1856217c2d981f9098130963f584f506420c940e288fb0fde055c51c814308d2174426049498e9230d427a87f305be25245ecca7718061e746188c2492931e743f584f50ece04e40e288fb0fde25245ec4c3589ea1fcc16f852d14e61d9c3fd879d044a30c43014c3396621ca2618c2df05c20c8c16c83250bba175c5f989dd0ffd30be0e58894985b0c8c1928261118e08d432587fe978b17a43288bc4985717345e24c298bae3092613c2270f393096113860287e70fcc30448878eb61d4c44387548147028c0ae4c2381220292224c44904c9298e5318a3e98431b4419b4c1f8a06272260ec503091d306e30d830d0c39306642288250caa20f2502c089140915be2f0841f0c5a15bc2254083812a020a60bc35306dd305658f84a093b3) (ReplayFast.packedGroup 6 0x2a9c638836f0e6a31d41ac858b0cd204d4398402d80be08ec016871f0e061cfc0468946805b188c02f8cad047e08f411a813100b226843ac822d03de021408e8ac10e8e0fd408e86c500592686311805f195a08d411e823f00b204745608131134208b40f78085128f047424289469343047456087f9011a251e08e823f047a24ec4a38a0d147e1adc3478a85026a0fd4678405982621ce41168bcd0bde07bc056871b00b20f8c64389bf0e6204e438e486b823a04c40f7808501560554519405f8c46017a312c0191811063e296886b0b26063c0b689a0827f04fc647454d8c62107c18d8a470c49017e14d854d00be1aa260ac5d11071017e1fa811d1582017a5eec4fd0c012f0e2878600902b07ec2e885d310291aa665687388a9b0a6c2a686a896430bb42284ad7992e1652354cc6d0e71189663886a88537189414d8ad7045a29243c44ad78c4a0a6c08782e10eda237e64e874e85c329243c485ef011a1c343f289bf07c628141b7897312c20d5c3a7810f014a2b3c46f823f05c228fa46fc2650c6206fc54888df085d2b161118266958717bc106462587ea1892500c61d0bde280203fc07f0b55189614d811d1582189402fc23f023a2814242844d08a2108c04680a50156026c02f8bdc9563074c3ab46258536153608e8ac107ea04745628ce1148e11442a6832d0c49153608e8ac519c2291c638845119c602344518ab701560ab42a64a5f8d1e2b0a527c0851605153619c86d10d9e1ad434085df0a9925060e289f08d8b08fc08e8b4f089a1144502895508460cd451f868f013619cc054462584ca075c52f429b85361c6a224c21515ad0a6e397829b089208d411d823f047a1c7c5e680ad07ea016604286fd0e4e0dd408b80cf193a114417a80591641112614d872f08920fd40428a590e6a1bf439187270bf6338c1ba836f0b461694317858b0e622504312827909162c3c26a86c48b1702141b785a30c620dd413886fd0e462ac43998c93156e045c228429b8e5e112439a8bc307ea1cdc397823504761c7c2f7822d03de05043988bcd015a2a24646823d047e1bf460a8a4f0e5a0a6c263829f1732318419f858b0e52187a14dc5ef045a1bf439187270e6623ec09d871d038a145c14d815e982b1c944a081410e612f0e3978bc303de04ec66f871c8c4b18946404bc3842a08c413081c50e3911262b6872f0dfa1c8c32f8c8d178611241f183f107ca187431085d5018e33bc29d8c150e39323611a823b0e3e17bc2b5c22d179a186c30e8c1b07aa271417244498dfa1c8c6718bc3089229641b783750b4633bc179856b0e3511266718c710dfa1c8c04284490e620da452e836d04f2333420f8a0f16ce33d2224cce318e21bf4391871b03a615ac0f784490ade04f45b3850d0e392f0e10a8231178609822b5cc7103a6055c22482610afe06842a08c8d0ad533ee0cf84a299f314ec521402d86ea1144055805f156e0ab419c802d0cf21b52677c62f19de18c2617cb8d185d33de1f58692950b2a14000809b0846229c18a827c99eb070c2244cf38d6e09ea352c61d18361a9260bc5b907c6305a352c9bd0825076635281d894bf2d3c1328ccf084e297a678cc71150e0dba677c42716cd33b623d849489c72d2444a8b6708da138a675c53b0c3d15ce638857308a11aa6354862e997b178420f863085e30bc465e4c8d8bc2107c6468630922705044894ce98a5e3372621c47b18852d0e1b08b4299cf141c19789f499cb0d4c1d14c71884e31c2354c26508a2066c3544ce3823e0994032845099c30c7418d863299bf045c111826299bb147c1724cdb915e1e9a53ec7c30bae29f266cc20d1996084266bc11719ab089c1314cd38eee086c3ae4cd185da2bba659c5451965333e5b38b490c5d333631986310bc22d9a665c0f50175330628f80c08d53019402285730d520762312c46b083e22bc13b82790c4a18bc50d8c930a96330460ac11f03960992312c5df0c4a3052664c13b13110a6e27a85130c3e1b3444a83e30536017c2284cc191f622bc13c8aef95de1462640c6310c66168c2ef85e10a9e1514640810b1981331e2048c38998b074408982649187131423c88c299870714111826094e7089c4d3429b821629ca028c0510535330608f86711692288c22582e906d932fe0e28b56997b0bdc2474cbb911607bc2348131091932e628f8a66993714dc62a406180c2326a65bc277115d32d600983809967128c2d08a60996311ec2794caf86a60e3a656c22713291ece20487b2995703941c8405b80b60572654c3dd06c9329e0098384994b08ac3bb4c7f95fa31f41318c7f04cd328e0e2875c994311ac57c4c9f850e13241604c9d8446257264dc065089d3266474836e992f0c9c2284ac5883e2b1264ac6ed0aa5049e09384a4992718bc5e8854b141d32462d086250945323e29681dd032931562f78c54991b096c2264c8b80b6057a644c26b04da1edc211838e990f187c30e85290cbd321611187ee9907006400e83949903099418a844f03a228f2527ca4f047e108c4b08a69089a026408f8bdd8d1e28fa350c1fb041a06ae0d581508407089c5bd8b8d12ba1b3408181130ce105ae2d58203040a11b411b86a102d5045608a8bdc98ff074451f4c7d8206044c3374c7b845e2a5a63cc46d09aa122a63bc23f1651286618c8a189357)))) (q (q (ReplayFast.packedGroup 6 0x8340d58bcd0186074c5df8c91134212044d58ab9138620541aa8a4f15532af41b88689155228fa4e1c1d301862ae411e823f005a111c2a2886b0af215f45c282ed13862d24098885b157926866488235191a08b42f7820d0356030c5e68bbf047a08fc0e989a10fda20544158a53011a326e1aa8abd0d12291450c838e934308f411f802d088e030c0e98545134221ac55c85790afa2e141768b49011a2af2648caeb018532362b6851b0b7a1d5c2b6851b0b7a030c16f88428187030c2de873686e70654525891e85770fb41ff82ba818b09e428283728187031438f82190ada030c63fcb9f0e3503162b680c4930b0d544c24c2f837630ba4e1c3171385316e1168cba802f0c5c00b4bd789f62f5a4c2c59f130930be1128c2e857733846674017802e0aea459c5cd11652afe64d8abe967b195c59e4ae38cae2b8a62bc31719a12bfe2e18cb284df09bc57f4ad58b9a2b525ebc5e517ad049632b8124988b166c6484a19803a28625edc5c717b530ee2f48c3a8e93089c3a44bd98b9a2f62612c653184930de2e58c5a9807172c62b4a1f8b9a30da1d5c5c9075521be2e48c44863f120418f454d8a62300a062c51b018603121e6c5d1106d031638d85ef03fa00b40e98cc519860984132805f0e3a0314081854d080e0f340b78cd88a9b1c9c39186fd0c3e13d429d85270af215fc1728549077e2adc667442d802e006c37f81d302b906162bc857d05da0cda061c23b0e3e146c2f78235005a1c6c1168bcd0186096c111871d139e236c0c28055079a187c29d82e5016e014a1e6c40f166d0bee04e8052830b08d41168bcd015a32340e987270dfa08fc11e802d088e28fc216869b150a08b439387230dfa17bc17d818506aa258434483e307da187c5b38ce285f719dc39387230dfa021404581ef0f9200ac33481310e6224f41b4850510dd061634386db199a2aac31683cd16ce0ffc55b80cf05f615fa061c71b046a17bc116820d179a32340e987270dfa08fc11e802d088e31fc13386770d36044c2168a850e66174438d80ad0e461bf4061838706aa2efc0fd814302ae04c401581ef010a2584453868907da0ab45b3857c8187058439387230dfa035404280c303de04c40c28a1e81ab1a1c36d8ccd155618b41e68b6707fe03541ba43cd86ae0fb41e6442d8e4e1bf411f823d0d021b3c0e987230bde08d40168447093a15142bc857d09ea0bb430f8b49066e103c203845d08ae0a9c21682e505461cb41d2809d0a9933c60eb8cef8226099a06ac2f501a933362d18ccc99c713d42bc4ccd8d122d225c3c10f011a0292547c355021e02340528689012a0e344ba84a0948b2a4454789ee8bfb04640eb82648a37146c6568759107e074c35487fb03a620e43fc87c30e2e00b42238235047a08fc2e88a5704b6120c01387d9137620c423c84c50bfa009c3ec87f90e2e15fc2bc82bb0a7a0bac17489e11366206a4ddc1d3046a096c241802114a61b9651f823f046a0234052809103f6050c0ab81350cd22a1c502868907da2db2332ca450151146e0168447137612043548cad0eb21c5c3e187f9107e074c2a2857d0af20bb45c285a10bbe178425186b50cca052414d86e504ce099428d823f0306270a5c2c54503a615e42be82ed14362f4411f82bb138604c452b821504b627965c381ee93772e14656802d088e1d6438b87c30ff220c441f81d30a8a2794529857d0af205240a382ed199a178436386b5137619a414d8adb138533361768a1b14c208fc4e1848713760d5c1e0836c97870ff45e14ca58d422efc46e4b858e72329439a85d70a8a33345c28730999b096450d4ca58bae1cd448e8730992f14c462a4c9389ce11fa14dc1070535323e2f7822f18aa2d7c293861d080e299a640c53517e92afe10a85ef157d314e2f585ed05c9302629782e49757009c4a04b7398a61d8a5afc40f0a76188259ec5ef045a186c30e8c1b1673147c59bc40705c92b8e118853111d6188420780c6957f186c30e8c1b0a46101c1118bf482532b9457e86830d0a04a4096815a89c3041c2704a8582d22b8a532c26904de1222509c02702b9270e0e98a6502be052415dc021004e0aea4d0c01700360572092c125081e101c5f888fd166d0dce5d58372932b0cac4e04947839a2cf2437c277091a284c1b6808b07da2bfa362c5af09e5162e113886e885b074c362842d16be162a435c26b04de1282362c355009d162e14b854516e615f42bc84a105da0ccc23888948a9b0b8c2fb89c2889304e428388fa87970f2c1ac80b484a3094459c879284a308b4652405f8e3e08ac38e405982761cf2016c02d0e9e00b402c8251042a017c3b682e1838a098214dc1190d05017e118805e84a301646618623005a1cbc14d876c80b300b411d878900b208541168995104d016612881310c4600b411d8789047e08f439782e10eda016409c81330bde207c0f78c87010a0f8c55e8a0513d50b86311802d0e5e0a6e65682e1104d094601686230536017e656882680b3209c11f823d04a21db44d38ae5171a0ff467b402d805a016408e858b08922afc02f444980be00b402c8449023a2b04042854d023a21a40bc82648a9b04741fa89730a99112602c811d005a11242c5c21504c5112602f802d10d6016638d8cad0e7200b402f8131089207bc04287270e461bf408b83f5198a) (q (ReplayFast.packedGroup 6 0x1aa6354872a929b17ac172488787d62bb2354c6a9110e020439a8b3d15c6252638f871d126f296c38d48e3929a05f465b4887824a16f4016872a8d2729fc35a8a9518cd04a622783150671049609481250d261dd404785408f83023c628469384461f0439b465f86c22c72314c08f16d115a62f7822d0c3d04964058737011a0494412802d07ea167c1b741258e6e04a44058081107a15a409282310eea0854087894904bd15a64058081107a04a45e08125104a00b4314888c8253210c1138129104a1cdc32f88688907023c1c04129908615a411381290906197c3ab8693173e20f2349c8e3076a0d242648c9f11ce1a4c28e888691c70ed42db847b110e212232fc843044e120c39b865f0eea1f06087895d0ead1a4e1928913054915a64178aa9090615a42e287748cbf08ec3c885c5811e33222b4cbcb1085120e527880a80130a644b54007850e0b1c004800716290dee0e6875485b3143c349412982520b643eb87370eae009c412811d127602140f781310276057c0e2877482530b644128129178208c466f877485b304a416c838706f61f5c3e0873686f7202c5f28bb485b315a43c882d918ca209216cc12905b21714092883d0906202c20689370eea14dc09e8a9703de238c1bd865e926f04a42e28125107a15a43c8823b126d171610a85690f2208ec4a787368ad30b6439b88190c4604a42f78569104a047421185c518be321a4a4c1c50ead171611681288ad304a416c8737045a049441e8483101610343728775079b07340878ac485b30f3441282d918ca1e4216cc757079a20940948737023a206463787d70c4629445c284230ad220f441780270bf625043ba82d90a621c1c36084230fae20dc26685c5089e14f41938593139e092e12581dc8ad31cdc08e8b530fad0f36094862314a22e143eb87370eae20bc20683cd0cae009c50889410ee90f361e6879104761d5c39b899110790f3609485ef0c4629445c2840d105e1f5c1508819045a049430f8569107a13444978837079a12dc04785b7129207ba5c2c757105e1f5c094873710160204016883d024a08c45d58774942308c45084b51918e269c17b83c118952b7e1f389a0825304a4554c79114921cda4d0c5150a021b32094c75702522682542c899104904a60948a8f0eea210c1138a84952317dc3754a8f811e1f22542c1c510fe1cda4d0c7d70e6e202c3e0caeb0ead0e2e56f80a68253210c0948c6d104904a609487910476210c39b821b129d04a642187370e2a08d409483870fae1d5c4178843044e268441b8a8510162f941d78a8f071620f44ae87750d821f02542caeb0e6d268642183870fae1cdc65087750456273c575880b17ca0ebc3e0c887163904a63ab87d7108604a439b8715821e3352094c82f0e6e20643118a51004e04a4542438b821e1cda094c2270e6e07f43fa87150f822b944d0823d047e175c04a866b071611bc0944a8f94ae1cda542c2270e6e111c3fa8715021e009c5478ae504ce074c5424a8f84ea0ac2542c23d047e0acc531c6810d9e0cea3f9c7f303f5293e6568842825304a42d54a418a56124a4e1c4d5137711c425049ab8a6616624d0c10f0151241e2878b6c91170f041ad838e910f101462742178bde085a372c5ef18f51a7e0e88cee8d1b08f4531465f8b6a0a4c1be45418462290200ec01d00361292271c69f0de91386287848881c3051c25140d581c201f431240c3821e295c34682668103035406180810577292439f40d58a82323411684830b7a030c0168081021e02345c38b4f15822a8404880d50bfa09940e682bb0bde1cf42e88c8f0e9a138430f852709c50aee0468097057625820b0c3b30de103566468235179a02b42f7822d041a08fc06184830b7a2e1c048810f15822d3c0468541005a02043a382490ba205841c380d504ce088c39e89cf1892138e30f8a9709ea14ec3a88a67175a09dc21a836306d61d120b0c74702c20234550822d0bde0d9c3a68ca906aa2584631888b0d120f8c1f6817308f2187c29d875109ea299c27180b718d1035611f85bd01860234550810f15822d3c016844703ae096406a45418a82030c5c38091011a2a840878ac1169e323411685ef01021d1c3a985d30a8a1a8411a85fd143618cc5488ccc8a83030c5c380810e9a025c24185bd01860234550810f15822d3c646822d0bde02042b686230e8e1d343a989610a8a0f8c1f6861f151e13d4530888703ae3332270c3e308ae117464c44838eae02060618991010216f42e188370c46294464680c30ada0d9c11a823b17821e442f786e50cbe1a92095c01103dd020604089910185020601684470186074c11a823f047a08ec095849d0ba2138438187810906009c0108a190d021b3c0c2862b16a20202270c12b0ba215041c380808907120c542869b09c102060e980c3157210b411e823f011a295c5758b87159e2a844dd8aa901021892372cbcd0ba22bac3eb829f0766241c05d809d01ee1bc22a0c235191a2f3411685ef0256174424e823d047e00b422380c303a60d9c5df81fb028632a42dc847902ae04c40f789ab02ba2ae4042802700422a8434086cf030a150464d8813021e1b9240ac08d170e2b3c0ab81350cd504ae11d80c3102a1c0c3c6812b13852056646822d0bde08d440a85d30d4202445c380c2902b08d4646822d0bde) (ReplayFast.packedGroup 6 0x309414d882e8d1b306c30d84e517e109f65e6822d041a0f6c60d84ef05c9028e03f833d046a028c048883d00fe173419e8355070e194445e86491882106c1c840a38b9a07ec41e8651117a218a024c0b5063e08d434985cd00922e1c04881fb0eb2050c0e980a31285012618f80490baa17cc2f8834700c62e1c1738239046e0c7c3e187f90e2e1d6404685c106aa2af434186ad15d6229c13e86dd0cd5012618f883f0b820d5411a8049030b28c441340498b9a1a3460080490c92191c20d855b030a0e42385ca69030b02444c040b5846a061405a87b7102e043c38547b780fe173419e86510c92191c20d85590f6e223440847b78ca22ef4172852f081e22fa05ac185016a08dc3db810f127129161ab836e927308d403f833d11aa250c3a38939157d280e23b82e49273023408e8963014a075c06a89aa8f6f043c11a823700fe0cf446a85cb03fa0c7c1b38123007a0f8c3db82310c2a192420d844d0e9e25743b647b787c601fc19e83670f6e19443f88755011a2af406880d5170d1ede46a85cb18362744209437391aa172c55a893910450a6e09c815684bb04cc0a38a0a830b02d418f881b030a29140fe810f063e08d41b3825d107e10e4600864b0ab6023461187b6830b02d40fe823704720614223831f06ce097609184150079061618f881b0b961f0c3fc8717046a0d9c41388d308723004327853d14a203fc08c825d05361a043678759007a0f8c502818506e6199a349c31f108502d605a831f068e08d450187930f0e23543c4811d0d25280e05a8a7f021e2aa411a8bcd015a280c55fc9430e9d2aa618f8827023a294254ac6870db62964055843316a619ca53fc31f068e08d427588d30ca62912528c9430eb1291652b875889d7206c329822d1836186c30e820d09d62cda05ac235063e23fc05a883f0f1e2f340568823023a280e04689ab87ea034205ac5cd063e08d450180b5068e1e243c986510c92253e20d888c816b02342e6831f068e08d44a789ab00fe0c7c3ac87f90e2e047455e8967016a091a4d5c651045a191c30e8c1b1355280e1a3881b0f0e19441168c3b1836186c4de8cdc93571564394494f8b96209c328822d127319243238c1b087a156417248ff868e3004469881b102e1e1c1168c1b0c362ce461d43478bd217d43c941df868e077c4d5449f81ba127a468c0e501d229a21e5c7e1079522ee07f8942916303fc08448878c7e205243dc5d50b1520560ee85948f6f10e42d685b511a2304a385c9430e991a5e113887e8d27250c39f468d8caa1924323843b11fd19ee5c68c2f15c222522d3c4b117b1146e2e689dd11e6225a1e5c7b70e1622521b9c02702d10c7e2c585a317d902d60cc82668107143c304407f80fe253c04180b5047632b43c942f994fe175c3fc40b583fa02d2105c26f0919063e581876e816b020c656875900fe043c0468263047e2b040418cad0ff208f413380ab00ba1a1c34b818f170e257405a418f87fe1a241e580d0816b1a0433d86870d2e2c8c01b83ed019a01f405a408380fe04942de802d0102020c0c7810f1492099c651873e831f08c4524818e8107020c11685ef00fe04942de802d0102043c0468263046a2f3405680d107c6187432b877312ba1d52041c22d0bde01fc09285bd005a02040bb88eb0e261fc43aa8ae515fa043c0468263046a08fc5e68683015a19f406680d105f200da03fc1250b7a00b4040807f0106086410a89f3031f1e3c32b88eb16be17ac2f68bf2810701fc111818f024a16f40168081167a20b43f887730eaa082c09d808284170234550810f0156088c113831e8107049403f821503de088c04085bd005a2cf43b985ef046a08fc11e8bcd001602b403f81250b7a0234550810f15822e1c0c78215005a111c04088eb105a1fc43aa8abd18ea333404183730c3d020e55084f5010629da03fcb8701220234550810f1582089c0c787f910621d641058abd0b4e04c411a823f047a09640ab8ccd028601fc0fd81471829082e11382230eee063c41887f904321e4c09285bd0a360234550810f15822e1c10a802d088e02043ac8aeb157a1f641a485a7046a08fc11e8a3f0416333405689cf13121a4c34683e3140a25843124693954213d42a68083975a24f41df82790cd22a1c041468d8016065449c81dd016e018a2d3c18f044e20c43fc808d1542043c0558223063f02041328155037e251413c831f0b42177c2f08aef09150c7e09285bd128a09e455e862f0c6231e4522420b844e04942de875915d61f640c78831011a2af408782190f26088c3bb87f90a362e1c0488aa1158208540168235047e08f412c88dd1162082c66685b30b6a05b40fd814302a22054263881b076621ea03fc23f047a1a0c51f81250b7a2e043468669014a11ac1ac807e8107020c03f424b910e09bc2468b89091102262fb8bea810729fc2d385a508da11ac13786930112020a0c7c8bb031e089c3ac418f824a16f445d851b042a00b404086230432089c1118b8715d61e4c18f877701221f641e3813d06921324501818f17c6092a501c5b305062eca125c24b0d412366669822511b122ee09285bd005a294424080810432088c0468b870f1e280c0488abf0ad20f8c22e845712c20dbc40b83531175294610a8657157e29245954a4f8a521fda4c8c2270e7125ae295851d05c9))) (q (q (ReplayFast.packedGroup 6 0x374430468d863a1bcc2a9461184d609b41c945fd8a4a33b21c5cbe9180d0d1e0478988863f024420d839483270a4c520416d92da2d4a03fc5e91789012603f8193068e012410c87948093064c1a38215009201fc0878227011a088c42388cf0ef20c7c41482650eb62a9c66281bf108214c40b683f500fe064c3fe8a050df62e1a18fc07f03260d1c113884704461de4467810f042a01244758841154e1d6a0c9c347032627cc03f831f067a0854308810f068e0864024878f154e1cfa0c9c10f068e085418f807f067a09342e6827d0ca601240c98aa7011a1d3c3a386ff07ea258405282650bfa036c0e18a9483270d1c10a831f00fe0cf412685cd04fa19443468193102d06ae0dd81aa863f0d1c1c585f5063e1c2a1c5c3470716089c385c2190f250e2e1a3821500920c7c087808d04461ddc2e6824d11ba1d64553883f071609342ad851a8df7036c312461794ee281c28f87728c23194445545a787ae1112277c5030c1113ae0468bb889bf1d8c29d8b7288b71734029864d0aca191a1a3c10f068d0dce28f86fa868f0124131412f92ea128c26f812e858f0afc2cc425b804e27c212cc52b0992163a103c9050211015e5ad810880930d1c12d8259042a015c1aa807f063e0124423833d108a2344163808d044628c40b680ab114e1a243bc8abb09ea14dc419875b0afe081c00b42c7868e085404682c6868f012403f831f108e0cf4087837304621de4498845b07c60fd455d8619021e01fc18f8049068e211a22dcb8f00ad0dce046810f00ae012403f831f108e0cf41a3816c858f01fc18f8049108e0cf402b80d50c3905b630f80d587c6258202bc05704b6096403f831f0092211c06a82c70c22184c27a833d0ffa1c6411a8219011a088c3ca8779179a08344e28a97137e14c429d816d1066111c4208bef016e029402980e500aa2eb4608857f0af209e419b81a312c90b1e03f823500920c7c423833d00ae0b1c22382150c3e0f8c12d881d0ba61d6c10c808d0f2a2f3447889590fb6029404886a106de0d4c1b542c7842a187c4148407081e08641118bef0f2a27343bc4057809201fc18f88470ffa08d4163811d011a0fd44d580ad179a1e5411b8056858f0354024807f063e211c55d8a570eb5035603f8049063e211c19e8367046a03542778795043201fc02480d510520c7c423811d058e0d1e3ad8943108214c44bb42c780fe01241b38235063e211c19e80d509de1e5411b8829023a1ff430c83e300af023402b80aa81ab012403f831f108e023411a833d058e1e5410c810f103a03541a3861704621de41b9875b12862104294851f10662fbc09c8435128a274c4b843738a5e25f21a3c61d18361d6c2038bef1286147c42040d5809201fc18f8847011a08d419e82c70f2a086408782370c320f8c055804900fe1ff402bc08d021e2e1c06880d700ae0352163c22d0c3a306c30d8407138a2fba0d5c05d038a19ca05ac8c10a6a2312051c08d07ea2582024c0a3016a0d54024825b046a28c410c838700fe0cf410a836703560edc3c48223011a2e1c5e6876d114e02ac0488ca904e2007c50f8bd90b9a1d3c65284ab15d612cc16387ce8357194c30e83e3171d061619a845082c315f4227853d13ad02d603f8235063e012405180b5067a08541b385cd02c2204410c8223111a1e1c3b5841b179a193c5df8ca9194a169c0fd41618092086411a8049014601fc18f80b504b606143c4808d07ea2234052896702c1061611a8049042a01fc051833d0b9a096c0c981ab011a2234052841b0122193c0fd86a1096206142dc41ab8b9a01fc11a831f016a0cf412d8259042a1c343f2874f044602343b680a5093e2af449d8091048e1f3c350819f1186055c40f8135040e2a1c1b84193842a01fc19e85cd04fa19441b98223011a22343b9841b139e236c32780a50ace024445983ad030b0d4c518416194b2281404d8193086502d619e88d509d608643c340a380920c7c05a80a300920c7c1aa8185063e0e1c12d8215046a0d9c10c808d170e1e4c45380ab012208341078271003e32a42e681fb0eb206ac57587d90b7212c425984ab0c9e191c22d82c481470124051831f016b08641a340a380920c7c40d80a304461ddc10c8793042a08d4106816d02de02342e5825b04b21d640b08661016a193c2ad838b98461a820b0c81b0b9610e405280910716206c2e5864f0a7a23fc32a856702c21f642be82ad06e20d4c2dc84af075902d620d8439111a209a051c5cb063e08d44698649129e209a024c0b501460122099c5cd10c607ea051c355046a028c099870b021e28c455f470b80fe173419e865304fa08c406141338b9a01fc19e823502661a34324864708361edc45e855f0e151ede44688228d4b0f5c2dc468d86aa28c455a427d8c8e18744e8868c826708d403f85cd067a194c324841b14d217343298235177a191c34682310c9209f421d80190122039404a81fb0366014c02a8151117a1dcc3aa81c50f7e1fc43c787730eaa08dc3418667028604cc0ab468d98361a3430d46938e7a04f43a8468d89ca0b92277c22d0d4906be27781af0acd06c620d8c0e8147028c55881b10ca62a120d8c0a3046a0e1c03f833d156217343248899104a10ec04f8ab10b9a07ec3ab807f067a06c40a18647177a1a3411887750d262fc41d581508d27) (ReplayFast.packedGroup 6 0x14f404b8b4695770d3c3b6880310462ad62648287138d2aa6554881e95631e8c113854095531e8c397874f0a820d3c3b6810f044e099c0df8a95152f17143c44a958a821d3c1138baf16f61a7c2ee82d994420b64301480390061e8a46fc08f069d200e2a0874f05be1cba1a7c803152a1e8a182c13b0ed901ae0358305069d1db63d1872f11be1db24b4c229080225a2491c2e904f6248c19b48ef8c061684244860911de1b2c2008cf2950b068c2a947e7898611e43f34a7f8b92156c323482788f216e22c0c67f0b0219122a0c7a3150a023c4138a7f0a821db2064c2650192098254ac0490e5d237e08788de950b1cbc024880294ff1d3c3978a77821e327252ac55b0c8929361d887d29483331c58e4a358b9a264a510c2390206098a503c3cf05c927c632380750c9927a629188be93c3025405348f98ba207ea00cc01911f1275e2138a810899274e1d883a2815b02b411a8bcc91d708b44754973839215e23f9cc4d0fe525a64b9860689e316f4092449d893a13c20d7c49d035d00b64b4802c920b24140164971893a25c23dbc49d0f6d1c2e385802c8fcf1f9c01649d1893a28d2099c49d0265116e22d802c86e70dcc01640b5816a00b2484c9090059273624e8c929227244c01649c398e600b2350c49d0d41230e461802c92b7256c0164249849200b24dbcc6300590eae1d5802c934b2fe4016486f90de00b215bc2b700591e0e3c1802c8de31bc401646c18d8200b21b5c36b005924965dd802c878f0f1c01641a9893a06a2473c9e100592316462802c917b2e6401648b9972e00b241dc8bd005920e65c9802c906f2694016483594aa00b2410ca210059201e526802c8fdf26dc01647ed924a00b23e9c8b90059053e0a7802c896b12d4016429f853e00b22aec55d005912b6256802c8acb159401645618ac200b22abc557005912be257802c8b93172401645cf8b9e00b2266c49d099917462e8802c898b131401644c7898e00b22b3c49d0acd1306260802c897712ec01644b9897200b225ec4bd005912de25b802c8ab7156c01644b3896600b2254c4a9005912c6258802c895712ac016447f893a11fa23ec47d005911e623c802c854b127415244cb893a132a151c49d0545130e261802c899f127426747bd8a3a163a3d3c3eb14891e3609e847b18b91dc602486a889c7138c2aa47538a062ec2082c3f502091cce20486168e2308d466f467f8ca222fa33dc4c911cd09f62ed83e70c01080628589f6836704346054017802e02aa06bc4010442269a019c033021a035a082c105089905460488932805b1e9c33d87a702a200b441c867f0ea500b60a8827d005a20843d3840d0ca617a430e8619045a08c43b887110366147c10041b383660b92388c52f040320d45998732836717a42e687ee82a309f42e6802d1042054420686530bd2309403f86190a460804172415190721e9c13e8227005a20843a9808f02a216dc0a08733021e295c64e88350ee214b444441518ea6089c2e68c3d0e220ed439987d3021e295c013826704c620d405481b7046a19540488bbd03f60a4c172815103660c041c1471185260e0213ec7a704fa19ee4e8880684fb023c39987a7107609f441c810f14921e3411681ef02761d4c64e877084fb1e9c41d87ed0f7a1c44483878d044e043c4d3826704c62dec46382f7033208fc33d8cc90ee100b641b827d0b7a1e9c2238753005a201c399811d193a29244e6877090cb08ec66f427d8f4e20ec4e189d30c1e20ec13e87328fdf0d84432427d8092201c08e85cd0ea609f410a82310fde1dc213ec61b0c3a306c13e8409046a0b94553851f1069274e3d38839090a1cca4e1c7a713a6201c3a989d7138620e40a0867e93871e9c4e988070ea6275c32888351152270a4ebc1170e66121441c8651106a250c10a887c890b121466b49d38f4e27460248732938704ec3b8482b8c0a2b7c301467f9056089c33f88ab0ee119fe33f810f0e6519fe113882b16f62ebc0bb87ed0f7a1c444e188070802182428786cd0cfe1a7c1338263033200dc44a80e301a5270e399810f193a1dc4113869f16f6270c4e6c5c50f19270e4158baf0fda1ef438885dd1536180c2878895153e1cca028c391071e025402842c782fe060c4ab411b82360084228806502bd0af61bf8383057a0b1a4dfc4a10b9a30fa4ddc3fb12c926ae2f88bd30c8d26065b58b7b11de22544f48cee92fb17c4588497792ce1d7a4b8c7410f4e25e43d242f58a26062c17a848e8a8f151c0a484a692db09dc3cc49698ab6264a4b3c52719f1259628582290c11253e2ec8bdc9273100404689e292471adc36949078476086c2b8c5d7024a16f44cc862f04c2231c2b88b50920b173c59745a781e2169a47fc6030c0a0bdc4e18af08403080459a8bbc8a7f14fc4dd48f196f60984131810313d1082608b8ac4840310dc62341ad841206b40b8419d848208040ce862e8fcf17243f348eb8bde187246cc5f719b123560e4829a91a718b4319819916911fce2e687f2890b047411383fb134e22640cc8ac117362d94228848501d2019412348d1810e02aa467c5d7044e1a7c5bd89070c0523063d2875f02721d02459c013122922ae09c88a78a22248a431c1c506f5218646c87ad0ebe087c3bd4817975e2e343b747b799b61e92385c5f116891bee2e089688de7)) (q (ReplayFast.packedGroup 6 0xc5c021c3fb089500fe01f80430ffa19543e740438102237c3fa403f807e1fd2020c3d90d4900fe425803f008610e402087fc80871e6c3f0884b007e010c39787c680870abc3f8884b007e010c3f4834900821ff421d8541098e1fbc4d285c90ab606dc0ee84f50e8e1d94166c139100d0abe04087f900861fa418e83170a0615da021c0430fe21fd415787c712260b3425387e0859b0ed4143835f09050abe0a0831d06320c5c56e82af12de15da021c84b059a010c3e342cd876a0a1c2648901059a0b94205889f05050b361e783d706f9010e3a3881f0e4d010604082f8807f0b4c16882cd0086010401f85bd0b8220943fe484b8f9e1e6c3ee884b10520b92425c7cf0fea020442587fd11bf16f417c484b8b9a2c1a414c361080a2c72401c40505c91f761a1840b08bd1cbe18d8319062e1cba3cdc319062e0ed439387c70566009c3a3472f871e0abc1a9827109050c1614f89d280e71184039845e81db102c58e40818f360c1441480810fe22a74076840d0fba1cbc3fe87818b9610e458340ed860a1e6c41480ed08721ff439783051052020454e87f110060d7c5a682710eda1e043e3476d8eda196428f86188f030c6418b82ae81db0c140408a9d0fe2200c414878108c2117c039834905460e940768120869f0d3c3cd48038f360c1441483af069d1f761828347881e200a040c7810f360c14414831d062e15b404087fd0bd2172c32984390c9219140da89d10c3608c43b281cd0af902063cd8305105202043ee835f081a0ebc58e43058e8e1fd43cd87810b7e212c16982d1059a010c020803f06360c7418b83050c5a112c23587fd07c60d1c470807f0fe1212e2d0859b060a1e02414c7e10f02129e2e3831b0632129a412c43907951e0639387810f8e1d1c40fc319062e18f23e7c7f10f362ae40e987468f0317443fa879b0f021f3c3ee881f104a1f8441487270b7a0c6c18c8a8b081a32bc1bf48298f021f3c04787dc904b1e6c3c087cf0fba207c311829f06be0ea443980fb011e2d0c1bf844308191f3e3cd83670ee11e063cd834f0ffa1c9c54686530f9e0854118822d0eca1e043cd810f126225443f882351075208e1af87c0903f0ed454587269023187460d8803880e0b923f2c4390c891f3e32c812f881a1872000c001025d1ee611388f08f47140c477419d8bc6067228dc24d0a351e2600d8b908edb0ed4520470d84322882330c5c7009d0cfe1128b0084b30cfc12c4659876a1c32223c4470cb11976223865c877b111c1de43b7888e0eda209c44708250eee22383ba88cb111c3304123888e048a221c447088511062238440882b111c20a400788ca001a231c463000d1186230800688bf117c003446788ce001a21ac435000d101e2038006880b101400343af875e001a1d9c3b3000d116622c8006868b0d14003434d869a001a1a5c34b000d0d261a4800688ab1154003443b8876001a21bc437000d10e621c800688af115c00343438686001a205c40b000d103e20780068cab1954003445388a6001a22ec45d000d103620680068caf195c00346538ca6001a1dac3b5000d0c1e18683068e9f155c485472f8ee21f72386c5b50bd629021a7c34f0e4d18f601382b28a8311ac18244a7871e1694182434f80921f721a3c31d062e074c2be430586320c7425042d997922022032c451089a019458b406b983618742938c2c800f1e8c00388df00d5001e10a8541000e207c5d7874f0eda2dec34f822b0f12177454d82d886030cfc4d24007800e200c41183c70ed901ae18281ee800f0d3c2a0876d000e088454b40078a820d3c5bd806b011e1db44018823103e14b40bb8ac9069e001c4088541104a16fc3f287b913121e242ee860511fe0f8c14b884b17f901ae3b6846b00d604ec1a383010f110d1e1a783470ed90c0654a87a280d720943a785bf02922e7425181a304c21e8a003c72f000e043c3d140078602050c03587cf0e9e0d3c151872f004e001c2e9835f0a8217ec0548091075a07ec31e865c860301ac3e7874f0e5e009c1c387e514261e8c558810f0d3e06fc13180a901561bcc03b862480d72aec55440078e9e2aa40038abb0f9e009c39740078e9e1504003814702921e8c113869f0e5e043c05480ab04c601dc37989ea800f1c3440885d30e9e1c34408834f000e0ec43e7872f004e2aa441285bf02b604c450981b7094e0a541af806b075a276c251853d011e1f3c3a7872f004e0d3c3b68803104614b42ca8327056a09c424c898f08f60c04503406b8e9e1c34408834f000e0ec43e7872f004e2aa441285bf0a82056c0988a13036e1db440188230a5a02441cd80a7010a276c251853d0b2a0c9c03582b5032a09c410a8499131e16cc1f18645134e20a24edc70d10220d3c00383b10f9e1d3c39780271552056c098876d1006208c29684691111001e3a78aa90e1a129c14a834f10221db440188230a5a001c3e7872f004e056c098829306be276c51b40078992001a253caa9104a16fc3b6880310460d3c2538ab50f9d129e3a7872f004e1db44018823155214b42538a13056614f40db8c2a8e1b2aa41c3874f15761f3c14b834f0eda200c411852d09020d9c3f2870d0e5e0eec01382b305620ba41388abf0262126413f8b130d5a021436880ab021a0cea55fc327004e0a5c4ab815b036e065c032859514c6) (ReplayFast.packedGroup 6 0xb8611682e08633103c30c430b901220140e187690f3e1d2c45481e8855b15e40d18246816702c405987e083d3141c09c81c902be123c2bf8b95055a248a0e1c1c3101a08c418584f503d1070e0e1879e8603156c263830113e217cc2f880c08387070c3c287090f6a0c64404874b043617e64a18b9f01ba08dc3f843ab9176118a18cc31903861e142ee830b09ea17e42ad88ff18d610dc21d8815069a0d0c060864d075517e63da8907101d095e2ae855b04ad10be11c8b288633070c3c285f910120c642178b9b069110be18c85f91012070c3c2821b0bba0c2c27a87090f6a1d2c5cd870d15361a7c2b986050ce20bdc34084d3175e201409e84c90b3206a45f1849503ba16cc12a843b0c910c662fc880b0b7e0c2c0e1878502ee1f2c5cd83190e96086c2ee860505ee0f8c2b9870d0e121ed454d869f0ce615043e786bd0db61acc5d784d509ae1ff42518297100210bc316880f0872118c07f826702a62dba18cc30b03861e1410d880b0bba16fc3e5860505ee15cc3868b9b0bf220240bb87090f6a0d0c1a6874b15361a7c33986bd0db6134c5d784d501821ff414b8801085e18b418c880e8bf3070c3c2830b0e121ed4284821b0e1a1fc411b87b88ae708845bd441388720e8a1e8c23111250c2e1e8830b10190f4611883d103d3186c30781c30f0a07a439543d183861e14185880d0a6220243a5872b13f21e7a1cbc48b11f6234a1b2c39706c90c2e0e187850bba1f8c3cf42118b9e0a7c4d841c38f3e0c2c407822b0e121ed42788211101a260c2f6861d192e0efc4de83e3080e202411a811704ca070c2b9421184220c2c40787090f6a0f4440286a907ab16b43a543d18e121ed41e38809044e0f442b842118616203c38487b5082617e44048211044e2f3c1e8c23d047e1fc2108c22b101a260c2f688a10c3a0f541e88211093a16e22d6c6c30e29104e2d6822b03fa05dc3a581f50bf22024395810f1286089c40689830826101c30e45f98616203c115813b13121cac087800b0bf231540ca880d036e089c13345f989ea14c4614880c86170c2c2fa824d12210c2e4c2880f1342106c3cf889713321e7c1158235041e16cc2fa85f9101e263c09e8539061606543958227036e21fa4ccc4f11331268611581fd02ee20344c183cf1401263e40588050b7a1c243da874b0d8626624c1c22b101a17bc4c14985946a190c11585f5041e225e1ed88969307203430d8c1b0a4e03024c0c5f3112a29fc21b823510d125be40686a912de29245f3878492df20342f6896e92eb0a440b2496f901a246c310822d0f0a08ec4a886a8923714bc66048f1901223b430d861d1836147c478490f8a2223ea485cb07018123fe32585cd0c9a191458389b90be6030245cc5cb0872192231dc5990c76164a3f7c51d0a560302360c2f709aa1ad2209c7850bde280460d89bd08250ad64ad880c816b1e7c35480b5100a0ad411d823d047e1e142e886c10ed22f2c09c81c5101a255c0ab815f0bde1f2c0a18021098e22e44038347127a08b44c146c18f3e0ad411d8785016a201436087ef101a195c298822f068e18823f7c79f0e121ed4361c227175e1fba15ac79f0f6a0ad440682270ae10ad63cf80b5100a195c15a87cb004e25043b4853118aa0b865248784856b195c3cf85bd0692131c3a78347056a17542f6862f05ca14f448742b58c321874298821505c21da205ac0b50f6a256c40688ef0ae102d6261856d0e1208f411f80b50f96009c4ad880d0bae23bc30288c715ca0bdc27a87cf056a09c446240b589860d24361880d0522195c05a88fe8d8723bc1e386c291ff0a4432b81650e9e23c620380c091df08941e38768903f175c2b8823d047e2ddc338881e8bf317dc2fc80c090930d84202884891c30a1c192890111bf102c2028bee91a711a43de48cf8162021c068489f80921eba3dec5d10b71155e2ab87bc912b172452a43058b9e0d7c182486784f6216635b84a681bf266413082630782037c0e886bc909719540db81dd04c210ec433482b97ee2412412c22504ce0374285857903461fc23d1cc27081a27a4172403f807e1e8a40fc03f1055201e01f89e68ffb00fc47f47f9807e234a3fac03f14791fc601f89808f7300fc3dc47ef807e233a000c03f000106ae01f81aa849700fc12547e9807e26823f0c03f10b11f3e01f8a62841700fc10547c7807e2db23cdc03f185d076601f81d88c4b00fc3124203807e080a3b2c03f169109be01f826e82d700fc0b54245807e09123a3c03f18f91cbe01f89848e4f00fc5ba46d9807e288a366c03f16951b2e01f8b188cd700fc335468b807e1a2a363c03f147d1af601f889483ff00fc0ff46b5807e2bc2352c03f14dd1a1e01f89ee85af00fc16b466d807e19b2341c03f0d691a0601f86cc8ce300fc3384673807e1a1a337c03f0d05011601f80448a8300fc34044a7807e1b1a241c03f0cdd0f7e01f86ca87bb00fc4ba4247807e091a1ecc03f0ce50d3e1a1846685230504148431d8392255a148cc530b6614d4148849886371e7c361872a801f17b42f585b5001e0b94208838281930d5406443198be62b5218bc3dd07be16e217cc71d00921d7a169c433053300fc36c86d70d7a1ad414c853e85a3246c22f42c1853e0ecc160403f807e0d3a157c6370b7102061d887c0807f02043fc803f0636))))) (q (q (q (ReplayFast.packedGroup 6 0x150c58e83e3081a10442048bf5089a106c2768779110629243b5875d0ba61be41d381f3179913b62f585cd011e16e40f784ed0c2a19122a1c5b10b6a0d84047828903de0e1410a822d081a104430a89430eba0b943b98c650ef2098c2ac85428e67194461d87330c35205e12686a0864b1cf438e875f021e1d84192854f14921d74335822d10b602922d6c41b084610341da86570692117a2a7c54f029208f45e88c450c650c965728abd042a216a0d8c10f07c61034208861515b22fd4524844d046a06c43bc403f876a2c7200fc75f0eee0be43b4871d0ec21c0439e8485021e089c00f875d007e17742e6832510fe25443028943037e074411c83ef08061dcc35e8985102d0c962ee83b50ebe089c3ba87610e020d7c21c83a3052a0a7c2df860304c6099c11c823700d207445bd86050ffa19bc20184fd0d05007e24283b5044e007c39e403f8eea1ddc3bc85d70b7a1d7c3b087010eba218411d890715362a7c57288c7134e18bc318866f07820bdc2a58682803f007c3b5835f0ba600fc42483251522102c5fa403f854e1dbc08784850ec21c0401f8cd50ee608d42d68779038717d432a88b8803f07f424283b5021e1cf43b08701070e21fc4a181bf03a21dcc1a48715130a1dbc2d68779048e173432a86f3005a007c0aa82a503860b224c2c349076a244c1528c9e81bf269c3618afd01bd260e32a8a7e9303174458e8411081226dc5fa497d84e222ba445c523190110c614b888b0726198434180970861240e204890292df103458e4891875e2242079c0f307c1248e23e84f292370c5c1f043658f7a01041b244cb8a1e1af20e1c481115e132c13881c292231a0c218490b88462bfa47fc3cf088123be20089e291a703a44364897875e0d7c2e58412867b01241b386a90679224e3268648904b118c2308349077120862228462903f0ed41a4846685b70b6c1a1846301fa11123fbc3490b1d125623c84948aa313542a847ef8846018464547eb845a1dea320c5290c3d016e211805b00c3108c03043ff8cda1b6a035c60f00d6186a025c13d0a6e08c402543b789ae13545a0400584ee12246088b050b4a11bc045836d000a0fb41ff868086d30db41ba835706b20da409b87e086431a0c64a431f881a1862180c3e70d790b66323834d0c990a0e2ac8b07087620520e1c349058506b64128b5680af015c3cf81c305b206b410a8586835b015c0e182d90f3e20240d387690e560c8440682910c3a186c29188a9112504ce2858229118d02d63a580571012069c0e1876903920edc23c83bd098a1fb447381430a7a055c2bc813109ea208202bc79f034e015c294880d03861da411287ef09ea0a0c180880f0b9a180c2ee8785049a182432483fb086d015e14180b500ae1fac400879f0602203c0d381c30ed21904264874b0f96071414b8133101a088c03f81ad12c6103a099c5cd197e08d4324831f026506b60d3864100ae200426487cb016a0a5c3cf87eb0602203c0e1876907c606b440682250c0a16842ee89bf0f0906b60e187690f3e069c3a581c505060c0440785cd0446186c4b18407018211ec2ac84f3035a191a320c2830602203c2e6879f034e070c3b489f10ab21904406822300fe1d2c0e28963112519063a5879f03861da411281c50b0f21fc39542838602203c0d385b30be61fbc50e864100ae200405a81a70b660c0440785f10be6030414187cb052e0b9c0e185e90bea21843c2880d0baa1fac2e6879f0ed21c243da874b0c0607142c382670d9214044cd8b7702161fce11b86bc8c83015c40080b5034e16cc180880f0be217cc06082830f960a5c3f5841b0c8218fc40587f30cc2050c2d286fa860f124c17f858e80af1e7c0e18769060e20341128301101e015c21c874b038a22643954307912e069c180880f00ae10f42e6881f187a030403f8141060d015e0d38301101e17343cf8057052201fc52787f70c921e1445dc23515b1015e405879f0602203c0e18769101a1d2c11285cd038a099c07f8cbf046a19242ea85f500ad225e180880f117610e444b48bb83861da43cf8c850e95225e0d3874b0602203c2e6879f03861da42c3880d0fee01fa2c3c1c5044a099c07f8cbf046a192c32485870baa2d6c231481f8b6e0d8c3f78a1c8fef172c203843911750c063cf8301016a070c3b487090f6a1d2c52d87850fee203411285d7118e14545e882028603069c3cf81c30ed214a4406822509ea231a15ac437112902d639581a7056a202c3a5879f034e070c3b487090f6a23bc180880f103e02d2180c1c30ed207140d387e702860c0450987ca860317240d3847906020a0c28e89810181069e0e18769100a069c3cf822511561d2a339c2251155069e395874b034e1e7a185c7f508a1069e402880b101a069c18581c30ed207141118899016a203c30785c9112a10dc48d830117561f2a0d3c1c30ed21cac3a5879f038a069c08e8ac4834f070c3b4874b0f3e071440281390ce61f2c235830b0692069c4078897054a25e427a851110ae20342e688bf08a6101c45dc40f1215225e1a483b30872172c22f8b0707c61b144068893880e103c06046c58a220b861128608834f1cac402830b0ada070c3b48bcb101a25bc17083470bd623c20d2c1a7034a1b144be4857964a057a3f1c21f10ad19ce40281c30ed21e7c3a58bab0e55) (q (ReplayFast.packedGroup 6 0x16420bdcc53063d052e2358bdb039a141c47d8a650afe04dc199835c81c7038c471826681c72574071874c825b08b409740e380f20a9c15180e30b9610e43a5811f875e21ca071c0790e961d6c1d7835f116e25bc3ac40cd8e560ebc396407b89fe144c341407999be08240dd8223022e16fc64e818304ea09a4673846b023e04b463b80e901c6113c1548a17094201e447d84ff0d061bb45424079826e05ec0a58789019a1a6403c807b06ee1a0a08fc5bf08d605fc08f83c0825b11ac2df801d030609a410481bb0396120c34d8117193a04b413a83930d7904b623585bf003a08240e581bb0ce21b7c08b8c9d0306285c5ed84a3055204b4227862b08650f0615484a0872713fc47d8137029505fe0bf845085ab107c4fd412d8306339c08f826502f2098a08fc5bf07260b54235801d07821a6c08f868d0c56189c226844f07860aa42d58a17025a016a08fc5bf08d6108408f844d089e0f141e182a90b5604b450b43c18dde1b1c2a9439397be0cc40bfc3c1089d047e074817f089d042e085811f0cdd05fe154805a82f305fc0bc88fa86bb16fc14b84a10342007402d87890d3a0d74022839301ce013a0c1c46b091a04e40c1811d0e3511be0d18cfa830711ac244848d030605f413343698a2613fc13b8a4706d111062e4855b13e1045608a87a50c261854047888f077716dc0a08888822b182c30a82150fd6023c08a800f0882003c1dd8799144a1d021ddc4811182003c28387970e0a0a9c4bf87a10b8223ec2458a5d0b4a11bc3a080691412061c17a872102c62c5c028411589021ea454c86571182178c27087a1084616f453d8afb181a045414484230bc616f43cb838306a61c841c886dd0e821fbc33541158e0a1e6408a86710dea13b413883bb070913b624087b70aa2123a270c35f0ba60e0c51385b8839f073c47a44dd8b6a0a241c144db8a1a15da265c5eb17c112762f782910f1511060f4874087b70fec4a9437d88160df207bc3db01ee1102248c35f075e0dfa209c6550f010e9e1da884886ef137426d424f82ae0be4098867503de1a0c0428a5883af01540eb811f066a093c0b04185823e061217cc02b02b90afe34f8609175e2dec26542b989122c142358554849717642ed84a683db16941ac84e1049505161fe814483630a44413409f813e154a0c7c5f51305027e0d1819b04c1016e25084a50342052a00fc09f177e01344c3400f8e7a003c3b1871d003e1ddc3af805b0e2a1d8438086c30e2a08f411f80270eea16f43b08701044e043c2428b7b05be269c4638ae504ce24ec05484030d82021c3e787f90c4a0e3431e405b801e1d8c38e875f003e1ddc3808779044e043c02d823303fa1cf413387150187066401381d10de6091a02dc71d0ebe043c2e6800f0ec6007c3bb873d004e1c5449d80a9046a021404881ef03f604c450a401f8ebe007c2f485ef0ef21d7411d89510e39007e007876305f21da43af801f0b620d841af82a10e7a1c7401380c3031e04c40f68b2d02b61de43b986170286016c49282be831f1c7439e875f021e24ec04281ef042a08b44a1875d0ee6185c0d8805b0cfe1de2061c2f90ed2007c1af876b0b620d4c3af800f0ec6030c0c7876f052e1d8439e871d17b6050c0a48147072602440fd866b046a2a4a0c7c2f90ed2007c1b085b70282222c444401f8ebe0be43b4800f0ec6030c00f8779031e16bc2e885d30ed60a5c38e8a490eba08b439e802705620acc13882e905721dbc1bb83e3110a10321bbc641099e28b215cc70108d62f6c4978b41028e1dcc2a586cb009e108c32b812e831f1c7417c87690b721d7c007801f0ef2063c15c8a490eba050419242bf88222fd215cc49d0ebe11fc1718a490eba08b446c405b8ad2016a0c7c981104e023c4e1876f070609c462d805a803f17342dc8469003e063c4c08827011e270c3b7838304e20eec3298c35063d063e38e801f021e01641dd808f163a2d0c1f18411089a2fd465a841b09d901662e685b9081a194c18f808f139a12441c1401f8b9a1d8c00f82a30e3a01641d7841280b3023c1c3818f00b207b60988b2d03d60ae20c7c10f03de1cf410a893f004e1a7c4b18263010e02a437981bf0c49007e2e685b908d2007a061c7750b7616742de85bf0b821de43b5835f003f2604413808f13861dbc38e838304e2316c24489f309ea19fc0618772801f0be43b48775003e003c2df85c10ed60d7c1d8898080b729243ae400f8ebe0be43b4801f00b607ac0f681310e7a1c7415f877906f204741bb800f116617ec30b861f07c610445fa84d3031e1d845d3888308a2315c3b5835f072d003e144800e86ef1d7c3bc806914660ddc11d85ef0eb90de620683b516d10dde034856d0ebe22645518a330c3a186c60d8235081227cc4e28bf4857f1cf408782b912862a9c4f982350dc62f344ce851a857317a4399877280b71d7c17c8769003e1cf438e810f074e0ed402d83250eba27cc63289430ef21dcc15c836106ee185c33f42b98bd2023c328873d074e0ed41bc867f00fe147c2dc8383057211fc15f8782864b08b443e405b85f21da43af871d003e1cf41d383b10ed60ed408782a70ec217442e6877908460c940a3847300b6128c485884d062a113c2a587f486f31044204837917ea07bc11686150eba254463282350ef217344d543a7821e) (ReplayFast.packedGroup 6 0x53e32987390b161c82017c0130e4a170439685bd0e7616fc2ce85bb0b6616dc23c8731005e07dc0a781f30c9e22e4257865307461ce40668277170507ce2de873b0b7616fc2e0872d005e07dc390814f0b6e16cc11a824d0e3e07cc1d6871b095e2e7c322821b113507de2db85b3096612c45ea414f805e16fc23c85b30b7a1cec2dd814f03e607dc257864e805f16fc23c85c10e5a16f439d8439005e053c1d081f78e42004c392856d0b7e1c6c268826d0975053e2de873b0e4216fc50f88f90e3e08d405acad30e3500be2df871b0b821cb42de873b08fa10f4172843908f21cc42db802f011e0a3c1c184110e721064390402f8b7e12cc00985b70b821cb42dd83bd03ee0ea2009c5c10e5a16f439d85bf0b760a7c165814f002616cc2db847d096212ac05a843f087a014c172802f050a0b1205ac36b03f2193a009c5bf0b821cb400983050b7616f439d82cb016a0b2439581430e36167c2cd80550e622ab439c872103a623540ab800f026208c40f78085145d0b260a7829f07661bc40fc82fb0c9e00bc1a584ad0591004e05a85bf0596053c2dd85bd0e761704396841b087210fc21e8053120a1cac1b2801280ab0504262892c80271c6c02a8011002607bc390821503a6258a02ac02f00aa0b2c0a185bf0b821cb438d829f054e1c8c161832706820b94269872103a60be422586790db102d62df82cb029e16f439d85c10e5a0a7c2cd85b50bd217c42f9873905ca0a141cc88e7098a1cc41cd8439087e18e4029802f06820b0c1d88aad01690e6e2dd85bf0b821cb414f859b060a0e8c3958aad07650e662f885f305ca0a142da814f053e12b431f836b05f600bc162c34105890b2e2de873b0e42170439685bf0b760a7c16584c10b6616dc1cc81fb0c9e106c21c839b0f8212a6446872a873316ec2df85c10e5a0a7c2de873b0e4221bc38d82350c9a12f417281f30ffd0b2e16585bf0b7a1cec2e0872d0e361c8414f886f095215941cc82350c9a280c25ec02f0b7e1704396829f06820a1416183b3022e2a9a1ccc7210b7607ec17d802f08ee0b941a0828505860ecc1cc85b90e920c8e2f48738859716ec2df85bd0e761704396871b0e42074c3f68731053e21bc25e84bb0b6616dc29e85650a3614b40fd82fb005e0c8c21e839b05950c8e2df829f0ada16ec32483a307661194191857d001e0c9c118812b058914b632181f306d5146e09d8c61001e0c9c28389f48a1b09e44d68bc28227044c38f823b15b200fa089c6a90226031a184c117193a1c6a089c03f0226045c4ae871a8227088c08982190e3d044e35480c78b8a003a02fc113001d00fe02f80c7001e00fc39c86a90436044e2e2871e80bf00fc39c872300be037e2eb8bd1047a15c202fc03f0e72231c02f826304761c7c38d80c7001e00fc39c86a90dfa1c8c06f8a8f0e61017e01f87390bae18141f788c705ee031c00786fd0e46040c08986bd09fa135402f8730818f00fc39c8225118e145437e87230e362bf4101403f8d5200fc2da80c70a1a023c184450d807e17bc38f823b0a1a0cac007450d807e17bc38f86a9081a08c431082190a1a195c39a450d807e17bc38f823b18fd13c623c87bc807f1aa4206803f078a15a41188948807f1aa4206803f0e620ccc39a84f50a6e003c0e685790a8a1aa401f873108f21ef41dd8361186513b61b087bc8667195c0b2403f8d52103401f87350cae0c7c298800f11d624dc38f432b8d921c6a01fc03f0d520d9c0f4871a807f003c11886a9001e0f14293840d19d60b941b084f5065600fc392432b8d520d84206832b1636240a195c3bf0d520d9c37e8723019a13b42d0846d066615e42bf854906550cce0e9871a865713c4195833313821f1c31844ed8d5212241388915011e1aa2270ca11001d11c63c6800e81bf13f428784f1044e037a215c5d3023d10961f1861515ad1086118800e80bf05dc35484f10c5e08ec02f808f12bd10661fd8117044e1bf43918cd704ce06fc46982be87ff14b400743c5881a187a0cdc57f033615da1e1c5bf10b90f06208867e872b15141978335065a0b541ca8aff0c6618b40a485a10b46177c3b284a10d060b6459343958a8a0cbc19a832d0846109c3458471141e2c7c2a3437d85120df21c9c30d05c90dde024873086bb1cb4024880086b70a44450433b88e22f5a16cc42519550b061f3856f04f90a0e3d383ff1555006604d80190d2211cc0a386bf083109fe2398147174907b613b81ed06d909b629e8b3e83072ddc180417f975e1af20bec43b110d05e62ac82d90a420a0a04fc349098e0b0204bc26910b209fa02dc46b091a0a5c31a8bdb08d604dc09c82970b7e12840d0801d00b60d7434e826d0c2201140738660805311ac0e28029026e05f4244846b17b609a41ae4029915e05fc13a8269037607340e2829708d616fc00e84a111f605e415984ff030600a404b89c1013e1a34376842b00f5025e14b8661072a0d6c04b86bc830713fc13a82690cea19dc03d8aaf06b619820bfc079039a09d419d86cf0d561b4413481bb052e11ac2df801d094223ec3e784ff00f6154c21585e1047e18c20a5c46b01c625745ed82670396052c09b817d14ca0d720a5c5bf04ce06dc071895d08d60a5c2508079090223ec48784f5029605fc32b87588297038c4ae814b0ea905fe29e82a7099a))) (q (q (ReplayFast.packedGroup 6 0x5dc0b841918322003a147c539001d0a1629d800e832b0654007423382ee08ca136c521001d093e299800e846314c4007422f8a6e003a115c22f001d087e115800e827704ec00741f388f201520ebc1d70e69077e2e587e4838f00840e341d7901201243d441b5836a159a0c1c3af114905f61ad800e817b107c5448a59017a11320bcc5bd16e105962ef8a6c82c3194c4768545101d04fe2ee82210ae6180c30284d508060c82085c23107a21874203896681c714a418f40d98ece113a06ac4f50a6e01a42bc4045808a2bca066c08d159e0dbc34483ed0d0d0326206835f0ed902de33886d48133044c39040438d4a19ba017c02f0e4100fe28389f6805f00f438d802f0e6a074c565803d022e1c6c017873503a6044c39d85e90dfa1c8c38f822d049a1b8c01f800f139e236c42781d702c20cbc39280430e56223420d89dd0a7a159c2bc88c30e6213dc55380e9049e067c1234043801e0c94663818d0ad100be089873b0ca200fc017800e807f321401ec03f005a183c39d80430e6a02dc00780c9042a1c84116871f0b9a036445c8649086e106c0e685fb019a08e411b803d06ce1e8c38d81e90e6100f639b872d0dfa1cac534826701fe1d1c347809901aa00f206cc235019b010c39a80b7001e032439081cd15a1032605b800f007e00b4307873b00861cd430d861d025e0d1c39584e50e42073406682350b9a191421c80c8819b00fc016873b0c1e186c30e834709ca22b2064c0c90e5902de01f802d0c1e1cec1e882310a4e204201fc653007d01d621a84608087004c01fc73b005b00fc39040138cae17a40168013068e147c2ac890d0b2201d422a81a500a6095432540138bd2195c30e8737016e14bc28f82e5086e0334390865708be17a40b287310b9a004c3248725076a010c39540cd8a5e147c17284370bd2195c2c28854816f195c45f402d8cae00b405b851f117d02de2e686570bd200b42c08657005a10dc172852f117d00b61a385590bd2195c2e68179005a191a02dc21504ce06dc212404382261cec126871f046a0d9c38d872b042a2bd439c82310d92003a01cc5f5041e23cc05b856700a600e409f402f8a620f42016c00f0e42093438f82350655004e009824d00861c7a009c0130e7200bc016872100f2003c29885e90b9a1924323841b0a7a15641e182970e5a10f417283c10951010e01788bb0e41004e0178013049a016a009c02f005a010c288800f0026016e5cd871e8027004c2e6802d054e11ac24085f51326192429e855f0ab2128c1e18143052e07ec39682fb087a0b9426681de80871734235848917361c7c2fa89930c9214f420d83c30552010a017c5cd005a00bc39c80d900b617d42f885f30e3e0b9406684f50a661f8c00740cd8b9a00b406c805b0be217cc17283430bea1c7c2ea802f0e721c8410d86050c061444007817d07c6117c325853d07860a5c20080cc81b300bc39c802d054e093438f87210bba086c30184f50c9a0d3412a84810c06144400781dd099a18ea02dc647117214f402d872c805f00b42f480d9063e1cac13b802e81b31c842f4802d0b9a14c428f852f001e0b9421b84070c921914126853d0b0a27cc23180ff01c6016e14b83c2805f0f4433f800f080e103c02d82e508261cb2016c5cd0ab600b438f802f0e72042c2d985f10be60b9438d81f30e620364299800f043e22aa06cc5f10be60b9439082e70e36177437e87230436180c27e8511001e2a6c30280d906862ddc217830081b3165440a884b01b2060a0f9c4c3027b14ac183410b8b9a00b438f802f0e72177441c845b0e42086c4388721043629fc11a88390bba156c37e872308821c6c261860304c61cc428784fd0a22003c40a8a9b0c0a0d3408583e70d0500be2e6802d0e3e17a444a8721027a0adc398871b005e13d4298851f0a5e003c172813907ae0e5a09ec55b180633a4017c83b046a1c6c36483d1001d004e2dd85bd0b7e170439d872d00261cd42ad802f0e72194460181f30e4a04f4395835f0e160b9429783c083e7156c3288c030bd2131c45e8c09088104f62de873b0bd216fc2e0872d029e0fd44ad88510e6100be390802f0e5616fc2e0872d00261cd42de873b0ab61c6c0f984130caa04f451a8c03046a193438f82e50d9207e64dc800e83e717ec4c887de827b195421c864a805f004c39a85c10e5a16f439d85bf005e16cc09e814f8caa10e444a413d8e921c8205ac35f010100be2de873b0b821cb41af8bd90e3e08842dd85bf0e1611dc17280130e6a0d9c2cd802f1316195406687dc805f16f439d85c10e5a166c21c8c6b0e41004e2e0872d0b7a1cec0098725016a106c21c832f005e010c39c40ed827a003a017c5bd0e76170439680b50872106c01785bf0bd22414395888d0e4102d62de873b01da08d4126871f016a1c82076c5c10e5a16f439d859b0b761c6c0a789dd0c9e192c61b871f0b6a17a42f882e50e7207cc390821b03f21cac06680ec83f30d9c0fbc60512860f8c45841f38ada11920a7c71b00261c9429e814f167e1c820a7c5bd0e7616fc2b2802f0b821cb42cd85bb029e12d40fd8721073e0bec1ce82af0c920c8c32480730bea0f8c515871e829f16f439d85bf0ac2159438d85c10e5a166c2dd88970e56053c32485b50bea17a42f983ad0e3e1ce417282fb068a1c8410d8b5b0755) (ReplayFast.packedGroup 6 0x100c072c23f0f3501fe126818f10c621fa02ec10f0e8a121437f87430b7e0a8c1338263039606ec5c68b7b00b6012c123889701d203945c5874c80b71f1c28a88c6801b0034094805b0e3601744a8405b86d21d2c02d800d00fe04a4206865712ea1d4421081830e8a085438d810f0295060e32b8659078504a60fe800d08421d54599871a80ff003421081fd0e3601fc599875480ff016c1b4874b0e36043c1da8745001a103421082150cae25d43a8814b0e36043c131805d949208d441d804a801b1d6400687150e35003638d823b0096016c37f87430eb208e411b821500fe1d343f887550caa08d42e689cb12f613d42ee860507c607f411983690e96043c43f81b703b2017405480ab012202140fd81eb028624d40c8800d07060e142db85b5076a12644c1874517b61d4203fc23b00961d6402d83690e960d7c21c81830e360244087842f010a029202dc05b0eb201e6242871a80b710cc02582150842016c3a8807f0e8a01e44b188630e2220ea03fc5e9022e1bfc1538963039606ec43181cd0ca21c3466f8671046a1b542e68649083604a202dc4210866012c08b83690e9608544b188630ca201fc294805b0ab20f02219c215131a1d644328420885f0da43a58491084b0f8c16243698e82012438d400586d200121fbc2b500950d6e60d8a6681272b342078407043a25dc30d407586521af2035c40700e9012e3ad804b108e1ebc1ad873a80971cec049884100d61ebc024880f079a012a035c06b0f5d062e0c5893e80d70fdc03587db0eb620cc39d809310822cb40988139084207bc20ec08515cd0fde39d88470f5e1d6c1adc09305be2102035c7af106601ac40780490e75069e1ad81a680d71d6c39d809310820f9c39d8093108201ac423850312f6031c3ca406b8e76024c210806b15460ed420686590c3e0e2c157865f17dd05660ac8b95066d0f9e0e48507027223ec2bc836d8a0e04e446a8b0f0a2e24f4271814c858b088445a42b782760b1201cc2c90bea173415b820f102e00e449041ad839a06b21abc08f09210cf6329831e831b063410b42b984f60ae2198c35f14990c1e1a1839885af144c3f042d58bca1b82000c6dd14f224f40f28147026a0d5c4a282f314160004167c51905ae1b9a0cbc5bf0a8a2f1c1ca82d5029215f447281d502a613dc28286cd0de61af2022c331158e255c0cb8044834f08c4210861b02fa0b3c0d3833d0e420c1c11884210c3605f416781a7067a17ac30785b509c20f8c3d583470f2e1dec2de8959011a04443cc8243014a2584502844d012200643d0841b06d50c1e11884210c3605f416781a7067a1d02167c2310842186c2f585ed18721382096c1390a2208a449540c3810e2782049c60d0f8a15b4061812d07ce024c167836d108e108444f880f07f20c1c419845118ae0ba424783e9826221f21b6c3e70126030c1fb845105da0ba43048601042a168c1b6880f060e2d6441943e7825a227c40783e907ce211a1f4c4d3084208c4618861f11920dda1f3c89f101e030c2ec83e710660fec4a743e781860c1c10a898a8127227c0494307825a023c18340938186203c04984850f5d059e073843281b30ec462840938f8a15b4061812d02ce0b5c373866d0db61d6c38c88470a32012c419893d0fc2021c0718a0d127602943fa809301b1059e09680c307d2211c1f38b7d089a107440e842f0ba608540b3875a87d304b4061875b0842227c40783e9109a20742e9816782ce062e042837682cf0d7c49d89a307621f6a096c0c30eb632143d740e3812a021c05240c38eb6038c42380c308821eba071c0c3085e1d6c3e287190cae183c09680e3063e04bc3ca883309ea14bc28f82150f5e04e45f783bf038a097c504818b030e08e411b866f006a059c34140c3885e030c4238657057f183c210812e81871ebc3ad822704ce06fc5728b7b0e2a08d421780c3103a174c2128833175e0afc54f849f0f2a021410f84910592237a212c42f075e1d6c212834b0fb60a8c013879c81871d6c0df8845044e2b945bd87150f8a1c642b683870b82030c12386710bba04fc302860308061a0427e84d7106626141a58b410fb5030e11a875b0e322a7c07280e9093e1e540618391010a087c3ed835305920ed446f837e857f089c3e28719057e100c5744441844a2572217c89f101d008e0cc893b0156127c01181d8884b0ed41a484c9050e327c1d388e112022fbc152852b10690f5e33887e88783188c5fd83c105c90f4639c804910190f1e39280490f950f0e18f882919d10ef6042893a875714d420788be8753101c52143a381b600621acc35901160dba1d0c21f0ef50e7e076822f093105de0bb8804873b10841cdc08f06ef04ec0f7417786ee1e92085c40b1485003e085800e807300e4007401f82ee007a08ac17702290e6640a800e871733ac0074365961a003a035c06b001d0d6e64b800e8097012c007431b82ee0c6a1a5c3c7001d0d160bb8860868305dc460432b8716003a192c5fd001d0226044800e86471b940074217842e003a146c28d001d0c863e4800e860f257c00743018a9a003a17dc8dd001d0be64e3800e80d305dc03442cb8d62003a0eec1dd001d0b264e7800e858b262400742b791b6003a0b7c16f001d0abe293800e85531494007418d831a003a0f0c17703c105ce0bb817282e3)) (q (ReplayFast.packedGroup 6 0x5a056c22d0a0a15fc17582ef002204c40f78085021e099405680ce82bf01dc08c8785101a08b402b862300161aa440285ef0e1204745518a330ada08d411e823f179a08340af802105ce0c5417482ed0022108c2448139100211a416585d3062d057e11680570bde114422783e3084615a45aa880109ea08c42c185d312f20b32010c021026207bc0428b31157a02da010c95702be008405b407782321e14406822d00ae002c35488050bde1c240e981c5037e07440eb88ed0462047430f83e3110631c422885410d9e063c00880770671063e098815513c901de013893b015201dc312401185d20bb4247400b901a04643c280570c46002c55180110307088c18d4011845a0c8c1a3840702de2362005c1190f0a20341168057000214a40a081ef0016004408b849b0b1a32740ca4119822607f43a5880d0f0a08ec02b811904321e1208cc26110d2074c47641078f0a08ec2f1821b0c0a0f8c10386a900ae188c2fd865b0ada1e1410d823b0f6a1c2413180df0232041c0ec82608047075c02b86550096044c0eb810f0002203411380570caa012c3da87090e2a099c0c187cb0046021419083d51009060e0eb8001101a015c32a804b03062014354804b0f6a1c241ea418383ae132414582f882f71954025406b874e0ed414384c912020b940c985b700d5049e1d8835f098e0c1414f87d30836024422780a9064e26d207ac439009502f61f280bc81df2eac3d54005809620f460c800518b103ae41e8047009630641a683990b3213342ad40b7816e0ce2064c2a906c902e60e1882d0ba202e40478289122902e609281c30b5a16f405c8909136e0a5465740b999d200040e182e5082215a451d878a815f0d842f687bc813b175c57d409580021f62038c3e314e501ae2058918809b102c172402d88e6049a007c3d10f5900362b6807f183100162f982b48003195c00084070bda23ac002843506c60f842e98317001a003c075809d01ea01ac0fd83b3054612ca007c8eb017100362e983ad013a02e2002c03d000217b432b84070c3213d430e81a7001e012c03f85bd12ea0efc00281c300ae1dc43f587a10bc6003420d882501fe0d54382808d06820dc45d482d501c6063a006c03d000a195c000840712ea003c02580570ee201fc2f6861d0fd61e841aa85e30e0a02340e1861909ea069c2de83bf072202541a0894504f209bc5d485aa800b00f432b8001080e17b430e861909ea23ac0d3800f12ea012c00287a514921e2a002c04b00fe0854002810f04ce0714006400586c217b41a0839680030004002865700e2069c0f0804d02410016000800f19d2195c002840d02f60d0c2338463075e1114026804703c21382000c0010cae003c0258ce9000a05ec1a18599081a165401684ad0c420c7c2f781a9034e017405780ff0192085447c8091110230143cc40c981de095a057c657001e33a4002840d000205ec1a185990b2a12b42338463075e0b6c22280fb11f10016007804b015e070c32b800505ca0d1c02b8771007a195c0d380af011a03243cc827706822512064c657034e0d0c000800f098e163c2cc855d01920ecc0f0804700e22082064c34305a20d3a002c6570bd61864007804b0cae02bc02b87710386195c1f1800103061e643828797000a069a000c001015f195c148800f009625d41a3847b081a0f8c02b877100661e8401685d30b720d4c351403387c62e3c0164001801e195c0c883490002103440f83b50eda117c06485a68003195c0d3800f009601fc2de85fb0ada070c02b87710f2e1c140c48033068e188430c87eb0baa01741a0803d11f613fc00980008067003c025865700ae1dc40e1800f0096195c2f5861b0fd618641f184d30e0a1e5c03f81a7007a08542de808d015e179c1ba86a304f216a4340819d006619c20d4c659063d064632b800f03220b942978343099a06a20c8c65705ba147c0bd8057001e012c32b851f05ba05ec0e187710f321d040c881a683871e943b88804834b0d0c172400188d625e400081e705ad064609c8cb68307195c0c1418f84ee09e40ff41838692131c3a7413788da13fc2454013811a179a007c013001e103c33f40598e8201243a540138a5e003e00780130bd2195c1728437080e01cc02c400f8026003c21b8c09001e114c33f40598b9a224a007c0590bd2195c44a81370026052c00788bf09ea25c202cc059009200f202cc0130cae01641e0805680b317a432b8895002614bc17285e900ae0d8402c414b880e103c5214137802617a432b833307560ea2009c5e90cae1564009885480df0f1c3cc40138bd2147c19e85590826195c21d814b121a16540d2805300de060c229818f06e613cc152847b099a0b0c1388057026e004c1aa808d06e1063e21d86570ab2147c0a585950bd206941cc8a3502e1060e28f867e8297147c22a867e826f0d9c32b85e903be04a61ae87a080d3071403487a880ff04943d540798eb201e43a0405d8eae0036006874080b72dec5c685110d8a180c20185a110ce1222006c05d001a1cfc1168759043e0da43a582150dfe1d0c38d8485021e1c541818267171a2dec3aa81cb00b61d344c280e30ea2144445383df026e19a202dc23500b6070c025405d801a1cfc1168759043e0da43a582150e361cfc37f8743090a043c02e807f0096269c2b8826707de) (ReplayFast.packedGroup 6 0x9ec247848d09ae146217ec7c30e2e047417e823d047e0c04211844f062a0c3401081d1016d008608e8267042a0082186c23f047a04942de819703a60cd45298a1913361f1a180c3010fb10bf608e87d90f862a4c55382fd060302d440d42fd824a16f465e842305fa233214dc15d0eb21ce4418802712820a6c170c0c70f250a6e524873880c7018c27a83e31391002e024800a80c70dcc031896b07260c04136800109ea0edc14d838b09ea0f8c1708970853700341a4817b0b2e06dc27382410972050c1368001061a0a6c418430d84da13a4000817b09ea0f8c30483ab06890c061c9826d000225ac00684f507c6131c4b8830105c21d62180c2e10715016e3ac87510e821d0c114805a85df07fc12982b8801b00341ca896a80c70f3c1e98330801b0004006830d00c60b8c20b4063861a03ec1b982e5079e0cc2006c00d000205ec18684f5080a0f041c887d900c60c0441884e909ca04e41d4881b0b8225e412082ef059a050c20d815b1472123c1558996875303d410382cc87230ea4202830d07210f06202830d07220ede1b483a984520f8c27a860886d300043ac411f81ea081c08f400d861a00341d48bf109d2139403f8369064707fc19143ab84820c8a1b4c00110860ea462c87ab044a13d41f183690f210ea603f839587a60f3c1b98330872309b4172438b92f220c21c2c24105710dce2728583061a13d41f1800105ca101402b800f06e61c840468bb086e713d41f182270c110d0e04c804906850da62ee860686ab1cdc02487aa868727243d6433d82f603ec1fb82e4866305ec0ff82cc81f708ac10d82e481e703ec07942fd889e0c542ef87f485a30cc4168830483ef104459d894c806b144c1fc803504ea0bf2021c7a900021eb201fc35f075e081c07a81f70ded004609c85bd038e141c4ff81c911aa00fc494893d00220cdc46b86d315022b6c334401394ea02340098acf0486010a019c89d07c6117422b8033011a1e841b785cf053e33920b7c4c70fed02260b782e30112332c1064333852e0ac2196c0c103690c8e01182b88643008c18781af04190c6e0c28488861f07ec011804a85a303ec1684303804e2c2c49d42ff8b7232a410742ef88fa0a2c16684c101ea0a82175c18303b10b9e1148938836b0b340da82ca83c30a5c29f81e085bb09b41cc42d7876a11642ca82d70b310b6e29e825708d6064216bc4cd04ad0b56311844685a3188c221404b8c9e012a166c64500950b2e324804a8573191c02542b58c96012a14ac43b00950a2e2b0804a8507158c025425384a6012a12ac255009509fe21e804a84ef10fc02542658ab2012a12bc55b00950936328804a84831724025422b8be6012a10dc5f10095081e2e5804a83ff173402541fb8bea012a0fbc3b110f107ae2f4804a83cf2a8414141e18b8e10c2028cc8300a1077e11387f083b3169439741cd8b860e520e1c5bd0c5906a61fe850c8053072c014411586ce04520cec5c1076d06562df84a28323171c5a0418584d2219a0c1c5c304fd05862eb862e809f1704027415f8986155a08cc5eb0231032623d80c882bb1dc4005414f80161e7a095c9ed097e200a08cc523196103b600081d681bf06fc11b825e81a30ba43e740c1886e012a056c35f133d01de208838a80ab194c02540398bc616f458782410c5d005e05980d08017015400b800b009602b401c80770f0a03045cd880c8183015c3c2800b0096194410c874b03ae074c2c340ad83061d2a03bc07700aa005c005804b0f6a1c2402b86550ca6075c40681ad0073087c126803880ef002c02580570caa194c40687850bba089c0eb87b50e12180c27c85090ae61ee4678870d0fe5015600b847900aa002c02580c100ee02b440640778f960304005804b002e01dc06f81d70e961cac1138943173e03740e9802715ca05740b4819f100d037e41b814f054103063a5801708f203042618a1d190a0ffa060c1d703a6082402b8465002e11e4076839f084204aa03bc0170016012c14885f10be6015c060863700ee11943f384c30a56050c24a88c502620bfc2c981b702ae1d2a03bc80b0016012c2fa80570caa075c00b8291101a089c2ea81f70e95005e00b880500ee075c3a580df0ce6203206fc00b01be012a03bc74b002e2014283800b128e04e447d836c802f1cac402800b0096005c406807701bf194402b4077901a002c0258077015b194c02b4077901a075c03b80df045608d4561816f0016012c2f482fb015a07f4384874b03a6277c0838247033e068c0ab8579026213d42b48729123e0c3c5258194820f03a4065849e81bf0474553874a815b061447b83e309ea085a03bc80d00ee13d4005804b00ae194c08e87850bd2108430f83e308a215d410c889880ef002c02580570ca61e14384874b11ee074c519857f0af226a411c8237065a150433886b30dea0ae200bc01703ae089c52b874a80470934025401780ae002c02584850ca9002e00582270bae1ed4384874b01be180c30282f70406002c2fd81250c46015c32d856d0cba008c083400b8e96203408c87850bde002c4028057045a01dc0af88f103d2005c2bf857d09ea14f40b0861f068e05bc4914017901a04643c2800b100a17bc116815f11e207a409d880d02321e1400588050d5201dc2f7822d02be23c405681ef010a043c1328b4f047e)))) (q (q (ReplayFast.packedGroup 6 0x11ac075853d04ca01340c887d6809b0ed41a4804d00cd03ae0ff805301d504ae11a825e80cf1f74401845e80a7094c12a8053069a07c40608282809b0304026806681f3009c3328a1281d70ae415a822b04360a5462c830705c900160038c19107a07fc002825702de023c07c825504a60774075805281f3001c15c82b5043609b4095408b85be1cda041c53d036d01b63be87030d7900ae2018082800f014405f814f00920794036873502f600ac028814f009202fc036873503ca089c200885f078e0d240bd820701ea0ecc00380ff19aa08d443d82ca8057089c200885f00921bf4391835d12c226cc3028609011609e424385db0bba176412587e10e3e19dc34f802b02b606dc0a3825680db012403681e481e703d410381fb00460b2a078c7d903d6108430d861d080e137a036c227080213ba028c0bf00da1eb40f5805500021ea4049806901e2053c206812f042a1fac01e8357017e141c09c87ab0f2e1c143d089710b82096c50481871472145c24782f5127a058c2d2827b00a21adc55740f180021ea402a80930a0e01a409c81eb0f2e00f44a589790f32090407887a101ea0ea414f83b305960a2c1d2814b01f20a6a078c139011a251413c850712f2252c4b083ed06da2b3c3528c210af5024e210809280db02fc036817b045901b605f87210442053c382823d007e1e8403683e308060fbc0798349103e03fc071826f15f2019c1da845e80cf207c1a480f10242030403381f104ca0b94144824f062503ce05f87210442053c11e803f0f4201b41f787050f32069401381390a22145c061848f127a1c9a01fc0f5007e0d7c1d787dd04c20b94115840501e60a6e23080730241098610d8265075101b611e80bf0e4208840a7812d04c206941da8349103e117c07880c1024201b40f8825705120a9416141f185ba07e417241a5817e1c84110814f047a1e841308799054207c413682db06620a0c115821b03490a0e19882b50456086c12a829a84db0a5406081dd05ae09b414141f18f32009c0f8841b08be118419380ff0c7a0e3405441f18f32023c0ff89ed06fe232c1a9866104ae13040f882b885370e64141c24f05c90986205840505ca086c132833104ca0a5422a82dc847b02fc116c7a90a061c84110814f03d229c4063877a8443100404687530f5205ec4b087a101ea081c3cb870503da1e641d987530f5225843d087970e0a07b43cc83490427001c07f80a506de0244474420d84421dea102c28305dd03be05f80ef0fad079601e8738836f07ec19141af80460b2207bc0f70641006600c836a817f02fc3d2418d83f60ad410682cb035e090205fc731021e02fc111895d0ea105de047897e817f05dc05f80c70f1502fe398818d017e204c2ee818d090a05dc1d7835f044e2d6c58e40bf831a17744178485021e089c3a881770f761c3c2e0887f12a2250c30281b7037e074411d8239105a2acc1f1840307de120c35e860309ae136407184f50cd2079404785ab040a0d4c05f82bd12761f420c6c177011e20c401081a7105a10840f5873102ee043c03b81ef0d26250c5538219046a1e2c1648ac30e5206320d3c24d034d0846088844c81370444441402d813619a414b8147005a056a107c4c9050e0be20fbc257059900d619480348357095c15c4113896e0ea415040478426011c05d40b78c3607dc310407b85d20612010c07b0042083c05b8113198610840d5814306ed06ae3bf8ad9043200045cf87d482270aec08940b780f6083c0ae80b7018e088c66f826100020dea05bc07b1986031c0ae407b8042083c0ae808f016e044c087822d03de04c409d822300f625743a2407b8446043c5608c9d00c21d0c3a882670002072c5d3807a816f08ec0ae83670efe1cfc381877d028602dc2108c9d022e000414d4143883a044a05bc23503de04c4089810f004e2b1c4ab893b0152050c0e88087012223e436381470cd101ee11f823d0cde01ec09b848f04ea1f1a010c20f00420d12030c10f079a32743aa4021841e0bf408982a702ba047456080210846220c227831507c6065c30e861f154a15b4118820919be01840dd823f016d065e04784dc8043044c0ae80210bde17ac2f682e508220a0408dca490f0d00860898a49022604740ae802101721d3408d8786824b0d841cb411b993a031a05cc3b110560844168402180420bf4153815d0172044c092811d15820d9c2de8c890e9a1e1c0cb808f03de04c447d88af09ea0bcc13d85690d5a0f8c368845102360ce205cc113023a0a9c1d8835f066a021405580b90412337c11f81aa81730d7c089811d0ba6268c1f18a010c3e08c4552402182ba0c343a88113068a02e42a7811d06e620b438782fd02ba16b451d8883089e0c5424e83e30c3e08c40e28a33047e008205cc11d06e620b40ae84c7024e02e21b9c56d154e2a9411a823b093a15ac3c5434582ba023c1bc430d816a204a05cc0b910250bf608982150842220402e429b8f1607a43c7420f85361f643ac883102ba1ce417e83b5061a083c411881a866b07bc1c0813112f90c361b381e914920b82107c739041e1fec39c875912a20c32107c7d90eb21ce417e883f06920ed411a823b0f260d1419a8387041e085443f4345876a16d41be8bb2841f083c5df83e902ae050c47c846b054a215a19ac23b061b1e4c0e280c68603) (q (ReplayFast.packedGroup 6 0x15245b38a0f0209012e0e785a5071e0b6450c4035817e012c01a80050042010a01ac03500ce1ea403bc005179602fa033c035000a00843d44035806a02fc025c229116e001201ac06702220014010804b017e1e5c38283410e82071c28b8ba700ee174403c879904b600d407581b9161208d4507863280f3001408880bf174e1c140a782a7024e1e8404d80e307f2061410540778a2e25e44578513094e0614563893f028e2dfa025c00506ce05743cb80bf00ce012c3a0406781320012032c07f0009001e1f88513000d00de1ed811110da0fec162893f141a029406d807b0a1e0ce4368867d0d2a00dc067807d0791018e2ee871e80b70244050816c80b309dc05d4049810608ca00bc35f01b1001e13c8af6800b001403181eb002e03c402c805d000e016c3aa824d0091016e4548740800f005c3a0800501e2016402e8063023a1bfc3a181eb017e069c03b8755109e001c30f83e3081225540ba8a6709a606bc39f821912a22a7c13388cf046e2e841ec806514bd001e02e805903d613d4003836107d20e5a024cb3b0c36306c65c4007850a001a00bc063000a02fc078804907ce321409c81eb0e0a1e5c3d48a9900ce053c0888079042a1fac040861907c61ecc269826500b625e44578513002e097404380b30cc6034c0c0825a8103019c0a7813903d613d4092818880f3186c59d818880cf2a643d487970e0a04e40f5808d12b2028c1fa89450f321e8413c820700ce08543f58137002e095c45e80fd059a09fc17240178222097400b406795321ea40f5861b0c3a13d40c48979079e07da025c139011a251413c83f512b204445678a59026e0c2a024c0f100c617ec00280bf0096019c024814f034e10843df81ff003a0474560821901be2a7c56c89630d3e19c411a818f0d721ba40454067834e1ea2025c0f1000a019c05f806303d601e4024811d154e074c133842d029e085403b8107043207fc025861f09ea23dc156404b846a07ac1f18409042205d4172841b048e012c0d1819f051611ac0ca407981e2001405f806303d601e4088842101021e84103812f07c6187c27a897704fe039c23588fb091204c413881ef120602141d8893b0f31039e3d083050f32009c197892716a602a42bf819b01ce075414e412f86be0444108895508361e6418283b116c20cd2040c111109e0d9c382884d01c609bc040861f09ea24f424584890262198c090c3bd03dd0206382826f06ce1e5c1f187b312aa134c3f08185026a123203cc79701e200140a78111109e02344ac80a307ea28c452c80a50f321e8410883530b3e024406d841b05a60daa033c0f100c6001405f87ab0092053c0a98079107a048403381eb06be01e40ad8bab01021f5a033c1ff03d60014033812b83fe07ac383812f04ca095415c412183d61eac08e8049029e01e40ad883d04460714095812082b7108419541538f5600140e9820902a503de07b8bcc82a703c403187ab00920e740a740678c3223f428f8066825f07ac38388ff04ca0b32090c241035503f612b84c716f103c603180ef83fe00ba03cc24d1079019e23f887480b707ac120805b08fa0b3407e890511fd018e0028079000a019c3d68c8500ce018c3d68005023a1f0c38b800f017e07fc077821504a2250c133826315ca2a7c54d8235090619c433786b70dd2022c09a815511a2199a045c11d0092022a077c1ff000a02fc08e80490f861c5c063879304322b64386894304ce2b9454d8235090619c40c786b70dd2022e04580eb06020fe459040eb804e1994563408b84322a6c386866f12522ea449e848b0116199a033c06300ce121400240b1818e2e6c3c8408b8b3a1694058816a80f709f4228894f00f62d62033c0bf00c600143cb83fb025a2e6c3bd8067018e053a033c3fb022211444a7808d12b200a40d487a7159e1fd2031c71b0e721c840028419017d00a6200802880b7090410d828b0571014e205840517e101363d68055012500a60468752800b0014014875903d60154029805d025d00a602680050e8200a40bd80630ea900a60298367017e013428885fb000a1d04111875700c61d5438d803f021e099c3a6805b0c06098c01482db0baa08d41c240638dfe1d0c0d64053800a014602c871a809b001438d805900ba0e6a003c2af14cd00160288005000e29dc0f24007800a07940288007009a01540bd8063107d013605f800503ca014400382bf00ce20fc01f881b00a6099416d804d01e1014e002800700a20afc0f28067107e07fc0294067857e018e06389fc800b014400380bf00c600140bd8735021e327438987bf044e099c0df81d101160076063878e800b014405f867300a2001c002806303fe019c075801d0b7e095c029c05301dd00760288007017e089c0318067021e03ac13381d1037e07fc0158263046a2dec5d780ef0a7a095c235801d10d6128c35e81530de503be00382b9056a03ec14a826d08160d3c0fc812081d7043c05f87bf0e26031c3c78697037e0744045c5dd044e00ac1318603047213f45bd86bc80cf02fc11387230dfa031c015871f0d3e1c3454d8b7b02fd018e05f822706ce0b7c03181e9018d018e38f85dd1239001602880bf01160014650800700a2022c60c883d000a1cdc2fd8257036e08cc04780ef03de0ed40b78063194d001660c8007017e20f401f8819000a) (ReplayFast.packedGroup 6 0x1e00380bd003e0064003c0070e4609a413580210f62004c3a140478456049200ac04b002900c6134826b00261ec200fc04b00f602bc1724019819e034c083401580f60b92009c0270561001e00380bd0ba21eb400a80190026007c41f83cd0e71007e09d807c802b1eb403c883f004200541e68098802b04ec3ac87d90f5a1ce40878943042a050c0f74013817a08ac276400780ce0064003871b0dfa1cd439081ad1322031c2fc871e800f023c00c8083023200a405e85d1002600840f7823303f6001c01187bd01a6011400a828b17fe0c3c14a80ba802b0b9400f8311049200540b980470061020e00c85d1017a04ec08c801300fb049403e821b01a6020a092c04505ca013c01c411b80ba21f2033c09900f2019c03081330f51019e2eb80bd018e03ac0338870823300840084079817a02dc022802900f1000e1078002820f13c400140c98192000a035c06b0005041608c800281ff0e7c00140d581aa000a07ec22f000503c60be800281d70d9400140e7851a000a06fc4710005036e0f98002812f06c40014005800a025a06cc4cb0005034e1dd8002819f0a4400140cb827a000a062c6410005030e1d380028183057c00140bf8cf6000a05ec479000502e61a58002816f130c00140b3800a1ff2055c259000502861928002813f310c001409590ee000a049c9750005022e2ff80028113001435a40838dd6000a040c51d000501f6154800280f7148c0014079892e000a036c4c9000501962958002809f0a3c001404b8a6a000a022c293000500ee24980028073126400140378936000a01ac47b000500ce294800280570a1c00140298282000a010c91300050066001824108f2130c12b819301f612dc48289130541004e11580c1080a0d8448d4011890a1ea4004c48502220fec4aa8798800f000c23c81fb12090016240800380ca000c3cb80068007000c0028c6d0041001e008814f0006001c00280090f5a1084009856d154a02dc59d89768027000c00280990222001c00487ad0e822e9c21087a90032062c05f846b000e1eb43d48231000604443cc80290056004c1fc8a83091100ae0088007017e0b3c18d40298006001426985df0a961ecc57d861f0f420a0410e4019800e00243d6800500061d0421080990316001c1188005000610840888799024e1e8404d83e3032e187a004c00501321d0405f800500060fec1ed89c9129e0bb40044013800604440028ba7000e0b3c62b82f708a1002605f8003000a16f45db83fb0026175c0088007022200dc2288ac1174e275c04387e1026a01140044013800a307c05f4011800600141b3815d002616f4008879707ea0d6404c895902220234518809b0f32113405283530f42106c21380910031004e002836702ba1eaa004c003000a032c5d1841f13b21fd2001c005000605743d58003000a05743a080050132000c0a780bf02ba002402180070f5a024c046801307c60dbc1ba80c512da1c143cb82a705d600ca009c0050132000c0a780bf02ba0024021808d159e1eb438287970b7a001c00981fd042e13d44bb893d175a0efc13c8029011a16f4080849f15b605943f040298e0a1e5c5b386af0af207043b24013800a02640a780bf011a057438287970b7a00ec3bd80ff002629d412180ab014a04d40aa8a8714a60332004c003000a02640ae87410006053c2008005011a057438287970b7a02fc01489611392075c3d084fd0a1e07b45028a4506ea1e6413786830fc209c435d8009013d000e002807f000a01e4025806d075e026401a80050b7a02fc2fd82271492043c38a8ae515fa00ac5d78b7b158208fc1e587c70cde038c001868514f900d60258079000a01b404c85bd017e0ed41d7807b0bae001c3cb87050f421e6401380c3009e00d410a83a100562ebc5bd868318ce1a9c3f0813502d21b7401c81db071206ca027c027017e0014235819117b60ccc2a581470e4e09d43658429009d01b60028079000e01b41f18405081601c41628a430ef60e842fb808880db18a40258079000a026405f8007006a085410f8baf00562dec03e8ae515fa292438a823f00d901f60028079017e16f40258035042a2dec0158baf000e026410f85d70f321dec0478797004e1c14248837f0f420d4c06186dd0fc101ee05f8079000a175c003891d018e019a03cc00500421eb4003839c80ef02543ea4067844e083202bc2150735012e02e8035800e0e6a00dc11b0f410046002815d0e81001e05f8035009600441b381e900220d9c00280650b7a02fc0258035000e04b409c82f1183a145c51282c10309004605f804b0272001c01a80050ada141c02b80110e56252c00d4011817e00d42838065000a012c53281c9027207a400881568037001401a856d017e141c00380570096006c100812d02720bc449e8a650892072439583eb0d4a1a64368814d02b1015e2eb85fb13aa0b5402b404b800e01dc3a04007800e02fc01a800500f204e418e8098803700d40028067017d001e01a800500ca02fc283800700f204e40e481e503d2055c532801180360042003c079009602fc01a8005089200843d687970e0a1e643d08007029e0b442f680b880f30014010874080cf15240de404b817e019401a8005089204e42de8507084624a40e18549119a012c2454007806a02fc0028507017a001c28b8973039e))) (q (q (ReplayFast.packedGroup 6 0x2d74521829705d20efc29f8004802f04ec01580c3076a037c0478b130249004e008889d0096033c006856d0f56007403d81ff013e0b92004c0070f5600342df87210f2e0044004814f02220234051884f07ea255452c80a50532059c1084009800e1c84006801102221d0400481ff00260d7c00b82a30f3224fc013805b0151004e00381ff13761eb40678111109e15b438287970f42213407180130ef61fac01180f68027001c19d80aa80130044390800d0ada0e7409d84650f5a00245cd8b6500561dec1d0841b01be06340fa8007002206d42d98046801b001c3d487ab0b7e1c8438287970022006c006814f0026010c0468401004201bc1518961025225a410380f501060dd43d3836f0a2a14041a985a50d060eb404880a7014a0aac08084a1094a06843374021829e1004390808d002205ec1a48961025207fc07a83b30425004e006814f00361ea4390808d05ce1eb4019874112b2228c3cc827100da00a401b400d800e006c3d4872100220094010806b05461e6408f87a1052e1d040098271005e0034032808105ca0d8448b402f800e01ac3cc80110546047c3d0817b0052001c008803908d2023c0c8804903dd0086008801b004a1eb40108720804b1ea40678a9901261ecc1328205036e05c40824021800e1d0408883670f521e5c11483fb13162df422886090bb213d428a8b650d06001436b80210f32009c199816701510086153806d00561fd401b8131038d006e3d487ab0e421e5c00887410036053c010804302f613ac535812901e61dea010c0070b7e019a00dc0070e821ea439080110036010c0bd806b007e1e643d08297002609c404782b7002a10943bd401b8f52004400d81a70f59006e3908111015e1d02008c0990036004403080070022006c04c807f0f2e1c143d485450e8204cc03487ad008200840a7808d03062b3c2be8579009e13ec01289330606284c543814901990096003833703b21b441b783ed0d050086003807f0a8a035400ec0cf063e04541e24011800e006c04c80110016043c1ce801d004228a417040218036004404c800b021e007409d822704ce074c08d401d873a20fc113826304760072008c01b01321e5c38287a90e8204ec008814f011a009400780cf01fa108430f80f107c62a941ba8021068d0096003807f005e07341ed4011800e1ea41ce87ad0bae0044530841b004a00ac06183b501be042c3144025800e1c142e182a30f3210ac01287a08023001c3d48545013a004405a87a08037001c04c807f0b8615b400d814f02ba1e5c38280710086175c028808d0802035c4778acf0f4e27241b78229028a02242d2854b0386128c0b080e902920912038c007003605743cb814f0132170c02880678222256404683f501460d641d180a4803715b404c807500d6019c00d80770116050c53b809906ee2924128401b80ce026400d8225118e14540878c9d0e2a2dec1338ac10e86039200dc067013201d4035808f000e01fc11389a708062dec463810f15821c54524807106ee0adc248805d00361dfc3be869f033a1f1a033c007013201d403582a300020d9c3d687990e82009c04d806707c601cc3d082970666025c31e409b800e1d0403f807500021eb404c806b0f321e5c151856d011e0ddc10a83a1134e231c5bd842508060224039819d0f4101d605b809b015a02e40678075018a321402e4075815a026c05b80990172088c019811d07c6104420482e5006a134c05f8c8512c61bfc3a187450376072c63b8ba700ea114205ccc850eb102b604c80b7013604ec001839d0fb21d64524814304a207ba04dc0b7013201fc3d680cf073a026c06281150125026e06783e30f66026c01a80ad0f4102de04c848501321d042c48111015f2e6c09d8003074204843cc40738ba6224403984908157129c12e8668813f001c171832c812f0ba41148b8d16f60012045c3690ea9009600380270a8a21ac14b8b5d00f2009429f8547132900c601887228107043423a407d819e2cec06c835a80f3001c33085a5032101ce042815080cf272416389a6809f2adc26d4041800e15142df811110d62b040e6857c802f0d7c0bb8017040e0ec45b1402f800e10042eb8a1b02f2272407484f90a12023427581e6803f00d41724015870616dc1b080eb0192013c1724007800e005400cc3551015005606d801900ce001c07680cf020e0d4c0a785d1017a00bc028806f001602343cb870500f2015400a83e30296258414583a9025100560338019017a001c0a780cf020e0d4c06d80ed00021744017805100de002c3cb870500f201540258619002a007c02083b908be01cc1a84079811a0dc4138827301fe0c0c567836f063a0fb40988b6701aa00e2033c019000e033c08383530ba2053c518802e804309c404f4019800e003c03c8007017a053c20080190042075c53589650276019c02cc4011762022c4774019800e014403c85d1017a10540918109004607ec00c80b9043e0bec23282ff062e01640c64019800e00640a74079800e02f40a7800f013210040468343134e08a409d808a8097033c025831880cf0214046803b856e1c7a010c257016e05ec01083490156030419e4021804202f412b817b019603ea010c241017a095c0bd8112803f173c1b1809680330fd400380bd04520fcc4d784f50a1609c40eb80b70075) (ReplayFast.packedGroup 5 0x24005c003003100260018737000e000c00282230eae0034421800b019e000c008824d00121c1c01a81ff165e04aa006c005067e001a005c1e31079001e003800500061cdc005808f001a037c0298014801b000c39b8005008a002a003c00500061cdc005839d0162210a001c003000a002c008800701de003a003c007000a000c00586fd029e16fc00885fb1322004c38d8441197e03742c5869f0019004e0018005001617ec4c8814f11de29ac042803a8007001c0028013000600f44c881e50dfa1c8c2df8011002e06b45c6873500d60a8c392811f0e5a2dec38d844119861a7c081800d0c0a100c1018911034601e200bc007000a16fc001801303ca00f44c886fd0e46004400b82a30e4a2dec08f872d052e1c6c34f801d0206007c2a381de803f001c14b85bf016616842ec81910df60524346401d800e004c00181e5000a16fc00b87250e360044151811f0e5a0a5c01e899116f61c8c4a180b3018e018a009c01d000a004c111810f00060f344ae808a803b00140098223021e257400180111262099c3aa81bb039605ec38a8ac116f600fc11a805d0e86007439f87e3153e0f5a00ec007002207fc0fd88530d41004e00380050006043c0088017073a004c3ec87170546047c40d8759018e1e4c10c80071286009c14b82671536074454f833301a20aca009c0070022000c00b82a3023e001408785bf044e099c38a8ac10332031c00f801d0062009c0e8801312750076003822716f61d0c39f874d0e1a0b144bd81df0806007200fc007000a089c08785bf04ce1c540cc8b7b158200443d887450efe1f3416f81d10e1a0b14071813f0906100c33483dd01c100760ce80888037097c11a80f88007000c002830900060e7439c8b9b00bd000e002848500063214454875500221d6402e824d00f9000e02b8005073a121400187d9000e001408b826312c6066424287c30e2e16fc3ac802716622b94009c6f30152021c241868f0059000e1ce8005090a045c001883f00ae2944002400d800e16842ee846f048d00261268092800b00342b68721002200240028013029e023400d87ad019e2274025801d013e290c00f807b182e186200ec01103fd006e11488ee80270014004800d0e421e5c00880130f5a08a428586030c12168c2ec85db07c6100c34186d100360a9c1da8b690e8202141008acf066d006e00387ab0b7e1e5c1518799023e07843d04005801200440268007001a1c84002814f011a04ec004856d002229ac27580590ef60e8409485af0b6603d41904005800e04ec00487ab001a15b42df872100220d9c3a0801705461e64267811f004e028407387a10666)) (q (ReplayFast.packedGroup 1 0x418f809503fe027a002c0030e6e0044001800d0fae003c0ff8005000e0714112810f0035003e0018756801b000c0028007001201ac1e6883c8013) (ReplayFast.packedGroup 0 0x2c00480050006004442180cf00aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462620 : (runProg 6 (evenMask 217) (s2462620,get4 s2462620 0) p2462620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h14 h44 h52 h58 h64 h66 h90 h91 h92 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u92 (R u91 (R u90 Z1421 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1422 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1423 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1424 90) 91) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2462620 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4132,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1469 u157 157),(R u14 Z2348 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),Z1749,Z2541,Z3382⟩,⟨(R u14 Z759 14),(R u101 Z1933 101),Z2762,Z3901⟩,⟨Z1092,(R Z2167 u122 122),Z2886,Z4054⟩⟩,⟨⟨⟨Z158,Z4148,Z158,Z158⟩,(R u14 Z1510 14),Z2386,(R Z3210 u122 122)⟩,⟨Z547,(R (R Z1813 u67 67) u97 97),(R (R Z2615 u52 52) u179 179),Z3519⟩,⟨(R (R (R Z805 u76 76) u78 78) u96 96),(R u101 (R u71 Z1997 71) 101),Z2783,(R (R Z3945 u76 76) u96 96)⟩,⟨(R u7 Z1148 7),Z2214,(R u57 Z2923 57),(R Z4071 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4164,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1568,Z2430,Z3253⟩,⟨(R u14 Z661 14),Z1865,Z2646,Z3651⟩,⟨(R u90 (R u66 Z910 66) 90),Z2050,Z2808,(R (R Z3984 u84 84) u96 96)⟩,⟨Z1189,(R u37 Z2278 37),(R u57 Z3002 57),(R Z4097 u124 124)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2484,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),(R u37 Z2719 37),Z3767⟩,⟨Z1023,(R u121 Z2096 121),Z2843,Z4003⟩,⟨(R (R Z1229 u84 84) u96 96),Z2325,(R u57 Z3117 57),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4136,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1475,Z2361,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z444,(R u66 Z1753 66),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3388⟩,⟨Z765,(R u101 Z1937 101),Z2767,Z3921⟩,⟨(R Z1101 u150 150),Z2183,Z2896,Z4058⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4152,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u14 Z1520 14),Z2394,Z3230⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1819,Z2621,Z3550⟩,⟨(R u1 Z819 1),Z2022,Z2790,(R Z3950 u76 76)⟩,⟨(R u71 Z1165 71),Z2220,(R u57 Z2928 57),(R Z4075 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u91 Z1590 91),Z2444,Z3260⟩,⟨(R u14 Z668 14),Z1869,Z2685,Z3666⟩,⟨Z924,Z2054,Z2815,(R Z3989 u84 84)⟩,⟨Z1195,(R u37 Z2291 37),(R u121 Z3036 121),Z4104⟩⟩,⟨⟨(R u71 Z363 71),(R u37 (R u1 Z1666 1) 37),Z2488,Z3321⟩,⟨(R u7 Z725 7),(R u37 Z1906 37),(R u101 Z2734 101),Z3817⟩,⟨Z1041,Z2126,Z2856,Z4008⟩,⟨(R (R Z1256 u26 26) u27 27),(R u14 Z2333 14),(R u121 Z3132 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4140,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R Z1498 u89 89),Z2372,Z3198⟩,⟨Z493,(R u66 Z1757 66),Z2573,Z3427⟩,⟨(R u14 Z771 14),(R u101 Z1941 101),Z2771,Z3929⟩,⟨Z1125,(R (R Z2193 u44 44) u171 171),Z2907,(R Z4062 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4156,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u90 Z1544 90),Z2406,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u14 Z605 14),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2633,Z3613⟩,⟨Z864,Z2029,Z2794,(R Z3954 u76 76)⟩,⟨(R u71 Z1172 71),Z2251,(R u121 Z2937 121),Z4079⟩⟩,⟨⟨(R u71 Z332 71),Z1595,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3292⟩,⟨(R (R u14 Z675 14) u142 142),(R u37 Z1879 37),(R (R Z2699 u84 84) u124 124),Z3690⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2060,Z2829,(R Z3993 u84 84)⟩,⟨Z1199,(R u101 Z2307 101),(R u121 (R u91 Z3040 91) 121),Z4108⟩⟩,⟨⟨(R u71 Z368 71),Z1712,(R u57 Z2499 57),Z3328⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),(R u101 Z2745 101),Z3823⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2863,Z4012⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2340,(R u121 Z3142 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4144 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u14 Z1503 14),(R Z2381 u78 78),(R Z3205 u122 122)⟩,⟨(R Z514 u27 27),Z1787,(R Z2592 u122 122),Z3500⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),Z2777,Z3937⟩,⟨(R u7 Z1137 7),Z2200,Z2911,(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4160,(R u66 Z285 66),(R u66 Z285 66)⟩,Z1556,Z2414,Z3240⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),Z1846,Z2642,Z3641⟩,⟨Z877,Z2034,Z2798,(R Z3958 u76 76)⟩,⟨Z1183,(R (R Z2273 u76 76) u124 124),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4089⟩⟩,⟨⟨(R u7 Z338 7),Z1608,Z2466,(R Z3311 u124 124)⟩,⟨Z705,(R u101 Z1889 101),(R u37 Z2710 37),Z3753⟩,⟨(R (R Z993 u52 52) u148 148),(R u57 Z2074 57),Z2834,(R Z3997 u84 84)⟩,⟨Z1205,(R u101 Z2316 101),(R u57 Z3110 57),Z4112⟩⟩,⟨⟨(R u1 Z395 1),Z1729,(R u121 Z2516 121),Z3359⟩,⟨(R u71 Z748 71),(R u37 Z1914 37),Z2755,Z3866⟩,⟨Z1087,Z2156,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4016⟩,⟨(R u91 Z1384 91),(R u14 Z2344 14),(R u121 Z3150 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4133,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1470 u157 157),(R u14 Z2349 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z410 u137 137),Z1750,Z2547,Z3384⟩,⟨(R u14 Z761 14),(R u101 Z1934 101),Z2764,Z3907⟩,⟨Z1094,(R Z2168 u122 122),Z2887,Z4055⟩⟩,⟨⟨⟨Z159,Z4149,Z159,Z159⟩,(R u14 Z1514 14),Z2388,Z3211⟩,⟨Z551,(R (R Z1814 u67 67) u97 97),(R (R Z2616 u52 52) u179 179),Z3524⟩,⟨(R (R (R Z807 u76 76) u78 78) u96 96),(R u101 (R u71 Z1999 71) 101),Z2784,(R Z3946 u76 76)⟩,⟨(R u7 Z1149 7),Z2217,(R u57 Z2924 57),(R Z4072 u96 96)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4165 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1569,Z2432,Z3257⟩,⟨(R u14 Z663 14),Z1866,Z2674,Z3661⟩,⟨Z917,Z2051,Z2810,(R Z3985 u84 84)⟩,⟨Z1191,(R u37 Z2281 37),(R u57 Z3010 57),Z4099⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2485,Z3317⟩,⟨(R u7 Z719 7),(R u101 Z1901 101),(R Z2722 u181 181),Z3769⟩,⟨Z1025,(R u121 Z2102 121),Z2847,Z4005⟩,⟨(R (R Z1233 u84 84) u96 96),Z2329,(R u57 Z3118 57),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z4137 u124 124),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R Z1494 u89 89),Z2366,Z3188⟩,⟨(R u14 Z447 14),(R u66 Z1754 66),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3390⟩,⟨Z768,(R u101 Z1938 101),Z2768,Z3923⟩,⟨(R Z1102 u150 150),Z2185,Z2899,Z4059⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4153,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u90 Z1531 90),Z2395,Z3231⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1822,Z2624,Z3555⟩,⟨(R u1 Z821 1),Z2023,Z2791,(R Z3951 u76 76)⟩,⟨(R u71 Z1167 71),Z2221,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨(R u71 Z322 71),(R u91 Z1591 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3261⟩,⟨(R u14 Z671 14),Z1870,(R (R Z2695 u84 84) u124 124),Z3668⟩,⟨(R Z938 u27 27),Z2055,Z2817,(R Z3990 u84 84)⟩,⟨Z1196,(R u37 Z2294 37),(R u121 Z3037 121),Z4105⟩⟩,⟨⟨(R u71 Z364 71),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3322⟩,⟨(R u71 Z733 71),(R u37 Z1907 37),(R u101 Z2736 101),Z3818⟩,⟨(R Z1046 u5 5),Z2135,Z2858,Z4009⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2335,(R u121 Z3136 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4141,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R Z1499 u89 89),(R Z2377 u78 78),Z3199⟩,⟨Z494,(R u66 Z1758 66),(R Z2588 u122 122),Z3430⟩,⟨(R u14 Z772 14),Z1957,Z2772,Z3931⟩,⟨Z1127,(R (R Z2194 u44 44) u171 171),Z2908,Z4063⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4157,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1550 u78 78) u96 96),Z2408,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u14 Z609 14),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2636,Z3632⟩,⟨Z865,Z2030,Z2795,(R Z3955 u76 76)⟩,⟨(R u71 Z1174 71),Z2254,(R u121 Z2939 121),Z4082⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u91 Z1597 91),Z2462,Z3293⟩,⟨(R (R u14 Z676 14) u142 142),(R u37 Z1880 37),Z2700,Z3691⟩,⟨Z976,Z2064,Z2830,(R Z3994 u84 84)⟩,⟨Z1200,(R u101 Z2310 101),(R u121 (R u91 Z3041 91) 121),Z4109⟩⟩,⟨⟨(R u71 Z369 71),Z1723,(R u57 Z2503 57),Z3351⟩,⟨(R u71 Z742 71),(R u37 Z1911 37),Z2748,Z3824⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2142 u58 58) u170 170),Z2869,Z4013⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2341,(R u121 Z3143 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4145,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1504,Z2382,(R Z3206 u122 122)⟩,⟨(R Z519 u27 27),Z1788,(R Z2593 u122 122),Z3501⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),Z2778,(R (R Z3940 u76 76) u84 84)⟩,⟨(R u7 Z1139 7),Z2203,(R u57 Z2919 57),(R Z4068 u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4161,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1557,Z2418,Z3246⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),Z1852,Z2643,Z3644⟩,⟨(R u90 (R u66 Z907 66) 90),Z2035,Z2799,(R Z3959 u76 76)⟩,⟨Z1184,(R (R Z2274 u76 76) u124 124),Z2999,Z4091⟩⟩,⟨⟨(R u7 Z339 7),Z1609,Z2469,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u7 Z710 7),(R u101 Z1891 101),(R u37 Z2712 37),Z3754⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),(R u57 Z2076 57),Z2837,(R Z3998 u84 84)⟩,⟨Z1206,(R u101 Z2317 101),(R u57 Z3111 57),Z4113⟩⟩,⟨⟨(R u1 Z396 1),(R Z1734 u2 2),(R u121 Z2519 121),Z3372⟩,⟨(R u71 Z749 71),(R u37 Z1915 37),Z2757,Z3868⟩,⟨Z1088,Z2158,(R (R Z2882 u52 52) u184 184),(R Z4050 u96 96)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R u14 Z2345 14),Z3158,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4134,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R Z1472 u157 157),Z2356,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z440,(R u66 Z1751 66),Z2551,Z3385⟩,⟨(R u14 Z762 14),(R u101 Z1935 101),Z2765,(R Z3909 u96 96)⟩,⟨(R Z1097 u150 150),(R Z2169 u122 122),Z2888,Z4056⟩⟩,⟨⟨⟨Z160,(R Z4150 u124 124),Z160,Z160⟩,Z1515,Z2389,Z3225⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1817 u67 67) u97 97),(R (R Z2618 u52 52) u179 179),Z3545⟩,⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R u101 (R u71 Z2000 71) 101),Z2786,(R Z3948 u76 76)⟩,⟨(R u71 Z1158 71),Z2218,(R u57 Z2926 57),(R Z4073 u96 96)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4166 u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1574 u27 27),Z2434,Z3258⟩,⟨(R u14 Z664 14),Z1867,Z2676,Z3663⟩,⟨Z918,Z2052,Z2811,(R Z3987 u84 84)⟩,⟨Z1193,(R u37 Z2284 37),(R u57 Z3011 57),Z4101⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2486,Z3318⟩,⟨(R u7 Z722 7),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 Z2729 101),Z3810⟩,⟨Z1028,(R (R Z2112 u73 73) u97 97),Z2850,Z4006⟩,⟨(R u57 Z1253 57),Z2330,(R u57 Z3123 57),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4138,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R Z1495 u89 89),Z2367,Z3193⟩,⟨(R u14 Z453 14),Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3424⟩,⟨(R u14 Z769 14),(R u101 Z1939 101),Z2769,Z3925⟩,⟨Z1109,Z2188,Z2903,Z4060⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4154,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u90 Z1533 90),Z2401,(R (R Z3232 u64 64) u191 191)⟩,⟨Z599,Z1831,Z2627,Z3557⟩,⟨(R u1 Z825 1),Z2025,Z2792,(R Z3952 u76 76)⟩,⟨(R u71 Z1169 71),Z2222,(R u121 Z2935 121),(R Z4077 u96 96)⟩⟩,⟨⟨(R u71 Z330 71),(R u91 Z1592 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3262⟩,⟨(R (R u14 Z673 14) u142 142),(R u37 Z1873 37),(R (R Z2697 u84 84) u124 124),Z3670⟩,⟨(R Z943 u27 27),Z2057,Z2821,(R Z3991 u84 84)⟩,⟨Z1197,(R Z2299 u173 173),(R u121 (R u91 Z3038 91) 121),Z4106⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3324⟩,⟨(R u71 Z736 71),(R u37 Z1908 37),(R u101 Z2738 101),Z3820⟩,⟨Z1051,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2859,Z4010⟩,⟨(R u92 (R u90 Z1328 90) 92),(R u14 Z2336 14),(R u121 Z3137 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z4142,(R u66 Z87 66),(R u66 Z87 66)⟩,Z1500,(R Z2378 u78 78),Z3200⟩,⟨Z497,Z1765,(R Z2589 u122 122),Z3443⟩,⟨(R u14 Z773 14),Z1958,Z2773,(R Z3933 u124 124)⟩,⟨Z1128,(R (R Z2195 u44 44) u171 171),Z2909,Z4064⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4158,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1553,Z2409,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z625 u5 5),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2639,Z3633⟩,⟨Z868,Z2031,Z2796,(R Z3956 u76 76)⟩,⟨(R u71 Z1175 71),Z2260,(R u121 Z2940 121),Z4085⟩⟩,⟨⟨Z334,(R u91 Z1598 91),Z2463,Z3298⟩,⟨(R (R u14 Z677 14) u142 142),(R u37 Z1885 37),(R u37 Z2703 37),Z3696⟩,⟨Z982,(R u57 Z2067 57),Z2832,(R Z3995 u84 84)⟩,⟨Z1201,(R u101 Z2311 101),Z3105,Z4110⟩⟩,⟨⟨(R u71 Z370 71),Z1724,(R u57 Z2506 57),Z3352⟩,⟨(R u71 Z745 71),(R u37 Z1912 37),Z2753,Z3825⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2875,(R Z4014 u124 124)⟩,⟨(R u92 (R u91 Z1374 91) 92),(R u14 Z2342 14),(R u121 Z3144 121),(R Z4126 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4146,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u14 Z1508 14),Z2383,(R Z3207 u122 122)⟩,⟨(R u91 Z538 91),Z1791,Z2594,Z3505⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),Z2780,(R Z3941 u76 76)⟩,⟨(R u7 Z1145 7),Z2205,(R u57 Z2920 57),(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4162 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1562,Z2420,Z3247⟩,⟨(R u14 Z653 14),Z1855,Z2644,Z3645⟩,⟨(R u90 Z908 90),Z2048,Z2806,(R Z3980 u84 84)⟩,⟨Z1186,(R (R Z2275 u76 76) u124 124),(R u57 Z3000 57),Z4093⟩⟩,⟨⟨(R u7 Z340 7),Z1614,Z2473,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),(R u37 Z2714 37),Z3756⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 Z2080 57),Z2839,Z4001⟩,⟨Z1212,(R u101 Z2320 101),(R u57 Z3112 57),Z4114⟩⟩,⟨⟨(R u1 Z398 1),(R Z1735 u2 2),(R u121 Z2525 121),Z3373⟩,⟨(R u71 Z751 71),(R Z1931 u166 166),Z2758,(R Z3895 u76 76)⟩,⟨Z1089,(R Z2164 u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4051⟩,⟨Z1447,Z2346,Z3166,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4135,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R Z1473 u157 157),Z2358,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u14 Z441 14),Z1752,Z2560,Z3386⟩,⟨Z764,(R u101 Z1936 101),Z2766,Z3918⟩,⟨(R Z1098 u150 150),Z2170,Z2891,Z4057⟩⟩,⟨⟨⟨Z161,Z4151,Z161,Z161⟩,(R u14 Z1516 14),Z2392,Z3226⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1818,(R (R Z2619 u52 52) u179 179),Z3546⟩,⟨(R u1 Z814 1),Z2011,Z2788,(R Z3949 u76 76)⟩,⟨(R u71 Z1163 71),Z2219,(R u57 Z2927 57),(R Z4074 u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4167,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1579 u27 27),Z2435,Z3259⟩,⟨(R u14 Z667 14),Z1868,Z2679,Z3665⟩,⟨Z921,Z2053,Z2813,(R Z3988 u84 84)⟩,⟨Z1194,(R u37 Z2285 37),(R u57 Z3013 57),Z4103⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2487,Z3319⟩,⟨(R u7 Z723 7),Z1905,(R u101 Z2732 101),Z3816⟩,⟨Z1032,Z2117,Z2855,Z4007⟩,⟨(R u57 Z1254 57),Z2332,(R u57 Z3124 57),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4139,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R Z1496 u89 89),Z2369,Z3194⟩,⟨(R u90 (R u66 Z486 66) 90),(R u66 Z1756 66),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3425⟩,⟨(R u14 Z770 14),(R u101 Z1940 101),Z2770,Z3927⟩,⟨Z1124,(R (R Z2191 u44 44) u171 171),Z2906,Z4061⟩⟩,⟨⟨⟨(R u66 Z180 66),(R Z4155 u124 124),(R u66 Z180 66),(R u66 Z180 66)⟩,Z1535,Z2404,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u14 Z602 14),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2632,Z3610⟩,⟨(R Z833 u145 145),Z2028,Z2793,(R Z3953 u76 76)⟩,⟨(R u71 Z1171 71),Z2250,(R u121 Z2936 121),(R Z4078 u96 96)⟩⟩,⟨⟨(R u71 Z331 71),Z1594,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3263⟩,⟨(R (R u14 Z674 14) u142 142),(R u37 Z1875 37),(R (R Z2698 u84 84) u124 124),Z3689⟩,⟨(R u91 Z961 91),Z2059,Z2824,(R Z3992 u84 84)⟩,⟨Z1198,(R u101 Z2304 101),(R u121 Z3039 121),Z4107⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3327⟩,⟨(R u71 Z739 71),(R u37 Z1909 37),(R u101 Z2742 101),Z3821⟩,⟨Z1058,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2862,Z4011⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u14 Z2339 14),(R u121 Z3138 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4143,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1502,(R Z2380 u78 78),Z3204⟩,⟨Z500,Z1773,(R Z2591 u122 122),Z3446⟩,⟨(R u14 Z774 14),(R u37 (R u7 Z1962 7) 37),Z2776,Z3935⟩,⟨(R u7 Z1135 7),Z2197,Z2910,(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z4159 u124 124),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1555,Z2411,Z3239⟩,⟨Z641,Z1845,Z2641,Z3635⟩,⟨Z871,Z2033,Z2797,(R (R Z3957 u76 76) u124 124)⟩,⟨Z1182,(R (R Z2272 u76 76) u124 124),(R u121 Z2942 121),Z4087⟩⟩,⟨⟨(R u7 Z335 7),(R Z1603 u96 96),Z2464,Z3304⟩,⟨(R (R u14 Z678 14) u142 142),(R u37 (R Z1888 u5 5) 37),(R u37 Z2706 37),Z3752⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z2833,(R (R Z3996 u84 84) u124 124)⟩,⟨Z1202,(R u101 Z2313 101),(R u57 Z3106 57),(R Z4111 u124 124)⟩⟩,⟨⟨(R u1 Z389 1),Z1726,Z2511,Z3353⟩,⟨(R u71 Z746 71),(R u37 Z1913 37),Z2754,Z3854⟩,⟨Z1076,Z2144,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4015⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2343,(R u121 Z3149 121),(R Z4127 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4147,Z141,Z141⟩,Z1509,Z2385,(R Z3209 u122 122)⟩,⟨(R (R (R Z541 u67 67) u73 73) u76 76),Z1799,Z2606,Z3506⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),Z2781,(R Z3944 u76 76)⟩,⟨(R u7 Z1146 7),Z2211,(R u57 Z2921 57),(R Z4070 u96 96)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4163,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1563,Z2427,Z3251⟩,⟨(R u14 Z659 14),Z1858,Z2645,Z3647⟩,⟨(R u66 Z909 66),Z2049,Z2807,(R Z3983 u84 84)⟩,⟨Z1187,Z2276,(R u57 Z3001 57),Z4095⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1627 u28 28) u160 160),Z2482,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),(R u37 Z2716 37),Z3757⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u121 Z2093 121),Z2841,(R Z4002 u96 96)⟩,⟨Z1224,(R u101 Z2322 101),(R u57 Z3116 57),Z4115⟩⟩,⟨⟨(R u1 Z401 1),(R Z1737 u2 2),(R (R Z2537 u81 81) u97 97),Z3380⟩,⟨Z758,(R u101 Z1932 101),Z2760,(R Z3899 u84 84)⟩,⟨Z1091,(R Z2166 u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4053⟩,⟨Z1451,(R u14 Z2347 14),Z3178,Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462620 ok2462620)
