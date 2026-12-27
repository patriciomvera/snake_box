import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2467948 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1062946280693907620) (lf 46734814781461) (lf 132507192058031)) (node (node (lf 1140957193) (lf 1474695) (lf 1140957193) (lf 1140957193)) (lf 12282405017) (lf 68725718605909) (lf 16712130743)) (node (node (lf 102815008792731) (lf 136350985551916) (lf 102815008792731) (lf 102815008792731)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 140204310388927)) (node (node (lf 1351717) (lf 14362894422) (lf 1351717) (lf 1351717)) (lf 1794255) (lf 136904835915977) (lf 3277083))) (node (node (node (lf 11074084997) (lf 3375461) (lf 11074084997) (lf 11074084997)) (lf 35737416622125) (lf 990910679573102740) (lf 13577312605488510795824)) (node (node (lf 82814444134824463330082835) (lf 17046757502) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015911211163) (lf 139103322218701) (lf 17249018103)) (node (node (lf 720662262378037388) (lf 16107602032) (lf 720662262378037388) (lf 720662262378037388)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 141304358904001)) (node (node (lf 99517413499013) (lf 14228774996) (lf 99517413499013) (lf 99517413499013)) (lf 14832738501) (lf 15906726115) (lf 3408183))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (lf 12953460881) (lf 123709622509781) (lf 1007715)) (node (node (lf 117110136283283) (lf 131951596797976) (lf 117110136283283) (lf 117110136283283)) (lf 8388976669) (lf 69825498701855) (lf 17114816747)) (node (node (lf 14966841503) (lf 136351656640566) (lf 14966841503) (lf 14966841503)) (lf 1630279) (lf 108203214782563847118798886) (lf 3227907)) (node (node (lf 1368201) (lf 139652204838996) (lf 1368201) (lf 1368201)) (lf 53331750395977) (lf 132507057873069) (lf 3506497))) (node (node (node (lf 112710479126669) (lf 3391869) (lf 112710479126669) (lf 112710479126669)) (lf 12550824099) (lf 9150562459341049888920) (lf 1728691)) (node (node (lf 47832447000599) (lf 131951865233436) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117039) (lf 53332690051153) (lf 139105000063196)) (node (node (lf 123705863938193) (lf 13087801408) (lf 123705863938193) (lf 123705863938193)) (lf 114912455614661) (lf 57731273498697) (lf 3162383)) (node (node (lf 129205167038635) (lf 131956831289446) (lf 129205167038635) (lf 129205167038635)) (lf 8855446076609906966728) (lf 9298240007368015970476) (lf 3260747)))) (node (node (node (node (lf 1597573) (lf 3195229) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 1531270608053633044) (lf 8855513644349823500462)) (node (node (lf 5436219409) (lf 1597575) (lf 5436219409) (lf 5436219409)) (lf 1581237) (lf 68725718556749) (lf 16577781975)) (node (node (lf 120409073901723) (lf 12483723322) (lf 120409073901723) (lf 120409073901723)) (lf 581699) (lf 6913040483) (lf 9445881521099734106302)) (node (node (lf 11611185315) (lf 16107724912) (lf 11611185315) (lf 11611185315)) (lf 1925339) (lf 132506789388489) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 12618104419007622332438) (lf 141303419347177)) (node (node (lf 14161191059) (lf 100065759117336) (lf 14161191059) (lf 14161191059)) (lf 1126004372998078618) (lf 121510330736797) (lf 1153058410315186392)) (node (node (lf 990879889489035404) (lf 102266795671606) (lf 990879889489035404) (lf 990879889489035404)) (lf 125908377215173) (lf 13134568226422339960868) (lf 141304224686305)) (node (node (lf 1368103) (lf 16643981391) (lf 1368103) (lf 1368103)) (lf 14832738445) (lf 15772442795) (lf 3522871))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1466419) (lf 136904298930391) (lf 811059)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (lf 69823350956091) (lf 105785658223678075989245982) (lf 16846119099)) (node (node (lf 53330676293663) (lf 13087752250) (lf 53330676293663) (lf 53330676293663)) (lf 98531217821735768159698950) (lf 131407277777095) (lf 3326211)) (node (node (lf 1908901) (lf 138552827412566) (lf 1908901) (lf 1908901)) (lf 62128917192777) (lf 139104396091621) (lf 3211591))) (node (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 12148170901) (lf 6376104027) (lf 8121147495)) (node (node (lf 7895918115861830975622) (lf 12081004588) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200551866551) (lf 1585320401323032608) (lf 69826975096895)) (node (node (lf 8265006124671624741008) (lf 116561118134336) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 119310502125705) (lf 66528037642341) (lf 3293455)) (node (node (lf 1053944579064422562) (lf 136355548954736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5839167571) (lf 69826572574827) (lf 3457357)))) (node (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (lf 16040468655) (lf 121510330785941) (lf 1974385)) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (lf 16711590041) (lf 139103322218715) (lf 2039929)) (node (node (lf 1286173) (lf 13423247432) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 15772459235) (lf 9408965512754617893054)) (node (node (lf 125905692565667) (lf 17047249022) (lf 125905692565667) (lf 125905692565667)) (lf 6241787981) (lf 15638241481) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953460911) (lf 122609976631495) (lf 8892402629997261095088)) (node (node (lf 1220629) (lf 109961363914776) (lf 1220629) (lf 1220629)) (lf 4362559517) (lf 8265136760400524181660) (lf 8389615707)) (node (node (lf 10805829783) (lf 12214460470) (lf 10805829783) (lf 10805829783)) (lf 117111747289221) (lf 1044961022799544484) (lf 141303956250817)) (node (node (lf 15503515811) (lf 17047347326) (lf 15503515811) (lf 15503515811)) (lf 647239) (lf 68727060930667) (lf 3195197))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 136904298930389) (lf 2023651)) (node (node (lf 117110136283269) (lf 13087506460) (lf 117110136283269) (lf 117110136283269)) (lf 69823350956079) (lf 140202833862871) (lf 8389501021)) (node (node (lf 35736342700049) (lf 117660227125306) (lf 35736342700049) (lf 35736342700049)) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 3514795)) (node (node (lf 1044931881714614408) (lf 136354475212896) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 101553901283135817486237712) (lf 139104396091565) (lf 3408201))) (node (node (node (lf 1433745) (lf 3441023) (lf 1433745) (lf 1433745)) (lf 1499191) (lf 14832853147) (lf 8523800663)) (node (node (lf 18143619768329) (lf 13087637548) (lf 18143619768329) (lf 18143619768329)) (lf 140200551833759) (lf 123710025212065) (lf 14093884496544365527102)) (node (node (lf 6644097059) (lf 126456722931776) (lf 6644097059) (lf 6644097059)) (lf 8560262138234951729288) (lf 13282196226605860028488) (lf 3375385)) (node (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 14698586323) (lf 69826438324327) (lf 3375445)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (lf 12819226791) (lf 990910679573217476) (lf 62129722499121)) (node (node (lf 14027071633) (lf 16107233392) (lf 14027071633) (lf 14027071633)) (lf 1116998272919437464) (lf 139103053766813) (lf 8121139304)) (node (node (lf 86322065875085) (lf 14362771542) (lf 86322065875085) (lf 86322065875085)) (lf 46734412161093) (lf 15772442787) (lf 141304359002305)) (node (node (lf 15369347237) (lf 131954818023496) (lf 15369347237) (lf 15369347237)) (lf 100344827939109294114897932) (lf 16712016073) (lf 3440941))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (lf 11879686289) (lf 9076798002144061571222) (lf 1007735)) (node (node (lf 86321931657363) (lf 117657945423896) (lf 86321931657363) (lf 86321931657363)) (lf 8389091357) (lf 69825498701915) (lf 17114833147)) (node (node (lf 12819095707) (lf 123157516910646) (lf 12819095707) (lf 12819095707)) (lf 7822338331541218279556) (lf 61029942616103) (lf 9482770504547611443392)) (node (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (lf 1695943) (lf 68727060930637) (lf 3375425))) (node (node (node (lf 9887797112474236461060) (lf 3449251) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12148170899) (lf 123709622395033) (lf 2056403)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 106115691405487) (lf 8265145767599913156766) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 131953878499386) (lf 123705863954589) (lf 123705863954589)) (lf 12101532530700077023300) (lf 9076870067985174806694) (lf 3227913)) (node (node (lf 10994736874783114616866) (lf 131956697071716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 132506252353737) (lf 130307497500845) (lf 3539273))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 11437512780695877238806) (lf 16846119067) (lf 7986667575)) (node (node (lf 1261025489527668744) (lf 117659287601196) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 9371810785588483047582) (lf 123709890961569) (lf 141304358887615)) (node (node (lf 11476983971) (lf 139650862661696) (lf 11476983971) (lf 11476983971)) (lf 1695949) (lf 15638257893) (lf 3490073)) (node (lf 130303739125925) (lf 14698569875) (lf 110621361574202983892762670) (lf 3490133))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (lf 1062946280693907596) (lf 51132995510293) (lf 140203907735727)) (node (node (lf 2214731785) (lf 12214919222) (lf 2214731785) (lf 2214731785)) (lf 1581239) (lf 53332555767885) (lf 17114783975)) (node (node (lf 102814874558611) (lf 138550008840236) (lf 102814874558611) (lf 102814874558611)) (lf 12953575601) (lf 9445746397715736690848) (lf 140204310257855)) (node (node (lf 55528357404707) (lf 15033983072) (lf 55528357404707) (lf 55528357404707)) (lf 1925327) (lf 16712016103) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 62126769446959) (lf 1761367) (lf 13577312605488242360368)) (node (node (lf 10134659219) (lf 85772107743256) (lf 10134659219) (lf 10134659219)) (lf 102816351084699) (lf 123709890863261) (lf 141303956185305)) (node (node (lf 990879889489084564) (lf 16644472952) (lf 990879889489084564) (lf 990879889489084564)) (lf 117111747322053) (lf 13134568226422340206628) (lf 141304358772929)) (node (node (lf 125906229502117) (lf 15302516836) (lf 125906229502117) (lf 125906229502117)) (lf 15906480325) (lf 16846266603) (lf 3424567))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 16174817457) (lf 119311441764553) (lf 1007699)) (node (node (lf 86321931657349) (lf 136349643374616) (lf 86321931657349) (lf 86321931657349)) (lf 1423205655862673436) (lf 69825364451415) (lf 17114816731)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 108203214782563297027211302) (lf 3252619)) (node (node (lf 1908903) (lf 125358687682646) (lf 1908903) (lf 1908903)) (lf 62127843418185) (lf 139104127639781) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 12550824083) (lf 9150593986187843141784) (lf 1126035161941164210)) (node (node (lf 47832447049751) (lf 136349911810076) (lf 47832447049751) (lf 47832447049751)) (lf 140200686117023) (lf 1585320401457348688) (lf 140754468831452)) (node (node (lf 123708011454621) (lf 109964048269376) (lf 123708011454621) (lf 123708011454621)) (lf 119310502125765) (lf 66528037642343) (lf 3211535)) (node (node (lf 102816082649251) (lf 136354877866086) (lf 102816082649251) (lf 102816082649251)) (lf 8265082710607389065360) (lf 9298226494919463764140) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3277149) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 1531274456545656852) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 13422878792) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711688373) (lf 68725718556701) (lf 16577781943)) (node (node (lf 120409073868947) (lf 12886376512) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 7181475939) (lf 9445881521099733975230)) (node (node (lf 12148056227) (lf 16643981379) (lf 12148056227) (lf 12148056227)) (lf 1053962173398220994) (lf 16175145189) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3359079) (lf 11074183301) (lf 11074183301)) (lf 11216124826914795126800) (lf 122610110882003) (lf 141303419347153)) (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 1126004372998013082) (lf 139103053717661) (lf 2056315)) (node (node (lf 1302559) (lf 105565330604086) (lf 1302559) (lf 1302559)) (lf 117111478853765) (lf 130307497435301) (lf 141304224686273)) (node (node (lf 56628540137507) (lf 16644694136) (lf 56628540137507) (lf 56628540137507)) (lf 15906480269) (lf 9224444023324234498218) (lf 3359035))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (lf 3959873587) (lf 123709622509721) (lf 679987)) (node (node (lf 99516339626117) (lf 12080873500) (lf 99516339626117) (lf 99516339626117)) (lf 35738356211759) (lf 123710025195735) (lf 2072701)) (node (node (lf 35736342732825) (lf 109963645616186) (lf 35736342732825) (lf 35736342732825)) (lf 127008023060679) (lf 131407143526567) (lf 3350935)) (node (node (lf 1450121) (lf 139652339056726) (lf 1450121) (lf 1450121)) (lf 53331750363153) (lf 132507057823949) (lf 3227975))) (node (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (lf 99517816152213) (lf 14967087323) (lf 8121147479)) (node (node (lf 7896026205551489900678) (lf 100067101294636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200551866543) (lf 123710025212121) (lf 14093884496544902529118)) (node (node (lf 1335331) (lf 117660629778496) (lf 1335331) (lf 1335331)) (lf 8560262142083443769540) (lf 62129454227529) (lf 3326223)) (node (node (lf 1417261) (lf 138554572243056) (lf 1417261) (lf 1417261)) (lf 6107603027) (lf 69826572574823) (lf 3178833)))) (node (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (lf 11745452199) (lf 117112149942421) (lf 62129856946225)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (lf 1581209) (lf 123709890977949) (lf 8121139304)) (node (node (lf 85837127537679366701088780) (lf 1474639) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1728707) (lf 15369789603) (lf 141304359002361)) (node (node (lf 125906229436579) (lf 116561655005256) (lf 125906229436579) (lf 125906229436579)) (lf 7315529805) (lf 136905372803273) (lf 3260715))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (lf 16174686383) (lf 118211661586583) (lf 9445818464107209818288)) (node (node (lf 46730922074131) (lf 10201194520) (lf 46730922074131) (lf 46730922074131)) (lf 8389140539) (lf 9298154428528259072156) (lf 8523833451)) (node (node (lf 12819112095) (lf 13893025846) (lf 12819112095) (lf 12819112095)) (lf 125907840311429) (lf 1062975421309026468) (lf 141303419248833)) (node (node (lf 12282355879) (lf 117661971955796) (lf 12282355879) (lf 12282355879)) (lf 778319) (lf 68727060930661) (lf 3277117))) (node (node (node (lf 13490069641) (lf 3424627) (lf 13490069641) (lf 13490069641)) (lf 12282405043) (lf 123709622493337) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 109961632350236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638576148511) (lf 140202833862815) (lf 1711436586065690716)) (node (node (lf 53328528744465) (lf 123157785346106) (lf 53328528744465) (lf 53328528744465)) (lf 1646665) (lf 8781695141208057757862) (lf 3547567)) (node (node (lf 1400875) (lf 138553498501216) (lf 1400875) (lf 1400875)) (lf 132505178579145) (lf 132507057627309) (lf 3424585))) (node (node (node (lf 1695889) (lf 3473791) (lf 1695889) (lf 1695889)) (lf 11437260579116744491030) (lf 14967070931) (lf 8523800631)) (node (node (lf 1261025489527685140) (lf 109962706092076) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 7084410014100092207262) (lf 141302345490593) (lf 14093884494345342271550)) (node (node (lf 11476967587) (lf 131954281152576) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769480) (lf 132506789404901) (lf 3408153)) (node (lf 90673421184014633310388236) (lf 14295916691) (lf 69826438324271) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 990910679573217428) (lf 62129454063665)) (node (node (lf 14027202705) (lf 16643981319) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 123709890928845) (lf 991336)) (node (node (lf 121506572230805) (lf 15033860192) (lf 121506572230805) (lf 121506572230805)) (lf 55531042054213) (lf 8634112179769926238370) (lf 141304358969585)) (node (node (lf 12148056197) (lf 136352864600136) (lf 12148056197) (lf 12148056197)) (lf 14027432133) (lf 1925227) (lf 3178801))) (node (node (node (lf 1122439) (lf 3162479) (lf 1122439) (lf 1122439)) (lf 16174686381) (lf 9076770979996205891734) (lf 974947)) (node (node (lf 117108257235091) (lf 123155503644696) (lf 117108257235091) (lf 117108257235091)) (lf 4362444829) (lf 53332690034719) (lf 16980599019)) (node (node (lf 14966579355) (lf 125356540198966) (lf 14966579355) (lf 14966579355)) (lf 8412634141899923931268) (lf 57731273252903) (lf 9482761497348356702400)) (node (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1827023) (lf 68726792429645) (lf 3408193))) (node (node (node (lf 9887797121271134789636) (lf 3187075) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 12550856883) (lf 136903761928345) (lf 2056371)) (node (node (lf 30238247673875) (lf 123155772080156) (lf 30238247673875) (lf 30238247673875)) (lf 106115691405471) (lf 9371954918371161129118) (lf 1153060609606910172)) (node (node (lf 123705863954585) (lf 136351925076026) (lf 123705863954585) (lf 123705863954585)) (lf 12101424440460528091144) (lf 1908841) (lf 3326217)) (node (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 123709085524113) (lf 139104127393965) (lf 3162443))) (node (node (node (lf 1695919) (lf 10470088732) (lf 1695919) (lf 1695919)) (lf 11437512784544503480342) (lf 9224371956933029675162) (lf 17114800375)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 141302345441441) (lf 141304358756543)) (node (node (lf 15235080355) (lf 13423370312) (lf 15235080355) (lf 15235080355)) (lf 1679555) (lf 136905372803303) (lf 3522841)) (node (lf 130303739125901) (lf 8043744303020015894674) (lf 132507192090855) (lf 3539285))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 1062944631225090188) (lf 1531274456545771588) (lf 140203773485287)) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (lf 1499289) (lf 68725987057749) (lf 17114783959)) (node (node (lf 120407060603027) (lf 139649520484396) (lf 120407060603027) (lf 120407060603027)) (lf 1153027620231053472) (lf 9445746396616225063072) (lf 140203773386943)) (node (node (lf 55528357404677) (lf 15302418532) (lf 55528357404677) (lf 55528357404677)) (lf 1794243) (lf 15638257865) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (lf 35737416605713) (lf 12618104422856248672326) (lf 13577312604388730732592)) (node (node (lf 10403094675) (lf 94568200896536) (lf 10403094675) (lf 10403094675)) (lf 855786745484361882) (lf 139103322218653) (lf 17249018089)) (node (node (lf 990879889489084556) (lf 16912908412) (lf 990879889489084556) (lf 990879889489084556)) (lf 125907840344261) (lf 13134550210374361710628) (lf 141304224751857)) (node (node (lf 125905692565637) (lf 15436734566) (lf 125905692565637) (lf 125905692565637)) (lf 13758931085) (lf 15906726059) (lf 3473719))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (lf 16174686353) (lf 136903762043093) (lf 1007667)) (node (node (lf 99516339658901) (lf 138548666662936) (lf 99516339658901) (lf 99516339658901)) (lf 1564735) (lf 69825364418591) (lf 17114816699)) (node (node (lf 35736342749209) (lf 139650191573046) (lf 35736342749209) (lf 35736342749209)) (lf 98530627489893313900199942) (lf 131407277777123) (lf 3285391)) (node (node (lf 1450149) (lf 126458199326806) (lf 1450149) (lf 1450149)) (lf 62128917192781) (lf 130307900350637) (lf 3547567))) (node (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (lf 6863008549520194945170) (lf 9150593986187708924056) (lf 2023543)) (node (node (lf 118209782145171) (lf 138548935098396) (lf 118209782145171) (lf 118209782145171)) (lf 105015911309487) (lf 1585320401457348640) (lf 2089087)) (node (node (lf 123705863905425) (lf 12885549120) (lf 123705863905425) (lf 123705863905425)) (lf 119311039013063) (lf 62129454243913) (lf 3244303)) (node (node (lf 129205167022243) (lf 138553901154406) (lf 129205167022243) (lf 129205167022243)) (lf 8855446076609906966672) (lf 1957999) (lf 3342667)))) (node (node (node (node (lf 1335431) (lf 3211615) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 119311307530437) (lf 9372026984762097385646)) (node (node (lf 10805715085) (lf 1695879) (lf 10805715085) (lf 10805715085)) (lf 1482905) (lf 105181121531399715726917660) (lf 16577650871)) (node (node (lf 981871590655615122) (lf 1474627) (lf 981871590655615122) (lf 981871590655615122)) (lf 811075) (lf 6778806307) (lf 9445881521099197104318)) (node (node (lf 15369281699) (lf 16644595832) (lf 15369281699) (lf 15369281699)) (lf 1679437) (lf 136904835899593) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 11879702701) (lf 119311441748167) (lf 9445818464107210014928)) (node (node (lf 14161240211) (lf 105563317338136) (lf 14161240211) (lf 14161240211)) (lf 1126002723126591642) (lf 139103053652125) (lf 8523849851)) (node (node (lf 6375596055) (lf 13087719478) (lf 6375596055) (lf 6375596055)) (lf 125907571875973) (lf 1062977070778040516) (lf 141304224555201)) (node (node (lf 56628540203047) (lf 16913129596) (lf 56628540203047) (lf 56628540203047)) (lf 8707854109071898083468) (lf 1941613) (lf 3391803))) (node (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (lf 3691405347) (lf 136903762043081) (lf 13651140118577370775602)) (node (node (lf 117108525670533) (lf 100066027552796) (lf 117108525670533) (lf 117108525670533)) (lf 35738356211743) (lf 140202833862875) (lf 8389615725)) (node (node (lf 53328528777241) (lf 13893058618) (lf 53328528777241) (lf 53328528777241)) (lf 7896134315035445444742) (lf 127008828350631) (lf 3416479)) (node (node (lf 1908913) (lf 125359358771296) (lf 1908913) (lf 1908913)) (lf 62128917192721) (lf 132507057823917) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 3383707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12148056213) (lf 14832853203) (lf 8121147447)) (node (node (lf 1253401) (lf 102266124582956) (lf 1253401) (lf 1253401)) (lf 140200551866527) (lf 123710025212113) (lf 14093884496544902529086)) (node (node (lf 2885984291) (lf 123158187999296) (lf 2885984291) (lf 2885984291)) (lf 7969930299079227113608) (lf 66527500738633) (lf 3522833)) (node (node (lf 3288703013) (lf 139654083887216) (lf 3288703013) (lf 3288703013)) (lf 5704933395) (lf 62129856897071) (lf 3211601)))) (node (node (node (node (lf 873787397950718084) (lf 3408225) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226795) (lf 119311307415701) (lf 62129856913457)) (node (node (lf 14026940553) (lf 15301927012) (lf 14026940553) (lf 14026940553)) (lf 2040001) (lf 139103053766869) (lf 8121139304)) (node (node (lf 88521223397525) (lf 1695924) (lf 88521223397525) (lf 88521223397525)) (lf 1859779) (lf 15772475619) (lf 141304359002353)) (node (node (lf 12148121765) (lf 117661166649416) (lf 12148121765) (lf 12148121765)) (lf 5436448781) (lf 16712081641) (lf 3309867))) (node (node (node (lf 188423) (lf 3359083) (lf 188423) (lf 188423)) (lf 132504104607919) (lf 9076798002144061571270) (lf 9445818464106941382832)) (node (node (lf 46731190542357) (lf 13892780056) (lf 46731190542357) (lf 46731190542357)) (lf 3959791645) (lf 1826911) (lf 8523833435)) (node (node (lf 14966595743) (lf 116560447045686) (lf 14966595743) (lf 14966595743)) (lf 125908377182341) (lf 1062977070777794724) (lf 9482770506747171569856)) (node (node (lf 15503581351) (lf 123159530176596) (lf 15503581351) (lf 15503581351)) (lf 909391) (lf 62129722662989) (lf 3326269))) (node (node (node (lf 13490135177) (lf 3539315) (lf 13490135177) (lf 13490135177)) (lf 12550840499) (lf 136903762026697) (lf 2023603)) (node (node (lf 7822122132367603810436) (lf 13892812828) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 69823216705591) (lf 140202699612375) (lf 141304224768237)) (node (node (lf 53330676293657) (lf 125356808634426) (lf 53330676293657) (lf 53330676293657)) (lf 44535120437257) (lf 9076843046387410583718) (lf 3383707)) (node (node (lf 25841543503907) (lf 139653010145376) (lf 25841543503907) (lf 25841543503907)) (lf 132506252353741) (lf 139104127590605) (lf 3457353))) (node (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (lf 11437512784544503578662) (lf 14967070875) (lf 7986798679)) (node (node (lf 1261021641035644936) (lf 13892943916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9371810785588751548590) (lf 123709890961617) (lf 141304358953151)) (node (node (lf 12013838499) (lf 136352327729216) (lf 12013838499) (lf 12013838499)) (lf 8560262142083443753096) (lf 136904835916005) (lf 3424537)) (node (lf 97318390292645) (lf 14698602707) (lf 69826438291503) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 972894631594852500) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 16644104312) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124557991190806554) (lf 139103322218709) (lf 141303956300009)) (node (node (lf 121506572230797) (lf 15302295652) (lf 121506572230797) (lf 121506572230797)) (lf 55531042086981) (lf 1876069) (lf 141304358969569)) (node (node (lf 15369412773) (lf 138551887888456) (lf 15369412773) (lf 15369412773)) (lf 14832771277) (lf 109412288176133265261609002) (lf 3309873))) (node (node (node (lf 1237127) (lf 3211631) (lf 1237127) (lf 1237127)) (lf 132504104607917) (lf 9076798002144061472918) (lf 974931)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (lf 8389140525) (lf 69825498701911) (lf 16980599003)) (node (node (lf 12819095703) (lf 126456051843126) (lf 12819095703) (lf 12819095703)) (lf 8412670170696942895236) (lf 61029808136231) (lf 3187075)) (node (node (lf 1368229) (lf 136353669906516) (lf 1368229) (lf 1368229)) (lf 1958095) (lf 132507057873125) (lf 3440961))) (node (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (lf 12282388643) (lf 8265118743802991411352) (lf 1859795)) (node (node (lf 30238650343447) (lf 125354795368476) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117051) (lf 9371950412022486253726) (lf 140754468946156)) (node (node (lf 123708011454623) (lf 138550948364346) (lf 123708011454623) (lf 123708011454623)) (lf 12101532526851584983048) (lf 62129454243941) (lf 3178765)) (node (node (lf 102815948431523) (lf 138553766936676) (lf 102815948431523) (lf 102815948431523)) (lf 132505178546321) (lf 9298240007368016167116) (lf 3195211))) (node (node (node (lf 927837191354318982) (lf 11543830572) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653868811560468630) (lf 1810525) (lf 16712130791)) (node (node (lf 10404368998033204142098) (lf 125355869110316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592305) (lf 9445746397716005191888) (lf 140204578693311)) (node (node (lf 15235113123) (lf 1695939) (lf 15235113123) (lf 15235113123)) (lf 1794253) (lf 132506789404873) (lf 3195163)) (node (lf 130303739076749) (lf 1744981) (lf 140203907735787) (lf 3359063))))) (node (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (lf 1062946280693858444) (lf 1531274456545771540) (lf 131407411994799)) (node (node (lf 5435957257) (lf 12886007872) (lf 5435957257) (lf 5435957257)) (lf 2039991) (lf 53332555767837) (lf 17114783927)) (node (node (lf 120409073885339) (lf 12215287862) (lf 120409073885339) (lf 120409073885339)) (lf 565315) (lf 1859683) (lf 9445881521099734106334)) (node (node (lf 1315075282931302404) (lf 15436636262) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1925315) (lf 136905372803301) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (lf 62126769446957) (lf 12618104422856248672278) (lf 141303419363565)) (node (node (lf 12013707411) (lf 12080840728) (lf 12013707411) (lf 12013707411)) (lf 1126004372998078634) (lf 139103053717709) (lf 17249018073)) (node (node (lf 990878240020267148) (lf 17047126142) (lf 990878240020267148) (lf 990878240020267148)) (lf 112713432342661) (lf 13134568224772871192612) (lf 141304224751841)) (node (node (lf 125906229436549) (lf 16107823216) (lf 125906229436549) (lf 125906229436549)) (lf 15906611405) (lf 16040943787) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607889) (lf 123709622509769) (lf 811091)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 35738356244535) (lf 105784551419033653416149022) (lf 16846250171)) (node (node (lf 53328528793625) (lf 105565599039546) (lf 53328528793625) (lf 53328528793625)) (lf 98531217785703672605851654) (lf 128108608643271) (lf 3293443)) (node (node (lf 1351817) (lf 136353804124246) (lf 1351817) (lf 1351817)) (lf 53331750395921) (lf 139104127639725) (lf 3342661))) (node (node (node (lf 918820095555379332) (lf 3506557) (lf 918820095555379332) (lf 918820095555379332)) (lf 12148170917) (lf 1794139) (lf 8523817079)) (node (node (lf 6715326495144419672198) (lf 139648446742556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911309471) (lf 1585320401457250336) (lf 69827243663455)) (node (node (lf 123708011454609) (lf 13893107776) (lf 123708011454609) (lf 123708011454609)) (lf 128107668906183) (lf 66527500755017) (lf 3260687)) (node (node (lf 1053937981860438178) (lf 139653412798566) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1728595) (lf 62129856929895) (lf 3391821)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (lf 12819243183) (lf 121510330785989) (lf 9372022478413690945710)) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (lf 2039989) (lf 123709890978005) (lf 9372063017957162926262)) (node (node (lf 981886983952621714) (lf 1597620) (lf 981886983952621714) (lf 981886983952621714)) (lf 1614019) (lf 15504023779) (lf 9445881518900173848766)) (node (node (lf 99517413499043) (lf 16913031292) (lf 99517413499043) (lf 99517413499043)) (lf 5436448837) (lf 16712016101) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 132503030849709) (lf 122610110881991) (lf 9445818464107210014896)) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362559533) (lf 9298167940976811344076) (lf 8389615723)) (node (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (lf 125908377247941) (lf 1062977070778040484) (lf 141303956250849)) (node (node (lf 10847144907794593103878) (lf 17046683727) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 663631) (lf 62129722712165) (lf 3506491))) (node (node (node (lf 10268844169) (lf 3506545) (lf 10268844169) (lf 10268844169)) (lf 3691405331) (lf 123709622493385) (lf 2056439)) (node (node (lf 117110136348821) (lf 105563585773596) (lf 117110136348821) (lf 117110136348821)) (lf 69823350956087) (lf 123710025195679) (lf 8389615709)) (node (node (lf 53330676293661) (lf 116560715481146) (lf 53330676293661) (lf 53330676293661)) (lf 8486430125394151096454) (lf 9076870068535266394310) (lf 3449251)) (node (node (lf 1908873) (lf 131956428636256) (lf 1908873) (lf 1908873)) (lf 101553310987325458780586000) (lf 139104396091597) (lf 3375433))) (node (node (node (lf 1302673) (lf 3408255) (lf 1302673) (lf 1302673)) (lf 99517749035156) (lf 16846135515) (lf 8523800679)) (node (node (lf 13745439023113) (lf 105564659515436) (lf 13745439023113) (lf 13745439023113)) (lf 140200551833775) (lf 141302345490653) (lf 14093884496544902398014)) (node (node (lf 2886000675) (lf 125357211287616) (lf 2886000675) (lf 2886000675)) (lf 8560226109437932765320) (lf 66528037642313) (lf 3358995)) (node (node (lf 3288702989) (lf 138555109113976) (lf 3288702989) (lf 3288702989)) (lf 14430150867) (lf 69826572574767) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 16040452267) (lf 121510330671253) (lf 62129856716849)) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (lf 2039961) (lf 121510733455517) (lf 991350)) (node (node (lf 121506840682651) (lf 14228553812) (lf 121506840682651) (lf 121506840682651)) (lf 1613893) (lf 15504007331) (lf 141304359002337)) (node (node (lf 11611185285) (lf 125357748158536) (lf 11611185285) (lf 11611185285)) (lf 6241755205) (lf 16175145161) (lf 3391789))) (node (node (node (lf 319495) (lf 3391851) (lf 319495) (lf 319495)) (lf 12953460909) (lf 8191327264458147414166) (lf 9445818463007429755056)) (node (node (lf 46730922074117) (lf 116558433779736) (lf 46730922074117) (lf 46730922074117)) (lf 8389091373) (lf 53332690034775) (lf 8523833403)) (node (node (lf 10671579287) (lf 117659958689846) (lf 10671579287) (lf 10671579287)) (lf 8412670172896167502018) (lf 1892455) (lf 9482770506746634698944)) (node (node (lf 15503646887) (lf 125358553464916) (lf 15503646887) (lf 15503646887)) (lf 1712335) (lf 62129722662957) (lf 3350935))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (lf 12148170915) (lf 136904298930377) (lf 2056419)) (node (node (lf 7822230218758660702340) (lf 116558702215196) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 69823216705583) (lf 140202699579551) (lf 141304224768221)) (node (node (lf 53330676293649) (lf 126456320278586) (lf 53330676293649) (lf 53330676293649)) (lf 57729259970569) (lf 9076870068535266164902) (lf 3178761)) (node (node (lf 10994520702001000833058) (lf 126459138850916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 132505178579089) (lf 139104127590573) (lf 3490121))) (node (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (lf 11437512784544503578646) (lf 14698569883) (lf 7986798647)) (node (node (lf 1261025489527685128) (lf 116559775957036) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9371810785588751548574) (lf 141302345474265) (lf 141304358887647)) (node (node (lf 15235063971) (lf 138551351017536) (lf 15235063971) (lf 15235063971)) (lf 12175328519692063703106) (lf 128108608659657) (lf 3473689)) (node (lf 130304007577771) (lf 14430134419) (lf 110620845065368920025317422) (lf 3473749)))) (node (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 990909030104334484) (lf 13577312605488510992432)) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (lf 105015911276715) (lf 123709890928797) (lf 141303956299993)) (node (node (lf 121506572181645) (lf 15436513382) (lf 121506572181645) (lf 121506572181645)) (lf 55531042021381) (lf 57731139018789) (lf 141304358904033)) (node (node (lf 15369281669) (lf 139651399532616) (lf 15369281669) (lf 15369281669)) (lf 15906513101) (lf 16040960235) (lf 3359031))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 9076798001593970114710) (lf 974899)) (node (node (lf 117108525670547) (lf 126454038577176) (lf 117108525670547) (lf 117108525670547)) (lf 8389140509) (lf 53332690001951) (lf 16980598971)) (node (node (lf 14966579351) (lf 131953610063926) (lf 14966579351) (lf 14966579351)) (lf 8412670172895966150788) (lf 108203214782563847118798918) (lf 3195139)) (node (node (lf 1450151) (lf 138552693194836) (lf 1450151) (lf 1450151)) (lf 1712209) (lf 139104396091627) (lf 3473729))) (node (node (node (lf 95118293082253) (lf 3375485) (lf 95118293082253) (lf 95118293082253)) (lf 12282388627) (lf 9150593986187843240088) (lf 1859763)) (node (node (lf 47830836387863) (lf 126454307012636) (lf 47830836387863) (lf 47830836387863)) (lf 140200686117047) (lf 1843297) (lf 140754468946140)) (node (node (lf 123705863938201) (lf 139650460008506) (lf 123705863938201) (lf 123705863938201)) (lf 12101532530700077006856) (lf 66527500755045) (lf 3326221)) (node (node (lf 129204227498147) (lf 139653278580836) (lf 129204227498147) (lf 129204227498147)) (lf 132506252353681) (lf 8855504637150434525356) (lf 3244363))) (node (node (node (lf 1187857) (lf 1474567) (lf 1187857) (lf 1187857)) (lf 1499317) (lf 53332555817045) (lf 16712130775)) (node (node (lf 10404369013426501148690) (lf 126455380754476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362592289) (lf 8302034753247350751392) (lf 140204310388959)) (node (node (lf 8338730055520019054755) (lf 14228676692) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1925325) (lf 16175145191) (lf 3244315)) (node (lf 792728653582860428) (lf 51132995624981) (lf 140203907735783) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2467948 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8c54449798276043a3aac7550cf2038450547e18b021aa23cfc14b016a1e7a36bc6b916922d4435c899113622b245a48a2d133e1f8436b89de8fc317540ce8b3a8daf1ae45ae89790d7e257c34d856913da1f8435c8a2d133e165c4c889b115920f4c2e78b4907fa1afc35d865b032a2aac11d828d04de1b5c59682010c622cc410b80d5001e07a25aec28916912d6e1cf839d0dc52cbe3358698945b1ae45a48b2f0d7226444d88ac9145a277c2ea8b490d7e257c32b819d0a5e14cc1d281cd040e1f825acc1a304dd2d5e2b9852e96ab29442744a2d96921ae4516856d16a30a3c4f84a2d8d722d4451689f096a70f242744b5196921ae413f8b2512892d3e33689448fbf1f7c1bb4b4d839209ba53eca7d168128b61478b488fe728b43f94b4b8a1214825a4c6b9124d2d1e18d856b0a512d160aa80f296870c6c5434b418636102a59fc1990a5d2cf62c686a89677195c2c8852e967319a459bc5670d312cd62ed86e2966717542974b31864e00941d64b2f851225e23f0c2af12091d161bb87450fc12cb603282068ef320743bc4a138cae144450986da96570cb42984a1994321dd2594c1e104092c9e2878689069615dc2aa4afd8cfa160457e4b258cda1a62563cac70dba0e845644b1b892a2c6a3fec86d0ff92c8e1d385a507152c860528b1f88e2043258ec09700f92c6e1f8841e9633143c19485770a612c5e0cf83350a612c5633486969627199434b4b118cce1a5a587c4cb07ea10d2586c3f1083108ce119807c9617144429648e1961a2c2c4704b0d8d36156c2b485630ade237446f88d30a1e1a5c332866b0cda2364466834b036e1552585c69b1616234c34b855b0cca199c334866b0cda239c46f88d9119a17fc1a581b70aad2c2e34d855b0ada159c46e88df0d2e143c33286670cda239c4668b098bfe2c1e0db8550954b1ae45524b058b2e18da581c323083108d6123823500f91f6e33386948e7b1cf43ed8376960308a41e6862495ff167c305821d042e0a9a563c6e30dbe16fc2e78ac695fb0d2c550865d0aa92bee042808306012be609d847509b51bce1f484268de31bcc31c86f095ef18fc32286ee8feb21643fa4af58ce60b5413b4af38e522a3a578c5ad04052bbe1f3843895db0b9403e82e782020b9c15442e583b60b92575c3290a592ba62f5861c95cf195c37047198e322952572c34b087d2b8e289852e95c31f741bb42e585ca0a9a56fc4d30e152b76157895c95b7274c15e88fa95b30bac176807c95af1c5c56ac4d10d0a1c2a569c1dd05590b6e25583ef08350b6616c82da95a312f43774acf825e2aee15482ad02662aea566c22d00f92b2e2c986a88f331e643fa4ac98d762b1e35e838a958b19b434b4ac3890a13a2560ca71114d2afe0ee8200957b174435f87150db92aee10a807c9573143c2964ab7831e09ba55ac1a31567175c297478390c61e0a558c5ad0c612abe2878530955b17242974aab8476174431b4aa987460e8436d4aa7851e229a552c5ff0e112a8e35c86da95430d2c344843a953f19ac34b4a9d8cfa19fc1a84a9b8576240254cc64f05512a5e1948530952b0c3c1888370904f07fc10083ab00cd0b6e16d807c8fef209c42687f69527083c099807c8f0b1d4c3c24231846201f2548c8471047218c411474d90461d344238624951f174436e4a8d87e2106a545c37306e20e6c19f474f8e9e205a544c6dd0dc61aec50b4a8787d21022542c68508712a0e1588908950306640e84a7f8ad21a523bec85d0ef91e5e43187968f3321643cc4a7d89d2293e52787f294f7175c36e4a79833216440e8479190ba1e42267c4cf08f529de32d86e094eb157c34a497f92fe0052539c3d906e529c614b828d124529be14b829312e929b62b1869492930fcc057482590b22092442c949110a0052535c65b0dbd1e4e41f879294d322b414488a694cf090c31a4a658cfa15d43544a6390d6204a530c13b02191e7e13b80f30f3e21b43b84a5f8bda179c52ec06d06ee1d8c52dc85d0fb9296624f841a94af12ac36f4a558d721b72529c49d083529463e0881b903a206a527c863102929361f7843a949721844234a4990d62112416c85910591ea63a987a8948f163c2974a45890e053c272486b90da21aa521c82d10b221c2520c6bf0cc528fe09b80ab01cd28f60c981a7002928ee1f78438947312ac3704a3790e21e8e42c87a2946b21c4519c859100128c61f88662945f0fbc21a4a2d90c61dca05dc0bb07e6106a515c28d122128a603680490ec2216c3ab4a27819e09ba3b5c05f040d1d2e036874b0ed528960bc81ba8ff3161c3fc4a238b9a068c29747f98b9a14ba3a8c7510ff128862ca863682e7081c101817303d121864318860943f0f7c2804a1d87f2198a415c86d1055286e436879e943321643de4743800201b439f885d0ec51d0600087430e811f0e3a987c2942f1254253838a942b218c3f94a13892212841c54a1180de01c41794a0f80020ddc3a088570fbd12ce1c484b2941b0f7c12286348e9300043a5874894171e7c13b479b80da08ac3b0885b0f3528261508202940f05840ac807c940b0c6c2024387870e0052501c5410c9209d2500c0e1085127fe0d685ed0a81038e07184bf059a27f6213864b04ed27ee49e8563127d27e6194841893ef24ec2b4893e93eb256c4f9c2af1201) (ReplayFast.packedGroup 6 0x18142a7498980be07fa4c3c659083526161ef871f0a0916c611185b114b9260e1ef871f0c6d26063a5881092ff181428a85aa92fb07745db801292f7098c5d4801092c31b2423d49498d92042c265847a925b10dc21c8689069d243e1318261070923c61d383a3083d223e364888f0551234612d82e90d8a0a9a457c04b0139133e1f886c90212123c267489f8caa2a6244cc2631291224623886c91122225613082ac9127198420f48918d920e1444782630559154e2a986510aad223e0858384911726840ee81e100122226008886290fb0c3c20f487b83b607741a4807c80eb01d454a486d8cf22ef200ac8990029216e449885a90b3227c42c485790f2215a42ac89d10a9214e441885290a3221c428484d91022132431c88f12fd212e448884a9077225c41d483990f620e241bc895106d20d64508834906721f4419480f9116203a42ec6bd16510e2e446838a8623010418847b787722a7201fc03f14490d461dc8350869b0ee41a6434f87720d3a1a4c88d0f6d0c261d88308868f0ec41a3434587620d12184c30906910d1e1848346868b0c241a2438b91120e2a009c01307150026004838a802300441c540159312005242dc983002921664c7801490af22bc00a4855931a0052429c92d002921464b08014909b243c00a484b9302005241dc987002920e64688014906f261400a483593220052419c8f10029203e4bd80148f6f25f400a4385870a0052188c31100290c4e189801486f70dec00a430f861e005218ac31500291ed63db87b48ebf1edc3af475b8f6e1d6a1bbc80f06ed01b6407806c8003203c000482f90ae20ca3c6c8570f191f2e42b87ca903b2174570473f90ba1cfa404c85d10111ec642e87b08ec3216c3b047c590b620ea045c7c501151f8e42c87e28fa721643e9476f90c61dba3b4c8630ed11d9643187648f5b218c3d64805903a20123ebc81d0fad1db6426876c873321341cc47e9909a212a3f3c84d105d1f5642687d48b3b21b42ce40a190da0282326c8550c991f8e429864c8edf2144326459d906a16723b6c8390b391da641b859c87331fa41cc47658fce0e621bbc7e306ed02863b780a081171db4045406d8ed201b23b0c76100d91d1e3b2806c80031d1c0004743806a1d0a576c25b15d9038e33c80e28fbb0ed43ee4aff8ade1a6a563c30f158d2b3e1de8afe952b01e45674a8b952a2a2a514c0331451284e18a8a1296bb19a453a49ff8cee27fa594c3f116b92bf62268afc95eb171c59442e584b60b9255bc257156d06be1258af4806f00dc0d743d1875e0f42190c307064117de1da85f68bf30ed42fc44c987661322263c3b3098d01260198048869300e41a4434780720d1a1a2c03906890f3e1d783ce96f70ef45bd4a9d86222a7219cc30f06710f8e1db83e287cb0edc1f243e1876e0f82074c03d01d1039e01e80e681d700f40754a2584262892304c3bd0c1106ee01f81ba89b70eec26d43fb86260fea19bc30f066d0cee187833a867b0c3c19e460b877a182a306c3bd0c19146e18a851a89bb0eec26e44d9877613621a8c31106a10d36188834c8c1f0ef4307434f86220d3a5bcc21716f12c8608d8b2095f30eec57c4a3f807a28fa5dfc6890696153a5dec3e901c2109a155c2ab00d92abe2bc8aae94b7143c297480d86ee296c406473f8e7e00025ddc31b06b92a4e0ef82008f5721b43d54097812e2a4a566c239159908be11f822f00f92ee60ee82a6976f1b1c153483d83be05fa17bc23900f90bd617b807705e91f761bb85f70fba217441e4bb5854207fa5d9c46f08d61c2a5d8c3a70752080a5d7c03d007e2284343827c975b00940ff4bab84b62ea636381e1054d2e9e1ce83a70c652e963348a6c974701fc52e4ba18b9a14d25cfc56d0d312e7602f8172973715bc3494b99898a130c52e4b978dda1b4c2f285ad0c65282e18d852088031004202483f833214d221ec86d141510de21b865308791d9e344834b08790aae41f8766854b0aac32d82a4969f199c5a74b9588de11c41544b938cd619b449b4b9180be048219fc30f067d2e3e029809c8803191c2008524971b06645574b8b87d2101a5c4c5e50dd909061d0839d06d508c6120823085e30bbc178807c8e1f013c04e470d8e1e193c38644b386fe12ca5c3c5110a5d2e161de83b70c692e0e1f4842897030e242574b7f8b1214b25bec0d908712dee28785110c1d2de62d381e696ef067c2974b75831207740ff4b7383ba05fa5b8c10302452dbe43286d296db1ab4377475990ae1d6222dc45b0b3201541ba4b6b8d0617fc2a748018d06145c331474f89ca1d3c4004b238cb20c4c36f86dd08da2c8a5b4c64f0b9e1b6a4e5c9cb0cf225125b3c4ab083e10841f784628fcb1f941bb4b658b3e18d25b1c25504dd2d8623e8b5f8b5a1b825aec49508f52d2e2d3863086d310e41b4843e969319841374b3b902e13a2564c3e9063610243fb85209513190c203474381ba036c3a14a3d86362d2a50bc0e10cf209da3bac8590ee9267e15a86d50d7226c435d89910dae270450b8ac91142196432b832f0a66107c49380c114791dee2c186a88ea71d4c3bd47638ec601b215ac6b9124e26c435d89910dae270450b8ac90d7e257c32c899f083e033c4738a890bb60ad4482499f8d721b5c4e089911362267c5644b31868628b6284853e933f)) (q (ReplayFast.packedGroup 6 0x1cfa5a4c0cf16922962524cbe30bd62922602c521180a0d6263ec4b518f92b2e22a8aca99eb17bc2f48a5c83d3065c031820703fe16940f44cad8b06155a418c83110292b0e2d983c9147a2b0c40d8828945b157433785eb14592cc633885eb1661164e2c98cac8c531b7c31486e099e70a3c6494cf1867217541d08cef8dc2195c2974ced8a2614c429785d5067133ae21d8435027e028c0734ce997c6190429f4ce78c2e2f3435986ec99831e9c3d1880510e2330265fcbef197e14b2672c7610eba0162671c3c909cd3386409881f10d61f0c37886150601336e2eb8cda99230c0464886209853120c18c8c2919bf293c2024cd38d66334a66ec3e90849336e0cc8bee99b30b44111830099af0fbc20c4cd58bd62f8c37886b307d9334e35a8a5c8f631d8c3d882c299a314543314ccf892a106a5e6c3cd179933360708ccb942e192c2134cc98c8e149a663c5870a5a0e6c662c6370c5a08443074cc38b262f42660c4270c862b4265fc02f067129463838709096a0b142738a51060132f62db861e99771fcc5a24bbd977a23b2418ca15080d1bae29f8831105a201443884250c861baa53ec3c9029b02d40a6848714f932e635d86dc996f184c2914bd18cfe2f4265ac3e9080e109450a87fe8ea31d443d347f78a421fdc2024cb3851e2422658c7f301e532be35e86de97ef109c5fb80f2995b115c3544cab8e4e31ea654c14d01e52b1e2e486dd158e195c2964ca7900a20c2652c7130e11328e24e87270dbd32862cf86dc8ef719f43bd4c7d98fa1c1a64fc191034a0e1a64ec50f0aa9326e06c84b512593266330841a992f107c29586e0992b162c5564c9385662422648c7e90f7d323e50d8274842719fc2228a2e82f3084c0bc4bb984c22ee2646c26302060aa263bca1718ee21b20bcc17903cd08ce12282329917106420d8c89805a0cea643c6450dd932160f2817e9907097412f830e99030934127873e98ff03245b1474f8e9e21b263ec5e50a7d1bae33884bd0dd52e762fe8b9c98f719fc22486a898f31cbc1ec84570a0931de40287a698eb2334065885298e703941fb8aa098e302f41374c6f84b2095c42a4153879a054c5614a5f8c4a187c1e683c514bd31b616a824b17e228dc50b45819222160448f4c6b87f209643314a238a1e288a634c0ef04f1319e4aa8b271295319606580bd10c5318e128850d0edd3186285852085a7092c06e82d298bf17f4360870698bb1f7c286874098b7018c0944c5987d6101262bc5f30dd9051e0a380dd01ed315624485b90da5138e1d783b309c50c2e18583070809314e28785770a5d30266048c2514b931461fa8662989f011c07c4ae58d122b92626c51306290b4e1698276983b305c60e85b510392f064d680130012004442c49a1896a1bba444c9a1111122d635e86bb116a00245e04c4b8b921b6a5eecc4717b931265ea85cf12e531162e885db1889311e2e485d5188b269c0098009002200525eec9d91346173c009800917b9310e49085c91239310635d86bd17ad30fe2e38bd6987b19b44834bc1916a1aec35e8bc0987710fc21c834b08c930e60c78b2d002530de234840710170e5c4054c35817a032c42b4c3388fe139201ac035006603da618cc2f13da1ca44ea4c2f8e2e1c544e74623875e0ed4311439187220e3c2054c2d86260c543314c2b875e0ecc2734c29878a120c2714397880e0e5c204480b8e8a202c2464c2788d2131a612c30b060e1022611c5d70dc130860a2812d01e511a61f58469080d0b5e35b82d70bde1bb260fc409063e1cfa60ecc170a520c7440e4ae795ce14ca60dc2c917d9213e0a684870792213a60cc4e70c2e1bc260bc5af0a16148a60ac3eb08fe101a5bfc32516fd304e4d586e30dbe16fc2e786bd1539304619285770a59303e33889c69493292430f4c0d808603e2605c6bb0b861b82444c00911112f564b38bd4965300245944c09806a00cc07a4c0788ae2442602c8230fa1300e3b98a15168130062ea85c317ad2ffe35b82c915a12f5e48a8bd697fb167c3044bfb82aa052c46d4bf99266004c004801110a52fde3fe877097eb2a4430f484f909e188a5f9c0b5090e101a5f8c6b715a12fbe28785750a5d2fb635b8be297d7153c2aa821b0c152fa63758a3508492f9e23f84830fc92f961e583c107d9213e427881b09d12b463388ad097c719bc2f586ec97c31d1c3e58346967b113459e4ba980122ea25efc139028211ea5e5c5d10dc52a760048a9c978726ac5e58bc283b301b415587950f02076407e829c87db12e42608a5c81430fb406d80a095c326845e58ae0979300245e44bdd802220da5edc3ed080d2f6648a86e30dbe16fc2e786bd17af004c008800910992f560098011001221425e9c0cb017a21525dec94d17792f3e2db8b468def10dc21d86f7179d2f4622686a8977b2f2c5de4bcf8cba153a5e6c3c514b92f2e36f86e30d761af42ed80088fc319f43f04bc98022004c4194bc78696153c5e2c65d08692f0e36f86e30d761af42ed8a9c9783004c0088856977b1b7c37186bb0d7a176c5d4c01300222212594c013002220e2570c6df0dc61aec35e85db1113004c4444a9d8026004442a4a998fe2204c20584e9062e0efc1ba4a95844e1892512c5310a5e0e8c19c499185620aec476457b8cfa1c942bd86a8931f19cc13a498d8d06) (q (ReplayFast.packedGroup 6 0x36ce6d983009b6b0774006800715a6049444a84a9002536ce0aa88a685b30774006800715a60984032805f00260b6456c8519112a1b1c09c8aed05f234a410e81fd0b5526260ee800d000e2b4c130818916ea262403280130a322254694813900f936c62ed85c7002536be4908be3123d36b619184a9083136ae19580cd083936a638986b91b4f1b741d386de94ef29dc1374da593e2274438f89e8931f048c093808d00d10b5616a898e97030dfc5c04da38bae368635e86e095a7041c364890f15a52f6e0598bda9b3f1afc60586e10baa2fe25fac5eb17e9367625286d70dbd366e2ca862e9b330cd44494d978c6a0e7c3174d9583ca2252307c57f0c1d364e08381249b23090c1824d8f80c6081a6c6c19b10a5348650a88611a41362e2cb83e29b13156c31748958d8e22526c3c1db03fd3616364810705512ede2d28bb69b070a244834d8189321b7a6bfc6dd160e12642df8bf89afb16fc36e4d7b851e25026bcc5cb0b7a2f02612c6ed0bd230926a6c2c5058e1c2c362895a96e7098428b818916e5329e20d8d4d194d28be1f78a2f19d604fc653800501cd35de04881d09aeb174c2e08bc099e3041c0934ce783c217042fd85aa998f041c4b04c379ad21aa236dc2b5092a1b6a1d7c3af19cd12ce03884b2984b309461b4cbf8cfa32fa642c5cb198d028605980a08217002c0854a5387de294a52fc51919090ee61dc83bd0aa504de1d781368967010425946238c46297a61bc3b3186d10be341842e9587159456149a18c7a26825f2c3b317c90cf6678833c99eb0ed467a4bcd875e2f324fec67913f9333633c8ccc97330ecc5cc43ed87660fb259fc573167d33b60038cec8def1a0c37b41e9800e07a24bec26112f9067e2bc819e966315745984d73856e345268dc5d31a35028612780a095271714549410b8d92042a51ec56114792d5e2878b568b271cbc2c94cad8cfa32b2642c261190931c612c8c709823143c6084b7f8b962dfa4a4c3f7129101d603780749aab1a346aa495f8afa257a633c5c918cd31960678c64986b031461a4c458b8e3112623c5c3188d2cf633f8b3c92ff1b044bf498d8a2a26325e4c8f517912ea64a68ba8953b26ac54e4d2b8d8e34aa442c25511091ede02087b686a301041a8434f80820d3a4adccb312b52a4e0c88a929ae332a46b7c7f317e5193650b87a90c9935b63928a8e9ad707841564d698cf60a3c4934d678b8e1b72654c0e11951286611d86308c8f286407946199222191c48c41378c3204da3a8c751142d34e63de8300896718241a783db0a0613f40b084b2875b26f41f789c683f3171c37141f580ba0014017802103ea07e4154809d075a045c0864473828211cc26d488f897a31da085c10b04c6003c0028389111e34e41564d65836e1a2c64e4367887e0d9c21c4d6386522c2e2c88b0a993b15e464e4cbf8a1e153c5f5837f0b3e32fa1a6c0410699358635f86e09abf03344264d5d897a338a6adc6610869191e2b285eb0c8d356628b81b10aa1355e15f88389aab0fdc072843e99430af447443cb8796055c2744b7b96f614b2414c103024d14962848561063633fc414852496d71ae43858707043a2daa414c80510512dae6508608885f2dac2ff834d085e1c1a6a9c707028213626a8c18b03360c4a6a7c1031131353625484970011352e15f88ca994f107420d83a10675292e653842881d302ac07445f58b66121430f8a4b0da50b4633782d10bea1bb21f2c39f07c920c60a7848710612a46548852296f32de43884d4991d60af44a14d478d7e2ca26a2c2bb11452ab60ce8aac9a870af447b4d41810e28a219fc3a3067d23e64b5822711f134fe4b4822711ed34f643788610da534ee20d841901820c3a69cc21503cd34de2d281e69a6b14242ae8522906320c4272459d84b2214209bcbcd0c2e1672074c13701d1294e2208a529a671334361870a8047008c19f425d84ba0c425f4c2bf1249067e287819f031a0c442aa4b2984aa0aa2375c8d51651191e1a18671097a1bac320864717d134c61f78441093a322a697c9ab0b86175454e4b1d825e2c72696c9ab0b9e16fc54e45578d1216141a5855693430f9c32189a108f534ae35f86c9178134a610a821902fd3146361868518a134960098d249a4f0fe4052847a81a7004400480d29a4b0044004838b04ca30b2691c5c11525348654486d29a3f1024323852098bb142c62e4541841a082c2a04d178afe2daa552c7150d062a92633c5731571288e2b98a22960f12b42e786e092bf17ec28a8bbe92b332cc4ad855b1a2e1994334866b0cda199c4ab89511252257c63389590bfe2c1c28789550ada252c1a581b70aa52c1e2ad8b0698cf06dc6334d1d8696117a68dc23b1659346614688aa98cf32cc4ad856f0ad2319a59fc50f0b9a2cfa68bccb30d2e256a68ac2891211344e659869b12b5020e043808309cd34462cb86349a1f0fbc222841a8b7319ec38e86a88b6308a42dc85b09a1b0c5c02183709a17134421a84370cb20fdc073813d0e15221612b825911091bde1a586f69a1305546824d078a0e1482682c48509c9332e568887710ea1ea44028cca9a07192c2144a638dde298c2724a4d87de111433f8213149a33ac09f841b1a0311ac26d4cff8cee03841a18b8299fb1cbc63d4cfb819e296267cc86f1046148267bc0b3016e) (ReplayFast.packedGroup 6 0x223403c807318e209bc065887b00f60464102417f8566253417d888d00f201cc15e82bf122a23d446a819d04aa2d6405e80cb10f60d2403d8513023205fc0df81fe884b15a459243e1868610921dcc1b70b060ee21dec0cb00c6049a1dbc063018604a2121c3e9097a20c204cc9a704860ef41db809907c2259c39885950c590f8612189a70b2a090c4d383bd076e0264316872507c226b222ac19d19290f863068630848711544d683bd076e02644d3869f0c62227c1f0824312cd227e4d3869f01320edc1de8a1888ab26ac34f8099134e0edc1de84550c59116e22d8932912b1afc36e46938ab61a4a3dbc19516c51a860ca82008387070c13e469f922a26ac13f89330ab62c9234ec1a316c51a065e285588c1b08ec1f04607832e363a207c19707cb009410343ab83561cfa16ac24b05a90e063428d0a82f7208c51e409987ca269c04c83810b9a268c0bd8b5d13490e0634b86690cda0eaa0e7c28912cd01ee12a807b00f20ab415286c504fe0be204cc9a7070226ac0e78099081e26b422ac715162226c2207c96707c30af447a43ab934a06dc49941cf839e269c0e183aa8703073c4d38595070226b439283ab837e2e121c0c8f507060de436585e308aa1cc420741cf91ea073c4d6809908a9073e4d3817b134a073c1c0838317ba0eac4a6809907c1116e13f891487c30abc4b343ab922a0a2435f891504aa0a9c5ae89ab00f601e41dd82870dca0be20e7c9a707020e0c1d58c4517ba05e41f081ce881b19a434a43e196ba0f921d5c9a707060de44d683ab07c223d42f1840d08ab0af44b3440d881a103e2c58243170910363908731136226ac337869687c30eac4d385cd07c20f960bb89aa87c32d744d143ab82ee269c4d289ab075615fc0db83b887572b1449941cf934a05ee2bf83b8826f12b424c8012823b011c1af41178c3e04dc30e409985122452048c091052a0256147890a81232fd41478607022e245404886810ca6194437282fb04c2026404a818d02f634a42ea85c305f2004c0a08499198d026635f8261113e0a9c08381e500261a846d3409584f602443db867f0d02194c32886e505f61afc06b828f04c2184400382c501321b8436f85ad0d3a1a7c04a84190746177c0f288950202047204ac611039e0cfc1b58a8b012a0f9204cc6110dca0264162827b012219fc340865105f61afc06b828f04c212b424c801303ca22542d581010b5a047617c8d290302247448f82fb0bd634d42ae8821104a21ac42486f10c3e089c47c84bd11f5024637286bf051e098430880910dc212b448a811d0a3207942d58099054d05ee2898b7481231afc06b809102ef0a3c48a40d78e4e129436f4099843a1832048c2610d7e184417d80d7023a0794153889502021464331838904f61b941478007001e16b42e1809907f60cfc0bb828705f201c41f2891d146216645e8845b089a1b6404841778dca0bec003817681330bec06b811d0b86079444a810104c21afc15385190cc60e2413d86e5000e12ac52b809902ef01a4038828705f102661f783510c2205dc1f283e100a602642cc8455081e0dc20bbc3ef06a20bec00389df0676103c206859906e60a5c029816881af09ec35f828f04c20df46d384ad0e4e1b842d685d507560e8c1cf89df0cc605ec0bb817d054e0ab408080d70d4e106206bc2fb15a60034003800f0b32116c06b812902d2025c6bb4ad3923a28c617d891f0aba17ac51882271a7e23cc51e8825109223ec1e48ae89463157430f88471046245c51e89108e9b15ac1e4874c93bf1b9417d828f050e0a5c35286a701220fbc1a8836b039f247c30c891a81230984003800f01ae0fec094812700ea05a457c8a3f012210dc1ba834e823b09ec35f828f04c2001c0078013020e1264156898f02fa28c408e411797ea1afc14782610c22001c0078d69077609ec591811713be144c0c6858f0cc614bc2ea85c3002628c4569811d852e035a08bc6bf077635a4130800d001e1c4c6d484130dba1b7c2528499002614640f28bb70b3e22543318ad90e0e045c08e83fb08561aa42cc81cd039e36e21ddcd69077a0eec4d887130e0d2c8e28e8d6917ea1afc14782610c22003c49387131b52104c36e86df0bbe126428c859f0cc62c8c38383fb0856070c3544b2397ea14743088d690d7e0984331828f001e245449387131b52104c36e86df1646177c24c817f0b3e0fec0e48707085630da6dcc3e101392fd6147892496eb063452346078c22145c33e81b10b060ee42a88295051e0a1c492867d0a2e098400680070d7e198c30387131b52181436f8b231122004a303c6bf04c2181a569c37d020e11b44c74607959e181a566c45708920d3231fc3c90c39181e28b82610cb21b8423684ad0026079444a85ab0c0e0a9c08082f885b32fd469a427b84f600340ee82d90c7e2dd404b8189159a08140808dbc8c7f077416c8db9054909ee006800715a6077416c80131b722252139c27b0c7e09ca6dfc671123136f61d3812494030fa45004dbb8c9218ec13a497d8422182a16cc00d000e2b4c03282d912f92dce0d88b7285ef0774006800715a60bdc4be82a500ca36e60808acd801a2b345ba4db5840607fc2d681810a4526264ed89e90b6627ba209c6bf14ad103e209840f02510bde00682d91312025c1078db502720bda6dbc6ad15a1)))) (q (q (ReplayFast.packedGroup 6 0x191457b8def096a1d9c48f414989820522115c30109d208341154e21841608aa044c157060202242744d8d851a245a6c3cb1114e1340615d88e2979f06642eb8bcf1a7e1aec2888a7b192a1ce21dac3b507661bc25e7ccef0dc6162c39c474d8b6e089c3a68bce99370a1414689068d0308b46c3443383163632109c86b143603642198680827f19fc687841d06520d3c109843b027e34024d3cc9b0ddd0bde17b86610cb20fc41f98313054e269c0f080089c230a9c71082ac97932f2460588fc90870e8c2ef47dd8a2e17de1308a40878f2f342fb87dd10860f1c3a54aa195420d2c70848ed92060acc4764e2b892a329a714c32d0a6928161f38a049c4f33d466986ec9c4b1bc437786b519e9388e3f8840499bf298c272864319bd388609c810c9c3f098c50e4c418dbe369c36e84990b7e22225eccc4117b1387648f857b1241386e3928b070dbe386636e84990b7e2f5a50cc6bf0172098c0818c8d055a07840ed8dff0242048c032849900211e7613181031ad600421d7c725143108ae044806d075e1e741154abf831e2afa70bc4bd148908960ab82250601385632a8b7c95172a2c01783709c27064c0d388548ecf21ac50d876696fb09243308b7d04ed1d9e1a587671c2303643404e0f834209ba340c68904e609dc0d4864515ee1bb425a85e50d0111ce3b38aa115f219842394e0d810e13a26adc6551ab5349624a8d249433161c50c4e0b8aee143c55a4e0980a2302c32c86bd194e107a703c0290675381636884049c071ab462a8cf49c03098c6ea4dff82660be2620c4ad1881378e0838de29bfb09545204dfb8bca06a42a94dd587ee37526fccb77067214b26fbc5971bed186630c891e9bef0f741b943fb88ee0fea6faca8311952ffe4848bff123111ce23982a8930f12ac4c386e095df2bbc2034c33897230ca6f9c23900f9186630c89209be30ac4465487d857e235a12fc31310f9039612f80e49bdf1bb416885f107d937b6117820680a31b8436f85c90e7100ee01d80509bd7002c0818b9100f937a62e78bd69bcf23a46f2c2bb1195378e24c8122821f043c09c812099bb030c4264be1897a33721d8c3b117c1350e1d08d429bc31b7c37085d10e71328665089249bbf242415788e888030c6c4118a1508022d020a4c14909c9377664989249a87319c2e48339005e2d5a5f8c4bd17e228d43794cbf9a8626fa2bac575197d376e69686e081cb0fdc07280af15f235526ecc18b03362152668c49709522f5a59dc7f5077e2cea315c6bb19a106e628b81b880430084017836e87a7304c1e9862b1b43368454e42db819e0b6a6ebc0c101a230b2607cc0f13e136fe6df89269bab040c0574dd3805a14c26e1c0090026370a6e8c6c309aa1c42537c2fb14dd373e3628c8c9b9b0cd40d285329b97176c45a4dc99202174c2e08a9c9b8f1b0c26a87069b8b23e43704ab383322aca6e1c01110ad37064548679117132960048011002620da4bfc1e112fd272e35c8ca48aab18b404dc09b0c5d06e60dc855480a3014403e4671939619cc33889369b73160c2cc834e90f70fbc43d4db1888e16141a58bc50aa936b62e38a9c969f2d3c4f84d77893212b45fc4d3f893212b454e49c59a7e19a433589c49a7f271c33a89e284bb15e42878b1704ba198a694c7150dbd34962538cc0933334944ec856d133109f6174825b04f934962b78569132d09760db825d1939342e0918127026202340b44cfd87de110c6d64ce787ee198a12ec25f04b9212e00480110026212a1c1c49d07de1104331838319ad330600880090026216a653c335065e32261c58c838022004c1874c498022004c004883a988b144c3314c39865e176429a49a78952269a5f5c6df1b4e125454e4b858d8a2e12407c013101d2e1612d866296eb25cc2df8c48807b00f4020843a96c30bc4385870909ae2c8e301807c963b0d3c21a44b3896601f20e0c1c106e52bb615a8a5695d31b7c2e38499111123d624e88f4945f0fbc517843a95b30d2c4c6487b89561b8448a84190bb60cea09bc3ef10f501ce039813684f701cc13d4ad380e6329a118c07304612b1e0398db085ef01cc17b4abb80e62c72069c07301a528c60398d24943301cc563423380e608ca509c073187100260398008802301cc008497b80e625ea009c0730025025e039809685e301cc1784a0780e62b62117c073045d08d6039823493bf01cc50949b180e62aea4d6c07315d901f6039807c935701cc503410f824204a4238810e934b17644d249a7819a0cc421049a5834a0ccc29a49a3896a1bc24b3c01f08412536306890092670fd46974915883200b420d48f9892a129c54e48f58832106c5548c8891ab00b40148126913f143c6058bea911b14543638ce690f7110c4fc47898d761af454e47318996124c34fc3f5198d18365e184a109222a7422dc6bb1acd0eee2c38cfc87731afc6114383883600b4641437991ee308c4db4349937a238c25589ee82ef12ac24a84a70dd501ce0bb8349135601cc3378673134a0ee4499434982ee19b422d417782ee1a5c4d541cf897a33020bfcb6109d104662da83ec80e701cc4d689b10d720eea04cc01d145101ee017833a80f3006c5144073922a01cc0e7400180021e240c3407382fe0264308838306f21b2c2ee82fb05660af415f894d122a23d446a819504aa) (q (ReplayFast.packedGroup 6 0x262c32186b30d6a334c20387df016e1d64024827f028e25021e9c597032a17445568c71040e018c637885504de348c08f83d28e9b05543088e451866052427284e9096a12f41df874d0f761ef450a87751622266c4e38597155a24045f0838d072202c41c98b4b8d7e095434f8bcf04de2a7413f81c5169628fc1564be193160ed40aa84270c26021c07c80f7016203641c98bcf84aa37545024aad832a08ec2e88d1b04022d2c69f8da08e9b055427483bf09ca12f425a814918660ed421386110602022410f86971316266c4e386130b2e0e343a682af12b61afc12a869f1a5a2a743708b4b055a040c08d8a059bb209ba3a6c98b0602087c27483bf02920ed4480822b032a174437682010d562d2c72343999cd6055421380df0e9a207c40a88190f8628541808b11153224040f781f1044a0abc4ad825515fa298c50283c106320e623a6ce6b02aa109c06f8c3309ca13a41e583c10d2e1d343dd8a15153224041c98a05897a271c4c584b50d7e095434f8b07153a2bf46f789e3155a1a243158a0513b52bf63218407080a02c418d8aa184de06744ed4a99979e065411d85d113b6081c5a08063113f02c4637826e8e9b055427284bd138e262c27483c1096a0ed408886cb06021d3441fc2af0442256c5f286bf0d3e166c5838a9c8f6b2bec07b474d829208ac376861b8d6e1acc35a82c30f6a1f921c9c2af12b50e3e1c783931991184e1e887ed0fd620743b086b318ad11ce2888d3e884f1a5c44d40df9c5e037c1e3c2cf067b0a1c48340df923639ac7178bed12420554486887f01be232c05a8487023a204c40f881510d61f0c50a83011bce102c1148317067a24745f98c15063a190c728433d8b1e175c41f411d890e02d40aa8c33148a385c0a484e91c4a2d4c25a8919079a244422682870b32241c60c8771181a2a6206fc91b1cd638bc5f6892102aa244c486887f067a11f4241847f01be204c40f881510d61f0c411830119b2089c1148e2711d2394426084010c8233843788cb71239037e48d8e6b1c5e2fb419e847f090611f4088892102aa244c486887f023a2444291891d078e32cc2c088770f861ea41808427123212f45f884e701be186c309442782aa244c486887f050e241c16981af05aa184c06c81a90aba2bf448f43c7923624840aa8913121a21fc365829b0d7e35842d6874d0f721eec3fe886b104634d448f8213123212f41f4842715a2139c37880df0d6617bc1e3421390d6286c2268287120e11cc1098aa08e9b05541808bc5044e08a443782c30f62208c3d984c10e8a139c30d8c168a47166448d892102aa100404888e9044e0c043dc87fd10d61bc42f5891f0cfa2f8444f411d923639ac7178bed067a11fc241847d12420554489890d10fe0f2467184b5098212f448c8091123a15ac18d874d11d2148c65986b70c261ee43de886b0fa604747284613860233645e2822914ba21bc4118c168a471afc6b0869f1c9630fa048c91b097a246425a89210122377c200c1991cc502462c7867f0d96024434f8bfe867b04444908155122621fc3658c1d1026207c40a886b0f86208c180821f044e08a4474833d06a6160414d87b109821bc45318ce10bd6184c320891f0a46336c48e433d9222100419e85d70332363a200c91d0ad6100260ec1551226243443f86cb1866052427284e91c4a2d4c25a84bd079a244448c8599089a0a1c33f890718321ee4410830119b22f143d8861b044e1d8c43b824b11d230743d48277123a036472c4c199226243443f8a1b10d638b43b38e2704ea06b448f47b182aa0c0466c82270f612ffe35f8c010dc212b45eb85111c7e21341318ce697db1c941d78bd90b2a247446580b5048624646618911029a0efc5558de6978b0c041148c188eb700743ad4b4b8b7e2d2a34fc4990d3d1606488892119662ffc35b82c917da19fc22686ed1b5e1bbc2c085e506962efc25a8bc497c30d041a58be112312f663928bd91c3539be2e786e29cdb28fc6854021804e0084093812907ba04bc0b44e6b9cd239145534e699c8a399e34b88c29ccb16645e847ef8baa1b823adc40b09d203e4043839106aa0f44024875b0fdd398e2c785d719dd398672880490d661cf43ab4e5f8d7e1b7a728c6ed1ca21bba72ec2bf11b5396e4d6823f0ed5310635f8c409523041c6f1812700be05a208cc5eb0aba2f8c66a83c50d66190437881191522187272cc4390cba2aca6a1cc4b1a86319a72ac6df1b4e395272bc5c703c208026c9c4991b2539565ca84b09ca715ac5144e2589060f142744c9199ea389c712822309c2324260cccd90602389c2608c189ca3130467a4e4f83760742726ccd314ba33d428587689c9712b4724c5db0dc107ee0838de3024e017c0fd816902660a922f8c6b3143621ac13a86ed0be200da723cd3f1bc1388611586ec989b09c414c44e38292138c710432d8b1a14d4297832d189939166c3828d124d390e6fd86ec99d317ac415886b19d13906146891a867b163c2eb8199067938fe28885c316ed333e1f88cce9c7b171c0f08af5040208e40334e3b953e248a71cc28d11952ab62bf8aac999320943fa8cc9080938de14689249c6b1a5c4914e3393de0af44804e31851a328254ac56b0b6e0f2454a433d867a14d2556c50f155938861808e2109d138be58889229c5b21ac486887f059e) (ReplayFast.packedGroup 6 0x2cb410385bb80520ce22b8c05903020a3c15f82bd05661a5c4ad854384aa0e3c137446d84aa09bc13f88eb119a09ec6388c74879730d45b1438f920211b447140598dca0bec1fe8059071e0a3c1e5453f897a223c43683d3946a2bda1e5c3c7124a12143568e45114e055453184b9098237741e58089811224943568913121a21fc409881f102a21ac3e188610dda36cc36985e5043e16b42d88d9b1241022649286ad114e12140aa8a63097a2464486887f011224847128b5307a6244459e891c81130a1c48389250d5a229c242815514c612f448c867f057e232c15e88e90b2a08ec042844d011224421e5c9250d5a3914453848502aa298c25e89190cfe0afc4658ddd057a1cdc2ca8287120e1a9c04240898c22249435688a7090a055453184c109720af4489890d10fe13a41e583bf0a7e36cc1e0879b10ee21bc104820b0f52285443082750da6192c2d684050c620c5c18d8b7b12390216474823b0c2209ec49286ad114e055453184bd1232130425a8913121a21fc44080891026207c40a8a1b10d61f0c3a9886116fa1bb46d986d3041a16b43cd808501f203dc05880d91baa181c4264089847618443568a63098212e425a84e9077e14fc6d9808907821e6c43b886f04161ea443082730da603642d6843907ee181c189453f8d5a1ee43dd886b10c21bb436985e51561138e15e89ee898f0acc4ad446d84f62f4a22dc2b311550e3e72280590e6a38d41c780ff859e03fa1f6c27f12850e3e1c782bd162227ba1d9c2bd11890e3e7338155084e0f443568485057e0acc588890112b6238c0ca827b17a61a744ed838f1026207c40a886b0f86218437683010da6179410f85ad13122cb4319862f0ed6362a1c7c901131612143568a6309720ecc27483bf071e0f4c4f4823b07da0f0443788610da616b431982010c6e07840ed860e87db1ab43dc87bb10d621845cb43d38d5a298c25c82ab0b6634f472843d18d2e27ba1c7c5bb071e2dba1e0c1491c41037e5d883a9174e085c0b9405981be01621ccc4ad0fdd0e56323830087232604263405980b22c444e8435590162a22168c2d1006b1f0440d8155044a00d206fc28f01bd0c2e3ba8d3880b3037c147805885a31ef43e087751036383407c42ab84520f345aa830084870c1c00e8cf506320122115c6b714c612e4712830b1ca10896260814914c620540eaca151511027e2d481e6806b13a461987b90f761ef44358a150eea00d41da80f908162a241c88307013d006600c8ce4828f17440ca8a7682331b7c35f8bbc80b3016416780df01ff1a5c04cc27f1281016602c869711c60aec04c409f86aa3944309409980b21a5c47184871cd602d44d48155013e27a407f887710de21d43e18753142a206c66c80f9081605240448b53013103fe34b809f13d21ce4480805911c6121c73580b51136262c0aa80df1c8a03fc3dd87bd0f8228543ba881b151203e4619814909d23894376808719e903fe5e188e3016a226c4c589a902aa0c041588cd90452256c35f825514f6369c13f89db0962090c08c846b172a11c423689c713c60ab434481db05f204f461d409f80b21a5c47184871cd602d40aa8611013e21dc43788750ea6285440d80f90eb6102a04fc61100b21a5c47184871cd602d444d898b1352055404f87bb0f7a1f0450a87751036102c07c8c33029213a40438391028d027e30886971202016447184871cd602d444d89a902aa037c18082b112b61afc6f0809f103e20543a98a1501f22bec5448a630dda1304106879a813f238c15881550602121c05a889b135230cc5228e17029213a404484b5138e07541c683c1072a0e44258899b0fe21fec236882b0ea61e14079811301b2027c07f8ae50efe1e044f187cb05560b441a2820d041619042a141d582aa121c2748089029230cc158895b04aa184444d898b1352184c11584e30dda09fc3228afd1282323c3f8414786aa184a02cce6b028e1ce434b89a91316226c4f482211202089c08881550602016423e8e5f072501660aa87c11036389461987bb142a1e5c3dc886b044e052427483cd1c4e394435586430d662f6c36e84070fca16b405b875f0e9201640ea81f284432f0c22d8d3e828f39ac0aa80df028e11f434b81ef1202088443b87c30ea60c04157821f12b61afc12a86e10c5216fc696810b020e3764156826f02f202c460681d08443037c0a3847d0d2e07bc11282211201089635586b7160e1b844ad8d2d04aa042c0838dd91a8e0ab4137827f042a032c17c8dff00de01a46c942218dde2b4425a89c7055e256c0f8c6bf0d3e376a0f7c1951bc2346c3c441479cd60554213861101be39140a3887710de21d43e18a1510360c040448c2b029213942748b11043e12d425e83bf138e07bc4cd859707a62404157822112b61d8435f87eb160e0f445a580b1072107be25e89c7131612d454c883f1201051e7358155084e184406f83b507321d34409881f102a20ac3e18753142a0c04588821f1336165c1e98901044a0abc0f781f10442256c35f8255160e051c1f684b5098212f43a389c70f9620bc34f83451a5a2a744af89e30a7e1bb42f28631077e1d9418b831d1616276a29fc6410c861b9c202853f063a15c21f6c6ef0c86337c1cb831d01622a820a3c98b076a0554213814714c62b4425a83ed138e166c34f8a9c828f))) (q (ReplayFast.packedGroup 6 0x148468f80450a1a02cc00045f18cfa115c56689110a9e0c6c68345af90ca20943fa885f120e0b3c48f891310fe2434041814502a216043b1831b0ad6148468f850d19ed16063fe887f120e24441d8857588ae1d9c50089188ae316cc35680830bd615742848907059e2f8c437887310461f9c3f48a3d0a4228b430e8911062e0d041df859908ae0daa2b2c7f10c921d5229fc297114d05ee2b2817a8a472f8c5218b308a3f0044004880e8a17128459a44e78802379408c44c18d7e1b7436f8da70b7e12e62488dc28907174457986e3094222d2128c25114c90ffe24886ea823323a414d86bf112a04646d385c707fd109e4658401894a397a1ffc49117ad0fe61bf8c8487c3040c09243c7849606bc32687a30a0e21c45c4854e87831d1c50d878d142e0ea6139824d006d0d7651b81ae861b201c51987a910e2390c139430783422d8a168c82900ca0892057c31b07d20d0c1ae87d1142a208c05742c3860e0c34290429d93560492128cacd0ae9090e13d81290246018c081884c8457124c25182258f3a1b1c0084213919a31c463a8b6283f727a40f7c729182612842488a9d1a5a32e20f6c689178d03f639480fc82f707542db817b108d07561138cbc8327278c1a9855b0ac215944ed89e90e5217240b689df16ee0ce41bf83d5198905b6394858b0b92277c29640b9817233720a4c1a1031e2152095c18b10b1047e2cb8a72823b0fa41f040fd8b92277c64a40af9c0a28f2048c1950316066c41940898576236a041c01b01061a5c4e840858566254a041c01b00f30a3c48d405982a21d8a024c19315c500d60818d0b105202bc032865907f21e7200dc0791c6a1b947228079114e0554489890d10fe0214492805903020f1c5f68921006a07b411387b90f7a1efc3e0886b0eea1fa440d8c331c4a03f423e8091011203e400d8049079a011c0418621122212f42f58919123e160437286bf042501267288c910d66130439e8ce30eae0122048c5ad0b6e1b8448e8657148d02263728e4500f2229c05b80b302aa021402c8925078e2fb4490803503da1ee43e0881b01fa11f43df87e9044e02244658913121a21fc08e83cd0c42139c2f4809117ce24740c18748823b1b947228079114e02dc0598155010a016449283c717da248401a81ed0f721f0440d80fd08fa3894619886b0112232c489890d10fe394464886b309822f9c67187491222060c291891c81fb389461982ab023e139201ac0790dca39140428925114e01641e38bed12420554489890d10fe23a407e811d19661adc01a847d08fe120c200891d02561ee43de886b0eea16046278e5082571adc0aa8913121a21fc1808cd90452394443b88730ea61ea43f480f9003604ac169833c8257297467a8a291ca616bc31f403582aa089401a411d81fa01e437288e900b239144538085124a0f1c5f689210112232c0aa8913121a21fc14d86bf1c96047423e847f0906358420085ad0b8e24745eb810702561ee43dd87bd0f7e21ac50a87750fd2268407c840900360c6c28f8b011cc104ae0aa830119b20b0c30d82290f6639443c9874510de17a4285876902da075a08ec155044a07bc15587b081fb01e437288e900b239144538085124a0f1c5f6892101120554489890d10fe02c405980b7023a32cc35b80fd08fa11fc24183ff080224740008c630f7620544378bc481fb055415580fd0f721eec3e0886b142a206c11540fd8d6e055453184b909820aac0598cd90ec61df467b80fd04a205b414e87af0f5a206c43783c0823b01e437282fb00b239144538085124a0f1c5f689210112232c35f8e4b023a11f46b085c703f62f5a08ec0850dca01e449280591c8a229c1e38bed1242022446586bf1c9605540c082ab023a1ee43e0881b18661394712811f82922d4c25a84bd1222246422682871832241a08ec29b1196229c0aa891310fe249417d83010f62087c0958e5717ae1264548408982aa244c486887f016a121c08e8225102a075401a40798d2e01640c080790dca0bec042828f07a209bc12a865b18de256c15888e313e608846f080630e721b6411d820680f31a5c03c80b10dca0bec02c808501120a3c12183d102aa109c0c0898b1352238c5e9816b04fe250429f89c7023e24040f687b90f7a07bc435877508fa11fc24180f301f2036c00d873f0e821e2c3ef86b30dde1bb425a85e90be627a42f881f10496256a0f7c15505a107b60aa81ed0601047e11087390ba208ec0f7811f040d01e6058824302aa0224243869700f2087c168830080f3090c0aa80890162121c11282fb0dca391402c8085051e0ac415d811107fa0f442138181131626a44ad89010d7e395c6f080670ba20e9c4f48a9d006a119c03c406784fe103c103820101aa0ea403381db014a01bc17c8d4684870a3c3728e6880f32a245278078806b0554155803519b21d843ab8a63097201e4409881f102a21ac3a98a150dda03e4121840a80f30554155803519b22d4c7128bc510ee1d4c03c80f880e7047c24c8073158e077c10240ff8562228a044c28f01fd02162b88e350ae21b9417d84850d5a391445381550c1e298c25e891919260afc46582bd0d9619fc143890701121a9c39b86a5010902262b886e5090a1ab472288a702aa183c53184b90982324c36580888c1f15c47178571078d161e2e685870a6a) (q (ReplayFast.packedGroup 6 0x16341e342ab8b1a0ea20abc157055500ce3468382803300cc00c43b5876a389a0fac06f03e9016635680588c1719dc50142d98aba0b62260c7290981120e394848286ff0dfc71e40818cde33a200cc08100310976345825c8be71a1c5b045f1882631021d8c6891b61047633a811c807300e41d842e784b60b9a2f7c0531bed16be35c8d288b271a1c5c245878af22e322c0c4991b4502e606280b88aeb127469245718d0a37422a1c6851b8d14fe33d89ca84fb1a1c13e41b98d1606e2293c5d11ae914962e48d788a170e9470344f3923a247c25cc50f1565122626584fe88d32f241cc88fc88b73004370440388fa308a1e8c4a109710d76000835d07a10fe66408276879f052c05a80f2879715e452d435d8d2e0d721ddcc2108d230220a8c15104520c021aec4c7057a00044808923057e0d560ca854286732f8c2848cf884a3148406e840301e507e61468ddc82db000434a8118823f116c15f88a3114e0af4452819504f60f2a08cca71118503f6142827f114d016635986b50c860d52000c0830002016408f8611051e046407e891f1c3a19f456681bd1939047e02c800101061b941fe8119051e1c9c0fc891f06a6094208cc0590002163c041828f123e249433e850f057e232c6798ca116e606645c68bef074617145eb8493020e2354059c6c9110221344878a1c80b314dc000858f0a3a020c37283fd00b2184439783bb06a20a3c0598c4301fa05b44ef8b7707f20ce422b81c7023d02ce041805900020a3c29b83bb06a202cc4888457023e164c0e386510ff23282059c00100b20a3c49282bf11960ff41a98ca1047606642c340598002163c04180590e4e32ac14380b302de0a3c4908907059e038408c8cb303830d7460d40598002163c04181c100b20a3c4928911057e232c15e88e919e6066439883c791020ea42ec85c517ad0ea629a832d064a089202cc0830002070414385370b1e0d440b780b3015e0a3c486887f1226249448389110d5a038422b8daf10ee21d43e187530f52201450b827310da09340d684c500b221dc3a980e1061a343407a430d90de285454340af850e02ba0e0c5370002163c04183fd06a60d3c0b780ed038219fc2248c7b161e0a1c1478925057e0af446588e9033233cc127865d086a33ac27984ef0485093e2978a250bb2171400441c182de0a1c05980af051e14dc49289070d5a33fc51a8dae815f0b3c147890680030004057417b8ba22252000c083000205ec0fc81c1052e16541438cab051e229c483891901c2093c5ec88ca849f052c05a8cb1168507e6393828f1222247c22b87e08383020c0b78727051e248448f867d0b060a1c3548cab120e2b3448c82cf01c20fa408c8cb30d6e0f1a08cc4010232232c11381b5829602d41ca405999ee01643da876282f7020c000872707fa14dc0b7817b0b2a32ac1a881b5051e244422b83d9023e164c1b5864f1552008a0dac08302f616546558727050e0a3c483891901c233fc40387ff0f5228540d78b43196602d4213417b81061c9c0da867f089232ac2cc8db9051e2c3c49089110bd605ec474811919660ac446584a503f2142c5eb41b581060a1c05983e90a1214dc393828f1242241c2f5855d036a1adc2738cb2836b0b3c49087271b5e1934439824b0fd232cc0ea8118825b168428d40b3851e2462000c001015f0a3c48e400197ea04b40578083050e0a3c48f867d120e0b3c489887f121a05bc35685950e5e31ec2c9891912220d341f480e106360c3443684c3057a06d43f888211686101405980b709121b4462e85270c9a093400041b5943621ac13986ed0352179465640af825a05bc356859501061cbc2848287038219fc147890d10fe241c48c82cf07d2193415e8ca1049a093c0da80af180d07060968287051e070448341b5847621fc48685090a6e0ff448c835107d21934126824f015e24441ec836b023e18dc2e98022815f158429281b5015d070616780830e5e0a3c43f890d0a1205bc356859518f6164c48c891107d214942b082bd0c9a02bc126824f036b0114000416f852e2a9a096c28f12420a3c6ee828f123a249429f829b01061ab42d982870ae20af4650890d10fe244c48f8907059e04b443b886f10ea21cc3e187a910c220143f48c550da611f424081b50452088c0e0816f01ba09dc1398649049a00dc3c58791103a075c3b6416f80da39343ca81d7049a05bc13a42098a4231842868dbb103a1e2c01b41c18bd233d440e80dd0f160ea413b41b58d5a31541438907059e160c489887f121a16cc26f86e50602050c0a281511c06187c310856b077e24441e784570fda1fac27f881d0ec212d42cd820910da182c48c855706960702096c907059e15c448f85830cfa0afc465891310fe243415e85b30d5a020c3768b6d0bca17a42f784b50b023154369847d090220743e48059036a08a430a86171c062e6409689190612112421e8bc7122110f618d8c0506b2192421e87ce836b0b3c48f808306021ee43dd87bf0ffa208c3f481b50ad624441a38574836b160c33e88810c4a17c41df84ff135606d411681db0aa2141c32e85151b6a331c0328bd680b3051402c4581896a17bc2f28907059e247c2c1887f121a020c42f886910ca1f0c3e987f5104a16bc18082290c2a185c2f8835f122216043b384c512310d7e18d8b4706be) (ReplayFast.packedGroup 6 0xd042b5831b01b61bb443b886f10ea1ea450a88230fae08241e1835e81b70c6c2b586b7049619cc2f48617180a10f41ac850d01ba036c3e787ab03b103c6372861100d203b405c827f051e250433980830072007402288e300b2256c2528689059e042443b88750f861ea43eb89f5060206bc16a83c701e203640d489db01ea171c2ed8a9d09960fd41d8843f13360d042b58bba81eb06543708a7701ea1aec35e8bd312fa284a084c6e50c2201a407680b904fe0a3c4a08673010600e400e804511c601644ad86b7094a1a2429b842309be0b3c4d4898b11360b5c37686ef0bca12d41c98901078e18344ed80f50b5a1b542e385db153a119c1fa847b147e2b9421f899b068215ac18d81090f721eec3de8a1b10461f4c10483c306b104260a88301028a0e4207ac1950dc229dc35d86bd17a603d46ac405991c6129444e82550d7e019c37081eb159e01640b089b1147e04545e74059894a01646ec826d16e1016625286bf0dc2042412a868904de2f4c28b81b11bfa156452f8431085a177c1cf84fe808b07dc0348111003a00e413f828f128219cc04180b901da1b941fe8045021201644ed41098d12143c2bc819d1bfa24cc297404585f6087c1138901032a18345b18045032a395c5b18b730d7e1a2444e86e10bb62a744a484cb07ea11ec1c28dfd147e007c21f854d0a8e074202cc0b90d7e01a405a814b00720074344827f051e25043398083059e06d418080d90f76285402c86dd0dc211f427784f715dd0166034814b04fe0a3c4a082cf06021eec41181b501b200e400e86890ce6020c05c85ad057624042e385db153a132c1fa8ae51bfa266c283856b1415007605c827f051e007447189410ce6020c25289e309be0b3c03489a91316226c365805912b6092c35b8c1b10ee21bc3e187a9142a05444fa81af05a60b540ca8c71035606b43a18763002e02dc40488550212276c2ae8509063e1dbc19c840b07d616d42464109832a302c2eb858119de03d60e68a1280b302e413f828f128219cc041801d11c612944f185eb0072137c16786e507fa1afc37085ad00ce089c02c887710e61f0c3f483010c3e18840a181930aba0efc4cd89db088e122469740598b5a095447185eb1352262c5f186f100b212d44ed869f1a5d019e1aa890080b315742f5861f05b2211c0c08a15021209ba00ec1f704fe0a3c01c8423128202e435f801c808b1b64033401d80d202d40a589e30bd619cc04182cf1352262c44d80b90dca0ff402c82290446089c48080f510ee21bc43987530f5228543f383cf01f2037406d87630e961f340228a29068a0074516840b0806276a022c9e31316226c0c980450756182a07ac5eb0ce6020c26f82cf00d22f8c37886450d6a1e7c06e839080b301a405a814b0bd619cc04184df059e06d418080dd0f721eec4358a1517c61bc432186b30d6a309c1cb880c807309fc14789410ce6020c26f82cf00d226a44c5889b0172271c07080f50a6e063447184a500b2256c12581af18ee1e843d287a714361e8c26184c5142a208c3ea88050f7221c45c1815113ea0b5c0f583c7076a00e44ed85b5078607062b5835e80b3238c36586110dca095435f86e10b5a2b3c02c826f032a37640c58103191a0ab410a8d3680b3238c4e380e107d219cc4d4898b01622f4c0d881c10b0a154c1a084290ffe28cc50a887100b2309437741c1938e266c1a685530ab615e44ed8ac90aca2d0a0c6c06901c20fa433982cf029602d40da83cf17ee08a41118771098a0f0207ac27f051e250403489c701c2278c1a880f50382256a07ac0b904fe0a3c4a08673010601a407082cf13c617ac0b68771079e238c252882104aa1afc37085ad01ea09bc0c0819d1a6a276a07ac0b904fe0a3c4a08673010601a407082cf13c617ac0b68771079e238c25286bf0dc216b442287f109be26a44c586e507fa02c41c7805901ea089c5f18a4900861884186855b03260efc18b836f133505b63398a1b10d6321c50b410981620162056c0ad07f503f60048013185902e61ae86730cce02e41ae86670ce6023e13f8d7a80d303f403486670ce604240478922821301a4333867301720a4407ec0690cce19cc4548287118502e619e8922811f0a044a0403b80760db2034c06906ba000404780b902320a341d4816c81730d740348001011e230c45280b90ac615a445f83c7117902e600087db1185023e0f582af1a32377a034c3d10dca020c000835d01fa046435f82fb0212057c252816d0ab6158c2b4856f011e0dfc35f88ff11fa23cc234839900aa378c6c9810b018601a4419408f894a057c35f81eb051a247c48e891108b60e6402a8de31b2602e40618069831a06c4034808f03a104260848e3907a318441ae81091146020c25286e50002046435f88a704aa1b8456787db0ab6158c2b4856f117e22f4458850f177e0ede54f88b886ff286413d8c23076e20da084c1090562346454141f78562256a084c1090b1a0aec279835c82130d7445382550576229435f811101fa020c37282fb097206541168b63004a0f4437085db03ee370c15682a702120be2012caf5004a0dfa2c6c00102310ea61d488e889e70a3447483a90fb512e6000835d02321afc07e80831152229c45281951cae0f44611842511790f1e2bc84b88753156c2b1856909e507d61be81f48707))))) (q (q (q (ReplayFast.packedGroup 6 0x113402c8287050203b401c8a4d0cfe0fbc01e828f124a0afc46582bd19fa36ac4748cf304f60c340848310807301e402c4001803600040578039051e1b94143867105020cf4167891b123201460708050815f0a1c14080af051e246c1c78924815f000403cc28f124a0db46794051897a050a01cc457093a328c32c86bb0d7a245420c8323191100ce3928aca803702bc49180af00720ff401980790d961b9417d801b12b6014448081950562238c1a48a270cb63782028c393003700e40198079003602bc365828101da1b9417d86bf00a2044415d8901032a37845b1802511f1014613f83fd11c60d240678e6d179d00e601980af137a00e4041403380f2006c21180af113a0a0407681ef13d201a44de83ad093a11041a2841900a2302c0fd8513194e00cc265885d147e24b2028c0af0036108c03c81ef13d201a41d689bd088233ec471849d083234c41d186e10d7e07da01cc6730131006e057892300a2256c05c86e5015e303c03c86cb05f600e44e8801b056226f44718349019e382201cc079017202bc0f789e9007226f424e810b1202175c0d18c2314ee2b9c20a81fa82170e4c028c0b9015e0a044e386e5181e01e436582fb0d7e042c4e8801b02aa12f44de805108fa23e41a484e5103e1f0c0b683010576248c10f89010346395a0b6c2c5059e25045d58a9a821702bc49180af00f21afc05c828104aa07bc4f48039137a12741dc86e1120234bc113810b1c260ed4471814b035d02e60578923015e271c3728c0f0172274425e828104fe250416780e10287073c50b83d3199902e603c80b9093a050c4ad80af056227d447181950c1a033c5a48a2709f631bc4498029025102e603c80af017226f20a1c079015e276c4cd8281138e1b9460786bf04aa07bc4f48039137a1274370827f12820b3c070816d13c60d744808227035e050c0a588e3075f033c1da8123020637621aec255113a06545b985c70bb609bc54e80d101820e120d7c0af138e0a0413f894101c20b3c4cd834d06020e543dc80b1169a0ec20b6c5230c86116a057c079050203b43728059051e05b433f83ef036a0a1c526834f1b7202bc28783c7162e377c3ee8402815f0a04076807900b205b40da84450dca0a1c526834f0af61dec1a0828f0cfe0fbc01e80af075e256c1f7891d1222248448d89070ad60f2433981af05621f3c465835909560d721d7c3eb17f60fbc35f89111242246c48388cb0ce60aec47483af08fa129c24a86d916a62f5c409851503c216ac3158a1b10d617944d18e14875f0fbc66b8d61122a0e8c19d41b5888a0a1c0da416d851e02bc03c828107f611441d782870b1e24441a689191242246c483846902aa05b4409842888a30fec02c807908a212740fd8ca287f70a3c02c80af00f20a041fd848912b60a1c48c891b18da241a244c3fd0d7e122439285f111960aec6b688e889130d34234891112420a1c2c189191236055425e8ce3102605b448344698c32246a1fdc28f00b202bc03c82810e4e1144143877b08d2256c24485950d52194c32783fa89131adc2468489125d1236246824b142e2462246c6b70f4621c46d74489927e24dc49d8523127911a635f8ca288b70d0c5258b30887b0aec46b41fb8cb21aec35e81fa8863033c255826f0cb6198436f86a7083510b624a8bd6885324646ae891a867b0a3c19e44039482098c18840018dca0a3c00043eb87de00f435f84ab10f60c3437083eb19ad0fee39388f487d717dc28c884287a310fc51f847a8787110467d43c1819e289c62d8c6e876b095451343b18ce60ce40b6834313c50e4606880c110a901e603c89ef0722131a1d5c2b313dd0e4603c892313de0af41c8439793de0e4615f806686ff019414e407980f22fd216cc28f1bb901e616c828100b20dfc2c780ed0dca0bec1438079088a19fc52686a9051e0d3c39b8b3f194101e61438079051e0e3e37286710d5a241c48c82cf01c212f4665437f80b233cc147836d857e0db4650433981c20ce21b6c2f711950ce650d87fd06710d7e13d8c650d39000648b8dbf00010c36186841a86bb0c5c66b43558ba618da0d7c86b14361adc4d381ae85b30b645fa430b861603da19ccd03142d0b6602c828101da1b9417d82b3057e256c19c844507de19fc01e828f1942232c13d82f7050e0b5c1a78db90d521cdc4468cd115a60b6466b4339857e1b9414789191b7e32844658287120e0b3c07082f7123612f46db81cf146a333217bc27b1102114424f833907e60bdc42680cd032e018c1218127012e2ed21a2c9151a750ce624f8a59061b106416cc915017e0c3a16bc4450cfe28ba02cc28f00b2245a16ac28f122d05b60708a1b02da37ec13942d384f63192140c193158108263948c4a805f00bc18741fb994e10620ecc193114d06d61f78a530cfe32ac6dc8cea836302fc066885683270a3c14688c2831b052413741818b9e22d20a2cac70dc104ae2548109892e089207ac0d10182215a078c5670abe265a06dc19b025502e60fd8069962200744918059800219cc19e401d96220072022c5a902fa146a00ec0b900d203b430886e504fe0a3c4a0889b131626a41678673010600e400e85370d12011447184a500b2256c35b80f10452088c1138901078e183407a89db0b5a1b542e385db153a119c26583f508f628fc572843f1336) (q (ReplayFast.packedGroup 6 0x84401c86d30b5a16cc48e81a5065a08145f7891103c2076c48f834f16a6182440987110ffa33fc48c84d509ae2f5c07389a506661a8c299865d087500e6242890d10fe244c01e8d6910be21944338a1b0fea206c5ed8d0509d238940a98b53096a0efc3a587630e2220443e3873f1902179401c83e901c219e40a487e28073244448c84c9089a00e418b83210bea156c2ae805106d50846242803d1ad21b143858709096a342440a88610da616b42d9891d034a081c1028bef0422078430440e5890a220401e8d690e361c2c38484b50bfa180c684874f102a246443084d509ae1b4c5eb807d0b5a0f5c13c4087827e021c33d8922810f03944ad86c5027e1b2c16280870c860bf417f82bf19421b3436788cb1246244c4838bb9191a047c38e82cb059a213448c870b0e12005c07084b50bca21b440387ff10061d4c50a87e901ee101430f862106ae3502043c0e512b61b1409f86cb058a0bf417f82bf1942248c440891310fe243446589071772047c38e8c8d05960b3442689190e161c2400b806307d2038433c84b509a617943798bf7100e1ffc40187530f521fa407b829d0ec601fc043807d0c42085c1088af0853b33dc64081490edd0396072895a84f308cc51040e58d8a04fc162803d05fe0afc15e89231242220446589071ad2047c38e81fb02c2353448c87091a6612d41f480e10cf217f45eb8bf709460392030c71f0e1217f438584d31a6607ec11980611306165454e40618e3e1c2c26981fb046601844c1859511c501861ea871f0e12180c38584d315aa07ec11989ab130601844c281cf0b2a118213bc7f3171509d62248380842726ac2518a1e827f0acc09f820992b2344a0fdc71f0e161c242698b2283e32e4c34b41ef958a24a20e7c233171d06d623a8a60827f095401e82bf057a04fc362890511ce09ec0d58835035f065463841ab8196383a09fc2bd057e0b1401e813f120a239c5dc8c8d106a032c183417191c2238a09fc13f057e23840d5413f857a0afc1628c8d02e22ee40d781b50d0e214c0d0813e836b00f40858255054e07845dc82a9020232346c281b516b2073c00480b30d3609fc4fb41cf9772323413f8852836b09540da40b38ba602ca0dac0cb18ea2ebc6164171857a05c40d7c2bd057e2b1408541ab857a0afc0854181819630b20b8c27f11d505b62d38178829318ec0b8827882872ca405280d501220f9209fc21304f6233208fc71d15a9042e147806681cb02c4465824311d1008e39486bf0dba1b7c6d384010045034e0ca826e817b062c13740b98d8e35aa059c00300c606846f640af8d92041c13d88810cba198432980b31b0a0ab403182150539020e47682bd15b901e6650858b0b9a066411d820717420e942dd40599b1a22da028c91f06962462024c1eb1c6100f658880068073120462c402180d2008446080390e5200f445184a50dbe0604371403d804201a446080390982120c4c84039823e2312011c5bf07fd008600386670dca391404188b6800f000401c802107fa1b2c37282fb000e129c47c849d06921e2401189010b8e1b7439c89230562256c0f0823b0d41008e01080010072001c1fe86cb05760d2200dc27504ee06b40d58742800f000449180010036008402c894105020b3c339800713a201444e3844305f61b9401c802312020b6c68040078002248c01c80210036000401e86e1089e016437282fb00f2238c15d82b11202256c2e385db04aa2a7402484cf000e063c0ee8bb901030be4038822d104d01e65a48cfb07e63762011c0231bc10166000827f124500f6227849d004719645818788804300e400089bd00d227a4011801b000226f403489e90042162401c85c90dca01644718079010619bc607892313c600f41a580bd01c901e62e4872913be12945bf87890411016600d8001137a01a44f480210b1200e42e482810dca02044e880830c7a19bc60780591246278c25a803d06963552010c001137a01a44f480390042008e4a0867303de020a010c001124601e400089bd00d227a401c801b050203b437282fb04a6008c47181ef010619bc60789e30afa31cc1a5895f037234fc5e98020804701e400089bd00d227a400d8281029602d404089d10106121c31e80231676101a040c001010226f2011c6e50cde303c01189e28103000403489e903de00e203cc001137a01a44f4803900360a0407686e505f6248c129807903de020c22f863d0cde278c2be834b12be06e4057808111c502be0f789d102aa094c15d8bf300b224043fd84b50ba21f0c6aa830110aa06340a4821f07c9020669f8bd301ca0086137802110a901e601c8001137a01a44f4801b050203b437282c50592256c0f78d4713a2020c22f8af90c7a19bc37489e312be01644718d3f03e1016605a8830809322741a286530cb20fcc6eb814916c500f60248e131c52215201cc0010072248a011c34b18e615f40dc836b06e62154193802280730004019c9ef057a0e5c263400180360a0407686e50b320004226828f00b20fbc1438bd1007206d4526834b006604dc09f84a7092a12ac36c8d6301a500ce00d8001050203b402c82870dca00e40da8a4d06960d0433f8033051e244c43f890d123e2474483891b12420b3c0aa85eb0aba28b4040882d0f722114438815119b233541e285b50c3900e6372801b0002) (ReplayFast.packedGroup 6 0x1a5a072c71304b60cca04ccaa90baa2ae2023c8d104fa06cc12d868705ce3614023816d0e221c2438b84d8808f0a9c0f082a90202373c13e8baf037a06fc03e876b0bb603f201ccce3008e0e0200cc2c506da00641f4803901ca37c446589090132195412d890701c20d541e78d6f1235039601c8019007a0db436b82c5005a38ea04cc039003200f41b686d7058a039471d40398032026412a8253030200e44ad8959165d060604c825304aa0db400c803d0dae2a7c162895b058e06044a0409986da006401e86d7058a039404c8a9f031a09fc47180b507d235c44a0418d953e05fe47189d105761c5c4a6411b91c627a415887151caa256a04cc019153e00f41b682c50dae039408d895b058e02620a4c1fd020a049a08dc03d058a0db436b80e5021627a444d898b0642274400c83e908460bfc17e83fd1a8e373c6c280ad031a199434386831282278c16680e1140a02c408d8bf7168a1b845af84b70eee34bc3f489db0aba188a085c71518261b7424c8d2c81cb35a40854019807a0db436b82c507fa006448c817f029237c4484825b120e079438980e483cb0b3c36f414980320b1401e836d0dae2464440802d124607c414d82c71bbe241c0f2814883e30064162836d007a1b5c0bf802d05f603b448481d384b60a62016c7131b0200b20bfc019058a00f41b686d712321a14085892302fe241c0e988cb057605244748715154a29ec48f8b5d1239079634287150be6174411f870900e22e720f1c2af0751074e00c817f120e0b141b6803d0dae2464342810b124624643428881055605220bfc019058a0db401e86d712321a14072810b8e260cca072cac5124500b61ab853e80330064016825504a600e4085402d84fe0064016803985620b1c466402d803200f4162803906da039417e801f005a256434d402d858a0bf41b6803d0072039400c801f03e20b1417e836d007a00e40728019003e1a6c34283fd058a00f436b8e550e2a0a9c2ad802d0ac615bc2b481d302fe2b1418e417f91e623fc0bf88fc83a707ac15d88df11a623740bfc34b164e143c0b6854e805b2b14108401f807a1b5c1fe80ed12b6351c1538e55147e1c4c38a89c713a2238c4f48685057624040f081db032a074c13780a501aa06d4016801f0e221794304884f13362b941a5858502fd074e2ad868513d2065413780a501aa06d4016801f0e2218242c389db0ad6266c572834b02ff11dc1b7829d073a0e7c3704019807a0b141b686d700320abc163817f04a623ac0c08941042218440b541818e260cb429f417f858a09fc01e86d711d624dc441868505560cf4389894102d70c7434d401984fe006433286850cf61a5c4e340198032042e0f7895a81430f340bf8b00803300f4162836d0dae0bfc17e82551b9e0cf4389871500322b141628d4704aa3614219826f0236367c4fb869a803303b41628d47147e00f44e3894105960b3444d898b113a26a436b8255054e074c6a3810101f63614088810b179e02c40c0811b02d6078c0be81e50dc22d7c03e8dfd053a34bc03f83e7071a276c3b180190ee21dcc0508a15183d006607c80f300321d0c0c2831f03e61e6420440e58dae1c5c56b8d9d01ca23641588950872f09c41f64381930213221b6c36d0072249413f8380871f146c331438180720dde562894286db00e45fa89ee86bb173c2568aa286af1c4c6d486dd0b3e2f5a1aac0e1007a1b5c38b870b096a21b44038753079e109a199c7090dbe2ecc6d383330db90cf638486df1b4e1b7424c83338b3e0a7210bc5a7042e18220c6c255054e37f40be8255054e351c6e78d8502022f4c26c818d16f10a761c5829c865b1b7c36e859f1aed0c9e38a85af0dba12641478d2c86431c5c6ce431d93f60f1c4fb42f98ab62b644fd42cf95ae1a146d38bb309610b263028bbe85571c5458385af0e122ecc2fe829d802203f2108c93f154a2c5449e41fb91ca128c4e9413f89aa1a7a072c25513921c5c6d386dd0dbe0a9c2d28491109500e601e813f124e04fc36580390d8a377201cc13f01ca00e41438e3a82a70f5c11f835481cb0394143803881cb04fc01c892301ca0526043892081cb0acc09f888100721b2c162890904b60afc65088d10552232c5d589ad04f6041c0818bd7047e21341eb85d303ea1daa030c9231a66220408f870b0e1207ec48c84b50bfe17f448f835117ae19d403088cb016a122c65a83431222115c2f740619246047c48c888103f60ff408884a302c20182045ca9f010f1a6c5d285690ade247c48e891100a23592030cc79122204743ff882300c216b42e58a3d12390186491871d0e12220469985fd17ae232c25180ed00c100e609f803900b72b144834039827e00e41638906807304fc36582c5007a256c3628087124635a448382cb059a0bf417f82bf057a32845dc88cb1102244c43f890d12363234242884d002e00e432286390c861abc35886cd01ca24845e684e91026207c40a88191436285469087e9080a188431285e50e2212d43a7891909aa016c1c68c29063a2f5c488891d0b8a327c155405b94ba1cf41bb875d1082016c2fc808b0a7231a2072c90d10fe244c440871b0e161c2425a85fd0c061d3c48c84d509ae2f5c03e838d174500e63658ca1057e232c3628bb9191a21340318017123612144408907007a35a407680e51242))) (q (ReplayFast.packedGroup 6 0xf400d86d700320ff417d80ed124601044ad82af05622404471827f0442392c0ca8321128231c4125804d13b60cdc018826f00f202c44e38751168500c60ca8c6f04d2018c02580310396081c0f486d900ee05a409440798d0a31c444e81ab04de30b403986e1158e0fd426a880104250136725889d0bae16040de8a9d039a2a4c30383868083248c13f801b133600f436b83fd01da250402088e302fe052c05a82bb090e137c480846500c227a41e48b53029a207c4ed8753078e0f3c1a780d9009a32a44e3404d91c60aec480803d0dae05fc03089e9079205344ed8a7b009a1bec21b40618e2a2a3a026c6850846248c47182bb1202065412a826f004a05fc26f829b007a1b5c1fe80ed1a8e046c51f80a50792007c07780d5029a087c54e840f0baa276a020c92304aa006c4cd803d0dae00641fe811106420c9c03389d113d2089c0aa83c906021efc3e087e910362a545a989db08fa06745af826f0c4a2f4c2ad8cec807f09ec4408c8d054e3614154884d03b607845eb810100c601f411c8607073e0e8c4578115009500d617680ea803709dc4928277006a248c143890712422434489887f0032006c48c80e10cf200fc1a9811f1236055424281570e9e09e425f80b70082286c0c2827307f21f243b181ad068d01060aa80ed0ee21ee407b80b91b6500fe33c80e1124200f46b48be911962434489887f1942377400c83fd01da244401f891b02aa12145a981570e9e09e4409881f097e02dc50d87c307f209446d9403f84f62204362871d007e0104026884d032e018c3408061047201f45038ade80c3065c0318681135607fc10381e10bba0e7c25188af0a02134c03e404d8d8a040c1158c8d044a0bac1bf404184f622042c78199049e14445eb84a300ca2694340884d13560f8201fc4cd092602bc663401b920e00f46b48be9119624844408ddd0d8a32841fe80ed0082246c00d8911089a00fc11c822d00fa281c26b810105520a943888d5b03c20d2c304403f889a1664732827b031a28fc01f804d109a039c0cb80630c0e04c40ff85a51b7a1772026c6c5191a01e4030403f889a09ec4408199025a0fd426a8961086a0d2c01f8063009a1a040dd8a78807f243c4488d85007e0604503418d889a1664732827b0d8a1bdc077812d00c221340cb8063009a1a04727406184c60182096c199070503be1fa84d50871006e00c848502ae05545f488cb121a21fc65081eb1bba03b41e48b531026207c40a881714361f0c3a98a1510461f4c6d9821f0446006c13980f70352010c077891d0b660702077c58f1501006e43083c9090a108c13d890d122621fc06c80dd0e8e1d2c3b187cb00360c24096884d0c0e16b469086d301de1abc358835b06321f92096ca15090a2204700812d016206645a0891c8037121413d890d1226220443f8677158624740cc812d109a005c640801a825b1b146468e01140e02c43b585ad1a4102e61118a2880f31bec37c81ec80c309ec08183f701720e3a01ac277124a09dc6ee86c517d2328444088cb04f600d412d82e911a226b45d58d85191a2f5c42683d70ba607d472d403584ee248c030891b090a246c0aa8907194237745f488cb04f61c6c01e8d6911021b141fe80ed0476165461b8035123211743a784b50e0e1c2c30185ff140e06ec1a8805307ba084453c81d106de065c19f40358e3600f42ca8c37194208ec6b488811bba1b1473280350bfe10bc44685431b2e197c14e4035994208ec4838ddd17d2232c13d86c501da0d3c01a8263109a065c03186071a3607fc2e0829f00121c2c23581f0806b0ff403c891d1222247c2b0831b194208ec48d8ddd17d2232c13d88810d8a184417d80ed031a281c03f805f02a60cdc096827d0162012c01a8c2c8097012c0cb803084fb300c5a2412d923a247c2848677194237745f488cb04f607ac00c80ed01b2037413e840b080a02c41f38e010cc62134096860684fb244c43f87f10ff620ac3e18db30a821e6a0c6c6c50e160a9c21581e1071d0186491871b007a35a45f488cb1bba1b140c68060806b00d41fb8b81071d09e665d8b8a84ef0a3c019421388ca2c720c6c881140e05841ef82eb05da1c7c2ca8279141a167c3828213031a2f5a13ac27719510946111876284230f7458240e58d0e0ba407241f187ea13541e841d5998216fc4e74183988e2f742df89d8814316b44ed83fd105627a444d898b1352274400c80ed03d602844f185850306177c2d0898d068206142cf8bbf138d060e1cf83a306ea34741b740a1844e0554712803d0dae15740f880a103aa2f6c27285e7030507ce021804d038e227c07c41f188fe14242ae82510c4507960aa8e251056286c4c589a9003211f469f815717b613942cd81e500ce256c1258a17138e07c44f185150b0a0b220f8c0190cee14242ae801b13fe02dc1dd41e58b3620ac50d889b131626a400c81e50306278c4c683410696271c0c2c6790671060e2db85090aba34d44ff818503061d0450784bb0e8d07962db898b135200642ad8585039207544f185ed0cee34d41dd81850162006c124826e837b1b84239852e836704cc179411f88ae16642dc40418d8a047c38e8c7b0892134413a82ed05d61c1c0208549096506362498a1e8303014c53c416d8ad21a6a00cc019007a249c147827f003200f407ec9f1169e) (q (ReplayFast.packedGroup 6 0x18c340812705462aec0ff408d851e2204362844507de0afc5dc88cb061a022e440827b191a33441c381e1032e018c15281ff0d0204046f9408784f632346af4077888a39943bd8c37069e163c16b4075947e039c098812080db00c401cc01905a900c6491808700661c5c00c86cb004a0bec076803101621edc069895b18de0ac44de88e3069202341de812f02d201c411c81e88063009400c89bd006609fc4a086b9032a01dc043871713a2055438a89e9131626a444d81eb0062271c33c80e101e60e543b88777043e088c1148a1b0ffa0ce43f48ccd142e09cc07184b704921914324824b049a1d8c03680d312b61e443c780d10182075c01b88550a7614f455f85ad022d00c60128019137a00cc13f89410d72065403b80870e2e27440aa871513d21b2c4d4889b0dca0bec076842300ea256c15888e3069200c416d86e10fb21f4c22180ab0f861d4c40b80f301f2266c233830101ba088c01c407587de1a140ca827f0d7222743db80750116028451f8471012102ae2ed8dac814303440608c6f10aa198c56385191b8900c6342819504fe1c544f4871713a226f435c86cb11c60d2416d8e4b144e308c37084430062276c2e3899b062e2a742b583c906b20d040f8409181de07c4221834e811b06541e0408b84aa2d8c33182ad02fa375a043c025006600644de86b900f3359c5f54077858a0b1c4ad8b6317720e4203ac1950d8a09545b18b731bad019e2cb819906522e82019c033124500960338025051e379a033c0251a022402029c019008f0af44df40258032011c0128713051e1b945768916804b011c35c86cb0222006417d80ed137a24041a48053055e248c4ad80cf04aa0ebc5028075004a05a2029c019137a1ae438b8a56808f38cc1478ca0804b040c0164019807a0064493827f004a00f400c8ac51289009601e8b510033011c0128df5008e009400c805305622382029c27f03dd00960238053004a0064033890903c61a6a033c025008e014c6ef80410d0e00f436b80191102248438a85d1179612b424c8bd70bfa317c3848141045e362434d405384fe0106012804700320104308808d009a0abc104404780ee00f401286d700a6096c1748baf0032011c6f3806701162482033c2e504b60ba415486870e2a1c2c23a813b036a01f44bd80ab0386054a023c01900a601dc03380ed007a009436b80470846021a023c25b05d20aa4074804680cf01dc01e80250dae019a03bc27f00a70064012805300f201dc308808d958a05aa03cc02500a600f436b801900f20184562893e80f3006403bc04d05762382033c9210b5e1c541ae8e1880a7010401e80250dae00643088697158a1a6c5c989f70ade04fc1cc892f05f22fe2026cac511d50106012803d0dae0064562893f0b5e1c546bf4025803200943628ddd0082010e1cb83768083009436282b3041100960128041008609fc4924043803200941bb804180320afc4704025804a377413f80250082250c56280188083006415981ee804b009400c8ca10d220bec076804103a600fa020c0190d220bec07682e905310096012801903d604440ca8ac508d900b6093808d0245009600c827f158a352200fc0db057a024200dc9990d35006600d8019003e00b4020803d0dae1c4c36f847d01ca0094147811f1236241c4658919016a09d2012c713004900b6016804192b60a3c6f8402d8e263994012c03d0dae0a3c273891b1222232c15d88e91ada29ec4908a7d1239007e00d8019007a1b5c38986df1ad2035c24c801f1cca0a3c01683571aa5007e00d8019007a1b5c38986df09321b746d4801f0b8e0a3c5eb401f803600f436b80191ad20a3c38986df0932035c5ec891b06ae2444474892102aa0f241138a508033010400d89230032238c0bf80b5090e09fc4a0801f04ea271a00fc8e30562256c15d8901032a09541378025007a1b5c030827f113a0ff40768685003e281c11c80530086176c54e83f509aa314402686d90e0e2dac2a2854b03a10136693896101aa0a845d640438d0a065412a826f004a1b742078abf0df603541fb80a31bfa2a141b38ae5087e0d8c29a851a803f1a14211817f007a1b5c47182bb12020184158895b04aa137c1fe80ed0666351c153801f014a06d40ed821f0e2218240a1834b0db2176c0f88a9c8033006c491804106a626a401e86d700320ff407681110642042c13f89d113d225040aa804d138e117c070804300ce256c1258a1718ee1e9c50d84bf0ef21ee45a280f70602054405b80b88087038400c83fd055e089c4ad8301072a0c2c12a87b90162010c0c2826f068206740e48a8a809b006c491827f0222010401e86d705f603b4342804d1202019c0ca82211c9601e437d80770db2171c54e83f508f628fc09c836906ce0bcc10c80a080ef248c0ca8c71113a1b8403b80630196181c04b810e80f3392c49181950d0a09fc08580791a7e2a7437083f509aa07c42b8847b069628fc5fe836906ce086c050c22d03a101e649181950d0a22742e386e100ee018c3038205047208b42d3807d09ae1c4203bc92318e231bc42a807304dd013601e801b0642274436b810b13d20554491827f128204440208019055e089c4ad8301027e1ee43dd87bd0f7e1f0450a88230eea1fa440d81f3009a276c05081e51ac10136491819d0b2234bc0de40419336) (ReplayFast.packedGroup 6 0x30c42d786dd1b4e12540ea41e58ada1a6a0f1c28912350786194811e83af184461786b901ca00e406b87090e0e18bc2aa8141035a083c0da82f283a71a4414a829712e62304003802513d9074600781dd04f6384205bc3ef01c6198a00ac26104c60052001c003016d00be001802e839f000c0e741cd80060d120e5c00304bd070e0018dd68383000c6a841bd800608ca0ddc003061d06e60018314836f000c18940978006025a0dac00305e106b60018a068353000c11a41a1800626c203ec00300f9067e0018230831b05fc0724177888610d201bc01f0512214200fc00b1b0e215a005c00306f60e141c3801f10b2002c0bb8a9c80171a44005401f806e213400c801f18ca355a00fcb110566007a01bc6cb000e00dc41a401f82ee20d44268003062a0e1c1bd838517520c4c2c987b7003d05de001801910c60e1c426818d04be05dc15882bb110a034c419418d8032213463288390562000c189831506f60e141c38ba9162637f20c0c667000d011629b804482ff14dc10b401d9a2e00720bec3cb003901b6036801c8133026400e416b9aca00720b4caaf0039055e6a1801c82ab382c00e41538a6e27120a8c97f0039053612e801c8297161c00e4149837200720a1cb73003904fe2ab801c8273067c00e413394460072098cb3f003904b65ab801c823f319c00e411b98e6007208bcc1100390456629801c821f263400e410b96320072084c34b003903e6300801c81e7181400e40ef8bf60072075c517003903a60db801c81cb1a0c00e40e38d12007206bc57f003902ee2bc801c81731a2c00e40818aee007203bc553003901d62a8801c80d3153c00e40398bfe0072018c50f003900a629b834e801b15cc00e400b800e009441a40038052000c45080070071000e014889d001a000c005803110a2009414b8878808308dc1824029958a00a201cc88700630a244404029910609fc4404023814a02e200ec91f01e603e44f286bf051225c412a8023003a125425384ab1892237c15d88ff03c2384406080d2803b008c07980f913ca0a244b8827f127a225c6b0801d11be01040148039033600c201cc8f107e63542018c0f301f22794011801d11be358435f80e9051225c4020827f127a00a44c7810301d5009e1be8077020e009c4c7401d81f22794079801d0d7e0a244b8827f01ae278c49e82bb11fe378403083b902122782011c28912e201d44dc401d81e603e44f286bf051225c400e88df057623fc57989e1004626e403489e70e2e397c6d380ee8047008c07c89e501e631fc24e845301760392011c01d01e603e44f286bf04aa0a244b8827f117e034c00c89b9093a0344060826d1cbe35841dc883b0e2e176c0718bb903ba04e4040401d81e603e44f286bf051225c413f80d713c6095449e811108021294011871713c2279c00e89b900621a3c01c8109884a275a07cc28912e203e415e88fe81f303cc144897104aa034c15f804111bd035e14489710d22001c4f3829101ad03de38a8aa281e70a244b88957056203cc4ab4075803201d2079c28912e209fc49e82b311be03cc01440e993ca237c255827f127a0a2401485c71c96099c0748c4881e70a244b88195055e23fa074c0cf144e052407440ef8dba12442e38c4881d7062c41d40e981ca09ba020c0cf018a26e400c88be805309c44b889e500821a44138802900eb0a3445f402993ca25c444b80ed003226e451383b5019e035425586550cb6198412c83450dbe224c41d832b00520d3c0938075025202e427d843f08c501064f1800708620a444f389b9008222fa072c1a1031e20ea071c2571a56358415686df1b2a077439485de81bb302c19a8b1b001103662de85cb0011035e3488025117d035612b818b144d032e04a8974817311d44bc40b786560c8c64140b58cd62462057c38b00260024008830f06261062051c133021d02861ee8634813f09ec4524021804222da048c3b51145023625586e2811717642e28010810f1b8c36f86bd158d020e1be83890bbd01b6343857f161100e651380cf0732302c0368c96806b020c4bb88ef056e251a018c3ef0785007e01880ed006a240c0418ca105761b1412a88e5019e0ed40c5801f07e6040c6e78899055a0bb417580eb03ce1a142d48662806b00c407680391942020c15e82bf1192033c1da801f0206373c01a88988073328401883ef0d0a0af404182bf0d8a09544648663076a062c00f81031b9e0ab4175809e8063006465f4025804a00c401b8039051e1b943898aed1bea1c4c35c828f112a36a436f85c7085901fe7258ae90db901de24b8cf080db0fc414e403f8b8a2e1a01bc031050e00c416c8037016200c4036802501da0a3c49280771a962204362827b007e0bb450380eb0472017c03f81ff032e353c426407f83c20a84668802c80ef0a3c49280ed00ee023201bc03100da2fd40438cf3058a00c401281eb01da0a3c17582ed120e21fc489890d110201f403f8077123200dc48d82f71a9500de070867902aa0e5407987710ee61ddc50d87fd067221843f48a1713fa038c1398645049a12dc105879b0e8e16c43c686d3006e138429d853d0c3901de14782ed0dca35a422283ef00ee1bec21c80e70146343c20e83a10212352a043c03119e600c403680250d8a0a3c6a5803f910209ec6468087011600fc12f8243032e)))) (q (q (ReplayFast.packedGroup 6 0x3a189c27f11d10be611082f8861f1254586430d92020a5414b88ef114a001c0128904839f0f740e74309856e256a02ac59700a90c1e115826704f1015602a8249060d0b4611c809c82b705940ad807c836b0fcc0db41b38e0e1c2c0da81ad043a06ca095c12b005b00b416842f583e208cc13a41b18426364204fc8ab1146027c0d84091812222da179c0d101b907060e0826e85b70964673428b8b1637e20e6c2b50db903f607e8926801f164454b4005800a003c06081cd083e07c419d40fd84fe0a3c07e427d86e60e6c1b84215857e0af415988d711ee0d7c4a741ab837a18ca051c91700ff0a244b4807f11ee011c144896900fe028c47b80011b4e06ac36e420382c201f20d5c5c31112360421e413b84560352052c26704462222051c0a300fe23dc1448969057a26fc15d88d7055e17c44a740a3861a26dc4dd827f061101fe09d807f1382001c4b4828b137901fe05280a3129e01fc52a82b3137d04ee051894f035626fc144813a83571a4403f86dd05b61aec35e89b711122d6c0d5855b0ad22aac4dd41ab80fe1b743ed82b480ff06ac4df85db0b8e222435e807f11ae028c4a782b1014906ae05280a305f906361be83890bb904ee15989688147028c052c28912d1028e05189c1000e060405289bf02761af453d817b136e29fc4dd40a5832a2d8c169887c81470294362830d01462c5406a40a393760954052818d05d224d418680a3084a26da051c255014a063437280a306be26fc0d588d6831b1b1438582a7031a1c320d5c2dd05e9029605282f304061b1412a82150456074459481ad04fa235c14481ab05eb0afc4b4420393820a2410142f383560a244b4821504620bca10ac215035509f66328b90842b0a24052821504fa1b14594896905ea0c3614789bc85eb0afc03088d684fb25a413e846b05e70bc443e421584aa050415486c51382080e01e8968835f05740b3807c835726fc09d846b15c104ee4df86bf0355029623a813b0f6e2c8405282f1021906ae4df86dd1b4e171c44440a3856a29ea039c2db1895018648b806104f6095463280d280c3253c1598917137e028c632818f00e609fc0f582fb05ea1ae4030837902da26ea051c2fb156e06bc43183bd00c606ac24c84ad01460484129888905e6025c2e3821504050c2e14688b68613109449a430784660dca180c23901090bfe2e985c111110bf6159894e8557165c15542f98d0a08a438542f7837a18d2178c27b04aa319401682d10356218a016c6c9020e00b2173c2670446007a0efc3f104be27e206ac0e501a905de0008c0b07320042071c0e307de05da01bc1df0b8e0802000c99f006e0b6c3488001033a0b9a16dc2db05e200dc0ce890a85e300dc35f819d05e1078e0f1873c85e306646ef42db85e20b6c01b86bd0d76195c0088013005e072429642f185e2248c4cf86670d260b6c4cf86670cae14b41d083250dc624443958b9b12410bc60ce8036859307cc16442db806e1af416d4037933e00dc00386bd0d76195c173828912ea2f542c78b3285cf242c172c295124500de01b86bd0cae30044cf86670d2614ba0f4c283120d00de01b85d50cae07a42974037933e1af435d80110026002401b401f97aa00440098009003d0b6e0ce8c0085b311dc23c866285af09fc49542d58062067405d852e83c7078c489827f158a24c2167c19d02150b36040803115d505de084817685971aec6be42c984461b8a155c2330c6d078e0f189a88547082c36f4027892e009a150c675166d0a7e2b0840c839f01bc0e7429d89be12ba14dc4df08c50a6626f87388523137c39d428789be0f8a13ec4df09b50216281808484f31404042427789fa021213ac505010905960b2808482cf059c042415982b202120adc15b010905760ae808484db132c042426989260212133c4910109097e247808484bb13e4042425b88820212128c4fb0109093e2258084849b111c042424988b20212121c4f5010908e61ef8084846b0f6c042423387b20212118c4f1010908be2768084845b134c042422b899a0212114c4d10109089e24d8084844b128c042422389420212110c71f0109087e24f808482bf057c042416182c2021210dc4a50109085e275808484271ccc042421188a60212105c49d010908263948084840b1c5c04241f98e4602120b1c163010907d638e808483e71cb404241f1889e02120f7c5d5022d07b60cc817c83c70a5c4598691052a25940038025135d06860688306824708e4116807c810b02140f1896c805b00b40d08122810b021472088ba81131b2c0fc408583da02140ca891a810b07bc0448019136a246c1da808483df397404441ed923602243658adb051225b20eac5130371070e01886628113246c044828f13a104de2e4812c81ab00e438340899c82075404489cd123609fc21289388113075430881e312da22ec00c89b50d22246c4e9819d038607b42ba813703de23ec04480cf144e2d9c06a8259066a216a0f7c5d70dc6308c35c873883db246c0ce81d513a6170c5d2817c8387246c0ce81e312da070c0f4c55b0d35070e34888bb003226d40e189d3123614c454b8ab50a5e0cbc23188fb0b86330466780cf0111070e4e9891b0ca2195c32e865f0a22144c0e18575039a107c194846283ab22ec0f1896d003226d44e98b1113aa1ae44e789d313aa) (q (ReplayFast.packedGroup 6 0x1c40ca806f012e09e4183821b044600240088323163e09143878bd700d6351c06f409784ba16ba038c6b9041203541a2815312ea060453a896e809b01341a289750d72082406a818116ba25ba026c09700e21ae410480d5032a0d1430880a507fa00640168249049e05945158279060e11f410d8223037e2a7400980090022159c0dc804d14221a1c08e8ca503060a2a026c01100261ae45eb8255009a079c70840a5812e0654104811f042205940528278823f06541048159023e02943714159812e01c410481950b9e0684191830702b20aec06840978d72082404b82a30145025e0d681950d96087c04b8267044607ec1588ba8812f1ae4104821f003200b413c81b3012e057c380863301a20aec0d0421f832a16bc133822317a906060ca86b90412060419f833c837f099c111884a832b1ae41048d7c82f705bc49141718246065404f416b83b622220a6c327121504ee0038974819f033c06840e9827603f2063c15f01a102e606380d0801f05ac05d80e9006202e40a68b17001d058e10f80d08293058c068414582f6037a050c597014103fe12b8c44806f00dc0df80fe825b19640a240f5823604b2068c14902e1032619b81430183032406080d1001603d214ac147055505263488297052a228c4678025000e239a06fc1a10dba1aec35e82b502920a2400f814701bd09f6068832d0cbe09f21a3c259018209f208fc6e50db6047c1914345851e05ba1a1c8c5003226fa191c01306450cfe2ea822315450cf61338bd4867702340cb8532867324ac49a80191151063e0c789b6828b0fc420881448647004400481eb8016215a08ec3e90a120c6c08e8e22831f0c8c4b740a98cba02a46e981b6805f063c017404d957a0132013c0270099020e0f5808281bf037c02643378f6e0132178c2f100990bfe17f804c85a70b4c02643339c92013201bc03700990cb66e6804c80c30184026417b82f601320e8c1d10099048e091804c83db07b4026414b829601320a1c143009905460a8804c826704cc026415582aa0132020c0410099022e045804c828b051402640ff81fe013201ac1eb0069034e069804c80f301e4026404b80960132055c0ab009900fe01f804c80cf019c02640b381660132193c1eb19410c7e61c804c826304c4026427b84f60132189c69d009909f65ac804c84cb149c0264251977201320bcc1eb02f10906445804c847f2eac026423b956e013202fc05f0099017602e804c846f08fc026406b83d601aa106c1eb0bc107f60fe804c840f171c02642038b8a0132100c1eb0bc507fe0f585de80c7018c02641dd83ba01320f9c2370099079e0f581e682e705cc02641db8bb201320e9c5db0099072e100804c834f081c02641a5941201320d1c5c1009906862e8804c832f175c0264195832e01320c4c1890099063e0c7804c82af0694026414784760132095c195009903fe28c883c81c7248413f893f03a62b144f440dd83b6013204fc1ff0099024612a8dfd008a0ab2010c021115900b604f802d056a231c55386dd0dbe02442cf88c301ba1c1c11483b681bb230c34283b6805b00b4534409f840a07cc463802d1159024613382231b8502360d1804c810f069c0408b2a804f373c1768dea8043027c462802d00420ff400386910dca0bec04381eb055e0aec45388ab1146024435f8413019e009c51c82990b7e173c00f4087813e231401680070d22008437282fb009a021c45582b1114e228c25580cf028e0a640468dcb0dbd021e026809f118a00b4003869100421b9417d86bf114e095406e81d1092a021c6b085d10531037601088a701ea01343db88a6813f008415e806585660afc02688ab013e228c453827b034209540958856805b03740268065118a008415982bf1156027c45188a704f6087c0d08255005a072a06ec3b300cb037435f88b5115601942ed820280cb037435f88ab0406037435f88ab0042229c45a80ff04161b8c067806504a2261a06ec8a70042055c45e80e30bae013406e8d4481c7038c0104203855e01320c0c2091895055e0108157062623020abc18114fe001a0a4cbcb009904e6003818114d9003e1f783f3036a0d3409c800e8237173402640e384161b8205ac625041a1872036c233063d01460b7892304ca19b40288907122e0064101405182ae156c0b789231622249c13286690cd619b405a890700da2444071805108861354087814902362f5c001884d0482259c13e406d82de248c2b6856f123a2484018806c84cb05bc71a415782de1a6c491411f894e03da053c0a704c901ce08f80731c56055a0c8c19100990c96009800900220c42191c01911790c8645c8019136506660cc804c83f70c8411181fa86432f0410d86ea863f056c04241578002055a08ec67506861ff44158c7d02390c7600c88a6847b08f402643198b7e37a20b7c691052a242c00389270d2200940b7420f841e1c22143c92b012a2b144ba4203850a229a0acc1590405026e04d828685e709fc48541e9958a07a206ec001147212ac6058399019e0bcc06e898f194e14ac0828a2704ae072a0bbca3f087d037625580dd18162c6c20f8177002606da128c25102510c56270861c84b70fbc12d841a83bf07c40ef431384120a8a03dc41f11e201ec137430d8a42318428485f8809b0c34189804c838700040e1400f8a26) (ReplayFast.packedGroup 6 0x2442051c10901ee147a043c087023a007c2d6847d0d3218ec31e80a306361fda077c0f9016603f2043c16304be0e9c04381a304ca0afc5eb828917a9021e0b1801d010e0b044ee4087803a0e9c100859f0b46058c160811d003e00744ce829f01ad007e00e834513de007c04380ef057a25d2077c17b02620d1400f83a7153a021c00e80ef04aa05ac5db4131868a04c200fc345003e04c607a813a803f11bc235801f042a06b409880fc842b01fc0bd4131868a097c4de846f08d604c410f821514de088a10fca710449085610f817a8427084c1188215035d087e10f807f85120a342cf8627074e082412f807f044a2c4458a803884530afc1a14225868a076400c89748447084c1a281ad01fa060411080b3035e08e423080848443060c0c0807c843f165c119821314cd035e06b80e501fa06cc117814105ed04e608e819901d2039409c421b8582079a10ac1530359083e160897684130c8c5ea4205821203dc652419981ca195c08480f702730c9403440ef861227ba04dc36106ca0c3a04cc28900b605ea039c01d000201cc2e4800d013203bc04d40f5851205ea033c199000e199c03380f5021624845cd891080cf04e407180671222001c3338b3683cb02540f28974824b017c09242038172058c21041a78b4a069a0fdc1dd00ba041c15641f9837a344209ac153036504861508038822308cc17a859704ee04d402c81bd16ca000a086c1110219034609080d0824b04940684127824e03420b0c16101a107d611280d083cf09a4068405f80be0342031c06301a1030e06180d0819b033406841db8956034205fc0bf01a1031606280d0820f041c068410182020342082c10501a1040e08180d083af1b9414c41d18dca137207ec70701f906fe38580fc83671c2407e41ad8e1a03f20d5c22d01f906960fc80fc832b07d407e40f381e603f20c8c2eb01f9062617680fc83070b8c07e418185c203f20bcc2ef01f905c626a80fc82d70b7407e415f8dea03f20adc2df01f9056638180fc82af1bf407e41558df603f20a9c60301f905462fe80fc807300e407e41318e0203f2097c70501f904a617480fc822f1c8407e41158e2a03f2087c71301f9039607280fc82131b0c07e40f78d8203f2059c68501f902b636280fc8153110c51d40a18d7203f2048c6bf012100de0c4803680db09240364073868a01ca002c3f30009025e3648e1e81170914050405d84c20742025c05d0095021e1a28dc88103147404b4075868a34b2037c02512d1018600c802501da014c1964059845603f2029c1db04060c8a023c4a70665009e10280fc804b0094023891700fe00f407e8345137a009c38a8ba501c5009e0138025007a03f402c891700de014c01880e504aa198c040808d0626018405482d901ed014e01e80fd004a009c02c8917014601bc03a8053061501d601880e504aa198c040815503de021c0568d47055a1be403a81790b860b52037c91700b200944a7806f137e0abc0aa40878062021c04080e502120b6c087886311120fd407f406f82520092030c06102ae0644431808b022e054444440618102045401f816a80b30d144de899300b22bfc0714059804a01640984047825226fa013c03d01fa1b14012800105fa26fa012c027137a00f407e80250e26028a012c0470049009e01380e3004a016601e80fd057a01bc4df402782da26da012c059007a03f401289b7007a03f401389bf00c201be38a80a280c305b4071402780c20bf434886cb01460bec1488917007a03f412a86c5004e0a9c0378d85048208941784027922e00f407e81ad05d60bb415f80d105e20b4c13d816100be09a41128027048205c443140618146245c365803d01fa088415f80d10566253c17880b3035a08dc02f806108e20bfc0d240b384f60bc436282551b9e2e541548863053a04040594129842a245a08fc01d084a038a08ec22101f903e611480fc8137026c31640f783ba0ab206fc00701fa0b14163895b0d8a094206ac12901a101de07c821900ed0296126826d0109025e0c1852513d501c624c80d080df0afc068406b892e034202ac0dd035e0102026c34312ed00ee12f8a8c803f0d1430882130276369200ec209003a099c657401d803a03f401d8209009a007c1738e6e809b0824165403b84120b2c144803b05922f5a01dc2890631007610486b90dbe00ec2e7801d032a099c1448bd680771c6400ec01d0076088c07b403b803a03dc00e81d7032a01bc0268bd506460044009800903760c4402a822d045e082435c801d00d601c401d851f0452212c1a282a1153901c6301820f0c6501ae02a822f003a08b410486ff035501560ca806f0d722f5410480d500d6015428f406b868a2f5c0098009002206e422a806a803b00741a2806f1a59007600e866914ea01c202ac01300120044191831100a901c62e785c9032a3294037c2670b5d00762e781950d72082406a822b0026002400881b906220072026c1950d7208241a28611009a08ac10b8c4b00de173c5ba80130012004419181b90622092428f806b003901be026821701ed013602682430b5d01ae54e829f194901360ca86b90412013417c870b0e1a194c301807100d601f4037825d02b604bc5b4847b064501be35c820901aa0d140ca8279060e088c0df8a9d064609241508a2a80d71ae402682f90412))) (q (ReplayFast.packedGroup 6 0xaf408d8035118a01940164035851a046c193892502360afc01682110236031c05c8163193202240938034809f013c013802c809f013c08d817b017b0a3c271408f811e05ea027ca71005a046c0bd828f0206230c00482bf0093033c069402d809200bc027811b00de0064016811f1935013e024811b00de0064538802c8093046c024806f009e006415e80e68093013c024811a809f013c08d806f017a01bc031801901872b14454406380c601ba027c02f023638dc027828514e2031408e80c301c5031612780f901a2038c08080c5011104060b2830081a30a14061c569051a021e61e8698809f01bc00c804f032a0474071808706422a7c4614087850a04bc538404f80de013c04380bd84fe0c72043c06f0032370434b806380320762027c28514e238dc15f828d025e038c02780c705662424036865501b202f4061806300fa0404068406d80da021c03e404f828e031c02f804f05a104be5c98a7e824f031c0368087024601f402f82350e1d046e179828681df15a407140c581f202cc05680ef018a06fa08bc059037d04160b680ca82070a3c01389ee81e3042407b8322807707c401d83230006089c210400d801a099402c827681d303dc0a880ee804f028401340e7805a231206ec909010e01b403e805f02c2049406a80cd0191009e01382a2814b02b405240c9815a0294081884c818b08740c4807c805f00bc48e40bd815a064409a40b5829205ac0d84061834a0182055c129047d00d60b18211017200d2052c26103f500960128274805f00bc144896e814702b40d682a7037e05fc0724061807218d46cb823900c100be01782bb05f6028c055826f05f60a340c780a3015600bc0cd818b036a02944ee803d0142076c37086df083e0e8c08a81ff0b4a1684331815f055e0a9c4aa40a5857a00ba051c02f04aa0abc4aa402f85f604ac01780ab051a09bc00488bc805f0afc017406d815a06240364087815a0644052402f85f602d40178087051e276c4ee803d014627645d280c8805f277401e80a105f602ac01786e103b602d6146818e81570314067818e805f27740e98207194a00f405080ab0db20bec14688bd031e002458d826f005e07f4082812681571b7436f8da7040e01c465240a3822a0512036c101055101ae0bd8ac500a2241c141890a80c3039401c8221033202f200dc0ad00d9005e07c81be8013002400b82fb003201bc05180aa80130bec00c806f00a203b412b825903d6005c12a865f00120cd4030833b00d60afc158895c801303b4028825704b207ac00b801b04a60bec00c806f04aa196c05584a7092a076c01e8009040e1b7408a80e30562255421289288157006c028825304aa02ac3368943056624a2055c697003501fe0d3809e8037014412a895b01ce014412a895b05f60064037807f002f0144076825704b207ac17d801900de030412a8661122a224c6cc831706560cc4074801b000e256c078810f004e04544ed899b0536037415789e90792094c003825704b207ac00b82fb0cc2196c32a86e1015605c423d8a3f087e0d041ac87d10fa6208c42480b481e3256c073c28f0755006e17d801900de03b4028825704b207ac060889306563664073801b0d3603c42b682b3133903c615989dc803703a417d801900de03b4028825704b207ac06088930656366401e8115003502d632d86e10b5a081c07185210a52318416182090a1a061c23387870f8a078c1e280b5061a1872073c2fb003201bc076805104ae09640f5825501823664073895481d3014412b82fb003201bc06080ed04b207ac6cc88930656094c535828f01d2250c4ee899d13de15b459240e985660bec00c806f01da014412b825903d609540608d9912aa256c073c8930656252c2b68d1281bb266407189db0ad6266a06cc26304c2213206bc039036502f601c81170365029606e82a6809b24942b18e370ade26742b489dd059e0a240264035806a080a051c2bb03b5024e33083f30381021e158895480db01b419b408584ae02f203fc2b103b501b612880c0806b142c06a402580260214319846b03a204ba00fc2891249004e00f8b110019004600c8024801b007408e800d0022054c01a846b04be079c0368229023a0044006803503ce007c00e807f007208cc4858013014a249448c8b2f0abe2474160811a806b004403f859f074e2f5a008c11d003e00442378b1501d100460068233023a00440438635006a091c0d48221035606b201ac1a3001a0074119811d03f206ac0d681890069021e2cb800c802706bc0c0821280230074043800d023a0e9c10085970026004400481bb064a08cc31a836b047a09241044087801a08cc08e83a70b7a162406c83250026004431a81bb06d60dbc10b8249012606b41108208801b04741d380870b7a028c06b80d9002600440dc81b701ce212c078800c81cf004419280f9016610d421f824f035a04f4104815b01cd03c604385bd074e035c28f82a1003d035e00f80870236047400e846f03ce03a41608b391339003600681388147007403f892500fe021c2de811b074e086c5eb4087810e028c03f891c81470e9c04382050146007c08e80ef165e270a051c11d003e0e9c2ad80f10145021e08e801f074e021c2ad80f10072028e0cc80d6810f007c043811d074e028c09880ef165e2652098c08700fe) (q (ReplayFast.packedGroup 6 0x31ac003400381ca003400b8002801b00b400c802d007e003401283f116360104015817501b2029a001c0e500920054071811500050056006803f009e00b402883f116360104015817504d60054053401d808a010c02a80468037006c09d828902f6006e002801b007200dc00e80e305122bfc01e8962807300dc00e801701c500de105803f007607c401c8021015d006e00d801900b5006e002803701c600b400b8029006a00bc00d8021004e125401b80010512075c36f4055808a000402586e10376105c11d40498d9600161a28004800f01240dd4005800a09fc003400380e6000a029c1d5000501460408002809f0784001404d84fa000a025c3470005003e0078002809303fc00140478676000a022c1970005010e19680028083070c001403f859a000a000c001000500ee0ef8002807307bc0014037826e000a01ac0bb000500c60be8002805f00c4001402d8216000a014c1690005009e6538002804b30040014023962e000a010c5c30005007e2958002803714bc0014019833a000a006c3290005001e0028925000e0a1448582bd12160acc00c400785060016003800d003e0a3401088ad0046000c01880bb162e067400d853104b20012011c0210051007e144800d800e229c149804a800f001c492801f0019006e001803101760674013853102160d341978024801b00344bb82bb0045003600189ef026627ac026869a800f03b404c801b000e05ec4ba8009005a000c01880bb033a009c298810b069a0cbc00680b6805b001c014401b8132006c5888023058203b4014c003011a039401880bb162e052c18f803f041204241f88c6b01fe06ea013c00301ca00c405d819d02fa14c4034832f007203cc106402581e202da011c0cf000600c405d8b17033a00d4004826e803703b448582b3029a00664848003006202ec58b806703da050c42680e5012e014a00bcaff1221004e5628d82800f001c06540038026000c00b80070512032a00bc17b00272c44001400d82120032005c1e902f5000e009800b03d2000a009c2890005002e1728003805e002c00181e512c5000e005802f020a000a002c2570375000e0058003000a004c4568017041e038c01c80e50b2e028408a8023011603f41628141096a06f403e81f90c5e05e40c8821900ee2dd44958947027e026c125896b18ee01ba00bc00b005e2d740654013851a242c005c00305760012001c04f0006002c00980250d35004e05081150dbe369c36e80710b7e0822001c00b01420014065817b002e18440c98019001201bc0ed80cf0dbe1b84042826f0106066c0da841f00f6000c2d285a10cc6057c1538392801700140058013057a010c4924013805a002e00580cb017a0012005c0cb064e0016005800501c6045401d4005805e00140b6808e800b00bc212811b0082002c0508a7100c6011c0bd812b0326009c004826f018200dc104800502be006c0fb400583ee02840bd8193001204ac13780c1025a0124331804504e2011c147803711f2004c017855d0dc216b406f80b1004e00140a7801b01222f7c0aa80fb147e048c054809f138e015c0708ca90ee21dcc3bb8a1b0ffa06143c187e9199a09cc29e83150225004e0028029002602cc0b8817710b9012607280eb0cc5010608d804100320024037804900a1013e146804b80a2046a020c02f084a0a0201dc0e303420732009c29b1915002e005892507da24941478ac513dd002e08d803b003201bc00482bf009201044838ddd001202b4052806d0252004c00580ab05522f5c06483310095010600c806f001203b40248345189900ee08d828100a209fc028828d018500b6016890a806b02142ce826e805b2b1416b4027851e01e200bc0a1002e1b7c36e807100ea038a011c0e501ad004e0948012802f043c08a89e8801702fc066800a8027041c1544005800a069400980a10046005c144801d02f600945978918804700141448283005e0c0c0bd8023010d0096077802e8027004c00f8004804715a401140178166005a011c02d01c5004e00980050046016401182c1015a069402a8041054e057432a81170069008e0d2802703e6067c0d5803b1ae5004e009800502d60162009c00502d635cc01180050442059c0c1819f0302056c0b5804f034a017c012805d047203a413c801302e50176002804f02b60a2402e40258512067c149805f02ce1a4402e8239039e009413c816308c1017661e802f14fe038a011c00502d6008c02cc2b91a29008e002828902b6055c0ac80590442059c0c1819f02d6008c15b89088047017c011822f03ea02740e3807f1461008e02f812500460352027c0f5000900ee0d280ad016a06fc32a80a2806b06940568055054e0a94131810c805b156c2af8060804f0524182400d81ee2a72002c02d004e001403283ed1249001608d800d057600b408d803500ca249402780ed005e058c067842501c60474002899d03e200ec2cb823308420544088862c800b00bc08d802d009e00d40048065124a058c067825b084a038c08e89c9024209bc06d81c50392365c002400d823600d40328925009e0024016802f011207c402e811d0466003414a405d809204ac15880d312ba030400d80ad03ba01740c4818d0246072a044c66d173e2672032c11b006a00b415e82bf0012058c02482b301b900d601a88c50236) (ReplayFast.packedGroup 3 0x6b051a000c003800100220762000c001000e0762000c3450006001415d80030012001c035800100650016003806b051e064c0018011001600ca001c003000a025458a89748003000406781db04de1b84049801f083d002e022801d009601340294007962a000a002c2890015000e002828f000500160b78003800609fc0024003800a0a14001800705060012003c06f063a242a002c007000a000c1448119002225d2003c17b000b016c009828d00062b1419c4003868a000c0028001001d000e024800313de006c072800702f5000e00d800501ca000c003c001005e00d40118019006200a4010802707e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467948 : (runProg 6 (evenMask 217) (s2467948,get4 s2467948 0) p2467948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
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
  intro h26 h30 h44 h58 h64 h84 h92 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467948 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1124 u94 94),Z2126,Z2839⟩,⟨⟨(R u7 Z335 7),(R Z3904 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1423 92),Z2335,(R u121 Z3029 121)⟩,⟨⟨Z628,Z4014,Z628,Z628⟩,(R (R Z1631 u28 28) u64 64),Z2485,Z3255⟩,⟨⟨Z864,Z4088,Z864,Z864⟩,(R u101 Z1895 101),Z2681,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1184,(R Z2169 u122 122),(R Z2883 u64 64)⟩,⟨⟨Z410,Z3938,Z410,Z410⟩,Z1487,Z2369,(R u92 Z3085 92)⟩,⟨⟨(R Z699 u94 94),(R Z4030 u26 26),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1735,(R Z2562 u58 58),Z3299⟩,⟨⟨Z907,Z4115,Z907,Z907⟩,(R u101 Z1936 101),(R u101 Z2732 101),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1225 84),Z2250,(R u57 Z2923 57)⟩,⟨⟨Z476,Z3956,Z476,Z476⟩,(R u30 Z1520 30),Z2392,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z751 71),Z4047,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1765,Z2616,Z3321⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z4139,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,Z2022,Z2783,Z3618⟩⟩,⟨⟨⟨Z288,Z3874,Z288,Z288⟩,(R u121 Z1279 121),Z2273,(R u121 Z2944 121)⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,Z1588,Z2437,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z799,Z4066,Z799,Z799⟩,Z1845,Z2650,Z3382⟩,⟨⟨Z1058,Z4158,Z1058,Z1058⟩,Z2058,Z2803,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3743,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R (R Z2141 u44 44) u58 58),Z2855⟩,⟨⟨(R u7 Z344 7),Z3914,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 (R u84 Z1431 84) 92),Z2346,(R u121 Z3039 121)⟩,⟨⟨Z641,(R Z4018 u26 26),Z641,Z641⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3259⟩,⟨⟨(R u84 Z891 84),Z4096,(R u84 Z891 84),(R u84 Z891 84)⟩,(R u101 Z1901 101),Z2685,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,(R Z2194 u44 44),Z2896⟩,⟨⟨(R u65 Z422 65),Z3943,(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1496 u94 94),Z2373,(R Z3099 u122 122)⟩,⟨⟨(R Z704 u94 94),Z4034,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1752,(R Z2567 u58 58),Z3304⟩,⟨⟨Z917,Z4126,Z917,Z917⟩,(R u101 Z1940 101),(R u101 Z2745 101),Z3579⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1235,Z2255,(R u57 Z2927 57)⟩,⟨⟨Z482,Z3961,Z482,Z482⟩,Z1557,Z2408,(R u121 Z3150 121)⟩,⟨⟨Z768,Z4052,Z768,Z768⟩,Z1791,Z2626,Z3327⟩,⟨⟨(R u92 (R u84 Z1011 84) 92),Z4145,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,Z2028,Z2790,Z3644⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 Z1317 92),(R u37 Z2278 37),(R u57 Z3001 57)⟩,⟨⟨Z541,(R Z3999 u26 26),Z541,Z541⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3230⟩,⟨⟨Z809,Z4070,Z809,Z809⟩,Z1853,Z2658,Z3388⟩,⟨⟨(R Z1075 u69 69),Z4162,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u57 Z2067 57),Z2808,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1165 71),Z2150,Z2859⟩,⟨⟨(R u71 Z365 71),Z3924,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 Z1436 92),Z2358,Z3052⟩,⟨⟨Z652,(R Z4022 u26 26),Z652,Z652⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2519 121),Z3263⟩,⟨⟨Z897,Z4102,Z897,Z897⟩,(R u37 Z1907 37),(R u84 Z2689 84),Z3519⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,(R u84 Z1213 84),Z2207,Z2908⟩,⟨⟨Z440,Z3948,Z440,Z440⟩,(R u30 Z1503 30),Z2377,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z736 71),Z4039,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1756,(R Z2591 u122 122),Z3308⟩,⟨⟨(R u84 Z947 84),Z4131,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u37 (R u7 Z1971 7) 37),Z2755,Z3599⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,(R u57 Z1253 57),Z2261,(R u121 Z2936 121)⟩,⟨⟨Z486,Z3967,Z486,Z486⟩,Z1562,Z2414,(R u30 Z3178 30)⟩,⟨⟨Z775,Z4057,Z775,Z775⟩,Z1817,Z2642,Z3337⟩,⟨⟨(R u84 Z1019 84),Z4150,(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2034,Z2794,Z3653⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3883,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1341,(R u101 Z2311 101),(R u57 Z3011 57)⟩,⟨⟨Z551,Z4004,Z551,Z551⟩,Z1598,Z2465,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z827 1),Z4074,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1868,(R Z2673 u20 20),Z3432⟩,⟨⟨(R u30 Z1091 30),Z4166,(R u30 Z1091 30),(R u30 Z1091 30)⟩,(R u121 Z2096 121),Z2817,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1172 71),(R Z2164 u122 122),Z2875⟩,⟨⟨(R u71 Z369 71),Z3932,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u92 Z1443 92),Z2365,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩,⟨⟨Z683,(R Z4026 u26 26),Z683,Z683⟩,Z1723,(R u121 Z2532 121),Z3294⟩,⟨⟨(R u84 Z903 84),Z4110,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1931,(R u84 Z2693 84),Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1220 84),Z2219,(R u57 Z2919 57)⟩,⟨⟨Z467,Z3952,Z467,Z467⟩,(R u30 Z1510 30),Z2385,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z745 71),Z4043,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1760,Z2601,Z3315⟩,⟨⟨Z958,Z4135,Z958,Z958⟩,(R u101 (R u71 Z1997 71) 101),Z2767,Z3614⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3861,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u121 Z1271 121),Z2267,(R u121 Z2940 121)⟩,⟨⟨Z493,Z3972,Z493,Z493⟩,Z1581,Z2430,Z3198⟩,⟨⟨Z788,Z4061,Z788,Z788⟩,(R Z1839 u44 44),Z2646,Z3353⟩,⟨⟨(R Z1046 u5 5),Z4154,(R Z1046 u5 5),(R Z1046 u5 5)⟩,Z2054,Z2798,Z3660⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3896,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1365 u28 28),(R u101 Z2322 101),(R u57 Z3015 57)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4009,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1604,Z2474,Z3246⟩,⟨⟨(R u65 Z849 65),Z4078,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u101 Z1889 101),(R u84 Z2677 84),Z3437⟩,⟨Z1109,(R u121 Z2109 121),Z2832,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1126 u94 94),Z2135,Z2841⟩,⟨⟨(R u7 Z339 7),Z3906,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 (R u84 Z1425 84) 92),Z2340,(R u121 Z3036 121)⟩,⟨⟨Z631,Z4015,Z631,Z631⟩,(R u92 Z1637 92),Z2486,Z3256⟩,⟨⟨Z871,Z4090,Z871,Z871⟩,(R u101 Z1896 101),(R u84 Z2682 84),Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1191,Z2170,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z415 65),Z3939,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1490,Z2370,Z3095⟩,⟨⟨(R Z701 u94 94),(R Z4031 u26 26),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1749,(R Z2563 u58 58),Z3300⟩,⟨⟨Z908,Z4121,Z908,Z908⟩,(R u101 Z1937 101),(R u101 Z2734 101),Z3575⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u84 Z1226 84),Z2251,(R u57 Z2924 57)⟩,⟨⟨Z477,Z3957,Z477,Z477⟩,(R u30 (R Z1525 u26 26) 30),Z2394,(R u121 Z3143 121)⟩,⟨⟨Z758,Z4048,Z758,Z758⟩,Z1773,Z2620,Z3322⟩,⟨⟨(R u92 (R u84 Z1005 84) 92),Z4141,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,Z2023,Z2784,Z3619⟩⟩,⟨⟨⟨Z290,Z3875,Z290,Z290⟩,(R u121 Z1280 121),Z2274,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z512,Z3977,Z512,Z512⟩,Z1589,(R (R Z2456 u44 44) u64 64),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z800,Z4067,Z800,Z800⟩,Z1846,Z2652,Z3384⟩,⟨⟨Z1060,Z4159,Z1060,Z1060⟩,Z2059,Z2804,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3746,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1135 7),(R (R Z2143 u44 44) u58 58),Z2856⟩,⟨⟨Z360,Z3916,Z360,Z360⟩,(R u92 Z1433 92),Z2348,(R u121 Z3040 121)⟩,⟨⟨Z644,(R Z4019 u26 26),Z644,Z644⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3260⟩,⟨⟨(R u84 Z892 84),Z4097,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2686 84),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1205 u20 20),Z2197,Z2899⟩,⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1497 u94 94),Z2374,Z3105⟩,⟨⟨Z705,Z4035,Z705,Z705⟩,Z1753,Z2586,Z3305⟩,⟨⟨Z932,Z4127,Z932,Z932⟩,(R u101 Z1941 101),Z2748,Z3589⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u57 Z1248 57),Z2256,(R u57 Z2928 57)⟩,⟨⟨Z483,(R Z3962 u26 26),Z483,Z483⟩,Z1558,Z2409,Z3158⟩,⟨⟨Z770,Z4053,Z770,Z770⟩,Z1799,Z2633,Z3328⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z4146,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,Z2029,Z2791,Z3645⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1322,(R u101 Z2304 101),(R u57 Z3002 57)⟩,⟨⟨Z544,Z4000,Z544,Z544⟩,Z1594,Z2462,(R Z3232 u64 64)⟩,⟨⟨Z811,Z4071,Z811,Z811⟩,Z1865,Z2659,Z3390⟩,⟨⟨Z1076,Z4163,Z1076,Z1076⟩,(R u57 Z2070 57),Z2811,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1167 71),Z2152,Z2863⟩,⟨⟨(R u71 Z366 71),Z3926,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u92 (R u84 Z1437 84) 92),Z2359,(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z674,(R Z4023 u26 26),Z674,Z674⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2523 121),Z3291⟩,⟨⟨Z899,Z4105,Z899,Z899⟩,(R u37 Z1908 37),Z2690,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1215 84),Z2211,Z2909⟩,⟨⟨Z444,Z3949,Z444,Z444⟩,(R u30 Z1504 30),Z2380,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z739 71),Z4040,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1757,(R Z2592 u122 122),Z3310⟩,⟨⟨(R u84 Z948 84),Z4132,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u37 (R u7 Z1973 7) 37),Z2764,Z3602⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3837,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 Z1265 121),Z2262,(R u121 Z2937 121)⟩,⟨⟨Z487,Z3968,Z487,Z487⟩,Z1565,Z2418,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z776,Z4058,Z776,Z776⟩,Z1818,Z2643,Z3339⟩,⟨⟨Z1023,Z4151,Z1023,Z1023⟩,Z2049,Z2795,Z3654⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3884,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1362 u28 28),(R u101 Z2313 101),(R u57 Z3012 57)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4005,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1600,Z2471,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z843 65),Z4075,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1869,Z2674,Z3433⟩,⟨Z1099,(R u121 Z2100 121),Z2821,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1174 71),(R Z2166 u122 122),Z2878⟩,⟨⟨(R u71 Z370 71),Z3933,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,Z2366,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z685,(R Z4027 u26 26),Z685,Z685⟩,Z1726,Z2537,Z3295⟩,⟨⟨(R u84 Z904 84),Z4111,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u101 Z1932 101),Z2700,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1221 84),Z2220,(R u57 Z2920 57)⟩,⟨⟨Z470,Z3953,Z470,Z470⟩,(R u30 Z1514 30),Z2386,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z746 71),Z4044,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1761,Z2604,Z3316⟩,⟨⟨Z969,Z4136,Z969,Z969⟩,(R u101 (R u71 Z1999 71) 101),Z2770,Z3615⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3866,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u121 Z1274 121),Z2269,(R u121 Z2941 121)⟩,⟨⟨Z496,Z3973,Z496,Z496⟩,Z1582,Z2432,(R Z3205 u122 122)⟩,⟨⟨Z791,Z4062,Z791,Z791⟩,(R Z1840 u44 44),Z2647,Z3359⟩,⟨⟨Z1051,Z4155,Z1051,Z1051⟩,Z2055,Z2799,Z3661⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3898,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1366 u28 28),Z2325,(R u121 Z3026 121)⟩,⟨⟨Z599,Z4010,Z599,Z599⟩,Z1606,Z2480,Z3247⟩,⟨⟨(R u65 Z853 65),Z4080,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u101 Z1890 101),Z2678,Z3439⟩,⟨Z1112,Z2112,Z2833,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1127 u94 94),(R (R Z2138 u44 44) u58 58),Z2843⟩,⟨⟨(R u7 Z340 7),Z3908,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 (R u84 Z1428 84) 92),Z2341,(R u121 Z3037 121)⟩,⟨⟨Z632,Z4016,Z632,Z632⟩,(R Z1656 u94 94),Z2487,Z3257⟩,⟨⟨Z883,Z4092,Z883,Z883⟩,(R u101 Z1898 101),(R u84 Z2683 84),Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1196,(R Z2191 u44 44),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z418 65),Z3941,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1494 u94 94),Z2371,(R u92 Z3096 92)⟩,⟨⟨(R Z702 u94 94),(R Z4032 u26 26),(R Z702 u94 94),(R Z702 u94 94)⟩,Z1750,(R Z2565 u58 58),Z3301⟩,⟨⟨Z909,Z4123,Z909,Z909⟩,(R u101 Z1938 101),(R u101 Z2736 101),Z3577⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,(R u84 Z1227 84),Z2252,(R u57 Z2925 57)⟩,⟨⟨Z478,Z3958,Z478,Z478⟩,Z1553,Z2401,(R u121 Z3144 121)⟩,⟨⟨Z764,Z4049,Z764,Z764⟩,Z1787,Z2621,Z3324⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z4142,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,Z2025,Z2786,Z3620⟩⟩,⟨⟨⟨Z293,Z3876,Z293,Z293⟩,Z1282,Z2275,Z2999⟩,⟨⟨Z535,Z3978,Z535,Z535⟩,Z1590,(R (R Z2458 u44 44) u64 64),Z3211⟩,⟨⟨Z802,Z4068,Z802,Z802⟩,Z1849,Z2653,Z3385⟩,⟨⟨Z1067,Z4160,Z1067,Z1067⟩,Z2061,Z2806,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3752,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1139 7),Z2145,Z2857⟩,⟨⟨(R u71 Z362 71),Z3920,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 (R u84 Z1434 84) 92),Z2353,(R u121 Z3041 121)⟩,⟨⟨(R Z647 u69 69),(R Z4020 u26 26),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3261⟩,⟨⟨(R u84 Z894 84),Z4098,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1905,Z2687,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1209 84),Z2198,Z2906⟩,⟨⟨(R u65 Z431 65),Z3945,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1498 u94 94),Z2375,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z723 7),Z4037,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1754,(R Z2588 u122 122),Z3306⟩,⟨⟨Z935,Z4129,Z935,Z935⟩,Z1957,Z2753,Z3591⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3830,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u57 Z1250 57),Z2257,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z484,Z3963,Z484,Z484⟩,Z1559,Z2411,(R u30 Z3167 30)⟩,⟨⟨Z771,Z4055,Z771,Z771⟩,Z1813,Z2636,Z3331⟩,⟨⟨(R u92 (R u84 Z1014 84) 92),Z4147,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,Z2031,Z2792,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3881,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1328 92),(R u101 Z2307 101),(R u57 Z3003 57)⟩,⟨⟨Z546,Z4001,Z546,Z546⟩,Z1595,Z2463,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z817 1),Z4072,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1866,Z2661,Z3399⟩,⟨⟨(R u30 Z1087 30),Z4164,(R u30 Z1087 30),(R u30 Z1087 30)⟩,(R u57 Z2074 57),Z2813,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3759,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1169 71),Z2158,Z2866⟩,⟨⟨(R u71 Z367 71),Z3928,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 (R u84 Z1438 84) 92),Z2361,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z679,(R Z4024 u26 26),Z679,Z679⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2525 121),Z3292⟩,⟨⟨(R u84 Z901 84),Z4106,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u37 Z1909 37),(R u84 Z2691 84),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1217,Z2217,Z2910⟩,⟨⟨Z453,Z3950,Z453,Z453⟩,(R u30 Z1508 30),Z2382,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z740 71),Z4041,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1758,(R Z2593 u122 122),Z3313⟩,⟨⟨(R u84 Z950 84),Z4133,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u37 (R u7 Z1974 7) 37),Z2765,Z3604⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3841,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1268 121),Z2263,(R u121 Z2938 121)⟩,⟨⟨Z488,Z3970,Z488,Z488⟩,Z1566,Z2420,Z3186⟩,⟨⟨Z777,Z4059,Z777,Z777⟩,Z1831,Z2644,Z3341⟩,⟨⟨Z1024,Z4152,Z1024,Z1024⟩,Z2051,Z2796,Z3656⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1363 u28 28),(R u101 Z2317 101),(R u57 Z3013 57)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4007,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1601,Z2472,Z3244⟩,⟨⟨(R u65 Z845 65),Z4076,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1870,Z2675,Z3434⟩,⟨Z1103,(R u121 Z2102 121),Z2824,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1175 71),(R Z2167 u122 122),(R Z2880 u64 64)⟩,⟨⟨Z386,Z3934,Z386,Z386⟩,Z1473,Z2367,Z3083⟩,⟨⟨Z687,(R Z4028 u26 26),Z687,Z687⟩,Z1729,Z2541,Z3296⟩,⟨⟨(R u84 Z905 84),Z4112,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u101 Z1933 101),Z2722,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3820,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1223,Z2221,(R u57 Z2921 57)⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,(R u30 Z1515 30),Z2388,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z748 71),Z4045,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1762,Z2613,Z3318⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z4137,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u101 (R u71 Z2000 71) 101),Z2780,Z3616⟩⟩,⟨⟨⟨Z285,Z3868,Z285,Z285⟩,(R u121 Z1276 121),Z2271,(R u121 Z2942 121)⟩,⟨⟨Z499,Z3974,Z499,Z499⟩,Z1583,Z2434,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z794,Z4063,Z794,Z794⟩,(R Z1842 u44 44),Z2648,Z3372⟩,⟨⟨Z1054,Z4156,Z1054,Z1054⟩,Z2056,Z2800,Z3663⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3902,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1393,Z2329,(R u121 Z3027 121)⟩,⟨⟨(R Z621 u5 5),Z4011,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1608 30),Z2482,Z3253⟩,⟨⟨(R u65 Z856 65),Z4084,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 Z1891 101),Z2679,Z3443⟩,⟨Z1121,Z2117,Z2834,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1128 u94 94),(R (R Z2140 u44 44) u58 58),Z2845⟩,⟨⟨(R u7 Z341 7),Z3910,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 (R u84 Z1429 84) 92),Z2342,(R u121 Z3038 121)⟩,⟨⟨Z635,(R Z4017 u26 26),Z635,Z635⟩,(R u37 (R u1 Z1666 1) 37),Z2488,Z3258⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4094,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,(R u101 Z1899 101),Z2684,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1197,(R Z2193 u44 44),Z2887⟩,⟨⟨(R u65 Z421 65),(R Z3942 u26 26),(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1495 u94 94),Z2372,(R u92 Z3097 92)⟩,⟨⟨(R Z703 u94 94),(R Z4033 u26 26),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1751,(R Z2566 u58 58),Z3302⟩,⟨⟨Z910,Z4125,Z910,Z910⟩,(R u101 Z1939 101),(R u101 Z2742 101),Z3578⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,Z1228,Z2254,(R u57 Z2926 57)⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,Z1554,Z2404,(R u121 Z3149 121)⟩,⟨⟨Z765,Z4050,Z765,Z765⟩,Z1788,Z2623,Z3325⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z4144,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2026,Z2788,Z3641⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3878,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u92 Z1316 92),Z2276,(R u57 Z3000 57)⟩,⟨⟨Z540,Z3979,Z540,Z540⟩,Z1591,(R (R Z2460 u44 44) u64 64),Z3225⟩,⟨⟨Z804,Z4069,Z804,Z804⟩,Z1852,Z2655,Z3386⟩,⟨⟨(R Z1072 u69 69),Z4161,(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2064,Z2807,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1163 71),Z2148,Z2858⟩,⟨⟨(R u71 Z363 71),Z3922,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 (R u84 Z1435 84) 92),Z2356,Z3050⟩,⟨⟨(R Z651 u69 69),(R Z4021 u26 26),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121),Z3262⟩,⟨⟨Z895,Z4100,Z895,Z895⟩,(R u37 Z1906 37),(R u84 Z2688 84),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1212,Z2201,Z2907⟩,⟨⟨Z436,Z3947,Z436,Z436⟩,(R u30 Z1502 30),Z2376,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z733 71),Z4038,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1755,(R Z2589 u122 122),Z3307⟩,⟨⟨(R Z940 u20 20),Z4130,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u37 (R u7 Z1962 7) 37),Z2754,Z3595⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3831,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u57 Z1251 57),Z2260,(R u121 Z2935 121)⟩,⟨⟨Z485,Z3965,Z485,Z485⟩,Z1560,Z2412,(R u30 Z3168 30)⟩,⟨⟨Z774,Z4056,Z774,Z774⟩,Z1814,Z2641,Z3333⟩,⟨⟨(R u92 (R u84 Z1016 84) 92),Z4149,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,Z2033,Z2793,Z3652⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3882,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1339 u94 94) u122 122),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨Z548,Z4002,Z548,Z548⟩,Z1597,Z2464,(R Z3234 u64 64)⟩,⟨⟨(R u1 Z823 1),Z4073,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1867,Z2664,Z3401⟩,⟨⟨(R u30 Z1090 30),Z4165,(R u30 Z1090 30),(R u30 Z1090 30)⟩,(R u121 Z2093 121),Z2815,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,(R u71 Z1171 71),Z2161,Z2869⟩,⟨⟨(R u71 Z368 71),Z3930,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u84 Z1440 84) 92),Z2362,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z682,(R Z4025 u26 26),Z682,Z682⟩,Z1712,(R u121 Z2529 121),Z3293⟩,⟨⟨(R u84 Z902 84),Z4108,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u37 Z1910 37),(R u84 Z2692 84),Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1219 84),Z2218,Z2911⟩,⟨⟨Z455,Z3951,Z455,Z455⟩,(R u30 Z1509 30),Z2383,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z742 71),Z4042,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1759,Z2594,Z3314⟩,⟨⟨(R u84 Z952 84),Z4134,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u101 (R u71 Z1988 71) 101),Z2766,Z3613⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,(R u121 Z1270 121),Z2266,(R u121 Z2939 121)⟩,⟨⟨Z490,Z3971,Z490,Z490⟩,Z1568,Z2427,Z3187⟩,⟨⟨Z778,Z4060,Z778,Z778⟩,Z1834,Z2645,Z3351⟩,⟨⟨(R Z1044 u5 5),Z4153,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2053,Z2797,Z3658⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3886,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1364 u28 28),(R u101 Z2320 101),(R u57 Z3014 57)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4008,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1602,Z2473,Z3245⟩,⟨⟨(R u65 Z847 65),Z4077,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u37 (R Z1888 u5 5) 37),Z2676,Z3436⟩,⟨Z1106,(R u121 Z2106 121),Z2829,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,(R Z2168 u122 122),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z398 1),Z3936,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1484,Z2368,Z3084⟩,⟨⟨Z696,(R Z4029 u26 26),Z696,Z696⟩,Z1732,Z2557,Z3298⟩,⟨⟨(R u84 Z906 84),Z4113,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u101 Z1934 101),(R u101 Z2729 101),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1224,Z2222,(R u57 Z2922 57)⟩,⟨⟨Z473,Z3955,Z473,Z473⟩,(R u30 Z1516 30),Z2389,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z749 71),Z4046,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1763,Z2615,Z3319⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),Z4138,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,Z2011,Z2781,Z3617⟩⟩,⟨⟨⟨Z287,Z3873,Z287,Z287⟩,(R u121 Z1277 121),Z2272,(R u121 Z2943 121)⟩,⟨⟨Z500,Z3975,Z500,Z500⟩,Z1586,Z2435,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z797,Z4064,Z797,Z797⟩,(R Z1844 u44 44),Z2649,Z3380⟩,⟨⟨Z1056,Z4157,Z1056,Z1056⟩,Z2057,Z2802,Z3665⟩⟩,⟨⟨⟨Z334,(R Z3903 u26 26),Z334,Z334⟩,(R u92 (R u84 Z1422 84) 92),Z2330,(R u121 Z3028 121)⟩,⟨⟨(R Z625 u5 5),Z4012,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u30 Z1609 30),Z2483,Z3254⟩,⟨⟨Z859,Z4086,Z859,Z859⟩,(R u101 Z1892 101),(R u84 Z2680 84),Z3445⟩,⟨(R Z1123 u94 94),Z2124,Z2837,Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467948 ok2467948)
