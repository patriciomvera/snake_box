import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2425682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117661971955796) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 9076798001593970114710) (lf 3252619)) (node (lf 385041) (lf 12282388643) (lf 140202699612319) (lf 3162443)) (node (lf 88520954929301) (lf 1135011022429847708) (lf 7449960547) (lf 16912539772)) (node (lf 10805780625) (lf 1794243) (lf 2007251) (lf 14362001460))) (node (node (node (lf 872488965) (lf 139653278580836) (lf 872488965) (lf 872488965)) (lf 129204361732267) (lf 6241869851) (lf 3260687)) (node (lf 10805715085) (lf 1396149973036613654) (lf 123709823778976) (lf 3457381)) (node (lf 10404368998033204142098) (lf 17114325167) (lf 15906726117) (lf 125354526933016)) (node (lf 29140078338083) (lf 14832738445) (lf 17114783975) (lf 138550679928886))) (node (node (lf 188423) (lf 130303739125925) (lf 68725718491165) (lf 3375401)) (node (lf 29139004497941) (lf 94905178124558541550665770) (lf 1603340847750594596) (lf 3219847)) (node (lf 121506840682651) (lf 811075) (lf 9298226494919463764140) (lf 94569274638376)) (node (lf 125905692565637) (lf 5704933395) (lf 16846119099) (lf 14227767363))) (node (node (lf 84122371432581) (lf 16040452263) (lf 139103053652125) (lf 3522869)) (node (lf 47832447000599) (lf 68723570860077) (lf 131407277777063) (lf 12214919222)) (node (lf 14966595743) (lf 963883583311200390) (lf 16040927441) (lf 11543314476)) (node (lf 127004935774371) (lf 990909030104334484) (lf 14093884496544365527102) (lf 15301640264)))) (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044936279962468516) (lf 794711) (lf 3350935)) (node (lf 1302673) (lf 837769598262853778) (lf 9371950412022486253726) (lf 3293515)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 15906726059) (lf 92369177608216)) (node (lf 1335331) (lf 1679437) (lf 2023635) (lf 17046683700))) (node (node (lf 2483200005) (lf 129204361715875) (lf 14832853203) (lf 3227927)) (node (lf 14027071633) (lf 9076653869361651925158) (lf 6778806307) (lf 3457383)) (node (lf 120409073885339) (lf 140200551833759) (lf 130307900350637) (lf 92369446043676)) (node (lf 29139809902597) (lf 778319) (lf 16577781943) (lf 12482895930))) (node (node (lf 1237127) (lf 1062944631225090188) (lf 139103053766869) (lf 3195179)) (node (lf 86321931657363) (lf 138001260044443) (lf 128108474179749) (lf 3473789)) (node (lf 121508719730829) (lf 1859779) (lf 13503584176538449985582) (lf 11274879016)) (node (lf 1026915284114751620) (lf 14698586323) (lf 14020088513050138345532) (lf 15033172035))) (node (node (lf 756683911430455428) (lf 26941055115281) (lf 9298167940976811278492) (lf 3473719)) (node (lf 100615582834835) (lf 68723570810909) (lf 8781695141208057757862) (lf 1105992)) (node (lf 14966841503) (lf 4899528713) (lf 130857723298000) (lf 117659287601196)) (node (lf 127005338427555) (lf 1098999269653250196) (lf 1148555360443547838) (lf 14227767375)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 794709) (lf 3514795)) (node (lf 1433735) (lf 1387137825643986964) (lf 123710025212113) (lf 3490133)) (node (lf 828750302635278472) (lf 11732696719070832476190) (lf 1941613) (lf 102264782405656)) (node (lf 12013838499) (lf 14027432133) (lf 2056371) (lf 12214403126))) (node (node (lf 13221568645) (lf 1053937981860438178) (lf 16846151899) (lf 3244315)) (node (lf 1812111379) (lf 9076653868811560468630) (lf 15772459235) (lf 3309935)) (node (lf 981886983952621714) (lf 12685090977) (lf 15906676909) (lf 10469572636)) (node (lf 55528894341157) (lf 1827023) (lf 17114833147) (lf 123157785346106))) (node (node (lf 13745036271621) (lf 3288719403) (lf 139103322218709) (lf 3440941)) (node (lf 117108525703317) (lf 9224227824150619963546) (lf 9003056068993060733092) (lf 3441023)) (node (lf 8117414157133615939724) (lf 55530505150469) (lf 17114718439) (lf 117659019165736)) (node (lf 30239724216359) (lf 1744981) (lf 1139548161054703836) (lf 16913031292))) (node (node (lf 95118293082253) (lf 3959857203) (lf 105784551419033653416149022) (lf 3440955)) (node (lf 118209782161559) (lf 16980091067) (lf 15638257893) (lf 14362001415)) (node (lf 123705863954589) (lf 876621) (lf 1007715) (lf 139649520484396)) (node (lf 8486322024707362447494) (lf 5839052823) (lf 8523849825) (lf 15033172047)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 794697) (lf 3227913)) (node (lf 1187857) (lf 30239992635415) (lf 123709958095056) (lf 3514795)) (node (lf 32437539397651) (lf 17114325179) (lf 68726792429613) (lf 13892780056)) (node (lf 8338730055520019054755) (lf 14832738501) (lf 9224480056518695862450) (lf 117659958689846))) (node (node (lf 11074183301) (lf 90671650296583557193433100) (lf 68725987057749) (lf 3490077)) (node (lf 10403094675) (lf 12416524441) (lf 15772442787) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 12617973920) (lf 139104127590605) (lf 117658213859356)) (node (lf 125905692565667) (lf 15101206673) (lf 17114816747) (lf 139650460008506))) (node (node (lf 40134925950981) (lf 11745452199) (lf 139103322218653) (lf 3391797)) (node (lf 954848892909928580) (lf 33539064504365) (lf 1612349146651181126) (lf 11275395112)) (node (lf 4228112407) (lf 954875284410613892) (lf 140203773485231) (lf 139649252048936)) (node (lf 88858040197222780681601030) (lf 121510330785989) (lf 9335178535360133824700) (lf 1695816))) (node (node (lf 918820095555379332) (lf 3691405347) (lf 140202833862871) (lf 3211591)) (node (lf 7896026205551422750854) (lf 12684992669) (lf 128108541542568) (lf 15301640199)) (node (lf 10805813401) (lf 1794253) (lf 1666398938913718322) (lf 589876)) (node (lf 1333088032240467976) (lf 999917328870719638) (lf 3187075) (lf 16912449615))))) (node (node (node (node (node (lf 155653) (lf 123159530176596) (lf 155653) (lf 155653)) (lf 101716168335497) (lf 6510272597) (lf 3260675)) (node (lf 647185) (lf 12282388627) (lf 140202699579551) (lf 3195211)) (node (lf 101715094462613) (lf 1564735) (lf 8255299691) (lf 17046683655)) (node (lf 123705863905425) (lf 1925315) (lf 2007219) (lf 15033172020))) (node (node (node (lf 1409359877) (lf 138553901154406) (lf 1409359877) (lf 1409359877)) (lf 102815948431523) (lf 6107586587) (lf 3293455)) (node (lf 14026940557) (lf 105015642742935) (lf 1859683) (lf 3539301)) (node (lf 10404369013426501148690) (lf 17114325151) (lf 16980484331) (lf 126454038577176)) (node (lf 55528894275619) (lf 15906480269) (lf 17114783959) (lf 139650191573046))) (node (node (lf 319495) (lf 130304812884109) (lf 123709890978005) (lf 3408169)) (node (lf 46732801155093) (lf 94905178124558541550665754) (lf 1603336999258325028) (lf 3391869)) (node (lf 121508719730843) (lf 1614019) (lf 1957999) (lf 11274715176)) (node (lf 774711505958748292) (lf 6107619411) (lf 2072701) (lf 14228676692))) (node (node (lf 92919001325701) (lf 16040583343) (lf 9298167940976811344076) (lf 3359031)) (node (lf 47832447049751) (lf 68723570860061) (lf 128108608413863) (lf 12483354682)) (node (lf 12819095707) (lf 1035941177349128326) (lf 15906709713) (lf 11543371820)) (node (lf 100617059377319) (lf 1098999269653364884) (lf 140203773386943) (lf 15435874376)))) (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 712777) (lf 3449251)) (node (lf 1433745) (lf 11363464594523139899412) (lf 1843297) (lf 3342667)) (node (lf 720660063086346376) (lf 69823216705567) (lf 16846282987) (lf 94568200896536)) (node (lf 2886000675) (lf 7315529805) (lf 2023603) (lf 102266795671606))) (node (node (lf 78582687194285503361908741) (lf 129205167055019) (lf 16846135515) (lf 3277079)) (node (lf 936836693155217544) (lf 9076653869361651925142) (lf 7181492323) (lf 3539303)) (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 139104127639725) (lf 100066027552796)) (node (lf 55528894308389) (lf 909391) (lf 16577650871) (lf 13893058618))) (node (node (lf 1368199) (lf 1062952877763674252) (lf 121510733455517) (lf 3244331)) (node (lf 117108257235091) (lf 7010609527555859234970) (lf 9003074085041039229124) (lf 3539325)) (node (lf 6936696433977169445004) (lf 1613893) (lf 16040943847) (lf 11274936360)) (node (lf 1026915284316102788) (lf 14295916691) (lf 139105067049149) (lf 15033983072))) (node (node (lf 24740957921293) (lf 1369121227842879504) (lf 9298154428528259072156) (lf 3522871)) (node (lf 118207768879251) (lf 68723570745373) (lf 9076843046387410583718) (lf 1695879)) (node (lf 8191210140627843104918) (lf 4899512329) (lf 15973843152) (lf 123156845821996)) (node (lf 127005875298467) (lf 1761367) (lf 1148555359906676926) (lf 14228774996)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 32438747504683) (lf 696393) (lf 3547567)) (node (lf 1433759) (lf 11363464594523139899412) (lf 123710025212065) (lf 3539291)) (node (lf 828750302635262088) (lf 12819325111) (lf 68726792478821) (lf 13087473688)) (node (lf 11476983971) (lf 14832771277) (lf 1859795) (lf 12214460470))) (node (node (lf 10000375941) (lf 1053944579064422562) (lf 14967070875) (lf 3277083)) (node (lf 1812127763) (lf 12416639145) (lf 15369789603) (lf 3342703)) (node (lf 1286173) (lf 12752224440) (lf 16980484301) (lf 10469629980)) (node (lf 55528894275589) (lf 1958095) (lf 16980599019) (lf 125356808634426))) (node (node (lf 22541129293829) (lf 4228259887) (lf 123709890928797) (lf 3244337)) (node (lf 117108257235077) (lf 9224218816401005428890) (lf 9003074083391570215076) (lf 3342721)) (node (lf 8117414155484147122316) (lf 55531042021381) (lf 16040911023) (lf 123156577386536)) (node (lf 56628003282983) (lf 6241820741) (lf 1139548161054703804) (lf 17046683715))) (node (node (lf 112710479126669) (lf 3557187619) (lf 123710025195735) (lf 3277119)) (node (lf 118209782145171) (lf 103916399599773) (lf 128108608659625) (lf 14362402902)) (node (lf 10805829785) (lf 876635) (lf 1007667) (lf 12214255668)) (node (lf 8486322024707295297670) (lf 122609976533143) (lf 1040481) (lf 15034081376)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 10994736881380318601250) (lf 794649) (lf 3162383)) (node (lf 2214731785) (lf 1396149973036711974) (lf 123709958095008) (lf 3375461)) (node (lf 50031738724379) (lf 12819292335) (lf 59930162339885) (lf 116558433779736)) (node (lf 1351717) (lf 15906480325) (lf 16980549861) (lf 123157516910646))) (node (node (lf 13221666949) (lf 90673421238059478307602444) (lf 68725987057693) (lf 3277089)) (node (lf 7748434236364146507923) (lf 101717040758936) (lf 8634112179769926238370) (lf 3252619)) (node (lf 85837127663781805736230924) (lf 565315) (lf 139104127590573) (lf 123155772080156)) (node (lf 95119098552453) (lf 1008921229322190992) (lf 17114816731) (lf 589891))) (node (node (lf 22541666230281) (lf 12819226795) (lf 139103053717709) (lf 3424565)) (node (lf 1237015) (lf 33539064504349) (lf 1612349146651181094) (lf 11543830572)) (node (lf 10805829787) (lf 1026932878448541828) (lf 140203773452463) (lf 11543150636)) (node (lf 88859811084653856798556166) (lf 121510330785941) (lf 1139544861982818492) (lf 14227767368))) (node (node (lf 918828891648401540) (lf 3691405331) (lf 123710025162911) (lf 3227975)) (node (lf 1253401) (lf 16980091053) (lf 1925227) (lf 15301927012)) (node (lf 123705863938201) (lf 1925325) (lf 2023669) (lf 647220)) (node (lf 1333091880732508168) (lf 1108007568553951382) (lf 3195139) (lf 16913129596))))) (node (node (node (node (node (lf 286725) (lf 125358553464916) (lf 286725) (lf 286725)) (lf 128105521160359) (lf 712789) (lf 3285391)) (node (lf 9961593105864873607174) (lf 12550824099) (lf 8265145767599913156766) (lf 3244363)) (node (lf 88520954929289) (lf 34638576148527) (lf 16040960235) (lf 17046757502)) (node (lf 15100813465) (lf 1925339) (lf 2056439) (lf 15301640244))) (node (node (node (lf 2483101701) (lf 139653412798566) (lf 2483101701) (lf 2483101701)) (lf 129204227498147) (lf 104576584825608357357961242) (lf 3326223)) (node (lf 10805715081) (lf 135802505322647) (lf 6913040483) (lf 3359079)) (node (lf 102815008792731) (lf 140200551866551) (lf 15906726061) (lf 138548666662936)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 17114783927) (lf 13087752250))) (node (node (lf 581639) (lf 846771849111306380) (lf 139103322218715) (lf 3457321)) (node (lf 29139004465157) (lf 105015911211163) (lf 1603340847750348836) (lf 3416479)) (node (lf 121506572181645) (lf 1630403) (lf 69826438324327) (lf 100066832859176)) (node (lf 1026915284316102818) (lf 102157552558725185994768402) (lf 8389501021) (lf 14362001475))) (node (node (lf 92919001391241) (lf 1071961176664260774) (lf 8265136760400524181660) (lf 3408183)) (node (lf 84022336846697872777953286) (lf 33538661785629) (lf 9076870068535266394310) (lf 1597575)) (node (lf 14966579355) (lf 4899528773) (lf 130857723298000) (lf 13892943916)) (node (lf 127005338443943) (lf 1098995421161226388) (lf 1148555360443678942) (lf 16912449608)))) (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 1044936279962468488) (lf 712729) (lf 3457285)) (node (lf 1695889) (lf 1387141674136125476) (lf 794717) (lf 3195219)) (node (lf 828750302635278484) (lf 69823216672815) (lf 16040943787) (lf 10200973336)) (node (lf 11208532131) (lf 6241755205) (lf 2056419) (lf 12214362166))) (node (node (lf 10000343173) (lf 129205167022243) (lf 14832853147) (lf 3326231)) (node (lf 1204243) (lf 9076626847213796245654) (lf 6913024035) (lf 3178861)) (node (lf 981871590655615122) (lf 12819341497) (lf 16980484325) (lf 102265050841116)) (node (lf 55528088969221) (lf 1712335) (lf 8389615675) (lf 116560715481146))) (node (node (lf 1630343) (lf 1062952877763625100) (lf 139103053766813) (lf 3260715)) (node (lf 117108525670547) (lf 9224227824150620029098) (lf 9003074085041039229092) (lf 3359103)) (node (lf 8117288054694580748428) (lf 55530505183301) (lf 17114718443) (lf 13892911144)) (node (lf 1368103) (lf 14698602707) (lf 139104664527037) (lf 15302418532))) (node (node (lf 24740957888517) (lf 1466419) (lf 9298167940976408625308) (lf 3359035)) (node (lf 100615985504407) (lf 12685107373) (lf 9076870068535266164902) (lf 14227767303)) (node (lf 10625756950164884619280) (lf 12101424440460528091144) (lf 15973810384) (lf 125355869110316)) (node (lf 127005875364007) (lf 5839151175) (lf 1148553160883421374) (lf 14362001487)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 32438613270563) (lf 5704851481) (lf 3383707)) (node (lf 1695919) (lf 1387141674136010772) (lf 123710025113761) (lf 3244383)) (node (lf 1269787) (lf 12819325103) (lf 59930565189677) (lf 10201137176)) (node (lf 12013854883) (lf 15906513101) (lf 1859763) (lf 13893025846))) (node (node (lf 11074117765) (lf 1417261) (lf 9224371956933029675162) (lf 3326235)) (node (lf 5570224147) (lf 12416639129) (lf 15772475619) (lf 3482023)) (node (lf 51129237069845) (lf 12752224416) (lf 16980484269) (lf 13892812828)) (node (lf 95119098552483) (lf 15101206733) (lf 16980599003) (lf 126456320278586))) (node (node (lf 40133315338245) (lf 7449485359) (lf 139103322218701) (lf 3309873)) (node (lf 117108525670533) (lf 9224227823600260169882) (lf 9003074085041038983332) (lf 10201653272)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 17114718383) (lf 125355600674856)) (node (lf 56628540153895) (lf 5704818709) (lf 1139548161054572732) (lf 17047249022))) (node (node (lf 95118293049477) (lf 3557187603) (lf 140202833862875) (lf 3350935)) (node (lf 6715326495144419672198) (lf 139100906021037) (lf 15638257833) (lf 15033171975)) (node (lf 123705863954585) (lf 12175328519692063703106) (lf 811091) (lf 12482723892)) (node (lf 1384489) (lf 135804653068439) (lf 1024097) (lf 15301640271)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 598041) (lf 3211535)) (node (lf 3288473609) (lf 1396149973036711958) (lf 1013431976714698912) (lf 3391845)) (node (lf 32437673615379) (lf 12819292319) (lf 68726792233005) (lf 117657945423896)) (node (lf 29139809902627) (lf 13758931085) (lf 16980549845) (lf 125356540198966))) (node (node (lf 13221798021) (lf 103915460059301) (lf 68725718556749) (lf 3211559)) (node (lf 1220629) (lf 1531963) (lf 1876069) (lf 3449251)) (node (lf 88521223397525) (lf 581699) (lf 130307497500845) (lf 138548935098396)) (node (lf 125905692598437) (lf 1728595) (lf 17114816699) (lf 1597512))) (node (node (lf 40134926016521) (lf 16040452267) (lf 121510330736797) (lf 3473717)) (node (lf 30238247673875) (lf 68723570860085) (lf 1612345298024710182) (lf 1105972)) (node (lf 10805829783) (lf 1630279) (lf 9372022478413690945710) (lf 100067101294636)) (node (lf 96218610196643) (lf 121510330671253) (lf 2089087) (lf 14362001480))) (node (node (lf 918828892453707908) (lf 3959840803) (lf 140202833862815) (lf 3342663)) (node (lf 1677910037) (lf 16980091037) (lf 7449976939) (lf 15436144742)) (node (lf 10805813393) (lf 1794255) (lf 2056437) (lf 1695796)) (node (lf 1333091880732491784) (lf 1108003719927611542) (lf 3219847) (lf 17046683727))))) (node (node (node (node (node (lf 548869) (lf 126458065109076) (lf 548869) (lf 548869)) (lf 828755251310133384) (lf 6510272585) (lf 3326211)) (node (lf 1187975) (lf 12550824083) (lf 9371954918371161129118) (lf 3260747)) (node (lf 88520954912905) (lf 34638576148511) (lf 16846266603) (lf 85772107743256)) (node (lf 15100813457) (lf 1053962173398220994) (lf 2023651) (lf 16912449588))) (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 129205167038635) (lf 14967087323) (lf 3211543)) (node (lf 14026940553) (lf 7010591510958326464662) (lf 7181475939) (lf 3408231)) (node (lf 102814874558611) (lf 140200551833775) (lf 139104127639781) (lf 139648178307096)) (node (lf 55528357437477) (lf 647239) (lf 16577781975) (lf 12482838586))) (node (node (lf 1122439) (lf 1062952877763674276) (lf 123709890977949) (lf 3522857)) (node (lf 46732801187861) (lf 102816351084699) (lf 128108474425541) (lf 3441021)) (node (lf 121508719730837) (lf 1728707) (lf 69826438291503) (lf 13087604776)) (node (lf 1026913085091496068) (lf 14430150867) (lf 8389500989) (lf 14362894422))) (node (node (lf 684626317392527492) (lf 26941189365801) (lf 9298167940976811344028) (lf 3424567)) (node (lf 84023517438318590189256710) (lf 68723570810925) (lf 9076870068535266394278) (lf 589831)) (node (lf 12819095703) (lf 40136939708425) (lf 15973843176) (lf 116559775957036)) (node (lf 127005875314855) (lf 9003002017000365523092) (lf 1148555360443678910) (lf 17046683720)))) (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 1044936279962452104) (lf 6510256201) (lf 3482023)) (node (lf 1302663) (lf 1387141674136125460) (lf 794657) (lf 3342675)) (node (lf 828746454143238280) (lf 69823216672799) (lf 9224444023324234498218) (lf 100065759117336)) (node (lf 11476967587) (lf 7315628109) (lf 2056403) (lf 13087719478))) (node (node (lf 11074084997) (lf 837765199746654370) (lf 14967070931) (lf 3195163)) (node (lf 1543675923) (lf 9076653869361651826838) (lf 15504023779) (lf 3285391)) (node (lf 981886983952629915) (lf 12819341473) (lf 15906676941) (lf 13087506460)) (node (lf 29140078338053) (lf 1695943) (lf 8523833403) (lf 117660227125306))) (node (node (lf 1122313) (lf 1433647) (lf 123709890928845) (lf 3309867)) (node (lf 86321931657349) (lf 9224227824150620029082) (lf 8707908163813707907236) (lf 3383707)) (node (lf 8117414157133615939732) (lf 55530236715013) (lf 16040943791) (lf 116559507521576)) (node (lf 30239321546787) (lf 14430134419) (lf 139104127525053) (lf 16912449603))) (node (node (lf 95117487743109) (lf 3691421747) (lf 1826911) (lf 3391803)) (node (lf 118208171548823) (lf 12685107357) (lf 9076870067985174806694) (lf 14228185172)) (node (lf 10805829789) (lf 745549) (lf 15839592656) (lf 138550008840236)) (node (lf 6715398561535624495238) (lf 5839151127) (lf 1040509) (lf 14362992726)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 696345) (lf 3178761)) (node (lf 927837191354318982) (lf 1499191) (lf 123709890896033) (lf 3318163)) (node (lf 32437673631771) (lf 12819325087) (lf 68726792478765) (lf 10201194520)) (node (lf 12013887651) (lf 14027432077) (lf 1728691) (lf 116560447045686))) (node (node (lf 13221601413) (lf 59926403964965) (lf 1810525) (lf 3440925)) (node (lf 10134659219) (lf 101717107875993) (lf 15504007331) (lf 3359091)) (node (lf 85835946946058649289785356) (lf 12752191648) (lf 15906480301) (lf 116558702215196)) (node (lf 125905424130211) (lf 14027432081) (lf 16980598971) (lf 138550948364346))) (node (node (lf 22541666164741) (lf 7449600047) (lf 123709890863261) (lf 3375413)) (node (lf 702645114753925252) (lf 1548349) (lf 1892455) (lf 10470088732)) (node (lf 2080595991) (lf 125908377182341) (lf 140203773485287) (lf 138549740404776)) (node (lf 56628540203047) (lf 12544200348022960848916) (lf 1139548160517701820) (lf 647240))) (node (node (lf 112711552966797) (lf 3959873587) (lf 123710025195679) (lf 3547567)) (node (lf 7895918115861830975622) (lf 139100906021021) (lf 15638241449) (lf 15033491552)) (node (lf 15100813471) (lf 1695949) (lf 811059) (lf 1597492)) (node (lf 1333091880732508196) (lf 1108007568553951430) (lf 211114689265760) (lf 15302516836)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 1794139) (lf 3244303)) (node (lf 9731940489) (lf 1396146124410372118) (lf 123709957996704) (lf 3424613)) (node (lf 10404224882845128286226) (lf 17114325175) (lf 13429788191944845590604) (lf 123155503644696)) (node (lf 55528088969251) (lf 15906611405) (lf 16443547861) (lf 126456051843126))) (node (node (lf 73735) (lf 95119232770189) (lf 68725718556701) (lf 3260711)) (node (lf 29139004465171) (lf 34638576050203) (lf 1603340847750594628) (lf 3187075)) (node (lf 88521223397517) (lf 680003) (lf 139104127393965) (lf 139648446742556)) (node (lf 125905424130181) (lf 5839167571) (lf 16846250171) (lf 1695939))) (node (node (lf 79791760533807327459983364) (lf 12819226791) (lf 139103053717661) (lf 3506485)) (node (lf 30238650343447) (lf 33539064438813) (lf 1612349146650951718) (lf 12214255623)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 16040960209) (lf 13087637548)) (node (lf 100616656707747) (lf 1098999269653364932) (lf 8523735103) (lf 15033172040))) (node (node (lf 253969) (lf 12550856883) (lf 140202699612375) (lf 3490121)) (node (lf 1677910025) (lf 139100905906333) (lf 7315742763) (lf 16912449543)) (node (lf 15100813469) (lf 1925327) (lf 2007267) (lf 14227767348)) (node (lf 92919941079177) (lf 1108007568553853078) (lf 3227907) (lf 17047347326))))))
set_option maxRecDepth 524288 in
private def p2425682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x600080db0136015404c802500460084027801f0ef20ae4003873102f20442003c15b0f4e0ae437487d90f7a04440b980970c0a1e44137813705ae0b9400387608c6f1e2c16c875c8c63163c1fd462f84460b4a300c0d108be1674145c3c707c5056e13882db026d02e618a8686800f043c451800702e6025c10f83150595001e0ad80b9012e00740da800682bf0b3c169815f114104de09b828b107e18da000c0530c7a000402885fd80aa1c521ebc5b3023f16d41c340e58b6201fe2ce845f000b0bf42ea400180aa1de400280db00aa013c000865f0c221a441eb87310fb60ae40bc80d102110006002805100fe0094011800300021f0c14880e504e218a408f86010c610f5e002805100fe008c01380030002101407386270bfa18bc090842308420f5a41cc321107122a6106818d041d229e18982aa914b078c04b48a3850e0a1400e48a184b6025a44fc47907fd001602980050c79226e25784ca913310dc2e8488f87360e642e846c98b62174230ac52d0b62166c2e8400580aa014400287148877161416741dd8d6a1b22003c1dd040d0016003800501b6026c02a8099004a008c010804f003e0ae43de87d90dd21de444787db08761e44302809702e60424065801d036a077c103443b84de0a4432b865b0c2a182c331863705360c0c0888333030a0bec3ef843b0fc9223e15c84110fbe061408847c384de0a42356c31f0b4a179a34ec26f05351a1e18b80968c0b078c11cc239063617e62c582ae871f077c14082a6857f057c04b423986360a9a09dc1e30419048e307865c800f01543b080070ef1020e362869c800f001404e809b00a2020c03f802500460084003800300020b9414a86570cb6185430586630c6e194409d823b047210841c784ff06ea17e434385fd0c0a189c31980e5057e048a324c20f041a06340e442bf84ee0afc14d4005800a1922341c5350ba51a061e483e28c93014c31ec0550e9110ee174843b027510fe2cd853b05f6223a14cc1850215086e2cf85930966227c1f241d98b460fea002c05100aa001438a408185d210fc2e44005809e009c011802500a2015402981cd00fe02040ec82990ef20014148865d0c1e1a8415c820d0986129427a87e2800b013c0108023004a014402a8053039a01fc04081d9013a0a6400286810ef20b9414582390cb61af432840058102014c10d868300fe01440ec82990102014c0028055004a008c01387790522076e32e860f0d42130a002c0050002129425381db0432192431e468380a6015434187488d3f166c29d85d28d07014402a87150436073402a804f0d031f843b082b9037a081a324c6c10c9118fe15c82068437086c172869e8bf3020400286491136226228fc7c30039086e03f808100a2014c0ec82990002086c04e809b0106009401180270042001c002869f051618fc32d865d0d021a0c305860f0bf217f431b86510d421ab431e813b0476076c27f851f0b8b1294261451f8b8a147a44fc0cb003922761e580ba8d3f01543bc464d8d7a1a7a1b8c7a50dc600721b7c185102d086e04e809b00aa020403f802500460084002800306de0dc444e82df0246086c31986af0c9922763bc828b0cb6182c31b865102760e3c11d489b86e6046c10d48998d0618bc041807f000e000c091821706e918fe172828b0cb6182c31b8651027608ec1c7842109fe0dd20ecc0050006000407281d90c561abc31f489790c6190244ac1650259224e04283750c3a1b04341489188be1752447c5b10ba519ae1e383fc8c27184c33546cd8d9e1b32446c4af09e6139a445c4af09cd222635e8666910f075426d488588ae111c1c34883881a1f72330c6130cc122061e383f690ff032c1e583e290fb0c7c42046b78d6e15e243dc173066d21e626d8577053d21de038824c90eb19f4304c0850c121892439c1a5051921c6173884783620a32422c19303e520ee423854d0aaa20ec2d18844909705dc0c38096908b1f7437487d90f7a21144158405012e1f6c0bb849f09360ed422183869077212c3f288470aaa1ba43ec85e90646025c41d85f5030e1f7a41dc5f51076127c3ef484185720c8c04b8065108121be29884cc90db06ac146486b907e1b1a434c271051d1b0e36286c290a70ee424e484b909615ec42385510b3a1f6c2c086e90fb21ef41b1840507ee1f72425c8470aa21f8c2a688530b4a1e44425877890cf12940d381d50982136c432c69b0d4b1b3c35248638d9e198a430c4f7041e029c2b7485f827604e40368119022e217600480850bf61b0430e48538bd2214c3bc45ff801218042ff4853908e15443f1854d063e1e44425c26f109617442ea85110a5a214c16b87e1051a216e25288598982215e32e88558d6a1a82425c7d90f7a212c42787df08221f6a429c5350a5a1d840d887e090a309bc147484f8892116c1c3484d81b60a72425c44508aa0e1a342c00906ea17fc35d8684909311442e848478bca168c2f586e90fb20c8c1908097108b20ac421c3b910792106106820f031a07ca41fc60b0cb5181e00486090c0d20f60c3849e90771ba43ec85f50fbe0c8c1dc809690730c8c04b48378d8a196241ac2fb0ba520ce17982c5049520c62dc85bb070d20be17c817f066920b627a81e704190e0e1c1801c905720ac20484190fb920ae406840b0fbd20a6204841b0e39) (ReplayFast.packedGroup 6 0x20c618c83348f7f04cc23547078a9a1af6292856a8d17124c0c3884b1072155428e466785720ce2318c6310bd1198e181884c8cb708942874123824607da1bfc0eb07f50096012837e8c4b0aac15480ed11490dfe2f788c6828710a421383f681370c7418d8096804b050c1bf809b0049145e177872a804b0b9c21b80250a2e17b4312879d0a3219660ee860b0519189617388c908261f8428c860a8bdb06c40d287548a2f15442d084f1095e139c47a804b068a0ebc38383b511410096012851682d70c640b545eb84de21ca28bc4130fb21ba43de8363080a1f742d1847907ee163c2f240258766153401286570d9e198c26a84130dd21e443f187bd04de07541b1829f080a036c3ee85a3113d13562098748804b0b9c26a80c7052a0a3c0d2802489ab0b9c26a81a5117a21cc464878b04da1e3c39583190b7a0bbc167812908ae0e1a26ac747110a1ca21bfc14308c60dfa236c2b50651118e18f82b5030a0cda1bfc5a50286105c11a85c30e261b5438c831f0a2e14742f484d50aaa212c19a4329863e0cda157c3270652025a0a4c405093e0ec423c847d0de6025a04dc143082e08d42e1846d0136061415c833706720c6418084570292133c23183b306fe1efc2b582af0a81133e03280aa813708d423686d50e32145c04d8321099d026e38c86d50e2620f404d451788f20816202871c8137145c249842708fa0cdc04b8555013615ac10288b104c9145e28b851d8bda16142f545178aaa133a26ac5bd1062115c18044cf9096127a236c5c3075a0ee424b846308cf104c38a446385720cdc19c831906420c8c1808097028e118a0a1c5f502850abe15c8339028e0abc231c049008e0422157c4f708c60ae419b8323063e0c8404b8841055e12bc1b088f488c70ecc1d6856c883f13542bf84ce855f0194084820f115203ac0df801c8287105c38f82af0ea6069423682b50f36232432d86bd0d8e10dc44585c307a2119c0bc82e7083e14640a18816883f17242d687b102d70bbc19a4143855e1d4c23682b50f3609bc0d288c90cae1b3c33189010cce0a7c0ac86590d8a190c21b888b0b860f4423381790fe61bdc3f887c90dea144428e851702860cd417781490f620c140b58099010a189433a868b06ea107c23183930156013c0fc416b812e15542b583930775050e1378667053e036c1e8846702f2240c0b581430669240e24184051019199e0e681d50ccd11b621b82af0ea6222c2364901853622e40e6866790321684333488b85ce0c0c18c831f0f621e6c13b85ad117a195c32d86cf0d7a198c363829b117217240e688190a32168440b86678aa213c444542af8b860f4423381790fe61bdc173843705720abc3cd826f12020c0c18c832106461ec404b85ad00ca0ce40a3810901b60a7433386630d7a1b3c33886c70cae0b042e482371191240615c846d8b860f442338179066d119e236837908cd0abe15c831f115e0abc0f1887b012d0abe2d282a9055e164407880ed0bd2109c24248ff88261f7a47ec5a3075a0ed41fd83f700920d141b188310aa217923d2c5bd0f4a20c247dc50d046123e62bd857f03ca154c27348f784e20b7414946198d76186247ac5a10aa21392479c5850af6181629985d0820f0acc3024067814a00b4083806691e31a2c1ba48ef84de0a7a476c58907bd23ae16d828e857f0ab4155825f057d0fa62cb83e487c30f842c083e891cb161415441dd8ae615dc2e481dd0981232613788b290d306ac3e1464585ba21a2091c1230c891a8626c85430ad507760ee86a087af16c41eb884f8fce1074393461d8c3a02121ebc5b10ffe16cc3ea88c91016213c1eb87e711ba2392474c4a509b123760c288dc91cf163c1f148e588322072471c41d0fcd238620c87e691bf163c2be83de91bb163c2be84a111b70e441ef48d982ca04c2307c60f0c8902ee07580ba91af079c15448d589e21332469c2110581234607883fc919f03c415548cd85fe0142465c3910add23262d888c788261f9a462c105040d077e0ef82a891870d5426948c180ee093245fc1d1060a0a6a119c259032608ca305c65b0cba182c30786c70d4217242b884c0917b0b641388872917703c415648b983aa0a6a45bc04100860a7a45ac1d503ed22b60ea81f8823f047c2e9839907ad072e22488ac838b071400781ca91670b9c14648b1873e14241c348af83020ae419b46738c421abc33948ad87920f9a455c59f037e0d5c26848a18aa2168441884e50bca11e41b0484388f217923a2c0ef07f51c1e2a8856c8d23166c29685d08d0f14842b7463d81da025a31cc4750bc9184606983e48bfb16342f345db8bb61cfc2f985ef0e761cf439886110e6a1cbc209840b083a1cdc39c87070b3a11441e38473030a0f7c2fe84a1072216cc1c346118c221cdc228849b030a1c1c20e87308c23104c39845db8bb61ce420587308bfb167422885d10a4617f22edc5db0e76106439845fd8a660e1a2edc5a308f21cd439786d70bb620c42f285e90aaa0c8c42180968bb70ed424f8499030a113c38384170e6d175e25284c0823f01442ea85230a66047a243c1650866121a0adc5af058104de42b828c813715542b6405586120a72029c185067101462eb857d0bb5000602980010c790096137874480430c0c19a401f84be0832000c051000217f2003c6110c71)) (q (ReplayFast.packedGroup 6 0x257e4af84ca92df0f1c1ef496d896a16624b5c0d307ca00c408749618356175a4afc03d06b121b6137886c92a716d422485d486e31eac4af85230a66254c4b0837092d305f419c49678f960a7a4b2c6b70cad258e2d9837092c316d42ea495f8ba601442d989538f5611244a9495d837207041c1495b8f56149c29c837092b312bc27549578b2e0f8a4aac3d70d21254e22d8370914f1e2c2d687a080130a7c14d800902b218ac0734875850e049c16744db84fe229a0e9c4db09b2074c43a835e92a3075445c84df0c3e19a24a7c3df129b0f8c4a5c03b06b525262278947876a1282445c47509351b5e36b8399111523ae06088ea8c7b0ad404d82a9055607b431e4945845a06624a1c28105060d0a13cc27904f617ea420c3b71081250623c8880927f15fc2c983e48ab315642f3493d90e6069432e860f115924ee17c83348c6b09840f744ff858602cc16082c309fe048431a88f08a03140435b4305860e0c14301492f8fe224ba49cc54f0ad524de25384be917f09dc45f49358a9a16e42f249338b5212dc0f584e6926309dc45c46558caa09aa497c6f50f92224a496c41d0fb524960ab82c2916f22dc36f44a989522492495c4b309a524a63fd801b0022006435746c58fd61b1247dc5b50b661c6400888fa8fef14b43fb492784d207f248ac3b509391fde3fb85330036004448a476d8a5a1e123adc52d0ed914fe3ad853f0a561a5a492c19f098123ee38c85b30b6a23ea491c3470692166219fc33f06821ada3a6c74d0022006c00c867e92430bec19c45d98b66149c2ec46c580221b12473c01111cd22860d288a08efb187c32e46978efa1a5a48fc1a709811a663ca801b0022006434c491d901e069c3b4491b83aa129426e437180220dc248cc2fb0a6a014202bc05703f108ee134806b0475245e3b285330cf7004433d491580321a3234bc01b0032004434b467b8032006c33d48fb803600643544371803600641b848e78036006434746c580361b1246ec21310b9222e2be88e691070ee42504203839a0a7c06d810b0406043243ec557096a143a43dc223120e006a422c7d908321fca414c6a9081a1a4a3eac01d08361aa23e8c829101a103438f47cd84de13b414787cb906e19923e3c5c108691ef63de88830e291ef6205841d0e391e3e3af87778e3e10743ef475f88361d1e20c87148e5f0df41fd85a706c51c4e2cf84b10b311bbe1438285070102ee06580ba84e709cc13a85fe8dd70e7c1cd83e68877162c21d46e58b3e134a36bc57d0b1e0f92276c26f053913a6274858709d91b1600c851e8d8300dc03c46bf849609142928531003600440e346bb864221f235cc2f310f5007637b801c8d5f1c0435746a98daa1aa234cc6e10d311a5e36e86968a3f1bbc28f46938de61a4a347c6d70d1d1a3637d868c8d131c14344467f8db219fa33dc6db0cf519d63748674870f1bac1c34345809a0d1235ac04b10890d861d7836086c70ebc1b1435f874e0cf41af43878dca0e1a00dc01b070d00460088386803300641c3401d8f960072357c7d100391aa6389801c8d331e3c00e46978eee0072349c7c700391a3e397801c8d1b1f3400e46898faa007233fc747003919ee3af801c8ceb1ef400e4381870200721a2c34500390d1e1a3801c86870d0c00e43498692007231ac6750c6918b633a862c86eb1a5c1ba40858d2e0212004c6af001118a635d86288cef1aec33d461b8d82186a2fdc6c10bf5183635f860c8c8f19dc32345798d8a15e2337c6c50cdd188e34c867e80571ad4015461f8d6a1aa22bcc6b90af110963498424878b1a3c1e2461b8d1a0f121bac68906e9021631180848c1b186c04246038c3e0212015c60d00550026301800890bf0b7c42f487b8702222a312c2b70c49047e1a1811e84370d2410d4549889e2372238c2b910f5015613b805482770acc09d43c5867e0f121d4c3ab0a91017e1d48470807f00fc02f435f808a0d7a073c04101cd23e627a88f8839716740e5435986860d62034c04700d10eee1d683ba81ef012407b40f9809203e207ac04901e9211612c884483e3012c0f841ef809607ba0f9c04b03e50d6e1a1835a89770d2425d448987621222242c3b109090d861a283608abb0ecc2ae4363868a0d8a12ec25d11f5019e0238066890f0ec42434913894a136a488c47909350b4616880848bf717ec004490f8a86136a367c2c30d9e0a32486c2c30d9f195c336c6cf0cd9242e2c684e6921315dc26046b78d9e1ada483c5bf0599241603284cf02260e84019807c920710ac21385e891fb0e7c1d0824a910b004c024800b008e0364084483b8aaa15aa345c5ef0e09107e1c9839f0ad50236298841e804b0094046837788261d8204ac5ef0ee1023645885ef011a02520cac4130f2105260ca8598812b170c1e8837708261ba43f3868b080a1f7423c883b093e163c47e408d82fe22141d6808d012a05243ff488588261ba43de87e7110a1c1c41783b91071240615d833891eb15442b348b1882610443ef48a58a6206f420f46738a86159a310c08b01120caa1ffc5570bcd0fe61d883ad093d0df61fc858907fd0dde1bb837d08d50c46188867301090b46357862085970b442c882ca9147104420b871e914306ac3b6489f84de22e2445c42d109a052c03a88a2909b10ac21682ce908314dc2b5483d85da) (ReplayFast.packedGroup 6 0x4740aa40738f1623dc01989190f421dcc16e8271114e1b843ca80bd0c8a01cc08ec07113ad01ce32b866d02a204541618303127500ce47b875d006604740aa814f00e6028c08a811f0f4605ac19a878b06060a443d084390d320e343ce877305c206c44c94439823e1e8c01988f7023a0554051814f086612740b5807313c20a463c587a30eba23dc02889df07ae255428886990baa1e7421987730af606c431b82710bca0a342a8865d02bf1e7c42a85d6823f00cc47b811d02aa01cc0a785dd0bde1e844ef83350d3204a4310411d8ee6047408f89d8823b047c3d0875d05ce02f4019809911ee05ac19a878b114e0c0c13886450cae197441f866d10aa1b1c16082c3042e084c10a811502a201cc051815f0f3a06c408e415f871a1a6414885110ad6178c0af4291852217221c6c5210a9a15aa148c5bb052211d44e94291886a12741e4879b08721e5a08ec7a10eba1e4c36f878d0a3221ac21084c5071a224c08e833b0f21047e47b805113be14cc34c85b50baa167401ac1950f2d00ce3ae88f70dc21e5401a80bd023e1e2c19a830310721e8c2d789e30f42014429685330f3a1dcc31b827103620a4432b866d058604540a8803300f5278e3ca86e113af0cd441c89d693c3274c3d046cf8252054208fc7950dc202e419a4035806a23dc0aa83a3136a1e8447b8155006a0e5c1d1814f023e05940afc49d13a5047e3708795012e0cd4131856a806b23dc0a7811502aa1d74370879500f600d419a8303107202e43d1878b02be16bc4ec8795023e1e743b981b104e21b3a4efc52300a127762a6851c8d63021435849db82fe274a47bc8f70f42116422f879b08221e5a4ecc7a113af17bc3d149d58be61e6a47bc77311ee114c4e9c5f50f3521ae1738519036221aa483c521099923de012879690d716b447b886b0b9108c6284890682bf057c3d0878b05ba1dca0afc2d702be08c429a89d18c6e1dca118c2d702be0034370879500a226d422686990ee618dc03a824b049a088401c87b5029624ec0b1813082bf003c37087950b6e274411885d300a2160c22c879b13a605f40af49d382d617cc3d142318b6e14cc2918699089a04a42ea858304620b3a4e8c535123201d44da844d0496089c34c437f879e0dfa4e7c1a9033a17fa4e6c52f0a4224a24b8c1ab094a09bc0ea829f0cca19a4041860f0c3e25c426149cb8aaa159a4e4c4a503aa21a43be84dc938f14dc2928928935f089c292854b0a1d1f1e09487c692f711242e849458972251249ec26f12790cee19d89ae90bb010c42e4969856625a243dc28510f50afe4d382be8e6b13cc39a45938b3e164a475c27111d50c9e2d283269087168c42148d18b56234246ac4af11a92516142894490ef0be443b40bb879e02ea48bc535122d21f6296897a8bb3166c2ec475b8a6a1d6a3b2c5b910f919ee3b2867a8d830e743604363809a0d8a4e2c5850b0e270e12d82630a1d27061798155029e01d40938688847b1ffc008823c937f109c244415f8282057a4dec0a500d126ee11382d2874b14ac2e9434f8112019407c811085ff110c227801a84830d3c0d984c2847b1ffc00d80190d1101be17f852b00a100be037800d007a00bc11e8241059e02ac1d28141025908c61698315046126e62c3857b099909fe189827f055125a61998969013525662798958936f149c2e94361809a0d824dac2fd08c201424d9c59707ed26c617d8332935f0d341a78684935b159c2b6839501520eea432c86509b111961bd84649357179c2f281690909164e45583570b2612c422e844b002126a61f283e307320d6a4d3c04900960ab2193c1e3064e0aa24d2c209005e08320efc28103bd164e45580d50b260f9a4d1c1bf041d11961c2846493430c842aa85e6823f166c296811f0ba61634269499f896a152c277499d850207ac156499b80d204424ccc10d005a04424cbc2810689071e0068017038d239e06380c10e351cd625781bf036e0d1427545f98e6a239a153c5f9054d26561e3859d08a2253a4c9c2710b5a243445949918f720b8c39f498f84b6097c0cc498d85be0b0a4c0c3870032006c1a3834513021a4a144c01b003200441c382891245262e07885ab0cd526260d8860b03ba22ca4bbc9770f59256e2d0898880a70ae417d80528a931524388841d0f4d15263d384130f5a15243db840b08321ebc3d8818512b518f62d4863c9313156c19085e6930f0adc0768110930b0f8c1ef80bd0696076c14a49838a921eda424c59d1091260623c85a307ed25fe05f828e92fb0a342bb84c292f713c425789798b36132a4b1c1ab09891ed60be87b490a7152c25a84e686e316741b847b582de025a3d5c5f307ad1e960bc86668dc7212c2aa856b092a14722a4c5ef0f7217d43d887ab0dc625dc3d689790f6a15442d08549064220e442587a70f4a214c4b185e48f4b11e420587ae8a9316842a887ab0a3a179c23c87a50a921ebc206871092f31b8c2fa87b10bde1ee44bb87ad09ae25e43d7840b0f4d25e62d1847906c622024bbc4130f4d21760e881cf10b925d61a583de81eb11e41fb837d0b1e0f3c07a81670bd1225e0fd8897054125ce2c483e492e30754456836709b9258e22787a49213242414645fd8b4215442fe84ee92b70f1c2ce87ab08a2126c25083df07c611cc1c8803b12c61744447895b06b5))) (q (q (ReplayFast.packedGroup 6 0x12c4483435786ae034c1f04a11807a0d0a43ac53510e901764e983de80b3016402e49eb90da1f2c44f422d81a627aa0f8c22d128a143c13081f09353018c4d449238022006c491402f86f200ba203c5a5080d136e2d584da8c6f167c31b49c187260e54028402f811200ba422c59d108925ae1e3896a932704744e042e185c2264a503c6bf142127be2cd8a06880f0adc20341e78b16079a395c5a30e551b3e17b86ce93770bcc4dd44db856a136a437c4f110dd22462ce88908c6f12cc31b42f58b360bd2079c5ab01e5228e24588a292ff11444bf45958b3616524e6c5a313dd0ffe2d083fe8eb712f43ad49c78a6a271a38cc52d139914ee1ce853a84b3096438c48bb8b5622ea466c0190022274243ac45911991a562e0887480bf1a5402f49bb937616fc00c4a2180ca044a50fc5870a1d0d0619e834109b1235e2d488d6943b166c3c24a1b8a6215ba079c3cf01e60fea50cc52d09ee15a250bc53300a128462db82f7142128263488a0910f91b3e22686ce9147106c451871a942b148c11e405d80ba21722cac4b10b2925364a6896e85a70b3450a82d2878311244e943bf877e0f040734a1582c604b2509c0ef06f928462ea85f10ba61134507c5230d8926ee143812713760062489c1d5122528360ea83ae93cb189c07349b38b1626ca4bfc44913c924be06388508c6b010402182a08c5f16dc2ea453b806e0d6a275c4eb09ca063431a42f58a760bd22b9c3a300f511064d4803d07c90afe2b985710c5d09d6220892e82bf057c13a897e814b16ac078810f021a029415f4a0b834e175a4cbc597132e234217ac5b705e9273e2f7880882bf273c0af828c94130e64503492581a224924cec5a91339281e43e852d06b200f446a4a058b6e174a492c0c9019e147a27fc92509fd25b62d9896c8907120c2f44a0383621daa4b5c0f1131625ac1a24a018e3e17d439249ff8ede0be439e49fd81e2262c4cc89968d3f0bec34f48c38022006c46149fb876a12624fcc5b90b76006a308c59f0c2108e615a89f503da08e2308c3570c210ffe2dc83fe8907120c04b49f786ae070437249f5830205cc04b49f3806226a226dc0f109b527c627a856693df16ec23f85e493db079404b48c380321aa23e3c10d022603bc03280968d1b004400c801b0d191ae635c87c685eb0bd42e9440f8022230a203c9a7055e1892201c4070806103c3ee44079002101c3ed49eb80c2044a496c063021e00e4103472b8aa21caa485c41712591cae27a872a85ff110c17f472b9216210a019c7a10e560bf401949e980661caa4f3c81305ba1eba4d2c80905ba1eb2453c2fd114d165629384d283cf16540f384eb134a265a4f2c45b13ad278e09489d689a3274c26849e1889208f24cbc283132d0bfe22782ff002200641a2888093b705540a682ef02612766008801900361a4a002c4590009275e00c8011003600724eac0110385274e1ab8355070e006400d83428d5b154435649d1803619d24d7c049009a0ff24c0c555012d25a6024804b054d22461eb889092ab200c22c873692971f9434f876091fb06340f748f78aa2139a467c0db0cd51d062f688a10e8121be0de84af10dd0eb617d8682823b0eb408e4621875a188217fc3ad05fd230e1d6898085130eb41444593875a164a453c3ad12d11b8e1d686e28f6b0eb43da463d875a18f2008c3ad002100661d6801880370eb400d409b875a026a157c3ad055d20e61d688388c4b0eb431242bf875a0afa425c3ad109502e61d680b88d770eb435d4097875a025a447c16902ce0fea43dc77105ce209a216c14b02aa10b4098424580ee091447e803902a921ae018835a8e6b13cc39a46bf85ee1afa01dc3df00760f8a422c3df07c6223c4a547358e6a08223ffc0a704191fee21885988fe712d42df89ae8eb71d6c298876e8fdf16fc411876f096a26ba3f5c80f0a761da23ecc2f10ba519de33b835e82bf057c14a4719832607ba30cc0e9055910062d588ce87f3116417b8050876700fc30c86028763069446443af84ee10021d6c3ad07620ebc3ec84130fd621142288498875f0ebc3fd83b30bde17d43ff87f307f21c6420687ef01eb168c07a43f9830a0fe23cfc1ab03f10ece1d883b30bde1ffc18f851c8f2b02bc14f462f826e130206ec27b01ba0a7a111c1ab026e258208ec11d05e6088c317878d8a6e092a08ec2f3044618bc1258015001e0474292801a8ebb020c4b0462f802a003c08e82f300ee18bc43d46bf8b6e16744484637837214f4461462f802a01c405c4621849614dc35f45f18ba60e7c2ea443b829e054c050807a88030c2414d415f818a09ca08ec2f302521704377862e80e70c5416540338f2a00cc0be86e100e620e42004073806605fc3cd88f700e61d7448c811c80e701cc11a89d111ee00cc0bc817f0dc21e543da807306661e2c3b982710f360aec21d851113a61e844ef852d0a661e7434c81b10b6a0a342ea865d11f2057a21dc051023910e62c889a080e71b843ca80330f6a01cc21d838d08031e8c0bf89d4871b16f44d042918ada0e542b3407391ee01cc019805113b61e8208fc363080101ce01981290dc21e543da817f0f3601cc34c8533023b17d43d040738b7e08c4291858b0f4226842f887a2806701cc0b587a311ee00cc48c85ef0f4101ce47b803312321e84370879500e6) (ReplayFast.packedGroup 6 0x4c00a804780de147c06c8417008e1b5214cc00b0026005414c404b8c2a002c00a89190392012c36c86a90bf9012e00286dd04de185437d89190db6002c009801500de1a3c17288470cba21540d8804b0a221b2414cc59d05320ac428f404b800a09bc026804b0446130437e84a3097501be00a800b002601bc00e85f50be61c0434480e50822147a203c5210ac901be037800b08b21c0400a801308a6021e28f80250db901be009806f0016005404386830bde21d4380406f8ae6021c00a800b002601bc38082f78bde1a242dc854d108604c6374808f88161bca043c2f702fe023c043800b002610b420381310ae605441bd807a880f101c38080150016004c2f786838d1205fc4454573880e1c0400a800b002617bc344842d05ee05fc047838702620ed448a8151074615cc2f1856a8ae705fc17b8334880f0bdc02880150016004c4ef8533070e16d403f8406885b00540058013085a1c0435f8407880e147a216c2f702fe005400580130bde20c434442f7800a0a5c02680150016004c17e87010bde1a2417b80f581ea20a217bc17f05ee0054492840788261ba217bc08f010e002c009840706f60e14216870100de01ec0aa814d05ee04c2216c407070a0dec0478087002a002c00985ef0d1210b403d89da885b023c00982f9066a053c18c8130880f004c203868305f2053c46c849a880f101c04780870016004c370870105fa01442b9842c8dc3005400580130bde1a244a3888b070d18e62d085510c711a2e27b856e880f021c00582ef02aa01ec1d1816b07f2101c382468385e61a2a14cc04d00921a0a023c04700920a62354c04b008e18fa345c155029e01dc09483868d0715ec2c083fc859b16142bd8682800b1b843f180050b561bcc34586e1000a16ac00a800b002620a2158c4050de5047e22d8386800b00540058013000a0074370811f0d120c7c4b482b508361aa208fc0150026002c1668005823e1b840258049000a16442da85b30562269c1c3832d08aa285a002c7d5023e1b840258049100e1b5415a8185055a22142c18004900f1f5400a80130016105c28f47d58dc200540058013100e00742f98689063e25a415a87d4900f047c22886e1009601243f182ad0b22165c34888448fc71b8400a82b50bfb1aa420e86e8823f1b8400a800b00261c0408f8829009601242fe468b808e01242048111030a1bda08fc11f0e0117f615a82a7063e1a2a08fc6e1009a012c00a800b0092004c2fa85ef0dee1a2418f85fd023d101e2f78700859b17cc00e4285850a0b344084285850a298c40c8407030a297440387e3080e298c40c81850b3a1144250896f07222652142c2cd10220a1452e8806850b101c5318819030a0a143f1c8230bde20942d18a5712210b3620587e2850b167c531897d103109f615c82f114a1077628c860b03ba21ca12ec5bd0bce17a4142825d059a0b2c143827c850b005c142827d059d29a6131855c94cf0f7408943a585f60e9221dc12908752996178859b0c5d04f609e8072949709c416e828c8e470ae452844838b4620e4241443985fa1e92203c7e3083a1c8a194c2b30652169445789f50872101a430c4f714960c0429888a50e5606f41c888610775268e03189a284971ed4039821f027e092a531c4190fc52986181829c823f168c23c811f0bd1297e2d185e694bb104c3f14a5b85e601cc0a84a598a4214bc0084a5788f2219417f410382060ff246cc43311b1235e13885af0d6d079e27a81e711ad29561e780eb07f9294e19782a50219294619c8333030202e246ec5af0586056c08b811911b9266e4cc899a949f060419c4a4d87260eea525c333067227d413189ac85370a7c14d815901cd23b62bd88ec94531e2c14645598b721562070c0e1145129261c3801b002200641a1834707bd0f9e2c785b50b660f9c375801106b5291e2f3825b0a1d219623c893489871294432896086cf21a432e88550c1e06ac25289c9115a0d9c26141db83b60a4a091c1a504de075409188b29437166c209805d0e3528161788a048c7316ec31c49ed84e206c416c828c935f089c125407385e61ed410f807292fb114447bc05d0d21212e27a85bf8b4223da29ec53d0a520062169c5bf05a50f5634d8657052a0f544be472b89ee286a25dc5a10aa213ba218c48508620e1425d432787960f2409842af8652061c42582af0b220c9a0fec1ab03f91ac61d586b10751076623c83c703b2168c4d78941126a0bfc488849902ba0d8c1dc89ed0e552916297856e9457274c5154a4388ba112c4eb4a4188fe274a51fc1b10bad02860a980a1029d245e2918916943b28743c348958f961a72157c5a5055e22523c5c26f04e21e2a51ec52313ad28ee29187f692cb16b44b24481890217a251cc5b90d2d245622b8914897712ec2cc4a378bce175448185f10ba61414491c3870032248a39ec73d08ae206a4c0c5b10b7a1eda0b2c1650866121208fc4790b0a163c08f48958bd2179c23e898084fb10cc44a421584fa08540ad4a358a5a174a4afc95f0999259613889650c8928ce2028a3188261f722ffc5b5088a1a42139c5ff04e6068445947ef8fde24a2354c01300161aa202ec58f0b6616d402e4a2f8b6625fa325c64b043128b64e989d7145714bc2654a2981821f32513c0cd01aa0072512c589129d288e29d8154920f)) (q (ReplayFast.packedGroup 6 0x9c416c876505860b0410a82fd0426085c39d82f3022e046c06282d1112618ec1c4816d13ae28f442f85b31131173e15a840110550f66370833686cb0a04141896b105508c62ce88bd06ca1ec413682f106262814317823112fd0006412876b10361cd415287530f3609bc1b2881b0e6a20941528753000214cc51e40018cae218c40d873507b2173c3d888bf104a1dac16c865d0c1e19b413781a50dea1f243f885d9075e015418485af039e056c1618211042e02cc0ab85f713ae0e244da873b02361a144498001124d17de2d98087096e143a2ecc59d103a0f5c36484af0aa6023c4bf89ab010e13bc37d8197045d173e2ce85b705e228142f88a3c87b309bc412876b034a206c39a859d0dea1fc40ea83d903ee09a413383650cae218c35288b9053e056430486d30bee0ebc2ef87b1122628ec50243d98c8620dc1b2c8bd10e61ec417287f2854b1dac2ce82a506960d944eb89d307360e4440b81b10ade26d450283870e761ec42e2885710310d962ca82a50ed60f643cd836505ae0b9439d845f01a205e40aa85d90a750f6638283dd07b2173c2d982b90b3a174c35089a90fc6299c08786e101d2078c11486e9040d1a861ec83dd057212c430886d50b32294c35047e387b20f7415c89a914ce1b8419781e30a9e09922e7c2b90a0a14242e783390dc20c6c0f182648e0b16cc1bd859d10710d962d9876b0b3a212c2e882a50ed6212c2d983650d4322bc52688af08e2210c2b54365852e0f641ee82b90b3a28142e9832f14ce043403289a902ce2934216832b04c62862152c76b0b3a20b4419897f08be1cec17282a50f360d9418186a11096011c41583c707ca02f43e680db140a18941fe81690b46271419546a18b2a25fa1b2c97f06ca16561c387e286cb25fc22f873b05ca20b4152879b04de167442587df10560f1c1f280bd0196034c428801d0cae1a942e988af149a165440b84a50e0a0d943504595836e1652425c5110a4e012440b48438a9e025a3f1c523071f12dc2b342f3842a0b1a152c2f312fe0ae42ce83e50196034c00e84b9050216641c7831b01360a943f1438f85720e3c080833685e70ae42cb858907b6210c089806501360bca421c5890b2e1b840c0831b05e520ce416859d106620e651e85d0906720b42ce860490631b84088482d8b3a163c2d9897f07bd20a62ce85d4904b1cd440d882385f6167429a8919145e174a40cc27105b60a32408c59d0b6a25ea403c11d144d1fce35f873a859f02e416747e38dc2019408847d58eca1f1e199831b0dc1079e0f3806501351ed604d833686530c7c1944765856a0ce239ac8b110051cbe2cd89b68e4703b4153470585ae0bec50181da8e030b6c14946fd808e19aa1d9c1d504de0a7c44f8159116a1e7c129809d07651bee1e384650b31001600288a684fb001413e413d800a04f237bc0050e45120e00284828653001419446f3800a2182125c00504951bbe0028a5a80e7001403946e9800a2842371c00514a10abe00282ae8d73001435c46e1800a27d236ec0050f8d08e600282388db7001437146d9800a1ed236ac00512851aee002895c89eb001427a46b5800a1bba1a1c00506850d260028348870300141c04383800a0e0a1a3c005068d1896002872e8137001404d442d800a20e2179c0050c4902e600280b88437001410d42c9800a10b204bc005012d0b1e16f88dc8283265c07882b5133100be00282f307260e7c03a8125028209141268833043e0b24163802f012d18e62aa83210a390a1631c828489af135c534443189ae10c20f3c1e705091ab642582848b7f16fc14241f189ae07c2354ca09050913ae27582848d1f27bc1424683933a0a1231ec96d0509185644682848bfb27c414245a990de0a1211cc23905090ffe1ff82848b4f226c14245a18d5a0a122b9c735050915763f982848ab725641424557933e0a122a9c95b0509154642982848a97235414244f990fa0a1227ac63d050913ce47a828489e324cc14244ef8eca0a12274c8f9050907a60f4828483db07b414241e583ca0a12271c4e3050907860f0828483d707ac14244e78aa60a12270c4e1050913962ad82848977155c14244b78a960a1225ac4b7050912be2d0828488cb169c142442d89ae1aea1c3c4f505090d8e279828485ef135c27c42b18b520a1214cc4d70d6907ce26b81f2826313bc142411f89d20a1207ac4e7050902462728284811f15441424087896a0a12037c4af0509013626b855c808f135c1b14015905a0a12009c4f10509002e18c85bd14bd001600a800b0026011c38085f50dee0014026806f070e113c043406f808e1c042fa86f7002a002c00982f6809b004c00280470e0217d437b80150016110c043404b86060cca002c0470e0217d437b80150016004c2f78689000a06143748911011d001602387010bea1bdc00a800b002617bc3448005052e013407a404984de211c0d8885a808f011c02585b30a460a642e84047802a004c00580490dee11440234049809616cc1c2806f0122013400a800b0092004c24585f308ca1a242ce85230a9a0e94502822f0a1e161c33589aa80970ac41c380150026002c025811f0a3e111409842b1802a004c005804b023e147c22a81318822007208fc449023d012e02587050be61bdc1588131009a0124335837d11e611cc1c342b18016) (q (ReplayFast.packedGroup 6 0x58e001815312760be406b80a1003a1cd40aa814b148604d40b185250aba21dc193844082a7000c17c80a101ae007439a86d902fa0a3c0b784e7026a0f8429d8153064e0f8a09ac7350006290c52686bc81af035c3d88001003a17bc40e85bd0632048206bc783003a09c400080bd0c8a17bc40e84af0e6a04d404781d70006195c33685ad10561e3c4e680d101a6030c06b857d0aa60484241830310820b044eb821109dd035e061856b0e6a035c20f88da81af028439a80010b860d6c234896e8187000c292853713ad0286001801d0a62004c06184f3103900763c780470e6a035c40683c70142000c30881af003a0b4425981b90a62167c49585a3037622042a68a40837718dc0dc859f125627344fc865b13a506be1e38a5501d6032c2c585a3113a121c31240d787d620aa050c8170f061f7c04087530e6a02840d7879b002f036c4b8400f802e003c06b41358e6a000c00082e905ba1cec40387b0816315ec4b9408d8dc2078c4628106802b079c00a408185a2000c04081b5037600743bb82b9116220ac40185a314aa032c02380b08103020415c87768103020410582d100061f7c046841d0e3d023609a818100ca090c10785630155020616880030416149429b89d7011a205c14e87b104ea1cec2168783010211c43ef80970c7211fc12e40818006149429b89d70b7610b409084a50a22000417185ad0e3e23ac32e883f10aa1b1c25f85c901020d2c21b88030fa223b44d0848284170b4410585a31055082e3c1821d04161f7c0468817070e129400182d1083a1c7c15c8329115e01943cd8303040e073414c869d049219a4051861f121e15aa10ec7df05a210b420e871f08e2025c2aa85590ad608741cb83ba843b0b44216820b070e011c3ef808d053a000c1248233083a1c7c15c8471040e025c031821d0c72268400e85910afa163c52a843084170b4414e80031396159c2b7854d041610b404b84710eed0236168829d000606f429884f7011a1cac4e5856713720e442a689d70462082e05180a7049208cc10542318b7608c2168c0c310390a7600182ed0dee1dda147c00305f2092c03985370a4a278a13ac77700060be43d2425d8816203211cc2830c31000e0018782807f0e3401f825c83af163c1e383c9135506860c08a20816304d41c3808f016215b4216832f014e044a09ac339066606042164003800206843c780030f3604d441580f1056a0c7c11c8336826b000c3cd80a18f1e1f7c023882b1316104c401403f8db205aa001c73500061d4c01f84f701420c0c3c7882b026a1e3c00085ef103a075c4818471115e0b8404b4135878e18442cf84f70002170c1ef828b10fe03441a181b7057204d437940c38bde0002058c08f02420ffc2dd828e807f000c3a9876b01420c0c00085c3102e08dc1c385ef103a023c1ff827480071dac0508303000602c440b40038ed6028418180c3000601bc00088ff1006167c41585ef103a023c1ff89cd1459000e00082e70bd61974307865710c6069413787f10dea075409181f9053e09a413380db02b203fc30682d10c2e18ac14e8413080a00fc001829a853b200c0d7c82b03ae1bf2061c00105ce17ac32b886304de02c440b801311fe0754023882b03ae200c467829e8163000417385eb0bde207432e8855034a146411b84c503ba04841a583d3086e15f42c783df100502863b5826f01620a7434e80a1035e030a170c5590aaa0a3e14889d684e7268404b423785ce146402441af835e075e000882b0b4606820d7c0db116220ac023866b1005030e0e68001018606862f7881c818709bc00080c30d5a205c25185190362216443840a181621a740e6826f00021dac1738753034a17ac45c865d10aa17bc40e84af011e030c40b8519098a182c05083d3086e179c401857d0b1e0312061c01300de16fa058c0b10f6209bc000876b05ce199441b88730ea622cc0cd8847102e0a3c27b8135017a1c7c060873b05de06840618802834313dc2cf89070b2606841bc844b087506864eb89d308ba0f8209ac2b90412083c03280b9066e26b413086e0824312bc04785e681bf0a2c41540b180021dac173826f0cca20dc14780bd10e61d4c45981a1035e066c42388170d8619bc3f887c90dea16b416082c3046e085c05885c90c0e10dc21088f1071210f4401859f09ee241c34089d6814300042f7881d06321ec42d6842d04de0a5c3b582e7060610dc06f8665106e19bc514884710e60a3c161819b102e1d4c05e8135022a13dc39d817d01420534196809f041d037e04c87b1000217bc40e85c304de0a5c3b5829d0d3a07340eb812101be055c50082e1033606943a980650c7d048600087b10b5a0b9c3f887c90dea180c0908273084224320ebc1cd0002170c0e881d70ea612bc3568387011e1854043827589e60a442a0412180021ec42d682e70fe21f2437a82d10c0618cc13986570cda0b041618217016609d4090427385ce28a41478029015e09ca152c0ed13350006000878282db023c2f2400190361cd4412800102da1daa118c42d0902025a0b6c3c9089216d42ce85d50ba21a441788511102e1ec40d889ed0cba2154062c975098900063c788250ed6206c39a859d0dea1f243f880fb054a1d4c00082b50462195c32f866d000e0d942e78303063e0c4c18d809b103a1ec437080990b5e) (ReplayFast.packedGroup 6 0x274c04b81e90aa10dfe0b583c70c22004c0378465043a06ec11e846906fe154435d818d0385101e0098285080e118a22cc7e708162054209880b030a1e8c41084590f1211b414284370242059410e873f047a0ba425b856b03ba14943b8446d830a1e2441087a30b8607d42b1816b0ac2079c2388299035e11b404b4471878e119421b8121043a06ec39f823d0c4a220406d80ef09c6025c13781ab05d20a340ee86570ee2218c11084ed06060992236c16b08ca061413a81bb047a0eac043857d0a1e096c12c822b04420cd42ab830107e603441f0886b0215116641087e70816205423281850826202c2e181f508b20a1414c816b04ea08f425b85510ace07343c485110a4a09bc43d87410ee221cc32e860f10aa07e41b5896288b30f1c2328185086e059410e823d096e15442b681e703761894077809704be159c19a852505ae11643b844698b3e241c268446382ca087411e445983ba1e2222bc5ef1015115607d85ef109d101e25b840688a7061c19a416d895e05b21d9c165043a1a6200ec01d07650b1e00e82c688a300743424059803a016219dc01d0675113e00e885c888f007427f4311803a0c420e9c01d03a50c1600e8304888700744494375803a0dd221ec01d0c11103e00e861c810b00740424343803a180a02ec3430b6616d4008801b0032017436284130ce90d0e207843d088616cc2da834303ea0bec1ff805d0b96111c48584130822108438a44478fb6107438d8419084110c60b58284852b0a3414a82710861110e221805d088b13543a744438886103c2c684f7119625e2221c40f068616d42d9858d0b36006400d874d0dd213dc265443d8f560e32207c5b50b6612f43fb43998efe104c3bc43438b6a16cc2c6859b097a0e6400c801b00220d0c3fb84d2873316342cd853909a60e641c8805d07ae17cc4858285030a103a21dc2a3066d10c63d680c70e5910860b5831a80bb0f5c02e83f90be6030a02ec59b0b960172207ca1b0e290ffe00d89d487f314b402843d580e202e21ddc42f0ff50ee62d1816f07ed0ed60bb8096803b00743eb43ad830a04321d5c3c712990e9e0f3842c81530a64054828e872f168c0b78934871b04d4028438981860a3c296855f108a16242f2401d803a1dea1b2c16f0bc90c9e06185d482c30a3c1428161030e025c273856c8637061414241dd834a077217fc3791455023615c808c802b0ae400a403f863200fa179c2b50fa9068615c81a085c7060426742e189ee2292168c0c312a90b2624583ba855f122c2424001893e000214ec49d00010a6624d8000851f12640004285894200020c1c1830001061e0c3800082e305c4000417582ea00020bbc177000109d6239800084bb111c0004233888a000210ec443000106160c280008417125c00041e7877200020ecc4950001075e24980008377124400041af88f600020bfc47d000105f623b800082f711d4000416f88f200020b5c3b500010596227800082c7115c000413588aa0002090c4530001037e0bd800081af116400040c388a20002060c17f0001002e0b5817f0db218e42de89a10b160bbc0be82cf0aaa002c0b240a185e20cd200ec41d0e2e007420c840b082600043f487ed018202843fe40c18bde1fe40c2859d08a2252447b899481431fb42328479050a219420782ff13f5014e436877d1225007600e800108321f5a00ec01d0ffa011c3eb840b0fda168c4a084130fd1007600e84a50fea04d42bb852d00a61d2c2f9800101820b5c17d876310e6195c43180a101bd03062ff852d0b36174c02885b308a211543eb808188261b12029c01d094a035c3fa401d81861fd400e86ab0cc2020409a85f3000203043b182fb104621d43f48733082e031c38b818500a61d943a588690f25030606187f5003a1a9435380830d5619840d889ed0bae1ea428883f9140a1ccc2ce82e507aa1fa2040c0c30fea007435380830d5619843fe80810fd2058c3fc85f5000203043b1851903621302060c3ab074e05bc39980c10f260c7c090874b0356130c52585110f521b6c41e416f82fe114c417888308590306174885110da02f4060874b0e2e0ae40c281a1085a0cda0b1c0c30fea00743fe80810fd21a9c04186ab0cc20f5c03f859d0e66058c000841b08121c5c3f685a313421b84236879304de05bc1d6876282df0b94423416387ae122c42488230a2228fc3b140c38186035c3a541358bde1fe206bc4f701ae1c5c09a80010bea17cc3fc87fd05720b2429683370ace155437041358fae104c20587e90fda167c0ec87fd0bde25f43fc412185660aba061c01d0d56198430980c301bf1c5c06bc41d0fad030e050852d0a621fe43b185f50bde069446480010ffa118c3c940a181021fa405087ed08161f5a050c59f07560e9c023898b0f2609bc4a881d5053e036c050866b0b461ff2050c5ef06121fe450287a88103104c3eb401d874e0eac26c40038be2175429589e0800320ac04087530142205c06b8783035615f4000801d000617bc40e808f001604842d089cd0f621e2c181842d018616b416e8a4b1082195c4eb866d11a613ba06bc0d70e6a04d406f415385da1b8a09ac135000200742e185ef103a023c415841f139a11a209ac15300060be406b80a1003a1cd409a84b71486288c1f041358006035c050873502c601c429d813507c1))))) (q (q (q (ReplayFast.packedGroup 6 0x76c14986570cda235c0ad898d058e0f0c10b8213022e0d4212bc08d04020adc19487e7007217bc3f2859d05e6095c154809b065e08b212bc08d0b2e1102126c1071061042615b81070dc2042211fc2710e0107fe04682b703fe019404d82a6844f032c0698692827b17bc3f2407d80fa0e8409e408d847e0adc04682270221092e10a82c6844f089c0f180ed054622bc04b42459012034c357423f80ca026c15b808d066d089e15b8207011a087e03287b482eb0f1c1dc414f830605d404b414b87960d1a09fc59d064d04f61bc816b053a05a424441298242034443f829911b2053a093c5b705a220a2092c2ed06690476061887e80ef0ae41c381e5041101d6178862f140a213451d4073830a0cda017c16b06b100b62e182dd05d221ec3dc873f05da0474016837b070a26ec34480750a4a26ba016c2ed005e01cc09e802d047a170409486ef00e201d435a82ce805b047403b8151024e04943448039048a00b4126821f072a02ac04b4073805e0bb44c980730db204fc094821f0f1a08f2017c2ed005e01cc113839f047a10a4213823f0d720f540a5423f805e01cc0a28256844f0bb411f88770172089a11fc2c5005e0bb4165823f049500be094802f0479092e176824b04ad00be08e8127005e1a22113c11d118209341238075044e1a2434a823c80070f5c00185d280af06b402b443d8fce0bf4448841310150fd617e89de875313a404b42c5823a02e403883150db20bb412b82c5024e04a434482450479095e3778789075208f422e846104ad0ea6367844b04af209c012880a819f033c064868881c7104c205880b102a030c1e38844807f167406185d0804314443bf880b0f2e12f412b880907ae008402984fd01c500860fa877f0f2e00fc3d682d90ece00841b3c2f70acd00fe16b85d30af600fc18c80210bcd095e3bf880b0b860d9c28987ad0b7a0fd4071c77f03561e5c0ea826f10161bb4029886d13d6150c32b865d0606095c52f88630c1e0ea4400829f116a1e7c35980e3013a10f21b3c80b0efe0b7413882230a320d9c3b3445782d61b12228c4cb072215920b6c17b02d90d461a88442887f08cc09a86c4874b05dc0d7800086ff046408d845085eb05dc0c3809685a7017434842538a66283a0c7c5d30baa17c4291818e838f06c44644021900a150c48986ab0c2607d417d8919004208cc1c680d70d8a16cc2a6850d074a202c1238583141a071c16987ac8043228c2f9880b0aaa1dfc3708021113d005e0fa804704a60bdc00b87db0832242c38d818506fe06bc13a82f5050a15bc09a8a0e85eb05ac0f382f486ff06141be8001053203bc0b581e704660bd604b86c50a9e148c2b3401784a6201402387db1012115c2fa816f06fa005c3bf425384a6195c02387db0efe106420e871b030a0bd43b38531087e0dfc40585ef101211c602e883486ff05bc1bf846d83ce000221fc57b0b02166c1fb880902de115a17ac26f034a10fc459859b1011094e02381d510c6094c2bd85810efe09bc14f80db07f9094e43181d504a60a7c137877e84a71f6c3bf86a510c60754376889f02b20bd43b381a5087e197430781f7115a094c1348369087a137426f86b30956177c1d4443f834a09bc14688bd11920b943d68809140e1cda17ac2f5101610fc40483678bea0d9c1bf42f5941a1eb417a89ce88c7022c164445383ce15aa1fac809134a0ba4005873686ff0dfc21683f5012e05fc4ee816b0d8a1f6c2dd8251080f102c400437f885a0fd404b817f06fe00021fac5550c7205ec1fa856b02d61b142dc85590442287a1fac5370a4a1b121bfc177012e155431c817b03b21c1c2b585370d890d9e0c381e7000205bc152c80104d7102c3ed42518b4605bc2f441f185da0ce419981870171063e11986c48207022415240b1813e17d422a87270fce102c2098815101603c44c58047056a0614341810d1332032c344409f8bea115439387a306fe061404f88210fce011c209840b101620541e3878912e20d9c06d80bd0cd6042c2bd89f30161027e2fa84550e4e0dfc0c287e7008e104c205880b102a0f1c2cf8611080e027c2b1816b0ac2079c0c784c7099207c414c887f051609d40d78689047a025c114850f0b2216144c78103066d07c61e3821d037608f4312888101d603bc2c28689012e08a4287418f878e18442cf821b12de0f94372821d0376032c11e88810d1216140c7850e813f0f1c308859f030a1e8c14280010242059410e81af0e7e08f425885210ad6153c04b809f07ca1b9406586bb0f121dc403e82e90156013c49e409f830a00040d7828502ca087411e85210ad6153c04b850d02421cfc3d184c907ba07c4085804f013e09243c4877105d224f20f8c185000206bc1428165043a08f4290856b0a9e025c04c850b0a8612c4090873f078e18443d181d50fa61c0c2e181f501b603ac1fa86890e2607c413687b90656264414f87890b5a114c3328669060220dc337861f046a057c26f8653060a0da444b82c104a209aa203c185080e0a140b2821d0d0e08f2203c59f030a079c231829912de09d40d789d3012e1484203446383ce05ac1e3821d037608f4312852101de116604b84078a9e159a1bfc5f508aa1c9c0fa87e70816104c40a880b030a1164203837f080e079c1e386110b3e004c232829910fe25bc13a81af0d12) (ReplayFast.packedGroup 6 0x8c518880080eb144429685350472203a011c03f0712148c299817b13b1001e20c84090fba10643bc80230be6123424785f508121064208800b03aa03fc35584df06ba0d7c33e862d0fb61f941e3859f04de12f407d81d50c0206b42ed86570cbe218c003829f113e0a6c06d8303015e02cc1fe81390b16168c16d80750f7103fe137866101fe1f940d6c59f00ba03f451a40ff901203f42cd805d1469008e2f98411052e008c402877f122600843ae86a6804717cc2fa84090832002c07f80db0046011419e835f0cf206b4334861f12261f820d6c1d5053e21e447782790d561a9c3c28647010606b40fc80270b89008e0ea84df0d56184c323829f054223bc011826d04ee0c0c4c085a30eea077c3c340ff878e17cc20484190016075407f84df0d56184c32380230b46011c1fe402381f62084381878903aa27240d5801d8046007207fc3c701f607541ae835f07fa19f42d1862d1042244c35587890cc2184c137886903fe0a6a07ec2d705f621cc014400b842e106c10b800b08aa242c02381750f79015e04286548017085c005841d1216015c3f240dd82ca24a202bc0c305a5002e10b81d501ba190420b841d081a1f8448986ab0c26002c3e0877f00ae23bc07e89c8801703740058217083610743f086570f7a03fc0cfc41d0fc903fe061859d051602f4434829281bb085c3528327110d002e10b800b0525015e02b80dd008a0d7c33c82790bf60a7c0cf80ff03f10c9e252804a8017085c0fa82970576002c029804b883a1f82005c26f05ae0b7417485c700961a6c4b084550bb6002c3d9404b90c6012c45c42178e8e0c9c39285ef0e4e085c3de43278e8e003a004c1ff0011085e38a804708260c9a0e4c59d0ba504ae0a582830b31019e13a8298807709d41e680f3086a0a640bb812a801f0d64386800f06ee0bc4388891900521c2445e865d10aa0b4c39081b10e2a1ef4209871b0b3a25bc16883ab06960e6c17a816b0b8a139c2b5400f86b21c3448c802905a61c840d8837705fa0b5c38a84130f7a1c6c1e3859d07c600ec4c282d1001e019c25282f50662072410b437786b2014429988fb027e0bb21acc7150186104c38d432989ee257a102c205065214cc29188c302f6076c2998523118605ec0f3855f085a1472194c5b106510d462298096865300fc176c4670e350816061871b05da0e5c10242ed84660bb2193c1750e350c6e009852f08a10bb609a88c285b3210401442d1850a05ac1d587bc859f14c401442cb8bde207a15bc25d056d09fe2cd82d309f20f0413f42c98aa212dc2328361023d06e60dc8028858f006c0088019068906f60de8028858b0b243ff808b014e07ce45481f2856f0adc09a873c856f24a406b85f8854f0ae403942a384ee0c240ad4293883a1de213fc05d0d5109ee490802884af24c43ba424d88b61812125c2ed005108fe33b83428473219c014420185f600a2093c8eb0a91043e17682fb0f6d03963ab87510e121ca4300874e81ab0b7c2d7898d042a0dfa066c10d137a043a03fc2fd0472049c07287e70be6030409f86bf00fe163c2d985b501aa033410089d084731f6c093c12705fa106420580d701822004028829904ea094a10fc5b30e5d049e17e8126842f0794103407f8b3a117c1fc805107ce01fa093c419024d04a60d884c4824f167409980c1027e049c094858f0b6616d4100841d1185080622f80510b3a270437583a3053a033446c8150805300a41bb876681f30f2c1e380f88203140c280402980521d8204ac58312ad00a6205841d08321da4385809500521dbc2ce896f05a60eac1c8831a812b1064061876f00530254209876708161da420e870b083205bc2d18881008e05bc01484e50976053c14c8165043a19ea014c3c70b4605bc1fd89cd0bca16e433d81650dae040414c4023804600a40fc41ff84f61e520aec15d012d077e2ce82f1146d076e31c82f5053906fe0ea88ee832311242da83c9108901b606f8121053101ae036806b04ee092a0a2c145076a0cda0a2c187066d04160bd8233053902ae0c180650156044c0ef8145050902362f7878680fb046c08b8442802b01940c18110800b001415b81ff020a087a002c00501e20052002c329000a01f420285f3102901f603e82b7011a06141948189847201cc24484270277026c084c1e7050901f615b81e30dc210ec15b81e310610016002807c811b0c74391407d82761b8415b8015130e025c10682a3115d005615b824c800b023415b80150212001401c8329101617cc0df4005811a080415b851f032206d445d8329101617cc2f7818500e6202404d800503ce01f41714109856e03a412640158312042400a80471316102c19488148213076c2ee8109002a011c4c582b70be606140df898701a2085c1c0848904730614039846d0135085e0c2808d056e06d4039809b03ce077e482828483b7062404682b7007210640dfc1850225062604687db0212076c33a81bf0311076e04681b7031306243bc410981d2032c0844189802a02343f083290fce06242bd85890b0a11040cd80bd01a21cc42f787e504fa1e9c11f865d10aa175c28885f3007d062600a83290fce1f84252804713161f743dd86e7011a08040cd82b704fe1e9c13885af0472095c33a8189036a077c3b08303013617bc16c80990fca001439881a1017a)) (q (ReplayFast.packedGroup 6 0x9341d581888077166c1eb80c3007e04741ab8a650a72149c344801b007604e2150c0c10bb50a7e2a481ab10310a6e15c87428527061c2364279859e152a118c23108d509d615a82010f8e09ea022c04512361be2136c4630ad109ae009838e84cf105c405425782d6291211ac43d104d0836137878b0a2e27a20f9c187067106260c28103031100863bf879704de008411141c383e60832049c4b90386143a01bc235006d00a60498028824b0494014424f8c4200a2055c2350155043e087802883e307c4014424993ee00a2001c0030051091e11a83fe84870b34014423f8a7a00a211cc2e1005108be2d480288453271c0144227936200a2112c6bb0051088611a891c842f08d445041ff923200a20fdc2350c9101c60388028838b088401441c3844a00a20e0c243005106d62948028835b08d42a041a9846a070a0c7c235045d05ce124802882b708d40e24153846a0c020a1c525005103f629a802881f306d401440b7838200a2051c2f90051027e2d1836480b7016c493407b82a600a201bc3e1050a00dc1ce80a300f5024e02e869e810708a40cc40698572024c0b986dc80bf10643c8402385261c32005c12101a20a141f0810b014e00c4034400984d21ac2003c009000e020c48986ab0c26002c3c485ef141a1e1c3ba85b705e204fc1cc400b8106244c35586130012002c0038023030a017a041c009000e008c0ea8785010619a430f84df06ba027c3c481750731027e2f7878705a6030c1cc408380121e140058007030a008c02f87890bde28343c38a1d0eea1db402e87d880bf05bc14c80010726017c181831904ad017e2d18251120628e2004c00904de002c07d81d5052e244c0d586ab0d4e184c3238083116e1e7c2e2836b00390026137800b000e008c1f581d5030a027c00485ef01f219943348889106e19bc30f86d10682221c26f8571008a02dc18488bd0bc2050c19a82d701fa27fc161815f0236045c02f41438046002c0ea809f001203e4334861f09be0d7444486d1110e15c405b83090bc211bc1be80ef0cca20dc45e82bd008a12ac25683410cde17bc13782970656093c12d814305ae03f44ff815b02be192a0a1c09f001203e43328837016e22f4014800b000e0754334861f09be222436888870ae20c242f0846f030a0a6430785ef02861f943f0805d1295050e011800703aa104c1b4801703f208740cd89c7048d02de0ea80f90cd2187c26f835d0cca20dc2f7800b000e061401180b700020df40f380ef012e050c19a83150f6e0dc44bb414385ae043c2f58028816f001c2f781d501f219a430f84df008a221c2b888890da2002c0c2846f0bc20c0c186830f016d03e62f7800b000e061413781d5052e22dc14f88b9141a0564181830d016f0cd401183eb03aa0b5c0878029034a17ac32b865d0d4a183c26f81f703f202741b4823e813f002c003818504de008c0ea85a302de0a640008393013e0a7c45c80db060618c204fc16f0b4619a430f84df06ba26cc1fb81430b02163c1cb8922801309bc01181d5052e208400480470fce0df406d829f0cca20dc04f8413104e06b4405400984de008c003829704ea00243328837013e209c38c83d70b3603f42e940098fa61c0c0058007030a09bc01183eb01f6075414b88b906060cd416b80090cae1a9426f809f104e0bec01487e706d224f2004c26f0012067414640af822202dc08940a18052204c40787eb0b3611c2011c1ff0046170c003800b01f607540fa829701421f1437880af0052063c32b85ef013e061441e87af13ce28a432280530336067405e880f001214c4334861f0fba221c20984a31002167c4fb86e5099a08e40f38561085a01a428e80f90215063e01180a10de202bc01487c5000e002c07d81d510c61a94477889f110e244c26f80db02b20c0c25184ad101e063c00482e90e72061449d400984de0a3442881a90011063e01485310de207d414b865d0c1e17bc04f8185127620f43d788bf0fba104c1b4880103f207ec2cf89f70336015c26984cd01320d5411c80690d82158408582490a3a0f74113817b044a2922057c26f03aa0b9c09181a510e6099c13486570cba218c352860f11de227c26f81f90bde0564188830506d219da050c26f03aa028401482e7031d02860058007015e102c13780fb052e1b9c00e87e10a62167c0c280a10cae17bc04f883d0f4e16b452582dd0c8a066c05e8217113e254433283ed0cde15e416084a3042227dc2698249048e0d5411c82f903ce01e210bc00b000e061441e87a701f61b9c00e87e10b3e14c43dd81d503ea0a5c181893b0e62057c1828099042e042c06d88ef0cd2187c44384a309a6133411c85610a3a03e60dd817f01f20f8a11cc001050a1c1c21389d2842f01a4018893f13ed02860ea80a0831f21cc32b80a190c61a9447783f109bd008e01180759026102c3f2401d83aa244c0d586ab0cc2184c323801d10d1008e003800b03aa008c0ff818f113e0ebc18180a100ea1f743d78a050b3a104c40040a188161e9c0c280a0831f09bc00386650cd220dc30f8913031e102c20287e1035a1f6a0c7c7dd101e03f4209859b00ba06b40c741ff8f02077e20587788047008c09cc81508161f9a07fc52d007d008e01180ff0a6a00a429685110816219c3f040ff800e0f5c01f80af880a09aa011c00707ae) (q (ReplayFast.packedGroup 6 0x139428e409f8b7212ec04f409581f61ef2040c2c10586086408d809480b70714287400b8016003c029c0531215005e27385668017005c02981850016016a03bc4130fc1016e51982a480a7005c11982d3032100fe15482ab03da0572015c14f0db9005e0298017001e148c2d9803f1215005e029808100ee080417882d70182000c29185b3007e0dec0c280170bee1654108868f0056079c02d80cd006a031c1cc40cd828213d202dc5950182039c1bd85230b6600fc34785f70422165403b820105e20b5c04080c10006038c02d80c78bda0a5432b866d0546152202dc0cd0efd00ae29184b70ad5005e0c28053010201dc10082f105ae148c2d9803f0182000c06885db008e03b400b819508261de43d380c70612214432b8863113e1d24015805b0fc1005e27d877f0dda1f043d687db04e21e5c00b83090e9e016c40284a5009227b428d86570cba19b442a824101a903b62d582b501e22954086899901b10346068805281cf0ad40c440d19466034206bc4050fb9034629185b3007e0a92066c4050f0101de29185b3007e087c02885d30af6034407380cd066a0ce406b8077001e0bcc1b080ff01da038e071879681ff148c2fb82590aad03b600382f70ce5038e202879880ef030407d82bb01360c740f3807681af148c02880cd06720cd4068821f01c60aec06b809a81c7148c2d985d30afe014406683351386087c06082f301c60cac2c0857b035e1d12073c5230b6600fc068874f0ba616042bd857f00a2087c06080cd066a270c2028751082e003c17980e3111e0caa071c0cd066a02e406bc1e70ad615bc17b84b681a3148c2d9803f018a242c00740cd85ea082c49c40c5830a199a040c0d707e9016e291837b0962166c194405380a6003c0c2805b026a038c062405b80b610c4040405380a6033420b841d018a0144198805a818b030c21f405b88622332029c0d1019a030400180c5026a05ac1c689b511e60b4c0ff80e705ae0bc42ed80ed001e008c10b81270cae197435286cd0c1e016c206841d08620a3c3f082f5065e11bc2a4856b0b5e150c273826100a6178425282a90dbe0c2c0e9407d85822634109807c81db04d421040d1819a0304062816b01a21d0c2b7856b070e135c06f802281cf160c2c885d081bf0a6c03940d1818a04d4066838d05ae05ac068813508620614007841d0e9103460ff82d3018215bc2b5838709ae0a9c007841d12161ef43f0859d078e12940d88984818b2334040c0c50101033629980c501c6094a062c0c30b3a2922060c0c5018214cc066816f02f62764067c40b1199033606781db074e0332067c0c5018214cc1198011003600641a2834701860ee406840c1818a16c401f80df019e06142d8803f018a04140738135087e006c0088019068e0d141dc80c081cf20ec06785b10d22076c0bf80970ad615bc04785e3115e0bda071c4131199033e2d8803f018a033c06fc1e7085a094406886c9019a15ec0bf827281a3030421f40cf840a16c401f80c510760bd40828285026a10fc20a88cc819b16c42f4851d0af6157c36440c1880a0302062c54d018a1474149842c804300843a740c58a9a148c2b5817f0a4616c40dd81e70d92025c2bf857b148d0306119813513b102fe09982b6816717bc00140b181d20332057c5a302de000414c863903ce05ac11840a3811e01da035c21d0e99013e0b68002805706c407d8411080a104c0c287bb0dce1d2400282b90f2201cc19c826f0f860c0c16b86570cba1f3433680db002a044405c804f0f4e16bc2f782c3042a1f9405981570872039c2ed862700d617ec1a9802a812b0dd4327407f81be176a03dc065015e0d3a03bc285137e0002036c0d10bb500b605185da8007000c427400b8466019a001c11d11c21e24005802d0eb201dc410806d104e0f44001803b10da197442a83d703561674061803f030a144414280c5072a0f2450a400380da209c2ce8201000501de036882700ba16743f384190816030c40a803f12de149c0c2806713a501b601680b10eb100b6470818500da2384005878905720ce419b830300ee208427b802d0cae218c276869d01b6073400a810d041202e40de81b7019e054a016c2b90f1201b4413802d001609bc14b828d10a2066c05e8209021a068412f816701720caa03bc2b9066e0c0c19c87e70f1201b4413802d001609bc14b87d30e0601fc0e3828d10a2028c03d819b0366068c05e85db0f72043449780bf0b5a036c0b3860709da0cac33280770cde129420582c30af2046c1e2407f8fce0c0c15c878900da209c01688e101f6002c13782970cae218c33684ed0d3a036c0e6841308160054496810d1016205405c80bd01a2032c1e386250f72176c0a98689035e16b407c832b058601dc08d81170166129407389650c5a0f12036c8e100da0f5c07187e680db01742cd88e10d2203fc29684f7046604d411e84b112bd00ee172807f0bb500de09085da8017002c3ac87a3000a213a005c7a3006e002c01d80b1104d00ee1eb820104ea04fc1338726806f002c2fa88e3104e09d4393400b8076176c00585f50469002e427803b0bb603040fa82b5118e202c0688121001601b404a8037014a03b42448433029900ee09988e30e4e238401d811d918e202a01dc18505e60ad401d815306260cda01dc2b503ea0f5c061859d0076) (ReplayFast.packedGroup 6 0x44114800b0e32207c3ab81a70fca14440d685090a0e13ec3e786ff083a102c3928813030a1e1c0ad82e5057e044c3388651047605b432e86610c1e215450581290952247c232836b069a15dc2ba81f9039a155c2a8856300020e9423783f303be1e840308983061201f2030c34b078e13ec37f894500c202b414380bb06760454212406187a20e0c096824507ca042c2c1806101720b520efc2b502820ab20b6c86d053e136c3d04113907e193448441118bde0042067c0110bde087400581ac8043002c0f7401b8042201200cc2f5040a05b2008c39f022614840088a59003600641a38111019e2762088c2c7024e06841fb40cf822614841cf80cf002300440ef8113059e144421b800b084e10ac1208213022207bc17584130f22081c3658661125e1de2103c5c90b5a07b43d341ef88261f92008c39f0226148411081ef00221b120f7c39f0226148411081df0856087408e840683bf044c290839f0016157c0ed808f008e081c0ef81ef04431f6c10e88cc83df14841cf82210d8a083c0f74221884e0bd400042078fca081c38c41df88260882089c11303be1f6c00581ad044300943bc41fb8366068c46641d7830a075a0efc11300a6102c209871b1002061409381d78002157c0f38063042506b60fd87e48227002c1cf821d02261f9449485070a0a085c08ec1270342000a089c113006e144421b811d05d6075c0d68047041e077a0d6c00b073e06b428285070a2210dc0da8003024e077e110880f0cb21e020ebc11d022610dc0eb840b0fc1075e0c481de823b08741cf8143119a0e7c10e80118022006c163820f00320472089c21d073e044c0a182c70022006c00c88cd041e047620586928227002c1cf81ad0a0e141408987550fc2065c023820f0239044e005839f035a141428380370a2210dc13582eb0226075c023820f13121e02089c03707d6102c3de8749030a0ae4089833684d7002c3f28757032e011c10782178816204a107c127034222020ebc197036a1d440938002838b06540e2416d83ae05b417a4207843a07ee209880883df102c4ec41cb80220b1c00d8019069204c20e0c757000e1e82089c0c5001607b4031813303ce070417140638416081404b403980c6081c01c8112832f0e1c0da8003037615b20b6c1db042505260058786825f06cc0d1868c8223065400140a585e6061400581dd01360c740f38001084e087c0a080a5028e1efc1ed818503ba026c18e831303ce08b40978001043e27f446888bb0176011c0f5834481ff06540ee8216814f06d42c681b303460b1c048403d801609840da83d7011e085410581ed03ba081404b81cb007a029c20884190fb5029e2ce826d0ba6148c144403d84c2023c0da83d7042a082c1028097039607740f6800300160804196832f007a0e1c0a482af014e16741e3828902da065c31e40a78396002c138852301fe15ac1f980a70222228a0e5c533076e15aa0a4c261036a0f5c047826b0006109c21781ff07ae002c4228402807b09840da83d7011e0854197832d046a080416b820b040a025c13581dd03da0c0c0018567052215b429185cd014e0a2421781ff06c2047c0e6814903de07ec107803d0072044c0e582730732239c44a885084e71e5c20b870e84e310443624149896a0522136c59d12a509ae13f852d04d502ce11a80b300a1099e15c8179067108ce11a823300a1065e0cb818e84c317cc005425d878e049c312415180e20542129c06d006e0f8a128c06d051504de0d5813712c507160e28214849b01b401b83e082e3021c10880030262049c1b040a9853202a40b880968487050c2b541538afa15ec2bf81d30a1e085412d8350826704cc0a940d98266036203cc13300f104b6099812c825f04cc097415182a2176a0a6c14d0bb505c60b885da82c7058c2ed424184ba176a038c0710bb5051e0a385da82f305e42ed423d85de176a11ac2fd0bb5032606485da846711842ed42318bba0caa026c5dd0099087e2ee84888007179400142178bd2000a10ac5e70005084e28e800282ff05fc00142118976000a105c32300050816190800283ff11fc00141ed8632000a0eec31f0005076e2aa800283a71534001408f811e000a0e3c5e3000507161928002836b12bc00141b38b76000a0d1c5b9000506862d18002832b169400141918b7a000a03ec2df00f9035614180d48147158405140b1801a02c2004c2550011062617381dc807f0ac401f417b80de0c6a0bac59d0499035e25880d682df0804121416d8a4617da0aec20113fd014e20e805282ab16242bd81bb129d02c606580b0827f05ec001413d8b3e0dec17f4139802612c425b80f48087010402188ef0dbd02f606d80bd0f9904d62d68271067d049e0b7800282431644472411d8816203a05fc5f3017d04161e4821d07c503ce0aa85da81db026c0f3856e81cf21b43e583ae81af06d412440d5877603ca068c59f0b4e139c25b82f513a608742b781e7012e05f414c40c784da23f2060c2590a1d0236005808c817f002c16540b3889a176a057c0bf0bb5027e00587e4812b04cc1e8800b012a000c20b871501ae06140574095801604f2018c0d3056a08b408984f50062160c1f4405380a61f9404a80b280a7106c0294095883a106c04a816f121605d4023809f018208740b288cc818302a414c842d05ea)))) (q (q (ReplayFast.packedGroup 6 0x61401f807504260a6404a8069856a01a204ac1d3076501d60c28127066e0ad43cc840b0f2100fe0c2803f00d602b43cb406b804a0a6201fc185024e0cdc15a80e2804f009c007875700ae04ac03a8212804f009c025803f0e121d0c11b808f00ae084c3a48043824e102c3a8403f804e00fc021806b02560216109807d824e1ef2035c04b00d602141758519046e09bc0c481b5026e10dc1a588df014501ae0c2806a8087018c0c3812b03ce15ac0308284807f012c01382a1007e01f402180370e1a012c11b81b505a215f405140438542010c386407d8542012c0d3851900d609341a584c50d4619841d8808480d7012c1cc80438a3208dc137818905ce01f421b813707a60a64142813f08ad00fe150820b00c604ac0f380c90221009e02580270eae003c0c2878700d607bc404833503560b5c087886d0cae1974431860f117e00fc03e81d5008500fe03a803f053101d6093807480fb06d40d18211042901ae02b800e804f01f40138709030a015c038809504260a640e9806a812b01c40bf813f0e9a068c08e814303a6054c512821480e305942184057830a082c0798062804f012c038807d004e0214174886d0cae1a94431826f00ae061405287bc80af009c02b8085825603b202bc335049606ac137829f0a92195c32e88630d4a183c45f812b014a010c0e681d5036a08541b0858d0261010e14b80430d3a07dc0fc83070139009e18181ed00c602640c3809505d209bc14f85490cae19742d6813510c619b4307885505860b0431a869d09da22fc08c81570316021422780570c9e07f410c8027025d01f6222807102a201f20aac18505ea1c6c0ed84050426049c38e407d80fa04ac10987db024e101a0a8c20b00c6061c03e871b01e7079c0aa80c9824e04a204ac12b03ce0b641218111027e1a5a03ec413012901c6016829702da0a8403880f3005a0a5c15080070a860cd401682a106720aec06482f700f901c601682a100e203ce3a787430e12009419a80c9805a0a840f68063040a0322038c02d05420cd40da802d05420a5c0f68063040a01c419c82bb019209040b1824f0256079c12c82430395032603880f302a2032446c80a882ef0774056409d813a015a0b6c2a1005a24040aec2a100a9029612e8663014905560c1846c825f144c49b41218016204a08ec1d30376090a083c58f0239003e007872481ef002c3ab40bf94c20852025c15d017e012a03bc2b300d207741598005032a05dc17a81e3020e0aa4090828301fe049c07b404b809605c43f080470826102c0c78804809701dc0ee80ad009501de02987210f3a1d5403b880506de04ac09781b505ee159c2b6829102aa075a097c193050a10c40f3812f02d9064e20f8061025e15ac0dd80028097012c390418f841e203a0b8c387022905b6031821480ab00dc036805482cf07b410a415d88321f820a7c36109d504a609482848283071c14e4111853a04442b5412d866a07642b5412b8a86001c0474115811e15b414881e7015d044e0a7846d012d03b63bc8213024e102c3c040dd83ba065410a40d9896206e4124812b044902be0da808f00c6029c05140ab82fe284a052c127041e084c1ae854311d2023a01fc21d01b900c627a828105061abc01f80310359028e0478214807f061415882b50be6023c0ee8215066e16440c0803e80d3077419b4055849a14ec079402f8002015408a4001830a018400580c5000a0ae419b80010d1613dc0f385671346018c05c82630462059c086814700d200bc099823880d3167c1ee821b09950006034800b030a0ae419b8303000a1e843f28665022a104c40483c70f0e13b406d8625037606bc0004069822a002c40f818505720cdc06280a302d2059c0898069133218940ae83c7079e0362051c00b103e00143d0818505720cdc0628061000206ec0f3809700c602e4131825f04b61edc2b3803904ee16bc1c384a5008e15e41be89b3077a03ac1fb86af0b0e27140cc80af026603e202ac06100e6013400081e7012e098c2b3800b01721edc03181bb02d6061419c82d70f421f944cd80db00aa199441b80a3103e004c02384131012087444089c51251028e005875710da1e1a000c073030a002c03080010ade15ac093854304c6025c11881f10156070405d8013103d01360c28061000a03c40a088bb1336028c200825f03ce02940ee80ed0ad60dec026801282530184000856b084e087c0e34115801601d2089c18501760ae419b800b018a0c5c0b3810d0266051a051c18500c2040c03980a501da107c17b84e11176028a05dc0ef097a018405d82f702160ad40768072821712f417b800b00c219cc0e040ef8016033e0298724819b1d5c3d081c10bbe27aa05dc00b035a01840058165043a24a425b8087017606d40d18197042a05c428789c304b2064c0e2818e8177002c0b2821d125212dc03080bb001601840b2821d125212dc3f28037019e042c392840b10260f1c3c3816d0cae218c089856b030a12dc00581bb03ce189406680db01de1e8402a80970f6e0c5411582648227119403085670ad6138c0dd88808217002c0cf40cf85ca1e1a05dc5fd0ead026e15a809b00e502b615a807280fb159c030c00b019e044411487e5035a00dc030841d0e4a0ae40628073026602e40f380aa80c3002c21b80cf022206b401b839f1252) (ReplayFast.packedGroup 6 0x1cc04081a3042203040134017803a01bc1e880b90bde17cc0c2802300c2005c065824500ee063400980b705921f94123821d0816019c409401780c2066c3d0826f005e0b94146865710c6004c0248105030a1e8403780b700f624a400b82c9040623f2017c06f009200bc1298037049a09442c48075029d01860c2806f00920f44009808701160184082816110fe019c14c81e70abe09140be8361012e07a408f40b98bde033a011c5f30045003606c800c816f04f400640b381ae0032058c139001902be345800c815b09e400640a984ae0032052c0b7001902860de800c8037006c05040298052003204ec2490019026e0bd800c813306e4006408d845e003202ec05d0019022e234800c80df01bc006401380260032043c54b0019021611f800c81071844006408193a6003203fc75b001901ee38c800c80f30b4c0064077836e003203ac4c9001901ce265800c80db12c40064059859e003202ac4f700190146296800c8097166c00640498b3e003201fc00d036a01bc2cf8013059e023c13c813d018e03d201cc1b5011e00fc03b8132805f003403783631156167c12980250b12052c1b081e10ab500960068465057201b40bc810d0dba03ac0f28572803b00743c34023801a004c16780d10acd0086006806f002604f40da808f015e029c07a80910006022c47e836103fe11a200ec00d002617bc2fa8114803712f40064019800a0ad407880b10d0625aa006c0230032006c006800b139d006e00c85ef0041003601c800d0039005605c8124801b00642f78039030a00540fa800d056a040c056802f0275003604f800d00161f3c37f801500720094025801901f607d41e887a104de01242a4829f0b5e0b6c18486570cbe197406680e710c619b431188550816073c0e884ed0586204c00d80db0232046c08b8465094e19ac19d805901020d744b1838b06d901260068039030a01c4005801503ea012c09280b903ce0a1410e810b0fdd00e600c80338bde03ba016c0cb01d20eb2012c7870402030c136853f00a10076006802d02b9006e13b88630cda1adc27682c3016a046c08b861b13c9005600c85ef001600343ab80ef030a0ae4000807b00e20a6419b828502d2079c04b825f04b600e403c835b07c2032c35780f90412158c0b9400f8212266a006c0190046023400c85ef003a00642f78023001a003c0c2804b01760a140f3809b009602ec0c2800b0eae0b943f2841310120a140f3829900e2056c0d880190f4209bc2f5840b0cba204c3078067075606bc494857f0b0615f404b80cd096e005409b85110a1e270c1158133025900561a5836b07c207e406580d3039a020c357400f85ca001406282b900161e840998073060602e418a8015001d003600685ef00310036006801904c21e1a006c0190bde008c077801b004601fc0fa804b001602ec3f28413101201b402a824d053210c411e853b06b6053400688d88037006c00ec02301dd006e00e802300fe002c3ab80010fca102c209828508620a64409880903ce006a00ec0190096129400e820d0066008c00587cf0eae099c03a82b9047a211c02480730f6e195c28d83030b5e235c431866d09da0b0c2118446804717cc00c401d82f2001415a8757046a0ce200dc3ab035e0ea200cc023003600740128018804f06d4043821101e900762ce801d040209b41eb89170ba5006e0d68019114600740138275010a026400d8773007a0074003854301fa0d9a00dc099003a021413a803d003210443cb80070a86007400d816f05b601dc2a44099803a021400c84110e9d021615c827b044e060403140278032009c03ec411101101ee0168266804f0064451803d004e007413a81f5005a03f44f4812b06cd009e00c88a3007a009c00e80fd046602cc3a681d306cd007600e8045003101de0c8816680eb0b5c17382670ead007601e8019003a1d7a01fc03f0665007600c801d008b17d4012c4190fc9007600c8025003a00ae20c8778803b03ec015803b0032106400e402b846a07d407d82f3005500960258019008a10641eb80470e921de4012800504fa06c4172826f1452012420884090cae14443ed87dd10c620440ba81a10cd6233406d81d3017d011601384190e9100fe527806280770f5c06e81db0075007600c82e500be012c436801d0cae1a94022403b856a07741ec401d836209bc436801d13d6195c32e822310c6183c28a81bf116a0564004402b846a0f5c2e1801900960834208840900760394111801b0a220722013c23504cd007e00f81c2804b00143c840238bea0066005801900ee009c0128023066e061406740278032008c012802700c607cc16b820506061e843c3800f019e005601580bd0029003e3d0881301c201ec007402780c607cc0c38205019e00fc093807c804b008c00c82b9019d008e03a8023028a01cc0124023803201d415c802305ea00960ed808480470ae40b88023004e009402387bd00a6083c38d407580ea0a4c031407d8056051c054407b830e00fa03ac12700c6061c105806b83ce04a201fc2b900f500660298018804f01f414c4019804e006400781770f410066013803f0e1e077403582f502aa00640ed80dd042615f42c781b3034607641ef88c3073615aa035c70d03ba01f4109806b01fe0a640e9871b03660594461403f80ae00fc0568772807f)) (q (ReplayFast.packedGroup 5 0x48c0ea8007034a195c12a82690042218c020889f02b20024207834306e6040431483ef016a0efc30d40158006011c3a4801503b6102c3a881270031005602182128027015c0018185008e004c00a8791002e006c093801d88161e6200dc1db00321e642028797012a0a6200cc0ab0225005e02c82130ad604fc0bf81e702d61a6400b8096802b000c0038543042604fc093817f00b215ac0f3816b012e005420589d9002f01b40d1805a802b07ec466806d00b5004e00781850e920164209874f0092009c038874d03a6068c0598093042619fc08e887e801f061402a82b9001e0cda008c7730ef200443a1812b08161e040938057042500460c281f500aa003c06f4005801a000400180470f7a083c002400f80c6079c057856d00220502000c00d000200742f7809f0292004c0fa800b002a0ad40078216802b000c0fa81c10f42177c44f8665106e17ac209840b05ca202400b88128027027c0c281f500fe004c00a82b5001e102c00d4015800600a43e786ff03ea07043d085430a8e15142ef856b113e079c3328015106e19bc3db881905b606740af864b0545004e01484130816202400b801a801f0614078804d001d000600680010bde102c04f400580a60bb2000c00d00160074009800b003217bc001818505720cdc02a8005003e0194054800b0002019c14c807b125206bc22c401d801a00ca00cc5ef0ead005e024803704a1003602285f30ebe00ec022875f001a17cc015805f00960144502878b00ba174c16b80290832000c023874910e6104420486570fb61f7443181a1119e06fa006c2b90019004e2f78812801b000c02a805100f215bc1c982c4800700340058003001a004c08a40038006273c2f781ee801b00f400185f500f9000e01e8017000600340da806f011e004c048801906c100360018017036a0124037808f002602dc02c80ad09e20244053809d001a008c1a24003803a005c001402192ce2322001c1b5000601bc04780130042024415c83610072009200ec017003a005c024808d007d009e09f821d05310066009806f016e006415880030092262c07883c707f6020c4cb83bb01160b1c0d481eb016100660028002802f0124001801700320ad415885ef006202240c085f3005a08b4357828103d601ac1544003804e000c02482b103ba023c00980a30136029a013c03d0171008e158804900de01cc1b080d50101000e0118027009206d4037808f0026026c05385670006024403d81ff06c1009e1308016804717d42f78026803b008c0378013016e023c00e80a7009d009e0b8802080470124056401d814a026405081b500de01242758345010a) (q (ReplayFast.packedGroup 1 0x1e82003c003000e150c2058121024e068408383f680130034002800100121e4400e8003008e083c01a40098022003c009805701f60054001826f0762) (ReplayFast.packedGroup 0 0x340008005030a01a40068005000200240018047013e003c07b80070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2425682 : (runProg 6 (evenMask 217) (s2425682,get4 s2425682 0) p2425682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h88 h90 h96 h100 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u44 Z3058 44) 60) 64)
  have u52 := (R u64 (R u60 (R u44 Z3069 44) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2425682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4132,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1000,Z2222,Z3322⟩,⟨(R u7 Z305 7),(R u121 Z1276 121),Z2424,Z3661⟩,⟨Z573,(R Z1551 u90 90),(R u37 Z2712 37),Z3936⟩,⟨(R u96 Z801 96),(R u101 Z1898 101),(R u121 Z2933 121),(R Z4026 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1053,(R u37 Z2285 37),Z3386⟩,⟨(R u71 Z362 71),(R (R Z1366 u28 28) u59 59),(R (R Z2487 u108 108) u128 128),Z3780⟩,⟨(R Z621 u5 5),(R u96 Z1588 96),(R u120 Z2780 120),Z3954⟩,⟨Z869,(R u101 Z1940 101),(R u121 Z3036 121),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1109,Z2349,Z3508⟩,⟨Z452,Z1469,(R (R Z2563 u52 52) u58 58),Z3868⟩,⟨Z682,(R u37 (R u1 Z1678 1) 37),Z2804,Z3980⟩,⟨Z909,(R u57 Z2074 57),(R u121 Z3150 121),Z4085⟩⟩,⟨⟨Z178,(R u71 Z1174 71),Z2375,Z3570⟩,⟨Z503,Z1509,Z2627,Z3906⟩,⟨(R u71 Z740 71),(R Z1813 u100 100),(R u120 Z2891 120),(R Z4005 u100 100)⟩,⟨Z947,(R Z2165 u108 108),(R Z3237 u59 59),(R Z4108 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1018 u88 88),(R u60 (R u44 Z2229 44) 60),Z3328⟩,⟨(R u71 Z320 71),(R Z1282 u90 90),Z2434,Z3668⟩,⟨Z593,Z1566,(R u101 Z2736 101),Z3940⟩,⟨Z811,Z1905,(R u121 Z2937 121),(R Z4033 u90 90)⟩⟩,⟨⟨(R u1 Z43 1),Z1062,(R u101 Z2307 101),Z3425⟩,⟨(R u71 Z369 71),Z1389,(R u57 Z2497 57),Z3789⟩,⟨Z635,Z1598,Z2786,Z3960⟩,⟨Z878,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1125 u88 88),Z2361,Z3519⟩,⟨Z467,Z1493,Z2583,Z3877⟩,⟨Z698,(R u101 (R u65 Z1704 65) 101),(R Z2830 u56 56),(R Z3987 u100 100)⟩,⟨(R Z915 u90 90),(R u121 Z2096 121),(R Z3183 u58 58),Z4089⟩⟩,⟨⟨(R Z190 u100 100),Z1194,Z2379,Z3577⟩,⟨Z522,Z1519,Z2643,(R Z3916 u100 100)⟩,⟨(R u71 Z751 71),(R u44 Z1827 44),(R u120 (R Z2908 u88 88) 120),Z4009⟩,⟨Z956,(R Z2169 u108 108),(R Z3260 u128 128),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R u60 (R u44 Z2235 44) 60),Z3337⟩,⟨(R u71 Z328 71),(R (R Z1312 u28 28) u58 58),Z2463,Z3713⟩,⟨(R Z597 u108 108),(R Z1577 u32 32),Z2753,Z3944⟩,⟨(R u65 Z845 65),(R u101 Z1932 101),(R u121 Z2941 121),(R Z4038 u100 100)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1072 u69 69),(R u101 Z2316 101),Z3445⟩,⟨(R u1 Z392 1),Z1393,(R u121 Z2519 121),Z3824⟩,⟨(R Z651 u69 69),(R u96 Z1644 96),(R u120 Z2792 120),(R Z3968 u100 100)⟩,⟨Z882,(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121),Z4058⟩⟩,⟨⟨Z152,(R u7 Z1132 7),Z2367,Z3530⟩,⟨Z479,Z1497,Z2591,Z3883⟩,⟨Z702,Z1731,(R u120 Z2837 120),Z3991⟩,⟨Z922,Z2117,(R Z3205 u128 128),Z4100⟩⟩,⟨⟨Z287,(R u57 Z1242 57),Z2404,Z3593⟩,⟨Z529,(R u96 Z1530 96),(R u120 Z2674 120),Z3923⟩,⟨Z788,(R u37 Z1876 37),(R u57 Z2923 57),Z4016⟩,⟨Z968,(R u44 Z2179 44),(R u64 Z3267 64),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1046 u5 5),(R u60 (R u44 Z2240 44) 60),Z3353⟩,⟨Z334,Z1355,(R (R Z2482 u108 108) u128 128),Z3763⟩,⟨Z605,(R u96 Z1583 96),Z2771,Z3950⟩,⟨Z859,(R u101 Z1936 101),(R u121 Z2945 121),Z4042⟩⟩,⟨⟨(R u65 Z69 65),Z1097,Z2341,Z3456⟩,⟨(R u65 Z418 65),(R u96 Z1437 96),(R u121 Z2532 121),Z3835⟩,⟨Z675,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z2796,Z3972⟩,⟨Z897,(R u120 Z2057 120),(R u121 Z3142 121),Z4064⟩⟩,⟨⟨Z157,(R u71 Z1167 71),Z2371,Z3564⟩,⟨(R Z491 u90 90),Z1505,(R (R Z2615 u52 52) u59 59),Z3900⟩,⟨(R u7 Z722 7),(R Z1760 u100 100),Z2847,Z3998⟩,⟨Z938,Z2148,Z3209,(R Z4104 u100 100)⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1250 57),Z2414,Z3644⟩,⟨Z545,(R u96 Z1540 96),(R (R Z2697 u100 100) u124 124),Z3927⟩,⟨(R u96 Z796 96),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4022 u90 90) u100 100)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2218 u108 108),Z3318,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1004,(R u44 Z2224 44),Z3323⟩,⟨(R u7 Z306 7),(R u121 Z1277 121),Z2427,Z3663⟩,⟨Z575,Z1553,(R u37 Z2714 37),Z3937⟩,⟨Z802,(R u101 Z1899 101),(R u121 Z2934 121),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1054,(R u37 Z2294 37),Z3388⟩,⟨(R u71 Z364 71),Z1384,Z2488,Z3783⟩,⟨(R Z625 u5 5),(R u96 Z1589 96),(R u120 Z2781 120),Z3955⟩,⟨Z873,(R u101 Z1941 101),(R u121 Z3037 121),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1122,Z2356,Z3509⟩,⟨Z456,Z1470,(R (R Z2565 u52 52) u58 58),Z3874⟩,⟨Z688,(R u101 (R u65 Z1692 65) 101),Z2806,(R Z3981 u90 90)⟩,⟨(R Z911 u90 90),(R u57 Z2076 57),Z3158,Z4086⟩⟩,⟨⟨Z181,(R u71 Z1175 71),Z2376,Z3572⟩,⟨Z512,Z1510,Z2630,Z3908⟩,⟨(R u71 Z745 71),(R Z1814 u100 100),(R u120 Z2897 120),Z4006⟩,⟨Z948,(R Z2166 u108 108),Z3257,(R Z4109 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1019 u88 88),(R u60 (R u44 Z2231 44) 60),Z3333⟩,⟨(R u71 Z321 71),(R Z1309 u28 28),Z2435,Z3670⟩,⟨(R Z594 u108 108),Z1569,(R u101 Z2740 101),Z3941⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R u121 Z2938 121),Z4034⟩⟩,⟨⟨Z61,Z1064,(R u101 Z2310 101),Z3427⟩,⟨(R Z386 u88 88),Z1390,(R u57 Z2499 57),Z3792⟩,⟨(R Z646 u69 69),Z1605,Z2788,Z3963⟩,⟨Z879,(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1126 u88 88),Z2362,Z3521⟩,⟨Z470,Z1494,Z2588,Z3879⟩,⟨Z699,Z1712,(R u120 Z2833 120),Z3988⟩,⟨(R Z916 u90 90),(R u121 Z2100 121),Z3194,Z4090⟩⟩,⟨⟨Z261,(R (R Z1206 u32 32) u56 56),Z2380,Z3579⟩,⟨Z523,Z1520,Z2644,Z3920⟩,⟨Z754,(R u44 Z1833 44),(R (R u120 (R Z2909 u88 88) 120) u128 128),Z4010⟩,⟨Z958,Z2170,(R Z3261 u128 128),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1025,(R u60 (R u44 Z2237 44) 60),Z3339⟩,⟨(R u71 Z330 71),(R Z1313 u58 58),Z2465,Z3741⟩,⟨(R Z598 u108 108),(R u96 Z1580 96),Z2758,Z3947⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u121 Z2942 121),Z4039⟩⟩,⟨⟨(R u65 Z66 65),(R Z1075 u69 69),(R u101 Z2317 101),Z3446⟩,⟨(R u1 Z398 1),(R u96 Z1425 96),(R u121 Z2523 121),Z3825⟩,⟨Z652,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R u120 Z2793 120),Z3969⟩,⟨Z884,(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121),Z4059⟩⟩,⟨⟨Z153,(R u7 Z1137 7),Z2368,Z3547⟩,⟨Z481,Z1498,Z2592,Z3892⟩,⟨Z703,Z1732,(R u120 Z2839 120),Z3992⟩,⟨Z924,(R u44 Z2128 44),(R Z3206 u128 128),Z4101⟩⟩,⟨⟨Z288,(R u57 Z1244 57),Z2409,Z3610⟩,⟨Z535,Z1534,Z2677,Z3924⟩,⟨(R u96 Z790 96),(R u37 Z1885 37),(R u57 Z2925 57),(R Z4017 u90 90)⟩,⟨Z969,Z2214,(R u64 (R u60 Z3270 60) 64),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1049 u5 5),(R u60 (R u44 Z2242 44) 60),Z3382⟩,⟨(R u7 Z339 7),(R (R Z1363 u28 28) u59 59),(R (R Z2484 u108 108) u128 128),Z3775⟩,⟨Z609,(R u96 Z1584 96),Z2772,Z3951⟩,⟨Z864,(R u101 Z1937 101),(R u121 Z2977 121),Z4043⟩⟩,⟨⟨(R u65 Z70 65),Z1102,Z2345,Z3472⟩,⟨Z436,(R (R Z1444 u90 90) u124 124),Z2537,Z3854⟩,⟨Z678,(R u37 (R u1 Z1666 1) 37),Z2797,Z3973⟩,⟨Z902,(R Z2059 u100 100),(R u121 Z3143 121),(R Z4079 u100 100)⟩⟩,⟨⟨Z158,(R u71 Z1169 71),Z2372,Z3566⟩,⟨Z493,Z1506,(R (R Z2616 u52 52) u59 59),Z3902⟩,⟨(R u71 Z733 71),(R Z1761 u100 100),Z2850,(R Z3999 u90 90)⟩,⟨Z940,Z2150,(R Z3210 u128 128),(R Z4105 u100 100)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1251 57),Z2415,Z3645⟩,⟨Z546,(R u96 Z1541 96),Z2700,Z3928⟩,⟨Z797,(R u101 Z1892 101),(R u121 Z2930 121),(R Z4023 u90 90)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2219 u108 108),Z3319,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4134,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1005,(R u60 (R u44 Z2226 44) 60),Z3324⟩,⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1279 121),Z2430,Z3665⟩,⟨Z577,Z1564,(R u101 Z2729 101),Z3938⟩,⟨(R u96 Z803 96),(R u101 Z1901 101),(R u121 Z2935 121),(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4161,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1056,Z2299,Z3390⟩,⟨(R u71 Z365 71),Z1386,(R u57 Z2490 57),Z3784⟩,⟨Z628,Z1592,(R u120 Z2783 120),Z3958⟩,⟨Z875,Z1957,(R u121 Z3038 121),Z4052⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1123 u88 88),Z2358,Z3512⟩,⟨Z457,Z1487,(R (R Z2567 u52 52) u58 58),Z3875⟩,⟨Z696,(R u101 (R u65 Z1698 65) 101),Z2817,Z3982⟩,⟨(R Z912 u90 90),Z2086,(R u64 Z3172 64),Z4087⟩⟩,⟨⟨Z184,(R Z1177 u88 88),Z2377,Z3574⟩,⟨Z514,Z1517,Z2641,Z3914⟩,⟨(R u71 Z746 71),(R u44 Z1820 44),(R (R u120 Z2906 120) u128 128),Z4007⟩,⟨Z950,(R Z2167 u108 108),(R Z3258 u128 128),(R Z4112 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1021 u88 88),(R u60 (R u44 Z2233 44) 60),Z3334⟩,⟨(R u71 Z322 71),(R (R Z1310 u28 28) u58 58),(R u64 (R u44 Z2447 44) 64),Z3699⟩,⟨(R Z595 u108 108),Z1571,(R u101 Z2742 101),(R Z3942 u90 90)⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u121 Z2939 121),Z4036⟩⟩,⟨⟨(R u65 Z63 65),Z1067,(R u101 Z2311 101),Z3430⟩,⟨Z387,Z1391,(R u57 Z2503 57),Z3810⟩,⟨(R Z647 u69 69),(R u96 Z1633 96),(R u120 Z2790 120),Z3964⟩,⟨Z880,(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1128 u88 88),Z2365,Z3522⟩,⟨Z473,Z1495,Z2589,Z3880⟩,⟨Z700,Z1724,(R u120 Z2834 120),Z3989⟩,⟨Z917,(R u121 Z2102 121),Z3202,Z4092⟩⟩,⟨⟨Z264,Z1235,Z2381,Z3589⟩,⟨Z525,(R u96 Z1528 96),Z2645,Z3921⟩,⟨(R Z783 u32 32),(R Z1841 u52 52),(R (R u120 (R Z2910 u88 88) 120) u128 128),Z4011⟩,⟨Z961,(R u44 Z2172 44),(R Z3262 u128 128),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1028,(R u44 Z2238 44),Z3341⟩,⟨(R u71 Z332 71),(R (R Z1314 u28 28) u58 58),Z2470,Z3753⟩,⟨Z599,(R u96 Z1581 96),Z2760,(R Z3948 u100 100)⟩,⟨(R u65 Z851 65),(R u101 Z1934 101),(R u121 Z2943 121),Z4040⟩⟩,⟨⟨(R u65 Z67 65),Z1076,Z2325,Z3449⟩,⟨(R u1 Z402 1),(R u96 Z1426 96),(R u121 Z2525 121),Z3830⟩,⟨Z659,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R u120 Z2794 120),Z3970⟩,⟨Z891,(R u120 Z2051 120),(R u121 Z3137 121),Z4060⟩⟩,⟨⟨Z154,(R u7 Z1139 7),Z2369,Z3550⟩,⟨Z484,Z1499,Z2593,Z3896⟩,⟨Z704,Z1755,(R u120 Z2841 120),Z3993⟩,⟨Z926,(R u44 Z2132 44),(R Z3207 u128 128),Z4102⟩⟩,⟨⟨Z290,(R u57 Z1245 57),Z2411,Z3613⟩,⟨Z540,Z1535,(R u120 Z2680 120),Z3925⟩,⟨Z791,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),(R Z4018 u90 90)⟩,⟨Z970,Z2215,(R u64 (R u60 Z3276 60) 64),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,(R u60 (R u44 Z2243 44) 60),Z3384⟩,⟨(R u7 Z340 7),(R (R Z1364 u28 28) u59 59),(R Z2485 u128 128),Z3776⟩,⟨Z611,(R u96 Z1585 96),Z2773,Z3952⟩,⟨Z866,(R u101 Z1938 101),(R u121 Z2978 121),Z4044⟩⟩,⟨⟨(R u65 Z71 65),Z1107,Z2346,Z3500⟩,⟨Z440,Z1447,Z2541,Z3861⟩,⟨Z679,(R u37 (R u1 Z1672 1) 37),Z2798,Z3978⟩,⟨Z903,Z2064,(R u121 Z3144 121),(R Z4080 u100 100)⟩⟩,⟨⟨Z160,(R u71 Z1171 71),Z2373,Z3568⟩,⟨Z496,Z1507,(R (R Z2618 u52 52) u59 59),(R Z3904 u90 90)⟩,⟨(R u71 Z736 71),Z1765,Z2858,Z4000⟩,⟨Z944,Z2161,Z3211,(R Z4106 u100 100)⟩⟩,⟨⟨(R Z298 u69 69),(R u57 Z1253 57),Z2418,Z3651⟩,⟨(R u44 Z550 44),(R u96 Z1542 96),(R u37 Z2703 37),Z3930⟩,⟨(R u96 Z798 96),(R u101 Z1895 101),(R u121 Z2931 121),(R Z4024 u90 90)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z2220 u108 108),Z3320,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4135,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1017 u88 88),(R u44 Z2228 44),Z3327⟩,⟨(R u71 Z319 71),(R u121 Z1280 121),Z2432,Z3666⟩,⟨Z583,Z1565,(R u101 Z2734 101),Z3939⟩,⟨(R u96 Z804 96),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1058,(R u101 Z2304 101),Z3424⟩,⟨(R u71 Z367 71),Z1388,(R u57 Z2493 57),Z3786⟩,⟨Z631,Z1597,Z2784,Z3959⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),(R Z4053 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1124 u88 88),Z2359,Z3515⟩,⟨Z459,Z1490,Z2570,Z3876⟩,⟨Z697,(R u101 (R u65 Z1703 65) 101),Z2824,Z3986⟩,⟨(R Z914 u90 90),(R u121 Z2093 121),(R u64 Z3173 64),Z4088⟩⟩,⟨⟨(R Z189 u100 100),Z1183,Z2378,Z3575⟩,⟨Z515,Z1518,Z2642,(R Z3915 u100 100)⟩,⟨(R u71 Z748 71),Z1822,(R (R u120 (R Z2907 u88 88) 120) u128 128),Z4008⟩,⟨Z952,Z2168,(R Z3259 u128 128),(R Z4113 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1022 u88 88),(R u44 Z2234 44),Z3335⟩,⟨(R u71 Z327 71),(R (R Z1311 u28 28) u58 58),(R u64 (R u44 Z2454 44) 64),Z3706⟩,⟨(R Z596 u108 108),Z1572,Z2748,Z3943⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),(R u121 Z2940 121),Z4037⟩⟩,⟨⟨(R u65 Z64 65),(R Z1070 u69 69),(R u101 Z2313 101),Z3443⟩,⟨(R u1 Z389 1),Z1392,(R u121 Z2516 121),Z3823⟩,⟨(R Z649 u69 69),(R u96 Z1635 96),(R u120 Z2791 120),Z3967⟩,⟨Z881,(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57),Z4057⟩⟩,⟨⟨Z141,Z1129,Z2366,Z3524⟩,⟨Z477,Z1496,Z2590,Z3881⟩,⟨Z701,Z1728,(R u120 Z2836 120),Z3990⟩,⟨Z919,(R u121 Z2106 121),Z3204,Z4099⟩⟩,⟨⟨Z285,(R u57 Z1239 57),Z2382,Z3591⟩,⟨Z526,(R u96 Z1529 96),Z2646,Z3922⟩,⟨(R u96 Z787 96),(R u37 Z1875 37),(R (R u120 (R Z2911 u88 88) 120) u128 128),Z4015⟩,⟨Z964,(R u44 Z2174 44),(R u64 (R u60 Z3265 60) 64),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,(R u60 (R u44 Z2239 44) 60),Z3351⟩,⟨(R u71 (R Z333 u69 69) 71),Z1341,Z2476,Z3756⟩,⟨Z602,(R u96 Z1582 96),Z2762,Z3949⟩,⟨(R u65 Z854 65),(R u101 Z1935 101),(R u121 Z2944 121),Z4041⟩⟩,⟨⟨(R u65 Z68 65),Z1083,Z2329,Z3454⟩,⟨(R u65 Z415 65),Z1428,(R u121 Z2529 121),Z3833⟩,⟨Z673,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R u120 Z2795 120),Z3971⟩,⟨Z894,(R u120 Z2053 120),(R u121 Z3138 121),Z4063⟩⟩,⟨⟨Z155,(R u7 Z1149 7),Z2370,Z3563⟩,⟨(R Z487 u90 90),Z1500,Z2594,Z3898⟩,⟨(R u7 Z716 7),Z1758,Z2843,Z3997⟩,⟨Z935,(R Z2142 u58 58),(R Z3208 u128 128),(R Z4103 u100 100)⟩⟩,⟨⟨Z293,(R u57 Z1248 57),Z2412,Z3620⟩,⟨Z541,Z1536,(R u120 Z2686 120),Z3926⟩,⟨(R u96 Z794 96),(R u101 Z1889 101),(R u57 Z2927 57),(R Z4021 u90 90)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2217 u108 108),(R u64 (R (R Z3288 u32 32) u56 56) 64),Z4121⟩⟩⟩,⟨⟨⟨⟨Z35,Z4156,Z35,Z35⟩,Z1051,Z2276,Z3385⟩,⟨(R u71 Z361 71),(R (R Z1365 u28 28) u59 59),(R (R Z2486 u108 108) u128 128),Z3778⟩,⟨(R Z620 u5 5),(R u96 Z1586 96),(R Z2774 u56 56),Z3953⟩,⟨Z868,(R u101 Z1939 101),(R u121 Z2980 121),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1108,Z2348,Z3503⟩,⟨Z446,Z1461,(R (R Z2562 u52 52) u58 58),Z3866⟩,⟨Z680,(R u37 (R u1 Z1677 1) 37),Z2799,Z3979⟩,⟨Z906,(R u57 Z2067 57),(R u121 Z3149 121),Z4084⟩⟩,⟨⟨Z163,(R u71 Z1172 71),Z2374,Z3569⟩,⟨Z499,Z1508,(R (R Z2619 u52 52) u59 59),Z3905⟩,⟨(R u71 Z739 71),Z1787,(R u120 Z2888 120),Z4004⟩,⟨Z945,(R Z2164 u108 108),(R u64 Z3220 64),(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1274 121),Z2420,Z3658⟩,⟨(R u44 Z555 44),Z1546,(R u37 Z2710 37),Z3935⟩,⟨(R u96 Z800 96),(R u101 Z1896 101),(R u121 Z2932 121),(R Z4025 u90 90)⟩,⟨Z999,(R Z2221 u108 108),Z3321,Z4131⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2425682 ok2425682)
