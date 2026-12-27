import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2383842 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981379) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 32438747488291) (lf 122060220711062) (lf 141303956250817)) (node (node (lf 10805715085) (lf 138554572243056) (lf 10805715085) (lf 10805715085)) (lf 11363464596172608667668) (lf 123710025195735) (lf 3342663)) (node (lf 10330428896601853558792) (lf 2089147) (lf 15638257865) (lf 12080021511)) (node (lf 88521357631641) (lf 1679555) (lf 141303419363505) (lf 123156845821996))) (node (node (node (lf 4630814725) (lf 14228774996) (lf 4630814725) (lf 4630814725)) (lf 130304812884133) (lf 136903762026649) (lf 3514795)) (node (lf 1220629) (lf 1548349) (lf 141302345474257) (lf 3359063)) (node (lf 50031738740763) (lf 17248559281) (lf 62129722712165) (lf 15436144742)) (node (lf 8265006124671624773776) (lf 14832738501) (lf 2072757) (lf 123157382692916))) (node (node (node (lf 40133852274697) (lf 17047347326) (lf 40133852274697) (lf 40133852274697)) (lf 1958063) (lf 68725987057755) (lf 3424537)) (node (lf 99516339658901) (lf 68723570810925) (lf 1603338648727093284) (lf 3359083)) (node (lf 121508719730829) (lf 117111747289221) (lf 139104396091565) (lf 10201194520)) (node (lf 99517413499043) (lf 62128917192721) (lf 17249018073) (lf 125356808634426))) (node (node (node (lf 86321394720901) (lf 125359358771296) (lf 86321394720901) (lf 86321394720901)) (lf 16174686381) (lf 139103322218701) (lf 3391797)) (node (lf 10268893331) (lf 139100905906333) (lf 57731273498697) (lf 3539321)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 132507192058031) (lf 116558702215196)) (node (lf 15503515811) (lf 186923151433796) (lf 17114718431) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 119311441764505) (lf 9482770506746634698944)) (node (node (lf 11879456905) (lf 139654889193596) (lf 11879456905) (lf 11879456905)) (lf 1368215) (lf 140202833862815) (lf 3457353)) (node (lf 119307817394327) (lf 1581121) (lf 136905372803273) (lf 12885426183)) (node (lf 123705863954585) (lf 1925327) (lf 9445818464107210014928) (lf 136350985551916))) (node (node (node (lf 11074183301) (lf 15034081376) (lf 11074183301) (lf 11074183301)) (lf 8707655931444491223180) (lf 136903761928345) (lf 3227913)) (node (lf 29139004497941) (lf 68723839311931) (lf 9445746397716005191840) (lf 3408225)) (node (lf 102814874558611) (lf 581699) (lf 68727060930661) (lf 16912449543)) (node (lf 11476967587) (lf 1695823) (lf 1135043460841767092) (lf 136351522422836))) (node (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 35737416605713) (lf 53332555767837) (lf 3375389)) (node (lf 99516339626117) (lf 103916399665325) (lf 1892455) (lf 3457393)) (node (lf 8117414157133615939724) (lf 8412670172895966150788) (lf 9298240007368016167084) (lf 123155503644696)) (node (lf 15369347237) (lf 132506252353741) (lf 208915598770268) (lf 138550948364346))) (node (node (node (lf 112711552868493) (lf 138553498501216) (lf 112711552868493) (lf 112711552868493)) (lf 12953460881) (lf 9298167940976811344076) (lf 3522869)) (node (lf 10671546515) (lf 9298023808193998979228) (lf 66528037642341) (lf 3391869)) (node (lf 1826975) (lf 119310502125705) (lf 8855513644349823500462) (lf 126454307012636)) (node (lf 11879620745) (lf 1531274456545656852) (lf 141304359002337) (lf 1695939)))) (node (node (node (node (lf 1597587) (lf 123158724870216) (lf 1597587) (lf 1597587)) (lf 1053944579064422562) (lf 136903762043081) (lf 3195139)) (node (lf 14027202705) (lf 66524279119897) (lf 1843297) (lf 3244363)) (node (lf 972865490711134356) (lf 11806208974138999439392) (lf 9150666052579048063176) (lf 14227767303)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 9445818464106941382832) (lf 105565196386356))) (node (node (node (lf 73735) (lf 15436734566) (lf 73735) (lf 73735)) (lf 3288719403) (lf 6376104027) (lf 3162383)) (node (lf 46732801155093) (lf 68723570860077) (lf 1876069) (lf 3539297)) (node (lf 981886983952629915) (lf 55530505183301) (lf 68727060930605) (lf 85772107743256)) (node (lf 55528894275619) (lf 1712335) (lf 1040487) (lf 12482797626))) (node (node (node (lf 10268844169) (lf 139652204838996) (lf 10268844169) (lf 10268844169)) (lf 11215908654132681342992) (lf 105181121531399715726917660) (lf 3178785)) (node (lf 7822230218758660702340) (lf 139100906021021) (lf 130857454854310) (lf 3252619)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 1957999) (lf 136349643374616)) (node (lf 125905692565637) (lf 123709085524113) (lf 1711436585126035516) (lf 12885549120))) (node (node (node (lf 9961593105864873607174) (lf 136354743648356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1482805) (lf 1826911) (lf 3522875)) (node (lf 1253401) (lf 17114341563) (lf 132506789404901) (lf 3506557)) (node (lf 53330676293663) (lf 8560262142083443769540) (lf 62129856716849) (lf 139648446742556)) (node (lf 127554490237064) (lf 122610110881991) (lf 141304358969537) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651596) (lf 136904298930389) (lf 3326211)) (node (lf 10134659219) (lf 172627352576026) (lf 1585320401323032608) (lf 3424597)) (node (lf 1269787) (lf 1441187618644951072) (lf 16040960235) (lf 15033171975)) (node (lf 106113677861009) (lf 7315496973) (lf 2040021) (lf 12080242740))) (node (node (node (lf 1237127) (lf 16644694136) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 14967070875) (lf 3326223)) (node (lf 99516071190675) (lf 68723839311925) (lf 59930162274341) (lf 3457381)) (node (lf 85837127663781805736230924) (lf 55531042021381) (lf 130307900350637) (lf 105563317338136)) (node (lf 10773348923200854310916) (lf 1712209) (lf 2039929) (lf 13893058618))) (node (node (node (lf 7379382255801213173892) (lf 131955757547606) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12953460911) (lf 139103053766813) (lf 3457325)) (node (lf 17044108140563) (lf 139101174472877) (lf 130857387475110) (lf 3424633)) (node (lf 10805829787) (lf 44535120437257) (lf 69826572574767) (lf 98966515908636)) (node (lf 15503515811) (lf 8265082710607389065360) (lf 2089087) (lf 123158187999296))) (node (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 1387141674337476644) (lf 69825498701911) (lf 3440961)) (node (lf 31338296188937) (lf 17114341551) (lf 132506789404873) (lf 3506559)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 111225344864161882050265136) (lf 109962706092076)) (node (lf 25841543503907) (lf 122060287959238) (lf 141304224751809) (lf 15435874371))))) (node (node (node (node (node (lf 1106053) (lf 16644595832) (lf 1106053) (lf 1106053)) (lf 58827831894059) (lf 123709622509781) (lf 141303956119745)) (node (node (lf 11879456909) (lf 139654083887216) (lf 11879456909) (lf 11879456909)) (lf 12685058213) (lf 140202833862875) (lf 3375433)) (node (lf 10330428900450345598984) (lf 2089135) (lf 16175145189) (lf 12080701492)) (node (lf 106113677910173) (lf 1794253) (lf 141303419347177) (lf 125355869110316))) (node (node (node (lf 10000343173) (lf 14362001487) (lf 10000343173) (lf 10000343173)) (lf 130304812884109) (lf 136904298930377) (lf 3547567)) (node (lf 29138736029715) (lf 35738222026805) (lf 141302345375905) (lf 3244381)) (node (lf 10404368998033204142098) (lf 17248559265) (lf 68727060930667) (lf 16107233392)) (node (lf 1335331) (lf 15906480325) (lf 1876181) (lf 125356405981236))) (node (node (node (lf 9739988966106397196292) (lf 117661971955796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450033) (lf 68725718605909) (lf 3490073)) (node (lf 117108525703317) (lf 68723570810909) (lf 1603340847750348836) (lf 3285391)) (node (lf 6936696433977169445004) (lf 8412670172896167502018) (lf 132507057627309) (lf 13892780056)) (node (lf 125905692565667) (lf 101553310987325458780586000) (lf 16712016089) (lf 126456320278586))) (node (node (node (lf 95117487743109) (lf 126458870415456) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 123709890863261) (lf 3424565)) (node (lf 118207768879251) (lf 9298023808194401697964) (lf 66528037642343) (lf 3187075)) (node (lf 1302683) (lf 12101532530700077006856) (lf 140203907735727) (lf 117658213859356)) (node (lf 11208532105) (lf 186923151433748) (lf 140754603065566) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 13893173320) (lf 1204359) (lf 1204359)) (lf 129204227498147) (lf 123709622509769) (lf 9482761497348356702400)) (node (lf 14026940553) (lf 1360022) (lf 140202699612375) (lf 3490121)) (node (lf 119307280507017) (lf 35738222010417) (lf 16712081641) (lf 12886007872)) (node (lf 123708011454623) (lf 1794243) (lf 9445818464107210014896) (lf 138550008840236))) (node (node (node (lf 13221666949) (lf 15301640271) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486540) (lf 8265118743802991411352) (lf 3178765)) (node (lf 46731190542357) (lf 33539064504365) (lf 9445746397716005126304) (lf 3440993)) (node (lf 120407060603027) (lf 1614019) (lf 62129722662989) (lf 16912539772)) (node (lf 11476983971) (lf 663631) (lf 1040505) (lf 138550545711156))) (node (node (node (lf 110510650499205) (lf 131955623329876) (lf 110510650499205) (lf 110510650499205)) (lf 62126769446957) (lf 68725987057693) (lf 3440925)) (node (lf 117110136348821) (lf 103916399665309) (lf 13208364209916567142438) (lf 3482023)) (node (lf 8117414157133615890572) (lf 1630279) (lf 8855504637150434525356) (lf 125354526933016)) (node (lf 12148056197) (lf 123709085556881) (lf 208915598770236) (lf 139650460008506))) (node (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 16174817457) (lf 9298167940976811344028) (lf 3359035)) (node (lf 14429642899) (lf 1581243) (lf 62129454227529) (lf 3416479)) (node (lf 1318945) (lf 128106595147913) (lf 9372026984762365821102) (lf 131951865233436)) (node (lf 96768164659336) (lf 990910679573102740) (lf 141304359002305) (lf 14227767363)))) (node (node (node (node (lf 1597603) (lf 125357748158536) (lf 1597603) (lf 1597603)) (lf 1417261) (lf 119311441666201) (lf 3227907)) (node (lf 7674638256168252833928) (lf 66524816023577) (lf 1585320401457348688) (lf 3342667)) (node (lf 972861642219094152) (lf 1441187618913452080) (lf 1925227) (lf 14228185172)) (node (lf 106113677893777) (lf 6241755205) (lf 9445818463007429755056) (lf 12080144436))) (node (node (node (lf 188423) (lf 16107044943) (lf 188423) (lf 188423)) (lf 7449485359) (lf 6241869851) (lf 3211535)) (node (lf 46732801187861) (lf 68723570860061) (lf 59930430971973) (lf 3375461)) (node (lf 981886983952621714) (lf 55531042054213) (lf 68726792429645) (lf 94568200896536)) (node (lf 55528894341157) (lf 1695943) (lf 1040471) (lf 13087752250))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 11879702701) (lf 123709890978005) (lf 3178789)) (node (lf 7822230220957683957892) (lf 106115557138605) (lf 1071984270166769830) (lf 3342711)) (node (lf 2080595991) (lf 8486430125394151096454) (lf 69826572574827) (lf 138548666662936)) (node (lf 8412526040113556504708) (lf 132505178546321) (lf 17249050861) (lf 13893107776))) (node (node (node (lf 1302673) (lf 138553766936676) (lf 1302673) (lf 1302673)) (lf 33538930286629) (lf 53332690034775) (lf 3350935)) (node (lf 18143619751945) (lf 1581231) (lf 128108608659657) (lf 3539325)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 62129722499121) (lf 98967589650476)) (node (lf 127555161342088) (lf 122610110881943) (lf 141304358904033) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 90673421238059478307602444) (lf 123709622493337) (lf 3350935)) (node (lf 10403094675) (lf 172627285327898) (lf 123710025212113) (lf 3473749)) (node (lf 32437673631771) (lf 11806208974138999439392) (lf 15906726059) (lf 15033491552)) (node (lf 123705863905425) (lf 14027432133) (lf 2039989) (lf 13893009460))) (node (node (node (lf 1368199) (lf 16912449615) (lf 1368199) (lf 1368199)) (lf 1433771) (lf 122060556427418) (lf 3227927)) (node (lf 117108257235091) (lf 35738221912093) (lf 1603340847951945796) (lf 3506533)) (node (lf 121506572230797) (lf 117111747322053) (lf 139104127639725) (lf 10201096216)) (node (lf 11611185315) (lf 62128917192781) (lf 8121032761) (lf 116560715481146))) (node (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (lf 16174686383) (lf 123709890928845) (lf 3522861)) (node (lf 47830433718291) (lf 139101174472861) (lf 1908841) (lf 3449251)) (node (lf 10805829783) (lf 57729259970569) (lf 132507192090855) (lf 102265050841116)) (node (lf 1433767) (lf 8855446076609906966672) (lf 210015244632158) (lf 125357211287616))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 1387141674337476628) (lf 53332690001951) (lf 3522881)) (node (lf 84626873552489231146975240) (lf 17114341535) (lf 16175145191) (lf 3539327)) (node (lf 53330676293657) (lf 8560262142083443753096) (lf 13577312604388730732592) (lf 13892943916)) (node (lf 32438747504683) (lf 999917878962077846) (lf 141304224686305) (lf 15436636262))))) (node (node (node (node (node (lf 1204357) (lf 16913031292) (lf 1204357) (lf 1204357)) (lf 58827831861283) (lf 119311441764553) (lf 141303419248833)) (node (node (lf 14026940557) (lf 138555109113976) (lf 14026940557) (lf 14026940557)) (lf 12148056213) (lf 140202833862871) (lf 3408201)) (node (lf 10330428900450345582600) (lf 2089119) (lf 16712016101) (lf 12482723847)) (node (lf 123705863954589) (lf 1925325) (lf 132507057856721) (lf 126455380754476))) (node (node (node (lf 11074084997) (lf 14362992726) (lf 11074084997) (lf 11074084997)) (lf 6936768500368374268044) (lf 123709622395033) (lf 3178761)) (node (lf 46730922074131) (lf 35738222026797) (lf 9445746397716005191888) (lf 3318163)) (node (lf 87421711769747) (lf 1153027620096835744) (lf 68726792478821) (lf 16643981319)) (node (lf 2885984291) (lf 15906611405) (lf 1876149) (lf 126455917625396))) (node (node (node (lf 9740205138888510980100) (lf 123159530176596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 35737416622125) (lf 53332555767885) (lf 3522841)) (node (lf 99516071190661) (lf 68723570745373) (lf 13134568226422339960868) (lf 3408241)) (node (lf 8117288054694580748428) (lf 8412634141899923931268) (lf 139104127393965) (lf 116558433779736)) (node (lf 12148121765) (lf 101553901283135817486237712) (lf 140754200363224) (lf 131953878499386))) (node (node (node (lf 95118293082253) (lf 131956428636256) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 139103322218653) (lf 3473717)) (node (lf 10671562903) (lf 9298023808194401697948) (lf 62129454243913) (lf 3219847)) (node (lf 14966579355) (lf 114912455614661) (lf 140203773485287) (lf 123155772080156)) (node (lf 15637733541) (lf 186922681532436) (lf 141304359002361) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 136904298930391) (lf 3162371)) (node (lf 11879587985) (lf 35737953542169) (lf 140202699612319) (lf 3162443)) (node (lf 88520954912905) (lf 35738221944865) (lf 16175145161) (lf 1695751)) (node (lf 88521223381137) (lf 1925315) (lf 8892402629997261095088) (lf 139649520484396))) (node (node (node (lf 13221798021) (lf 15302516836) (lf 13221798021) (lf 13221798021)) (lf 8707709974640019669132) (lf 9150593986187708924056) (lf 3195149)) (node (lf 29138736029701) (lf 33539064504349) (lf 9445746397715736690848) (lf 3490145)) (node (lf 120409073885339) (lf 1630403) (lf 62129722662957) (lf 17046683655)) (node (lf 93469629776035) (lf 647239) (lf 991335) (lf 139650057355316))) (node (node (node (lf 10268778629) (lf 136353669906516) (lf 10268778629) (lf 10268778629)) (lf 62125695672337) (lf 68725718556749) (lf 3490077)) (node (lf 7822122132367603810436) (lf 103916399599773) (lf 131407277777095) (lf 3539313)) (node (lf 1302559) (lf 98531217821735768159698950) (lf 9298226494919463764140) (lf 126454038577176)) (node (lf 15369412773) (lf 132505178579089) (lf 208915598639164) (lf 13087801408))) (node (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 16174686353) (lf 9298154428528259072156) (lf 3440955)) (node (lf 14429708439) (lf 12953542831) (lf 66527500738633) (lf 3441021)) (node (lf 18144022470681) (lf 128107668906181) (lf 9372022478413690945710) (lf 136349911810076)) (node (lf 127555161342116) (lf 1761367) (lf 141304358969585) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741897609229) (lf 136903762043033) (lf 3252619)) (node (lf 1204243) (lf 1531963) (lf 1585320401457348640) (lf 3178833)) (node (lf 972865490711134344) (lf 1441187618913452064) (lf 7315742763) (lf 14362001415)) (node (lf 123705863938193) (lf 5167947789) (lf 2072825) (lf 13087703092))) (node (node (node (lf 581639) (lf 16107823216) (lf 581639) (lf 581639)) (lf 1450159) (lf 14967087323) (lf 3244303)) (node (lf 46732801122309) (lf 35738221977645) (lf 59930430971941) (lf 3391845)) (node (lf 1286173) (lf 55530236715013) (lf 68726792429613) (lf 98966247473176)) (node (lf 55528894275589) (lf 1827023) (lf 843863) (lf 109963645616186))) (node (node (node (lf 13490069641) (lf 125358687682646) (lf 13490069641) (lf 13490069641)) (lf 106114751783085) (lf 139103322218715) (lf 3309861)) (node (lf 7822230220957885309060) (lf 106115557138589) (lf 127558852591782) (lf 3375481)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 69826572574823) (lf 139648178307096)) (node (lf 1368103) (lf 132506252353681) (lf 141304224653533) (lf 116561118134336))) (node (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (lf 33538930286613) (lf 69825498701915) (lf 3375425)) (node (lf 31338296188949) (lf 1581215) (lf 15638257893) (lf 3359103)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 13577312605488510992464) (lf 102266124582956)) (node (lf 127555161325704) (lf 119311441649815) (lf 141304358904001) (lf 15033983072)))) (node (node (node (node (lf 2483134469) (lf 139651399532616) (lf 2483134469) (lf 2483134469)) (lf 130303739125925) (lf 136903762026697) (lf 3416479)) (node (lf 10403111059) (lf 12550758555) (lf 141302345490641) (lf 3490133)) (node (lf 32437539397651) (lf 12953559217) (lf 16040943787) (lf 15301640199)) (node (lf 123708011454617) (lf 14832771277) (lf 2072805) (lf 116560312827956))) (node (node (node (lf 1630343) (lf 16913129596) (lf 1630343) (lf 1630343)) (lf 1433767) (lf 1810525) (lf 3277079)) (node (lf 99516339626131) (lf 68723839311917) (lf 1603340847951945764) (lf 3539301)) (node (lf 88521223348365) (lf 112713432342661) (lf 132507057823917) (lf 13087473688)) (node (lf 12148056227) (lf 62128917192777) (lf 206716307046456) (lf 117660227125306))) (node (node (node (lf 9887797112474236461060) (lf 138552827412566) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12953460909) (lf 139103322218709) (lf 3178801)) (node (lf 47830836387863) (lf 103915996946589) (lf 62129454243941) (lf 3473785)) (node (lf 1319071) (lf 12101532530700077023300) (lf 140203907735787) (lf 105563585773596)) (node (lf 15503581351) (lf 1744981) (lf 17249067247) (lf 126456722931776))) (node (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 1387139475112755220) (lf 69825498701855) (lf 3547567)) (node (lf 10330320810210796666888) (lf 1532079) (lf 136904835915977) (lf 10200743943)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 141303419363565) (lf 116559775957036)) (node (lf 32438613270563) (lf 122060287959190) (lf 141304224555201) (lf 16107044931))))) (node (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 136903762043093) (lf 9482770506747171700960)) (node (node (lf 10805715081) (lf 139654620758136) (lf 10805715081) (lf 10805715081)) (lf 103366241058964) (lf 123710025162911) (lf 3424585)) (node (lf 119307280507029) (lf 1144019870952046750) (lf 15638241481) (lf 12483354682)) (node (lf 106113677910169) (lf 1794255) (lf 141303419347153) (lf 131952938975276))) (node (node (node (lf 13221568645) (lf 15033172047) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488486564) (lf 136904298930329) (lf 3211529)) (node (lf 46732801122323) (lf 35738222026781) (lf 8302034753247350751392) (lf 3342687)) (node (lf 120407194837147) (lf 565315) (lf 68726792478765) (lf 16644104312)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 1745077) (lf 131953475846196))) (node (node (node (lf 84122371432581) (lf 125358553464916) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 68725987057749) (lf 3326235)) (node (lf 117108257235077) (lf 106115557187741) (lf 1062977070777794724) (lf 3441009)) (node (lf 8117414157133615939732) (lf 8412670170696942895236) (lf 9298240007368016167116) (lf 117657945423896)) (node (lf 11611185285) (lf 101553901350691461298487312) (lf 2072701) (lf 136351925076026))) (node (node (node (lf 112710479126669) (lf 136354475212896) (lf 112710479126669) (lf 112710479126669)) (lf 132503030833297) (lf 139103053652125) (lf 3506485)) (node (lf 14429659287) (lf 9298023808194401632412) (lf 66527500755017) (lf 3375485)) (node (lf 1302679) (lf 128107668906183) (lf 140203773452463) (lf 125354795368476)) (node (lf 11879637129) (lf 1531274456545656852) (lf 141304359002353) (lf 1695811)))) (node (node (node (node (lf 1335443) (lf 117661166649416) (lf 1335443) (lf 1335443)) (lf 1053944579064430763) (lf 123709622509721) (lf 3187075)) (node (lf 14027071633) (lf 66524816023605) (lf 9371954918371161129118) (lf 3195211)) (node (lf 720660063086346376) (lf 35737953509409) (lf 16712016073) (lf 1695879)) (node (lf 106113677893785) (lf 1925339) (lf 9445818464107209818288) (lf 102266661453876))) (node (node (node (lf 7231862348606289805445) (lf 15435874383) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 1794139) (lf 3244301)) (node (lf 46730922074117) (lf 68723570860085) (lf 9445746396616225063072) (lf 3514795)) (node (lf 981871590655615122) (lf 1613893) (lf 68727060930637) (lf 17046757502)) (node (lf 1351717) (lf 778319) (lf 991319) (lf 105565599039546))) (node (node (node (lf 13490004101) (lf 138552693194836) (lf 13490004101) (lf 13490004101)) (lf 62126769446929) (lf 68725718556701) (lf 3522845)) (node (lf 7822230220957885309074) (lf 139100906021037) (lf 130857454854342) (lf 3228023)) (node (lf 2214846491) (lf 127008023060679) (lf 9298240007367613317292) (lf 131951596797976)) (node (lf 15369281669) (lf 132506252353737) (lf 1711436585126035516) (lf 109964048269376))) (node (node (node (lf 112711552966797) (lf 131956697071716) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320592) (lf 9298167940976408625308) (lf 3473723)) (node (lf 7895918115861830975622) (lf 12953542815) (lf 66528037642313) (lf 3473789)) (node (lf 35736342749209) (lf 119311039013001) (lf 1974385) (lf 138548935098396)) (node (lf 1044931881714614408) (lf 1540282755446259734) (lf 141304358969569) (lf 14362001475)))) (node (node (node (node (lf 1089541) (lf 131954818023496) (lf 1089541) (lf 1089541)) (lf 90673421238059478307651620) (lf 123709622493385) (lf 3293443)) (node (lf 1812111379) (lf 172627352576042) (lf 1585320401457250336) (lf 3391829)) (node (lf 972865490711117960) (lf 1441187618913386528) (lf 1630363545496281130) (lf 14362402902)) (node (lf 123708011454621) (lf 7315628109) (lf 2040037) (lf 109963242962996))) (node (node (node (lf 1122439) (lf 16643981391) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 14832853147) (lf 3260687)) (node (lf 86321931657363) (lf 35738221977629) (lf 57731139018789) (lf 3424613)) (node (lf 85837127663781805736280084) (lf 55531042086981) (lf 132507057873069) (lf 102264782405656)) (node (lf 10773132750418740527108) (lf 1958095) (lf 1684415537923014742) (lf 12482895930))) (node (node (node (lf 13490135177) (lf 126458199326806) (lf 13490135177) (lf 13490135177)) (lf 132503030849709) (lf 123709890977949) (lf 3440941)) (node (lf 1237015) (lf 106115557073053) (lf 1071984270166769830) (lf 3408249)) (node (lf 6375596055) (lf 1646665) (lf 62129856897071) (lf 94568469331996)) (node (lf 1368227) (lf 8855446076609906966728) (lf 1153060608667254972) (lf 117660629778496))) (node (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638464533) (lf 53332690034719) (lf 3408193)) (node (lf 31337759285257) (lf 2089153) (lf 136905372803303) (lf 3383707)) (node (lf 53330676293661) (lf 8560262138234951729288) (lf 13577312605488510992432) (lf 105564659515436)) (node (lf 1400875) (lf 122609976533143) (lf 141304224751857) (lf 15301640259)))) (node (node (node (node (lf 4630618117) (lf 14227767375) (lf 4630618117) (lf 4630618117)) (lf 130304812884139) (lf 119311307448473) (lf 3449251)) (node (lf 84672462880915) (lf 103366643761306) (lf 141302345474265) (lf 3539285)) (node (lf 50031738724379) (lf 17248559293) (lf 1941613) (lf 15435874311)) (node (lf 123708011454609) (lf 15906513101) (lf 2072789) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 17046683727) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 53332555817045) (lf 3408153)) (node (lf 86321931657349) (lf 68723839311901) (lf 13134568226422339960868) (lf 3359079)) (node (lf 121506572181645) (lf 117111478853765) (lf 139104396091597) (lf 109961363914776)) (node (lf 15369281699) (lf 62127843385361) (lf 17249018089) (lf 123157785346106))) (node (node (node (lf 9887797121270329483268) (lf 139652339056726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879686289) (lf 123709890928797) (lf 3375413)) (node (lf 10256777031044682629126) (lf 139100905971869) (lf 66527500755045) (lf 3506553)) (node (lf 14966595743) (lf 12101532526851584983048) (lf 140203907735783) (lf 109961632350236)) (node (lf 1892519) (lf 51132995510293) (lf 17249067231) (lf 131954281152576))) (node (node (node (lf 9731940489) (lf 136355548954736) (lf 9731940489) (lf 9731940489)) (lf 1387141674136010772) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 10330428900450345598996) (lf 1532063) (lf 16712016103) (lf 10201653272)) (node (lf 87045020344130017658339344) (lf 1695949) (lf 132507192107217) (lf 117659287601196)) (node (lf 58827831877675) (lf 118761685827734) (lf 141303956250849) (lf 16107724912))))))
set_option maxRecDepth 524288 in
private def p2383842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x286e3e780b114321ce2314c6d10c512866214850f00ae0dea50bc4470dd2172250ac5af0fc1284e1f08a118d3a1abc37885c8941f157c26749fd851a27f2494c9290dd1283620683fc94170ccc0d04a098b2a2222503c27b140b237c1f14a038b8a16543044a018a1617dc2e249ff88961732349c2b90fc90df6349837c8cc3166c3d640fb8cc203ea4fec0b113f91ad637586b493fb0414330827a93f7167c42849f988be105c1f5499b89d214a44cd85bc93ef05740ed828a93eb111c4ef89f392f217324f8c2af0b9927be15485ca93db167c44446458a3e14d43224925877a16f449286d893d71aac24c49e985aa0a1a4f3c291016204124f2c33307ca278e49e84ba93c310a4287805706ed277e22383e293bb142421185c493b70abc13d4281851a0a024ecc3330975275e47a857a93ab075c480425584c6095403b49d38d7212ea4a5c5c90d73252c35c49d18a52172a320c6db0c811916117878c8c47188c32249cf84960a4c45849cd851a1f92319c63300e1272e457827e878b0f144e4c0710d2a1b8c31848b1916216f24e3c3bd0931271626089c3927a0f924e0c0eb05151a46348837c924305cc18a48e3924226d234bc8e30d2d26fe07383fe937b0ccc27584c4937705ec07f4161813a05824dbc0b3136d26e619983e4936f11244dac33307d126ce0bd8314936316b443e49af835e09f24d6c0b107c926ae4a18990934b26942de49a980de08ba11cc239035608420b0c1610265190e2de80ff0dbe187e3578642859f198c30f86ed0b9d08b6167820d0459236e0c488da934f039c14544f3869e13cc26a49a5913e09ea468c2d7064a0bec46849a389ea07b235ac6b5097923f60bd88fd0b95268605882808d431bdc350499f858209e24cec3a50a360e424cdc8a10b9507460468076838707440e18014932f05ac18a48e1852e172c470866a8ebf096c03b44e389c6265c3b544e38b7a136c27184ef0ed21d7c2d78763069e23aa4cbc5bd132e1d7c26d85ab0b5a16bc3b887690ec6157c4ccc34f03be135a4cbc5bd09b6139c3b485ab0ee2157c4cac1df09a1264e19783e48d1b0f4c03b460f8c1e1a341be4991854609e24c7c24f078215ea4c6c3550a020d424c5c2af04fe232c2e549898db61bb20b2c1650872123a03dc35f00f60d724c3c0b104f526162d88878930716f427685ab10e92606032897492ff1304457827892fb158c12d85908343111c0d04237847e08dc0f9497b8b9a22f418b41a1834209fa4bcc6ed0c431b6c34c41a18cce188434e83e682b7056c0d0497784ba0bba4bac2fd12e70bfc03b49718aaa15d24b7c129013d1a3e347837c8c9b1884326496d854a1f224b5c8e704fd25a60dd81ac85df06ec0f542ed85da0bba4b3c5a11109259617e807692af143c4ab4963856a0a8c3ba496185f20bec03b41a783e6069c0fa495f888e12624aec8df07c9256e15c875292b30ad415c878a92af10a42e24955837e07c24a9c1c512a309840fa494f83be07c24a6c34f07fd22c6458831a8c9714d42e544a38d321b6c32541a18946068249ac21b126a172a4a5c6cb0ddd25260eb828a928f00544a2c32b065a0dda4a1c8af09812506192893f85ee181a177c2ef00ed24f635c86cb0d3524ee11a815d82ba01da49cc25903b607ca49bc3b107660de2327c6230c9d24d637786598d961962499c25900ed24c6262892f8d8a24b637586b4925707d40f981a703a5187635a861d0d8a15ea494c61d0d521262493c37906ee0e6c1a449258932187c3554923869e1352490c49911ef23dc34b491f84ba07140f5491d923a097413087de923b1ddc13587869237227433b441f883e02ec089491991561b5a3f6c7ed002923fe47f8796922f10a420f884c922b1c4c41080768caf086c261865712271b6c35b49118f661c1c00a490f8bd21f62486c425033a0452485c61f0d320fa2484c5a10b4e213a483c7910f5617e43d44905908a21442f7884c920701c41be86330dca1a3a480c28b02ce03ba47fc1cd102523f645e831a8d5b1abc35648fb892a23e637488f78dd61aa247ac8bb0d8923ce2248177092923c608c82988deb1bdc37a48ef8db61b62476c4f509a123ae0ef84d491d3118c22b839091cf188c33448e58202198633088e38dd618fa470c6f70dcd12de2e686ed0c3e198c34c8279096e0f8246fc8c50ccd237622785cc91b7066c03b48d9889e0f8a46bc071008a18c437186248d03019411746398d02186e038861b0c712356225849491a70b040d9827891a3064c03b418b8316067c03b48cf84da01440f948cd8b6a203a465c8a50dd923262e788c78de20f8c462c6210d3906a6117822b03520842461c17b117d230645e8314917f0c542e688bd8cee22ee37586e891730f5425546bf8dee1afa45bc1cd0a0609b40fa88b58116164a459c31511631b6436d86788c2b000403886110dca18ca02fc139026e017c08e862f0c27000430a8612915f1994456c6cb0d7119ee311867a91571bac34b48a980020df430986d10d21229e1c7846c914b187c33148a387aa09b42c846198002186c30c48a18dd21bac36b489f8dae22763758660913709842c54899832a061403b489789f622560ef81f29127166c3d348918f6a1f043dd888f86660f821c6c38d00292236446886d09c621ba446c4e909be21da445c24b0625) (q (ReplayFast.packedGroup 6 0x11ae12f8076870f090403b429d859a052414e8224827728ac09d818f0eed065e1348a58831f0bdc53b413b8276065c12e818f05d60bdc21e85ab0eaa1f2c14884e2831f09c41ee85c7031e11b41c3846b14b111b60058039000600dc069810e88d70bac10682f70b8e0f740c78387114e11ac21e82710d86128423685ab0de619f433488830ee2207405984ef147a09fa250c05105e60bdc30283d5112e0c94525856d0446163a1c0c8c70b99065e09d875d01660b0c5128a4082770e0409d825d032d127e07383fa832f0b5c0cb843d0a720a4419284a1093e1bac15789f10dce1bdc3358299052e04640fb88a100ca04fc44a8117022200dc0738a590b5e2092450c14304560894050851f035e262a375c2eb0f721c1c39b8a6f14b114e616b8197087a14e415789f10dce1bcc37b867d0cd619a414c89db02320284058814300ca1bac44ac7430dfe2962375c2f7064a127c08b803714b21ba62d588408a730bac17b85ab0f9504ee09d839d84be1c2c3e98a4d14b904ee09d829114810b3e4f886e90dd61b5c157899b0b7a16b42d787db09de1f743eb8a330f9d05064c4866282770e043e987cd11d210f41ce87df02760a8416681410f5e27c437386f30dee19f43358669052e09e40fb81af045214e44cd87da82771f4c3e6870b08ae10f409d851f133a16ac3f28301149a1ebc03282af044a06bc16743d7914217221cec7d30f9a23a421e853702760a8416681410b9a1ebc37386f30dee19f43358669052e09e40fb81af045104ee3e987cd087a04ec3d782af13e21b9c37986f70cfa19ac334829704f207dc0d7822687030f5c12e88950ade0f5c16b85b907ba171c1c08291073a1bfc0c78940873b0e041ce83d687030f5c1c085ab05ee1cba44ac3d704ba22541eb839d006e1c8c44b85ad0e410e762e383dd05220bac16b8a550b720bdc1798a59032601941928607073a296c2e383dd14aa29640c98a4a873b0e742c38469071e06a244ac3d7087a0bac44a825d0701225601d803d0e0e1c8c15789f10b5611bc2d6872f147a1c8426d855f09ad0e061c083d6886f0bdc435438185d60b5c2e383dd14aa0e0421e82f714b2064c03285ab0f960abc50e846f014206bc0a1822f044a10dc4ce453d8162281413e43d78b8e0f7452a843d0e1614f434c87af13e21ba437586a914920a4439c85ad0fba077c1eb825304be01dc072828a87af16e42e3856f0c161f643858a5d14aa293c21e8303149a01940c68a4b07720e74249846907ae11c41c785e30ad2140444a4a49887a27c437486eb0dae0abc1ee85c7143a16f42d785ad0162136c27787d70fba1ce453087ce8d330c0452e453d94ba1f7c38585c707ba2954515843d06021ebc25b82910e7224745278897149112de4f886ed0db61a6437486eb0dae0abc23785bd035e136c25b83e10fb60cbc29e84c695030144087420d85860abc3ad413b91d2083411582cd027529fe2fa855f0b1529f62a8857494f70b0c486c0b314391ece1da83b10959138e4f886e90de61bac33e86d70cd2138c05989da88db10f44f887b3058617321c3c37f070e11b2361c425031e0f44029809300ca018c48681170132034a31bc6c30c6d26264c489f094ab0dfc1c38468833b29540ce434986560d2253cca5506920dea53bc5ab0f191ece3d988e90eb529d627c855f0b2129ce2ae85370b1d29c61a783f8827704ec14f40e381c60ff2537c065149529b60e484c694d70edc1d984d694d3015452c419d8b22164c1d285190721063e0c7819d08d5299e01480d2948716ac4414a2b948628ac4d885af0b561d54532ca3110bd298e0b3807694c3104c1a783a108d210d41fc49b18b5626c252fc057022929762d587e494b716ac3aa43a187420e741b84a5985ea0bcc03b42cf859e09e252bc48507f12956195832d06e1294e17b8738926709a44994a51881e121407383fc949f0144526c3031489292e0288092914f0e144534a498b5a1f72523c26d04b6291618280768d6f0edc1d885908b771bb436d86b70b7612f2521ca2b05ee290639c8a3f8b5e1f5c2d680e7145e1f7250bc4e909791b6650b86d8947b1bb436d86990dd21bac36b85bd04ee0f8a51dc5350a6221ba1c0c381071611a251cc6ed146f1b6c34c83e0946b0e3c23441dd83ba159c268446f943609e2235c46f070611aa519c1df09e528c60738a2f83be0a2a516c039007a1002515c2c101622896148827b087a02c45024a1d84f6286e3318a179312173250ac1bb03b208240d647d183ba1584268470984da197602a81f28ca30abc13f42518abe13e4268417f80ca06340a5407d8fb21f7c512807d02fe2852119c6e30c1a00020bfc5990faa111c1de83b90a5228442cc87d50b361e4422389df07c20cbc50d407d942a16642cd87d50f221f6422387df144a14a42e387d10e1228743048a2b142e1bac35486c5092612642ba857b08f608cc03e80710c621b8c328865d02fe277c34e86af0de21744160825082ff02c4059817e9457171c25883dd04e216a450e85bf09ba1f74514c1df0bba1342510c8cb04fd28762e384b107ba09c42d484470a52288427587cf12ae287439c4a21888e14a450b86eb0d521b1424985750aa22882513c1df00ae07ca512c7db0b2e2852511c6d90db61b1a510c47108f2178c3f24a1f888e28760588a1113bd) (ReplayFast.packedGroup 6 0x2a6e1258531062e22f42e54a999236261a54bc7af0b36292a335c40707f10086056866b020a18fc44e88ab04fa00844d6466b8032006c335475f84da1d7a54ac0ab02e60a3415b80ff115e18fa52bc40d14ad22be44e89868cd7257413e44af898222bc4d0445b879e0dea1e4c45b079212ba244c4a9095e122433540db81ba036c30a4a938b9623d42bb4a918d1215ea547c8ad0dde172a546c5cb11ea15d2545c8cb04f1191e055844f1216297228ac3e50d2e04021bec5ff079e108c2574123852e0a6428a81230c8e0df2544c443147217322c3c5ef081a161a536c2d314d92a1e22385c90dda18841f185b301621eb2542c75905ae1dca541c0eb129929f6223890b0b9118d631a869a91f3297447c8a7c82db046c0b6813694fb0ef40ba895e8fff0d3c26784d50ffe08fc1c7856a94f7111c1de85c906c61a1c3764a77922612ea461c4471185242e48586ec8d0320441a7885284c7098c3404a6f8f8213cc3da4a6d864a098c4b0415182a2055c24a414f829e0c52530c0c9017a1a9252ec2b311b9053e0a7829894b715742f14a41890a290252ac119028d293e0f084d094970aa4157879094931d9405e80c90da12776226852f0b91054e0a9829a914322844ee89029483102c2544a3d82e6273a4c6c68114b119f649d898d0a5619f2119c821046528ce1e484aa945705ec4584a25817a03244884031806600c408145eb8bd617f4435490f921e1f921c9c3e307260f924eec32707c926ae0b78314933b167443a499182de055c07f443188620f8a4c6c93b098a0cdc33e49898a3e29f24a2c2d904a9026e04d80d09277148425e4927887e0f8a492c5b310b5243648d827884670024119421b8436085c02e81ff0c1e18aa12ac32505ea0952474c3f505151e563e9879491af246c18948a1806600c408047ff8ffe0ffa44ac8ad097920260b081488f9b1e6c3e640ef8516059c04c80ee900b05ec0b98764900722ac1f447ff81da123c1fc47fb815611241f147f5899e135411f856a8fe30ee4255470f80121c3a3f6c4fd09a11fa62a085d68e130024384447588ea11f448147d18bf217943f247cd8026004400486ae8f2b004c00880090d811cf606480bd0d911c8e29689bc8e370eec48147138296052405e81328e1f004c00889108467004c11947098026004436446398b2a166c3d543ad875a18e401a46f7849615ea372c6e50eae0a943ad46e5854e0aec3ba46e38aca133a36dc2cd00ca0892353c2470a46240a329c2cd0d01186e30d86a68a670124049423380221a920dcc2330c26194c348853303711b4e14789aa802b1c8c00a46d18e361b4a367c72b0da11b2e37f86ce8d931c9c36546c18e161b22357c7030d811a9638987ec8d1f1c5c35746738e421a92334c72f0d1d15f61d98668865b00f41964391848215f21aac3b306a90d461d98350853b0ecc14e43298e1e19ca01ac3ad065200d2009c013072100260048390802300441c840158ffe0052369c7f500291b4640280148d9f1cf400a46cb90060052364c7cd00291b063ca80148d5f1fc400a46a58ff60052347c809002919ce3f48014865b0cb400a432b86560052323c6730c8d000635280008b6f1b442db463b8da218ea33fc6d10cfd19f6372868e8c231b94308462d8dca18b2038c6e300e1196e33e865a8d0f1b6c343468b8d5e1a2a344c6cb0d9118d636586888a2f1bdc28b45b78d9e16da318c6d30b6d145e360851680e318c403846178c6a01c2000c617000115f62ee85190afa15aa0cec6b703391bae27789248dd3251449346c38062235a34ec50d0e111a6627a8a6c845b14ec116467189be12f2334c32d131911fe147899082b7023c0ad434d875e11fa022c0310089010e0188042806b00d41a643c387560f0a1e3c3ab078d037e01980de8c6f13ec3e8456d8bfe277202cc03700b10f661d883d887b70ec41ed40ef807203ba2b4c3b70ad1123e1da848e86870cac1a1434586560d121a3c32b068d15ae1db856a86ab0cb41aa4351865a0d421a9c3b70ad90a76196835282cb0ed40b2413b853a04ec33486368cd70f4403b4637841a070c22780b30701161e24284a8838716ac17b877082ff18dc038413b853a070c0bf829d02760f74138866905ae0bcc17a858714b119a6175829c8cc713d426746118c2200022c3c0650292052c04d813301a20e3c00381c70b0d18360588447055e281a2c3c21104490e2e02481ea82ff0a740bf81c385ee1ba20bfc29d05ae04ec2e3832505d60bcc17a8a5900ca05fc0a480b7017e04cc1c1838f071606a400a85870c0a151c0e18225035601444bb4587853a0b5c52c806505e60bac09d814905ea05fc05b8133071e06a417b83250b72171c30385871495163e33e8670873b1bdc33542cf811a24ea14ec39d147e1ce42c7875d053a0a4438587d30d321ebc16787d90b56065452687e4853b28fc39c858f053a1d722c7c291016214e6161844f14390a7651f8739052202c438587d302760f74138829d0f5e0abc4ed89a50cbe198c33385ab0dee1b6c35787e50cd61bb434e8a4d052e172c4d6806503ee147c259822903921f6a14ec2fd05fe0b3403b8065053a052c0a480290252034225bc001037218343718652859f111c25b82cf0fbd138e2d787d68943113c4864267889e29ea12bc26704ae01da236c20b0359))) (q (ReplayFast.packedGroup 6 0x23ac268828b007a09040b3807701f606bc04e80e101ce01441a881f308520b3c533811681f707b404481f0813b13fc0ef859b0b2e23ac268824114d600f4145816700ee0e442e28a290b321654115828105d6027412f8a1503da07cc0128055065a03ac1a8409d81ae0ba404e856b0bfe160434e81f3007e03ec39887650ec21d643ae87570ede0a3415a88c281f703ec3d087730f461e7439a87970f5614d419980ab14f903ee5888b1701f62c3c3a2873f0e96282c3a940fb8e921f640b980fa813b0e3c28e829f013a04ba1c8c03d05160fd4583890103e207cc002800f04be074a115c29503be13fc268824114d623ac01e828b02ce01dc2cb859b0b3216542dc8a2907222b4418486030c020c7c190856b03e6147402a807f04562c6458a8b1b0f3a241c39a879711f21e9a58dc2ad162e09fc33388a5118a1bb44ff884f10e626dc40d4b198e621d843ac876b0eae1dbc058853113152c5e05980a90e892c563a4878110d221843d08865015214b44c54b13889623ea587cb1102ea02a407e863f0c8222ec33c8b0e96230b0c15b87e2961f05d458689ff0fc52c3614683149617077c27f84d09613073c0df832d09a92c1e1b4835083a3227413c415982b2074226bc501069e135a4cfc23b047a06b2292c5250b95227e0d985bd113e267a582c0e105152c0e070841e9603039c20483fe938b0ccc4e24aff913a09ea57ec0e502292bee2af84d095f30a043e385af14621ef257bc4fb141d14de0d88612832708bc11285370421060e0c9818295eb09ac0f6455b8ab61342537c2810f8e16b42d785ab0f861ef43e58a6f0f8a157c26d899494df077c14087c709de13a45374183830601da579c40507f12bc61e785908d1b29d4575868c89e313c45074aef850216f43e34aed890a17cc2f14aeb8abe05a42f14127824e10ea494c9290ba12ba612181f28a4f149c2e54ae782f60c6a562c4470b992b061348960957f009402c4abb888e2872353c8ab13bd14be127852f0d4d2a8630185c4953f0be40c54a2182f6111c24a4a1f814a02bc30849e3835e07b24ebc52f0ba10e5e2e685cb072e1104348489182d20ff2239c47b08e6240a140c2810b361e3a140c15f157d03ee14680fb05011c1e3198611014609ea0afc15f158908364eb85d082bf057c3e28ac10b2a1f24294820d0f6a10a42118737143e1efa106c5950f92057c3e28ac10e0e103410687be8e0f0d5c38387bd06a22aec132c4ff11d5083619984eb06ae14a425883dd088e278c448415f95821c1c0af8737085210543de83510b6a1f0c27b88ea82bf083454f85950f9209943d7828d143a057c5624a1d816228720afc28d0a1602c40af87b506662a841f24265841a16543e485970f8209943ba85350366172c0588a2084cb165c3e0820d0a1602c45608a9f0b2a1f243dc870704ca296417b87cb15ce095416b875b089e0e02573c5950f92067c04787bf0b2616cc28f87bd14fa104419987b4841b2a7c2ca87c90f721c1c1508ac3041a0b043d7877504aa2b7e0c98a5882bf16543e4844702be1efa560ca9f0b8a142c56087c50b2a1f2454f85970f8214a456185c509b6143c57287b495831ebc56082f70f952b0654f85c509fe2b02566c50b0b892b062d887c2957716d43e14a9f8b2a1f242cc87bb15761ebc30187bf088e165c3e086010f8a14a456f86ed0c42166c3c785c107c22a7c4484abb8b2a1f2456185990f762b043e285ff0f7e111c2f685cd0dda18842cb87c10b361e3c2e08abb0f6a2a7c1f04abb8f7e111c2e686ed0c421c1c1ab8acd136a02c439b80e7157626fa560c5950f922b0c2cb87c10b321eec2948ac10f6a13ac572cacb0dda172a565c33314ed2b062ca87c90b2e1f04294856f061216fc2e08acb09222b0450186ed122616543e485970f8214a42cd878f0b321eec2df85c114521f0c26e84bb153f0cbc37686210b2a1f2422383e301621cdc02b8a1907722a7a565c5950f92165c3e08ac30612166c3c785990f7616fc3df85ef0f962b941468aca95cb1f2c1848ae315972b2c39b4ae38a52172c570c6f311ce261a56fc5950b921f22291c5230b952b7635385ca95b702c44ef48fb91f6173256cc023005207c256bc027005a07c256ac1c700d608bc112851b042123560ba88d495a713fc26b4ad18bba09041834acf8cee22ec2e846358c6a0d8a53dc529066613ac53e80f714f5238e47186a8959b1ef42d987ca959716c43e181df09a20a2c12080e5060d2b2627f829c958f177c1fe4ac58b2e1f0235cc6b90ba12b0e2cd8aa4958316642cd87bb154a111c2e8436b86d6066408a4abd857a0c4a1bec55f09b1057e21e8423079e0df4252815f157a1d6c2278abf8b321eea55ec7b90e0e226455e875f0b212af62b085630f8616c43e54abb8516077c14e4ab986661f0248dc91b13652ade1aa841105392ad61de849695670fd426a48f791ee0f821d6c47908ea0eb4198835c8e3700fc1b043c187821c6a558c3331359246e48d827a955f14b42bb48e391560f8a06ac0ab02ea112447140cf819e001406a4aad94b22aae0c9826906492aa625d8aa7927a0f8251ec17307c61a5c07f46e58dca28f2552c2b905521e3a551c115022606340694aa191be09ea54fc4470dda1bc431086ad13be1264050816b022d27f60bd89fc953b02ac22788c714b9) (q (ReplayFast.packedGroup 6 0xc2e3ea824b0ef909d63ed824b0f0501f62cc87fb04ea01f40d7824306160a345b387d116d62c7c3ea80b116761f942f787d9088e050418082809677171c2b785990a1e2a1c2ec86090846165c2d887dd03be127426881f305162404120805516752dae185824316ce1f445b785b10486180c2878a8716e62dc44148b6b10c52dce2cc850f150e20845b5884896e306bc058844716b205060a0865096df180c2f885990a1e2a1c428884110d62dbc5b5887c96df111c0d7859710ea2db6294894b16911f461468b6d0fa21f8c2f8888896db2cd42878a870bf220f42d8887b16d7077c534ca6903e52d9e185828d16ce2da659c87e50bda1f7a5b3c30b051a2d9c2d88b4496cf09941a78b658b662cc25b1c7db0c0221ba5a2c8770c021f72598c7d70c022162185c5990f3a2d143d3856d0bee17b430087a10f561eb43c8844706160c3c2d988fb165e11c420883f9069e2cc25a2c6390b321e740d7850f168a1eb42f785f10f421e44223830b04961dcc0e487a30a5217443768913169228a43d24b458b32171c2b7850f0bb22d1418486090846165c2d887a5093a2d862d9879e968b17642b7850f0f22180c2d9879f08221ffc59849df8dda18844ef40158d82180400a4a87806e00ec0f947fb8a1e171420882750b361fec14082eb150e2cba55bc5b50fb92a1e2d9830113991fee28785c5083a166c5a28411084609d412187fb06120c2c187828d163e2cbc381879d0f4216cc22389cd0b9a1bb437886210d5a0f8424c8a4d065e0ee402a81f306ea2a160ef8ab68ff72d1428785c5083a166c3fd8411084609d403e81af1436210c3ea82f70b66214250dc597026a286c3d187030f3e1e6c3d0879105ee2ab45428535150d286e05882af0ca22d842238a1a96c3214c3ec82f70b6621aa3fdcb450a1e1714211841d04ea01f40d7859b013a1fec42287a10eca0a34058844f0fb20f8c175869f0502239c32847fb8b8a104420e87fa96bf2c545aec28d0fa91fee3fd8b5b908616d442447fb8ff61da42da87628ff7166c3fd86210dda2b1415f82c305661e445acc2eb05012d5e055844f0a6a0b144644b45968a2d5628785c5082216545a6c8890b6621725a2c27511a30bdc59a4275967a01f45a287550b321d145a688bb04ea1ce418588d10bda17bc3a787490496111c39985d103922d4e294874a91a309d439c830b169a22ec2cc87450e861bfc121850f0b8a166c21185970e6a1d243a5844713e21744140851f0a521d3c2c983d312e909d65a688bb11562d143aa85990e8a090c28785f10b8a166c2cb84230e6a1d2c3a4844713be02cc13a873105f217c43a186ff11a21ccc29a85ce969b2d143aa85990e8a1d0c37f82430a1e1aa45a6874f0ada17b43a485c5088e10443a38b530e720be43468b5096a717b42e284110e8e15b43a48243061e12641dc8a7516a316d43a64b4d968a1d543a186ff0486143c5a6874d03be07cc02a8a4c969b01f45a287550b321d140d7850f169a1ce42f885c50b36165c21187350e961d242948b49169f111c35d8913118a1bb44ef82750ba12d360d7830b04961ccc0e4874b169714a45478b498a522d1e26e84bc968b1d0c37f82430a1e16c43a681df051607cc268816700aa0e1a5a1c5db0b6215444cc874c968311c41fc834f167f16c43a64b078b8a1044471c5b30e8d0dbe471849480fb090c2878a0b03da01f458385c508221d1c522836e967b16543a94a458e862912590c59b0e692c3e1b78746960f01f4287824303da077c3a68b0f0e7217c45834b0f80fa166c39a850f048607b45058b0e912716643a2436f8b661d5203ec50f048607d40f68a0b00fa166c44985c506de2c8459e86b716592cf641a8b2c96432c840ef823f166f1f7c58cc28d0f4d224e2cb859b0b32013c01d850f0b822cdc58c8b3503ae076c11e807701d2058c17f809f050202845258893051a121c3ef89f50ada1f62449c59b11262c542b689f50f4127364e687ac967703a403b4b398be218044414b378076180441a8a5896571f643008864890f1f54300884a80fb143c12181f503da282c03e8b2b090e2cd62ca863916670a343f144878bb215bc2e385b3090d2cc62d887a4890f166401d850f1662108c2cb8b190b36076c03b8b2f01da121c5064b2f965e1f5a598c50f1406166c208812f165f0a343cf4b2b965601f2596c03b14b12cae2878243165307b4592ca0b16492c9e3ce87a10f3e1e8c2948a86964b00ec0ef8a590b6220c203ec56f0a1e090c0f6803b141601f4592884114b219863f2828d0cc12c96287824303da282c2f8859b16412c8e16e82869643291458fc79b051a1f4a522c1db0076291211ec6af051a1b0203ec03b0a1e17142cd8423082201f411e8a45163b0edc1da85e280fb165442087ad10be22241468a5900f908fe2c98591047e2c6e28c835296330dfc1d883b30eae0dc258ac5990b361e72587c03b051a1d0c0ed81df00ee1d341828b078b621d52533c50f00ae07d2505c50f0c2b01540fa43c1878215c428b417d82fa0a5c0d282310c2901b605f806d0289241e268836709b1080e34882030c2d23e60f0828a8eaf009c1a4449d869e25344cc83f909aa1fd401c83b7047e121c24e838500ee0de41b8804b06910ba650d827e84570f441bd412f8fae01f43f1409d89fe077c53585990b36) (ReplayFast.packedGroup 6 0x1d242c3873915822a7c19245878b360c0c39a85950ea60ae410687490b2e1d2c294804f0e7e16643a283330e861bfc3858731113223d421e85870e8e0d441328b5091eb0ae429483330ba21bb4310891307d209de13b89bc8e17113c58b890b0ba108362ca87530652165c3a58529009e1cfc27585990e8a0ccc2cd8735077a1c2c39c82b904191c2e22387430dfe2b04192816b0e151ae635c89d88653166c1944369889605dc494420d877a0832194c04f06521cfc2f787490bda1d3c1de85f10e7217943a98735057216643a2836909b614145a9820c86d328a42f783290e9217943a985990e8a013c39f85f10e721cd415c85ed0e9e0ef43a684e506d20832187c8bb0b990836223820d0ba20c3c37886ad12bd0d061a0802e91932ccc3d5423d8016000c006823c912300e401d828a8ca70ef432943298b360ca2385c8f712bd194e0ba844b125109be0f680fb04dd0ca62f785ed0be21764027807d0b32165c59a8a0b11c60ba453d8b1916d10ba63e7828d0f2d079e0f6802503e504be12f8049038e07d203ec7a1051a1f62027c595009e079c2cd850f00fa0a3409782e9034e0bdc3ec42e9939a2ddc435412f8b3201f40f3828d009e166c287812f0b8a165c5b482e90be228a45058b3511c62c1c223852906510ba62cc82e88653277c5b6412f8b3201f40f3804f0b3604bc174c9cd10a2222456d86210dda111c4f88b58825f079c03e828d0b32166c09785f105d21f8a097c4110922079c03e828d0b32166c2878b1d05ee0c04182830314161c2c09780770162291c1e985930a3e2cd454b844711910ba614682f70602282c54b8b2680fb013c2cd850f0f561eb40d3807d0f4108ae2da8b06834f108c2f785c480fb166c2cc879d009e1eb417b807d0f21033e12f865280fb01f42cd844703ce05ec1808aa512f5013e11584910bb2079c2cd850f11ea033c58f804f034e1c0c1748b2f0822280c3af80ed11210ba60f3859b019e0fb459641a78b36079c11588f5019e013c59a828d0e16166450584910bb2171c0d38a970c120ba42b78597169e24720d3cb1f092217642e3860905fe1d7a027c50f150e2c7c2cc84910bb20ca41408b350b8e16cc3048b2f0822165c0d3804f03ea07cc01681db06f60f4c4b947d1851a02c43bb82c10701069e5438b1f0fa203ac076823d034e01544b247d185fa0ff417f8077091e01541e9838314f10ca614a850f148a16c458340cf91ea08ac0f3859b0a1e16543008b5916860c8454387d1168216cc5928b290376033c534828b104a03ac19440cf839206ec5a186010b3212442ec850f03c6286c2088937128e03ac52c83fd00e60c8c18f8165091e027c21a80cf00ca0522594c50f16512c965a08b550a1e165430087d1164a0ba40d78b28964b143c3cd8a690b2e075c0e98b248fa3143c0278b7f03ea07cc0d781c703be1f442238b550b9a1bb448982e90f4e1e945a487a296ab0abc1588772969f06cc5b14b43864216c45b94b418b2a1f463e887aa91eb079c2cd850f0b8a104459688f516b12cb62d98b2e94172d743ce48f58a1e16542e284110b2e166411585d903ce166c5058b2d03be23ac01e8a6b032e23d2596cb2d0b622122596ca1b165721742da887a943712442ec8a1b055e2c9e05889f494372c9c3d348f58bb20c2428785c5082216645348b2b143606bc47a4a1b8a1e166c2e284110922079c5aa8a1b153a1d6415782e8965716cc42142e98162111c1744a69950e29a2505c50f04d62a1c35b8a0b0d3a2962505c26b16f6143c35b8a87047e0f4c52c48f594162cb2115c5990bb2079c2cd850f0b6223d42b68423154217142cb8b1f160e12740ef8265148a1344145803d05fa15ac0b38901070a01dc002834900aa08aa583c7a5051a1f72522c1df09a20a2c0b38ad091eb166428787a1108a218c14680b103be1f64175828111ea10444c5c5b310a523d63ec859510d217142cb8b2b10c214a44c5832113c5238e3d1828d0fb5079e28781e716de1d242b784230b8a17bc3aa85990b2e2cfc3aa849d11c5079e03e81e70eaa165c522874f0e96143c47a874d11d60d3c47148f58b321d1426e8555167a14a4223857711ea1722522cb3d03ce1d542878a450e7218045834a458b321d14223859b0e6a079c3aa82b90b9a1b9c37a850f0b661d1c2088b411685079e2cd87350b321d145bc874f03ce17c42f287390ea60ae42238b4f12261bb45224b7f809e073c0fa4b4f8b36079c2f887390b321d142f28753088e1cd415c8b790e9e291437686210b3617943a9874f0e6a16643a2850f07c609dc2cb874b169228a43a64a458ba20da629485970e95079e5bc874f0b361cd42cc87450e861bfc2ca85970ea61d2c2238529169e29144ef8b490e9a079c2e882b915821ce20f3c50f0b8a079c2cc87450b2e166c376862107c20cbc1b4809106ea2df60ef839086d31d0c37f8a4c83cf0da40f384d493bf111c139827713be1742522c50f0b2a1d4c2cb874b0a522dec3a68b47035e07b45058a4496f7143c2e281df04ca0da40f94b798e861bfc28785ed148e2de40ee868c96f317b43a6850f0b8a10442da874686df05dc224836e96ef143c2118aa096eb02ac22788c896e31bb448984c296df1d3c2b6874896d70af4325407d8b3601f25b3c3a306912cee42785f710951fee3eb824b0efd)))) (q (q (ReplayFast.packedGroup 6 0x224e2cf88848df71bec37c88e70d5a09fc07a8ab48717071c1c546ff85220a343f088190dfe26123e8c2d705b21db446a88848dff20e439381df0a02296402a826903e50d9e200836707f919860f381ed03761b222e4c0d50b561ea22bfc1df08d3140449143f3837e03ec52c406f80de06a21a8c59f0c0d09ce27a84d481ab15fc14683f30b32165c06a88e3166a29ec3ea40d584e616c4194828b1122165c2ca859907e60d5c248856f0bb203c417980d509fe027453584d5030601dc13481e706a2027427f82f305d627044ca856b07ea0e141c785c508d2058418f80d1028d035642480d510d909ce2d8827303be13962ca887a84e7165c2bf81df07e616641398a7b0b6221b216dc12f14b109ce1de8849108e139413942599272076c12c85c9004a07b206ac8310e420ef453d80d510f60b6c3b445558a5a10ac497897084e715542948971151a1b14139892d1691191e44889008c6b00f41a845c980ea016449c457f87e6165c3d1863914f62c521f9c0f1009e1e5c1f98595103510ae0d9852d168d0b6e2fc82db15590fce078804f0b32165c4068813072f02c410ec4470a52231c2e4420d872e083403080150b3608721ecc00f13a903de15f8b12802b0e5c106859916be0e5c1068b35072e08340308661072e083402780150b360ba200ac39701ee17fc10680150b3601f200ac447072e03dc106850b0b6200544ca83d887e303ac20040158b62160400a83d98b362c1a00ac5b107b2142c2b781df112e07b401280150b3627043578b090376238c3b98333057a28e432540158f2206f400a43d98a1615bc138828d160e077c4ca85810fa207b40e381bb002b0a2c0758014872f03dc2ff85f7009e1cfc3a98749072e1bb431085990e8a111c1f0859706661d2a1cbc0f70bee1d4c2cd8735041a1ce415c85ff0e9217342238892861f14941cb423d86620cd445440f781ee142c2e2820d00c2013c2cd823705f208f41878b0f160e16c44e6432982ce0a2a11ec23d0dfd0c3e14e875f01da05a420042f9963e1d0a11bc26503be00f411b40f78a1617140278a8701ee09940ef823791d20d4207bc50b0b8a03dc206820d00c2166c587821d965e16cc4e640f78a160834030804f0b36165c2cc8595043a164c1dc823701ee1d4c39a82b90e7103de46482e911c601f45838a0b0666111c27082f909321aa435588ab0d0e26d407b836285f30ccc07c80f505f108de11088c905d2238c03e8b0714160ccc22384e1061e1a14354836301f21262110cb3f0ea90876027850b0b8a01842cc842b0b2a165c2cd8a87053a083411b8591073e0f6403a8073011607cc10e812f0a9a0e3c2478289065108760f981f51256088410e830705120a7c0b28400846f14642bf8353047e01d411b8abf03d90836030804f0a1609ac54386010d6e1714106840d06a2296413283f107aa08fc145420d8b32142c1358a870c021714215820d06520fd41f8c26b150e1adc1798a59051207cc26a808b0b262c6c2c8432985162a14200420d8b2e1654285826b150e180435b85c507e60fc4179828b04ca0bd452c823f091e022c1e6808f071e07d419283530b1608842a6406180c22344106806105ee0ca42cd8b3686530ca42cb806105ee18d4323804f0a16166c2e28b1f05d208f403e8599028629345238a0b160e111c19984e1116a147c2c9808b03ea06bc55384c0916b0ca42cb806105ee18d42cd804f047a142c2e28143160e0ba4270859914160ccc323807d088e2aa2323c2f7041a0184194804f0b3608f459b850b0b8a050c2068b070b6a2cba31ac59b11c50be631a89b4845714b40d989cb168d0836030822b041a2342115c59b00c2165c17b88e2841b166c030804f041a0bdc174420d8b361664030820d05ee282a106c329163a166c0308333041a1c0c45a822b15820c9417c82f103060a0432387588457166c106870300c20ca40278a7b0f4208ac2068a5715921712115c59b0e061e7c1a88265045522d6150812a8e172b2c376469b8666150e27584ba85c7274c2e742778d3622b44ec420d866613ac29484bb00c202c44e141e3858206cc13f415d86661884489827707c9050e507855f06a20fc42f1412b89d614a457240618b2a1d4c19485970e96013c2cc859b00c204ac3a785290e7e13ac1508ae50e8904ae3a186ff0a16291c526812b05ee0c0414482e303da07cc11088b482571bfc3a183030a1629342e28a4705421d4c3a2873f0516077c0eb82f706020a7417282e302ba04bc03286cb0286022c2c8859314e617842a18011080204ac21584570875050e0fa809304420f542c5842b0bc21002030c3290b2e1d2c027873f0b321d14199859b0e6a16543a987430dfe08343a7850b0b8a0bdc39c82b90606291c0ae8a4d0e160a2c0ef81d706021d3414e828109c2078c0fa81af09821acc35e839d11ce0a643288119014202cc04f87310d9601840a141e383c601fc04581930b22164c2ae85e10a9a10041d288b908551c2e37f87430a160c0c52682f70e721cd415c8a4702ba17142cb874b06660c041448281072207b40f98265035e01fc045874d0b26138428f84c10d661af4489839d11ce1bb414c86510b9e0464059843d02921cc22c3cb510e8d05762cb874b0e861bfc0ae850b011e021c2c988970a3e1d342708ae4841b1d0c37f8329041a) (q (ReplayFast.packedGroup 6 0xbe617c88a710590be6387879b06fe14a42e586f30cf60be43e883a9105217bc4cb841887531e6c1bf86fb0f7214a42e586e7073a0be4379867b029e1bbc34488e7169606c40da84dd0fce1c341d4898f07621d0c57382470e0d0ec61bf84dd0a52172c376891309760cbc1d983b1076a286440587b3104219ac3e342f98f360c2414782f9107213c43e3c5b510491bee18086fa8ef7077c27f8a6a8df721041d983b70b6220c40ef8ad311a110661d883b5095a12ac2138419087a1d0c50e88208bef16ac180884089e30ecc1da8415093d0e26199852914250dfe41a8389076e0ec41bf84f10fa61804285858889e313c4416838906fe20d41d883b70f8e142c2c68589048609842fb877b0df620f23e3c389106a142c18484f1105a0e241bf883507620edc2c685890bee20f447a879b05f209843bd87c70a6a06cc5b588310dda244c261824d065e286440548f58b360e22278c59707130e24278883891d310f40a344f18b5a13c4535883091ab100c1fc48d18b5620e21c4c839071220d2035c1c700d523260e28286916b22f455e47b3888e252c28b46b78572172a1bfc83506fe09843d988390a161adc2f6884107660ed42d988250b820fe23d9c8350f6613c62d681df10610e2627d88c686ff20d4464883906fe20b41d985ab108213c4463437f87120dfc258854d0b5622d442048c99192165441e48c987120dfc2e385970a991ece3d988c78b5a20c245ac5e71639229e2cb870e912b166c3cd47d18b6221023e3c4fb03be29aa3d9c4fb14d51c3e2d6883882bf15dc0af85748c3b13ac1de861c85db0edc1da88410bca178a163c2c715560bb2384c32912c91bfe211840d0c691bee15e8abd117a192a37cc84701621d2a372c84b0f4e1d3c06e88648db702c43a8446b90e221fc2948884859b117c253429f801a1b6c11a829f02c611aa14fc209059a0a7a36dc209001a0b340dd86db053e267c0b180768d7314a426246b5882a10a431a46b38e9217bc3aa4687910e219c2f9887e8d0b0e1451a468381620f8a1ebc3d70b7918f61038224873f16441cf858a80d701ac117460d8a6a1ae22f5c5f50ac1175626d858a8ac309ac1924089806e0c9411a808914c505fe0bf863d01bd121e243884683a30ae40e844878bfe211427b8a4f0b0215bc59d84870ac2078444b81bd03760ca43ce877d122a0ae432580510de61d1433d817b161917265bd8237846e171211dc329035a08ec183457d884e0cd216dc07505b509a62f98268875b02ac1d6432784260c9a2a7c2bd153500ee01d803d09a515262a483850a9d12761278adc8757102c24e415f8756057a16dc03d05b509a601e826888e70a3448d4327826a1b9211ec32704790ebe1d7847281b700cc06d44898f6612221b4c2bf06d115660038ad48aab22444fb455389ea2c221ecc00d07b1146615989fe8717097c1c5451789c2276225fc50716fd124e27b8a0e88fb2b0c54b426385ae098a065c0cb14c111e62f5890e88eb1ee438743f390721c221e0c03d0af90d5601e8354853b00f414e428185021f1a11fc841001208fa1d6c44f14790d8e010886a86c302cc2248a0504fd0d465b48acc82b7015c08b837902b6044a19ac50b0bfe1712198c335036a130211fc84100260044334415f8ae60f02010c02102be03c402785950c1a2222010c2eb092203c4027850f0fca008442f84111406280444480dd888e0ae450e402182f6143c078804f01620cc40ef82fd0e5e21041ab83510d3e19ec473862301fe041406e803f05fe01dc03c802111060f4c3af81f5047e06bc2fb89a105722222010c17b107e0c6412380210d850d4656d8a0886630bf4397884106520a2c175807701ae1f9402a817b137607cc32082430cf20c6216dc569053a0f4425684a5032a229a134c55f07aa0a7425684a5011a0672126c4e1097905d6170853b0bad03d616b898c81ab03542e4829101ea249207cc1df04e503d606a85c9052203d4438828d0fc215bc2ec80f101f10576134861481f3261441c872703be15fc27a83f31382096426886c9161215ac56b8519098d03d614888370e4a200414687e10dfe0d5c1de84eb01ea11c423c885b01f2132417587c702ea1e2412e815c82eb14b40d9847d09d60ef40ba82db0aea15ec2ac824d075a11d43428331125a12fa16dc6b50d8905d62968553127607fc28b86b282bb11e442d8357077a13ac23880f903be270441c87270ade176417587c702ba1b240dd897714b20bcc0d6803f00fe021c0fb820b0ad613641a583610d060e7414d829702320a8415782ad045e0c94442876d0baa05220aec1df10721c9c1c58a5881f312c441c87270ade21e414e85110aaa0fc43c4825d0cc2075c16d86c881eb1bfc2ec80f5052213ac37c868b077a1ab455a80f906c60ccc42681750eda20e4393828d0fc212442b7815d06a22ab20aec2910df21ab455a81750eda0a343f082a105ae1bec0d9878881eb1bfc27583bd052220e4393828d0fc203d43c4825d05d61f1c2d8887903be29642ed85b30aa2216c4e0838b0d9206ec4bb84d9035a00fc03f8087069607dc1b086830d0e0e7435582970536124c3e882ad023210f40a4876c81eb1bfc148828d0fc203d417587c681eb14b40d984eb0556057455a80f504fe2254332415d855614b414886a90d5622ec0ae864b109a) (ReplayFast.packedGroup 6 0xa7e0db829e82b306dc0ac4197836e065a335c1b7155919560db8ade8ca306dc3464183836e060a12ac1b704a917f60db8a6c8bef06dc3af4009836e0022008c1b70021004e0db80128bb706dc52c42cf836e0b3a2aac1b7149914f60db896084af06dc12b4519836e1552239c1b7130111060db88da831706dc0c543eb836e25d203bc1b700ed0ede0db8898875703744284391888e0e22160c8ab0d0509de3c682c1111108f64ac87e305821dda0fbc5b9050211f415187e282832c443b782b90eb903463498888802b06dc13885ab0b6216cc00a887910b6077c4e088910652034411e87e105d62964499828104ee22140a0812110e216a420183ab03ee1e240f183910a6a06cc05080a90dda1db4489845f09860cbc1f541f78b6216ac43c81df0b66216c4e08121110a19841c384fb03ee11ac47043ab8b5616c443c81df0b66216c4e0865f114a0e743768297072207dc1c38788872316ac2d1864b10e10e1e1c589690d9109de0db85ab002a08f43f080d1112216c443c81df05e6062c19489330b66216c2bf88190b3e16742fe884d10e20c944a280b115620a843c4869f036625aa11ec0d10b56005444885b310b616c443c81df138215fc40c828d047a0e1c4428391130e09ec42680a10152100c2d1876d10e2117c46983eb0f120cbc13b887f09f6098433043918b5616c443c85b310b6077c4e08891047a0ca413888a50cf20c4c1218391024216a21c8c5ab110a229437686b7061216cc42d85b110f2176420185a3075611ac31b8306870f16ac00a85b110f216cc42d81df1382224411e828d0afe20642cf859d109a21c410ec21d130d08f60db81df056a0a8c3c48281142a25d41c586c881a306dc2d580150b6221e40ef8329112216cc42d89c110ce0edc3f0893301a221c4090c553134503460db85ab002a22442d8887903be219c1db87e114b201e4175828101a222140a085b310b615fc40c8725100220dc2ec84410dce1bcc376839d11ce244c14b8299070e02b405480a30eda0e443c48535036607f40fd81ff0986184431981210479110643388850bb21464325876d07221e221dbc5ab002a034444281410e4a200441b828d02f60dfe1bf847313660edc43880ad014619dc22082ed1176074446986b70a4a06c40dc40d1836e00542d585b110f216cc42d857f1032077c14580d7065222444e082710b3e1674426887101622ac434f88e70c4614543f082eb01a22964499828101aa21fc27d866101f61e240d782ab04fd1456058828d13750eae2d585a310e2221415c85b110f2077c2d9885b0cbe229437a86ed0d6e1734325846b087a1e2427d8261142a13442a884e50d9203ac1d544e5838e07bc013848780460faa0a0c2b9055e05043f043ab87fa11c42ed4391836e077c4e0828b05ae097401c8661155a13ec303438784e2276c32880d5035e21fc27d8af485db2294174c679136509de2d58871110a15bc23584eb13a61ada10ec8df156103460db80b10b5600542d8887903be16cc42d889105160ca42bf80d7126620641998ab10a2a1a7c01f88e7135e07aa00ac0150b6616c40688857080e10344248863016213942d885ab088e0e0415c82af0fba0506175828081a306dc00a80f104e213fc0ef859711d61344448832907220e1a00ac5990b62034442485f7002a0cd443b859510f614a40a08b771542205426d8276828316c413887dd160e0ae457086b6802b16c40688599109216cc42b85ab01e2218c0a0887705da005450085c510f603745a241418b6203444318599109202c42fb8595043a21ea068c1b70b3203c4138865501a2050413284ff03be027455083350b8a00f42ca8a450fbe212c4408b3705161c2415c83f7032a198c50e843d094d05060db80d104e203c432a85990b5617642ca859704ca2c2c27f81df0b8a224414583290482035c03b80fb035e0ba4425888110ca1824058844705d6050414042e9835e077c4e084ff161603c400a858103e6079c01f832d090e02c4472827c81a306dc13880f10caa16642ec856f01a20eac2ca859704ca2c2c27f81df013a2a8411b88910516291412083f70e12226407d81af0cc6129c21e82e90a7a2cd44718389141514f629e87d50cd6213a174c2710f9e0ba440d866b857211ba331c08b012207ca13bc277156103460db856f04e203c432a85990bb2165458584ff03be027427e85c51122280c4e083291266096418f832314b207cc0f3856b00fe0344342814a8cab06dc13284ff03be165c1ec803d0c6a191c3f68329000a090403b863b81f601540e9825f03e517de2cb886c89fb13f420887fe89e3237c4c344cf95660a2a1d5c4fd081a171427e85990b2e0eaa20ccacd11010ede15c88be876b243418d40df8c76037a1d9c6230cf60a2c06b8103063200fc574437f8b3a168c44280dd10990bb643c850b10ed06de1bf8839036e16c43bd8830836f06dc176883c876305ec4e742f9856a222a0dbc1b710820be417b87d2836f06dc46843a98a521eca0dbc3b3076e0ea40db883087530be43e985b110820edc1da85f10bc506de27f84ce8003000432a81b685f30be415483a90f7217dc41c43a98572225217cc2f910720dfe1bf88c685f3166c17c437f87660edc0ef84d885f30dfc3cd82f910620ea4416877b10720a3c4cd43a985f220c41d983b70cc5))) (q (ReplayFast.packedGroup 6 0x19ec32388650e1b266c4304647857226ca2c5c4f105720dfc2d781b903be168c28ac85513360ed442c44f189e2167c3f1439f949e0e7a278c37f09e214540dc439f8bce15542f1826d091616442c5839f0116150400481d303dd00ee27d855f007616bc42e81df0bce134c57583030c6a17dc32845158b5a145431dc1df076911f62d7847c89e30dfc2d684f10c761454323817b0b4615fc33a88b30b791c1e2b984ba8ceb14dc43784ed102d191e2cf88688c7706e4151859f06021f2229bc4ef09d2204a28ac59f10f513c61bf85af0b3e217223ec2a3083b0c043de43a98572246a1bfc0210fc2219c1d482b902f61c94400883706fd0ed627d8afa858f0b1c13d43a98042224a1cbc1b304960ed21b1c2a304d70c0414041b98042005444389b10b5e077c42f81b90afe2704175881d0f960d8c42880b104d6220c2778397134a0abc444426b89f609ac0f68121035e21d427689c4872f00541b188510042221c4d885af10be15fc40e84ef0b7a1b5c4558ab113390d8e00a8021110e06e44d881df05d61f2c2d7885f0afe2074184859f11120abc2d18875130613b44cd86e1113e220c48e88e709f6278c13c41b9802a0084443886b06c621d40dc8851072e20744c1891915610e5e00a8021110e26c42d7857f10bd06e600a886b0042221c1b188750fca16bc42f89b103be0e5c15c899b110613ec0dc8923103906e600a87e505720d8c43a8021110e20fc403872d130613b40dc4397802a27b21b1c0150fca168c42880dd0b3a2222008c01100260caa1a8c01100260024339431d81420402187c55f15d90b0e2058a7084ef213443c829d0b6a216c24288d483a3157c27c85888373269436b80ad0146053645d81d10a6e0c3a020c4f9141d008600a80f10b2a165c2cc802100820834030804f1106222443a881d0a521f1a020c04105ee010418480210b32165c2ca8015111221d4428814d103a2ac43e3869f0a52239c59c8277130d05365bb83628083005407882710fda00842cc8595029a0a7402082c3063a06e43848a5706021f6423e8654837300842cc8597057206e4248840d0f721c320dcc2b9004216642cb85950b7213c406e841d02f6207c3f58711108e21242708301161a0a0433a8677073a227449688bb03a20a6413d88d30662172c29285cd036210cc05181b8863b0b0c02080210b32005442887e501ba1c3a161c14d0b2a0054444875f0c750106010814d053a16642cb8647072e010452b87090df62d6c34982b9043901061cb8647029a00842cc85970b2a005428a83ed00821f543ed87dd0fb21f3c1d48351058501062cc85970b2a0ae427880dd101a0104425850b0639145601085990e121e6c5ad43978c8e00840a6829d0b32165c2ca887316561f8c427881b14ae0ffc558886901ae1a7c3118514829b143c3ff84110c8e053418ec5ed0b8905363ff84110c8e1f4c01085990b2a05342f78a57090a0c720a6c80b0ffe104432385990b2e05343ea87db0fb20e5c3ef414d8a1e166407882710dca171415c8597002a053406e89870fa21dea0a6c2b90a1e00842cc85970b720054482881f0fd61c444238849060614a44e88b4b11fa1bcc0d781b50362090c123824f11ce07d43838055029a2452405c7ff0822191c28785990b2a1f8c42781a710d21d7c17646478b32165400a888910a21f9432380dd066a21aa3ffc50f004216642ca80150e120d345ad8b2b01ba069c35b47d3807200f41ff479b81ba1ada3a1c29d07f10c7650685e302ce090416d807680430c7427f80210fa617121d5c88910ea2144441879b10d500861d585990b2e165400a8b390be21d0c010888887570054078827107561fb603089cc875713fc18e83ab0fcf17043e9c411046d0eae27f85990b2a00542e287d30ade17fc2f68b6910d60eac44447d389fe171451486478b32165c2ca8015111221d442880d115c6220a278c5990b2e13c4408463b8b32165c2ca85c990e6213c10e881a863b005407882710c761724030831d1399172631d8597002a03c413886470dfe0c7627f872f013a172418e866a8c8f18ec2cb80f104e21bfc32347d19196274237fc4ff0b8a22442aa8b7d04c9191e27f863b0b8a16642ca8015111221443f280dd04ca1bfc435463b8b7e165c00a80f104e228a439783d903be09942688647065218d412080050c7601da32ac7e315761f5220ec41d0caa104440d8abb101919565ad8abb1655107620e84070df50b0e3ef87db0fc61f541d487dc84ef0a8439787e5111209dc161877104ab195412a47c790fa21d44288517127a2ac23dccb5b043a1a4a278c84509e21ee2386c70d1022103437d47b9908a2ac4430470f90d621f4206870e8e53211423287608c3721ac2328770808305ec146804101ba186c4234041851a213c41d872900811ece14682ed1019008600a8851004221d43cdc39110391dee43a85ef10c1186e29485cb0de619ec586434d8e1e21f2020c17b016200544fe827b140e010433388a5087e187c35686790a2a2ad45738157069a091c30d475f860207da3a1c6030be221aa387c5b510bd1c3620884230d6d0bb617689868e132adc3eb46fb919a205237ac8770b6a216235bc8630b6a214a349c8550b6a21b2163c8a50cf20c520dbc1b7058d1a360db8708811306dc0444685836e24ca07ac1b701e9) (q (ReplayFast.packedGroup 6 0x28c06f812d010a168c05687e30fb6051c4cd855f0fbd02b62d180a301be04b40ef80850016094424284030afe0ff41fc87d301d603b413a855f0cea0b1c056899b029902b62af8675001616f44d286d7015222ec3b385cb015a28ec3c142c78abe19d400588730b7a269437080a911ce1dbc13c80ad03661e2a13ac0df010a077c09680a30b46094400584d115da136c163827510de053644f89a50f0e02a40a6876a84eb021409680df0146077c2d1825100162bb426884db058e266c00580df010a077c09680a30b46094426884db0b7a269437080a90cf61d9c189814d04e90b1e00588810b7a269437080a90cf61dbc17c814d0f1509462d7851510b9077626c83c109a1051e0ef88ed09a21f6c27d899b0fbd036e4cd837d10b1028e06f812d03be021401082710fc22214051884d0162261c33388a5118a1bb42d484f509a2157c43f85cb0a3e14c43c489930d31028e01088850e4a2004264800b002a051c40c80db07da18c42d1887101460c3c43f40a389d6274437986ed11ce244c13d82790662028c0d8861881b70084442814710321c94400883703be216c31a827310e20ad447584d909f6154443f846b13a22a3437986ed0dde0efc473862312261a2413d8279066212ec2bb80a303620d64123861301b6185c0b78102828f002c010801503ba09ec45286ed028e27442d1887083bb140420b872703be0284054876d11d627e40ee84d106760d941db856507e6120c16641478a021c9c248887f0d0e157c1e78aeb114625f403b40df825a077c0428021002a201c41f88870fca22242d7885f028e21440588987143a269433388a5089a110c26d861f118a1bb44d685cb065e147c259887509e6131c34c881d0aa61e341ad82c7012a149c080816f01be1a420a3c0150042221c2d7885f03be11a440e85a303be21d44c184ed13361b8436b86df113e220c47388bb0d161e3427d826104f2172c47581af09720d2c323412d83be0214005812d0bd2094418283010606167c1bf84850bc6157c2348147130e227436b800b03be121423485e90bc6157c2ce86750b79051e042800b092224543dd87d51096203427785bd134a1b5437080a101520e7433d87290ec20a6417c819502321df4170814686ff16bc2e380850076210c42c80b1134a13a42ce885484a3002c09685c7099202142488021002a20dc40087250e4e09441f6859f0b6e213418085550d4602c44c3828100f2197c3338a07073a231414b8299072610cc101811b08a1094601087e10e4e002c09685e903be02142cf884d0162261c503865f0cce229421e839d118a19e44d6832f06021554140829902320dfc280805507a20dec12882e909a221fc2f084ab087605ac04083f306220e9c2a2824b0f110dfe01088190c6a2ac4176c27310e10ba62b28906856b136c27584d30abe21fa116c56509b104b600a8021110e16bc42f80850b3e21444c38667118a16742bf887515622072042c015004202140f7812d0b5a0e7a0f7c9b1110d021600a808501a20c040dcc2710372292c15c87ae83731f443f1414d88061f4c242840307f2077c1fe80eb060615541db825f07160b34196808b05dd02b622f8567099a01dc1db825f059a1394045832d037607ba042c2a10016008400a80f104e202b42f4812d0ef612142cf85e3060215942af809b145a0c0c18085e9010a155204dc7b901230adc151875a810b11941db85d70b3a12ac1e58091010a152c0a581490ab2026a096c3630fc102b615084910e5e1f9415b82b505461dc430d878d0f9628541f5819504be01940a4812d025219a40e38533045a0f2c11f400b86fe162c2d785ad05d206e4005886310a621140ef80b1015a0ed443289a509d213bc43084f3102102b63ec82a306021efa005c58b0b5a0ba400580ad10920bb43ee40ad8016162c2d782e90372077c3da865502f60bb44278843103e1fac38887ed101a0ea405680a3029a211c27a827309a20d2c2af884b072e1ecc1de877d0b7a22c40e486df04861a2c38d81ee8fdb13cc26b88470abe266c42547b580161fb44c382ed0cce23143da87cf0b161fb400585af05da15fc3eb47ed8372077c005858b05d21f540bd83150cf223bc2de84db15f61ece42585af108613a43d9439782f6162c174884b0b5e210c4e783970f6713bc42384f30f65002e2c585ad0372002c1cfc7dd05460c043e1400b85d206e4138800b073e0c043f687e314961eba3f6c0dd0fa30a8c3e447c789b6190a1cfc7d50572213a005c1b906020e7c0058003001a1b043cdc2a312210e7e17481b906021f1c0ef858b0ef609c42bf879b09f6157c2ce855b073d1f1e3ea82a30f751ee63d782ad0eb91e6e2c5879b0fbe1f3c27785bd0dae22ac3dacab10b3a1f6a3cdc58b03720a8c2ce86750b7a1b5c4558301135a2ae43da477b8b5e11f43eb475f85ee1f822c5c1b905ee00840dc886705d221342c587e08e1f116423383f28b170d8c17644f189e216b42d7885689e3216c25ac5b510f10ba6174837f85ee06e2174c1b906fe16b427882e90fba077c2d187db076a1f7c4cd82af06021eba174c4f106fe16b42c5886302f616b415c85a310da0ba445288ef04f216f425a88c10b95053615c84ed0b7a053436b458b837218ec2c5464783de00fc1af458b89e2162c15c837f0afe168c33a85bd0dc2) (ReplayFast.packedGroup 6 0x1c2435b81410b2e16644ab869316b61bec0798595165503ce15c80f2828317040a04165912215520adc1d712a9050601b85e5165617b400585870b7e165c34986f50d6e0d542cc8b5b07221bec02b89e106f21ba4015833d02b605041ed4037806e13fc0b28957046d059627f8a28806f165400582710042165c37f800b0b2e1d2c27f85950ea601840ef85ed0e9e274437988e704f206bc0f880fb006e15520a7c70b13a1053620a89be828f0a744df4047808e045a0a0c053024504b60b8817c8247063408b412192f2223a079c44713e6223a02cc00b00b2221c3a885b10b6621e4068ca3110b5016602c80d1084e03cc0738a311122269c4df81db053a110452f40f3884e165c2be801509fe077c04e82650b32064401e863503ba0ca402b824100ee253c08b856b0cc600a41c283491431034602c800b04422c3c20685990b2a165c19a87450ea600842bf874b0e9e04ac39f40598016034402c841501ce165c1ff803d010a166450189a707fa076c0ef8169053a123c03b85f7071e0f4c5338353143200b45b3858c810b13fc287829c80b3002c068822109fe1f9c005822109fe16643a28b0b03be1d242e28a030b2a08342c080590ea607b4223808481a3005427f8b0f01a21ad447540d183be13fc1328a030c6e00f431a83290d3a01da067c9d313a102a62ff84f70b8902160d7846e80b318242b7800b054203440fb8141047a16cc448802100b2105407382ff08e60fac1fe818d02ca123c21a814880b3217415c8b308043256c39c4015869a16c42d9885680170054010800b05220a343af88868017021417b80a90b5e0214005801501e21cbc4d8885f03be15fc17587cb019e03cc43a812102462144201812d1112266c44184fb0ab609640c580590792120411f40598afe13ec12c818b03be0ff40768685112e079c02c808b095904b600a89fb0247005404280a913620bac3e5800b0b5e217c397857f019e04840798875043a2072090c72f05420ab4335877081e7077c4e084f50aa603ec2ed40cf9362077c17587cb0b5e217c4e083090922181423c83211106222409082af133621d2054c085002a0084051c2f7110d02160058021002a021405184f103de033c2d687dd01e621b405488490162261c5038667114a10f446286790dda2ac44d68815024621ec4d284b30b95048e2f48997148102a6051800b002a00840f784f1090a100c1fc87d307fa0a7407680a90be614341e785f7094a114c0ce40a98146002c00a802103de13c4242840307f20a7406785ad0b3e21ec079886d010a21dc44689d10a521bcc37688e7122609ec25d80a101520cbc4fc876881e7028c06785ad0016005401081ef09e21214042859d10f6168c42480b1130e269433388a509b6231437689ad0b960cbc28f84c7039e07240df87850ce614c41f88877053a17cc07940cf8016005401080a303de13c424280850922033c4388123110a04b442689870cce229446286ed1562274440c887f0d0e102c28683cf094a10f42e7851f0a6a164c1308788825b051c09180cf0042028c43c8727001600540f784f1090a02141ee840304ee0fe41fe812d01da17cc2b1850d079e01dc13484530949051e0108123110a033c43880a30e4e002c00a81ef010a12440a3884d130e199c45288c50dda2ac44e8881910fe1a1c28680de828f048c0678021014621e4393800b002a07bc2788485010a0f74201827707fa03b409685f30bee1434578412d80422214438800b10fe11ac26e89d10de61bb4473891304f612ec05080a9065e27e43b641238042033c43880a30fc21c9c3928801106e002c00a81ef09e2121404285e90b3e213418083030aaa02c44c3828100f2197c33388a5073a1934462867905320a5c558881908160f4425684a502d60edc21e846108aa0c443b683e707e608c40b6811f066e144c48140cf8042028c393800b002a07bc2788485010a12442ce88850246168c42680b1130e199c46280cf10fe1a1c2b186830a7210f43b683b711721552079c50308160f3c252843d07ce173c197851f098e116c0f48592819f021401087e10b3a22142d1884d130e229437686790cbe0e743938725100220dc13385cb0b9a1db428f853108861e2407981c90502033c1f541238042167444280a30fc21c9c3928801106e002c00a81ef010a124418082810b4621344c3865f0cce22941ce88c50cf21bb4341844301e621fc343850301bd03ce0a785cb0a5e0c4a06fc8a30aa902b62f485e2814702140ef812d01be028c2d780ad01e61f543eb80b1130e199c23488c50f9e2ac43ed88ed0abe09d43ef40f383be051c234814d0abe0b1c079867504a103ce0ef84f504e60d2c079884b10661ff440b80b1130e281c13389a50cbe199c452844d08860e7430f88c50dda26b42e5832f06b6147c4f384c702de154c180809502461f12079c4f5059a13bc2de89a50dc21b5c36f867b11ce22ec34582790b9606bc28f84c7065e0d7c1ae80f30ae60c6a166c80d130e199c45288c50dda26b42e5832f0a3e14c434c8778858f206c4278881016209d627789a4829b002c0a3846911da2bb42e4814d04a309444d2899b0162212a128c0f10df226920a6caed0ce9051e2d7885d108602c44c389a50cce229446286ed135a172c197851f0966215447686990abe1dfc2988858815b))))) (q (q (q (ReplayFast.packedGroup 6 0x253c0f981af0486235c23f411b8146002c529800b03be1d2400f85af0e8e1bf439d874101460c0439b859f0e8a16743a5810b09da13a439f874f0abe135a085c2a3003e0a3c2de89a50daa1b8405a80a7073a19ec4738313062a04b413c40978b7a269436a86e10dae0e7433d88e7125a0a64189831504f20cc404b812c821311f400f40d18b3a0082051c01f0b56002c3aa85af14c9014e0cc85da803f014c00f80d110f216c405140d181a20bdc00f4107855e2a2c4f840d180a6221c029800b0ea216cc06840d38332061c03b4053803e014c00580d305ee088400a841501ce171444889bf0bb60dac14e40d385ee002c2cb81070b32034c206841508221d243a587450e7e16543a983910e9e13dc11b410780162c3c06986b504c9034e27f85c480a7007c00585f101a6088400a841501ce0ffc01e829d0646176c029811481a7002c00f85f10bf2180430183090b2e034c0838415080e1d3c0858752820f2c3c5a68109085210841d585b310862cc442a8391101d034e00f800b0c02034c0838a310e9d041e0698597001617c42fc86010c0616640838a3102171d2c3a4874509fa0e4439f4107801628c43a940d38612034c5b28b3881a7180c2f8810901a617e42cb86010b3216fc44881070bb504264c5886a820f002c5878199169a041c2d9885113ea0eac0508053022d041e0058b0f0332210c42a84470722173440786f300a6239c08b80a104fe06bc0ae40d38be217e45a682af16b1017e27d889a80b7122c2f14059839e06fc3644037831a01da00fc059001600dc3a887e100b6039c145801f03ae002c3a8805b146221e4073830105021024209840f109a206443381650546002c3a887270e4a200403c807300a202543b68177016611241f188c50d3e188433386bb0c9e1aac13f8139138e06bc00e887f0bee07d428188710a2e06cc0d8839900bd02560c6810f017e02dc364401f80161d4402d80e702ca014408a801f0336219a00fc00b0ea2016c0b280e700a204540c6876d02260284518801f053a2c041fd884d08e20dba00fc00b0ea2016c0738057022a05ac08980a103ae28c443c830105020a8c3928801106e01e4046818d0eda007c0d781f509b6141c286887110fe06d40d981b1020e1b2405d884d0892025429580d2820f06c40d981b501420a8c00587510e4a200441b80c7109a112404a852b0972017c25183e6812b112404a833701a7017c324839d05320a5c08e811f0236184c1014095897624f41f3401f80161d440738057022a06343b6808d011e01e40b581130142075c0ea8725100220dc13f865f0cce19941ce86bf0c9a231445680d30d92025405d884d05320a5c224811f02360f9c09c8395003e080c3098201040a240a069c0a100ae1c944008837018e00a401584bf109a07d41b988710892136c286834b026e21fc265811f0236155c33e863280b7002c3a8872709e2077c085810910ce016c44282b902c20394070816500a2066c0b6814b0f1221fc29885cb0de61bb4473891304fe028408b841b084a213440c86350e460bb202dc10910ce002c3a884f10216077c393836302c20394070816500f201440cd816d02961e2443f824b01a6106c2128107109a206431a8273045a21c4275852d0666279432b80b300b605143b640d38e4e002c3a884f102c203940b28051029621fc0ef80e102da1e240cd8075021609c408b80a104fe199445680d3103218d413988710b3e1c8c42640d38bd214042448ad908ca1174069410980161d44278810b03be216c3938725100220dc0b0810901ae0394070888502ca0ae403c805102da1e240a5887f0496053429889350a02048c2e5894f0cc6245c37386f30dda154c22389f50d42196c3108871016a02cc053821707c20cbc19b837500ba0d2c317862b07de184c23d81f900e1048e0ef805102da1e24280869d129e198c43f855306f614c4438832f16e2172a085c1df051606bc0ef80e102ca01440b680fb0f1213d40d988708213002c3a884f106c6077c393812302c20394070810b02ca05b43c48109029a21fc0a5c5f7112d0426005875103be0384085816d0f1201e4084810706c6140448b82e90d3a253c0f9887f0aa6090c0a54161945e13c2091c4f103be002c3a8816502c2014440c863504e621c415a859f109a0ccc26086bd0d76239c462827f136e0284091876c82c3002c3a884f103be0594280805703e6198c046837b022e0cbc050859f04fe2574426414b810621c4296814506c21db20a2c801106e04d4387814502960464168828102c210bc0b8827f016a0a64336866f122619642618337043505c632f839d0531053627888190c6a0ef4139887109d614b40a6416d8716097c17786c8829b13c425e89130d8e15d42a881dc8283148c4ee869081e7078426a403780b200dc0a080f3082a053404285c481e700dc0a085990b2e002c39c874b0e8a05b428780850e7e295c3a480f3167905b62cc800b0e8a16542e28753081a10443a480f30e7d050601b8141082a039c56341418bca17b42ec800b0ea60084359874f0b7e002c03085990e8a111c2e686f311ce09e40d785970e96234c1c887330e7e22442aa805504be07d201bc00b006e1c242c38141084e17bc2be85970b2a17142cc89570dea1a4c59584db16b61bec29482b915c9050600580370b0e) (q (ReplayFast.packedGroup 6 0x213211ac27101522c52100c5a70e8902a62ec85b101521d441ac8020815316c401d85d90b361cd43d3801f0f4a039c20a80a911f21e840b083fd0142041c238836f0eb1079e22b83f282bb002c3c7403b8b56057401d800b0b2a1ea20aec5a10075053e205829c80771764184800b0b6216ac01d87ab0f521e9400f84ff029e05741ab8a45047505762bf8796829f077c4e0809d09fe1c0c2b782fd0516057407d86630aa6133c26a87a304020d3c1fb83b70f2e129c21e8388807715bc2d585b10bb20c242cd8885004221e40ef89c10652010c12c828100760c1c15486c9048208d447684d703ce21c4235881909b6053a12cc1df02ba03ec27a850110e220641c4844f0eda0ae412c435b81d625ba1acca3110f10d4e0058b210ea1026e04d875882e313a40b842e9857a0ba2085c309021508fe448823e85d30afc174415d91221a32006c00d02b9042e09a810a81bb0a3406e434d83322a02083c0c1020d029e18480a686970b4c464433589b622345138674866301440f5431b807203b403b40ff82e602ac07f42f9932210c4450424f82f2093c18c42ef87be03fa176c5a510e105fe3b682cb0f1205fc46442e986120aa405381c9043a1d6a11bc59b0f4a142c2ff856d046d09de0b78276855f06bc15742e188c215142eb42d188ca0b842eb40a98b361cd421380a8859b266440d42518ede02f41284299917a0a62092c50d0bee0b1c0ed81ec81d303a409242c78a1a17dc30a807685731db418480a10e7a0ae401d82bd02fd0abe27582ae857314a419985cb0dda18841f2425b84b6010c0f642b584962aba083c0b7020d0abe1998529151e1ae210ec1c504390a6615f88dc84f7110c2e642798b4a218213bc1790c65035639a80d505261ea213ac5a10ea509ce401863e84a309443b742658ea60a4c44240d581aa1cd2106c73d0ed905fe3c482650ed900ce019817e81ab035410687a684d303ac1fe4265853e1cf212cc2cb050d094606486ce847f0ca42fb81ea847b06f40e586ca847713fc11b4231888a0eec24c42218c22189c022421d81822c8a10dc5a70f4108162d087a0840713ac29683bd0ded080627f8a0283f324243ce41f78b421e420f4c5a10f3d07862d087a883ab06cc296824b0c3a1c8a0e7c177057e0c520dac177089606d20e4c78b05521dd20dfc2e10fd106e616f82e10ee506d615f88be8317039c58081611292062a089c0b901c2044a0cec50b12a1060628581808317107c063832c830f077c27a8553129d06062fb81f282fb031c36441718b3a1e8a085c2a70215058607381130222021c28c415d837607ac129825f00ed05362d0885c828f165442e4125824a027a05fc2a705461d62001c003009a02fc12981c703b607aa0a2c1bd03961b420a0c1bd03961b02096c5a50fb5048e0de81cb0d49047e0de81cb0d1d046608c881509da21b208cc4e709be23fa05fc04d017e046208dc051031a043a08cc10f006f060401b410b81361e3a084c0b9018a1b0207bc17701ed041e05f86ae81b725643d582bd0ee503464b1878f054a1dca05ac79b0d5d029e55281b90f55028e05c80c50d91025e0ef84fb09a901ee05b80bf0d1d010e0de81cb0d91009e197802707c20de431083b913d500ee0ef81bd04750096012802d06e900864928886803f002c5b087ac8017008400f85ad0076218c4d8800b0e9a16e452884f08077007c01089b105ee007c2dc802109e216b4005874d105e1fe438f89b10fba0c043e1803b109201ec436804308262054276810a8087008400f85ad00f621b42dc84f100161d3401d88490fba26c407383010f860a8c14782710086028450389a5089213b43b48815016e02fc02b8aa302c901ee00f85ad004216e4278800b0e9a00ec42487dd13620c043e1882f0ff21c7c2ce80a710f5010e073811300ae051a01dc0e708122c0414e8057083e044c06389490ce500860ef8097134e028c01d809705ee0c3c005874f003e002c39c828f03be025c234873f09de010c3a5807b0ea600844cd407b803e0a3c00581df012e028c234873f0b3e1d1418083330e6e16f415186d30daa1b8436b89a503660e7433d88ab01422c5c3998299062a0f8439882e1023205ac4744043803e002c39c81df012e11a439f84ef051e1cec3a080d104e60d2c2ce87530b461d144d285bd016a1b5c36f88bb0d1617341ef844306be01ec0a086290085025e051801f0b5e036c42c82f7012d036e0ef855f03b9025e051801f0b5e1f5c084828f00161d1c0ef830115f2047c31a827310aa025c4cd885c812f007c2d781df0fae002c3a3803b01460c0457c811f0c6a09cc42a880f09de0424147859f10860ccc4d285bd12fe028405986d503661d8c1ce877f0322119414c82e114a900ee05182f703be025c4d381df012e00ec051801f00161d4c39c8021051e036c3a5899b076a1d3a06dc01f051e00ec00587530e92028c27988ed0e7e157c3a784ef0b7a1b5c2d188bb158a1d12053c2b9003e0a3c56284470dce1bcc5038107073a19ec05a80a7062604b418a409781460bdc00f85af03be00ec42e800b0e8e028c3eb828f05720c043de811f0c6a09cc06d88548077028c17b811b1462046c2e380a3003e16bc3eb871510461fbc429828f0076216418087bd0546167442a84e9023e025c407411f8546077c14780570a02) (ReplayFast.packedGroup 6 0xe40b386390b2a165c2f6841901621cac43488730b8610440bd881b02860ccc43d88af09c219dc31f8311020a090c01f81f5035e12ba0b3c041057100e62b785f30072165420684188073121418783a70be6059c01c8aed0ac601dc06b8a5b0f52079c54a876c807b010401e85b90412002c10b4209808200f41ca848504f60c3c1d3403d80820e5410485c707ba12141668a570bde10345068167007a178c120807705b613342e242cd841201041cc87a88413082402083948413010418782b914ae15b414e40418b42166c2d28041110a1cac43982cd110213a42de85550dc201cc33d8315062605ac0b9817b0486092c3b788690f160b7403281c5050e089411782510a36151c1048066859b166c2d08041110a169443980ff10d205ec18a85ad0cf221ec477855f059a16f207fc30f06c901062d2859b0b42010407f8179118621943f988270e3221840dac4e9036905e6235886702f6111c567831481ff01042d283ed090a03fc0bc85ad05de0b0c4cd87fd106600d440b42ef90ee2234417871f0ff206d61cb85bc82f321bc38e87f710560e5c2d685bd10da0b0c29b40ff890a166c02085a50b421c9441b880110e211ac43f80ff02f221e4161869b103105e62cd80410e4a20dc400887f01fe16942d0846b10e2121428b881908160ff406b84dd0e4a20dc40080ff09760ce45a381af0a2e0bbc0b78179036a19dc45d89d0836b0eb43b68801106e1c94189824b048e06d436187890de60b74311831d050d0bbe18a86770cf222ec32082ef0ba103fe35e89130cf61bb41be40418b4a0fb42b780ff06fe230c3f9882710c216b4431803510221a04020403591860ccc27685bd15121b6437086d70dbe113433d88bb0d160c5429281790d22183c33f8695006a0f1c1ae437f8b3603fc14cc8c310cd03fe242830f01fe0e9c13dc2990be62bb42b18485061e00e418d85ad0ed20edc1bf827a81ff16942cd88710be6121452d8aed0ac61c9c2aa81e70eda113c18780ff08160ea207fc0ab053a2064200833301ae03fc1f441e78e4e0edc0ff81e7117109ae05588d884cb28bc43141cf839e03c41328a9d04d5073e0558173062a19dc1d981cf15fe07821d9c0ab02e60c5433b88ab0bd2236444243738abe13ec2fb86630b2103fe34b80fe839f219c055888506e619dc0e743ab859e021c0f9429982e60a621d4c3fd05121a721d3c3a708010d9e200836705390e9e0a783fc85330a6418a439f836626f202dc7a9062a19e447785af0b7a16b43cf84db0f4a157c02d87cd03be156a1a8c465090602b41818551076e1fc42bc427b84f6296c1a84399906e2004392887f1532287418a8313088611340b78ae10939085e3cc87010f261ea43d38217072f1b8436b867b11760df21cac8c30727002c3d0438980161d6213bc00b0f3d072637386f30dda0e7433d8621062a0c4c4d5824504ee072414b437f88ae22e2033c38308c6019c389437d862a0c4c0b781b484f7118c51941b5836a09ec24e437b8f12092c3434373910a1a9c43343718b420cf2183c3070f510dbe2d0826580c209921b5c3b915210b3626d84df09da0b3443d41a7834e1e921b2c5ad10f504de224813686bf16b43d241e983d2217219ec00b0f590c1e0788060843316bc3d441a78bde08ec28781a6842f16bc2de85ad09d213bc3d287a30f2e01f407c420d8b5e1e7a0ffc3b708c622e20fec2dd026a08340e280bd050d017615485cb0dda1884379865b02f209dc31681c90432085c02e41c983fe07f450f81c8841b010c1ec820d050d05fe15e817e842f11341ca83e080bb086410b801d00b90b2e05589f484b3166c44342378b36216a11ac78d00c21e220e4c35f0726240a0bfc59b02fd06d622689d6825311942fd81be815302a43d340dd83920af44b640d58b421e72025c50d009502a62fd875904b21dca03ec7a5069e1e7a027c5ab004d012e02b8952804f009c15c85a1004e0ae42d3802705721694013884d110a013c433804b05020aa411b404b804e02a406e87a9007621fc06a804b060e06d43b6404f809e03542058027109a00ec43f83cf00fa2612025c72705fe012c142812480fb0d3c54184f901e60dc41bc86c9067a1d5a027c0271249012e39382fd05960bfc143807700861a740948289013d009e2cc85950b36009c0058234804f012c06a859b015203c4027802700161eaa025c59b06c9009e06a8411015203c41b0803b0dca002c2d885090e061e8403e87a502f6111c55282bf01b60d3c5418759053e1abc013837700960faa1b2c5d9003d01f603e879d06c71e8446187aa846b03543ce803b0ada1e9a06ac0d50572168411a40d58b2a08d203ec0f106120a3406a807c86c3002c3ce435f88860e0211bc0a9060e230a11ac235046e0d66426825b8016169c3d44237846a0ae411a803b10fe08dc2d8825a860f00ec43f80a90bb20a343d485b10042096e43c8a2f03be13ec16880eb04b50b4651781df09f603ac18d804301f508de49282358b2e166400580a901e208d42cd879d0f461eac3cb87a100760ccc223817b01aa1e9c2d883e10a161e9434f81df076508d611a85b1046d08d62cd879d00761e9a0bec0bb02f900b6016832a815302a411a82b980161ea212cc54105a102a62cc80a8808f031c02340a9801608d4054879c846b09c405482350b4e))) (q (ReplayFast.packedGroup 6 0x1e8400d80af014a16f4370867b0632091c12186df0d5a08c412786d7125a188c06885b905420f7407885130a7601ac0198103008a10fc375849508ee1b0a022c7a10f261e64380860f115218940d18045016a0d5c55a842d08e20ebc134879e806708c4037843f092a0ebc019406f8462240c0a8815707be1c1c24b40018f4216f4121859d0f461b5c496870300de0e0c05880ff0a3e1a6c00040ff860603660d4806500ed02c6246812680df0c0c037401b8b7a1b8433d8319048e1b7c3568231049e1b5c49688ab0c46249c05882f90a421a6c00d40b18b7a1b5c45589270dbe1ab455a801a80df1f342a2806e800316f436f86ad0dba1a2436b892d0daa0e743c987990e02084c28f853b0f9a10bc00d80a5015e12ec25e83df0002125424c81a50ae2057c0aa829a803716f436b892d11561b8431186d5073a190c08283e500360114361862701b2184433e81a502a50066382878f0f621edc53787bf01622bbc32186e10dae1b7c33d88e70c4622ac49686ad0632093c4f382470b3a00643e040ad81a20a842f4846505c205d42eb851f02ba0a8c0b887030f9a16f424186dd015a0c0c3448551076e1fc42ba4079806a0174180806700e2034401e80ff05461c0c3d385e70a8206fc21e846708b21f3403c855d14b61aac0b488ef04ae17542de40ff806a0174180806701a21e3c53787c515de179c0df86d7087a0b02054c7bf05461e82038c0d1042604d4054812905461f12018c5a10711006600c80d902ae2ad41f2827d003606c41104019924e00c403886330c4a19f44dc8019008903f60058772814f002c3d340798f421f3424a847114b5019e2d0805d806a017418080670f920a9c3b74067857e0aa43ad405d8602017401a80a701ba04d401e82a100ce21a40bd872b038a0a1c050825103ae25242aa80d70f8e03ea033c05d0e5600d418080a701ba04d401e82a101e207142d28303050e0edc12881d707b206b4194855501fe082c033806504be151c0d4405d806a0c0405380dd007a0a841548a6f0b7a1b84311805c80670544019405d838a0a1c0508a2503ae252419480d7001a00fc0804049890a0e9a01ec00b007a171c020403d807a00d418080a6807b00d41388041057e0aa40bf8280807301240e3802e806b013c1848039006a0a4c12c89cc806b013c01c8371007a013c01c8807107e1cb4444803511060e5c2d785bd1362217c277805c806b00e40278889067a15bc01c804f0b4a21d40278039007a201c41f85ad10fa16bc42f803500bb15fc40e403d8072013c443804f0072166c19e4039809e03c401c828d0526224402085c702ce166c2d280fd08d621fc01e886702f6111c2e886f30de219ec35683171442271c121824b08e2206411a81c50aaa01540f581f503be0a241b384f0807b00e414981670b3603f443f85a5051a01042e3846b100220dc392803d009e03c403c83ed16ea1db40fe823504960c0414089d10a9e1b9c0b7839d00ba07ec14b4079892200e414981670b3603f443f85a5051a01042e3846b106e1c9401e8891009e03c442d8555090a01e40b989d102561bb4377881912261a24205857f00aa0ff41348879051213740b684bb046a0dec19b854f056a15ec1e1816f0aae27220b9c48500720a4c0b3859b060622442aa80fd10fe0a34020803d009e03c42f189d10dde1a240b98879058604ac40c41738aa221fc26484dd0ad20e9c15a851d01d60a241c3823481fb00e414981670b3620dc392803d051a01042e3804f01e215bc07e886702f6111c0b9823702f2073c3b681fd046a14d42e886f30dda1bc433d86210d5a0c5c1f08a21093209141248337066611ec1e241798072059c1498173046e0a34020859b01fa219c223817b11f611c42f1855f096905ce01c829302ce166c18182d111221554039828d008203f4433844702f60f740788301050223ec2e684710dce0e741c080a102e60b1c34e8043051223c404f4173885a1d0a07ec29302ce166c14688910be6155403980fd0b6a21e40ef837281fb166c448855504da17cc181803d008208dc242830f074e296c0f380d701d60a243b680430d3a05cc055844f03d6206401f833304e603f20b3c293051a0c1a01ec59b05d900e6005803d0b5e00e20a1c87b0b421e9206fc86d0b4a1e9201cc03d00721c5441187ef0f3e07a42d2885501be06d442c40df80721fbc01e88230e2a16b442b88c310a61c5c2b785f30aaa00d4575807900ea0f5440781d10602194428f87bd04ae1dfc0e485ca80b714a427589e4807b002c01e804180b618e44b3403d8b8e00f402083630b8e166c2d281788083037c3d481a70082037e01e85c7007203c42cd85a510fe21c42358b750eda2744379867b0626092c0fe8788807b171c01e83630b360a6201ec0390be600f43d4870301be124c5758635079e17dc53a40df807a1e94020c0390b6a1e7a01ec03d09f6166c2f9803d0abe1c9c06f403d8b3613c401cc041007a00e40a1800b0f4e1eac2ce87a309d216f437086dd0cf61a2418a831302d605cc0bd824b0eb21e8423281b9090a17a425580ad0bae0ee44c44143807a0104005805b8c721ea201cc00b028600e42dc803d00821c0c3d087ab02f6179c18a805b0b5a19e42aa853f079a1e94477855f0b7a136c2c4414380720104187800b06bd00e62b7803d0082) (q (ReplayFast.packedGroup 6 0x1e842cd8867046605e4102800b0f42166c43388650f0214c410d8845089e0f5a10dc00b043508ce274827882f305e400587a10eca292400587a10476002c3d082490e9200044f487d882f3002c3d0859b10ce21941248749001e05e440884ef028a08cc3b282570b7a1b5c45585a7108a00043ec82d5050e169405089b910c108ce00587a10b36219c277878104921d2409a82330fb209662d5843682f3002c3d0859b10ce0d5c2d6815502f1095e00587a104921d242cd8867040a171c14987d905aa24fc10441798b5a16bc0b5817902850336003800f050e169c06642558bd606640ee424f80a207d2124c00b0f42166c433824901ce16bc429424984920992126c34d03cd092600587a10b3616b4433414b839e052c02b8634848f0fb431a80f8848b057c34e81e68483168c422423b8b4e211211ac44f142209aa119c765100a0aec4e7415182ba0542102c8690016081206ec0dd02322c02029c0530ac108c602881e6845b057c01c4221855a09fa10bc59b07250846109854880a72244029420f91220952008c891002100de44880368137224404d402d912200b2106c8910755036644880d8824b22440924181912206020cbc891032d034e44880d2829722440a541b7912206da07ac89101e90826448866a830722440c141ff912217f20fec8910bed07ee448832a83df22441c6413b912204ea0f3c8910bb5077e44882ce83bb224429e4077912201da07fc8910d090116022884a807303fc01c41d98c7600e20e8c3b50071073e57b80388393293c01c40f981f200e204bc0970071061e0c38038837f1324278405f80be00e20a5c14b007106e626481ee802b132400a41b5845a00e2079c0f3007106c65178038834f077401c41a5847600e20d1c57f007106562a98038813b027401c418b8fea00e20bfc94f007105ee541803882f31a0401c417594fe00e20b9c6e3007105c6475803882df253401c416b83b200e20b3c34f0071057e0ef803882bb13ec01c415989ea00e20abc4ff00710556280803882a7136401c415189a600e20a7c4d10071050e26a80388253157c01c412789920d52090c4c90a210466264829c820b225c01c40138026084206fc1b30091016e050805a80e3143c2e2406f80a2059202ec2d704ba250201cc03900161e92025c44f0c19012603787228073166c43c803905ee26c201cc7dd0072218c02585a7109200043a6805d01ce012202ec59b09e1012e43e804f0fb900e62cd88790b5621f42d087dd00721d340008070807300e43b480c10b36059408d80e709e100e643d859b10f21f7413882bf089605940288039035e07340e281bd0396169c43687850ce6212429a80e1022617441b4828b0dda0ee40f28913146e12f41978119020a0dd201cc87b02ca01440398303026a017439080390172038414385a70602027c087884905ce04c40ac838f0872012c2b485e280731f7443d8177057e112c0b28051026a169406f886d0ce6031414385a71092048412f812f00c6012c26d803910ee0cbc29482e282430c0417340df824e090c4bd405d80ba01c62d3884880bb09c40a187dd00021d340b2805100e60c0c03882a10b3612442e384470c1609b402e886d00961e1429a85d10dda18841418721058e223c40a404b80ba21b422382c905ba012c3e18769102a048452e40718fba00043a6859b0922168430580710ed2030414380c1021606f40e5867280e309c40a180df0b4a1684000874d026a0594039826d025223241438785037a072c29a867306d2038404f83b906020a2c2ee813103ca01c42c64129850a031405c8673024f075c19881648217038408d8164820b104c1aa41038a52150a07fc0570a0207c2078c0a90fc1037602b84090315004619f833b002102d6005820c815f250c13f40ad8eba0acc16540a98b3601e2052c20f0359026e34e855480f3002c3c8407187060e3c2a6406f927a26e2006c1d7001901ae3ed87e30c961dda033c0dd0fc61ddc15887ae80bb073428181f4806b00043be884f006a0174422800b0f3a000442782bd00d6019a02ec5f300021df4425853106120c2c15e806e806b00041b0801b0002213c3be82bd1122155402e884500d6172c298803510950176000884f0efa0af4184805d10960c2c298806f916a172a035c6f30cf626ca01ac51f116e00d202ec001061203c402e85af1085019e2e585a50069017618184850aaa296c136830100ba0b9c0338123050e0334011830f03d60a24024406781d609a41f88a2f029d01760ca81ff1172115c11940458a52211a01ec1a5096d00d64278535108d00ce0d9824c8037006c000800b1629006e1ac80018036013c000833c8037000401a804f00361f2c154803280370004027803500361dc415f80328037013c000801b00671684444401b809e000401a82a1057a1e3414f88c90033032405e8668800300d407880010526059c180828105520dba000c03506120c0400080670216026a000c30100ba00f401a8067000205ec054830d01a20a842f4846505c201c40ba85d70a3e006415181710e061f342de8a2306a10066186816b14de11d457784830dba0dac2554001860200d403380d100ba00f41508079015a006415181710b7a1b8433d8319049e091c2ce87a30036000423384590f99006e00c8035054605c438087990f26) (ReplayFast.packedGroup 6 0x269c42c40658b4e1d82025c0a103c500660c387550032000409640198fca07742d3859b05aa21442d085a5110e0824175888910ea1f2c02589e90142006405e825503ae079c40e8321064607ac19984ed00fe191453e8a77028a1bb403281c080971f9417587cb0b4e21442cd88870b4a21d42d08889035e07143c6853502461bb43108913009619c450b881d048a220a0eec7e50b42222417587710f96061c3aa85a7153a21420e0c1230f19014e0608052809713b41998535056226e4262804b014206bc4f48770830f166c44385ad0b5e057c4d3885e825b169c42840e98172038412640b781c202dc08d80e900ed03361bc839b06ed032e0d880e1030d014e0ba8116808b169402280cb0b36213406689090b8e014c3ea81c10416214409680350e8904b6066859b025a2132029c59b00a621320e0c2930e8a013c42881b7860a06c4073814a82470ac42e5405d8a1e01742e240cb844a032c3dd82eb0faa032c10387ba8197032c425884700a61f5402788510246067e3a285ad025b16bc0af89a71085048e022877d052606dc09680348197048c065824f05f6077407f819f0649032e42580cb0fa906de14a84e9064d032e022877d054a211c06589088247212c022877d036e014c3ea804f10a2048c0bb854f1211048e3b080c1050e042c09141b79096211c27480450efa1d140db82a5076106de3ea80538b560bdc42840459212014c02280cd027f07140af815d04c207b2066c59b0b5a2132022c5a50089014e48485a5044a093c02982f70fa9014e0e087bb0552014c42382251096032e2d6899b0b5e0a4c42187450103057c4d34053844a014c42882f70faa02043b082dd119204fc065408183821eec159805310a2172c379867b038a098406682930101033611380818e8a07440db40538382083c09a825904c2071416980530ac203340f382f30101083e3b0820f04b3013c3ea420f85ba083a127c5ab10a1089e15f892083830bac18081c0844b166c42641c183821f52105c5ab109907e600581f8840f0c040e0c04f10a106de127816482d7164c2ee858c829307f42c8412d85be1d8207ac4390465036636d884c816303e40af89c10c69019614f80f505ea079c03282250416151c1c183a502660522009c0c10026095c05e80c90d821684096859b0fc216b416e859b0fc202c4258856f053e07040b5846d035a081c2d587e503620ca40b28099001a036403280870a8e0e0c1d288088163166c3f087df01621f9409fc5ad036d02c62cd85ab0fc1004e0608257000209d4009851f0182000406480bd0d960a7c39b80a10552000402787550b961bb431081d70b4a0ca40b2874b001a26e402a873e80270304000804f0eaa004c18280988027030400080c9017a1b2c14f81c1009e1d5416e8227045e26a4103820b027e004c05880d884af1ccc000877684ab06f40eb832903ce03fc02a81ea84a7059c57942498446023c10d406182d60182035c06700d50906296839e8477171c17441b98b6206e211cc4910c0d08ce248848e804712b40114229894e008a111c4a90045086e25280228337066c011419f833e008a0c2c185004506260c48022842f115c0114205881e008a0ffc40b00450736212802283570f3c01141998936008a0c9c485004506462318022830717cc01141758322008a0a2c605004504f620d80228203109c01140d78c06008a04bc5ef004501860b3814280bb108c011403f85220a3c39c4023812e08142e3803f00461d94124874900c2085c433829105261e843ec81c505ba27a406b825d041207b409e805d0b0603d2030c10100c2219a080c2490e92008c01f829105261e843ec81d701ad0186124803f00c221ac2d8815e8133097c1298076812708c408240238492008c10b886680471d2409a803f012e0a4414987a10fb20714169834b019a024c01186d1013203ae2d681b08127025c01f874905221e8414987d9123e16b40af403f82021efc04988670b361e8401f8765040a0acc0d54093807e1d9410281010f7e0acc04988650e1a081401f87650b4a07343d04093812e051410d807502ea060c07587d90bea040401f809704ba024c00587a105a607fc06680818102064a049c25d04aa0664028822303ea1614049421b830603ac0ee87d882eb05d40e8c5ad02b905d60c180eb0fb2025c12e85ad02e90736133824083571664250884483070e4c0e6886a820303ac3ec800b0f42166c43385ab05e221aa06bc09714920d2a01fc1d10e92025c07587d9026a097400587a1038a166c1a58867014229240c181ab123e07b401f84db0b7a1b84311810101ae25220c1c09701d61f640e2834b026a29240eb81ac827b0b5c0c1813d0c79074604b821d072503ae07582490e9105e611c8228828b07141c940eb81d60e4a04bc00b0f4209243a480970fb203ae000823a812f002c3d0859b10ce16b40bc800b0f4205740d8824502be025c57a863501d605120e6c59b0b56219a0dbc16b03a105e600587a10476081400587a10f0209243a480010fb205e415882c50f7e1d942cd82050b8e06dc178860682f3002c3d0817910ca086c102859b10ce266c0e68860843705e40d7820500161e842cd886710ca1e0429881cd10c216ec2e5417980161e842cd886704921d240bc82930fb2002c3d0859b04b2219a0bcc8650016)))) (q (q (ReplayFast.packedGroup 6 0x59400f402b806600762cc801d01ca1e74019804f0f5a00f4026804b0f460a240b281810f4e00ac3cb84290a1e2b6410681168097165c019403d8066013c3d6801d01c21abc0b28051007a14140ad403d803a038435781d701ca00cc3ce804f0f5a059402881810f4e000c1f687a300561e5c21489570a1e1ba42ee8127039100ce10c800280530074072802900ed00b62d7800280570e4431c4029809e0c0c3d6401d80060a2c00bc5b502bd000e01580290826000c08c8080800700ac01484090826105401b80330006039c2008471002e270407481db005a028405c804b004e206442688870eda1ea4180817708920a0447986b10d52239c32788ab044204e400e803c802f00ac0738029082a252400b804b0d91005e01580e70802005c025c02b01ce03aa00bc04d002e11c401580290812104c20a80370066000c0738949004e206442688870602059414080950eda05dc47986a911561ac401e827101ee010201ec84d0e4a20043d489b701661124473858f0c9e088409c8137023a0a5c10a803c805300ac4df802b134e057c2d6802b0052039c4a4832d01c6012c0b0810d0226269c0af811901ba146404780a103be00dc0198003004e0ae44ab8a67143216542ef81af065e22243d681a110a100a601589bf0096077c0158161021a00a40fa80c5134e057c04285ad0571012e01580e7022a015c02889a703b6057c0258076806f00ac0738205134e076c0af80370a3201dc0be804b82d2046424f403780a2066c08a40338056024c03c80e70126166c0d885ad0fc100b60b0820501ce02dc04f83f102c610e407a83010261000e073894901260a84001802d0b421f8c08488c9050e1ddc0338141058a0d6c3ae402d8006024c03c40038542039c4a4802d052a0a8c15382a9054a00cc05f80d101d2000c35740338b421e2c12888c8805b00b402780190602168411d87c8805b039c4a4802d0f1e034404880e900062442016c301005a0adc02787ac805b039c17f82fd00ee25240058759020e046a015c10f01261f5c015841d05460a9c152879f0ec608743bf402b821600b408780330056075c0378329032e0cbc42a818110b2033c0a3402d8056075c031877f021e0c043de83290216215404987d7029621640d38ad1005a216c4ab81a4805b092c2748122805700cc0858855021e024c3eb805300962c14037802d03d607c412184db047e21640158157025e216a015c10f00962c140378033005a08fc42c81fb005607c4029810b012601a4181803680d300cc087804b160a07ec015806f005a07c40f5836d03be045a025c03300d207ec015810f00de057c0ed80530426042c049807b023e00dc42c850b037d00de407821310aa1f5c2b781210b36031c3cf8763009600dc080811680f7043c0b28073006601a4016810b10aa057c029832f024a216426e852d0976244c37685cb015d01a60af8053042600cc197810b10aa043c00280e1060201ec0b2830500a204d41c1813100d202ec4218347024a2164067814d01a502ee05d809e80d3042c002815f00a6084c0e9859b037d014e019832f0216215408780930fae1dfc0298301160a01ec0b283030f7a014412f8135070a0e8c034839b020a06a40d781e5038a0b942ca816b0f3e216c19a86d2826b00141a28b03069104161c283a300d205e2029c77f0066043c01681fb00a60e2c0b240538efe043c037805310b2057c019832f0216215406780af815e2172067c4dd0a52033a057c5a104ed014e0ce826110b616b40824033815e014c42c81d10065014e01985ad0126014c3fd877f0fae00cc0858855015e136c087815f025f0c043de81238a5a069c2a882b50d9a1b1433d88bb0626048c14781e880a7014c0af8063821e2c14037816506520e2c006868e80a716b4019c10f00660592025c203125e10aa019c0af10b6142c42c83c113c2203c0ab810b10aa043c04987d700a2018c3bf852d018e1d8c0c680330d7a244c47386c7040604040298595022e1e7c025885c806700cc28b879f0b4e210a063c13510b2166c2cc88430602034a031c05100e6216c2858859078227844078855001a061c1c581c700c600bc0638843051204ba0c3c05110b6142c42c880f10aa1a3c070812f10b61664421407b80f6043a097c5950b86217408a8391033502be0858855021e061c4078165060601cc028817109c2047c006825f025e07d434781af038a1e7c2d6885b0b32210c19980af016602dc3b1411f82e2043c0b2805100e6203c0858855023e16b442d81bd10b207f411b892a823f00140288073101e042c42a810f038221640fe811f03e907060cb81bd8b2a166442e88430722040404b85c482e318d40b84187830e057c01c8b05023f047c13b4187824e27840df410b837a015c0c380ca80f701ec08541bd8c6a061c07c41978b5a216a0c3c5ad0b2e216a087c0930fae013c42f40e9934e076c05b40d38f3e1ef43b188550efe02cc0744093812616b400ac01501ce0bcc118894901a60454087841501460ae200ac2f7002a024a063c0bb018e1a3a0bec057039a04520a2c17d109903a6155822a8127057c0cb8145032e024c0af81e700ea070407481bd0396269c17b81868383057c4d382f7003d01263d4881910e221343c4876d016601220c3c1ef0ad6069a0a2c23103d504b62d685af02be) (q (ReplayFast.packedGroup 6 0x1f6c29480a90fc20ccc2d785ad00161f5c08187910d76244c46286ed1372172c05082a1050e05040af89c0802b169c00a406f80e201bc360407b8446092403d80768073169c3c8402f807200ba03dc185005d01d60c8802e80e7085c0174071819200ba037c0bd005d01b6060802e8033178c00c406b86060062034c305003101962ae801880a304a400c404f852628aa002c59b0009005e00b87d4808f091c00140358b3e009e0058026802f005c2d28360802f005c032401b91762daa00bc01b002e00d4149819e806b013c00c8035033d006e03285ad00361d14027801902be0594582807300a2011c00686a480cb0074426401b803607e4149884700ca00cc03487bb0552266a034c04f00cf0c0400c406580161e74007c5ad001d018e0c1801880c3064c00c405d80161e8a02dc00b0029012600581f6802b00543d4403b82ea00ba01bc049005d00c657e805a805f0e240328061005e1d6c018875d00760c043b84031805e0bac3ad402f80621dbc01b80630e6200bc02e4063803a00b43b6403780c61dc401b873100020bdc3ae4037803a1db42d7803680c300bc3ae80010e6201843b5804f036e1dc2031c01d0b561db2030c01d0b5a1db202fc7530002213a02ec0010159007e423801f0fb5004e52e80130eb9003e09f800e806b084c01a405b8132003a02cc05f001d0036006800e80a7084c035404d9192003a025c21301b5012614f800e808f0e2c0074045842609ba021c13b001d01060e2800e80730b740074033806621fc52180390e9e0104425800105ee1f7a020c5a7014d00e6019812d10fd00ce2cd80a6805301143ce402582be055407d40218b5a00843a785ab03b21d52010c00b0e6a09d40058735040216ac3aa83010e6e0bdc39c82a902ca008439f85af0e8e002c39a85ad02be2704012815902561d2a012c23d01f500862d685ab0eaa16bc3a3816702be00840aa81650cc6270407d80250d95004600880278f3a00040144011804e136c00a87a90b561eb42d685af016a00cc3cb825300fa1014245817301e605ec3e680110d5e0e8424380cc806700543d484ef03b21e9a013c027002a16f43d44027802a1ea41498028803f00043a5401d8b36002c00ac0150f5a007c3cb801d08222d8200fc5b9002a1eb40138791003e035c019401f802a1eb42dc802700721e4200ac01f002a1cd200fc2f70b72007a01ec0010e69007e00d8790802b005400f8790802b16e400a401d8b7200f43c880270f5a010404b8b150002007439a403d807a1804566404180e21e5a01ec7970a1e17142f880d70f5a16c42d9879f00fa05bc1fc818b01da0e3c11940398b7201043d68b150b2e1e8c1c887a70c0200ce1ab85b1034900be0e1876d0b360e22015c2f70033006419e4029803e1cd2011c5a70f55005e00580d4801f003c0c7800b0ee6005c2d3877c804305540304017801e00b412b400f8f12166c07e4007801e001c17b81b8801f00140078750800f00143a88007001f006c3f040078012001c40c400982be055417a81e701fe1972003c357001221c412d80068013057c0ac80b103ce016407d4007800a1d44426800700121e241758281001e1ea40108017014202ac3b681e113d20abc4424021856200aa00bc7a906660f9431085a10dda2744442400f909a06cc15580d913960902004c1e70ade00240aa881902b209740af875100ea0e2c14582f7001e2704364816d037611b4043807f011606b42b5815307ee0fd400b821f0112174c2a38239074a08a200bc56f04c608bc3b682a105b20c7c442846b0ca6008a007c2f70041002612e815f0cc207cc4e081e700aa18d40a1400790fe05740af82b9065207f40f680431382001c3f08027110e073c04d8634800f05741228170800b001443f803302be057400a87e1004e221c4678164800b000c02580150fc200140218028800b003c00a87e1004e221c00183ed000a0c0c004803302be00e45828635000e1b22004c0150fc2009c1808886800f06d40524005802a1f84013888702ca000c1f6800f002e18d440c804d0f1200543f0824b0066057c07c817f03d621c426d808d010614b40028383000e0f741a18053005e007c05080de800f14b40268007002a1f8442681450b4e011c017801f027a0cbc0d9893104050016026803302be07ac04180150fc2009c443800307da005c31a81b5000e0024002884d028a0d02002c00500e600543f08027110e00cc0af83010266000c1f6800f002e18d40da80090f1203e4438852d009a07ac046881904960f7401e8053003e06cc024819100d9014e026817f09b6057c003800307da028c2d08287110a0a840d38551152500f60078789002a1f840ea83910057078444240178056000a007c00f002e00f2015c02b0459005e00180171609012e1f68b05037e057a007c0150fc2009c443806f001d00f6364804d002a1f84013888702ca05b40af8033800600ae1f681be801f003c0eb816d02c900a6005801f805201cc02787ad00060fb400f87a70b6a052a00fc0030056012c3d1801f0f3a00a40cd805100660864080859500ba045c3d5805b0f2d00ce02787ad0056000c04b8218803f007c2cc87a8803f16b400f80c30006027410c401f805604f40198051003e01dc07281890221007e181800307da007a019c02b027a045c0cd800307da) (ReplayFast.packedGroup 4 0x1ce407880170006007c3f1800f00c600cc27480710f9e00bc03081ff04d200641488791028201a403580770b5a009200cc01901e1003e00b80290fbe1f8c001801f005e018400e87cf0a1a06ac0ff800f04350076030853501e213b42d6801d02be06c4028843d02a20fd4035807a80531f8c009873901e2000c2b780710f9e00a41488791005e01840ff8269028216b40aa815f00d60112017c4e301e100a6078801f09d2000c00cc5bd0dae22ec0338052801f000c039807500321e5403285888007000c006c0490fc5000e01c8079001e007c00b800d01e216bc01480030e7100a62948234801f003c3ef4013947e03c2006c017003e00a4020802f050e00dc050806f03ae0a2c0778329002601ac18d800d0dda015431089b90f9d00a6014801701e21e4401f803b00622474021405980a20162018c0f100e21f3c02181cd00ae00c2014c029009b1f7c03c800f801e03c201bc06d050d00a600b80f1003e13a403c802f0b7a1b5c45d804d002701bc00980370f5d007e02e859b10e2007c3ed85ab0055007e2d3859b10e20c24016801e8033084400385ab00320204003401d801600a41998aa88033001c2d680630031001e00e8006810316b4028401982ba00640cc8169029101fe00e85ab000d01f600e802d000d00e6005803880e3))) (q (q (ReplayFast.packedGroup 3 0x60028011001e002c3d580010025003e0088005003200cc00780158b5a057400a40198022007c0028001002e002c29485a70031003e000800f002d0016002802d0041004e2d3801680231f8c01c8017009a01c43e780f1001b16bc2d681a30fad000e0158002800b016c2cd80050ea1000e006859f001a002c011800d0b4e004c001800b003e004400d86d68027004c001800b003e00342d380190a3e14a401980630b5a016200cc0110dae22ec4f780670f1d0056028815f029d004e006800f80160052006c003002e000403e8021002e00041a940038072003c0098003003e005c0068b570e71003e01c80490026) (ReplayFast.packedGroup 2 0x2003c195000100162d280008007168c000c07f0056000402480010b4200d4000c007000200540194001803e001c000800309d201f4002800b001a003c2d3805e801f13a412582bd009e0082006c04b07621cd2002c0070fc6002c3c885a7002e01c400687ce800300042cf8001000a168401340058092)) (q (ReplayFast.packedGroup 1 0xc00080570021000e0038003002e002c00940078012057c00681e7001e001c07d4013807a1e42000c047000100460658000801f02c4000400d82b2) (ReplayFast.packedGroup 0 0x1402d85ad000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2383842 : (runProg 6 (evenMask 217) (s2383842,get4 s2383842 0) p2383842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h44 h58 h59 h64 h84 h91 h92 h95 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2383842 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4097,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,(R (R Z2222 u105 105) u123 123),Z3308⟩,⟨⟨(R u71 Z362 71),Z4163,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1314 u58 58),Z2409,Z3651⟩,⟨(R Z570 u44 44),(R u95 (R u91 Z1592 91) 95),(R u84 Z2683 84),Z3903⟩,⟨Z785,(R u101 Z1890 101),Z2894,Z4010⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1120,Z2265,Z3337⟩,⟨Z440,Z1500,Z2475,Z3716⟩,⟨Z615,(R u95 Z1641 95),Z2754,Z3930⟩,⟨Z808,(R u101 Z1936 101),(R u122 (R u121 Z2979 121) 122),Z4027⟩⟩,⟨⟨⟨Z159,Z4131,Z159,Z159⟩,(R u95 (R u71 Z1175 71) 95),Z2332,Z3434⟩,⟨Z478,Z1518,(R (R Z2565 u49 49) u58 58),Z3801⟩,⟨Z698,Z1756,Z2794,Z3949⟩,⟨Z895,Z2031,(R u122 Z3090 122),Z4059⟩⟩,⟨⟨⟨Z284,Z4147,Z284,Z284⟩,(R u84 Z1221 84),Z2369,Z3564⟩,⟨(R u91 Z522 91),Z1546,Z2650,Z3864⟩,⟨(R u71 Z742 71),(R Z1843 u44 44),Z2839,Z3971⟩,⟨(R u91 Z958 91),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u95 Z3257 95),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,Z2253,Z3314⟩,⟨⟨(R u71 Z366 71),Z4167,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u95 (R u91 Z1384 91) 95),Z2418,Z3656⟩,⟨Z579,Z1606,Z2690,Z3909⟩,⟨Z791,(R u101 Z1896 101),Z2906,Z4014⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1125,Z2269,Z3353⟩,⟨Z452,Z1504,Z2484,Z3759⟩,⟨Z631,(R u37 (R u1 Z1672 1) 37),Z2764,Z3935⟩,⟨(R u65 Z843 65),Z1958,(R u122 Z2998 122),Z4031⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4135,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1196,Z2342,Z3451⟩,⟨Z483,Z1531,Z2594,Z3829⟩,⟨Z702,Z1763,Z2801,Z3953⟩,⟨(R u84 Z903 84),Z2051,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4063⟩⟩,⟨⟨⟨Z289,Z4151,Z289,Z289⟩,(R u84 Z1225 84),Z2376,Z3570⟩,⟨(R u91 Z531 91),Z1552,Z2658,Z3874⟩,⟨(R u95 (R u71 Z751 71) 95),Z1853,Z2855,Z3975⟩,⟨(R u84 Z1008 84),(R (R Z2143 u44 44) u58 58),Z3293,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1075 u69 69),Z2257,Z3319⟩,⟨(R u71 Z370 71),Z1410,Z2435,Z3665⟩,⟨(R Z595 u92 92),(R Z1627 u31 31),Z2694,Z3921⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z2910,Z4019⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1132 7),(R u37 Z2278 37),Z3382⟩,⟨Z456,Z1509,Z2541,Z3764⟩,⟨(R Z649 u69 69),Z1724,Z2768,Z3939⟩,⟨Z873,(R u101 (R u71 Z1988 71) 101),(R u59 (R u57 Z3010 57) 59),Z4051⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4139,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1203 u20 20),Z2353,Z3469⟩,⟨Z490,Z1536,(R (R Z2642 u113 113) u123 123),Z3854⟩,⟨(R u7 Z710 7),Z1813,Z2806,Z3957⟩,⟨Z909,Z2055,(R (R Z3184 u58 58) u64 64),Z4068⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4155,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1288,Z2382,Z3596⟩,⟨Z546,(R u95 Z1583 95),Z2674,Z3878⟩,⟨Z768,Z1865,Z2869,Z3979⟩,⟨(R (R u84 Z1020 84) u92 92),Z2201,Z3297,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1100,Z2261,Z3327⟩,⟨(R u65 Z415 65),(R (R (R Z1470 u25 25) u31 31) u61 61),(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z599,(R (R Z1631 u31 31) u64 64),(R u101 Z2729 101),Z3925⟩,⟨Z801,(R u37 Z1915 37),(R u122 (R u121 Z2975 121) 122),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4127,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u101 Z2317 101),Z3390⟩,⟨Z469,Z1513,Z2560,Z3780⟩,⟨Z678,Z1732,Z2786,Z3945⟩,⟨(R Z887 u20 20),Z2011,Z3052,Z4055⟩⟩,⟨⟨⟨Z189,Z4143,Z189,Z189⟩,(R u84 Z1213 84),Z2365,Z3531⟩,⟨Z494,Z1541,(R (R Z2646 u113 113) u123 123),Z3860⟩,⟨(R u71 Z733 71),Z1831,Z2815,Z3962⟩,⟨(R u84 Z947 84),Z2059,Z3211,Z4072⟩⟩,⟨⟨⟨Z334,Z4159,Z334,Z334⟩,(R (R Z1310 u25 25) u58 58),Z2388,Z3616⟩,⟨Z563,(R u95 Z1588 95),Z2679,Z3885⟩,⟨Z775,Z1869,Z2882,Z4005⟩,⟨Z1024,(R (R Z2217 u105 105) u123 123),Z3303,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4098,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,Z2250,Z3309⟩,⟨⟨(R u71 Z363 71),Z4164,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u122 Z1332 122),Z2411,Z3652⟩,⟨(R Z571 u44 44),(R u95 (R u91 Z1597 91) 95),(R u84 Z2686 84),Z3904⟩,⟨Z787,(R u101 Z1891 101),Z2896,Z4011⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1122,Z2266,Z3339⟩,⟨Z443,Z1501,Z2481,Z3745⟩,⟨(R Z621 u5 5),(R u95 Z1642 95),Z2755,Z3932⟩,⟨Z811,(R u101 Z1937 101),(R u122 (R u121 Z2980 121) 122),Z4028⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4132,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1182,Z2335,Z3437⟩,⟨Z479,Z1519,(R (R Z2566 u49 49) u58 58),Z3823⟩,⟨Z699,Z1759,Z2795,Z3950⟩,⟨Z897,Z2033,(R u122 Z3092 122),Z4060⟩⟩,⟨⟨⟨Z285,Z4148,Z285,Z285⟩,Z1222,Z2370,Z3566⟩,⟨Z523,Z1548,Z2652,Z3866⟩,⟨(R u95 (R u71 Z745 71) 95),(R Z1844 u44 44),Z2841,Z3972⟩,⟨(R u84 Z999 84),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3258 u123 123) u125 125),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1056,Z2254,Z3316⟩,⟨(R u71 Z367 71),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2420,Z3658⟩,⟨Z581,Z1617,(R u84 Z2691 84),Z3910⟩,⟨Z794,(R u101 Z1898 101),Z2907,Z4015⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1126,Z2271,Z3372⟩,⟨Z453,Z1505,Z2485,Z3760⟩,⟨Z632,(R u101 (R u65 Z1692 65) 101),Z2765,Z3936⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1962 7) 37),(R u59 (R u57 Z3000 57) 59),Z4032⟩⟩,⟨⟨⟨Z180,Z4136,Z180,Z180⟩,Z1197,Z2345,Z3454⟩,⟨Z485,Z1532,(R Z2617 u49 49),Z3830⟩,⟨Z704,Z1765,Z2802,Z3954⟩,⟨(R u84 Z904 84),Z2052,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4064⟩⟩,⟨⟨⟨Z290,Z4152,Z290,Z290⟩,(R u84 Z1226 84),Z2378,Z3589⟩,⟨(R u91 Z535 91),(R u95 (R u91 Z1580 91) 95),Z2659,Z3875⟩,⟨Z758,Z1854,Z2856,Z3976⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2165 u105 105),Z3294,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4108,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1076,Z2258,Z3321⟩,⟨Z386,Z1413,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R Z596 u92 92),(R (R Z1628 u31 31) u64 64),Z2700,Z3922⟩,⟨Z798,(R u37 Z1910 37),Z2911,Z4020⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4124,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1139 7),(R u37 Z2285 37),Z3384⟩,⟨Z459,Z1510,Z2553,Z3775⟩,⟨(R Z651 u69 69),Z1726,Z2770,Z3941⟩,⟨Z882,(R u101 (R u71 Z1997 71) 101),(R u59 (R u57 Z3011 57) 59),Z4052⟩⟩,⟨⟨⟨Z185,Z4140,Z185,Z185⟩,(R u84 Z1209 84),Z2356,Z3488⟩,⟨Z491,Z1537,(R Z2643 u113 113),Z3857⟩,⟨(R u7 Z716 7),Z1814,Z2808,Z3958⟩,⟨Z915,Z2056,(R u122 Z3195 122),Z4069⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4156,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1299,Z2383,Z3613⟩,⟨Z557,(R u95 (R u91 Z1584 91) 95),Z2676,Z3879⟩,⟨Z770,Z1866,Z2875,Z3999⟩,⟨(R (R u84 Z1021 84) u92 92),Z2203,Z3298,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1102,Z2262,Z3328⟩,⟨(R u65 Z418 65),(R (R (R Z1473 u25 25) u31 31) u61 61),Z2463,Z3712⟩,⟨Z602,(R Z1632 u64 64),(R u101 Z2736 101),Z3926⟩,⟨Z802,(R u101 Z1932 101),(R u122 (R u121 Z2976 121) 122),Z4024⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4128,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u95 (R u71 Z1169 71) 95),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨Z470,Z1514,(R (R Z2562 u49 49) u58 58),Z3782⟩,⟨Z687,Z1749,Z2788,Z3946⟩,⟨(R u84 Z891 84),Z2025,(R u59 Z3061 59),Z4056⟩⟩,⟨⟨⟨Z247,Z4144,Z247,Z247⟩,(R u84 Z1215 84),Z2366,Z3534⟩,⟨Z497,Z1542,Z2647,Z3861⟩,⟨(R u71 Z736 71),Z1834,Z2833,Z3964⟩,⟨(R u91 (R u84 Z948 84) 91),Z2061,(R (R (R Z3235 u31 31) u61 61) u64 64),Z4073⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1311 u25 25) u58 58),Z2389,Z3619⟩,⟨Z567,(R u95 Z1589 95),(R u84 Z2680 84),Z3886⟩,⟨Z777,Z1870,(R Z2885 u64 64),Z4007⟩,⟨Z1025,(R Z2218 u105 105),Z3304,Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z2251,Z3310⟩,⟨⟨(R u71 Z364 71),Z4165,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u122 Z1334 122),Z2414,Z3653⟩,⟨(R Z572 u44 44),(R u95 (R u91 Z1598 91) 95),(R u84 Z2688 84),Z3907⟩,⟨Z788,(R u101 Z1892 101),Z2897,Z4012⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1123,Z2267,Z3351⟩,⟨Z444,Z1502,Z2482,Z3756⟩,⟨Z626,(R Z1658 u92 92),Z2758,Z3933⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),(R u122 (R u121 Z2981 121) 122),Z4029⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4133,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1184,Z2340,Z3439⟩,⟨Z480,Z1520,(R Z2567 u58 58),Z3827⟩,⟨Z700,Z1761,Z2799,Z3951⟩,⟨(R u84 Z901 84),Z2034,(R (R Z3103 u92 92) u123 123),Z4061⟩⟩,⟨⟨⟨Z287,Z4149,Z287,Z287⟩,Z1223,Z2371,Z3568⟩,⟨(R u91 Z525 91),Z1549,Z2653,Z3868⟩,⟨(R u71 Z746 71),Z1845,Z2843,Z3973⟩,⟨(R u84 Z1000 84),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3291,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,Z2255,Z3317⟩,⟨(R u71 Z368 71),Z1406,Z2424,Z3661⟩,⟨Z583,Z1620,(R u84 Z2692 84),Z3918⟩,⟨Z795,(R u101 Z1899 101),Z2908,Z4016⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1127,Z2275,Z3373⟩,⟨Z454,Z1506,Z2486,Z3762⟩,⟨Z635,(R u101 (R u65 Z1698 65) 101),Z2766,Z3937⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1971 7) 37),(R u59 (R u57 Z3001 57) 59),Z4033⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4137,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1198,Z2346,Z3456⟩,⟨Z488,Z1534,Z2626,Z3832⟩,⟨Z705,Z1791,Z2804,Z3955⟩,⟨(R u84 Z905 84),Z2053,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4066⟩⟩,⟨⟨⟨Z291,Z4153,Z291,Z291⟩,(R u84 Z1227 84),Z2380,Z3593⟩,⟨(R u91 Z538 91),(R u95 Z1581 95),Z2661,Z3876⟩,⟨Z759,Z1858,Z2858,Z3977⟩,⟨(R (R u84 Z1018 84) u92 92),Z2170,Z3295,Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4109,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1082,Z2259,Z3322⟩,⟨Z387,Z1447,(R (R Z2458 u44 44) u64 64),Z3689⟩,⟨(R Z597 u92 92),(R (R Z1629 u31 31) u64 64),(R u37 Z2710 37),Z3923⟩,⟨Z799,(R u37 Z1912 37),(R u122 (R u121 Z2973 121) 122),Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4125,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u95 (R u71 Z1163 71) 95),(R u101 Z2304 101),Z3385⟩,⟨Z460,Z1511,Z2554,Z3776⟩,⟨Z652,Z1728,Z2771,Z3942⟩,⟨Z884,(R u101 (R u71 Z1999 71) 101),(R u59 (R u57 Z3013 57) 59),Z4053⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4141,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1210,Z2358,Z3495⟩,⟨Z492,Z1538,(R (R Z2644 u113 113) u123 123),Z3858⟩,⟨(R u7 Z720 7),Z1817,Z2811,Z3959⟩,⟨Z917,Z2057,Z3198,Z4070⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4157,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1300,Z2385,Z3614⟩,⟨Z558,(R u95 (R u91 Z1585 91) 95),(R u84 Z2677 84),Z3880⟩,⟨Z771,Z1867,(R Z2880 u64 64),Z4001⟩,⟨(R (R u84 Z1022 84) u92 92),Z2205,Z3299,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4113,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1109,Z2263,Z3331⟩,⟨(R u65 Z424 65),(R u95 Z1487 95),Z2469,Z3713⟩,⟨Z605,(R u95 Z1634 95),(R u101 Z2742 101),Z3927⟩,⟨Z803,(R u101 Z1933 101),(R u122 (R u121 Z2977 121) 122),Z4025⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4129,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u95 (R u71 Z1172 71) 95),Z2329,Z3427⟩,⟨Z472,Z1515,(R (R Z2563 u49 49) u58 58),Z3783⟩,⟨Z689,Z1751,Z2792,Z3947⟩,⟨(R u84 Z892 84),Z2028,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4057⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4145,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1219 84),Z2367,Z3545⟩,⟨Z500,Z1543,Z2648,Z3862⟩,⟨(R u95 (R u71 Z739 71) 95),(R Z1839 u44 44),Z2834,Z3965⟩,⟨(R u84 Z950 84),Z2117,(R u95 Z3246 95),Z4074⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1312 u25 25) u58 58),Z2392,Z3620⟩,⟨(R Z568 u44 44),(R u95 (R u91 Z1590 91) 95),Z2681,Z3895⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z2887,Z4008⟩,⟨Z1028,(R (R Z2219 u105 105) u123 123),Z3306,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1050,Z2252,Z3311⟩,⟨⟨(R u71 Z365 71),Z4166,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1335 u89 89) u92 92),Z2415,Z3654⟩,⟨Z576,(R u95 Z1603 95),(R u84 Z2689 84),Z3908⟩,⟨Z790,(R u101 Z1895 101),Z2899,Z4013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1124,Z2268,Z3352⟩,⟨Z450,Z1503,Z2483,Z3757⟩,⟨Z629,(R u37 (R u1 Z1666 1) 37),Z2762,Z3934⟩,⟨(R u65 Z840 65),Z1957,(R u122 (R u121 Z2982 121) 122),Z4030⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,Z1191,Z2341,Z3449⟩,⟨Z481,Z1529,(R Z2590 u113 113),Z3828⟩,⟨Z701,Z1762,Z2800,Z3952⟩,⟨(R u84 Z902 84),Z2035,Z3158,Z4062⟩⟩,⟨⟨⟨Z288,Z4150,Z288,Z288⟩,Z1224,Z2375,Z3569⟩,⟨(R u91 Z529 91),Z1550,Z2655,Z3873⟩,⟨(R u95 (R u71 Z748 71) 95),Z1852,Z2850,Z3974⟩,⟨(R u84 Z1002 84),(R (R Z2142 u41 41) u58 58),Z3292,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1073 u69 69),Z2256,Z3318⟩,⟨(R u71 Z369 71),Z1407,Z2432,Z3663⟩,⟨(R Z593 u92 92),Z1623,(R u84 Z2693 84),Z3920⟩,⟨Z796,(R u101 Z1901 101),Z2909,Z4018⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,Z1128,Z2276,Z3375⟩,⟨Z455,Z1507,Z2487,Z3763⟩,⟨(R Z647 u69 69),Z1712,Z2767,Z3938⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),(R u59 (R u57 Z3002 57) 59),Z4050⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4138,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1202,Z2348,Z3458⟩,⟨Z489,Z1535,(R (R Z2641 u113 113) u123 123),Z3853⟩,⟨(R u7 Z707 7),Z1799,Z2805,Z3956⟩,⟨(R u84 Z906 84),Z2054,(R (R Z3183 u58 58) u61 61),Z4067⟩⟩,⟨⟨⟨Z293,Z4154,Z293,Z293⟩,Z1232,Z2381,Z3594⟩,⟨Z541,(R u95 Z1582 95),Z2664,Z3877⟩,⟨Z764,Z1862,Z2859,Z3978⟩,⟨(R u84 Z1019 84),(R (R Z2192 u41 41) u44 44),Z3296,Z4087⟩⟩⟩,⟨⟨⟨⟨Z35,Z4110,Z35,Z35⟩,Z1098,Z2260,Z3325⟩,⟨(R u1 Z392 1),(R (R (R Z1469 u25 25) u31 31) u61 61),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨(R Z598 u92 92),(R (R Z1630 u31 31) u64 64),(R (R Z2722 u49 49) u61 61),Z3924⟩,⟨Z800,(R u37 Z1913 37),(R u122 (R u121 Z2974 121) 122),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4126,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),(R u101 Z2311 101),Z3386⟩,⟨Z467,Z1512,Z2557,Z3778⟩,⟨Z675,Z1729,Z2783,Z3944⟩,⟨(R Z885 u20 20),(R u101 (R u71 Z2000 71) 101),(R u59 (R Z3024 u27 27) 59),Z4054⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4142,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1212,Z2359,Z3530⟩,⟨Z493,Z1540,(R Z2645 u123 123),Z3859⟩,⟨(R u7 Z723 7),Z1818,Z2813,Z3961⟩,⟨(R u91 (R u84 Z945 84) 91),Z2058,(R Z3208 u125 125),Z4071⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4158,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1302,Z2386,Z3615⟩,⟨Z560,(R u95 (R u91 Z1586 91) 95),Z2678,Z3881⟩,⟨Z774,Z1868,(R Z2881 u64 64),Z4002⟩,⟨Z1023,Z2214,Z3301,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1111,Z2264,Z3333⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1498 u89 89) u125 125),Z2473,Z3715⟩,⟨Z609,(R u95 Z1636 95),Z2753,Z3929⟩,⟨Z804,(R u101 Z1934 101),(R u122 (R u121 Z2978 121) 122),Z4026⟩⟩,⟨⟨⟨Z141,Z4130,Z141,Z141⟩,(R u71 Z1174 71),Z2330,Z3433⟩,⟨Z477,Z1516,(R Z2564 u49 49),Z3784⟩,⟨Z696,Z1753,Z2793,Z3948⟩,⟨(R u84 Z894 84),Z2030,(R u122 Z3089 122),Z4058⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4146,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1220 84),Z2368,Z3563⟩,⟨(R Z519 u27 27),Z1545,Z2649,Z3863⟩,⟨(R u71 Z740 71),(R Z1842 u44 44),Z2837,Z3968⟩,⟨(R u91 (R u84 Z952 84) 91),Z2135,(R u95 Z3247 95),Z4075⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4162,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1313 u25 25) u58 58),Z2408,Z3645⟩,⟨(R Z569 u44 44),(R u95 (R u91 Z1591 91) 95),(R u84 Z2682 84),Z3896⟩,⟨Z779,(R u101 Z1889 101),Z2888,Z4009⟩,⟨Z1032,(R (R Z2220 u105 105) u123 123),Z3307,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2383842 ok2383842)
