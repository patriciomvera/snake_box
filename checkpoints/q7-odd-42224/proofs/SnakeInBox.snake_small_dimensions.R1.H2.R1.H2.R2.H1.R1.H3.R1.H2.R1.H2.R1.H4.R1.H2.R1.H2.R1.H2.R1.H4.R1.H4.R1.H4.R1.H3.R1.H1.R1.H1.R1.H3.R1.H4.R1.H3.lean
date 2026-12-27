import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131951865233436) (lf 286739) (lf 286739)) (lf 96768164659336) (lf 745551) (lf 1657386792662171696)) (node (node (lf 1302663) (lf 13087801408) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 121510330671253) (lf 141304359002337)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3293511)) (node (lf 123705863954585) (lf 1581121) (lf 1071984270166769830) (lf 11543085063))) (node (node (node (lf 11074084997) (lf 131952938975276) (lf 11074084997) (lf 11074084997)) (lf 102816082649251) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 14027202705) (lf 1695939) (lf 14027202705) (lf 14027202705)) (lf 8855301943827497320592) (lf 794711) (lf 3293443)) (node (node (lf 10404369013426501148690) (lf 138553901154406) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557187741) (lf 122610245099679) (lf 3244383)) (node (lf 2886000675) (lf 1153027620231151776) (lf 16040943787) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 131953475846196) (lf 84122371432581) (lf 84122371432581)) (lf 130303739125901) (lf 1827023) (lf 138553767657652)) (node (node (lf 117108525670547) (lf 13893173320) (lf 117108525670547) (lf 117108525670547)) (lf 3691405351) (lf 104576584825608357357961242) (lf 3522845)) (node (lf 121506572181645) (lf 9298023808193998979228) (lf 123709890896033) (lf 3260783)) (node (lf 125905692565667) (lf 55530505150469) (lf 139104396091597) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 138550679928886) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 132505178546321) (lf 139104127525053)) (node (node (lf 1237015) (lf 15302516836) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 139103322218715) (lf 3473717)) (node (lf 12819095707) (lf 106115691372719) (lf 1603336999258325028) (lf 3391869)) (node (lf 11745419427) (lf 127008023060679) (lf 140203907735787) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (lf 127555161342088) (lf 1679555) (lf 141303419363565)) (node (node (lf 927837191354318982) (lf 116561118134336) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460911) (lf 5839151175) (lf 141304358772929)) (node (node (lf 720660063086346376) (lf 138552827412566) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221977645) (lf 69825498701915) (lf 3244363)) (node (lf 123705863938201) (lf 4362575921) (lf 15638257893) (lf 12214255623))) (node (node (node (lf 13221601413) (lf 102266661453876) (lf 13221601413) (lf 13221601413)) (lf 1053937981860438178) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 794709) (lf 3482023)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 139100906021045) (lf 9371954918371161129118) (lf 3342687)) (node (lf 93469629776035) (lf 565315) (lf 68726792478765) (lf 15033491552))) (node (node (node (lf 13490004101) (lf 105565330604086) (lf 13490004101) (lf 13490004101)) (lf 130304812884109) (lf 62128917192781) (lf 8389615675)) (node (node (lf 117108525703317) (lf 125357748158536) (lf 117108525703317) (lf 117108525703317)) (lf 104465886920854) (lf 122060556427418) (lf 3211559)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 1153045214564941984) (lf 3408241)) (node (lf 12148056197) (lf 117111747322053) (lf 9298240007368016167116) (lf 10201096216))) (node (node (node (lf 918820095555379332) (lf 109963645616186) (lf 918820095555379332) (lf 918820095555379332)) (lf 12819226795) (lf 8855378520966094717072) (lf 1720444884832075870)) (node (node (lf 118207768879251) (lf 16107823216) (lf 118207768879251) (lf 118207768879251)) (lf 104466222637226) (lf 123709890928845) (lf 3359035)) (node (lf 14966841503) (lf 140200686117023) (lf 15369543845) (lf 3506557)) (node (lf 15503581351) (lf 1646665) (lf 140203907735727) (lf 102265050841116)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 32438613270563) (lf 1925327) (lf 132507191877809)) (node (node (lf 9731940489) (lf 126456722931776) (lf 9731940489) (lf 9731940489)) (lf 11879686289) (lf 14899929238) (lf 141303419248833)) (node (node (lf 87971199090824) (lf 131956428636256) (lf 87971199090824) (lf 87971199090824)) (lf 68723839311917) (lf 105784551419033653416149022) (lf 3178833)) (node (lf 106113677861009) (lf 141300197744829) (lf 132506789388489) (lf 12886007872))) (node (node (node (lf 7231862348606289805445) (lf 109963242962996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 33538393350181) (lf 15906480269) (lf 811059)) (node (node (lf 1220629) (lf 15435874371) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 6510157849) (lf 3244303)) (node (lf 981886983952629915) (lf 139101174472885) (lf 6510338129) (lf 3391845)) (node (lf 55528894341157) (lf 1614019) (lf 68726792429645) (lf 15436144742))) (node (node (node (lf 13490135177) (lf 12214460470) (lf 13490135177) (lf 13490135177)) (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 2072701)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (lf 104465886920854) (lf 68725718605853) (lf 3244331)) (node (lf 8117414157133615890572) (lf 69823216705567) (lf 6913040483) (lf 3359091)) (node (lf 125906229502117) (lf 117111478853765) (lf 1957999) (lf 13892780056))) (node (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 16040583343) (lf 5704933395) (lf 141304358756543)) (node (node (lf 118209782145171) (lf 17047347326) (lf 118209782145171) (lf 118209782145171)) (lf 104466155389082) (lf 123709890863261) (lf 3277119)) (node (lf 35736342732817) (lf 140200551866543) (lf 1612349146651181094) (lf 3408255)) (node (lf 8486322024707295297670) (lf 114912455598217) (lf 140203773452463) (lf 109961632350236)))) (node (node (node (node (lf 1089541) (lf 117659287601196) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 1053962173398220994) (lf 141303419347153)) (node (node (lf 11879456905) (lf 13422362691) (lf 11879456905) (lf 11879456905)) (lf 12953460881) (lf 6510272597) (lf 3187075)) (node (node (lf 32437539397651) (lf 131956697071716) (lf 32437539397651) (lf 32437539397651)) (lf 68723570810909) (lf 140202833862871) (lf 3342675)) (node (lf 7084274890716363292816) (lf 141300197728417) (lf 1080992019110461640) (lf 1695751))) (node (node (node (lf 1122439) (lf 117659824472116) (lf 1122439) (lf 1122439)) (lf 130304007577771) (lf 778319) (lf 2072757)) (node (node (lf 86321931657363) (lf 16912449603) (lf 86321931657363) (lf 86321931657363)) (lf 12685058197) (lf 6241869907) (lf 3424531)) (node (lf 85837127663781805736230924) (lf 103915996946589) (lf 123710025212065) (lf 3408231)) (node (lf 11611185315) (lf 55531042054213) (lf 139104396091627) (lf 16912539772))) (node (node (node (lf 24740957888517) (lf 123157516910646) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 132506252353741) (lf 14020088513050138345532)) (node (node (lf 7822230220957885309074) (lf 14362992726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362510361) (lf 68725718556749) (lf 3178801)) (node (lf 10805829783) (lf 106115691405495) (lf 6913024035) (lf 3449251)) (node (lf 56628540137507) (lf 8412670172895966150788) (lf 62129856897071) (lf 125354526933016))) (node (node (node (lf 1187975) (lf 131953878499386) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 5704933445) (lf 140754602934462)) (node (node (lf 7896026205551489900678) (lf 126458065109076) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35738222026781) (lf 139103053717661) (lf 3547567)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 130857454854342) (lf 10200743943)) (node (lf 11879620745) (lf 1044949476249747592) (lf 9372022478413690945710) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127555161342116) (lf 876623) (lf 1657386792661942320)) (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (lf 11215908654132681342992) (lf 14832803989) (lf 141304359002305)) (node (node (lf 88520954929289) (lf 125358687682646) (lf 88520954929289) (lf 88520954929289)) (lf 33539064438813) (lf 9298154428528259072156) (lf 3342663)) (node (lf 123708011454623) (lf 4362592317) (lf 130857387475110) (lf 11543830572))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (lf 129205167055019) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 14227767363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 712777) (lf 3326211)) (node (node (lf 102815008792731) (lf 139653412798566) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 140202699612319) (lf 3277151)) (node (lf 11208532131) (lf 9445602264933595480224) (lf 130857723322538) (lf 14362001415))) (node (node (node (lf 9731907717) (lf 138550545711156) (lf 9731907717) (lf 9731907717)) (lf 130304007577765) (lf 1958095) (lf 8523849851)) (node (node (lf 117110136283283) (lf 116561655005256) (lf 117110136283283) (lf 117110136283283)) (lf 4228309031) (lf 14967087323) (lf 3277089)) (node (lf 121508719730837) (lf 1564735) (lf 141302345474209) (lf 3285391)) (node (lf 12148121765) (lf 55531042021381) (lf 139104396091565) (lf 100065759117336))) (node (node (node (lf 112711552868493) (lf 139650191573046) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 132506252353681) (lf 1153060608667254972)) (node (node (lf 84023517438318590189256710) (lf 15435874383) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 3522869)) (node (lf 14966579355) (lf 106115691372703) (lf 1603340847750348836) (lf 3416479)) (node (lf 12282290339) (lf 7896134315035445444742) (lf 132507192090799) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (lf 127555161325704) (lf 1794253) (lf 132507192107217)) (node (node (lf 1187857) (lf 117660629778496) (lf 1187857) (lf 1187857)) (lf 16174686383) (lf 122609976533143) (lf 141304224686305)) (node (node (lf 87971199107220) (lf 139652339056726) (lf 87971199107220) (lf 87971199107220)) (lf 35738221977629) (lf 69825498701911) (lf 3342667)) (node (lf 106113677893777) (lf 11806208975238779502624) (lf 132506789404873) (lf 12214919222))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430763) (lf 13758931085) (lf 1007715)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 696393) (lf 3547567)) (node (lf 120407194820755) (lf 103916399599773) (lf 9371950412022486253726) (lf 3490145)) (node (lf 1351717) (lf 581699) (lf 68727060930661) (lf 15301640199))) (node (node (node (lf 10268844169) (lf 12214362166) (lf 10268844169) (lf 10268844169)) (lf 6936768500368374268044) (lf 62127843418129) (lf 8523833451)) (node (node (lf 99516071190661) (lf 126457259802696) (lf 99516071190661) (lf 99516071190661)) (lf 12752183462) (lf 1810525) (lf 3227943)) (node (lf 8117414157133615939732) (lf 69823350956063) (lf 9445746397716005126304) (lf 3441009)) (node (lf 15369412773) (lf 125907840344261) (lf 9298240007368016167084) (lf 13087473688))) (node (node (node (lf 918828891648401540) (lf 12482895930) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452267) (lf 8855446076609906966672) (lf 1720444884832075838)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 104466222637210) (lf 139103322218709) (lf 3391803)) (node (lf 1318945) (lf 105015911309487) (lf 1062977070777794724) (lf 3539325)) (node (lf 15503646887) (lf 4899528773) (lf 140203773485287) (lf 105563585773596)))) (node (node (node (node (lf 1597587) (lf 11543371820) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 1794243) (lf 141303419347177)) (node (node (lf 10805715085) (lf 131954281152576) (lf 10805715085) (lf 10805715085)) (lf 16174686381) (lf 14430027926) (lf 1157564759124345056)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 123710025195735) (lf 3244369)) (node (lf 123705863905425) (lf 141300197744817) (lf 16175145189) (lf 13422362631))) (node (node (node (lf 188423) (lf 12080242740) (lf 188423) (lf 188423)) (lf 59927477755949) (lf 1695823) (lf 1666398938913718322)) (node (node (lf 29139004497941) (lf 15436636262) (lf 29139004497941) (lf 29139004497941)) (lf 11363464594523139899412) (lf 794649) (lf 3260687)) (node (lf 981886983952621714) (lf 106115557073053) (lf 12986944728738600452128) (lf 3424613)) (node (lf 55528357404677) (lf 1630403) (lf 68726792429613) (lf 16107044871))) (node (node (node (lf 7379382255801213173892) (lf 13893025846) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 1711436586065690716)) (node (node (lf 117108525670533) (lf 14227767375) (lf 117108525670533) (lf 117108525670533)) (lf 450613) (lf 68725987057749) (lf 3309867)) (node (lf 6375596059) (lf 69823216672815) (lf 7181475939) (lf 3391859)) (node (lf 125905692565637) (lf 125907571875973) (lf 62129856929895) (lf 116558433779736))) (node (node (node (lf 647199) (lf 123157785346106) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 6107619411) (lf 140203773386943)) (node (node (lf 118209782210711) (lf 117661971955796) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 139103322218653) (lf 3350935)) (node (lf 53328528777233) (lf 140200551866527) (lf 1612345298024710182) (lf 3441023)) (node (lf 15637733541) (lf 1044949476249747652) (lf 9372026984762366017742) (lf 10469629980)))) (node (node (node (node (lf 4630814725) (lf 123156845821996) (lf 4630814725) (lf 4630814725)) (lf 102815948431523) (lf 5436448837) (lf 141303419347121)) (node (node (lf 14026940553) (lf 13423370312) (lf 14026940553) (lf 14026940553)) (lf 16174817457) (lf 5839167561) (lf 3195139)) (node (node (lf 50029725442067) (lf 138553766936676) (lf 50029725442067) (lf 50029725442067)) (lf 68723570745373) (lf 123710025162911) (lf 3424597)) (node (lf 1335331) (lf 141300197630113) (lf 7449960491) (lf 1105999))) (node (node (node (lf 1237127) (lf 123157382692916) (lf 1237127) (lf 1237127)) (lf 95119232770189) (lf 909391) (lf 1876181)) (node (node (lf 99516071190675) (lf 16913031292) (lf 99516071190675) (lf 99516071190675)) (lf 12148056213) (lf 6241869851) (lf 3227927)) (node (lf 103914654638235) (lf 139100905971885) (lf 123710025113761) (lf 3424615)) (node (lf 12148056227) (lf 55530236715013) (lf 132507057873069) (lf 17046757502))) (node (node (node (lf 42334217805837) (lf 125356540198966) (lf 42334217805837) (lf 42334217805837)) (lf 3154468903) (lf 132505178579089) (lf 1711436585126035516)) (node (node (lf 7822230218758660702340) (lf 15033172047) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 532533) (lf 68725718556701) (lf 3326257)) (node (lf 12819112095) (lf 106115691405487) (lf 1876069) (lf 3187075)) (node (lf 56628540203047) (lf 1630279) (lf 69826572574767) (lf 126454038577176))) (node (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 35737416605713) (lf 6241820741) (lf 1153061708313116862)) (node (node (lf 7896026205551422750854) (lf 131955623329876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 68723839311931) (lf 9298167940976811344076) (lf 3227973)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 130857454854310) (lf 10201653272)) (node (lf 15637815461) (lf 1044949476249731208) (lf 1974385) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 1044931881714614408) (lf 12175328519692063703106) (lf 1657386792527724592)) (node (node (lf 1695903) (lf 12885549120) (lf 1695903) (lf 1695903)) (lf 11879702701) (lf 120960574849172) (lf 141304358904033)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 68723570860077) (lf 9298167940976408625308) (lf 3162443)) (node (lf 88521223381137) (lf 4362592305) (lf 132506789404901) (lf 12080021511))) (node (node (node (lf 10000375941) (lf 139649520484396) (lf 10000375941) (lf 10000375941)) (lf 129205167022243) (lf 14027432077) (lf 9445818464107209818288)) (node (node (lf 1812127763) (lf 14228676692) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 712729) (lf 3350935)) (node (node (lf 102814874558611) (lf 138554572243056) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 140202699579551) (lf 3293535)) (node (lf 11476967587) (lf 1153027620231053472) (lf 1941613) (lf 14362402902))) (node (node (node (lf 10268778629) (lf 139650057355316) (lf 10268778629) (lf 10268778629)) (lf 130304812884133) (lf 1712209) (lf 8389615723)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 11437260579116744491030) (lf 14832853147) (lf 3309861)) (node (lf 121508719730829) (lf 69823350956091) (lf 1153045214564942032) (lf 3309935)) (node (lf 11611185285) (lf 97926090784102505085681668) (lf 132507057627309) (lf 102264782405656))) (node (node (node (lf 95118293049477) (lf 105565599039546) (lf 95118293049477) (lf 95118293049477)) (lf 16040468655) (lf 8855446076609906966728) (lf 2089087)) (node (node (lf 87421443301523) (lf 15436734566) (lf 87421443301523) (lf 87421443301523)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 3359031)) (node (lf 12819095703) (lf 140200686117047) (lf 15906676901) (lf 3441021)) (node (lf 15503515811) (lf 8486430125394151096454) (lf 140203907735783) (lf 98966515908636)))) (node (node (node (node (lf 1204359) (lf 105564659515436) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 1925325) (lf 132507192107185)) (node (node (lf 5436088337) (lf 123158187999296) (lf 5436088337) (lf 5436088337)) (lf 132504104607919) (lf 14899929286) (lf 141304224686273)) (node (node (lf 84122707067016) (lf 125359358771296) (lf 84122707067016) (lf 84122707067016)) (lf 68723839311925) (lf 69825498701855) (lf 3457357)) (node (lf 123705863938193) (lf 106115691421873) (lf 16175145191) (lf 12483354682))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 1053944579064422562) (lf 15906611405) (lf 1007667)) (node (node (lf 10403111059) (lf 15301640259) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 696345) (lf 3162383)) (node (lf 837756402579759250) (lf 106115557138605) (lf 1843297) (lf 3514795)) (node (lf 55528357404707) (lf 680003) (lf 62129722662957) (lf 15301927012))) (node (node (node (lf 110511187435657) (lf 13087719478) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488486564) (lf 62127843385361) (lf 8523833435)) (node (node (lf 117108257235077) (lf 131954818023496) (lf 117108257235077) (lf 117108257235077)) (lf 12752183446) (lf 68725987057755) (lf 3309863)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 1153045214564843680) (lf 3457393)) (node (lf 15369281669) (lf 112713432342661) (lf 9298226494919463764140) (lf 109961363914776))) (node (node (node (lf 918828892453732493) (lf 13893058618) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819226791) (lf 5839167571) (lf 1720444884831944766)) (node (node (lf 118208171548823) (lf 16913129596) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 123709890928797) (lf 3440955)) (node (lf 35736342749213) (lf 105015911309471) (lf 1892455) (lf 3359103)) (node (lf 127005875298467) (lf 5436416069) (lf 131407411994799) (lf 10469531676)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 1925315) (lf 132507057856721)) (node (node (lf 14026940557) (lf 138551351017536) (lf 14026940557) (lf 14026940557)) (lf 106114751766673) (lf 122060220711062) (lf 1157564759124345024)) (node (node (lf 17044376608787) (lf 139653010145376) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 140202833862875) (lf 3342673)) (node (lf 123708011454617) (lf 141300197744801) (lf 15638241481) (lf 13422878792))) (node (node (node (lf 319495) (lf 13893009460) (lf 319495) (lf 319495)) (lf 59927477723173) (lf 663631) (lf 2072805)) (node (node (lf 46731190509573) (lf 16107044931) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 598041) (lf 3293455)) (node (lf 1286173) (lf 139101174472877) (lf 123710025212113) (lf 3457381)) (node (lf 55528894275589) (lf 1613893) (lf 68726792233005) (lf 16107233392))) (node (node (node (lf 24740957921293) (lf 116560447045686) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 123709085556937) (lf 1711436586065690684)) (node (node (lf 117110136348821) (lf 14228774996) (lf 117110136348821) (lf 117110136348821)) (lf 532535) (lf 68725987057741) (lf 3326251)) (node (lf 6375858207) (lf 69823216672799) (lf 6778806307) (lf 3424627)) (node (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 69826572574827) (lf 117657945423896))) (node (node (node (lf 647215) (lf 125356808634426) (lf 647215) (lf 647215)) (lf 1450033) (lf 102157552558725185994768402) (lf 140754603065566)) (node (node (lf 6715326495144419672198) (lf 123159530176596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026805) (lf 139103053717709) (lf 3408193)) (node (lf 53330676293661) (lf 140200551833775) (lf 1612349146650951718) (lf 3473791)) (node (lf 11879637129) (lf 936859236700815496) (lf 8855513644349823500462) (lf 13892812828)))) (node (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (lf 129204227498147) (lf 100344827939109294114897932) (lf 132507057660081)) (node (node (lf 11879587985) (lf 647235) (lf 11879587985) (lf 11879587985)) (lf 16174686353) (lf 712789) (lf 3227907)) (node (node (lf 50031738724379) (lf 139653278580836) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187765) (lf 140202833862815) (lf 3359067)) (node (lf 2617548835) (lf 869299194305052832) (lf 16040960235) (lf 1695879))) (node (node (node (lf 1368199) (lf 125356405981236) (lf 1368199) (lf 1368199)) (lf 130303739125925) (lf 1712335) (lf 1876149)) (node (node (lf 117108257235091) (lf 17047249022) (lf 117108257235091) (lf 117108257235091)) (lf 103366241058964) (lf 6376087579) (lf 3195163)) (node (lf 121506572230805) (lf 9298023808194401697948) (lf 141302345490593) (lf 3457383)) (node (lf 15369281699) (lf 55531042086981) (lf 139104127639725) (lf 85772107743256))) (node (node (node (lf 86321394720901) (lf 126456051843126) (lf 86321394720901) (lf 86321394720901)) (lf 7449468971) (lf 132506252353737) (lf 16980484285)) (node (node (lf 7822230220957683957892) (lf 15034081376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434201) (lf 68725718491165) (lf 3375413)) (node (lf 14966595743) (lf 106115691405471) (lf 1603340847750594628) (lf 3219847)) (node (lf 10846928735012479320070) (lf 56630687899719) (lf 110620845065368920025317422) (lf 131951596797976))) (node (node (node (lf 1433745) (lf 139650460008506) (lf 1433745) (lf 1433745)) (lf 62126769446957) (lf 5704818709) (lf 140203706269886)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 8265136760400524181660) (lf 3211591)) (node (lf 123705863954589) (lf 9371810785588483047582) (lf 1071984270166769830) (lf 10469212167)) (node (lf 15637717129) (lf 647245) (lf 62129856946257) (lf 125354795368476))))) (node (node (node (node (node (lf 1204357) (lf 98967589650476) (lf 1204357) (lf 1204357)) (lf 127554490237064) (lf 1695949) (lf 132507192107241)) (node (node (lf 1695919) (lf 13893107776) (lf 1695919) (lf 1695919)) (lf 106114751783085) (lf 1761367) (lf 141304358904001)) (node (node (lf 720660063086346376) (lf 131955757547606) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860061) (lf 1826911) (lf 3195211)) (node (lf 106113677893785) (lf 4362592289) (lf 128108608659657) (lf 12080701492))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 837765199746654370) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 82814444134824463330082835) (lf 14362001475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 6510256201) (lf 3449251)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665309) (lf 8265145767599913156766) (lf 3318163)) (node (lf 11476983971) (lf 1153027620096835744) (lf 68726792478821) (lf 15033171975))) (node (node (node (lf 110511187370117) (lf 102266795671606) (lf 110511187370117) (lf 110511187370117)) (lf 130303739076749) (lf 62127843418185) (lf 8389615707)) (node (node (lf 99516339658901) (lf 123158724870216) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 14967070875) (lf 3162407)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 1013431976714698912) (lf 3375473)) (node (lf 15369347237) (lf 97926681079912863791333380) (lf 139104127393965) (lf 105563317338136))) (node (node (node (lf 112711552966797) (lf 13087752250) (lf 112711552966797) (lf 112711552966797)) (lf 11745452199) (lf 8265082710607389065360) (lf 69826438225983)) (node (node (lf 100615582834835) (lf 16107044943) (lf 100615582834835) (lf 100615582834835)) (lf 105015911211163) (lf 121510733455517) (lf 3473719)) (node (lf 14966579351) (lf 140200686117039) (lf 130307497435301) (lf 3473789)) (node (lf 12282355879) (lf 8486466157489704943750) (lf 132507192058031) (lf 100066027552796)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 32438747504683) (lf 1794255) (lf 132507192074417)) (node (node (lf 5436219409) (lf 125357211287616) (lf 5436219409) (lf 5436219409)) (lf 12953460909) (lf 122060220711062) (lf 141304224555201)) (node (node (lf 87971199107208) (lf 126458870415456) (lf 87971199107208) (lf 87971199107208)) (lf 35738221912093) (lf 69825364451359) (lf 3490125)) (node (lf 123708011454621) (lf 106115691421857) (lf 15638257865) (lf 12885426183))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 14832738445) (lf 811091)) (node (node (lf 84672462880915) (lf 15302418532) (lf 84672462880915) (lf 84672462880915)) (lf 3959840787) (lf 794697) (lf 3211535)) (node (lf 981871590655615122) (lf 106115557138589) (lf 6510338141) (lf 3375461)) (node (lf 55528894275619) (lf 811075) (lf 68727060930605) (lf 15435874311))) (node (node (node (lf 13490069641) (lf 109963377180726) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 62128917192721) (lf 8523833403)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (lf 12282282134) (lf 68725718605909) (lf 3195179)) (node (lf 8117414155484147122316) (lf 69823216705583) (lf 1153045214430625952) (lf 3482023)) (node (lf 99517413499013) (lf 125908377215173) (lf 9298240007367613317292) (lf 10201194520))) (node (node (node (lf 918828892453707908) (lf 116560715481146) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040452263) (lf 6107603027) (lf 1720444884026638398)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 103366643761306) (lf 139103322218701) (lf 3522875)) (node (lf 53328528793629) (lf 140200551866551) (lf 1612349146651181126) (lf 3383707)) (node (lf 127005875364007) (lf 128107132035269) (lf 140203773485231) (lf 13087506460)))) (node (node (node (node (lf 873787397950718084) (lf 116559775957036) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218878664867) (lf 1925339) (lf 132507057856689)) (node (node (lf 10805715081) (lf 139650862661696) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 122060220711062) (lf 1157563658807279808)) (node (node (lf 32437673631771) (lf 126459138850916) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 123710025195679) (lf 3195219)) (node (lf 123708011454609) (lf 106115557105825) (lf 16175145161) (lf 647175))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 90673421238059478307602444) (lf 647239) (lf 2072789)) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (lf 12685058213) (lf 1794139) (lf 3326223)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 141302345490653) (lf 3359079)) (node (lf 10773132750418740527108) (lf 55530505183301) (lf 132507057873125) (lf 16912449543))) (node (node (node (lf 42333143965709) (lf 117659958689846) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 132505178579145) (lf 1711436586065559612)) (node (node (lf 7822122132367603810436) (lf 14362001487) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 450585) (lf 68725987057693) (lf 3522861)) (node (lf 10805829787) (lf 96111964126363120197550110) (lf 7181492323) (lf 3252619)) (node (lf 1368103) (lf 8412670170696942895236) (lf 69826572574823) (lf 123155503644696))) (node (node (node (lf 9961593105864873607174) (lf 126456320278586) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688749) (lf 1744981) (lf 140754603065534)) (node (node (lf 7895918115861830975622) (lf 125358553464916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738222026797) (lf 121510330736797) (lf 3522881)) (node (lf 87046201075363972919787536) (lf 140200551833759) (lf 128108608413863) (lf 3506559)) (node (lf 15637815463) (lf 1044945627757707400) (lf 9372026984762365821102) (lf 116558702215196)))) (node (node (node (node (lf 10000343173) (lf 126455380754476) (lf 10000343173) (lf 10000343173)) (lf 129205167038635) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 14027071633) (lf 1597519) (lf 14027071633) (lf 14027071633)) (lf 132504104607889) (lf 6510272585) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 131956831289446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 140202699612375) (lf 3211615)) (node (lf 2885984291) (lf 1153027620231151792) (lf 15906726059) (lf 14227767303))) (node (node (node (lf 1630343) (lf 126455917625396) (lf 1630343) (lf 1630343)) (lf 130304812884139) (lf 1695943) (lf 1745077)) (node (node (lf 99516339626131) (lf 13422420040) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 6107586587) (lf 3244315)) (node (lf 88521223348365) (lf 9298010295745849426076) (lf 141302345474257) (lf 3244399)) (node (lf 99517413499043) (lf 46734412128261) (lf 132507057823917) (lf 94568200896536))) (node (node (node (lf 95117487743109) (lf 131953610063926) (lf 95117487743109) (lf 95117487743109)) (lf 7449468967) (lf 123709085524113) (lf 16980353213)) (node (node (lf 7822230220957885309060) (lf 15301640271) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 532505) (lf 123709890978005) (lf 3424565)) (node (lf 10671579287) (lf 140200686117051) (lf 1603340847750594596) (lf 3375485)) (node (lf 10847144907794593103878) (lf 98530627489893313900199942) (lf 132507192090855) (lf 138548666662936))) (node (node (node (lf 1695889) (lf 12885450816) (lf 1695889) (lf 1695889)) (lf 62125695672337) (lf 12544200348022960848916) (lf 141304359002353)) (node (node (lf 88520954929301) (lf 139652204838996) (lf 88520954929301) (lf 88520954929301)) (lf 33539064504349) (lf 9298167940976811344028) (lf 3227975)) (node (lf 106113677910169) (lf 9371806279240076607646) (lf 127558852591782) (lf 10470088732)) (node (lf 15637815433) (lf 745549) (lf 1657386792662171728) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p2479771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ea576c29d15d7013c1044ae9858e0822573c2a506020aca572c6430cd92b8e030818502a11bee3ab86fa95c30b4c4244adf80a2082256ec3f514ce0fea56dc05107f52b66147839e95af025c00f810500a52b56324870b89ae195a202c70b0809279e16782cd04da279a569c15d098614e42944a0b8602282a568c32f05792b3e0288187022228bc06280b9002d18b631686310cb22b3639a855e959701441fb4ac987c215e2563c3b915652b1632a8ac3932e18124ccc1e313312b0614a828701112506141894100ed28162ae8735940a1cd255fc5ab0ca92af63578076957715442b7495792ae0aca55cc16302651ab603b87110eb61ab255bc26d06fd2ad607882ce8e131c242024ab38aa21572558c0ef09251aa605686a8955f0d0c1654aad830e0542555c0ef05992aa61a1827507392a9e14d8628954b040c1004aa381ce005a550c1e305951b7e13381a704591aa60af81328d4f1b7c37086a70d521d9439a86590c56157a4a9c18112a52a7e07782ce8b0f0f842c3857e946b19241a68a350ca92a762c48202953712744824a998abe18ac32a4a9786b20baa54ac0ab152713140974a9183220a641d24a8f82ba074e04e80888383074c0e08016951b03b42484a8b8bc22a262dc861e950f144c2464a8581d60222541c691032a153a540c1e50af5260e4c186e894ff0a2c0444a7d808e0f441fb4a7b8b2e18a253cc0250052042453bc48b07e929d614f828d011129ce230808894e3118c2a64a6f81de1242536c4ab0fe129ae1f0848c8e0b027413280888d331a64382840494d315442af444f889e1812533c3e70b1e0f8a532c6430ca925ae1528301056625ac32a4a638c9e0b8a530c5e90516189a52fc1870312223252ec26f04ca082252dc7590e3529161478a44940706545014a59949a0224091836d05d5293610c8a4c94af09b41044a558bae17fa529c1e10351294625487d68e0f1c1c2024a4f864a0baa526c36b05d1292e48983111035284e4508a1294930dc41b98088948f12a44464a4583720802521c21b05dd284e4f08595142527c61ad89f0948312a446e4a3f8a1619b251ec15714430bac177815b144128ee142808894730dbc1664a3786c60e7251ac66d146726443af4a3186ce0da40444a2f8412068c105499f933e1cda516c359059928ae18687de9453086c1264a2785160822512c293038e082a511c189021d28861348088943f06f41034a1d8386286e149820a94330ddc1664a1783d6081a50ac6390fbd284e203843d087e0f641fa4a11893a20e2507c3e10925283632185b30ca9282e324865694130d941664a07893a1f52502c74f0ecd280e34783a69403127444549ff83c60b3a4fec5510ac127ee1b2867693f3275400b49f792ae15824fac3a7073a0d9434949f384960934218806893e30d7404449ef83ce27924f6c01713d7078c16449e984c6279e0ad808893cb0d8416449e38512079c10449e1887a10fc1fc46c18c722252355c6ab0d81277e25487a893bb0a2404449db8e921cc63b1873093b312a441b49d7841608240d181d493ab0ec41d983f693a70d7c17549d187f20fdc20f83d8939f16fc14b845d0d2218a24e6c3e10afd272e3ae86bc9393030c05749c7938e0a3c1498892938f203414d8820938b0a3c0e18200938702f408649c18eba1b3a4dfc63b106d22964528016937b18fc3e049bb88ba0fe24dcc45d0a9d26de1e7859507ed24e644d879512711cce3ac8732936b219c3c680169367210c4d8c637106d26be4478195121926b60ca810e93570a6c31049a98fbe18e43e049a78c72269631f88fc93470a6c31349a182c604ba4cfc76f0e8d26761a6866c933701dc20286af0eba1c1a4ccc2cb059e059407b472b8e5a1caa4cbc95f0e9126564c887468e771d6439d499381ce0b324c8c76f0ed9263e2c4857a931b057c05680f49317141c334498983d615fa4c3c4f109c610624c2c6ab0dc51d4631986570ea2260e3b7875e93031274462497f89b6195a4a9c1930111252633a85e50f2a230444d83e50bc217a44a9884f05aa220c246894892fb1d44319497b853605fc1d24979894a23124bbc06104a51a9603b86a50d6d25d60eb820092e7012c3e64971834e07c24b7c183032e02224b6c29b0405252646287951182226c4a48933093a022446181830a9a152422c84df0831254e33a85e50f2a230444d83e50bd2254c33c496b928e1d924b4c25304a2069411646f58dea257e3b1876092a70d9444188c10f2a0ddc044895312be20c24b3c63f1185257e3ca889b05be1f3414e804b12be0b1c0878495032624ca4afc2cf12be08024b2c5710e5e258e3b787368dcb1dbc37249618b260a74105809b0c51257e073893892bb03bc462495b827204dc02c8119022e256600180770d361d74357469f80061a7634f869c92af1b844aac74f0e69254e16d82d311060d9442746f78d561bda4a8c4a91185253e00184050d3a1d5c384494d893a230a4a5c4170a0525264998463032e15324a3c6a70dbd251632486548d47000c35286a292870a4c31049418d5a1d6c36c493f8386094a49ec32b05ce094249dc5e90ced24e60dd81c9002d24de2c681eb041124d620a801683b7076c2ec8570926724c425084af118924c648084a3118d24be25084b30fa924b647984a111e924ae3c582d50f21) (q (ReplayFast.packedGroup 6 0x25c2102c20515a62bf625484ad0fad2b4e0288477040a2b4a282c4a90a092b6e203840f09f52b4e328840909fe0a6c2cb8b32840b08145694acf95fa2b3a102c20500a2273e16982dd0f850816348845d052e2b6c2cb8627139e2d0c002800b038a2b3c10284c304de2c5a5a1c45d0b2e18a4216847716850f661d883d896872bf41ec83fa95a7117434884770ca2203c3c18815093a12b440c87bf163e1534261851b14ea2b4a5a0c49d1031261e1af83a290cf219c4c387e8967f162c2f28626967b04d42814adb852e165c5834ad38b2e2b3a503c5e10b76189238dc0e502151bc607484908ad7018458c4357838e15aa0a2c4ad140e0d5c0a28ae1095a281c1ab814509961f1c44b84ab11060c5c32186570eca1d6438d8051099612a424e888d111611740778adb021a1bc41da80b108fd1bc6028888708da222c077849115a6043a0a2c6f1045e11dc32882b1053612ac25488c10f9a1e544638b1f0d220e9c1d2814512012cee221843f0b01051614d819506b20d841b1833f011205142318b18962b0f6c58a4a5181ce041a378c317045e1bc43f08a5108ba1a4426586430cae1d7c3b7876d0fa21dec3e586510562165c14d8627159e174427184c50cd60d0c1d2839f12de0cfc13582f094a31bc45284b39809e022459bc1e705952b3e3138629085a167420c46f18ca211dc58f84a9159e165c3784b3586b20cfa567c4ff08121ea42cb829b159d2cce104803d159d1bc6348845d0a9a1104261829b074a189c3148169085a167429586f108312c7e0c3819509fd1d8601580dc86af12b41ab88930fba12ac46684a9093a244448382d310be0ffe077805113590d5e50384ad062e132c2d7865b0ebe1d843b787630eda1d241ab8b1f093a16bc25584a911a21e4c45f83ff11952c7e24e84ab0f9a2314585890185a6213a46dc3430e2b17443354357893a132c50383570ca211dc38a84a91202163c1f08af509f61e9e261848c8e2b0fa418b85af0cb61d843b187490ebe1dbc3b6849d095216bc3d388db122a243c1ffc64307fd1ade028810e86af0fa426583170b5e196c3b087630e921d7c3b7876d140e12b429686b706ae1e3c44288970c861c54448849d07fd1c562568a070d6e0d5c0288791110e22042c78a0107c22a1c57a83f91592106429a845f0bda2c7c24a46b78a5a0fa426583170b5e196c3b087630e921d7c3b7876d0fc21de43e78643093a1f541ff8b0f0fb50ffe2eb86690cd617fc3008155011e09dc03b86b70de61ca438a851107fe1142587c58f07c215fc0f58b0e95eb109c21083f29427284c50787da9427175c57a8668931717444c54357940e11dc1ab849d14252cbe02881109427132c18b85af0cb606545098b2d0ed61be4371822f0ca20ac448588a90c860144088810f01522cbc06e802d15ba111429f845f16620cfc4f883a504ea2b12598c3a1074e05944ee4b2f80a206540878111015202c44548143027a031400b82d310ae078c54b887115ce06ac0d882070b2a240a509c651080e103c2818051142603140884b2d807600e44d646f180a226b407782d310990d5e26583170b5e196c3b087630e921d7c3b7876d140e0ac41698051135a03bc0ca81110b5e1944431878910a2190c59686690cd605543008343045e09d413f8277073a01dc0a186b3067e1d0c17086f106ad2cb62e885d710ba163c5644b2186c60d840444b15876a0fca57ec3b107660fca503cafd095a281c5908b150f8e1dec3e883650cf214e428e83a516570a644ee4b15964a06541b28a91074a0a2433c853516292ca61ba837701112c9e22f854c964b12744458b238a3229ba590c6890a861f1c58ec4ab093a220c4458b1b80a22c36077810e961707ac54f4a0795fa281c3448ae0940f2c2c57e8535087a281c25684ab093a2c74586888b0f4a2c6c4624b0d845e19441588ae10a822c3414c804b15220e9c088835f02860cfa586c4210a8210f45868469051201444d6803b163f03b40444b1d887a1f1c3bd87cd1637117c5188678961712b45858b0f85a61f0a585cafd045e2b840ca8b0b05320a245874b158a9a110428e8089007600e40874b0f893a153422085190a3a1e940444b0b8ca20ac40ca83a5074e0d7c19f814516322c34220854c940f2bf4256822f0ca20ac43428b0f05362c545038195074a0e9c1af833f09e2051458c8b0d088610443128b0b0b992c6602580a2940f08bc58a86850ef61f445038b1906ce2c5a58cc7d10ef62c62503c519140d2c6614d8685163214e41d24b198d0a19ec2f48685162f25bc2a64b1585361a1432882b1087a118c22e8541161a2c4e25587cc961b0e941d3835f06ce0da419f808902862c32587cafd095a1f1c587845d162312ac4414b0f8f22221c34284ab093a220c44585970a3229844a9854c95b712ac441859715b5252e206894a95fb12a457e4b0b8d0e0a6c1d3814316162c3601d8039020d2c2e343829b0b262c1c1d2836906ce0224584c04b02212c1e221843d0c4d2c162d985af12311026204841309f52c0e0f485f10af52bf6256888d15fa1f5a580c2d310b1141624e890089ff141420584fe95ff0b2c0f3808901d60b3257ec2d310b20d9424e8aab12012bee3c6808895f30ed41fd4af780a2082a57ac50709212bce0dc821b04952bc60dc81e5043606a2577c1e90bce) (ReplayFast.packedGroup 6 0x64199839d074e0b4c42684a910b21a243488aa300c20194255849d109e215c0288a2302ca03a40448b47002d0066199839d05a60d644f8884d00c22b8c0a280190172031420a4b1f8a8e237258ec441087a151c52041c18d2217240e0824b034e2c3e0258a449617194434986191631087610e824c8ddf282c089876b05ca1be43774aa3829a0544551816101560dfc09982690816105c209824b03821722551c14d04a20584134837e93d31dbc374441596322bcc0e383a70c32108c00b84150b91027604e89e894770a4451d49ed8c62157a4bec6cf0da11e06030801902a20534015812501b51b3e3678ae10f22221c254849d111a222c0c980ef13cd1b3e58e8ae08d7f0494175469d8c2219ea2b5c76f12f914fe2d0822c85cf086c1744145865601845718251017203145ab411f823e000c34e86be80f3117c2a3401986560534173824a8003051403c8019101a000429f84ad0ad61efa359c045021d15ae40688150f060a6457f453f902a1e0c14c8b2080030004328847709fe20543c1856b0a7e150c5a586af16422bfa357c04b16320444217802500dd15ae00084770ca20ac45a58b1f074a2cd41d3400196961abc359839b099604d400088150f06203c14c82890ad6022405c80c501d627b2359c6b316951af6283848c8d67132c09a800108ee194458f839d0286042c0778b408d5f2d2c2658135000211dc3288b1f074a0e840a18783102a194423b8b1f0ad70a64144808901d6041c25ec1f50591000640a878310261e041a1836506b22c84412880b0116190c152830114161d7c3b786e90eda298c172866b15ca166c12e8153097a01dc357875d0d7a1b3c08f80010429006603c856b00320a3c35949df893a12b43ea496f81e60b32433c4c30cf11ace35989df0ca211dc58b894b09fe2c2c3328aa316a6219c16e875f0ed61ef43bd87c50ede1be405b82a50e6e1db437182b303562c3c1d2818312de079c10084ab16721f32587c2dd0ef6190c4ef865108ee2c5c27f86910fba12ac24e87cd0faa284c0798b39161e082c10087db0b2a075c2eb85710aa21f62551c6b313be194423b84ff063e2a8a585c6b313be194423b84ff12ba1a241d285390cf12a8e1ce8543073d277e1ac83650686194423b8b17129613fc433875f0ede1db44ae86430cd62b9428389df154612ac24e84ad0f9a1f543ee85d714d61f6a551c1970d2229c24efcb2105ba1dea4aec2dd0fc11ace3288477162e13fc58f86b3074a14fc29b82b108ee2d0c255849d092a01444d6811101de039c4548add005a037224ac89b118a2c2c07783e509291ace15884770ca22c7c5a18b171642194423b8b1f09fe0ac402586b3095612744ae810e8da312b43e346238bd2189200cc0790ad600643c8865108ee2c5c27f84ad0f8e188c0c98afe8c4701e42b580190f22194423b8b1715fe01e4025849d021e03bc44540198032098c1a1856b0f22194423b8b17129613fc03c8145138e0a445948089112e0db40b2864310ce1d7c3b7876d0cd6175c448833d83d60b3a00cc4ad0f8e188c4328649054a19442b582b1067a0d0c3f580b706321e4443f878f08ee2c5c03c81450996277c594889714161d7c3b5876f0df21ba43b686e305c60b943358ae7041a067c2cd825d023206ac10a89f30da2006434f49df80f2194423b856b09fe188c03e807b164a0dea311c3430ad61fac18c87910ca211dc58b84ff00f2132c1b7836b06da225c04486430cae1d7c3b7876d0cd60b743e389530ba21e44440804b0c46224c2eb889103d6080416781b9038a2a8a311c46316b2028c3118247041515ae03c89df16b60a3c2b54b6181de123a5afc08916bb00ec01e82c895f721b457d456b8666063c1ce8333031e132c1a182dd074e14fc2b582a50c920c04505875f0ede1ba417282e3022608345af806102822d725afc649028e094412580b10b4a06ac4b5456b86b221b43c687c50ad62c825aecb5d0fa21dec5904b5d8222042c01c80ef1642127446c4b5b93be01e416e87c709561274441888b00a203bc5114b598b2e2c42311c6210a7e188a56dc32b148f087c17449df948e277c1478079148e0ccc328847715b612a42828afd06ae03bc52f839d021e01345904a59865629625abc21b002d2d4604c8030930f0c845a8898696ab012c0834b5386320c043f4407980f20b4c255884e96a30d7c1908a7502460baa5a7c6870bca18825a6c6f30e510d5e25584a9118d08162df835680f305145708079040a273a5a5c4ad0f7d2d2603e807b06fd2cb625687d0840b0814169880895a717ac33b42058ca211dc1028b1f05620b4c596884d051e014408889ad01522b4c4a580dd00120714012820b040216542c781f104ce093c21685c895a701441478333028203141ce801715a62d1e1368a44968b110421e854c9687003401d80050072037408448678996282c433887d06322cce3218656962f101c20785028d672c7c22f804d0146018402f89ad022202a406e407995fa051403c84a9103501e6570828f028a2b84102865108ee01e427f8333163e0e7227dc7430d651026210846a80f30a3c03c865108ee13fc19989df0ca211dc58f8adb14621a4c1d340798ca211dc27f8333163e102403c807d052a013403080a3084213ec26281470172031400b8ad3837228bc522824b0b1e))) (q (q (ReplayFast.packedGroup 6 0x1c1e1ef84510e0e1c8a598c0d1017e1d0258fc649060e25fa58dc5e10ce92bbe0f6857a92ef25dc1ce4aed869a19aa56ec8010672208256bc4b511852b3e2ea866a952b0e744b78ac0951f0cbc19687e2915b1fec05f80d10ead1eae46f88ad0f56266a545c5d30add25de4bb8b2092fb0e9c4be83a094f300dc2b94a6786ca0b2a356c2af0d3d097e300860504be1ab40714a3d91da005400580130ea91d8e46a87628b8f170c2e388e9002a002c009801686a70d541a98abc944b02fc0688752942710d421d860293ab0d0c45549d1887610e433449b98c9e0d3c2ed866a931b073c15e4987868a22ca4bec36314e925e62eb866892e3141c264496b932a18023b1c00b0ec525661a185d10ced22861d383a106c62b02440c88711411c4600588808d330d241a586a088a7114c34c8710914b20d445248bd90a6005400580130e9d22ee4ed8600916f193c51f48b38c9e22aa457c2650be922ae2eb866a915315442b9489b8016226a286c3350b86198a284c5090a1a266a452c0150026002c3a148a1802a004c005874c8da7000c3698214913f2644335489b802a004c4da4881802a004c3934763802a1d8a426c20f12b117ae2f58578905f057c05680fa901f0a441428b5e8fdf012c04447cb86b20c7c3ddc28f07391ee646e84b30fa11e963d288dc8f6b230425788dc8f5b21643d4c4b30f851e9625088d88f431e844bc87cc8f43128c25a87d48f370dbc1784795809a11840514783848208f4018477f86de0ba23b7c04301451db646a821b043e002c3b1c0130e811d7610c821b075602223adc687130d1d66324896a810302043b640178f6a005a3abc7a90eb11d563dc87568ea71dec3aa474f8f161d4a3a6c7910e9d1d0e3c3874c8e831e84452473d8f4a1d0a396c7b10e811c9e3bf873c8e4b1eb4396471d8f761c9a38cc7830e491bce3ca871c8a2310fc28845f98f361bca1d9c03f0765106601e85f887cf10fc1f343e3887e0f8a1f2c43f07c90eae3ce8718806f10dc1d58036802b005420c400b80161062009c0130831005e45b80168eb322ac00b47579176005a3aac7cb002d1d4e42680168e9f220400b474d905e005a3a1c8a9002d1d0645980168e7b1fbc00b472d915e005a393c8bd002d1c9640780168e3b226c00b47199142005a379c89f002d104e209801687670ecc00b43b18762005a36dc6f30db501de393807680071c9c00147178e4e1c92380c7270e011c1e3a187408d971d5c36546bb8eae1aea37fc7570dfd1ad63ae86b48df31d7438344158eba1052363c75b0d8d1b5e37c86d68c671d6431940a78eb2029a35cc7630d711bae3b186ea8d631cb4358441d8e9e1072387c74f0e991c363a7873c89831dbc26046338eaa18ca35cc7530c65130638e84c0875b1c641d646b58e2e0eb220ec70d08391ac6387841c814f1ae405340778d6a01da350c6b100ed000e350800292b70c0c4ad495d80762cc2496cb07159d007600e8a788edb021451e473793aa2742382c59715d9177633f8a8a8a230ecc53344758b2628920eec03503b9077e01a81de875b0eb423a4453886a114a1e3c3a9078d114621d85dc87bf10e428843c587520f1201bc03707bd038e21a8450806700cc07146e98b1a2bba204c43d08111b8e22187048dab110454740538072014a234c43d08d1119e21e846688d710f42354465887a119207bc03b01ed03ee01d80fa81eb00ec07a40f9807603e22fcc26712e117d622185f483e300f40f845058a0a24b2294c4410a510f561d883d487af0ec41eb45f3888617ca2fbc4430bed14ae220852a8a4f110429343e787660f9a1f1c3b307c5125622185f887cb0ecc1f243ff80722b5a09ec13d1529067e01d898c81b7110421e8b1e803325f41178001003226e45a982dd095612a424e80db0fa2273c3de8afd13be1f143e684db016e2c741528649141625743af876b0ede1be437487370eda1b8c57381ab033e0d0c1d286910fba284c0798b39041608042ca858f03ae1f6459a87da81b7127425484ab16a60ac406d83ff09b6127425584770daa2c7458d86430cae1d7c3b7876d092a2d1c02889ad15ba03bc46c4b479556231256ec111021e02a407780eb01ba22a4462802b005a080456e81e71687117c044449586862b942838547087a125422f8b209637242c58d88d08dab141458d8356833f192417182e515ca19ac2cd819f04ba045c08e8439042a14445a686d496170d9434383a487ff1fc43fd83ff0ff1036e169847705621f9c423884f10b2215c26d8a0b00a2036c585875f135a044442f88630ede03a439b80dd0056082c10085950b1e075c42d885d166b175c592c5510ae12c761b2868907492c2e3448acb8a3215224dcc01912fa000418f82d3073a0d0c1ac835b06ba0d7c42987e70112218c18c84db0c86195c3af876f0eda2b9428384ab0952213c03c885889f70f84565414589f601da06dc691137100664be800108ee0ac4199801905ba273c1ce87d1028a0ccc1b0836301b62c8234dc1e904e5105634d800281b701840a68151015604cc06d84170012071420a4aa38b2618823c0c21905d11056116824a8383010c100414586661e044f8401992fa000458e8333073a0e9c3288019028a2c841b0836300c22b8c0a680b9018a04cc2058417082625a400b81c100c20d9458541458ca2) (ReplayFast.packedGroup 6 0xa3462286570ebe27a44c889cf073a0d0c1ad8a3f108e215c15282e51732044408980e9008a051c3a7806b03720872622c07d0f16214c180884713e2310e11182e89883063c42c81870f5113e643084f310b213e461fc4a910a92fde06487ac962f2c5c413848310aa2fdc43084f30952216258bc0d5018e2c5a61ec29b074d1d6e3ad8862982713dc27388bc97ef0e040004b178f8612b442a405d831601740a840db962e036a5e7c32b05d528f62e285bb14791bd609484c884bf00d412f45cf86221bd22e5c5cb081a173a12fca1304bd2f0e1d48c1281bf105c06f4b8586662e125cac43b17292d0e5a28b4293cf301c4f34bb38b122f0a4ccc00f13312b561838ad496a70ddc5cb41c185220702598cbcf13c12a3e2ca8bf692771a1c49d408180f60202545c58b176528965478b529137035459845c7818e28922dec5bd0b8d1436346850c8a2321b444d446f807e14421f3c03f07cd0f9601f83e4880b11bc23886a30e06101401b8a8a9877096407d4c39843e0bba61bc07b009603ec0874c35883e11a24bbc33312ed30a60f58c2898670a645e64c3186b20b2a0e0c1c5038130be0788490939b07ac2c789cc985b16b413b86009857034c0608742985316242bf4c278b5e246a612c73b0ee622ca611c9e303ce0a2461180210405276e2d68c1d13b629521f1c03f07c5308e03e805313c53086590896f0111307e0f3836b059530760d88c1b8b5a29a256cc33515b1010e14c80430415306616e82d7104d305e32185ab0ca528ce51988b297ab2f543b849998022266260ac32b024a053a609c3b70776253a608c2cf02ca0b2a607c6210c4e108c04f8466981b0dbc33b4c0b874e0e7c1b38bae8dcf1b9c16249578b5a06c44ab8a6898130c5c0d882b2933f267c2ff44d389a62e245634c07807600f41674c0583ce0dd41654c038b562d7c5f04c01840600841044bff8522010c0e2820a97fb2ff442182fd10452ff61808305100d2fee2d78a6497cf0d6419082cd0596079c5f382990112057c54b4bf98bae16ac5f9860106861d1c165896303ae2c924c5c3e11592262c2464bf780922fd60e6820a97e7190c2d58b9c97e306ec0e4871c916f0d3445b4bef8b562d8a5f6c31114192fae21483d897d3222413e8816974316ac5d08be097cf0c845d7839c97cb257c3294be386b20e7a49dc36712752f862d58a6897bf0b0c4554bdd8b56190c5e9865297b70ce415e4bd98886110433a4bd78b3a12525eac95f14192f4e2eb875f12c62c925e8c2a7069a0b125e7c407087a10fc5e483f2979b013c10545318ece1c3c3af89910bae29542988668979707b4167489f8c86175c5328b630ebe0e1444f4bc980460f6204cc2030132081a5e3c5af0eb102ce05b80b30fa52f1618c830b11291c2e321870a978707340de83b30afd1c463fa871097831a344d141d382ae074a2c0c58f07c216025dfc87d060e20125dec26904da06a25ddc30305c908762dd821c96f319142d3865495f70a641448b2101120b4607582d0935b039c4e1478d85b621944d6887309661f143c682d3108d1e36436878d094221c425784a901de21a443780511776043c0c88b20935b0b6c43282d305ba211c3e28bbf10f60c640ca8bbd163a21f457d8051135a044405480ef10e212744378b79019a082410089b50b1e165c0d58a4510ee21e440585510b562b365668a0c95f7065443484a310e203bc24889ef021e146c0258afa977f0b6c43282dd0f8a0b4c423813505621a3c0ca886d0f1a2ef41d28b210096044408782c701520804015863701b92ef6436878d05320a24590808901d612f45dc45f18be20d9c33b4b7990da1e340f381e312a62de40884bbb80a203bc08689c313d603344da4bb981d6043a12cc11102b2043212bc25904ae15c25dbc1eb05952ed6129824b0b7608b25d7c18b175d2ece2ef8ac89763177c2bd4baf82f602225d6c14b028e10bc0354a73967e2ea45394bab830e0e9a433c36507420e7c5cb86e281bf130c43380df0ce92ea62f2867502d219da5d3ca330cd516a632285a90ca92e962d58a649747202c2d9887497431cd453246e78dce15ca4b5c96b0cd52e7e3b887310ab92dbe2d58b6e973b22ac2eb896a973728cc5724b99830e03240854b9782b20b325c2c18b02f62c845c24ac39586196a5cac5db0baa266a5c9c01f0056081a5c8c023005e081a5c7c5ab15892e364af8a649717175c55d4b898e6a196a5c3c3f5076a15725c2cac1073d2e0e249848d02ce02a407a4b81884e0f625bfc64b16fd14262eb88ab0cde192c2844b7f8c9a266a5bec6290c3e099424a4603933e180a5a6c5ad0c01267e4cf856e81bf0d9c2fa40d981b2001c06f49dd96fa2d34590817b13ba0e7a5bec18b16f70a641d34b79819a02f44da4b7783960af25bac8470c9221825b9c6330ec91bd613e85af07161bd432a4b7184da09bc33b422984ce069c1144a7f853a29fa5b7c8bb0ab92db61da83f496d711741fd46e78e1a1b9a5a1c5490a9e14745a14a8596420b2c16681ef15090aa615482ab08292da628c848c96cf0cbc3f44b658cd226542ff45ef8bde19da5b1ca65132f265c3004b5f92aa1d9c32a4b5b8caa265c2ff4b59852e0cb41d34b39865a2ce25abc81b06661fea5a9c7e50666201a5a6cb2107412d1e2e8866896730e841d382951461)) (q (ReplayFast.packedGroup 6 0x10fc2208c4882072da446c4085894a1e943e8807f832a2d1200fc8e9010a103c2de8a3d020a08ac00f885300fe251c196871080ff007c42982d305aa20d444381c309a5007e2df88e10b4a007c309807f0526080c10481c3106a0c3416e88870fa21a4411c407f988e239414982030356070c53488350e660b6c3b2888714ca1a1c478401f988e2394149843f087a110422186270cfe165c460801f0caa1d943998a690f6a06ac25184b504022d1446c87d10206123a00fc07f05e60eac41a81c3057a080400f8053018e27ca1d5c2f3081e10442038301061a0eac288422b91d202142df88e1081e16f451e82930b4a10f422181d70456189c2c6859711ca23041e788350cfe0b6c16e88870fa21614329865510da0bcc1d345858aa21d7c3b289630e66161233fc64317b223c22c2c55d07d622a21eec63f11a90f3e1498443087a189c120c597118218fc25588d4845723a404285bf0c2608ac41a863f166108ae474861305b609043488886810b23a40428613045623b434582418f6a1ee411fc05113c108ae3098411080e19442e6822b118212ac11ec63b11a908ae21f843d13c201443e884ad045508e602887b4810b02140eb88150b4a23a421f8411087a110420384430472221c14d823d0c4e23842e6858d0b2e239446085510c7220d40d88a690e5e258c2b983dd05a60b7446c885316c21f4211cc2390482238211cc411080e156c2c285cc810b23a40428411080e173411f8411080e173411c82db110d08e62c9829b047a1a4411c437b8b26072c4b64239887e10f410187b50ace0fca115c8d5010f0f3c1f9408591d208ac11c80850e22214a042c239010e021433f837b059519fe33f8bd88e230b544434239887e10f42218bc10536165c4608239066220d416e82d30fa2214c55884a311b108e631c883505ba1f4450187b4845708e421e844305b6221c5e0829b0b2e1d72082c8e9081e021c20881050b7a08ac38886170b2e08e43aec7b505b60b7444387d10646280a388c43d08862f04443858585b608e631c8834820b23a42088407020a173411c888704830b6c11fc63d106908e611c823d8b260a6c58342398d22237431d8c12820b1614474810511da16942078411080e086c11c82410b7e08fc4708551047a2c1c3ae86870d2223c446e86430952235431f883516761d9453286530632132c3884b3b887e10f4399855d076a0fcc3da475d910e1d7431f879d85b620d23aec5bf166108f647481050b0a15b411e43ab97c6221a11ec613047e08e411e821b0eba2f8c44382db05be20d43e882bd0176032c1d5475d847e08f4429841905aa0b4c62288868b0b23a40828411080e23942c285cd047a08e411f858d16761e74042807f03d6082c42982d305ae20d43e882bd008a02ec3ae4c4b83d62cea2c2c4110b7e16141148b3a98931294620c48d11b11c463888c4110da1ee2620c14d02a2049406983aa966323542558b31118121b62078411080e06540c388dd09ae1c42082c087082221b4116822b001206940d38239047e3104443810511ca311e2c68b3a820b16fc0828c45906a134e4b682bd138a165c30983ff16b10416476830111c223b42d2840f00fe101c10082030b2e184c46083d500a60e9c5d58195020a2374280848509a62352620c2df05b6080410187d1106a014430982bd0f6a04145a24c138952235258bc4ad11a9251e1698834917716b445d8c1c843b087453446e18dc2251c4aa87651531290e0008888947707b416542478656086c1238a3b02460bba35ec96313222e2c4bc83db0d79091e195824705cd28fe2eb8bee9477003c51d8af2927b13b42a346eb8c8628fa123c21b001e1bac195806700c200544f88a4905de058452c837d177a09c412385a28f5b2104455883e8f5316ac2b146eb865604a4521452f8a5e18fc42a452f895221640c784ad09561f0c42784f9818e2cba11dc35f05d108762eb88ba80d731040354127842e092a048c62708461882035c06b052e0e74048806b052e08743c5885313e201840a6893d025217142dd88bc81230874609814b022601ac423850d10c202444138301054a2dd414b878b10a631141d3839d10c61a441a1885905ca27a4375875f0ee213e4297866c8123087403582970f16214c6228b59073a2d2434887ad0f16214c0a8814b15a2019c0328161047606fc12380890e9e09c409385a3117901ae035821d162e054404a80910d22153a048c06b043a2c5c0a88859012204443d44b1780d60a7c58b47ad818e1eb2035c06b18270a6c58bc3a70d222c5a5fbc2a518112c5e42c84a917ee2152035c21d0f16214c0a5806b0816304c3548b170f16214c53a83a70d22042c3d64c1393e2048c53a839c80d708740a8806b187a08740a880290d222164254848510a92c5e0b0829b07391d6e2dc8662843b1e2c4298b17043a209c609869109e2063c6238a75052e0a7c3ad83a0988f304c0c78691074d31163438c0b0fde05ec53a4c1390b2304c61f4c4386b6310a609c21d0c7e209a505c1c90e9d1fbe1d383a1053e28c23adc161057a051c013806a843b0a6c10e8c41074d13e63c5885314162ccc3ad8846843b087427c8381000221546208b170f16214c4e7829b073a2e6408881650fdd087627c83810002215460984f70d0e218c321869110b2310458b84cb00fa) (ReplayFast.packedGroup 6 0x20aa1d6c6a3075931d661f863f18e931de0e4875498eb2cac639c2db05aa209a638c4af106131be42a837d85aa22220b0c21b05ce0bbc5de816106f930fe254888905aa30fa337c43b087219ba45dc5d7117531a60e68c6898db07140dc874e987f2cac61f4c6b8c72209a505c1bb141531a60de874e98b702f462d4c6785d2319c1774b7f972a2dfc335464d8cde19b43268b9498cf0584097498d81962632631c0ed091d31862dc87629873049461c8012945306fc5144c5f8176032c3a74c5d8e6e316601783f6989f00a41ea4c21868e0d144234bcb80a203bc5588bd913fe318a595cc4f184200e4025863f18b22f2c0f5840718222cac0444c59984201441f28ab10a093086627863f189e315428280ef17b22ac44ff8c20970b27fc5c24c558176039c0864c518936220a627cc4f111a0b6c41d4c4f989e1e446308c5f01de2ac41f28c5d18b1313e6278c0718a23152627cc5501de2f6455889ff07ca01446318c4e98cb0b6c41b4c63938603341d94c6198a2317e250888a98bb01444ff810d1386316e066874c98b312a44444c5783d616245d98a1698ab1284629c2db107131460f580ef15622ad452089ff12a60eca627c2db13b1312e02885970d8a29f462549b780a226da626c039021931162cb8c44989728bc4fc497d80a216544be83f907ee0f4c4fc80e7021e027c1ee4c498942240a623c507068619b2622c46107f12f2e0778bd909262f2c620c0bb1843032c1d94c13841a06a2605c4a112092f9e192882297b303bc086810b012e0f725e2c1b904020a141488088861720e418587f89783079c1004baf837607243ab4b8581961d5a5b1c1bb03921d325a2c1bb03921d0259fc1bb03921cf259dc0bb01961cf2084c04b021127860bc89e091b32d7446c82c8967312a44794977807225da598c5c111492cb618587e2836f06dc0b08146965709c44784b298176032c3a647018e021b32590c0650e8108f6603823c962f02e4062873c960f03bc55883e500a2270c08680cd13fe1cb257fc4ab0fa52bee548899695af12ac4794a7f94fe19e2560c4af118527c657e87d2830b002c00a89f0821306140844a9d88c22cfa54ac0eb14312a160f5880e94ff14940444a75832210fc1664a7383d6203c1044a59808a0442524c365155529060f582c8946306440bf8088945701340874a2181de28b24a1c58d1285287e28f8674940703a4086407f8b120f840288587141e0fdc0f280e900fd27c6009875293cf042c08880ed009602224f0c185011127763628936932f301c21e840692fb078c50f449992fa126425388c492fb23cc24f88c2808301040884977809a02224aec9970ca9254e02286b3021a02744a3c02b040124f651587c691e3160c237857a91db12d446748e98b1a17942be48e5895a2b5a470c4ad11e523763418852861b222418688fc8feb0cdc3dc403d8fea00f461848d983ce022246ac00b0026005439e48c180260054005872c91430f442424887802a1bca436c5e90111219e1f2848c90a7219c4fd47b58f6a1e6200fc01f165520d600f8c0a8fdf007c3f74815803e25da123c01f048d074e00f81d2901f007c57d47f5803e2f9a3e8c01f18411ee600f89dc8f6b007c5c247a5803e29ca3cec01f175d1e6600f88a08ebb007c59c4711803e2a12362c01f14fd19fe00f8a948b7b007c4be400b803e002a009c01f0025131600f8ac08883007c4074015803e005221fc01f1641027600f809c887b007c5944433803e2922208c01f1461103e00f895c880f007c57f43dd803e279a1e7c01f14e90eae00f895284af007c510423d803e2962115c01f13e1022600f8088836f051c0a884c5026504165e28803061a1faa081cbb31539036e01183d48137026c050820880ff0f4c1d8401f81b6235452080db11aa2cb406d88d5003e01fc081401f81b6235400f88ed0d1e040e443849d05aa2364208885281b7007c31b88ec810f1b2c34c408583920eaa00fc01f11e216f4443843f079e1a240428102803f007c2de88870ca217ec21e84410cca095c34981b7032a036c41a822b020a021c20740db820a08f42de8887036e04140e5823f003e17ec332865104ae1a4c0ca852d08ee036a0dbc7d1162e1f440828087096a2302043c43f087a16540434105820a20d40db82dd0fa106de0828835003e17ec332865104ae1a4c2de8887087a11040ca81b704572354000854683fb0a3c00c41b78b7a221c00f85fb0cca194412b8693032a041441a88e1087a110449e87f506320b4c0db885311ca08ac625858f11b2128c4604105803e17ec332865104ae1a4c29683dd020a1f4431f85bd110e194459880db018e08fc0fe811087bb16f4443801f0bf6199432882570d2606543e884ad07b9095e2038085890e16f40428886836f007c2a885ab0b7a1e64219864314ca175c5d08a3f0ebe2d6c0d889631322023c12b8979115605544a0400380061b140db45bd8f3a10fc220863f11aa127462045858bae2d8a288c0d100ca053a269c5af0ca9110e0c3839c882310fc2208b608757032c15e423f818e2b4200fc3ab003e08fc207c8c10946101e11588d8879f10fc220848d0f49090607382ce803f007c120879c875704143e84241848223a200fc01f11d210f422188870b2e0a6c31286910f6908e60e182bc845710fc220848c820b)))) (q (q (ReplayFast.packedGroup 6 0x311663384c705dd310648480ef0fbd30e64bb83f4937726ec15e4b7f8c721f92380c639100d11b63808036880b11b420244fb8b1e13ea337c66f16fd2d766038c828cff2d7433f4953800a254a5e2c00f17891fbe34387ee964f064c5934c21809e3112514c3251451306e1958c388a230ce42884b5583222d524f8c52d13e12ffe1968238947b170c51e4bfb8856313a5f9c04b04012fae255883097cf00ec079808897b7039c0874bcd8956233a5d0c0cb01761d525cfc4ab11992e7625687dc96d70a140444a4f893a0f7a443c16b088a1532238c8ab0aa22e7a203c05108e10a065ff8a4e84f32d74203419d893a241a043c5d70b56190c5328ba1147e2d6c3af828104f210d44b18991166a19ac01a819d068e021a1d7c0130016221a11ec32b047906860d081de87530ea41d7855c942727444ca8a12810f021c0ee4a2385be099a1c3c5970d8a0a840f382028543165c3628bcd0111099e02a8267070e171c63982d505422d3464584ab099e014444f83e1067511c60c480c702210a8631e84ab099e17ec23b8c8b0702288c1e382a10677127423842a180a2163c1f084fb07f21cdc62e845f01962e4410582bd03d20cec1504a2390b612ac267858f0b560e242e8849d159211c21c4c6430cd625ac3b8838917190e1e133805514462c541c38c72962b0b5442e43878c7a0e1a52dc3e7113d0e1e1c38b4d070224ac645866508ee12ac52d84cf162a0f1a5a6c2d510bd2c56028859708ba227c3458b6b07ce2b8c0e48beb07b210345be4ae38b2e0144571820694b712ac2678c8b070e0b5452d4ae38416098436283ab15bb03b40874a5b80a2217c42d85970aa228745b58809076a2fb42d98a04899f0b5442743878c7a0e1c31c83c688e30b5442b43c785aa21821c3c64311561dc44af8387078e11c42674a2384ce171e16a87c2870b09f45a642678b8e0b6c1c28c8b095620c4028826701de043c0c983dc942b07ac478423d95c608f22e3c385191619941c085c7095609ec50a81eb180e0b2c60888f104e20eac044804b13ba17dc20b852b0c721a545938980942b09ec54d49a9888a0fd22e3c3850b8e18e44d449cb83562fe460d8c84936b169453449a984f60d2a4bfc1bb0ea909ee0778bd9156227fc6204171861e05c413d838a8b8f0e1402a85c7095618f4321856d191625fc1e389a900a231544da889f07ce03bc5ec89ff144626ee0658726936b24644008c8517da031c56e82bc935323243f88bed08fe20424bfc56d0ebe26445728507093a1a640288a6f07ce241c44fc59713751a661f28b611189171e32188ab0ee2257c1e38471070e18f426743878b560e1a267c7fd103a11fe0e18bda88e30c445fd43c7862625fa1c3c643113e0e245ce4385870a0b6c4d44385870a1f6c25587cd0b1e26241f089de870b0b6c3e08c8b070a1f7431e8c070fb2277c25587cd0b2e117423881d703c6079c1e38a1d0f7e0c442d98386878f012402783c70ea511c66088ab50d8a31fc10143c78112146c61743878aa229943af876512c61ccc2b98b150ab90e1632182db0f820154455877112be18f43ec8bf30b560e24532405b899e195a02ac055068e016c16d882680b7015402d83431556099e24e8c5282c3099c174405b80aa0b6c3e04055868e01541c280550686016c50a89930c720b2c0d18c7680b701540b0822f068a0d0c02d8387149e0f1a1c3c343068a0e1c1e3c63910f50e1e1948aab06971274484405b8f8a1f7c19485c680ab058402a805b068e0e0c645863d10b628342d9875f0eca2644399834b10ba190c255849d109e215c2c7898a86970e0c1a38551158e157444f884f076a217c028859716d50d2650685b3026f1cd4534412183921c9a02dc34300aa322c6478343019602ec24e82cd01de2a8439e40558706190c1a287c502c226d419387bd09b6195c3b2873314b61dac355875f12c60d1c3e1834300aa18f416587d903d616cc3ed855108fa157202ac3470f861f3c3bc8383070e0d2c1a48345068604e409b805900b6015434c8abd0df61bfc4e5812108fe127425583c7006e0b2c0eb81eb11521f6a090c4bf08e204824dac3450f8a0d1c3e1822f07060d0c2e381ab03961f6450685b30eca1ccc5348bb70fb5171e15e82cd05960bac17480a902be078c11485c7082e04ba0b0c3450686058450a89b5191a2f9c43d833b10152f9e1948be6936b0d1c1c2c63910c105861a3834502c20e144da8c21064a20224dac3450686322c62f880b191e02ec4da4c8f96ba101c0258193022126d65ae80cb136a078c4f580eb02022f1262fc343064a2aac5a043858f8a0c943df4161868e0d141a1866507020e146468c211012070c0b08c5f057932364c98bff057a293c0658aa113692ffe4c98bf9838606ec0e48718949f264c5ae82bd018e032c16682cb05d60ba407581a7082604ba1c2c343068a0d1c1c287c50f861efc5ae81c30c7a0af416682cb183e2a8452787d9015207ac0af87530fb602242558bff17f21f342cb87dc99170e045958afc991316fc3144c8784d625a2642c1c90376005a641cc110d8a0802640c26b092931fe0dd81c90ea531f6238856a98f7075c5ee4c3f8df60f124f8c4b313e12f6e0638bda8e3b02ec065871c965730fc4468b2b05aa216263ac35711e930fe61f863f165631d463cc84905a6) (q (ReplayFast.packedGroup 6 0x299451a89830ebe1dac3b48117023204744f489910dae0f7c5318aa304ba1c7c391872904261a8c37c814500b2137413f844b0d62006c11b440780f20c7443b833112421c2442e82a7065a207c19787ff05e60ac43d885fb19ae1f6c667890f032a2c8c482840712460d3434e875f141a245a34ec64913d22644531815304ba2eec572866b0426047438344078a321a442a6846308221a741d24079999a12b43ed863f11f201e4669819519ba0e9a03cc7090c7e0ac465386390fb6338c2ad8cdf06861ec41ca8393199e243c3488cd910ee08ac1ad80790ffe08fc02584070376166467240798d12248c321869111f2156c09a8c170ebe264433684ab0a0e1274465804b120a117c08886f100f22c64065894b0d5e10bc39685c9145133661588ca7199e243c34489230c86338c348891f0b561c2442e863f11f2337c1a182a719b21ffc60b83070ebe260c51a86e513d2264424e8117023a141c53189b9120a0f7c248872101c21b2c0d08bd099cb07c41044c178d1e1a443448921123e248c26d8c1699c70ac448b4ce185120e7a66fccdf19ae1f6a66fc63f11f2337c0ca8cd299bf18fc47c839d19bb1ec400f84ab093a12b446589050fb6336e0288adc99b31c2442e82d709561f6c20388ca99a712a44874a9b874e0e841b1801e8e131c2454d4b23893a333255cc0e7017601444f78a31020d1c2631f88f90e122ae447c80cf17b12ae659187b1155610fc0c880ef021e013455c4b23999e243c669863f11f212b43ed8b231535294605d8a50953718fc54d88f899af12b46664cd58c7e00fa669c923112218fc51188f899a30ed42b14ccf8952333631f88f89997078c5f989969993039c0848996957312ac465498385ca260c32a4709895a1f6a2d4c5ab0ab91366028858f040d016e2d484d900b61c22543ca87165510ae2638ab8805300a421583d8998f0a94327856a808707340214cc581d2124a661c4d70ba5264e1b2899299830e9c1cf81910455213632782e514c6045c08c884c97ab06441d346eb97aa1baa607c39f074e28c41388c0e987f006c61f4b438cf217bc29a8b42988b210c18387e495db068c4784a3b8c9e2bb24fbc2690b451e46324856a8eff27dc15946fb864e1faa322cb730cb1174e2d7831b0cb5169e32285a70ca5155e37d871289070ba4135867686d71184313426784ce0b6c4de43518c761f62133c2670fa50d3e1ad878082a70d4417281530cd90d0632d84d50e1108962e98556820b089417440c3818620ac01581050e9a02f41a741058c6e0414061882b03720d04064834f85ba1f1a082c637112a18ec4478483018620ac01580b103560b7416987c7109202f4064874d037206944ff880d01fe16cc1a788971656041434a87590a923114432434f8b661dfc3ac8864826f128c4454105965602c43c888950b661d64432834f020a283409b8890869f16341b58a3a84bb0d3c171825d0cd5030e0618b62997f128c4414cbd800e004407281d50176041a10ec5ad043932ee252888a955f258c4c88b351156075c5574cb983c62f12644c593191130ee61d810c989b00ec6264ba390b20b5444646578cae196c3248ba2996f056407b4cb58e6a158a436c0cf022119be14d8b0b032e21b2226c19314622caa223c447089a19ba659c6bf175d32c62528908995f129442b4cad894a23ca655c5ab11ed32660e28c9896d702645b5820291d307ac4744ca9837a080a613c27d070a309c3004b2d8c7e23ea187c30f165a201a187c30f06121f920a7c14f0126052a653c9210c7220fa48bc9170c7a20fa652c839194718e44844ca188de0fd253dc46114f521b621e886c993f165c2ee4c9d85460a944234c9b82b60de2291c5230cf12da61f28b688b430dbc165426b8b4209ac2fa4c9980be093a64bc79b02c6131c29347a391ae1e8a64ac1d1049921b634286790cee147443649a1898e2682649c49d0e791e8e45387a31335136626c8c92845316841144c938b6a196a641c63d1219306e31e87aa80b7191c02d4c1593a2190c4754aa3855a08445314a1d982a019c60d4a178ba22a8a50ac4ab117d227e24e88878956231202ac49d11ad00fe1338c8b04ce00fc3fb87d3070223f402a830d062220dc23f881680ab099c01f87f70fa6015440b847f18c9015613388f70fa601544438c82807f099c3e980551906322c47b803f11f90e262cb8a1c84f731dc479403f862609ec01f88fa84f70b6c41b82d510aa09ec04385ab11f20e242e88a14910f221c01fc2d505b6215441b827b11e6128c461859700a2315444f8b45007e285a443c8fd141a1d7c4c88ae50a0e1d9c38785b30c8619941c0869511f6173c13e88870c09324641f83e11071323e25588c880ab0154646c267191718e4632405580aa320e1c08b2b19161f4a52dca2311ed28760288a1c870712ac47b4347894623ca02ac347068601541c187d311ee215447e8aab176e23cc47c808711f6296c63bc4a3118531ce2eb838498bf06c456645578aae15ba35ac3df0d6a1c7a62ec63d1081313e0eb8b3495d32fec2424acd8b662b3250dc0510b2e286a450c5970d8a28ba1d5c18117710db606688a086d70db41b586c5075602240258ae9021d2b8e01783b0942f014444f8a1715c60f9a52dc05115562edc52d4041819a0102060c0c101a61d4a4bfc1c912fd) (ReplayFast.packedGroup 6 0x2ae65e58a9d80722ac254dc2db11192a2e11582ea94eb29d447a4a858b7a0e7c1b0898a95070c8c4e64a8191e2012c21f4a7f887e0e9253ac505099a0d5a351c3650d4529ce47a8a6b94d62bf211ac23504621802535c2db14d62232538c39305a2007a535c8f50a0a0d5c16984cd10b1231e25588c694a71ba40f5804b059e2174077858b126129360f584d891b703ac044466f8dd2013442e439983da19bc46d82ca82c30e640b0898a94830a544e6817f098928c61108a52941f0a6458c49f98022086c1238c668b9708bc2e549f5803e0e724f5c63f1081279e25788cc800b001454d47f5800a1fd248bc005122d133600284cc8f9700143e54295800a0a523dac0050f690a7e002829e8daf001436b4205800a08124f0c00515711136002844c93bb00144f049d3800a2b8a4e6c005198107f600281fc933b00145b548a1800a2282150c00505410e1e002838692fb00144be498f800a312a46ec00511b92416002890480ff001403f498b800a28c24c4c00513cd22c600288b090a70014429485d800a217241ac00510691fbe00287ee902b001440a41d3800a074a407c005101d1f4600287d08f7300143dc478b800a1e2a3cec0050f391e6600287988ebb00143ae46e9800a1ba2362c0050d8916f600285bc898b001426243b1800a0ec2209c0050825258600289f8926b001449a4019800a006221fc005087d0276002809c887b001421e4433800a10ca208c00508211b8e00286e2879f00141e746d5800a1b5212bc00504ad08ae002822a81130014044401f800a007a426c3031099251e65588fa80d721243f3806b10bd037e31b80de928712b43a082d90c7e1d0a2f3c58d0bcd24de3a984ad0c6e1d02436c5e906ce19ea2b6c56d10d91ac62b686b0915f15b4457492b8ada3202135c56d04d501665768058890715b424144d989b20162433c56d10cd248e535805891d323a402c49219502016248fcc2900b11a662b68698921f315c02c4905950a016203fc07f00b123e64c7805891e32edc02c48cb953a0162460c94300b122c64ee80589123290402c487795a6016227dc4fb00b121765398058867b0cf402c483f91e20162081c10300b1207e4e680588f5b15b43d647ff95e201623edc98b00b116062c080588f632ecc02c45f18be201623d2c56d16f91e2e3d280588f0f2b2402c477b95160162396cbb100b11c465d480588dd31c4402c469b969e0162337caef00b117ae2f580588beb1ba402c45f38d3601622f6cb0300b1179e4c480588b0f161c02c45e5941e01620f7c1ef00b107a60f480588aef15dc02c41e583ca01620f6c1ed00b10f861f080588bbf179c02c45998bbe01622c7c5ed00b107ae0f580588b1b163402c45898b1201622c5c58f00b1160e2c58058883315b420c457f8ada17d20f8c56d03e115f62c180588af715f402c45798af6016225ec57f00b1127e2bc8058892b15b42f943e78bca01621f2c56d07cd0eae2b68494807715b42cc40398ada0f92007c93700b1003618e89d2800b0eac15f8039001e001401d800d05a60b5c49587870ef6043c24f81950e8212a43ab449f819e31321d5cc070f15037e3a084ad1919016606f872d093e243c45888910cde1a3c3ed819500b220fc3d882d310ba2a6c3fa87ff003e0e3407584bd07551ffe1d2843f0096043c05482c7128e0372396c6370cdf1cb448f87db093e243c4588891032a1a443378a8308c6016441f87b105360e9421f87fe8cdf127c48788cb11f2137c396891f00b220fc3ff88b11122127c48787db032a1a4414d83a50f6219bc1b18b07087e14ac460472d919623e449087db00b220fc4b0892305a6217406f80b1017a0334396890503c622c444887db00b220fc3d88359087e21dc0258b0f0402207c0d58bc6920b1f6c46588f9019a02f4550872c8e6b1cd455f40df893e243c45888910fb6065402c883f05a6217446588f9160e241406f811092c3232c47c849f121e1f6c4588891032a1ec403d899d12c221724cec05905a620fa4b0c43f01d61acc08589eb017a1cb2465c059107e1ffc3ed88b111221ec4255849d119613344824923916222443d8801e922f0c8c66083a1053208aa471c01113420baa460c19314e122c602c82db107d01e6324807890db09c424a47db8fb6016416e883e893f016441f849f05ba1f6a24fc059107e127c3ffc2d310b9127e02c883f05b622443d8849f1196302c266c05101de29d4586449f899a2c1c24f47cb866a1f2c5268a308f5f1204088449f893e2412394c04b132d1c26199828f13e91c1e0c38b2e852b0e9c1d0829504550a7e1d083a7053e08aa36bc41114fd1ac6230807d0b2e189c5eb8a7a8d471a1c57d447586462f8a221c32106b2110a102c59305360814028847513c60cfc51883a6840b164c14d8c0f067e16fc1028c89038e107c4b084668d3b01145fa44d383c632a2266c4a711f1016602c88910e122c52225c647099a194a11bc64f133901e618284d280b3016403c8237032a128c24e88cb11f2101e028886c846f243c250805881bf128c02888ca80f3016425287da80b3241402c8923080e333c4878cd70fb62da428c86890f6206545938acb0a9a104406f84211686230202cc079065a207c1988921080e247c18e88770e12217419787ff05e6333c47188b10f5e0d342d78649054e))) (q (q (ReplayFast.packedGroup 6 0x164c14d869d09a62a142fc82f301ce19544f785a5131618a41d2835906c610fc2318109040915d603a8071087210ec21b843516ca284c2ba85af03ba0a0c36386d88c0707dc2a8863511bd07de21c843b0e121cec3b981f711ce0b7416982db0f9e2144442829b0d4623bc60a86690d1a2a0c3cb41f783ee237c38482dd0f9e1ce43988c1d10261cec3b98439087610dc21a899f05a60b6c2d58851110a23ac3e5833510d62374477864f12f107de0fb82db110907de3eb88e70e120b743e7873b0ee610e43018595117e12bc093819503ee23bc60a89790d1e245c3cbc64f10d507de16e87cf0c9a065458e81f7101d180e3eb88e70c06193616988508c071c2439d8773087610dc21a864d04ea180a326c89d07fa01cc03887970872134c34e85f901ce27bc504898b11de30544bc864d0c9e0d0c435832307391f5e16e82d305b61f3c42888850d4623bc31a8c150eea1c34384479d85362b7a3abca2311a51c2621b843b0add1bf65f488fa86832de41a046e782522f3a353c2dd05b61f1a316c31f1481095e18f829502f61e74262835b073d08ee37e8a78836f0a5c0bcc6870fdd058631686a6824f0584489865104761fec0bc87d7036e0b7416b82df1076216444681c306722b4412b828f0f72080c09387090c2620520dbc1790fae08ec16e82d705be20ec42c888d03c6095a0bcc23b0ff6058423f883b160208ec3fd816108fe20ec54d823b0ff605840bc81090dce08bc5ab818708860e740db843f0eae078c587410981ce02e4084808911b20d8459541798dce08ec3fd8161045e05e45958b57146d1b9e0b0828f165514161488285011110264c581e7154a27ba1abca81001d08ee09a84091076231c0b081c312261944539850510b22e8c147832d17fe271406780cb0176075c47a875706ae18f40f081a703ca0e24486898b049627cc2a8839d074e043c014809506861a4c07083f504760f6c43982a70dcd14165398c550c7e14140778b8517b110264da88f505ba0b6c16987d7111a21645298ab912660f94028840902fe2ee2204c051135a058465c898f0eae03341e8836d161210241fa49b588ee29aa465ca7b136a232a52fc09317692456147832d073d22b619681c301ae2ef44c5434f863e0d3a377c3e11705095e0b088ad17fd049e199879d027e049a0a3c2a5060219240a8814709961bba0dbc007018a01940db414f829e095c0a5448386de120a488c0e71471238e2cb8af68f171b7c12745578d0e1e2a20dc1bb03ca16344b643c588360f142ab80e2903710fc165416182c220ec40d88c795fa2c0a06bc00900220af431f80d69037058441d8c8302c220ec48a80cb01761d5c52f8baf103622460f284d89037231c48981611076245406387fb019e23d4488881b0b66136c591865b0eca224442c82d5111a1ccc06580bb0eae15442ae847911c621cc15386490c65238e18e835f11c608ec5aac26b0cf92c8e52f81611076245406580bb0eae22440288597145e0a6c5d14a5f82c220ec48a80cf18e9245640d891314be24342d9891494bf058431e883a922b058441d891112262d541c08b6b122a29cc0888a5f16452dae0b0883b16aa224442c87650e661d7c4898a73021a044412c898b003e2dac2a88a690aba06ac15e863f063a23d443984790f230a9c3c84b6b83d229cc10482010b162ebc0748932961306445844b6992f602225aac89117452c8e3fd84db16051fbe3f7839f0322104253ac31d1399292e14d89cc922b196c4894911918e058441d881b1226194417983050636292c43987fb111a0d7c659823e918f058441d8b2b12221fec31f88f5018e1c1c46349119036244c18d816110762cac48a86430c7e18f447a890d0b6628343af876513221ccc539850506ae1f6c53486bd0356244414d859704151f6e2c587da91232cac0b0883b112203bc31f850491232244498cb55087e0b32448c1611076033c53a41619036244c18b82d310b22c8c0b08915165624c45b4890d141a2d3c3b58891130a28b421f887316aa02c45fb4b6990360b4c42c8b2302c22cac5b58b6902fe01445dc4b6990360b4c591816116d6165442c8b2b16d2206c1698b2302c22dac42c8915165624c402884cd138614125b5c859122a2cac498833d10b2245459589310072124c49949319226039c07580ef12622d3c48689330b2a2da600f84d3151e1d5a5a7c3170aa2317a498c0ef12622d0e2c5866e82c30b4c42c816105b622341b288f091d323a4458805107c5264e077833c82c32c8c16988591686058416d84cd1119058654d82d310b22c8c1f28b431226206c0b089930eca2da42d78b4e96d30b4c42c836512262c1c43989fb0cf216841148c969327264c5a7c6a31221058648983170d0e24442d781610eca264e3998c1d12fa24320b0c3651542244c32d8b0710e6168401e8997132605843fd875709b6010447a4b4385a621645918039156224ca382c1eb0e0a10fc4784b27884e10841fd4b2385ba1f5a49dc93b01112c561f38676960f0c044a246a78d4e0aca581c63f11e92bc65428aef82fe0f3a576c3e119892a5e1f3867494e718fc0288c74922729cc41d8639122529ce489863714e5148e2088523011111d6191847506b22a5c1d0828903a52b8e2cc85a295a7122c0874acb8b1a1a3414d85b90b321882564c98b021d) (ReplayFast.packedGroup 6 0x1e5446148bf85aa0b5c16988890fa620dc19681788fe709a404447838c1619d23c0c5970fe51db628c86788a231ca4105432b8326049a0e9c6c50c4d04a618f8295073e065c1154065848e0cac44d8129117e28743a081cf0a220194091876d03a6094c125842904321e0c04b808883a702743c081d28edb0cac3b1876d15b6027412548bf848e052c0a881251641227616f82db007e053e31e8836825304a40a7488d89c213bc06f488583de2152439c0ef032a043c026843f15551f2e347819703061f2a1a0c4e909be22f202ac0550681016e02a805a909b0154426445380aa114a436c055129d101602a840490d701544a0485d80aa2f0a284c0550a110d4e02a835290a701544cd46f980aa1be2352c0550d49051602a814490a3015455e407780aa01da350c0550d4120ce02a895a8ff711642a747ef97d620da384c4ab11f51b5e48f81eb156a0f8a269c1eb11f110e60cb843e886f02dc42a44039186100625a87d281bf220400980150016037a1fecaf10b79081622f83f483ef14642464109853230cc4b9820a80eb0e7c039c29905121b5a02ac43711a612a402a40718306022202ac43711a6015426982050a3223bc60a87750e1a07dc0848833080601c403a83fd080201cc3844205886e234c50a843910a2081416a88848f9f18f401f420583ee0424419820509a6100c20083fd00ea01cc038861f0f9e10444778c150eea1c34384c70918351f3e102843711a61fbc3d5c051032a043c1d287a381da007a21cc43711a630bc21c87ee8eaf1f4421f8b368c3f117c0cb8126887706ec0f18aa1182210fc00f804f040110e60fb8109106603bc5ec89ff08750f4e196885283ef10dc469840308020ff403a807300e2127425587a3117e0f84246840300e201d403983fd080210dc469849d0f4612a40fb88df07a6239c26988eb0b56146421c88ee87a707dc102843711a6100c20083fd00ea01cc038849d095212ac3d188bf07c2160c22e83d307f22f2421384290a8a153c30f86290a361b8a2fcc5190a89161e36a854487a7160c21b88d3080610041fe807500e601c424e84a907a61e8a21ac51d0cf50f4e1f0845d07e507de1e988bf086e07da1e9c43711a61fbc1e988d7086e1fea102c43711a6100c20083fd00ea01cc038849d095a12ac3d187cf117e08143d5863d10b9081621b88d30952161c34288e7080601c403a807307fa100424e87a30a3210d444284ab117e12b43e7820507c20b545b088508b0f10d444284370eae23ba21ac43711a612a425588bf095a1f3c201807100ea01cc1fe8401093a1e8c26986890d1e23bc4738c150eea1c3c21a87ab10d621721e9c58715da079427d83d30bf121ae201807100ea0ff42008073086e234c254868f11ce134c34488ef182a1dd4387843518352176419810900fd10ee06585f8886b134c475843b086a16ac2ff44378c7e10dc41948598c4e07d42bd483b832a042a384c5510e1120560f28206894f118c208443785b6129c442420589a623ac21d8437086a081204fc549013e1512409c51916351fee24e88d28fe7117431447ef895a1f3a2acc1e50ab11f5e1fc83f7083e002a269c4d30c7220ca3e5c089079e177c313479d832a153a3cbc64913050976327825c82a7193c0a941fd870207f237ac31718bd1b662cb879c8d8f056c5cb46978322283a349c68710d91a4627386f4889b01f4226452d8a5a1a4a280c52d0a0113f629684fc8a9b14b434b44678a5a119a235c52d08d5119629684648a5314b429445278a5a149a27fc52d09fd049e2a681268a8f151c093454b8a96049a2a4c549024d15162a281268a9f153c09341938326049a0cbc197024d05f60be81268303060409341838306049a289c513024d138e271812689c3138409345438a86049a26fc4df024d06560ca81268a831504093446388c6049a29dc53b024d117e22f812688bb117409345398a72049a29ac535024d146e28d81268a7b14f4093451d8a3a049a28bc517024d145628a81268a33146409345378a6e049a22cc459024d13a6274812689e313c409344ef89de049a22ac455024d1a16342812689db13b409341898312049a0c6c18d024d13ce27981268d1f1a4409344eb89d6049a345c68b024d1a0634081268d131a24093418f831e049a337c68f024d15d62cc8a88894f042425388bf0b160b7416987cf0cde2142269c63509a6049c25485748c9b0c8c3468a4a8c070dbc47844d38212129c45f858b0c060144269885d0c99180e3e784ad0aeb18dc46944d3910a134c07e8637007d15661f084bc89a718dc469849d11ae129c45f88ef0212146449144a782120b7416984a30f9e21444c988d6887310e421d84350c862d92102c5ab0aa2267a0fbc4ab11a5042608488ef05ba0b4c16d87cf10a222141b28afb05b6221416e87cf021223bc16988510d12049c25088d7099a2ae445f84a711a504260fb855111be1564315820513a21dd438682dd05a60b6c3e78851110a0424473857511d61a3c09384af094212a445f88d71796234a084c9d10ee2257c346859305361a44475869d09a6049c2fc80e713de262c301839d06b20d8c435810915aa1fca301c59305361a7426985f901ce0e44166420583ee154446f85590c560ac416e82d305b61f3c42888850c0623ac60a87710eea257c386857511ce)) (q (ReplayFast.packedGroup 6 0x340e1863d128e0a4c2cb8387049a18841018083034e14fa0e7c1cf11f60ce4089865105be1f4c1c488c3036e12bc116c7d308c6265c3e788fe836f0a4c3e98c89007e06dc47f41cf804a17ec0e741d188ba230a089c85505aa222419680250b4a044a0e7c63d128d044e0e18915051e04fc1d3402582260034437863911fa1924012888905f619543af8991039e23ec16a8855001a21bc16f87d30386090c4c388ff132e0a440258ccb040231543a080cb1932043413582c70ced073e006886f0c7223f4324802511120bec32a875f1322044c149871105be0b543e988550712230c0db88ff068a19ac50b803e836f0a4c4cb84af0326231a012c1b70226073c01288fa827f094c126809307a5009614b832d03862ffc1298b59004a024c09f8068839f0a3c31c88fd065a0034437839f074e073c18387f7031e061c4f841cf8686044c31c88fd065a003443786490caa1d7c3b289e90e660744049841107a614440e741d184a609440d581d1041a23dc4f682e2836f18e447e800d10de1924089840d036e08b4222842506561fdc1838ac504ea108c444832d12d20944134839e884721bc32486550ebe264413a82d510aa070c121824f130e1b7c16f88ff04021ca43e9432b86560ce41168421084a095c42a8295018e2ab2116c22d0fee108c42a82d708fe1f4a211c22d0fee095c195c711111108b6089840d001a04d4195822d11110f4e0ad87f2845b0cb40e18915051e09341d38269115a08b2195c00d10de18e447e8649036e0c1c32a875f132217ec20682d510aa090c4c382df11fe1f4c229899711e6018c1488b190942064a121c1c303d630444ce858b1186128c47288f3153e1f4a0dbc8fb036e108c196888911f6044c12183d310aa18a416f8c890b2e1f4c01f88c311fe128c257899711e61464195442388ae2b0422c41b791f6044c2d383d3036e1894212893e836f103400681130846018c0e1824d0b1a24ac0db8889117e0b7c42a89970fa506de29d81b713e1169e47d840d022600341e986210c521094211cc8704a10f4e14988fa8227269c31e811284870cb41be411388462224196811304861f4c3ae898b06ce0a1c1cf42438226108c44482d707a62152089c8f7022623ec2118889001a21bc28883070fee095c42a8295065a08fc0c38243074d144647f832d001a21bc3248ba50ebe27a427f87d3131a144442a82a7069a0b8c10681c3122a0a3c5d58b4913e514461968799032a064429886e889ff23fc16b84a511ca215447984c7955e207a211c423096305ac47f4423822612c4206842d08460b5442a84b711e6114c4f885f888a72a7c5ec8aab04da02ec065874108a607b42bf8674896f129425087d30a9e064c4cb44b18226194417387630b3a0b5442a86750cee05a421e845311e6149c25284a30fa6230c388819308be140c2a744538a320ff64f88a9f17b202ec06581e30e810b9e20584170b91044e089885505ce23fc1e988890226215417388ff0b8a070c14982df0fa614441c486071186287c1a342e7801a114c09a82e701af0a4c0e1832d07fa16f448a80d7087e0d8452f44538fee095c173c16b1111095e19c87b48227044c12b88fe852b0b5c3e94257852622fa089c5c502260b5c3e9803f111206545ac4113801a21bc08987f708fe27c2089c34d054e194409a830715aa13fc3cb875f022626444b88ae4839f325447b400d801a222431687d3001a22240e7821f85ae21520e7c359064a0a541cf86c70989003600688ff0c7a05ae16f803e801b003433c835f06de31ba0b1c2d510a900360b181cf181a2154006837c82c70034444812f913a23fa055c2df0fa500364d3800d122901960c1819701110036032800d11fe08ac0458169098a0d0c28383251146190c14a863d14ea04a412b816b11ee1f4c2948ae50fee12dc3b8877709ae257c39586530b4e14cc25885ab0b62114a032c163098e0194192823880cb04f40558065025d073e33981c3064a0bac26382e9043e1d8c0b182190112018c17388b7025e1d04032889b039e109c5a848b7864a0bac05582bc839f0c9403286bf085a1d040e78252910b144c2a248158b823182388c2df05b61f4c23f88368dd70b4c16b88370fa6162c00f805104b2032c05d8741168a20522f8c86f067e0a9c1a682371476298c28385d1041a1bc42f98b450bae238c47d4581939a2eac1cf83a710de1fdc1a1898b15aa09c41b0826d06ce1d7c42a88ff13221bac51d88f3095e230c2c086d90bae23ea176c46108ae08bc2ad88fd0b2e2bdc31081ab0b9a167c17685f10aa22b3446e88fe8be31dec2f985f111e60d0c37588fe85db169404482ed10de192432a875f0eca26443998a690ef61c4438288f311fe22dc42a42ed8b3e0224115888505da055c1d1488584560bcc18e831f0642237c41b88170fee0a342f1822309ae09cc47385a50b6e196c47b876503621ccc1698a691109239e2cb862091bf12cc3e9822b16d12376208867691b311741fc48d7918612bc0fb48d388c6049a2f7c4630c4914ee29d868f08221174461876d068d14ee20885ef01121474347853b024d17be14b868f0bd21a4c28a85c50c4a11642f787628b8b17142dd87628a770a5c3478183011217a434985150a76281c31285c50ec5231e23181270a9e146428a88f30a06129425180630fa6) (ReplayFast.packedGroup 6 0x3631e80750106003412b888881230f04429400d801a205c47b80750106269c13587d30ca2163414d835714ea215443780a511fe0f9c0bc869b0122173458d85eb10ee17b4208838f0aae012c56983e2814b192418282a70b6617ec1a68a0d0f2e1d7c37289e91322097455182e3046e28ec0a982130ba21144313873f0d761b2c0ef8bd1014a00cc251850b03a109ae16b88550e0a0cf40f5858d118625b45a280f1068d095e16f82d50fa600fc42a88ff04a32a5419e80ef11d108fe27084ef0ec504be0c1851b024d020e04187d300ea04bc11f825111120b5c42a8b0b180a2d4c04489f1032d08fe04187d300ea0a6c16f8888825f020c3e98075025e230c121823f043d090e14e86b0847f23fc09788c311ee154403a800d102e08fc1288889053610fc08983a50486060c0d5838684a3020c055423f93e2020e09788c300ea020c230823f04a2265c47f423f90aa0df412888ff025e230c02880750b2e020c11f88f7001a205c14d86d9134e28bc0bc865103e20bcc2f482ec84a301d409788c30b2e03f447b8551001a205c01f88890536269c57b8a75035621bc1828acc810703f409788c300ea020c47f803f1112165c028829b0db22bdc5178627168a29744f081f084870bcc1988acd11f9020e121812f118601d4041829b11122a540b1408380a2165c04188e3145e08245a281f101ce2862121c12f118623dc2a880750b2e014436282510c4e082410580890ba2075c0d58965119508fe07e812f118601d422e823f111200fc47f82430302064c04482518b2e2982121c0fd047e222401f88ff00ea04bc461845d11ee154400688170a9e049c265851d04860c442d9865b0eca1ccc2af82d503560e1c42a424381fa08fc444803f11fe01d409788c308ba049c2a784c311fa13bc64f8762847f01d409788c3045b11740ca854f024e130c0bbc597053624b2097c8f70aa201d400688170f3e228c1f48039094623cc097885502ee222414d8401134e29d42d9886f060a0a9c32484af032a0e941d38343065e1fdc46b88ff159a19543cb81b3035a1d7c08c811d075a15aa108c305128905de25188f307d200e425a84af007e07dc47f412f894623cc47b800d102e04bc44489a7062216cc0bb8bed0caa196c47f864910de0dbc60685a10eda08a426b82e9064e1fda0bbc5510ebe1d944b187330aba0fac16f88a90fa6075c54f412f894623cc09788ff134e128c47983e9007223dc00688170c8605dc3b884b50fa62aac6238b6082ef16cc4af865505e60c6c3dc87f6825f292420040d794aa2654459407580ea21bc06b8855025e0df4040835d003e273414a4081873e0e84040801e825f0c741be40d780ea21bc06b812f06b22f8c1d086c7003d04be44480d700ea21bc258836f090623c206bc07510de23dc00682f306520c9c18e88fd11121bf406b836f025d035e47d88f1147e23fc6068a390cf209ac3cd80ad134101d603a82e111f6003440b80d702ee215415382d5111227c425784a1134e230c479807900a21d7c37289e91322069c0288331065e2154179800d057204440868397131603a42f88b4511fe2dc410041a786860e3c1c6810f0222038415a8975058905de06b84a107fa23ca06bc07505e623ec47b800d102e16b406b8177066223f432480790ebe1d944c88733034e21544788be10356084413a83a50812060c0cb87d30112301427f421192ba28fc2e889fb11fd069e32482d70fa606541d28275003e2b1422281270a0e147411b88fe82ef035c44482d505be21543e9803f11fe265c1668aa10326012c07387410196044206bc07511ee035c444816b11fe0b7c3e982d510aa10f40c9804b0572044206bc34305e60b8447d800d102e0cbc198838f071a1fdc47e864900f21d7c4c880d711fe22cc33684ff0a0e1f4c0938549084205dc23480510b16044415a820a82ef0e345a4804b161207ac15a820081af01e43b586ab0ebe27a43248381068616b43cf88a306ca104442a808b054e0b5c3cb82e30fa6045c08e82110426083c584814510a21be405886c309ba05dc419407591ee01d406b8113034e073e1b48411003e065c1d341a78226003440b81a7134d06de21f81970009069e47d88ff0c9e0d0c17080790ebe2644459866d09fe141c3e98195000a0e9c2a4812710aa2d2421086eb08d105d608c811d10d9044e1cf83a10306007a06bc07511f6003444486fd022602ac07e80d7007e23fa089c13505be1f4c006881705ee23dc2d680fd007e269c31c88ff0c92257456285d1088a19d433b82d50a2a146442a88f3087a128c25b804b1186140c0db8ca1164d01d647d88f7001a205c2d689f101fa01d444486fd007e0bdc47f80d702ea269c324895d12b2173a06bc7f7018e0af45a282d51992215203ac9f111f60b8403a866501ae1fdc0c380c7047e0e9c1d087b91692103c0fc810681af23dc00688170606269c327800d102e16b403c84af0a62128446188f301ae2154375858081af1ba4077844d145501d64f888f7001a205c47f80d70fee0c0c4d384a111e6160400f836900e9035e0c38835074200961b4801e801b269c012800d0226069c12b863d01ae251a0d3c1a7111106de2138502834f044c32880250b4a073c0d388c3038618f44a3829304a61c4416f81b7012a1094233822c834f073c08980250b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a344834255894620c440888c911a22d3c24c41fb8812068c4078a2e83bb0d8c16841a581ae0acc02c8ab913c6262c5dc801f145e171206bc05915720f9415989e3131629f45dc8961003e28ba048c059081207cc04884cd0b2e16541f28473068e26b40d283f5088a077453380d709421cf206bc409035601640dc8aa106860d640fd80d7189216c42d684a11031035e534891d1232035c43a41fb8e5e2644250835683bb016426683e507ea117c40d41a5935a16542cb84cd081207cc0fd83b513a60fbc1e4819b034a06e421381dd06ca2a820eec4cd07d2016420481ab057e18ac0c8898b087e095413985d1189215444fe872f12c615bc2b881dd094211b2315c63f099a016459780b1019201bc34b843f0be20e7429683230b62128441c8903092b20644388295854a0a52213c059032a0bf45dc87af0192153c2a3806f0d1214ac34b8417087e022424a8272868f01642048091099a165c2ca847311e612840ca86b7068e03ac1f7802907b21a5c2058427132e14ac2a3434780b2102404884cd0b2e165423983e5032a1adc07383f5168a1d0422f81b9132e0d1c47f447387ca00bc015842111e61284235c195165d10861b682fd16120fd4210846a868f0f9447d88f7106e205c2eb85ad183a1ccc3a589a90bfd02460488473081207cc54f834688e7024402c803915620acc239862b0946102402c873d121606f4351803a8c5711cc159805900722ac4048840909461cf459f8839037206f440c803b12062d3c484868d0fea12bc315469b832a1094339c68f11a610fa315c195081207ec02c81b9037a00ec212868f087e118c2fcc6af0a9d11ce0488409005612bc17ec1950221024620488c305660bf437981c9039a024217ec409037a06ec048c09110610ace07380bd0abd024602c803b0d462344464855100722ac446288990f2610240f981ab186221a4152864f048217e4379819b03722a844088343087e2d3c17e808b119e1a343fa87f1161202c43bf82b30dba27a46638a63177621342398213041e045c04845f98812016401d86a311a223240e28811169e18dc46745f781de16f64f78ac88abf27bc4c58106881310242fb810f0b7a10242af804b03ea29fa2fbc5bd03ce157c2fb45bd8abe102400285bd003e0e3416845f781d60b1c54880888813113420445f1874a2ee400f455f8be2128c2af81e70bee03ac04485a70202039c2f881e300b217e4066862a8bf3121c1f283b10bf21bca315c55f03ce169c2fb810101d6022407380590be2121c1f281e3093a230c3a0802d0bf30fd4250845e8bef17c42af81e70b4e262c0f1810f0d6601442fb86f3017a25322fbc4a30be317c42af81e70b4e262c0f180590bee043c5dc80e701de02241f288c50e7a033401688f307ea12a422f45f780a2012c3ab88c48be3157c0f385a71316078c2f8810f0d66012c3ab873d017a2b5a2f8c55f03ce169c0f180e701de1cf40668ad68b4f262c58488db0215157e538820104f3012c21f82788933128c46784a10cdd0d5e483890b116621c214ac2fd12ad01660f5890500b22a041004059950224141ab81eb0dd201f402c88f1052a06ec0e48a9f06ca17c202cc6e9032201ec03e826b035624141ab83fd03d62d0c07e88f1153e0b3c1a183650bf200240dc80590ba217dc20684170a56126431b8111016203240378b19088a169c2fe855f1882128c467455f8b5617fc3a3874913221cc44af855f153218ac3358bbe8bfb20f448d8875103a2c143ac44999686190424c85fd0cbe0bb22fec4990cde15222fcc1eb153e23c41b282cf01ce1ba40c8807d120a0d5c2f585f1926a17dc41f45eb805604422e7c02b0b8b1bcc251873c8b4f24141ab8b430b4e23322dec2010812012c53f433d923e09ac269833d11e20f8c025827117cd16c625784a1119a133448345a78946241a2c0c19303020222297c76d0cea027c29785488aaf064c044453f88be022229dc6750cf214be21e843304e2326a288c19308be049a285c45f0a9d13fe466863b0e1112de231822a896311742a7448385a61f9431f849d0fed11a631e87fc88cf0a342c681e904050296052888888a7114c18e86fa88a72d9c432444d8512262a21ac8370f8220c44db883c884b1a3c0ca83a485db19bc17641b7853606dc347839e836f1a3c0db4423895a1ef2200c8270a5e1f9a1fec1eb18610f4e22e81890a9d0e5e15a884485db06dc08942b585da0ad425687e084c309840f8435d8d1e2d62195c4450bfa2e1a15ac2b50c7224a215ac32b11a218f448e835d0c7e23fc19588d100a212a4041880509b6194431e82b5163e196c43e82f306260c6c44b882517fe0e24147871d13f20b9c51442b58c7e23fc24e890b0656234425480510c7a24743af876512c61ccc15a80bb0e3a2fc41cb886305aa225c0ca810f01da007c57b82010b16075c0f085510ae602242ae83db08be2db2041c0c701050f062cb845d07f50e5e586837d81de11341ee435d8b6616ac4128389124d0d160f48a26856b014408680ef10c60b5415a8896865718fc25588fe865316340f5872c856b0ad4176c63f11fd0ad625588d100a204442548194852b02ec073893084d70cf4073890e84af1b143124237801a31920e8ccad0fa506364578435003d05e60c68088814b0c7443740838312044203ac515152d) (q (ReplayFast.packedGroup 6 0x16c028809081cf07ec12a883d00b6043412c811101ce06240c9808904f21d0c65c8997061e2114043c1dd010e0a0631b8842810f128c41885970b16021c420427983f6096408881930112079c0c4810d01ce095441e805b090e002413c81ab13a607142428807061e307c26584eb09d2137c4148843001619242d986590eca1ccc534858f107d09e60fd82590222064c04481e70312095402d848701ae081c100846f0d8a1b8c13c84e900da00c41e8809084f30db401d857c84ab26fc120c49d00b508f602888d883f7128402d41dd83ce016c2438a5d040e08240d582750d8a14144208807043a20fa0adc04b14fa0fe43a181e3013502860d58a688123128c418405b81220df402d40918122016c077810f00a2012c54f81e703d6028404441078122016c0778a9f03ce07ac04a83dd01121adc050c16900722d8204ac04b0326043a048caab00b5017e002805b01de27fc02f874d008a2c345ec8005019a22240778aab12a6056c0f380910111017e02d8bd9000a03bc05e888900be014458683dd012312a40c9405f80b62ad454e81ea80b70014445805b00be0c241888ca480bf0244002888b00b602844388a3901d60254488873d132e0dbc17988190502291c220805f038a0c2c1298b170dce08f421688d481430bd417c82f710721fe423f8818812b016c04880051116078c2d083c910e20bdc40c405b81220014445805b0022078c394809516ba2cfc62940958566240c05080051116024404a805b03c6168443883b5120e0a141f740a180b6078c1e48819012216844388c110566240c002888b11d21024483405b812a024402d8241076200b439489d30402044404e82ca80b70284048899700f602540fd83b113a60acc48181eb0aa2075c08383b5114e0fa41e8838711e6241c2d6855d0e5e1ccc4b1876503ba016c37f8a7883f707ac083822f012a0ed415989030122001c073891104f2265c50c887100960bac205813104aa0a4447983d7070e241c1428ca303f50a4605e80ae84ab0acc04889970096001c083822f18aa0752083c09505660244002888b1032041c4888241132e012c14882eb04aa0b42175c007135a0f62168c40d0852018c3c5410790320254048872913a60ec408382010382141421e82d0820f20640488729012a00b406b8107068e1fe2083c8190122041c48381eb000a222c09a835705d60c9462942eb86de0ba417589a116a90d5e0f58095076a0acc4818871050a07760ee8908850b15442d586490e6a15720eec005111618e462941078526238c0504095820e0254483859701432314002888b09560b6c14240958566041c2378091000a222c2fd81dd007601444cb80a103c607cc16d883918aa0fd439e809506ae00c2050c091048217ec08382b303ba00ec028846f000a222c4cb82db10722cfc10080a107e9077600281dd1032222c1598903012207ac2d08871081316b441f85d1070a1d244af821107df0b6c65241dd83ba07ac1e4c09104821ca44cb8c11038232e439e41dd8bf6041c1598091007601440ee8839152a32e459d8091132e18fc47984a9058f064c5974285907218fc4794279850a0242083c2c7020d09560e18c52820f0954048899700962314002888b04f212bc39e819301ce0b6c08380bb10710956048899700960014445825518a509e61ab84af04f10d5e0658c52858f02444cb8051058e07ac04d83fa858f01441f283f685670acc028826b07ca25f2159c8870c7623ca142cb1719910246002888b121603f40ee80911071077600282db11150166002888301fa0164025899711a2077441880918c7a335202cc059000a220c16d8c551061016615988c300b21bcc0f18a9f1301016600288830122016206bc28517810166002888301ae01641ab88d10e5200ec163820685670d5c4688729000a220c159805987921bcc0dd80588793072402c42b386ae23441e481e703c60acc37943c981ae081c31d803a86af00144418a231186077431f8830868f277408842c783ce0ace02282b3118a1a6455c89510a310ace24e84a11186033412c85570221035e06b81dd106109e60c9811081af24e406b859304f20acc06586f303c62d72159c63f11860434077898084f3001444180fd00960aca06bc005110603f40ee883104f2012c06b82b3932e33544684279800a220c07e82550de618f40e4820b0c7e0a7401f8997056909560f181bb040d077600282db1105035e0028883012318f402cc2db1061001613c85f7012212a406b81dd003e08242048059032a09540de800500761a8c34d84250d1e14ac261843f08c6153a002c0d703ba007c2048195022216f4073809108ee09540dd8761088606f40dc80b1041206ac02c8597000a19bc15985fd107212544834005832a04442f88005087e050c28542b3893a024212ac409032a044401585bd01ce324c04841fb907221c43fc8903103202dc14a41a588c600ea06bc40903ce035c02c80ef07ca078c07389d303e60fdc2e785a6804f009c3b740d783ce2b22048c09113c6262c0fd80d7034a2f6c3a041a58122278c204802b0b4d035e4f1898b081206ac02c8ab901ae06940e481cd0056009c0e2855f05fa03ac00f808904121dbc163844515220e7417982550d461194205840d0a4e15fc33e425584aa20e448589031032154456689db1212) (ReplayFast.packedGroup 6 0x20e425a88310966017404788410d1e117409783cf014216941c240a194ca30643b283870e660282047c64305ed01762528839096a1564418401b9086190c16f882b095a20dc2528839096a20c425980fd05e601744148c4517fa13b417c818f0c76210441e85ab003617941f0848d0a36144c354814d029601840338c2b0dde022445281ed0b1e15f200dc5d70d7a154439787470035017625688370a560bcc421864305be20ac2568837094a20e425a8831096603f429f88410b56023c18d87e509da063c02e85e5103e1bbc0cf814a80bb063c27682f30bae05f433488ab0a0e0d0c348854708aa2294082805d0d7e1d0a0bec7710eea1cc4387817d0c01023e42188410b5612cc2528839095a12d441882df0ab215442eb82910ee21dd4398870f003729a42ae86010bfe006c04783c485232104168882b051e210c321866511560d0c60c8c1f0521156640f8c188aaf26443ed453f8d1e117417c812f0fca0f3c18d812982520b42295c63b10790a5e14b82d08a4f16e4598431f863e0b4227cc4cb0a911336265854e84c7098c33b44bf882a0d4a012c02513160d9c670440587420e9c5a4816504c602221dcc33505a10c0e2a883b9077a1012170c30305c212e43f242e185c213343f342e1897e12ec17084a9032a13e4285cb2f14d913e605d80cb0e4e06ec5368195057e014435b84f901da120c3fc44f9803e0e9c100839d0d122ada181c303100619243fe82f3157e1d7c37284b90fca289426687e7054e0b5c3de84d50fee12a4255849d032a1fc43fc8051165e1adc0d380bb019603b43d58727003e1a2451782b50b1609561a6825489ab12e431f87e4899b12e43f28005097f1ef425684bb8c7e1fda25cc2dd05a61ef400287e686070c0c24cc4990fcd00961d08025074d12661698b7e86072dfc00282dd0f7908ce31b89f0846316cc108417d846608c453441758606193c5dd8aa302e905e60be8178892b0014427446d80b6215a227c27f089d109e4e78c190f810f6631c82ff90aa0bd6169883681a706c42b1405d89da063c069814b00ba048c621808885a30b4440882f508d90b4624c8b41092a0bd440b82ff1046109c40684a9095a1efc0ca83d905e60b443f18307101627341d083b1853208aa168c427101a12a4168880905a60ec217fc2f5102e2d2c25c87e307b212ec40582ff0e0112ee24a83d905e6109c40689cd089b113448b44b985ea205c5a58427101a061c35b849501da109c406818707b20bcc00f83a6892b1254254849985ea205a24ac427101a19bc344868f1046209441084950b16165440e8427101a0b4440482d305ae201c1d887bf0fc60654028810f01d203b42038bf9003e205c10084db18f51256213880d05a2202416982d7100e1efc0ca8051165e1adc05d80ed17f211ce00f820a8897117c02783f887b30b44404844b07b111be0f48ade88db12ac40b446b8a321db430f841088970bd440b8427101a12ac2548811095a12743df88190896209434485190c3e10443d5444b884e203417a8817095212b43df8195093a2064255881108962084347845d0a9e049c28981768897109c40682f5102e18e441184a9095a1efc0ca849d103212ac4088051165e1adc05d80cb01da2fe438c801f04020ab40eb81e504f22072221c0cf08d5110618e808080ab16ac2a88be10cb6112c2ae84d5187e015221ec0650a92153c28e853e885317ec4e388e682e705cc0b7886a884f0b4416a88088817153c338854688131a1440942ad80a20ab21fac4ad007d0ec640383b1031e201c25684f90f7d0fbe1a189f487bb1b2c350402387aa008c08843d985a6201a17ac2d110120b4c17a43d7803e07e465e437d8c020df42ff43c98a0e151a155c2ab18f90bae34783a107920e7a168c2eb05a10f260c183ce876318fc40b42f7957e1af43af42d185a20bda0d2c1eb0b1606921c2c68f0f010be6347818f09da12c2168c2d105f10df6047886a86af23c462782ca868f1a1c34980650a950c3e0eb8b2503d50be640682db05f10c2e251805a8613162c2ac42f985d60bde40b82f58c7e201a175c24116950b4616e80050f7d0ace15982e5097612fc32242b38dda27a4319875f09721962156c59504150a7634780650749090e21f839104850a461ce839f0a5a019213ccbd3174901c6337827900e20e9213cc1970cde0e9212aca3300f108f616483a5196e065c0ac800700220754100838700a507ee1d2839f031e0cfa0afc15f099107760f5858b11e206961b1843f003e2baa0a0c2930d1e06dc122862881ff165c11e4003855a000a073c51509c2152a04ac05b00b3128c02c40918326012c05181110bf205042a74087810e090441b408784aa07ec02d848701ce033405e80c90e86077404a80eb01fe32e4043827901222a840ad883d0aa20f9440381a5053a210401d85ad07ea0ed43d7855d0a8e153c39986710e9631cc42241a581461abc2fc806f0a8e102c338852a82b7117c0d2409180b6121c13c83e5010e039c05e815b012109e604381dd01ce033405e8743012a03ac65c880703c607ec12a883d00b6121c458883f108217442d683850e921cc4251883108be162c26c83fb03563342043c05b04aa20f40ee80e7019a02f43a1809501d632e4064830f132e21140438088812b07740fd809507ba043a073c0e703bb))) (q (q (ReplayFast.packedGroup 6 0x1d9c37289e913221aac02e82e502a6097451d866d095a166c08c811d07be1c8438f87230d76270437c81450066015c5e881d90d3e085405a83bf0b6a04e4046841c834f23ec5ce847f034e08661698840834f0674483807308fe0afc0d38363032a101435b8218834f0d8c43c847f054e23ec14188010662249458f84ab0ebe23343728051034e1eaa0cec49d11f501ce47d84a900e506360ca86890c3e10440a5854912960632039c8fb06c613fc0ce88fb06c61a24039814b173913fe34488fb08221274483855f173d11fe47d885f06c600145ce444d80aa241a210c4a911f50d8e1b1889287a318f431f83f511f50d8e16d88410c7e23ec25687dd05aa090442f4351895a0d8a141c28306a22102141c28306db0b743ee4363965a21021a8c2830fba12b459642838506031c178c2a110810a0e141891918ba0a0c48c82db1126061c088805109fd07f60fe82d085070a0c150c2db11260014169885e85070a0c0c48111009601142ad810b108211fc31f82a1057a2eb40568c84854323ec197889307ea0b54493899710bd0a0e25488fb13d60b6c4498187165e279a125c0e90215086601c849283e7309459a41b584320b420d7c44d1505051e05d8bfe81e306bc0da86d2804b1a0c01240c18402080c028803a80bf092c168405595da0f84028858b0612017a01ec4a1095e12a4169803d00b6215c42a884f00a201541f0858b06122bb402fca7d12c1015625484af094200f416982db0b62016c427805110aa215c02f805506da0f44066863b0c6e132c088810d04b2216c430898b003e030416881c50402286c0eb826f04da217c2108279091619f443140c1836216cc5c48a6880ab12a425784a1007a0b4c16d85b100b6215c42a884f0b4e1f9c028805f01e203b4074801f0e9e2284517885f0b2a216c06085b100b6213c028801f145e165442d88a110be212c42a82d1178a075c0f0898b01122cbc04580c90fce18dc43084d70b562e242d5855100aa1d7c3b389630e1e15c42b985d907b600dc19587030c0a1b6c14140f180a22e6408789c30fce262c0bf874f051207844508a2f178a217c2ca82d110b6030660e87330eca330c186403d80be0b6c16984a1096612bc25487cd0f8e1f4c49787c3103e073c3ef80c10f8a00f45168359183e30c43de80f301e22f9c55084d7003e1d4c54787d9028e0a843ee85ab0cb61d9c4aa870d183a0d420a3c3d1009e03c407981cf0fbe071401581f305a212141fd83f7169e2a4c178846109162d543f040c189660b4c3e1892f039e1f7c25787cd05b61f1c40f84a90fa6017c250864901821ef426b8ad50ebe1dac3b28963130a1ccc31d87d90aa2051c16883630b7a0d440d581c518062b9c2b087530fba02c41da8c2f0b2e121459384c30a010d463e687c705a216f4147881f0aa2035c100820b03ae0c3c2cb85730fba0f6c01b85ab0bb20cac249870315862f9c36d808b0505030616987c3039e1f7c32482db0f8e207c06082d106a2051e2d981b116be29a2060c33306c603043ab818b00c219fc1a181468b7b013c3ab43639542078c3ab8363009e2f1202fc4a1096612a402f85bd039e1f7a2dec2d300b6168e42a830d8c6e218202fc2db05a61284257865106020c6418685a300be16c602d884880bf0b6c169805f0972213c2d3c0c90e0d168e18c83010ca20b4c259893d0f861f1401e87bc861b1284254886f061a27c44798a2110a915f63258ace8a1b20bc07d807b151513ae00d87c08153043c0548110893706541aec35d05a111d600087eb07a6220a204c00d106d08ce26f888082271a2408941cf846601c2089c1cf02250cd621f839e80e30cd431c8070866b1a0433787e104af099c3e340718f8201c44e740b38a261522038c7c10d4e01c43ee86350fb218dc3e982ed0fea11d419a87bd0f8a0b44059829511e212ac0d287cc847b11742c187ca80e318d431c87c1139e08f403842438486069211ec2570fc2099c3e3849b0d16102431c850d047901c612b87e104ce1f1c204850d0d1618e431a87c1139e01c42a7423d8536065c1c7823d00c901c614d868b08c610fc038823d83ce1d5c11e449b84ae1f8413387c70c721f0417689ce881315f42dc82570fc2099c3e3868b05361e042758aff0f99095e12b85a309d615f43e984090bba1f5422e849a8b471a2c2d185c10b72061428a85450b8216e40c285150d161e0a2d1c6370fa6168c22e8b128b471a2c12b86290d8a147433c809d0a95095e34582570b4316e42f085a3163619dc134851d01121b142f742578b4e095c31b85a10fa5095e34585190a2a14743ea81850b82095c307878109461f3212bc45904ad169e27587d30afa10243ea85970937126c3e645a1895604143e6457f83d6162c04c457d89c213bc0c2456f8b72170406f45638b7e0b422afc5190c3d028622e80a08ab30b7c2ac87c08a5f1464297455985aa021c41341c78b2a071c57b453f8986049a235c45d0f390f2e2c083cb08aa11ac1fd452b802a002c00983b288d7049c28e897685f312b43ec42f791c21f52148c1c705a107b651781f0833f16bc300414b832a1a241d2410588ba1a142a240a18b02049a047c2d510550176153834d14c5006e25688370c6e12d441884a5107212cc16f882b00362114344846a803712b441b852b0036210c16f882b094a) (ReplayFast.packedGroup 6 0x1dec1f08453150e1f5a0b0c55b08ee0fd444a8161095212ac23a41618b6606c40b0441b8ab60a7c23b83f5002e106c36744238482212220dc4a90d1d06260c4809a87970f842e8849e872f012c0548c3685c309341dc83a682ab05541be42b58a62194a064c0c901350236046809a816713840594247848e026a14fc29f056a0b4c422429f853e0e5c3f0429f856a2114431800505b6225a11ec4ed013508be2c081110216012c46d418f977210720b0c31909b602dc0b0418d847a12c20a5c18f013504861838944823f09bc10041078d1e0a7c175409b81361fdc26a87eb029612ec04dc11f01361fa408387eb14460b5440286030fcd041e25687bd08361f9408f8121031a041c0dd84d914d90636090809b0fd2106c3f284ad0f7a047c040831d0c7a02ec0a382bd09561fc42c5805104120e6c117412188361f9425687bd023e07a40f2898b020e02ec285410788361f9404d87e9095a1ef418e81211375026e254841b0fca026c0c6811f08ee11a440281070fce0b5416b87eb0f7a1a2417084ab039616243f885ed02120f2c21e85230a05041e211849d020d071e12681c688d3026c51187eb08361f9431e82e088a7162c028830915da258220dc2db09721faa0a5c2db0fc9026e04d87eb095a1ef408f880114462014128814a8137047c400858d0536026c40283e70d0e189c58a84110952118a04dc801023e026c3f384830ff212b43de84a9032a106c16987e48837106c10887270176092a108c0cb14b1050632185d10bbe19ac1a1829c81370634401864310020a6c08f858d07fa00140f587050fd230043f8800f040623c40298343013612bc34781410c52189c2d285d1174e08420c6c6390fca126416d87ea82fb044c3c0411f823e1fac25687bd093a016c0a5c2d50fcd04e6347846a823f12e43f284690932200c0a58643027212a42a8818d084612e43f283810fda1df424e84ab0ff21fc443987e702fa0bcc2298a65159a0d34153875f036606b4159879713d226441558153023d05f60ca859b100205f41a186b70f460e722cdc68f08ba0e9c09783ce82fb190c2eb88ab0ee205f45c6418d884604e424c88030296190c25c87e5144a18f43fe84a9032a0d744008325049a02d4060834303ae11c423d8bdc827312e43f28499100604e401985b308d104e625c87e50932200c09c88010b5611a209cc4230b4a126440184b90fca18f43fe85b3089a0a5c0c680bb0e4e04e411d8217131612a41ae418d89720cfc3f2414b900a12a4211814b10021a2425c87e5093211dc04087e905c212ac0e587f1055a007c28e818c82971a2425c87e502960da42088365079e118c0cb87e706ba0b5c04887bc82970a6c0a584228933108c00284988ac309c42c0439785ba0e5a2afc29b0b26308c14e450d8d1e137c289854900ca123401c85f4853f08ac0cb829e8a0b09b41d24501895a23f227fc7cd095a230a0f6c1ed04110b4600a82d0890312040168b8087af069c019886485f30be447b430387860c0a168c0130016250c3a94147828e0b420e3c1c705a108be11783d68283050416841fb845e07ea048c22f0121035e06b82d0898b286c168413f827e0b4223fc62d05a111364c682d0884327e4168441d8a0a0b42202c91505a10f463ff82d0877f2304168434f869e0b421d8c22f0cad0e2665c82d0847308e41684229845e08a21b6c38905a10d8e63682d086a32f141684247848e0b4219fcbff05a10ce651e82d083830704168433395b20b42196c79905a10c963dd82d085e31314168401980320b42154caf305a10a8658782d0852708bc357428f948a0b42143c9c505a10a0e11789d680c301841684217842e0b42129c28705a101be117806e84930924168424f845e173210dc21b05a1093614782d080db08bc0364227845e089a122c24f05a1019e03382d080c7018c16841d5845e075211dc24d05a1086612982d0838b08bc19f41c38b760b420dfc5c305a106e612282d0834f0c94168419d838a0b420a2c1b905a104e60df82d082270a4c16840b583860b42046c33305a101ce19c82d080670cb41684017802e01cc3ee4017822623ec254808d1126044c47d8a23124e02d44668033002d044e15089ea816b0a8442084ab1659005e1508841190a02d42c584d90bda07942c0801701962cba019c08d112600cc089892712222d32089c2a107a22102046c2a1108218e44928033016a0a0c400831d000a023431f88fb09b604e40898195124e190c329875f132212ac46680510d6e1f6c054850c81030c7453a83b1010104e605a84a9095e128447d844d119902d603987dd05e201cc3ee8283100222d43d98639124a18f431f891911f6154426d80b510be0b54449808d0272249c32186530ebe1d944b187330aba12ac23c83c3093a15ac16082a9047504e605a885f05aa224c019831d0c7e23ec2548112816b01cc3ee863f048223ea046c0330b4a0e0418e863d160a0b444e38147131a28a400b407385ba0d4202bca2905a100ce0198057108100ce31f803280af0d8c02b885f000a0db202bc03305a627aa019c47f043223ec5ce842106c600cc47d80570176032c642801703ca13645cf4057832a23ec5978b9e806723ec25481a7033a21e423f8073124e0d3432782a711f60d8c1418801116a1ecc3378925060e136c58f875f0ed6)) (q (ReplayFast.packedGroup 6 0x66605a8198855b072c156438585360e121a2c58d068904fe04e813e8977001461140a58156029225cc0330899096e2dc8ae28343096c0d0449985be1262253ca23015510f605588888107212444482f3010610f436840839112129c0418882887b136c59984ab0ebe1d9444189910e66127444584a9087a224c25c858b061213ec2298b29172207a409744b98c862f7c13c443d80a203fc1b683c1087a0f82041c09b095a1f1c02884a9010510ce2198894894f12ac444449985ae2122239c82b05a616c2235c8570946213a22cc82705b62122219c01d002d05e60bc809a8817145414f40f381e6146c24843278d020a7a0bfc01f02fe2b72128c433053d053e16d85588157053c0554163864e026a055c1630816005c44e829f0156016c1288487094a128425183e508b21f4a205c89d053e0e042fd82db106e1024645854d05aa0b7c42a87d300b62a546028487132e16040258a51168a128c108811111861d0422f8a4d15420f9420584811871053e16d814e88b303fc461442193e20072206c685053d0efe5b98654868f146414f4293877e0d1c31f88f7010a0fd405d872503761274255890311920a4c1d7805108e50fd61c089af0c7e23dc5978c8e87b30a6c347823e868f00141a3885a8527162c028800507020f6405d80cb018e033c39288f70c7206ec25489af021e03b400f820103c21064044845f014600a453b854712960a4c21785c9006608ea1ecc05105fa0efe25483b38c7e23da177c051000a216c14d859711c628bc177834785a620f2177c05103921c9405d8a0283df23dc0f7891b046f12a400e41ef91ee0fd4073800103dd086e002885a83df12a434784ad0fb212ac23588c8837f127447b41998066093402f418d84360bba02bc421049a0b9c02b415182a2026a07dc43f071a118c314407b8d1e0632026c07b08be01341fc810f01520f8407d415d89ce026a083c31d020d055e143824d0dbe017a09dc831020a08b43e6410591ca03f416e80de81df16641df40df8c7e13aa012c63f0811007601280710c6e007447240b38bbe188201fc1e90af5007600e84e10d1611744428637004a02dc03840258d16007427080250c6e065423580b3113e09ea012c6370c721a2c012829f0c6a00fc06f8c78807f18dc01f80ef016f12b4656403f80e203bc31c80250c6a17ec01f8105037e18dc05b829e820b18e431a8637081900fe14f86350c6e00fc4448c51111503be00e851301de29bc03840ef81de0074270851309921a2c2a48545091a05e409d845d0072177c0f786630c2a15e2077c0fd003a138428984c90d1615240ab809f0331037e1fa8236816f039c01f882b016e222200ec025053e00742b78637004a0a7c00e83470d1603bc06f8459020a16343144105804a0a7c00e80ef01be2234345828b08b2161c3fd40ef804a0a7c00e868b0c6a0d1c077815d0b3217ec31c8105077d0d1e31a8639004a00742fd863707660f642dc868b02fa0d1a206c68b02fa009434585fb020a12e21ecc34708ba009414f801d0d16037c2e085970f490ece0828c651111041614f80e707ea04144154347804a0a7c00e83470c6e05721a3c01d004a0a7c0fbc47702c30fd4588415d9112239401f412f8b022622082c0b7095a01c2073ca5b111d007634580e70b7218dc00e8071020a239200ec0e7003a2b2a077c68b02b900760ca80e703ee0d1c1dc85b90c6e103434583b301de11740978127079e18942f180890f2a007403740ef8c7200e407783d90c7212ac0b0883088230b4c42a40ef81de331408586b301b90ece07385b90d160ecc255849d020a23121d9c68b0b7218dc479810518ed0ebe28d8a8c868f1a2c2dc86370536041411f88e500e1098e2f189f6847f06541d341f78d1613cc19b875a82bb11742c18574820b0a6c3c040e7820a039c22c868b004a0a6c3c086290c4a16342b6842500e218dc47241058d160a6c0738781075e18dc255876281cf170400a800b002624dc2e080150016004c1d98637102a12ac07f83ae804b1a2c25d810501ce1704012815d0a32145446a84a500e211ac276415d804a04143458347094e19e2012c0e70b8212ec27080150016004c49b80e70cc2009408240e7820a1a2c0fb815d00ca153c0fb868b020a057403280e70c6e12ec277823f05361e0425583ae83ef041423184110d1619e428e893a82bb0a3431141058d16041431b81f709de11643fd84d50932098c0ae851907ce160404483e5184213fc25182f684c717a4131862483ef12ec281863703ee1d8a26ac68b09a9140e345851509c213562a4809f0a7504162e084bb09aa140c31b810509c208fc0fbc0150016004c0fb45038a32145446a849d0c6e1d8a26ac5c10976135428c851511aa13b625183ae89ab12ec34586371292128c255823f0a5e23ca25dc68b0b4112e611b888889331a2c2e084ef0c4a1fec13186d483ef0ecc24e81f70e79120e144839c88eb20ac521889488d3023c41340d581aa026a21ec3b50b662aca20dc7450e2e293a1e9c3cf084901d603a829e854713ec42b416189560584116c00512010586254822c816f06c42ad829f08ee0fd44498161016e0c5458884a9093a117444585b10b2e014421e82a307f615441da877e82c30a7c20d855b08ee0fd44498161013612a4255888309e60f4a21ec0510b2e) (ReplayFast.packedGroup 6 0x95c2c0812702ce146c35b810f07c60bea0f1c58d0a3e146429a816903a500462c6842d002201d400e842d049e044c2c6805903c6080c0f481e5044e0e0434780650c4e0d7422e842d0467090c11982df89be0d04168c2d31149090e43082d3108508ce11982d300022152119cbeb0811089e24c80f70206039c0b587c7112a020c59482bc8207137c081834083c70164216801d037202d421383d901ef04d40a7823280eb159421685b700b200740f180750d1e18f431d813480eb163410181e90c4e03dc29a854108c611741d2808902ca127c24883e28023103403a801083c716dc02c842d053603de07b81c5917a040e16a888081ef00740f14059885a007408180590652096c089860d09a6093a02cc01d00b203dc21681c50b6e089c0f1c4df0c7a04d20e2c1c5003a016407b8103085a16940f182d1044e093c26f8113087a090c2e886070c12080c0f3830f07561ce4398851d158e0ddc1c384fe848710f4121816b0da10b46353859d09d6090c0af82c98c7e10f2121c40d0a3d078e3ec82df111d014e313820b08c6014a0e2c05901ee10b429b84c30a6a089c194859d03c6189c362816902ce146c16483e503ea0fe40e241e380b203dc2cb81c58f42041412b834681ef040c02c84cb003a0a6c0db82f3038a03dc1a1824303c6141c146c1050fbe099e5cd8b3284b716340f5820283c706dc02c810301ee0e3c33940f785361a3c1d2829d032e060c0f389e5070e080402980070eae03da0e2c68f03c5040e0e2868f0536040c0f1c365074a0a7429c84ed0a29040e0e281b703720a6c216801d03c6093c2b3825b03ba07ac36b810284b7164c0db829b0d1e04ac1d284e1032e15041f9875707c9078e0e281b703720bcc34781ab00b200742db832903c60b7412d84ad0811096e00e8059035607140db82f3037216dc19481e305ba1694265825b16661d943998a690c7e20f212dc477003a269c42141e38fbe0d243ec41c583560164216801d038a137c11e82270b6e0ca40e181e304b60b7c133425b912a223c18d8348844f0b4444041e3881a01642db859d0386146428f837506ee14d429c834701121b144cc80270c7e07520e2c059085a007421e8135016a072c127859d02be103428f834713bd057e51186d080b3057c02c8005085a007426f863f029e225404e882b110208bc2db8329038615b41ba415f800a090421e4135829e11d202cc8f100b6121c1f280ff00b104ae21f8361071a118c1d58626816711742c183fa8027165c1bd824f067e0ffc143400b8d1a002c1f3851906d20f3c1b380890186147c00984f307c613f2009c68d00160f9c28c8369079e0d9c0448013159614ac27e40138b82116c312400b8d1a07142c18421001619744d540118a56127a005c1c5003a002c1f086370ae9002e09a85df038a118404484570b320074008800b0c6e004c2908574802702cc2ef81c5026a118404484570b32004400580130c6e007424b85748027059c0af4011816604d42ef81c508c2022430884570b3218d42108331066e0ee42c186370022078c009812b0992059c05741e3803a07142c18599026a115c31b81e309521d8a0f1c41303ca12f2008c0d901ba00440ea8af6826b108432e868d03c502ce21081c50b061a343308135051a02ca09ac01d038a04d4272852309ea10841dc83230af6089c12d836a8af704d427284f51596005209ac421066e07142c1801d0af60f843d38af5026907be0f7883c8843071421083e10c6e15ee00e857589422ce2210c1c50b06127c2ef842113161a3461e44218c6e1082291c5e50a46248a1b5c4a111a9071631b81c484370b74169821b0fb1081e0c383a683c7163455341c5803a2544257801c8187160c1b5409d81860afc2d88c5b038a027465f41c598b6078c06185751106014410382010b2e09d44498aa1019e20ac06180b10c7629344478295036208740e24575857e15be25185b08adb2d3c447409d83c601441a8820101d62ee404e82c88137018404d455f819208f424241558bae1d7c3b3896313221c3c0ed897902aa22aa2a6c36f053d124e249852382ce148a22ac5d10a29011e02380c502210f3622a83cd07f514ee0ce874c8a5f0d1c246452d818e01cc11c44fd8b1a127a0e2c36f10c904d609a84fc829b04d40e240dd826a0372037c13500dd01b609a806c80d304d40344131826a04c2096c1350259036609a80d88137053404d41498292026a039c073013513c6278809a89c7138c04d417b82f6026a030c06101350316062809a81a3034404d41438286026a0c5c18b0135061e0c3809a86430c8404d4337866e026a197c32f013502e605c809a817f02fc04d40c7818e026a033c067013513de27b809a8247048c04d4125824a026a294c6650a590dfe332837e8a4b199434a45238cca14a21d5c66507550a7e33e829e8a3f19d414f451d8cf20a7a28cc677053d145633d829e8a17147414f45038d120a7a1b8c371053d0dce1b9829e86d30da414f436786ce0a7a1bac375053d0dde1bb829e89e7147c14f44ef8a4a0a7a1afc35f053d0d961b2829e89db17a414f43e787ce0a7a1b7c36f053d139e343829e87231a0c14f42b38c8e0aca078c1b101e103ee1c880fa89c300142af42fb8b1a2162142c2fb0509090e1b2824281a716b406944d58c8619aa239c14f08e5)))) (q (q (ReplayFast.packedGroup 6 0x86e0088544815702ac0a7821b111d0cd6281814b065b0d9416842ef8962041210dc0ab043620f2149c0ad0856151a048c23d01920242129c34311660692119c32d0872094a0e4c3cf17a905461798033063a0ec2055c3b3095208cc3ec8335019e23dc0a880ab111e12ac464829300660bbc11987d9066a033c47b8151093a240c06580bb0e4a02ac44781c900510cd6055888f04660fd43ec42ef8156223c11987d902a20cbc14941bf8536059a0a8c151120618fc0df41518156223c11987d905de232431f838280cf13dc033815082472a2c091808885e30cb40bd818b05e20cd21a2c18b01110be6218806884a70e7c1d0825300c908ce07e823285d3065c5bd40f381e60e1a119c63f05f107260e481bb0e4908a61ba82ca82c7058c1b7854d05d208a416540ab8c7e08cc17c8241015506d61b881b486470f84297430f88e61a9a184c4eb094620c424383e5061220f42a884a101fe005c2eb814f0f5a20ac3b88775000a1c344138abb166a122416086b88613121c1f280fd0ab6128c24e843485f7140c0ca804b02860b461d2801f0a161472113c143044d00a60ca80510d6e0c24076863d003e03040f0808908be1a5c0378029085e29dc2a342678a16318a130c0c70579093e285801e84930d1c28e423385aa216a113c3e709ce14620fcc3650a060e920dac1b505d1074e0048b9304c21a720e5c4a911f90716237898a82c312cc3ef412995d20542081c103029d0246048855e820718fc0b5409197f60542029c011070a014c0ca868f05360e94048816902ca1242048c005032a1a3c14d83a500220e14048853508c60224138862110ce1632048c3d3079e06543478011024e18941a3827101120dfc048812880a7007402988ce81ef10940a6822b08c60242073c051080e0d142c040758026100a01fc03f119d01661a3851e80a7128c484403f895623f2009c8e516250046216801d00b2004430386090b3a1834305801301ce080c137863d049e009c05c81030b02014c01f80c680a70044303860d003a10b42ce801301ce080c13780590c12182c31e824f004e02e42c08103057a01cc01fc53f1679009e032835c80270044305860d0b3a181c02c842d003a109c07b83d9084a005427180130d2e012c124820b049e0734037401384e20654305860900e90046216801d004e004407b80f500b2004400e842d004e03dc1c080130465005616888bc8027007434780f68023009c02c842d003a004c07380110d1e186c20688e300a5004600e842d004e004c008801509350046009801d085a009c073803f11c6016400880530a2a130c0e24053885a040c21e8a23162100fe00e842d004e044c00ac63d049d004601f80110d8a18740b481268023014c0088013003a10b401380e711c600e402c8627040614d4231826d011207c40b28015091e137c0e940e78396093c05a4053807e009c02c842d0c2a14fc0e2403f8026009c02c842d0a72065401f85970b26040c0b0851e8027009c0088059085a007405c868f0536014c03285410c4e164c009824f04da1012029c0f505361a3c00e83a506ba093c2c981cb06f6014c136800903e1009e02c842d003a105c013842701721a3c14d816701ce2cf20b3c14b065e0e9a073c059004e039631f842680eb049c0b48088804f10b40e18417003a009c30986170c2a039c03a80e5031101d621684170b6e016403a81c3004e184c30b861501ce059c093863f087a05841a3889e83df0f1c44a4167803a0c3c1ec40e780b2132c00e81f507b2109417980e682870da41b3808881cf0d0c0ca81270122141c0b4808906ce099c121402780b216dc0e18417002210b400e80270d1e0a6c1ec8425032a189c231822b061e053411e814302160594044836704da080c0d582f304860d240f7402780b216dc03a81f5004e103431f8160804f01642db81f5085a009c03a8417003a059c29a80e7126a18fc37881d3887a280416a846a82c3058421e40e78376074c31f82bd0a3e129c0738083112907d623481e3829e2b820e9c63f167a031a0b3c03f004e167c00e86270d8a049c0b3810b021e0bec0fa81f9035224d203ac59701ea02e403a80b281eb165c22e868f134502ce0288b2f09020f02013c0b30b2e105c0088059085a007401c80f503a6009c05c41d381720114003853903122cf4066848d187503d600880390166185c309800700b2074c0c18539032a03d424787a083a7002402c83a7074a074c0f8813500b2105c216801d0645074e20b8059085a00741368323026b01142f5820081670024008805901661a3c14d86271802150428281f08167016405980b98932171c3e340b3893202cc206801d004e00fe0c0803e8167007412b802700eb06042a1803f8a82074a013c0450422044406681348023016400e858d00ea004405c868f0c32186c20685430932095c059803f03c6012c013820a8167014459784810165078e24c8257124200fc49a804b015102e600881c3082e01d42c68059085a00740f182270c3a1504231845d124200fc1d383a504560d8449a830f084e07540a6846701721c6c0444361980207a404481650d660c8e213830f865e039631f8b3c807f248424c8257007e24d402281110056082a01fc2fb02160394074808907c600fa17dc0bb017a04d2113c58d0c4e0a6c14586c50932) (q (ReplayFast.packedGroup 6 0x2dc00140db8c7e27c205bc2db0ab2028625482c880e3000c254843d0c7e013a037ca2f13a5013e01e882a80130db4588400380060024037833100e2013c1a48c18809f002431b800300e2140c16885030286013c05b4071800600240388503032a028416840a385a610dc14a40a18012000c0a1807100de028432f832681430654002839680df140c17481430a0604f428c403f8a0604cc12780a28013000c281832d00060024281803f01421f7c252806e8143140c0ca82d0807f000c00485030286036c07183470142144431f803e81c7050c0cb8909094a0e5c1ae40db8012090a050c0db0fbd01be1248908809f0d1c06d400980060024027834901c607e2027c0090006140c027801705360a7421284ed00de028428a404f8012000c281804f01fa03e40848183003e07ec28e81950a060d1c4ef863f0019042600480030a060e941d08275003e053428585150ba2067c3a4895f09f2054207cc24d080a03e207ec5030882038c07cc3a5032a109a027c503009e038e00f850b0265013e0a583a4801300240018143032e140c469804e813f1e34414404f8012000c0a181970a0602ac00b85ab05d20bcc04f81270996111432d87670e1e17fc2e8851e8013000c0a1836906ce0d941af8503068e102c0b6813101fa0ba40a6800905ae32ba004c197003e058c00680e301f227243d08c7f07d2117c02780090211058e24e816281fb000c0a1850305d20d1c0cb8365006605e407e817109d505e600181430a060ba4019819706ca05c41cb87c082e30e5c4e7416d8006050c2818369068e0d9400f8167032e0e5c2134163872e1f5209ec3a1073e060c37141338a06147208ac2e305ca083c0d0811707b9038e0cb83968147052c19083a280df13b407a40098a9e028c100858b09d207c4004806e81b7187c08240a1868e1e82045c4e90ff5018e285845480b308f40a580c90abe153c17e841f07e2036a00cc4a30fa9000e00c814f0c7e000c21e84ad00e20904001801905b60b546354003803210f425680ab0006016416d835d0f8212ac27f80a1068e02e46178063045231fc04483870116117c2bf804f002e045413e8551095a0d7425583110b661de43e4817902c6151c3e284cb046219241428ac30eca300c1de83c308f2038c0d686330d5a1c4a050c2b900b3000c21e8059090e016c0f78059090e016c1a38019095604cc00b840d099e05f414580a0826700642558059029e0d1c378848700b6133c028836105aa282c11d811589b602ac2a883110b6609f42e98ac30ebe1dac3b2876712c61bdc399870f0aba309c1de85d106560a7c1ed83430ae60e2c0b8816d04bd016613280188007006421e8267068e000c02c80170226103402fc17d002501660018019087a12b40558267017217ec0a780b50452018c20e808900b201cc0bc80610472086402f80d1017e0b9c2cf8753030a091c278813301350166256835d0b560c4c26d865b00261d7c3b2804f0afe258c39982010aa215740eb83b50ae60f6c102400381560064133848700b607bc133843d00b2103400b848700b60d1c3788251062616ac26d865b0eca0b5439983a90f1212ac42783630ece1c3c0a782db04761544534855d078611e408a884716ea0efc1578002822b0144243805b068e1bc41b18227022a069c2c0812f089a0ebc2a3813d031a1d3a0bec45d04361e0202cc43d0956121c02d82d5109e0d1c2888059090e016c0be426784ce0ae617b849d0879099e21e826584820cea128c52d029d08965f98088803300643e3822505ba047a114c37712dd089e1a3844508be17fc2e88251053d089600c87c702b312b421e40198032056400c8ae1023f18fc41540a781922cba00cc43d0482006444a884905a6064a00cc43d003202ac113840d002e12ac211888300a216cc43f878f05a620ac1b084db0636127432d888b0ebe1d943b383470de2258c399870f16c608ec2a88be10aba06b40d983b5077a11e423e879110ca04542c08cdb014d04561b8829f04ca047a053c0510b02022435b808b040a03841ed82250ae6075c1608201077e09d4323825f10da04540534227887a090421e822914020d1c288817d00b30d1c02c82270a3908ee028858b08a60f843c3820b0422099c3714229962210f20c9c639105505f61a380590a3a09c464d837902ca1ada00cc019112a05f40c0c637087905f600c88950c72063a00cc0190c7e20ac00c81e30d4e056604e822f00c7079c1144019887a063c05a80191126103403180b902b6220c22e817d070e00442858377059a05642a5415b895610f2031c0191126271c21e818f016a238c5884019815610f400c818f0bf612ac2d5849d1106222c25687c700b616c40c08051068e02d432880ab0416080417c858b02b610640c98b19058e151c0318b3d05ce0ae411d436f9116016c2d8851105f2060620e818119b50be602880b509b6082c100858b0832154417c82f307ae196c32482a70eca1d44399836b88f2157217cc44d04760be402f418f905612741874019887a12ac441836b1056078c35381890956220c00c8051031d0dae36883618312031c5974327864e0d1c02c85490ac214721aec0710fbd089e13883730111030e27380c3044d0d661ac831f064a307c03240eb83d622c407582ce816702cc09c432d865a0d261b28b3700c9) (ReplayFast.packedGroup 6 0x2ee00382c900bf12b400580cb0d1e001c15880250016001c06580cf015602ec001868f0536059c18d8a0d0ebe2644321847709561f3407a85d10cd2141c02f40cf815602ec00180cb0016001c347829b02ce0c6c506875f1322041c1588005084a0d0c26a85d101ea009400180ab01760c6c506875f13222b9426a87650e6627a432185b3001612ac434884f054e0174172815304ba084c08e841b08a215441b586328197000c12b8007019e001c06580030016039c07f843d02d60f8450040cb8156154400380cb019f0b240fb80028197001c05580bb0b66002c001836100a20c6c1e08a0d076a281205dc017000e269c2568007134e000c005810308660d7400e805302722f32005c017000e002c25480bb09660b24055831b00061c2c3b28733095e16cc31f829b01561f4c461859715ee12840d58a69019d02ee0bd800680cf032c05d86f308a61cf2005c4b3000e002c254863f065e008c15e87d3168a061c250824b11e500de2fa837e8047031c06a87d2801712a416480078046001c005884109d6053c415868f003a0f6414d80f68017001c01180ab0006002c01b8651169e005c3538427036e0ff40a640378016001c049400b80460c5405580070006002c3288b4f141a1d7c00b899100ce1a3c1ec829b0b1a05340a08425096e189a017c4a308e5002e0038003020610cc00b801d02c5001e011803d1082001c27580ab00060c6c50687650e6612bc41880590b6602ac14d859700a2238c14184a1035600bc41c8a6909f5001e01e84eb007a000c081882b1082210c01184a1107231c414d80050c9a002c346859700a21b6447180f9050607b4137897b073e001c015802f0c4204b408683f70a4e198424584c8804700dc42080db09d6053c4158005029e20ac347814b004620dc25580b31061036e01b84eb006e01640c3817080b311a4250805b09d500de00180ab006e190c18b8b4f141a1d7c4c88017007a01643538427053616340f5839904b630040ea405985a6019c34780db00b204f206dc381000204e4255822c80cf000c0558b4f029e07d423984a300ce220a049c2dd06b900de01b80170006040c01e801d06ba2254347814b003a12b447e823d05dd01c62fa898880cf01440754037802e000c0818037000a0b4c430833700d500de0018103112a08dc0c04023847a12c421380c90116008c2424003800612cc033800301b6000c01b8067095201c4049810902da04c456a875f0dca18fc0388067006e00cc00184a909721284158840915820144067824d016a051c14380e3073a1d040f0898a826300cc31f813f031621ba049c4e701250426001803700ce01c425480c38a5a1f4c06a833e80cf000c2598066812f02f4066874280cf000c0338157006e01c405580c3012e027a061c16d0156000c0388037007a030c00b85ab000a209c126878509ae0e04183864915aa12a4257875f0eca1da425088371062258c399872b1072014402a85511806076c0d580c103ae15cc2b883db06561234561850702e614ca061c005049a0e042738109095e20c402885970db2238c06181ed04de06e4214409786be0c7c0c64067806e01c400180970262139c0338157807a1f02033c03d00cd04fe437835f0649019e0c3808d106e0c9406480a70286019c23280610d2d025e23b816d0ca21902049c0b5049a00cc20283a706be050c09f8093012e06642cf815682db000c0b6817b8c7218fc0e5416d82f618dc421807105ba05b20c8c58b15ed0636192818b836a262a0bdc003039605ec4f8800282f700dc038839105c20ccc0c8814281870f9c14b80c282a302341268206826302341268130806f054400180db00e200dc0a88003094212a40bd80cf824e033c065845311e505ee2578966822b0a9c08a82c482a30544275800302a200dc25784a1095220c441c8055106d05e600284ea82e312a42578837014e20c20b7c17b068905b63ef8163800a090a0a8c03d000504f60028854824f01442c58b2f04b2007c0e24037800600dc06d812682630e7c1d3818b0285049e01b8003007a13aa01bc003095e00da087c32f04c100de0878037000612a44b3410982120e7c57783a0821f00dc001803d18e104261b481c9028500de098863f0006128405580710212049c00b8131027a06ac00284a90b5a01442a8800d134e1e7c42a88f309ae330c3af87650ece1da437289630e661c3c39581db089e00dc071c071000a21541a1835f072a0e4c437810f01820a9c07080e2827b12a42d68a690e661d9466189a6826302ac0018127002e00f42d68071021200142a88785105a209c09888430636135c661875f0eca1d9c3b484a90942258c399870f0e5620e40ed8a69089e06ac0d681b3027a00de00b807100a2000c0558151006e075c060801f07362b7201bc3e90aa215c42b985d107b600dc14f832b0e06141c352816f0a65054603880ab0aa2146428e85d109de15c400f81d7018104f61a1835f013e0a9c3c882b30f2e04641d641338e8603a44e14131800600f425489b0824f02ac0388051000a154414d84e70b2e1b6447180f903da075c0d5839f09da18842d28a690e5e258c2b983db056e014462c8282821301440c380a70212031c0884109807a276207ec2590af21b8c10440f994ae07b2043c08708d1038e0eb82c4816f18fc0a7407180e2))) (q (q (ReplayFast.packedGroup 6 0x215c37a80d30c620ed460480b1161204bc242822b014e13a416f400b8052194400385fb005e00ac1f48055095e02040a6800500be02ac0018643157e1d7c4c884a305a61e1441c808f161220ec17e812f045603a402282890e86066c5188221035617cc0058714811f015401584a3000e17ec01482d310721e14328802f07d212bc040814d000a017c04b819b03ca01dc00581ab011d002e00183550156001c2d680290c862afc3b2873307521d7c566800b0f5218bc1dd83ed171e2d6c13f866706a62e5420a84d10236130203bc0ab000600a43218007157e1d9c387804d0b5a1d9439983a90ebe2644372802f005615f43368507092203840768101003e08040d58acd00161ea431883ed058a2e3c0ef827f0d921b3437c850f00ed02060ca823d0192157c0488b0910762fec61a83210526052202fc0ab000600a43218007157e1d7c4c889630bf62d3c3d68b350586209a02ac02b005e12d42558837006b00d43e9402b80aa18fc02a802b005e020446187d300be077410f405f8102000c00385fb005200b4321805f01c62644179831b060a22ac0a5886f0686028c1ce40818006001c2fd8029005a004c014808105e60c6c182814b0142162c0a584ad13be1f141f080a3073a112c11540a385320a2409140a1800600a43218007015616b42eb855100be26444558343073a09d40cf8b6f0e9211ec5f24081800600a4321800701562afc3af84ad13be2644040858b03ba0f8406a87c306860d343e2831d0882036c2c583cb00cd020600180290c8602ac00384ad0ef21f2455f875f01762abc3e14055805600bc049808100a9024e41882dd0f9901560148055000600a4321800701562afc213875f034a258c1ab4055862e13aa015c02b0c7e0152033c0ab000600a43218007157e1d7c4c88bef1552135202ac02f0006001c2fd8029005600b40ca800500aa230c03382f306360c141308085018e21a40dd86f3024a02bc54580e9072d019e002819500aa213c44c8793000600a4321800701562afc05d875f093a27a44628067037607940d4820d00ba21a4047ca31075e007c1124067918a0844033824b0de50156014836100a20c6c054821100aa162c4b081bb1121015605580030052190c0038abf0eca1ccc2fd8279147e272c07b402d8ca212a4294800c805700bc02a802d005501561168830805b00b40ca8477000600a43218007015616b40288025165e02a418d80cd157e038c3b2858b0e66258414181e504ea136456281ab088a2be43d4402d800600a432180ab000e16b4250813b004a330c298803d00aa20e2015c02f00b200bc05580070b5a000c0148643011e065424e813b00a22cbc35b80930b160284016802b008e0fec0c8844504ea0c6c56240a1805e001409d808f032a127435b80930b16014439b845319220b4c42b4093800a000c0148643000e17ec0558b4f00be1e1441688271072264405d80ed0f5a0bcc1f7408f8952016641b803585a604f2017c003006a00bc25a8256805f056c31f802e806b016401a863f0006021e0ac8256806b016431f8059006a000c0148643000e02ac21e816b10fe1e3c44183610636127455f888b0b621d7c05d855680b3000c02c801b84ae006c252830e810300a400180ab169e13aa02cc0ab000600a4040845900b2021c16d8b4f110602740f5858b00a203f40884087810e20aa040c2d3011d0166001843d02d61b3c4154035807a028402c4029805200d404984ab134901360038003014602aa014c0350126269404988cf009a020401a800701fe11dc2fd819506c201441088b2f01522e844bf80290695020600181030102024c44a8861000a0582040c04d0126233c0b080350006128448480070bf614a445c87b701ce0204075887b035603e2051c5db1859024e31c8034809b000c01a81030d8100d601a804d108612ac4d8404d895e013425a835c809b0b4c026800505a612ac026830d0279013e251846c809b000c081856e806b01344d9804d0006040c4158107009a000c0818843009e13ac415866f106220b40d78829006a039c508404d809e0b4c02685a30146001404940a38006040c0c08894809b013c1698003020612b41ae804d092a220a026c003095a0d74081804d000a000c211815e809b11dc22c88610146013407fc4ad06b901362c5866f08ee0654028804d0d6e2cbc054840f066e0374016849d0545028e33780ab000e000c45d8275139e08fc0d783370146211a027c0ff009e00f4083c179104d03fe25482f505a60a0207cc003000e175c2fd80ab0b5a193c1a681f312d603de0eb8275018103ae0038003015616b410e8a6904ee09fc397873312c626443a58b3514aa0b0c224850881cf13ec229802d024d013e0018103009d029e14481e90446163c13940358156001c001834d03e600d405340e38006190c00380ab157e1d9439985ad0bae15446018a3f16b615740d9827f0789036e29e848c81ab190c1e5866a8177000c321800701562afc3af89910aa2300c51f88ab055606b40d9827f097d029e05580070aa20a9c001864f0b5a22cc0f984710ee21dd40ec86b90e1a0c0a02fc0ab000e000c2eb85ad0e5e1d1c3af8be1046a2992012c187014d001e0038016801713741db8cb50cb1001e00580bb0d1e001c158805f0049033e347814b047a12c2065c68f037d) (ReplayFast.packedGroup 6 0x2400384db009d005600282d3002900660ca804d108500560ca804d10c1002600a800b087a000c0b580070036005c004801880370054005843d0156000c0b580070bf6006c15886390046149432184db095616ac24e88830ca6016c445836f0ebe020c2838991089a25e4229401b802a002c21e8019893a11ca00ac003010e002e00a80190036002c017863f003900be0058051000e0ac416d81e3013a26b4117825901ae0e2429d400b832a2cbc02880a9088600942fd8007000602ac0298643005e025c005828f03ae2cd413c873b05e61dcc19283430f5900be001864301560014003824d0bf60c6455f82d30ebe0d8c4b18191189e030200dc0df0d4e001c1c08019002a000c055801b0b5600bc072863f09d60b743bc87c506020a94583875f0ece27a44c8870f1372054c129837d0bae23c2017c0df000e0d644e7401b86ba18fc16e8280803300bc00c863f003600760a7882a80370ac416d8883061631e200cc003005e001431f8019032a00542fd8477000e02ac02985ab003a209c418803b10520484183834d054e1d7c51a879713d22644251811d022e01742be89b900360f7c2aa871f1382085201dc007049a0c7c192822b00962c2404b83d1007628ba00ec015005e02ac00c863f00a616ac0018643000a001c126838108ee0c64169822d157e212c3c4875f0ece128c4f489910e1e11b40208c9d0f1a054c12e837d0ba2175c2ea801d0686015417e883b025e011407485f3042e1d3a02ac005049a02f4066874f03ca002c15081010922146c04482170be5007605580030c860c6455f875f132227a412e87650e66128c2d58797003a298c08c811d0aaa03c442e87a8808300140ca800700060c7c192834306b608ac455812f00820f4405e874e80a7001c027c19502c6013633782e0805f00bc082835c805f18fc0018015015616ac3218007084e13ac35382dd06b21f1418082a5160e1d7c3d089e9155e07ac55a800700061d5c47881c106861d4c531814518250066003808d009d005600b8007002a0064017804d06da053c003836d18f1013605b804c809f0624048404d802a220c09b80150032121c31f8472805f00640038017022600bc2cb8051098a26b403783c0805f006402d8487002e0f8c04a85e68033005400c80b88037190c183834d054e007200cc003002a095c00c82d901bd006600b80150006006400d8cbb04ad006e003801b016a03ca00dc01b000500660018015020a095a00ac017005e006400a8037832a02ca00ac68f000e126c23f819502260e940028053009a0b4c00380550006022c1a080150a92145c01b404d80a60b4c05585510d1e001c23f800500a632740898195074a054424d809f07b20bcc427804f00060d0c347808b0c8611dc00384870a1a007445e875f03860132029c00709361a3c0ca808b1062014c25188390a1a229402ac1c301dd014e055868f000e054424d847f013e001441382a70006044c0ca83a506860f64179808b0c8611dc2a883091072143445281c3003a1d7c026cb33099615240b4826306fd00764f489910ad6054c172866d0232047435a4019802e1a3c0038113000600bc3218019019e0e1407a817d0b4a00440e185d10a0e01ec1d5866904e21dc4202895f09d60c645324019803218fc08287c08033005c15881050f9a109c00c80070d1e013401c81b705e6000c089801d091a141c0298343071e10fc14684630999014e14e807d0ead01360db81130b1a23c412d81b901f500be00b801d000e000c0818433052e1a3c017819500a605440458549074a153c09c816908c602241368269026a01a41ea8485017a1d540a282030c2a0912017c01d0fbe23b400e80070d1e11741c28011067215142898cb0805b005c015c007095210f409e82d3106e0db456040298f4e124c246402383262252005c1e5051d001e005863f0006001c2fd8029001600b4015802f096a12ac25187d311e60654011831b005e002c01584b50956128c4798003000e17ec0558029005a1f4c0ca8023027a1e7c3218abf0ebe264402a804d014a21bc1d7801f073a0d0c1ad822b0cda262402585070576082c1008577091901563b287330ebe258c0148007000602ac2a88b8b07d616a2011c7d30046043c08580e91689002e02a802b005e000c0148643000e02ac2d684af096a002c27584270f921de40d88b4f0dea0c5c1fe81eb0dc218c42a98abf0f8a30243af8765016227a439980d3076a0edc1dd8485047a0b2c1a18174801700ac257805507d200bc01480070bf6020418d802b095e00bc0ca80050946015400385fb005219442e580030c8602ac55f876b0eca2614399800b00ce174402f882710ae1bd40698631076a0fb46048b8f016209d40978485073a27dc1a0405f801600bc002805f000e17ec01583e900aa12bc040819509460b4c3c28839009a20a403b8b09025e08ac2414077805e001402f802b0946001c2fd82d3107201543c284af032a002c03385d107d2020404b819b03ca248403b8343073a007c0ff8adc809b02ac00180290c86001c55f87670e1e01342d687650e660ea43af899113d21b940158a35069a0a9c283879702a6124408e844701c22e3c13f8114801700bc002805f0156000c0148643000e2afc3b287330ed626142fd802b07d201542578081094619440a6800b104e)) (q (ReplayFast.packedGroup 6 0x1b401840118042190c00f8001002e005422e801906362ccc3af899100221a3c2a2854f0a0e060c1e78b470c4d0086003800109b61f4c16e8836803f001c2ba804500660026028817f00750006012802306c200040b18022800300940118005002600d400b803d0b5e052c1c0802f0012100418b800100160144054802b15ee09d400f85850a16140c2a44009807a00d400b814b0072140c00482d3008e0bec0058829015201e44b08767004228bc3878c3304ea007c0a18063033d00e6009803d006a005c12a803905a620a201cc013005e052c19082d30d6e002c028805703da007c0768a10806b04e422e868f09c605da011c00f004600a63ef80070a01008e012838109d6109c0148317006a0004009814b066a190c01180170b5e175c5ad8a65088a1d7c4c883c90cd100d616e80070fa500a60148426802b00541c240238026002c1c281b70d1e0a6c011812b074900960228035065e009201ac045006712a401782bf000e04f2017c00705fd00a6046800b049a00fc1018c3303ce10fc0b783248027010c009804100a200e2009c029002600a40178045009900be00380870053010c02d81eb006600bc25d83e30fa200d4014809880b70774021404b81520372021c00f0096001c21382d310aa127425588570086213a025c007106e2fac003804b106d016601e84ea8027001c009843c80af0d6c2414055882212ac09d4053800e1fba027c00700e90136003843d0646277a025c4ad0f82010c5084025818e0092022c00713e1000e0e98002808701fc0014041867a000a01fc291000500f60e3800280770ab4001403984d6000a01ac6d7000500ce2c48002805f247c001402d8086000a015cc69000500a63d88002804f2a3c001402596ee000a011c5b7000500860de8002803b0734001401b8ad2000a00cc591000500562b18002801f18f4001400d8c6a000a005c595000500261af803e800f18ec001c0070206000a003c00b002a001c21e813d000e0054169800b106e18e40058409000600240158528800f006408f80090c7e128414080150c7e20e400480030156003c32184d7001a001c00b85ab0569001e0048007095e20c402886d9098a068c0ce8132801b002400a863f095e003200ac019001227c400a89bc801f003c00cc03d0011003e001800f002a095c00780070a5a0072007c00f002b12cc004400f8016002400787d30c7e055a007c005001e002c31b802c801f001c005800f0186109a007c00f002a001c00580090186006425082d30192061c003808d0012000c41c8025007200a40944019800e02341c080090036000a00ac00b00461f4a007c027001e00140e7400f804e001c046800900060064002824d03d60bc4294800f04b60ca44788021028a005421f83950ea60b3c056809a8033009c15f800b0031009e0138637004e002c016c85505ea002c32889a6804f001c00580c3084e000c003808d07020024013801b803601aa013c0070016030c00484a105a6008c06481870012001c001883902a201c429440238012001c001802d003705442fd8528802b13dc0ae8184801b20e40738830801712a4004c00b001a10f40048007002a1f4c0618058802b002c006843d000e002416e82d7106e215419f80bf01a21d0421d88e4802300441c2400d802a000c005816b031e0054004814b00360034003800503fa13aa006c01b0012052c003808d002a109c192824d07b207f442084ab10620144597800d01520314414874304560184154400d8686001c02886b7165e02a40b280c50e8600341a8401b8012052c003808d002a006c002823306ba19bc16e88428037013412140158012000c00380150a5a057a00ac009002a032c00b40158012001c2968007001218e40a58015095a0cfc05f80d10ea610ec58940158bf6001c03982b10006100416b824d067e02d41ce80bf01a21d4c0118bbd06fe05940b4849113bd003600180ab03ae07cc0f24009802a0024005800d106e0b7401a4019827a1f4a006c0150016006400480070006003401980b50d1e006c3e98195028e001404283250e822ef4011837f02ca0ebc35b827a8047001c01980568037002c00a801911fa0024006868f128e23ec00186430156001c16b885506b221bc090875f004e041200cc009000e002c00a83b90cde0bb42088408802b0024003801b0066005400c84db005e12b40118007049a000c3218033015616ac24e86530faa1d7c4c8803706860e740328197069e1f141a687570f8500de32188ab0b160352017c00b002a004a013caaf03b9008e00b82eb004e09c407a401b80320054004800b000e006c00b84270956024c256868f04661f040fe8385030606e41c3401b89b6000c32180ab0b56194c213875f0026131c4ef401981fe005600180150012001c24d8017032a02ac00c864309b612742d5865309561d7c4c8801b000e00cc001824d016a0c944ea81908037001c25c8033032a000c4628147000a02d419286f3068622ac1d783d1177a0dfa00cc007003200cc24d81950006001419f80b5064a2e845de84ab119e1adc0b2805706fd00660ca804c802b00240ca8003001605ac00d80150032008c00b803717d5008e00288270f0a000c32180ab000e16ac25586531062127441c80e70aa2055200cc00703f9005600480070032001c00a80088037) (ReplayFast.packedGroup 3 0x78001000a09040014001800207d2002c007000210f2001c00f029e00043e3800702b10006007800300120014003800100a90026000804e8007014c000c00d00060004005800711fa00241a540018002002e0148003801e0044000c007000a004c00f81950002002c0288b2f0006012a008c00f003e0044281832d084d0046003801113be0742008c427001600443ab801b18650046000801106320c6c02c40118026002c000801f000e190c010801101b22ccc3af84eb13220b74169803712f21f0c1a18507185e2a843a98027005a007402483cd049a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479771 : (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) p2479771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h84 h92 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u84 Z1017 84) u92 92),(R u37 Z1879 37),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z327 71),Z4066,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,Z2161,Z3293⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,Z1507,Z2379,Z3649⟩,⟨Z791,Z1606,(R Z2645 u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4013,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1060,(R u101 Z1933 101),Z2907⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1232,(R u60 (R u44 Z2229 44) 60),Z3325⟩,⟨⟨(R Z625 u5 5),Z4160,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1529,Z2421,Z3753⟩,⟨(R u1 Z823 1),(R Z1655 u92 92),(R u101 Z2742 101),Z3922⟩⟩,⟨⟨⟨Z178,Z4030,Z178,Z178⟩,Z1112,(R u101 (R u71 Z1999 71) 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z473,Z4104,Z473,Z473⟩,(R u28 Z1343 28),Z2299,Z3458⟩,⟨Z696,Z1552,Z2476,Z3822⟩,⟨Z897,Z1731,Z2793,Z3942⟩⟩,⟨⟨⟨Z287,Z4048,Z287,Z287⟩,(R u71 Z1161 71),Z2056,Z3204⟩,⟨⟨Z493,Z4121,Z493,Z493⟩,Z1447,Z2358,Z3568⟩,⟨(R u71 Z745 71),Z1584,(R (R Z2565 u52 52) u58 58),Z3874⟩,⟨(R u84 Z944 84),Z1799,Z2834,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R u84 Z1021 84) u92 92),(R u101 Z1890 101),Z2887⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4070,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1213 84),(R u44 Z2172 44),Z3300⟩,⟨⟨(R Z594 u108 108),Z4145,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1511,Z2385,Z3665⟩,⟨Z797,(R u28 Z1617 28),(R u84 Z2677 84),Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1072 u69 69),(R u101 Z1937 101),Z2911⟩,⟨⟨(R u65 Z415 65),Z4088,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1250 57),(R u60 (R u44 Z2235 44) 60),Z3335⟩,⟨⟨Z635,Z4167,Z635,Z635⟩,Z1533,Z2432,Z3757⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u1 Z1666 1) 37),Z2762,Z3926⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4035,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1122,Z2025,(R u57 Z3112 57)⟩,⟨⟨Z479,Z4108,Z479,Z479⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3500⟩,⟨Z700,Z1562,(R Z2484 u108 108),Z3827⟩,⟨(R u84 Z904 84),Z1749,Z2800,Z3946⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4053,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1169 71),Z2060,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z523,Z4125,Z523,Z523⟩,(R (R Z1495 u89 89) u125 125),Z2366,Z3589⟩,⟨(R u71 Z751 71),Z1589,(R u122 Z2587 122),Z3878⟩,⟨(R u84 Z950 84),Z1818,Z2841,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1028,(R u101 Z1896 101),Z2895⟩,⟨⟨(R u71 Z361 71),Z4074,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1220 84),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3310⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4149,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1515,Z2404,Z3689⟩,⟨Z801,Z1636,Z2685,Z3910⟩⟩,⟨⟨⟨Z87,Z4022,Z87,Z87⟩,Z1087,(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨Z440,Z4093,Z440,Z440⟩,Z1288,(R u44 Z2241 44),Z3385⟩,⟨(R Z649 u69 69),Z1539,(R u44 Z2440 44),Z3776⟩,⟨Z882,(R u101 (R u65 Z1692 65) 101),Z2770,Z3930⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4039,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1126,Z2033,Z3158⟩,⟨⟨Z483,Z4113,Z483,Z483⟩,(R (R Z1392 u92 92) u123 123),Z2339,Z3521⟩,⟨Z704,Z1569,(R u57 Z2490 57),Z3833⟩,⟨Z908,Z1753,Z2806,Z3950⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4057,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1175 71),(R u57 Z2074 57),Z3247⟩,⟨⟨Z535,Z4131,Z535,Z535⟩,(R (R Z1499 u89 89) u125 125),Z2370,Z3610⟩,⟨Z772,Z1594,(R (R Z2616 u52 52) u59 59),Z3882⟩,⟨Z969,Z1857,Z2850,Z3968⟩⟩⟩,⟨⟨⟨⟨Z35,Z4009,Z35,Z35⟩,Z1051,(R u101 (R Z1904 u69 69) 101),Z2899⟩,⟨⟨(R u71 Z366 71),Z4079,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1225 84),(R u44 Z2224 44),Z3318⟩,⟨⟨Z605,Z4154,Z605,Z605⟩,Z1519,Z2414,Z3706⟩,⟨Z805,Z1648,(R Z2694 u124 124),Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1106,(R u37 (R u7 Z1973 7) 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z467,Z4099,Z467,Z467⟩,(R u122 Z1333 122),(R u37 Z2281 37),Z3405⟩,⟨Z678,Z1543,Z2465,Z3786⟩,⟨(R u84 Z891 84),Z1726,Z2781,Z3936⟩⟩,⟨⟨⟨Z264,Z4043,Z264,Z264⟩,(R u7 Z1139 7),Z2051,(R Z3183 u58 58)⟩,⟨⟨Z489,Z4117,Z489,Z489⟩,(R u28 Z1406 28),Z2346,Z3545⟩,⟨(R u71 Z736 71),Z1580,(R u57 Z2503 57),Z3861⟩,⟨Z932,Z1763,Z2813,Z3954⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4061,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1191,(R u44 Z2119 44),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z544,Z4135,Z544,Z544⟩,Z1503,Z2374,Z3620⟩,⟨Z785,Z1600,(R (R Z2641 u113 113) u123 123),Z3895⟩,⟨(R u84 Z1008 84),(R Z1869 u108 108),Z2858,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3978,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R u84 Z1018 84) u92 92),(R u37 Z1880 37),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4067,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1203 u20 20),(R u122 Z2162 122),Z3294⟩,⟨⟨Z577,Z4141,Z577,Z577⟩,Z1508,Z2380,Z3651⟩,⟨Z794,(R u28 Z1607 28),(R (R Z2646 u113 113) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1064,(R u101 Z1934 101),Z2908⟩,⟨⟨Z386,Z4085,Z386,Z386⟩,(R u57 Z1239 57),(R u60 (R u44 Z2231 44) 60),Z3327⟩,⟨⟨Z628,Z4161,Z628,Z628⟩,Z1530,Z2424,Z3754⟩,⟨(R u65 Z840 65),Z1656,(R (R Z2748 u113 113) u125 125),Z3923⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4032,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1115,(R u101 (R u71 Z2000 71) 101),(R u57 Z3106 57)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,(R u28 Z1346 28),(R u101 Z2304 101),Z3472⟩,⟨Z697,Z1553,Z2477,Z3823⟩,⟨(R u84 Z901 84),Z1732,Z2794,Z3943⟩⟩,⟨⟨⟨Z289,Z4049,Z289,Z289⟩,(R u71 Z1163 71),Z2057,(R Z3208 u125 125)⟩,⟨⟨Z515,Z4122,Z515,Z515⟩,Z1469,Z2359,Z3570⟩,⟨(R u71 Z746 71),Z1585,(R (R Z2567 u52 52) u58 58),Z3875⟩,⟨(R u84 Z945 84),Z1813,Z2836,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u84 Z1022 84) u92 92),(R u101 Z1891 101),Z2888⟩,⟨⟨Z334,Z4071,Z334,Z334⟩,(R u84 Z1215 84),Z2214,Z3304⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4146,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1512,Z2388,Z3670⟩,⟨Z798,(R Z1630 u64 64),Z2679,Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1073 u69 69),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),Z4090,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1251 57),(R u60 (R u44 Z2237 44) 60),Z3339⟩,⟨Z638,Z1534,Z2434,Z3762⟩,⟨Z864,(R u37 (R u1 Z1672 1) 37),Z2764,Z3927⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4036,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1123,Z2027,(R u57 Z3116 57)⟩,⟨⟨Z480,Z4109,Z480,Z480⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2329,Z3501⟩,⟨Z701,Z1563,Z2485,Z3828⟩,⟨(R u84 Z905 84),Z1750,Z2801,Z3947⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4054,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1171 71),Z2061,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R (R Z1496 u89 89) u125 125),Z2367,Z3591⟩,⟨Z758,Z1590,(R Z2590 u113 113),Z3879⟩,⟨(R u84 Z952 84),(R u44 Z1820 44),Z2843,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1032,(R u101 Z1898 101),Z2896⟩,⟨⟨(R u71 Z362 71),Z4075,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1221 84),(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3311 u124 124)⟩,⟨⟨Z599,Z4151,Z599,Z599⟩,Z1516,Z2409,Z3691⟩,⟨Z802,Z1641,(R u84 Z2686 84),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4023,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1091,Z1958,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z452,Z4094,Z452,Z452⟩,(R Z1313 u58 58),(R u60 (R u44 Z2242 44) 60),Z3386⟩,⟨(R Z651 u69 69),Z1540,(R Z2459 u64 64),Z3778⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),Z2771,Z3931⟩⟩,⟨⟨⟨Z189,Z4040,Z189,Z189⟩,Z1128,Z2034,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z484,Z4114,Z484,Z484⟩,(R u60 (R u28 Z1398 28) 60),Z2341,Z3524⟩,⟨(R u7 Z720 7),Z1571,(R u57 Z2493 57),Z3835⟩,⟨Z909,Z1754,Z2807,Z3951⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4058,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,(R u57 Z2076 57),Z3257⟩,⟨⟨Z538,Z4132,Z538,Z538⟩,Z1500,Z2371,Z3613⟩,⟨Z773,Z1595,(R (R Z2618 u52 52) u59 59),Z3883⟩,⟨(R u84 Z1000 84),(R Z1865 u108 108),Z2853,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4010,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1054,(R u37 Z1906 37),Z2900⟩,⟨⟨(R u71 Z367 71),Z4080,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1226 84),(R u44 Z2225 44),Z3319⟩,⟨⟨Z606,Z4156,Z606,Z606⟩,Z1520,Z2415,Z3710⟩,⟨Z811,Z1652,(R u37 Z2716 37),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4027,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1108,(R u37 (R u7 Z1974 7) 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z469,Z4100,Z469,Z469⟩,(R u122 Z1334 122),(R u37 Z2285 37),Z3425⟩,⟨Z681,Z1544,Z2470,Z3787⟩,⟨(R u84 Z892 84),Z1728,Z2783,Z3938⟩⟩,⟨⟨⟨Z267,Z4044,Z267,Z267⟩,(R u7 Z1141 7),Z2053,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z490,Z4118,Z490,Z490⟩,(R u60 (R u28 Z1407 28) 60),Z2348,Z3551⟩,⟨(R u71 Z739 71),Z1581,Z2541,Z3866⟩,⟨Z935,Z1765,Z2815,Z3955⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1196,(R u44 Z2128 44),(R Z3262 u123 123)⟩,⟨⟨Z545,Z4136,Z545,Z545⟩,Z1504,Z2376,Z3635⟩,⟨Z787,Z1603,(R (R Z2642 u113 113) u123 123),Z3896⟩,⟨(R u84 Z1009 84),(R Z1870 u108 108),Z2859,Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3979,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z1019 84),(R u37 (R Z1888 u5 5) 37),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4068,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1209 84),(R (R Z2165 u105 105) u108 108),Z3298⟩,⟨⟨Z583,Z4142,Z583,Z583⟩,Z1509,Z2381,Z3661⟩,⟨Z795,(R u28 Z1611 28),Z2674,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4016,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1067,(R u101 Z1935 101),Z2909⟩,⟨⟨(R u1 Z398 1),Z4086,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1242 57),(R u60 (R u44 Z2233 44) 60),Z3328⟩,⟨⟨Z631,Z4163,Z631,Z631⟩,Z1531,Z2427,Z3755⟩,⟨(R u65 Z843 65),(R Z1657 u92 92),Z2753,Z3924⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4033,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1120,Z2011,(R u57 Z3110 57)⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,(R Z1367 u59 59),(R u101 Z2311 101),Z3495⟩,⟨Z698,Z1557,(R Z2482 u108 108),Z3824⟩,⟨(R u84 Z902 84),Z1734,Z2795,Z3944⟩⟩,⟨⟨⟨Z290,Z4050,Z290,Z290⟩,(R u71 Z1165 71),Z2058,Z3211⟩,⟨⟨Z520,Z4123,Z520,Z520⟩,Z1470,Z2361,Z3572⟩,⟨(R u71 Z748 71),Z1586,(R u122 Z2585 122),Z3876⟩,⟨(R u84 Z947 84),Z1814,Z2837,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u101 Z1892 101),Z2889⟩,⟨⟨(R u7 Z343 7),Z4072,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1217,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3305⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4147,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1513,Z2392,Z3675⟩,⟨Z799,Z1634,(R u84 Z2680 84),Z3908⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1075 u69 69),(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z424 65),Z4091,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2239 44) 60),Z3382⟩,⟨(R Z646 u69 69),Z1537,Z2435,Z3763⟩,⟨Z871,(R u37 (R u1 Z1677 1) 37),Z2766,Z3928⟩⟩,⟨⟨⟨Z185,Z4037,Z185,Z185⟩,Z1124,Z2030,(R u57 Z3117 57)⟩,⟨⟨Z481,Z4110,Z481,Z481⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2332,Z3505⟩,⟨Z702,Z1566,(R Z2486 u108 108),Z3829⟩,⟨(R u84 Z906 84),Z1751,Z2804,Z3948⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4055,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u71 Z1172 71),(R u57 Z2067 57),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z526,Z4129,Z526,Z526⟩,(R Z1497 u125 125),Z2368,Z3593⟩,⟨Z761,Z1591,Z2594,Z3880⟩,⟨Z958,(R u44 Z1829 44),Z2845,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1046 u5 5),(R u101 Z1899 101),Z2897⟩,⟨⟨(R u71 Z364 71),Z4077,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1222,(R (R Z2221 u108 108) u123 123),(R Z3312 u124 124)⟩,⟨⟨Z600,Z4152,Z600,Z600⟩,Z1517,Z2411,Z3696⟩,⟨Z803,Z1642,(R u84 Z2689 84),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4024,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1094,(R u37 (R u7 Z1962 7) 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z458,Z4095,Z458,Z458⟩,Z1331,(R u60 (R u44 Z2243 44) 60),Z3388⟩,⟨Z652,Z1541,Z2463,Z3780⟩,⟨Z884,Z1712,Z2773,Z3932⟩⟩,⟨⟨⟨Z261,Z4041,Z261,Z261⟩,Z1129,Z2048,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z485,Z4115,Z485,Z485⟩,(R u60 (R u28 Z1401 28) 60),Z2343,Z3525⟩,⟨(R u7 Z725 7),Z1572,(R u57 Z2497 57),Z3837⟩,⟨Z915,Z1761,Z2808,Z3952⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4059,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,Z2086,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z540,Z4133,Z540,Z540⟩,Z1501,Z2372,Z3615⟩,⟨Z774,Z1597,(R (R Z2619 u52 52) u59 59),Z3884⟩,⟨(R u84 Z1002 84),(R Z1866 u108 108),Z2855,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1056,Z1931,Z2901⟩,⟨⟨(R u71 Z368 71),Z4081,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u84 Z1227 84),(R u60 (R u44 Z2226 44) 60),Z3321⟩,⟨⟨Z609,Z4157,Z609,Z609⟩,Z1527,Z2418,Z3733⟩,⟨(R u1 Z814 1),(R Z1653 u92 92),(R u101 Z2729 101),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4028,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1109,(R u101 (R u71 Z1988 71) 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z470,Z4102,Z470,Z470⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2291 37),Z3443⟩,⟨Z685,Z1549,Z2471,Z3789⟩,⟨(R u84 Z894 84),Z1729,Z2788,Z3939⟩⟩,⟨⟨⟨Z284,Z4045,Z284,Z284⟩,(R u7 Z1145 7),Z2054,(R u122 Z3202 122)⟩,⟨⟨Z491,Z4119,Z491,Z491⟩,(R u60 (R u28 Z1410 28) 60),Z2349,Z3563⟩,⟨(R u71 Z740 71),Z1582,(R (R Z2562 u52 52) u58 58),Z3868⟩,⟨(R Z938 u20 20),Z1773,Z2829,Z3956⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4064,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1197,(R u44 Z2132 44),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4138,Z546,Z546⟩,Z1505,Z2377,Z3644⟩,⟨Z788,Z1604,(R Z2643 u113 113),Z3897⟩,⟨(R u84 Z1012 84),(R u37 Z1873 37),Z2862,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R u84 Z1020 84) u92 92),(R u101 Z1889 101),Z2886⟩,⟨⟨(R u71 Z332 71),Z4069,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1210,Z2170,Z3299⟩,⟨⟨(R Z593 u92 92),Z4143,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1510,Z2382,Z3663⟩,⟨Z796,(R u28 Z1612 28),Z2676,Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1070 u69 69),(R u101 Z1936 101),Z2910⟩,⟨⟨Z410,Z4087,Z410,Z410⟩,(R u57 Z1248 57),(R u44 Z2234 44),Z3333⟩,⟨⟨Z632,Z4164,Z632,Z632⟩,Z1532,Z2430,Z3756⟩,⟨(R u65 Z849 65),(R Z1658 u92 92),Z2758,Z3925⟩⟩,⟨⟨⟨Z182,Z4034,Z182,Z182⟩,Z1121,Z2023,(R u57 Z3111 57)⟩,⟨⟨Z478,Z4107,Z478,Z478⟩,Z1384,(R u101 Z2317 101),Z3498⟩,⟨Z699,Z1560,(R Z2483 u108 108),Z3826⟩,⟨(R u84 Z903 84),Z1735,Z2799,Z3945⟩⟩,⟨⟨⟨Z293,Z4052,Z293,Z293⟩,(R u71 Z1167 71),Z2059,Z3231⟩,⟨⟨Z522,Z4124,Z522,Z522⟩,Z1487,Z2362,Z3577⟩,⟨(R u71 Z749 71),Z1588,Z2586,Z3877⟩,⟨(R u84 Z948 84),Z1817,Z2839,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1025,(R u101 Z1895 101),Z2892⟩,⟨⟨(R u7 Z344 7),Z4073,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1219 84),(R (R Z2218 u105 105) u108 108),Z3306⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4148,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1514,Z2398,Z3677⟩,⟨Z800,Z1635,(R u84 Z2683 84),Z3909⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4021,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,(R u101 Z1940 101),(R u57 Z2926 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4092,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1254 57),(R u60 (R u44 Z2240 44) 60),Z3384⟩,⟨(R Z647 u69 69),Z1538,(R u44 Z2436 44),Z3775⟩,⟨Z873,(R u37 (R u1 Z1678 1) 37),Z2768,Z3929⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4038,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,Z2031,(R u57 Z3118 57)⟩,⟨⟨Z482,Z4112,Z482,Z482⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2335,Z3519⟩,⟨Z703,Z1568,(R Z2487 u108 108),Z3830⟩,⟨Z907,Z1752,Z2805,Z3949⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1174 71),(R u57 Z2070 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R (R Z1498 u89 89) u125 125),Z2369,Z3596⟩,⟨Z762,Z1592,(R (R Z2615 u52 52) u59 59),Z3881⟩,⟨Z961,Z1856,Z2847,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4008,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1050,(R u101 Z1901 101),Z2898⟩,⟨⟨(R u71 Z365 71),Z4078,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,(R (R Z2222 u105 105) u123 123),(R Z3316 u124 124)⟩,⟨⟨Z602,Z4153,Z602,Z602⟩,Z1518,Z2412,Z3699⟩,⟨Z804,Z1646,(R u84 Z2692 84),Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4025,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1102,(R u37 (R u7 Z1971 7) 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,(R u122 Z1332 122),Z2276,Z3390⟩,⟨Z675,Z1542,Z2464,Z3784⟩,⟨(R Z885 u20 20),Z1724,Z2780,Z3935⟩⟩,⟨⟨⟨Z262,Z4042,Z262,Z262⟩,(R u7 Z1135 7),Z2049,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z488,Z4116,Z488,Z488⟩,(R u60 (R u28 Z1404 28) 60),Z2345,Z3534⟩,⟨(R u71 Z733 71),Z1574,(R u57 Z2499 57),Z3854⟩,⟨Z917,Z1762,Z2811,Z3953⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4060,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1186,Z2117,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z541,Z4134,Z541,Z541⟩,Z1502,Z2373,Z3619⟩,⟨Z783,Z1598,Z2630,Z3885⟩,⟨(R u84 Z1003 84),(R Z1868 u108 108),Z2856,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4012,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1058,(R u101 Z1932 101),Z2906⟩,⟨⟨(R u71 Z369 71),Z4083,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1228,(R u44 Z2228 44),Z3322⟩,⟨⟨(R Z621 u5 5),Z4158,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1528,Z2420,Z3752⟩,⟨(R u1 Z817 1),(R Z1654 u92 92),(R u101 Z2736 101),Z3921⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1111,(R u101 (R u71 Z1997 71) 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,Z1341,(R u37 Z2294 37),Z3445⟩,⟨Z689,Z1551,Z2475,Z3821⟩,⟨Z895,Z1730,Z2792,Z3941⟩⟩,⟨⟨⟨Z285,Z4046,Z285,Z285⟩,(R u7 Z1148 7),Z2055,(R u122 Z3203 122)⟩,⟨⟨Z492,Z4120,Z492,Z492⟩,(R u60 (R u28 Z1413 28) 60),Z2356,Z3566⟩,⟨(R u71 Z742 71),Z1583,(R (R Z2563 u52 52) u58 58),Z3873⟩,⟨(R Z940 u20 20),Z1787,Z2833,Z3958⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4065,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1198,(R Z2142 u58 58),Z3292⟩,⟨⟨Z573,Z4139,Z573,Z573⟩,Z1506,Z2378,Z3645⟩,⟨Z790,Z1605,(R (R Z2644 u113 113) u123 123),Z3898⟩,⟨(R u84 Z1015 84),(R u37 Z1875 37),(R (R Z2880 u52 52) u64 64),Z3975⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479771 ok2479771)
