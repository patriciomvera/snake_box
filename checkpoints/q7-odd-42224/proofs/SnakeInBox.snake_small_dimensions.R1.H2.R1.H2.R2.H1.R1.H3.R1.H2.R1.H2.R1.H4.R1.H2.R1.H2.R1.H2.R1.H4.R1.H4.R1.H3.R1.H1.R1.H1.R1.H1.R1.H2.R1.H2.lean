import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2293614 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 810742502000967812) (lf 1794255) (lf 1974385)) (node (node (lf 9961593105864873607174) (lf 131952670539816) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 121510599237781) (lf 25636487262)) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953558581) (lf 53332555767885) (lf 3522857)) (node (node (lf 12819095707) (lf 138552693194836) (lf 12819095707) (lf 12819095707)) (lf 11806208975238511067168) (lf 9076870068535266394310) (lf 3514795))) (node (node (node (lf 78582687194285503361908741) (lf 105563317338136) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127005875314855) (lf 15906480325) (lf 9445818463007429755056)) (node (node (lf 10805715081) (lf 131952938975276) (lf 10805715081) (lf 10805715081)) (lf 97318524526761) (lf 9076798002144061571222) (lf 1157563658807279808)) (node (node (lf 84626873552489231146975240) (lf 14227767363) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953542837) (lf 6510338139) (lf 3359035)) (node (node (lf 87046200935750735069642768) (lf 131956831289446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042054213) (lf 62129453998121) (lf 3375473))) (node (node (node (lf 1368199) (lf 98966515908636) (lf 1368199) (lf 1368199)) (lf 97318121824393) (lf 62128917192781) (lf 827445)) (node (node (lf 46730922074131) (lf 131953475846196) (lf 46730922074131) (lf 46730922074131)) (lf 12148170899) (lf 119311441764553) (lf 3211535)) (node (node (lf 972865490711134356) (lf 13422420040) (lf 972865490711134356) (lf 972865490711134356)) (lf 16980025501) (lf 12986944728738600517664) (lf 3375433)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 16040943843) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 138548935098396) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430763) (lf 8855378520966094717072) (lf 16980599019)) (node (node (lf 117110136316053) (lf 16644489270) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103861798) (lf 123709622395033) (lf 3244315)) (node (node (lf 10478164982626875818004) (lf 819279) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 4228309039) (lf 15504007331) (lf 3391829)) (node (lf 29140078370853) (lf 119310502109321) (lf 139104396091597) (lf 12214255623)))) (node (node (node (node (lf 1335429) (lf 16107044871) (lf 1335429) (lf 1335429)) (lf 56627600613411) (lf 1925339) (lf 13577312605488510992432)) (node (node (lf 1695889) (lf 100067101294636) (lf 1695889) (lf 1695889)) (lf 35737416622121) (lf 972894631594852500) (lf 210014103650366)) (node (node (lf 118208171548823) (lf 13893107776) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558553) (lf 139103053766869) (lf 3440941)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 141300197744817) (lf 9076870068535266164902) (lf 3424613))) (node (node (node (lf 10000375941) (lf 10201194520) (lf 10000375941) (lf 10000375941)) (lf 8486285992611741450374) (lf 1695823) (lf 2023603)) (node (node (lf 14027071633) (lf 102266661453876) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 1777753) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 15033172035) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550840477) (lf 6376054815) (lf 3350935)) (node (node (lf 88521223381137) (lf 138554572243056) (lf 88521223381137) (lf 88521223381137)) (lf 97926090784102505085681668) (lf 136904835915945) (lf 3506545))) (node (node (node (lf 40133852209157) (lf 10469531676) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957412) (lf 62128917192721) (lf 16712130743)) (node (node (lf 29138736029701) (lf 105565330604086) (lf 29138736029701) (lf 29138736029701)) (lf 12550824099) (lf 136904298930391) (lf 3457297)) (node (node (lf 32437673631771) (lf 123158724870216) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244535) (lf 141302345490653) (lf 3490121)) (node (lf 11476967587) (lf 44535120453641) (lf 62129722712165) (lf 3506559))) (node (node (node (lf 6198790635083801870468) (lf 102265856147496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11068532859376786243596) (lf 14295916691) (lf 1135045110511911098)) (node (node (lf 6641530511650192507012) (lf 13087752250) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036613654) (lf 8265118743802991411352) (lf 3522845)) (node (node (lf 14832345237) (lf 16107044943) (lf 14832345237) (lf 14832345237)) (lf 106115691372703) (lf 6778560549) (lf 3473751)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 1080994218401956012) (lf 12885426183)))) (node (node (node (node (lf 1335443) (lf 16912449543) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 6241787981) (lf 141303419363505)) (node (node (lf 1695903) (lf 13087637548) (lf 1695903) (lf 1695903)) (lf 62125695672361) (lf 1540282755513507910) (lf 141304224686305)) (node (node (lf 118209782210711) (lf 12885721152) (lf 118209782210711) (lf 118209782210711)) (lf 31339638497305) (lf 123709890928797) (lf 3473717)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 581699) (lf 57731273498697) (lf 3408231))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582308) (lf 909391) (lf 1859795)) (node (node (lf 1812127763) (lf 109963242962996) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 53332287348809) (lf 3424517)) (node (node (lf 119307280507029) (lf 15435874371) (lf 119307280507029) (lf 119307280507029)) (lf 12953493677) (lf 1008928926440472734) (lf 3473729)) (node (lf 123705863905425) (lf 117111747289221) (lf 132506789159081) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 132505178579145) (lf 141303956299993)) (node (node (lf 117108257235091) (lf 12214460470) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 136903762043033) (lf 3326231)) (node (node (lf 10404368998033204142098) (lf 16644636744) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362592311) (lf 123709622460577) (lf 3244363)) (node (lf 15235080355) (lf 99135754527527676485877828) (lf 62129722662957) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 109962437656616) (lf 24740957921293) (lf 24740957921293)) (lf 7449468967) (lf 1744981) (lf 17249050875)) (node (node (lf 1237015) (lf 116560715481146) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 1558297154291458074) (lf 3260711)) (node (node (lf 2080595991) (lf 16912449615) (lf 2080595991) (lf 2080595991)) (lf 860289795624386718) (lf 1612349146718330950) (lf 3391835)) (node (lf 99517145063587) (lf 8560262142083443769480) (lf 7584211047) (lf 13422878792)))) (node (node (node (node (lf 1089541) (lf 94568200896536) (lf 1089541) (lf 1089541)) (lf 96218610196643) (lf 14027432133) (lf 9445818464107210014896)) (node (node (lf 2214731785) (lf 117659287601196) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 119311441748119) (lf 141303956250817)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 172627486793754) (lf 9298167940976811278492) (lf 3473719)) (node (node (lf 53330676293661) (lf 15435874404) (lf 53330676293661) (lf 53330676293661)) (lf 1859779) (lf 57731273269289) (lf 3539303))) (node (node (node (lf 319495) (lf 16644243480) (lf 319495) (lf 319495)) (lf 89464347826477860678565896) (lf 1958095) (lf 1024101)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (lf 8855301943827497320592) (lf 53332287332377) (lf 3383707)) (node (node (lf 88520954912905) (lf 2031683) (lf 88520954912905) (lf 88520954912905)) (lf 16980123821) (lf 53332690018385) (lf 3178821)) (node (lf 8265006124671624773784) (lf 56630687899719) (lf 7449960491) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 10469802012) (lf 92918464454789) (lf 92918464454789)) (lf 58827831894059) (lf 132505178546321) (lf 140754200477928)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 34638441930791) (lf 136903762026697) (lf 3473689)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 34638576148511) (lf 9445746397716005126304) (lf 3178833)) (node (lf 24741763391523) (lf 128106595147973) (lf 59930162339885) (lf 11543085063))) (node (node (node (lf 918828891648401540) (lf 117659019165736) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226795) (lf 119311307530437) (lf 17249050845)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3408169)) (node (node (lf 10805829783) (lf 14227898452) (lf 10805829783) (lf 10805829783)) (lf 11806208975238511067168) (lf 128108608643271) (lf 3408225)) (node (lf 99517145063557) (lf 1695949) (lf 7449927727) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 819207) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 810742502202318980) (lf 1925327) (lf 62129856716849)) (node (node (lf 1187975) (lf 16644374568) (lf 1187975) (lf 1187975)) (lf 26941189365801) (lf 121510330671253) (lf 25636487230)) (node (node (lf 100615582834835) (lf 13087801408) (lf 100615582834835) (lf 100615582834835)) (lf 31339772813353) (lf 53332555767837) (lf 3195179)) (node (node (lf 14966579355) (lf 123159664394326) (lf 14966579355) (lf 14966579355)) (lf 1441187618644951072) (lf 9076870068535266394278) (lf 3539297))) (node (node (node (lf 10000343173) (lf 10201096216) (lf 10000343173) (lf 10000343173)) (lf 127005875298467) (lf 13758931085) (lf 2056439)) (node (node (lf 11879456905) (lf 16644407340) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 9076770979996205891734) (lf 3187075)) (node (node (lf 84628054144109948558278664) (lf 14228676692) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12953542813) (lf 6510338135) (lf 3391803)) (node (node (lf 88521357631641) (lf 16644882534) (lf 88521357631641) (lf 88521357631641)) (lf 46734143692805) (lf 136905372803303) (lf 3441009))) (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 62128917192777) (lf 696373)) (node (node (lf 15944596496389) (lf 16644472884) (lf 15944596496389) (lf 15944596496389)) (lf 12550856883) (lf 136903762043093) (lf 3260687)) (node (node (lf 972861642219094152) (lf 13893173320) (lf 972861642219094152) (lf 972861642219094152)) (lf 16979959965) (lf 12986944728738600452128) (lf 3408201)) (node (lf 2886000675) (lf 8486430125394151096454) (lf 16846282987) (lf 3408255))) (node (node (node (lf 110511187435657) (lf 94569274638376) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 8855446076609906966672) (lf 16980599003)) (node (node (lf 99516339626117) (lf 138550679928886) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973103861782) (lf 136904298930329) (lf 3277083)) (node (node (lf 10478164982626875768844) (lf 1695844) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 4228309023) (lf 15772442787) (lf 3359063)) (node (lf 24741763391493) (lf 128106595131529) (lf 139104396091565) (lf 12214919222)))) (node (node (node (node (lf 1597573) (lf 16107233392) (lf 1597573) (lf 1597573)) (lf 30239724216359) (lf 1053962173398220994) (lf 13577312605488242360368)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 990909030104334484) (lf 141304224751857)) (node (node (lf 118209782161559) (lf 116561118134336) (lf 118209782161559) (lf 118209782161559)) (lf 31339772715033) (lf 121510733455517) (lf 3522861)) (node (node (lf 1318945) (lf 16644751446) (lf 1318945) (lf 1318945)) (lf 17248559265) (lf 9076870067985174806694) (lf 3506533))) (node (node (node (lf 11074117765) (lf 13892780056) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 663631) (lf 2056419)) (node (node (lf 14027202705) (lf 105565196386356) (lf 14027202705) (lf 14027202705)) (lf 132503030833321) (lf 53332287348821) (lf 3293443)) (node (node (lf 84628054252200188107194376) (lf 15033983072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 16980074677) (lf 105784551419033653416149022) (lf 3375425)) (node (node (lf 106113677893785) (lf 16913465468) (lf 106113677893785) (lf 106113677893785)) (lf 117111747322053) (lf 128108608430249) (lf 3539313))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 1044928033423917192) (lf 101553310987325458780586000) (lf 16577781975)) (node (node (lf 46730922074117) (lf 12214362166) (lf 46730922074117) (lf 46730922074117)) (lf 1482805) (lf 123709622509721) (lf 3490065)) (node (node (lf 32437539397651) (lf 13422592072) (lf 32437539397651) (lf 32437539397651)) (lf 35738356244527) (lf 123709890961617) (lf 3539273)) (node (lf 12013838499) (lf 57729796874309) (lf 59930565189677) (lf 3539327))) (node (node (node (lf 7379382255801213173892) (lf 105564391079976) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611185293) (lf 14698602707) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 109963645616186) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642841255) (lf 9150593986187843141784) (lf 3178785)) (node (node (lf 8117288054694580748428) (lf 16107823216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911309487) (lf 13134568226422339960868) (lf 3490135)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 1135037413930401964) (lf 12886007872)))) (node (node (node (node (lf 1597587) (lf 16912539772) (lf 1597587) (lf 1597587)) (lf 88858040197222780681601030) (lf 5436448781) (lf 132507057856689)) (node (node (lf 1695919) (lf 109962706092076) (lf 1695919) (lf 1695919)) (lf 35737416605713) (lf 1540282755513507862) (lf 141304224686273)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953443865) (lf 139103322218653) (lf 3359031)) (node (node (lf 53328528777241) (lf 131956428636256) (lf 53328528777241) (lf 53328528777241)) (lf 1614019) (lf 57731273498665) (lf 3424615))) (node (node (node (lf 13221798021) (lf 10201366552) (lf 13221798021) (lf 13221798021)) (lf 89464347790445215167578120) (lf 1712335) (lf 1859763)) (node (node (lf 1234000593027235859) (lf 12080242740) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132504104607889) (lf 53332287348761) (lf 3449251)) (node (node (lf 88520954929289) (lf 15436636262) (lf 88520954929289) (lf 88520954929289)) (lf 12953493661) (lf 1004422578034032798) (lf 3506497)) (node (lf 123708011454617) (lf 918844288368394372) (lf 136904835670185) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 116558702215196) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 132506252353741) (lf 136905775456473)) (node (node (lf 99516339626131) (lf 13893025846) (lf 99516339626131) (lf 99516339626131)) (lf 12148056213) (lf 123709622493385) (lf 3375385)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592303) (lf 141302345375905) (lf 3293515)) (node (lf 15235113123) (lf 99135754527523827993837576) (lf 68727060930605) (lf 10470088732))) (node (node (node (lf 42334217707533) (lf 11274936360) (lf 42334217707533) (lf 42334217707533)) (lf 7449600047) (lf 51132995510293) (lf 16980599021)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 135802505322663) (lf 14967087323) (lf 3309863)) (node (node (lf 6375596059) (lf 16913129596) (lf 6375596059) (lf 6375596059)) (lf 1581121) (lf 1612349146718330918) (lf 3318163)) (node (lf 99517413499043) (lf 8560262142083443753096) (lf 7584210991) (lf 1695751)))) (node (node (node (node (lf 2483101701) (lf 98966247473176) (lf 2483101701) (lf 2483101701)) (lf 100616656707747) (lf 14832771277) (lf 8892402629997261095088)) (node (node (lf 5435957257) (lf 123156845821996) (lf 5435957257) (lf 5435957257)) (lf 62126769446953) (lf 119311441649815) (lf 141303956119745)) (node (node (lf 18143619768329) (lf 13422362691) (lf 18143619768329) (lf 18143619768329)) (lf 12819325099) (lf 9298154428528259072156) (lf 3506487)) (node (node (lf 35736342700049) (lf 16107044964) (lf 35736342700049) (lf 35736342700049)) (lf 1613893) (lf 62129454227529) (lf 3457387))) (node (node (node (lf 581639) (lf 138548666662936) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 1712209) (lf 1024085)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282405043) (lf 48933972287513) (lf 3178761)) (node (node (lf 119307817394313) (lf 2031811) (lf 119307817394313) (lf 119307817394313)) (lf 16980123805) (lf 53332689952801) (lf 3211591)) (node (lf 8265006124671624773776) (lf 98530627489893313900199942) (lf 1630363545496281130) (lf 3473789))) (node (node (node (lf 92919001325701) (lf 126454307012636) (lf 92919001325701) (lf 92919001325701)) (lf 10994736874783114616866) (lf 132506252353681) (lf 140754200477912)) (node (node (lf 117108525703317) (lf 12214632502) (lf 117108525703317) (lf 117108525703317)) (lf 34638441930775) (lf 119311307448473) (lf 3490073)) (node (node (lf 18143888236565) (lf 14362992726) (lf 18143888236565) (lf 18143888236565)) (lf 4228341815) (lf 9445746397715736690848) (lf 3211601)) (node (lf 55528088969251) (lf 110514274869385) (lf 139104396091627) (lf 11543830572))) (node (node (node (lf 918828892453707908) (lf 123156577386536) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 119311307530389) (lf 16980484317)) (node (node (lf 47832447000599) (lf 131953878499386) (lf 47832447000599) (lf 47832447000599)) (lf 1107989974220161174) (lf 1810525) (lf 3424553)) (node (node (lf 12819112095) (lf 126458065109076) (lf 12819112095) (lf 12819112095)) (lf 1441187619047669808) (lf 128108608643239) (lf 3440993)) (node (lf 99517413499013) (lf 1679555) (lf 110620845065368920025317422) (lf 14362001415))))) (node (node (node (node (node (lf 1106053) (lf 1106020) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1794243) (lf 62129454063665)) (node (node (lf 1302673) (lf 138549740404776) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 990910679573217476) (lf 25636356158)) (node (node (lf 118207768879251) (lf 109964048269376) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813337) (lf 53332555702301) (lf 3309867)) (node (node (lf 12819095703) (lf 14362116182) (lf 12819095703) (lf 12819095703)) (lf 12953575601) (lf 8781695141208057757862) (lf 3375461))) (node (node (node (lf 11074084997) (lf 13087473688) (lf 11074084997) (lf 11074084997)) (lf 127005875364007) (lf 15906611405) (lf 2023651)) (node (node (lf 14026940553) (lf 138550008840236) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 9076798002144061472918) (lf 3195139)) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16980123835) (lf 6510338079) (lf 3440955)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715013) (lf 132506789404841) (lf 3457393))) (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 128104447385737) (lf 53331750363153) (lf 16712130791)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 12282388643) (lf 119311441764505) (lf 3293455)) (node (node (lf 972865490711134344) (lf 116561655005256) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135012671697289372) (lf 12986944728738332016672) (lf 3424585)) (node (lf 1306066984232058915) (lf 8486466157489704943750) (lf 9224444023324234498218) (lf 3441023))) (node (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 59926403915789) (lf 14430150867) (lf 16980598971)) (node (node (lf 117110136348821) (lf 105565599039546) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501730326) (lf 136903761928345) (lf 3326235)) (node (node (lf 10805813397) (lf 15435874383) (lf 10805813397) (lf 10805813397)) (lf 106115691405495) (lf 1053968771877191842) (lf 3408215)) (node (lf 55528357437477) (lf 119311039013001) (lf 132507057627309) (lf 12482723847)))) (node (node (node (node (lf 1204359) (lf 2031623) (lf 1204359) (lf 1204359)) (lf 56628003282983) (lf 1679437) (lf 13577312604388730732592)) (node (node (lf 1433735) (lf 105564659515436) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 990910679573102740) (lf 141304224751841)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 123709890928845) (lf 3375413)) (node (node (lf 53328528793625) (lf 138552827412566) (lf 53328528793625) (lf 53328528793625)) (lf 1153027620231053472) (lf 1908841) (lf 3539301))) (node (node (node (lf 13221601413) (lf 116558433779736) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 647239) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 48934106603593) (lf 3350935)) (node (node (lf 88520954929301) (lf 819267) (lf 88520954929301) (lf 88520954929301)) (lf 16980074669) (lf 123710025195735) (lf 3408193)) (node (lf 123705863938201) (lf 112713432342661) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957384) (lf 101553901283135817486237712) (lf 16577781943)) (node (node (lf 86321931657363) (lf 13087719478) (lf 86321931657363) (lf 86321931657363)) (lf 1387139475112755220) (lf 136903762043081) (lf 3358995)) (node (node (lf 50031738724379) (lf 126457259802696) (lf 50031738724379) (lf 50031738724379)) (lf 4362592315) (lf 141302345474209) (lf 3162443)) (node (lf 15235063971) (lf 44535120437257) (lf 68727060930661) (lf 10200743943))) (node (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8707655931444491223180) (lf 14430134419) (lf 208915598770268)) (node (node (lf 7822230218758660702340) (lf 12482895930) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105015642841239) (lf 6376104027) (lf 3359011)) (node (node (lf 1302559) (lf 2031695) (lf 1302559) (lf 1302559)) (lf 105015911309471) (lf 1892455) (lf 3539287)) (node (lf 55528894341157) (lf 8560226109437932765320) (lf 1957999) (lf 1597575)))) (node (node (node (node (lf 1597603) (lf 85772107743256) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 5167947789) (lf 132506789224625)) (node (node (lf 927837191354318982) (lf 13892943916) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 1540279456911376406) (lf 141304224555201)) (node (node (lf 7895918115861830975622) (lf 131954281152576) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11511056563710617616424) (lf 139103053717709) (lf 3408183)) (node (node (lf 35736342732817) (lf 16644833376) (lf 35736342732817) (lf 35736342732817)) (lf 1630403) (lf 62129454243913) (lf 3457383))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (lf 89464347826474012186542088) (lf 1695943) (lf 1728691)) (node (node (lf 10134659219) (lf 13893009460) (lf 10134659219) (lf 10134659219)) (lf 7084346957107568115856) (lf 48934106505241) (lf 3482023)) (node (node (lf 119307817394327) (lf 16107044931) (lf 119307817394327) (lf 119307817394327)) (lf 16980123829) (lf 1843297) (lf 3522881)) (node (lf 7084274890716363292816) (lf 954875284410613892) (lf 1117024664621465800) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438613270563) (lf 123709085556881) (lf 141303956185305)) (node (node (lf 117110136283283) (lf 116560447045686) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 136904298930389) (lf 3408153)) (node (node (lf 981871590655615122) (lf 14227767375) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592287) (lf 9445746397716005191888) (lf 3342667)) (node (lf 8338730055520019054755) (lf 99135754527527676485877768) (lf 62129722466349) (lf 11274616839))) (node (node (node (lf 24740957888517) (lf 13892911144) (lf 24740957888517) (lf 24740957888517)) (lf 12819243183) (lf 12544200349672429617172) (lf 16980599005)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 135802505322647) (lf 16846151899) (lf 3326247)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 35738356228145) (lf 1612345848116068390) (lf 3342687)) (node (lf 99517413531813) (lf 876635) (lf 7449960551) (lf 1695879)))) (node (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (lf 100617059377319) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 82209907429036952849055752) (lf 11543543852) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695639569) (lf 9076798002144061571270) (lf 141303419248833)) (node (node (lf 31337759301641) (lf 13423370312) (lf 31337759301641) (lf 31337759301641)) (lf 16845889723) (lf 1826911) (lf 3522871)) (node (node (lf 53328528744465) (lf 2031716) (lf 53328528744465) (lf 53328528744465)) (lf 46734412161093) (lf 62129454227497) (lf 3285391))) (node (node (node (lf 1122439) (lf 92369446043676) (lf 1122439) (lf 1122439)) (lf 92919941079177) (lf 53331750395977) (lf 1024053)) (node (node (lf 1220629) (lf 12080414772) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 53332287234073) (lf 3326217)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148121757) (lf 12986944728738600517712) (lf 3227975)) (node (lf 8265006124671490523280) (lf 98531217821735768159698950) (lf 16040960235) (lf 3506557))) (node (node (node (lf 110511187370117) (lf 131951865233436) (lf 110511187370117) (lf 110511187370117)) (lf 102816082649251) (lf 8855446076609906966728) (lf 136905708339416)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 31339772698647) (lf 136903762026649) (lf 3522841)) (node (node (lf 15944730714125) (lf 15033172047) (lf 15944730714125) (lf 15944730714125)) (lf 4228341807) (lf 9445746396616225063072) (lf 3342673)) (node (lf 29140078338083) (lf 119310502125705) (lf 132507057873069) (lf 12080021511))) (node (node (node (lf 253969) (lf 11275108392) (lf 253969) (lf 253969)) (lf 16040452263) (lf 121510330785941) (lf 1153060609606910172)) (node (node (lf 47832446984211) (lf 16644522042) (lf 47832446984211) (lf 47832446984211)) (lf 1107986125593821334) (lf 53332555817045) (lf 3457321)) (node (node (lf 14966595743) (lf 131955623329876) (lf 14966595743) (lf 14966595743)) (lf 1441187619047669792) (lf 128108608413863) (lf 3473761)) (node (lf 810742502202319010) (lf 1794253) (lf 1080995317913600174) (lf 14362402902))))) (node (node (node (node (node (lf 1204357) (lf 15436144742) (lf 1204357) (lf 1204357)) (lf 30239321546787) (lf 1925315) (lf 13577312605488510992464)) (node (node (lf 1433745) (lf 98967589650476) (lf 1433745) (lf 1433745)) (lf 62125695688749) (lf 990910679573217428) (lf 210014103650366)) (node (node (lf 100615985504407) (lf 12885549120) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558569) (lf 68725987057693) (lf 3391789)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 17248559295) (lf 9076843046387410583718) (lf 3391845))) (node (node (node (lf 13221568645) (lf 109961363914776) (lf 13221568645) (lf 13221568645)) (lf 6715398561535624495238) (lf 14832738445) (lf 2023635)) (node (node (lf 11879587985) (lf 100067638165556) (lf 11879587985) (lf 11879587985)) (lf 132504104607919) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 84628054252196339615170568) (lf 14362894422) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12550840493) (lf 6376087639) (lf 3522875)) (node (node (lf 123705863954585) (lf 16644964464) (lf 123705863954585) (lf 123705863954585)) (lf 46734412128261) (lf 136904835915977) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 792726454291169416) (lf 62127843385361) (lf 16712130775)) (node (node (lf 46731190542357) (lf 102266795671606) (lf 46731190542357) (lf 46731190542357)) (lf 12282388627) (lf 123709622509769) (lf 3326223)) (node (node (lf 972865490711117960) (lf 117661166649416) (lf 972865490711117960) (lf 972865490711117960)) (lf 1564735) (lf 12986944727638820388896) (lf 3457353)) (node (lf 11208532131) (lf 1646665) (lf 1941613) (lf 3473791))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 11068532859376786292772) (lf 14698586323) (lf 16846119099)) (node (node (lf 117110136283269) (lf 12482797626) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579666835849238) (lf 9150593986187843240136) (lf 3391773)) (node (node (lf 14832378013) (lf 15436734566) (lf 14832378013) (lf 14832378013)) (lf 106115691372719) (lf 59930162274341) (lf 3424599)) (node (lf 29139809902597) (lf 128107132035209) (lf 139104127393965) (lf 12483354682)))) (node (node (node (node (lf 1335431) (lf 2031751) (lf 1335431) (lf 1335431)) (lf 56628540153895) (lf 5436448837) (lf 132507192107217)) (node (node (lf 1433759) (lf 11543273516) (lf 1433759) (lf 1433759)) (lf 26941055115281) (lf 1761367) (lf 141304224751809)) (node (node (lf 118209782145171) (lf 123158187999296) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 139103322218709) (lf 3391797)) (node (node (lf 53330676293663) (lf 15033204832) (lf 53330676293663) (lf 53330676293663)) (lf 565315) (lf 62129454243941) (lf 3359079))) (node (node (node (lf 11074183301) (lf 117657945423896) (lf 11074183301) (lf 11074183301)) (lf 89462576903014139050622984) (lf 778319) (lf 2056371)) (node (node (lf 1812111379) (lf 13087703092) (lf 1812111379) (lf 1812111379)) (lf 132504104607913) (lf 48934106603545) (lf 3416479)) (node (node (lf 84122774184073) (lf 1597540) (lf 84122774184073) (lf 84122774184073)) (lf 16980074653) (lf 1008928926708908190) (lf 3440961)) (node (lf 106113677861009) (lf 117111478853765) (lf 136905372803241) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 123709085556937) (lf 16577650871)) (node (node (lf 99516071190675) (lf 109963377180726) (lf 99516071190675) (lf 99516071190675)) (lf 12148170917) (lf 119311441666201) (lf 3211543)) (node (node (lf 50031738707987) (lf 131954818023496) (lf 50031738707987) (lf 50031738707987)) (lf 35738356211743) (lf 141302345441489) (lf 3195211)) (node (lf 12013854883) (lf 57729796874249) (lf 62129722662989) (lf 10201653272))) (node (node (node (lf 24740152582149) (lf 13087604776) (lf 24740152582149) (lf 24740152582149)) (lf 3288719403) (lf 8043744303020015894674) (lf 141304224768221)) (node (node (lf 7822230220957683957892) (lf 13893058618) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 6376087579) (lf 3211559)) (node (node (lf 2214846491) (lf 2031823) (lf 2214846491) (lf 2214846491)) (lf 864796144299262110) (lf 61029808136231) (lf 3359067)) (node (lf 95119098552483) (lf 8560262138234951729288) (lf 7584211051) (lf 13422362631)))) (node (node (node (node (lf 873787397950718084) (lf 92369177608216) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 100344827939109294114897932) (lf 9445818464107210014928)) (node (node (lf 1187857) (lf 116559775957036) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 12617996333166656798742) (lf 141303956250849)) (node (node (lf 7896026205551422750854) (lf 16644571200) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 172627486793770) (lf 139103053717661) (lf 3424567)) (node (node (lf 53328528777233) (lf 138553498501216) (lf 53328528777233) (lf 53328528777233)) (lf 1728707) (lf 62129454243881) (lf 3506535))) (node (node (node (lf 188423) (lf 131951596797976) (lf 188423) (lf 188423)) (lf 89464347826477860678582280) (lf 1827023) (lf 1126035161941164210)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (lf 8855234388183685070992) (lf 53332287332425) (lf 3547567)) (node (node (lf 119307280507017) (lf 16107724912) (lf 119307280507017) (lf 119307280507017)) (lf 12953428125) (lf 53332690051105) (lf 3547567)) (node (lf 8264866511433774596240) (lf 1630279) (lf 1080992019110232232) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 132506252353737) (lf 1153058410315186392)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 1499191) (lf 123709622493337) (lf 3424537)) (node (node (lf 981886983952621714) (lf 14228774996) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638576148527) (lf 9445746397716005191840) (lf 3440973)) (node (lf 1351717) (lf 99135754527527676485861384) (lf 68726792429613) (lf 11275395112))) (node (node (node (lf 42334217674757) (lf 116559507521576) (lf 42334217674757) (lf 42334217674757)) (lf 16040468655) (lf 121510599237843) (lf 17249050861)) (node (node (lf 30238650343447) (lf 12483067962) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 14967070875) (lf 3375401)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 35737953509409) (lf 13208364209916567142438) (lf 3375457)) (node (lf 95119098552453) (lf 12175328519692063703106) (lf 7449960495) (lf 14227767303)))) (node (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 9731940489) (lf 126455380754476) (lf 9731940489) (lf 9731940489)) (lf 62126769446929) (lf 8191327264458147414166) (lf 1157563659344281824)) (node (node (lf 48929945346057) (lf 1695811) (lf 48929945346057) (lf 48929945346057)) (lf 9224227823600260169882) (lf 53332690034775) (lf 3277113)) (node (node (lf 53330676293657) (lf 16912449636) (lf 53330676293657) (lf 53330676293657)) (lf 55530505183301) (lf 57731139051561) (lf 3342703))) (node (node (node (lf 1237127) (lf 94568469331996) (lf 1237127) (lf 1237127)) (lf 128104447402149) (lf 62127843418185) (lf 827477)) (node (node (lf 15944596496403) (lf 126455917625396) (lf 15944596496403) (lf 15944596496403)) (lf 12148170915) (lf 123709622509781) (lf 3162383)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980025517) (lf 106389051217826615441096736) (lf 3342663)) (node (lf 1335331) (lf 127008023060679) (lf 15906726059) (lf 3359103))) (node (node (node (lf 110512261111941) (lf 16644276252) (lf 110512261111941) (lf 110512261111941)) (lf 1053937981860438178) (lf 8265082710607389065360) (lf 140754200363224)) (node (node (lf 117108257235077) (lf 131953610063926) (lf 117108257235077) (lf 117108257235077)) (lf 34638307581975) (lf 136904298930377) (lf 3195163)) (node (node (lf 51129237020685) (lf 15034081376) (lf 51129237020685) (lf 51129237020685)) (lf 4228341791) (lf 15772475619) (lf 3375445)) (node (lf 55528357404707) (lf 128106595147913) (lf 139104127639725) (lf 12080701492))) (node (node (node (lf 385041) (lf 126455112319016) (lf 385041) (lf 385041)) (lf 16040583343) (lf 121510599237829) (lf 7449862207)) (node (node (lf 84022336846697872777953286) (lf 138550948364346) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1107989974220062870) (lf 53332555816989) (lf 3506473)) (node (node (lf 10671579287) (lf 16644735060) (lf 10671579287) (lf 10671579287)) (lf 1441187619047604256) (lf 131407143526599) (lf 3490145)) (node (lf 774711505958748292) (lf 1925325) (lf 1076488969238724782) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2293614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c2434a8b87e20fbc20c83b48d671acc3bd4a8990ca2a1e320887c950b120c2ae47798c8220ca367c6cf0dbf1ecc36f47078f721c1a3b0c5470ef21d82541c63f10ed279e4f3878695030b344de872c94ff136c06881428e071ecc3814a7d89ca197a53dc68b0cbd248e491801694f3115c1f84a7789be29ca53ac4e509c22652539c68d0cbd29c6347865e94df1fe44ab809494db115c2ae4a6b89ca136c4bf47898f5e1e22474c8e90fce005a534c99d130a299e323865c94cb0abc1264a6381c2136c0a14a619156231434788c294bf1394267898a94bb0abc30f4a5b921a0cd445c46f18f3a1bc252cc6490cb5295e3df837e94a30d244ee4a4f8d022916516877682bb05744a28a3f8c7e252a517c9d90ded27a62b186369377191c261865a8e3b1c7424986b70ed91fbe146889282bb057407080e5104e21344dd86470c92251c46780fb0fde24140c889e8944b1f043d049e986a20c2452749bb82ba039442680e1104e0b443c2865b09aa130c4a48947032628fc4a98335065624144dd88ea93c30494389c7130f821b4a4ddc7850cb612a432c858d069a148c5128685129e1f2c4e589e88d5f02041fb86c10f661d3a0aeca2f02ba1e143f8891d13c2233c15d864905aa196432d89e303ae26ec3578a450b1a130c41388711296224c1898639051a254c19588eb149a081411886fb0d661cbc1a68378949b0be417e8185022927860ae87850fe224744f08307061221c441389bb13c6289e31482d493c31e1451386290c6a278432d89e30986209c4a38a4d14a128a65148712944f289c522c785129618e44a98341109a29140c8862713c6209a513c6af112605743c287f1123a0b544dd887112960a3431c8953065623ac1a489dd06f2253439586450d72196c4f187130986209c51382e294ab272c1c14a5387361222528c0fb149f0df44ed82e2949b06440cf884d12921354525c511090d291e26a8a4282bb1abc449815d145f24143f7c33514811abe19f8a4082bb03542348007123a28fc4a98a470a1e14544a4815d145e209c26e83b30911057651f8953148e13ec06a846906822134522832b11d6098c16082d503ae004400387851282246c3f7894b03fe274c4a782950ba20d341bf872b0e5a1ae435787210dce1c1c18c831704d20954129815d149301c44e74a4781aa11a451f895306822134522832b11d6098c16082d50022001c3c2891d0916121c25484d509ba130c4a48827128e0ecc0ff84210cfa188c32c89d30b1a253c1a68523144929160c88199104e252426e8a438a1e121a3c2c7851483254c51fc639129528f6399877f8f021dfa51dc4dd0cb91ede3db87798f721de251cc465094528de3048681146b28b43d04a33852a28c62f8837f0f7e1a0a517c6470c92251c4678523141127d61c087bf93ea1efa506c5230e6b1cd450686848f271ebc3c949e185760af44f088ce94431adc38e4a198a0606642a04a0b83320dfa3c2c94b0c8218fc4588951128a1a2c346868f129e25244828a190c4e18d42328a0b128e148c510882709ba038416a8679067e0cac0eb848d112623ac1cd85d1069a15ac3428785145b1f043df4a21928e148c0cf84b31442289650488cf0d0a1efc3e286b90d661cac3b3849301e20bf45128871053628ae18983809433252c4a8868f120a1a344a4868b129e18fc4a28641116228ac4138a190c8a191c324894d128e233c2f884b30a4603ec1a889fd93fa1a0a515c4dd01c2286e33c84869433252c4a8868f120a1a344a4863f128a067c50d88cf06a20c2450c8a298d721cac1be4a1986120d443898a1905c6130c513c0fb128d286e4a589510d1e24143468949033e1a2c4a7863f128a19044588a21067e224c14a837f0e561ae43df86830d0a17c4291894d128e130c50d4a25840a08844a685f10ae61a0c511c7930f5e1f12510c34d065623aa50fc2bb05f5287633286369437190445882bb12a2197434689490a3a148c4a3849d0ce315e4338863694331efc389835105c61a1407880fb0a3a12844a34a1788d218da50ac6b90ec6124a509c5f10c1128462918540941f06441c14a0d8d6e1f2a503c523140d282e2c687f11286247431c86410c7e254c45889450d161a34347894f129224142ce858f10e2253432e84dd0986209c4a383c10a46280c4678a0986120d44503c0fb0d0a0b8c502c7c50e2f1ebc38b4a038576088417c85870b12157c13f85fc9403130c32e49ff8d0227f624989fb8f8a27e63d7876693ef119c31b49f58f821caa4f9c46509391c3e38787b90da927c60688469090d27be0d880948d77020402a86bf0f621aea39fc73f0d8f020435686c693db141c2a049eb89a2251a4f4c19f06fa0c4c4e9887093cf1ee439649e58f721eda4f1c4dd0cb527861a488ea93bf1f043c749dd860e0a34107837905c2276e39589d98f821c4a4ebc007002207fa4eac1cd0ac9274e2d7865893a31ebc39749cf82c6058403a814b0292273600180810d4a1ecc36046a980061a9e35486a693971adc39a49c98f721d824e3c00307ee1a9c3d68750938b143c33e49c38812146a4e0c45b0562187a4dfc71305c526f63dc870e937707c40fc801693731694110824c880f101c00b49b7841e15ca4dac0fb096612524d9c4410a0a151a4d8c4ff0a3e15024d7c29506f526b618083091035) (ReplayFast.packedGroup 6 0x287a55ac395156901b601e806c80d300f4034406b807a01aa230c43308c1117e219845e88c710cc231445d8866117208ac03f0229045e01f8116822700fc0894229808208a2113c041044d08ae020822a8a5f10dc297446f872e11ba1d9c393076517f621c85fc93ab0e644ea456587321592299c4370a6514c621b8530878b0e541e243c1872a0f022ffc4390bfd0f0e1ca83c2827300f409c4183886e060a606c0fb09251b0e36180808d4b1a940014c0b80b2091a393c7370e4d1c863e087209813043c17d46a785520252213c15100061a9c370402980c22f8c0a38427005201ea603c681180b147424e400182a2000412d4c038c9e044417d4bd791de2f5a600c41b084a18725ffc5290a4e1aba375c6eb01012ff62f6858a8dd71afc3d886ea86e3021c0428370937f0d1c3e089be894b10dc219855a893f127c31384a48f3b081417047398c960efc25246a38d461ce2361c79d0d852fee0f4889c97e723d429188f297cf2f9c5f943b587260ed25fcc3bf09392fde21c84350b112bb617d82f9020e2bb25fac21d05f12fce30f8621084a16f42054bf18bda1a0a5f7c0f109252fb61b4836701292fae0f681e110f92fa602080430b112f9e1c9839507d12a3e1568a8e97cb042c0a24be380c202b24e1c3ff13852f8621c84330c3d2f7e2eb85d313352f76012813c97b7110c3064bd981e212825ebc7e701292f56078851d09412f4e15880650499147e28f849097a303c41db8494979f16541dc83d1179b12441018740979703ec0c984930ecf1504359c6b30ecd2f263118bc78bc219f2235c4a3094a11ac29741398142008c09c80688487192417f82430cb12f163898128978715d44ef86f694f716bc53d47558eaa0fda5e0c65d0cb616b43504bbf83d2167411c4bbd82522eee59f83829773189c2424bb78a2e121a27cc50909f12ed628884d309192ece22283d4953b0bf417d827b15392ec617b823d05a92ebe318858a975b0b5431a848897571dec2a34ba9804e0f8c0354ba789ca16cc03383ee974b0c241a483791747276c5ca4ba18b5a137c32f4a9581ee03cc4e646fd952a1bf25cfc4c90cb52e763118b9b8d32274a5ccc22314992e5e10d8a4c972b03ec1714b93877215d25a9c69b0cb51b7625e8b528daf1ebc36b46b78d6e1b72360c6c101011c3e166870f02552e461dc8570971f18b42ae841909091ae635c80fb137d2e36397871716692e2e2d386568d6b1ad437e4b89889a2e1e04087590f621afa5c2c22105f12e0e34786589703274411c46fb8f5e1bea5bfc0c716a52df61a4820f166a28bc11b4b7b8d16274a5bcc23916ef0e044e8c9d10df52dd6221819f07ae0e045b9c9d10e892dc6221854696df043c17e47518ea20fda5b6c19106f91d863b08b5896d7067c14d831300a208e45b4c12b16cf1bf43d386d896cb1e1c37c4b638216128a5b0c4e50cb92d7e2ce804504712d7625c819f0249055e05b815696b7140c5acc4b7074211d25abc34705f12d4e0c98b5296ab12ec5a9c05102552d46271865a969f042c17d4b4d8266091a5a5c5b10c412d2610d82f8968f08142ba4b4584160d5c170415782fe055a36dc7810db52d0e17e82f901e20d1c0928b4186f22cfe4e886d6967b182c1e885ed076e162a4f7c2bb05f9069e0d389ee9677168422183d49673042c17e4b378c8a169c27b4b35841e0b82599c03700720b9218dc38706360d12598c593041e08c2596c50916591d8e28784d50919080e3e0876283fb07f40048202965f06bc156838c965b119c245452d8a5a1552595c52d08d61272594c10701292c9e34e81b30ab92c961a8837a9647170c31b42a5854a02523a6c0df09110ace1d58484854f0acc15380948d471a8c3a683f6964317c42918686963f0a7c224860c963b0f142d583c089ef0efc55d86310b0d06f62f88597136d06e60dc80850379060e0c184f70a5d2c6e1e9809b07a12c664be869112ed2c5e13e827704992ace0bc8ab2962b0d6c1714b138c7621da588c4570ab52c3e2f88606961b20b4585c63f10651d3e3a783f68ef31de440d4b0995020e0a583cae510392c1626c865c960707bc1234b0181b61b4628b8465090d1ab636883f70d5a1d5257fc5230d092bf62d98a7c955b2ab44874afb8c86235257cc5ad0cad2bde321887695eb18c42434af38c7620ea512c24d038e093a3c7ca250f1d2bc61b282fa95df16cc5724aed843a0252573c4dd15cd2bae4ce8ae98c82230a573c0db02852b96324865c95c70a941264ae195b62b7e45b8add8c76231256dc6430c7a2602560cac111852b6655f8ad7916e2b5631f88bc956f010c55b4a83950621f2569c5f10ae52b464428acf8c7221f2566c6990cbd1b9e3dc86e6959715542ae817d03692b26210841f0cf92b1e110824a958b190c4164ac389c629ca560c64312fd2afe3208abd8c8625e255dc3bf0c96128a55cc63f13392ade32e8ab58c8a191c1e24aaf955e2a2a559c55303752ac610d82c505f92abe1f883ef0756118a556ca7312312aae0d984e302892aa64588aa78c82252a552c393072a0fba551c64113392a6610e8a9906ce2a8631482fe953f086c16282f6953b05ec04a4a9b8c86242a54cc36705ed2a5e151821d04992a5635a8710952710cc21a83f09523139453846e98d6e1ba2547c2a301291e1e3dc8786951b)) (q (ReplayFast.packedGroup 6 0x47c47e88ff11d623cc47a86470d1a195c2d388f711f20794598411f851a06441c187310d961cbc37d872b145a276425c84af09760d245288937023e262c4d183bf09ee248c24f44f78a3a1a1208fc4af023e263449989a4823f12bc25c8b15182603c408f89650cae1a344c189910f3a13da4b2c58d0b4e08e40f28998926f25444a98949129a304c346855d1406195c21d894f0b1a24dc4a54829860e0c2440b47cd955e1f3441f884510be205441e828d06920dec39589d9172a2cd442a893310b51f363e688238c7e21f23e6c965103220ec40f88230f9a20a441c828d06920dec39587310e6627643908a2d0d961dfc59a88af106a24ec5018831106e140c0cc89b30a8e150418b85250a421a0c22485b90d5d2596063819112ca228c445834916da1cac39789d90dae2e5459a812b1132227c02285a7077e2a2a4b2c191018e0a341c1872b0e5e1c8436b812b024a011c02580f101f61ffc49c896d11fa262c1a48a5116d6268c0df8abb08da1e023ffc3510322031c14683830e5e1b5c095804b008e0494395872113b21ffc49e897111fe2ad45b547ff818e064414683830e5e1b5c092812b0096011c39589d90ffe2ad447688e7115e2a523ffc191018e0a341c1872f0dae04ac0258047024a1ccc3bf872d13921cac4ec8a51115e2ad407d8c1301ee03cc60887ff0d1a195c2d3896512622a52609c6450c8e261a608c0c70a06151c23a842b071e2a52557caaf107e211442f8815107a2134430828d069201441bd872b0e5e276437d8b3510b6280c42e85a10472079442c4aaf955e218c434887310da21c440b834916da031c0c8872b0e5e1c8436b8125025601240268b6b04aa0c5a5b5ca9504a60c5a557cb1d10762abc41c4b1d818e06444a0c9410692222c475828d00a20e0c58ccb3f025525061be872b0e5e276436b81250256011c028804b1236250455bc8af152a2ad610382e0955f206440f8827051a0d241bd872b0e621ccc4ec86cb0efe2cd441a893b1062140c50181990a8e110c41b4a038c8a1a2c49fc5a30cad24ee322868d0aba195c21d858d0b4620cc41b89378ba21832466c8f1116e20b443b898112fe23544298897119a249c481c4a906162554490834916da0644146872b0e5e1ccc5d289d90dae1bec4ba88af099a13244a2897700a21b7409480c3126e240c54a493780e2111435848cd912e214c43b882d119a249c495c30b06922db40c8828d0e561cbc4ee8ba513b21bec4bd897512562514499cb1505c224be0788205166d24ae3228051097a25dc34686570b1a25e448ec1e50471233644b885310ee20b4466891d124f0cd4485491d86160d245b68191051a1cac397873313ba2e944ec86d70df625ec4ba88af08da24744a28abb124703c458a491d861601440bf8903840e076411748cd90a620b418587af037e0cd4485834916da0644146872b0e5e1ccc4ee8ba513b21b5c4bd89750c8a1584457817f128a169c1df879d0b0d05fe185895512420144095812902fe030c54a48af84160b820bfc0710d6210ec223844512ee2c642ae40b782fe02dc08b48918c5a121a3ffc92912ba1ffc4e6486f893e128432583c290971094210848a815b016405648258c5a12223f6c63509151f4e41e81e910b116162c286250b111f061c9848a8f73193450147b3897a2daa3d8c435156d005e40580168f4b20043d2479b90261e6a3cac7cf0f291e0640787808ee71f8c3b947718fd61dc23b7c7df0edd1ebe3fc89228ed71ff43b54757900e1d5a3a9c7d30ea51d3e402874e8e931f5c3a447478fb61d1a394c7f10e5113e633184f88f5b10d458e440b8fea102a1cac04307291e9e21a8ab4878b10d41e243c1886a0f021e1c43507850ef621683bc877710b41dd43bd87220ef21ddc3910775102e3f6840a802b0054205400b8016102a009c0130815005e49b80168f4b24ac00b479b927e005a3cac825002d1e0649d80168ee7233400b47719206005a3b7c8af002d1dae49380168eaf24cc00b47539096005a3a7c92f002d1d2643780168e8f224400b4729923a005a202c405002d0e561ca8016872f0e5c00b43fb87f6005a1c9c393002d0e661cc80168deb1ca437a46e58e521b9235ec7290d790fde3b983f681031dcc04040038ee6000a39ec7ad0e791cde3d9874e8d4b1ecc35246ab8f621aaa380c7370e011c2e39b870a80431ebc01047458f5e1d1235fc7b90d7d1c8e3dc87228d631e0435846ed8f021daa366c7810e9116ee3d385ba813b1e9c04e46cb8f4e1e92364c7a70f291b163d3874689e31f0427841c58f820712059c7c1016516ee3cd85ba89e31dbc27846bf8ee213c220bc757082d0fde3a983f6838b1bb40e240b38d9a02ca04ec6c901391ac6365809c81031b1404046ab8d7e0202010c6b10041000e3558002954b2a945574be797c22f9a5b5c5a116d52a5601b8a9496ff12dc5bf4b7d860e2df2545caa515151aee01a86ba981f12bc6064b8f8a1a2e3a27bc64b09ed2ade1ca8ab697a716c45e944f988ce13e259bc4cd166d2c761ca8b1c956702a455942178072085a109c039042503fe01b80fe842b00e410a444d885611322fdc4310bf514ae217852a87530e3c1d44055806a0152029c03500a50ef601d83bc877700ec1dd444b8856112a080c03702012ea601e8ba897431a5c5d04a1f8c92) (ReplayFast.packedGroup 6 0x133426488b11176067c23988c118c31a2c62fc5a30cb1315e0cf8472927720a462b81591032207c146834906f61cac39889d9145a1b2c59a8835127620c458a868518b205d4291852101620544367810098af20a462b868d0d16317c1a4834118b6221c45b88bb11821cac3978733051a067c4ec86d70e8a1dfc5d289dd162a0b8423988b9117e03c41028b371161317e44588f111ea23ec146819f06a20e04395872f0e6627644ef86d70e8a1dfc0de88f908e624bc4754c5d8b0218c424e492f972a0b84171892f11e511ce25c80510b42110c5aa83d708e6151a62dcc27113622840cf829b07012d965b2823898b30a341bd83190e461cb262bc8290682221c454828d0692196c1bd86450e5622fc619c9d91669309e146837a87970b5c1e54bab8326140c25c8bab16fd2ade59a8a2f046129261ad830b156e2c52466c8291492311461988cd184e218447f80c703220d241be872b0e5e276436b8b9516aa2634626c4cd12a5309e6268c2698ab13344264c53869206445b6872b0e5a1cbc39989d913921b5c3bf895c989b3134628c33f108131361a480c703222db4395872f13b21b5c5ca8b55067e22c426688b8949323345248c45935630f619f88c294932924619c83b067e206a524ca4911fe309e19f88a89843005400988e894932924420833f10c1307600a80130ea529261a48829018e06445b6872b0e5e276436b8b95166a2d545248ab5126726344d2893312a5305e0958125008e012c55b4ab5818e06441a48b6d0e5e1b5c5aa872b13b22e5459a87330efe1cb44e4868d0f0a257425c8983126626424aec0c702560494023804b12ba140c2a3847508560e3c55b495d9252257455b4a499826196a466c8b7067e26023e6c051097a2cea1e5c8cd0f9a0f2c432886910ce20f4442888314920cd44354a49902e031c2548829069206445b6872b0e5a1cbc39989d913921b5c3bf8b95025621e426684c910e221ec2818547079a11d21e5c7cd119a0f2c45188a5110e20644448c3d139f0c2c41f80c7111612a41a48b1d16da137c266872f1136226436b80fb16b90f2e3e688cd0796229c47088e3103a210c62280c709520c4c146819107061cbc39986d70efe04ac02888cf09be133446c8ab511ad0f2e3e688cd1616233462581d915710d5e1058c3283b30f2c614830b09522184408893d12e2031c0ec84df099a265c4c68503032603ec09286d30daa30ec4ec86e706ae292417243cb985212a41e581d909be133452d8c4d0a06148c5e543cb90820cd442341d9861612a41e58c1d12a6204449e897112321a6c34c8997135216840ec43cb818e0c2c25483cb12a6204449e897100a2309c32c858d03b2265c2648c171319076602880c70616140c0c986dd0da61b5436c89d90dce1ad40b181d900e2273a1e5c0c709520f2c628830b1842305e07d8c1698a303ec1858905189f014460b43cb8952296c2648c4d189e0f2c610c05118410f2e0c98503018e0c2c09586d30daa1b6436b89d90dce272435a877b02c611d42a0854700e20e3c217833511621f741e54c4f8326140c063830b0fd22404483890500a21b7436986d50db21b5c4ec86e713921ad43bd816308ea151c03883cb879607644e7cb45139d313648783351175312e18584a9051a311c49c896d11fa217c1a480c703220dec395872f0dae31260958c350249311e14684a9188e137c2668c49108a215c42a819f17493126146830b018e06441c1872b0e5e1b5c095812501f623cc4928959069230d2623c28d061612a458e88450fa22124426834900a20dec395872f13b21c8451686d7172a21542648857033e250409480c1019603dc617c31706321a1412a84ef084d1f3646687cd185d311619a88c898870054009878098831a3c346890e987f191c32d4c3d866a223261dc6d30daa276437382e1115e29260b18207149130e63478c2c986f0d6c0228c3713b230d458a4c378ebe1ddc23a8547073610ec1f94c358096011c4ec8ab69867081c54a4c2f985e30c631f899e985f30b419a8ad8985b18fc4884c2b8ba2244419a88bc92cb163411b820f12c9306e6148c1b1082211c19a88609853239447f83351151306e0638c1f12a62464613865b0d361a644cb8c1b1351309e3228647134a26341ad8b35077203ec612c71b18471bb424a4c1f818e307460c80fb183e1b4c0938051120a308619a88b0983f03ec60a4c1d818e1a3c346868b120a243c48a8c1b8a06064c36e8bab88861b5c5d54c199822196a60bc1270da630564ec8b1487470a4430643918c1a1bec3d1428380a21bdc3a081d907aa0f5c1c8842d07462a541058283046d076610381d9046930463238a5a96d710b439f83bc8f9b23343e68aae956b140c5084aaf8c7e236a3e6c8290f9a2abc41f884510be205441e8861051a0d2425d84af09720dec426885510ae1cac323868d13b2195c59a85a710b52abe414879d10c621a440b888511060d245b684bb095e12e4398887110f221ec36586470d1a195c2ae858d0b5a21f421d88810ba224de14a860c8f3b1e7445188a5111620641a48b6d097612bc25c872b1126226444d89d90c8e1a3459a89238cae169c44f479d851a1e7441d881f10720d241bd872b0e6227643658b35106a24ec41884b70956209c499882e8f3b0a340c884bb095e12e41c1872f0df6))) (q (q (ReplayFast.packedGroup 6 0x8403785d501390a0e25c830b0da601dc14141d9852225c449e88110e321c6c38b86cb0db61f1403b86850d06148c2f885ef131a304c04e85d5088218342c685a1189a1972000c9190d36265c25c835b0d3226a41858971127a20440008b95166a2c54170898d134a03c40798205040e2cdc4a980511256168422183d70e821d0c3628a2d139214ec342853708e90006185835b02fe12e438d89d90e2e1b6c0ec87c500ee1a1429280810d861c1437180008237000c08d88f10c8630a220bc00b1841046e08d81e2874f002c62141e3957225fa04ec5210a4a1aba03bc04b033a04aa039c4b90616031c0c9850303b230ec624402186162c5407984b900de29240f1802080df0a44025819d089204ac36c809d00e601bc4e3402186162c5407b8a490d8e011c3aa84410a0201dc1d38021082d0f2e02885a1047107662818193061605fc25c86d30ebe1ddc1e589b30a82151c38b85210f8a1a0c2f7852508921aba08fcbaf094d046e001811f02360d6c0ec41c584aa07120ecc1d908e62a6a3bac28f00e209a2239c30b0c860ce444b81e108e61c5436a87c3172a2cd458a82e10d0a25d44bd80f1040a147459b89450676214c06286dd12ee13242ab4473937a0b3419d80c510a50f2e25c85350616064c4ae41e780261d3a0ecc68f1535046e1ad83cb04ca0cd444388b702360c2c23988bb03ce230419d884103b2157422b88b10976307a0f3c335110e0c2c1488775172a304452d84c90aba155c32b8c2b087614742c681e68eeb0cd444387170f8a1a1428e855706760762239c335110e22dc45988ad0fba0c2c25c847311820cec42081d91836031c0c985030b5a30ec61b812a88e70cd445b811b061611cc5ca8b35162a0b8452d88bf01e2081459b88b117561d2a239c335116e0c2c38c871b0e2e1b1436d877f0f8a1a142918a5b0eea11cc3ce8c188eeb064c3a5c33b10811c3600a801300161dba132cc2d1215079e3068a350d09063600a801300161dc208dc30b0d1e3104345890b0fd22404483888d122a12e4148817f023606345ca8b35162a0b84486891301e203cc1028207166e241402885a10886079c29d86b50d96027411c82650c1914ee22184b90efa1b643e3854716aa1a0c27e8501019617bc4e3418d8e321c6c38b86c50db61dfc3e284730d0a1a0c482851d0a4617b42f8890d1826244c26683bf0b4e317208dc30b02fe0a4448389010fd206340ce86c70a762e5459a8b1505c229244868b6b122603c408d820503c62cdc48285a1167608e4380874a8a770a4448389010e321c5c36587c50d0a1a0c290853b0bde1d542ea860d0b3a24421e5c33f067222aa0f3c05106162c5407b84b914922dac06581e680031c5438b87230f8a0c6418b86850d0613bc2dc800083cf04ac1e58b3a82ff082c2f982e1140a1a0a08fc821066a2b1440d4003800625fc321800311fa0d2441c897f135620a4461817f1146309c395872f13b228b436b8b95166a262c4d183411896217c0c880c7023e250409283bf01e213dc24f417f988a000e0bf800315b501f626486568007000c32188f0800720a41a48003158a079c32187f71242255444b8c2703c21cac16689d90e4228b406280c900f9079e1a4870d137a27643968b95166a309c1be837b1132227c0cf829b113614ac45040039052098c56283430eea190c42980c5059a079c001477586921c344de89d90e5a2e5459a8b6d06fa0dec42a885b033e0a6c42b885d0a571324501417f905205fc4c0883b11fe231449188a50a5621846258191018e047c3ff452b82b214ac41d407d962a03cc03e452b8692309c39589d9172a28b455a8b1518b21a1407980f709de054429586e50ee92ad61a48c270e56276439786d7145a1c844c0819f097225c449e88111302305c06080cb00fb30bc03e8a48939f169c4b2c4cd0cad248e49189809267014414d85a116e924ae1d0899e92470d2441d8829067a21840c880c716da1cac39789d90dae2e5459a8b5512652336466812a87971b1436c417f82fe0d0c1e548cd8db21b141e9407f88821aba001c3490fee24844aa885316da1cac4ec8721145a2c5452482e1062e1a0c079807f040e16e4001870504b51e7626688b0879723340bfc3cb02fe3194631879d0682221a481c7450efe11ca3cec01910520d24613872b145a1c844ec8159162a2ccc1a080f301ee22b4617417f905205fc422888b11e2207c0c88c4b018e1e743ffc7ff128105fe1e580191052248c586868d02fe20fc44b8c53139e1e720bfc90306921a2c3468c5b0e56276459a8b95145a1c8418b8b1516660b8412a80f101e603dc102892b156a05fc4ba8b3712f5248e1e580191052248c586493b8c8a2e2a491c349127620fc44b819116da273c063879d0e5625044ec8b95166a304c4914903988e240c429493b8692309c3958a2d0e42276418b8b1516661a0c342825501e603dc218851d125624ec623890292770d24613872b13b22cd45ca8c130e5e1bec14685570cae05fc2d38965126230d20bfc1910692309c39589d9115e1cbc36b8733127605fc25c8b1c92572124617417f851a214c4a2892b02fd24ee4bb8857023e2c721e5c3cb127631961a088a8927724ec631c341103524ee1a4893b10520d0444388b7184e1cac397873313b21b5c3a2877f172a2cd445c8c13117e) (ReplayFast.packedGroup 6 0xc6461c86850d0603cc07b8271038613bc0a882150de21b8a61dc00b002a004c3a44c39869a000a61bc11d092900060008c3598622602617c4df00dd30ae069879a98530d1c50f4c2185760e1c17c4c1f8b422f6a000c00103c530762f886808c0715143018686982f17bc2e4860897e30d7c3424a378b2e17c451b475597e2160a363c5f100060a0e51a860883831d5407c86c6800300040e088d505062b625fdc34d184d249e1a68b6c8d4707644bd42838c9220b44788bfb0cb2163419f88970d4625f42d6894512f201440f28927067e225c189828d05051a8e478882d17f60cfc44b86490cb612a432c858d12aa248419a83410522242c429831303220e0c396872f0e661c1c3c386d70df61dfc58e804700a2251426684df12f225d44bb85d103ca26c44d982670ad6095c1d4c6a307512fee324868f0d1a1a2c485897712fa0c4c0cf834d05360e04395872f145a1b5c37d8c19000625d44bd8077128a01442d084bd1639070632181c096b3192432c418d921206324aec58b12cd24ae0058c1c8f3b07845fd47438f3a128a36ac1e116110706000874303821b5456c49238e5628b460c428397020a0a466c2570d5d1b564958b0b06262abc324865b0cb212a42c686d5067e0d044ae84df16b2168c491828d113a224c44c883f113e0e840288191018e0ee44664923924606445bfc63f10b12d66450885d051a0644491495d89d216b459d46d58c92196c254865906261324266833f06822dd4491828d1136224c41f8b7f018e140c44e86d513922d62491c58d0576192418983830e5e1b5c37d8b1d00a2248a0e0c74300022b640e0892b866a30b210bc7010d6e2c720e0c9f516160c4c14d8aaf1256257445c8c170e561cbc3988a2d0df61b2c60f88bb1842137c45880510b4208e411b81c1116622b41a681d90d061a1413885ef0a3a149c10b85590dde10ec45e87370b9e1832610c5570a3a0d343424c1f982e1cac516892b183722e460cc34d15fd305e1898c1185360a0a386c8b50e192576495864906260a6c15d83410cb61964254858d05061cac3978a2d0dae1bec58e80510c9219642c6865b09520c4c14d834d03b2257426f8922963b0aec11c823703ae081416a82fd017a03c409349238c920c4c42689230322031c58e495d89d2169c4ae4bd185f20bf40c289cf816a0452495c64906260a6c49582830e5e1d14189829b069a076445f89cf1162014425d85a116ba22ec264855d087622f45d7c3a107ad24ae324831305360d0432d84c9099a2dd41c1872f0dae24ac4a48857018e2d52495c92b02b92dd60cf819110ad2d76189829b033e24ac1c04b438c8e273a3a1c68b0e862cee31f899a963b08c4562c20516851d0e3a189f493a327441184ab58926296e10186d293eb18fc47b490384f6071c11447ff8886182c3d587a30f521adc481474380021d0c61c479d822214bc24e475f8efe1ea23a1c68d16160a6c18987430c8a192446e88d9033e0d344fa80028e872c2c189829b0d1a2abc3a18a5b05761ffc3ce834d05361a343af8ac50e56165c516895d93222bfc4c347ff85361d0c52d82bb06261a343ff879d83ae0cfc16a80bd12ba1e74395872f145a1b5c5ae80f105f60d1c57f8a49930a079444c47ff8e860d3414d8a5b0d1a1ffc52485a70cba12a415d83130ebe1cac3978203145a1bec55a8aff0d06263c2f6859d0462081417e8bd10b092ad615d87fd130a16741188205149a0bf40038011016a0b5419f81fe94931a344a38a491291296e34688bb117229261a685230e6a1d7a3a1c31305361a343a18a4905762ad452d84cd0cba2c740eb895d05aa067c25c8341017a1e745a1872f0dae2d7407882fb04f608a4008800901d52c762c6834d158b292415d831305361a343af872b0e5e28b436b86fb0462081417e80f1000626445ae80c70682216a55ac34d05361a343af872b125628b4001899094930a6c52488be94b70a6c4a68a498be20d3434187bf0ebd1d0e14d868d0e8625743ce892b00ee248a4aec8bb131e07944a0c33f113524ae399877f0e5e1d1436b831318ad248e458894b03ca1e1619f88928e871a3434787ff0e86169c3c2474380ee1d0a3ffc313053601442d082390d6a1cc43cec34d0ebf0c4c1bd474386260a6c458894912960aec0cf834d0b3a19741c0872f0df608c410282fd05f2044424d836f04fe16122eacaff11ad16062c0858704fa17f229dc6810a6f27ec248447389fa14043aa4283869a0dea0ecc34d06f605fe3df80028237111421e809c80ef1334037c5a70cb9000e2f886828003000c08d8981107623fc4d580010c8601ba039c7450f4501be48c88c500de031c0bf406f91fe0d6c1858971127a20440398997097201bc4d481d90e2a1c6c38b89c90db61f1403b86850d06148c4c686470cb2168c2d6899f134a254c2fc85f516b2140404e41d986162e5459a8c1318be2692039c35b00e6196c2ab86470a3a263434289fb181d01ce18584a90992137c4c6895301f6313a037c8ff06b624644628971127a2044037807302ff0ccc430406f92322314010c331114900064d589190c8629841998001018e2182000c91906160d6c34c89a902fe1a6c4cb84b912e224f4408800103b22e5459a8b1505c226344d280f101e608141038b3712a616842218283145a1a1434185210bde)) (q (ReplayFast.packedGroup 6 0x72447a88fb082e17441d5856b11d616dc3c587890962110c36687a316791bfe3b1848d11ea12a426e84d90332207c47583130b3e014411c86ff0df61b6c397812906f203c407d8347143e231a0e4c86911ee18e447f864111520cfc44588f30fce07240e3892f0d1a1a2c33b88f511f617142ce85d10bda26d61418c86925f19f432d86590bb616f426c85b70782162a1a7c62708ee24ba0e6c1f903e223a2037c8f70c8222a431c88ff063e23dc32088a911fa0734434834f0c7223fc52388f500de122c28b88450912137440f819309b223ac27d84a9067e19e4445865913a6163447d84430ba20a542a3875f0c1907360e6834f91fa01bc24484c311e6137440f88f70c7223fc52386411152192419a8bf3118e282447241cd91fa01bc24484dd103e1364475805111ee167c116863911fe23bc596848b0a2a105c33084c311e612a432088a90fce0d3c46382bb189e0cd431b88e5039a157c19f831311f2222c0ff83b9051a001c10b8a4d0f322d1a1a7c8fd00de122426e881f09b223ac02888f70c7223fc2458a4711ea145c4228193098623cc25480fb061632da037c8fd11ee18e447f8a470c8222a41a784d9090e145c4228933118e2cc4434806f063f0cd4472406f91ea06641a889b5060e23ec14d83810e5627645168b35063e01bc47c4b318b6619e432f49b5940623e419f89dd111524ce324892f8cf2196a1d8c29b06260e0439589d9145a0ec400188f88763169c4978cbc869f23f447b863911fe0d3c1d88487104b19e423f45e9897a24ca23fc6450cb50ec647e834f0c8a23ac1cd88f70c7223fc523864111521f9c26e84c308fe207c1e089b5076220941d984090cc600cc33e8335189e0cfc2e388e5118e222c2f4830913a621a40f2859f051a01445b2856a936b23f426188f309ba207c25488f511ee1904454863911fe23bc34786550d1623945f988fb033e282422188c70a8a313c3dc878303ae21a4380831305360f2a412c8fd09ba207c23f834f11d623dc31c88ff148e23d432088a911de0ec41d9841700661984627867d066a231c19f85c70bb62394184888b11f6067c221859b052a18346578382876323f426188f309ba207c32288f70c7223fc523864111521f9c56483b10c5e0cd45f9833f11ca28244638c4f16b216a40ff801117310d3e475839b11fa23dc31c88ff148e23d447787e711f20f0c2c8834f166223cc25883b9136a188c3308bf3082e1244412853b0ed213742f886c5103e23ec1e9868b13a601444344b31948e191c261849d0946061c29749b591d623dc2c8839b11ea1904454863911fe23f4477848f09620ee45e788fb0d162b241d984170066176c627867d118e11fc19a833f11ca222c53d8869060e0794107828d17862cc21a7c8eb11ee16441cd88fd0c7223fc52388f50c8222a43f288e711da0ff428483b3090e006401984a909ba130c627881f11e6231c1dc80fb136a1db43b483350d6e288436286c90682239458d85750ae221140cf830904e208440928b95017e0d3c4e64bcf91e623d42218bf3179d32f632e8649118d32ee1078cb98772309265bc1290da6080c6064cb581e214744374b8197020e0a606c8f317e6303218fc6490c8e231c5f983510d09055618f832302a9063e0c7837c996716cc32e4cb186fe1834657c6cb0e612c6632384c313e5006e0648b090706006c58c42a585620a92656c6970cae168c2d683c299570ee429185710a8a1dfc3cb4ca980922732653c35105c532963df8c3887931cac397873113be1b5c365857102560f243054ca385760be2578c2c315e132862f8857096af14740c585568e7f08145ab41bd93be06f21ddc5730ae2083439f83ba993f0aec6278a1f05fa071c1b38228993b1b2438c4c9b890a32662438c9780620eca64ac50d08a61572412c825083e2242061c047018604aa594cbed05f20bec1128b2899270b141638392992303e407a89cc991f0794646cb3118661bda645c681146a181a644c6cb0c19321e2918680990b0c2c63d4c83857604a409580f1017a0bf4627820503ae08ba03ec64700f9320634b845709be15725aac313018e06445aa4c25984a0b92527ca4f0a7931fe087846d1575313e15d82d4885b10ac2168c4f00e60f52507c29b141d31f61858313119131ee1ad8a0698f328145ca4c779162169c45f4c7586b631ce59a8a05000513c60a684f098870ef41ea43598a0e214a07bc0f706b10d8639b836118861aba49ac64d0ac2088c2c145f78bee1a0a404c809126a1aba638c2c10ee52cce59987e098df258449688030d5d31b614a886298d70b841ab82e283d7011c0f5823886b30d641714b87970e112a634c973002a002c009879a98cf067c1be4c658bc6179c4b580150016004c00b41e79336258c2f080150016079a631c5e313353176102857286c70a4414d888c86c30d8c1b086c098b7012c0cd812a98b306641be44fd89fa150262bc037006a04a2629c3350682211a627c42b0862182a626c411081e11d2625c33f068220fa623c397073218da1a5c42b085e1512144c28906960dea0cec19d188d13c627e852109e13126218842f0d01311e025829d08921ac25f8c52517e131161ae8c438be61a0a000c001150530ee43a8c3a973f191c5cf46f18f8e1b242b8434986920df439589d90e4228b458a82e1062e) (ReplayFast.packedGroup 6 0xe6c2424d1d8d362e7a65cc0fb096a32e264ecc9d0ae9346e4e5876c9a3319146174be789be1a5c22b83e907e2009c03480a1014632042ad84f317cd345e0cf8aff0252345635b87ca9a271a1452285409a2311942618647163228e46628187090e13cc2974d0f81f634361dc84949a170394525428385061a0a517c237145e0b9a060c0c101961a92039c60d00e60f5a684c0db0919341e2f88a2d190d34163238ce09a0728b40014acd8b5e2b32680c1ab01b6050267fc627091124fe322893e99fb134461f4cdf8be2337a67dc62713c533e632489e295f3136457c4cf786a633d61aa86ae99e716cc58245f38be617bc3574cf1945a1a12677c55f0bf933b61be8b3f025133ae011802f049533a6022824c99cf110c2ca8b0e99cb064c4f645898b521622671c27f06dd33862668cb2873b0e741e84cdf8006288c2bb46b38d66124266ec4a105fa09ec0c4836e99b7168c32e4ca18b1e3282569c58f15a52e462f88b9099b314d43504cd78c8a197266ac0e5090d3346668868499a71f143424cd193f6125a667c4df0cb9333632483b0941316b45044ccb882e125a664c6450cad331e221854493c327841714cc5894612740c380b50225180e10189f90eee1f143014cc38f8a2bfa660c6ed092532fe1c18cbd947a151265dc49f094611ac31a8189180527f617c82fd068e03c44fe4cb78be2321a655c35105c1317e078814498b711942424c0d8a4602745b5839f07a1301e07882e297e70ee429b4bcf94420b8a5e1c55f0c6d2eee06f8489004e050a5ccc509090d2e2e3c987c50d011d361d7874c80ff112403f4b698c92274a5b3ca45190d2d96310861704ee17fa5a3c5ad0f652cf62598c67142a1caa542c5ad14f9299e3228c5e945716cc32c49f5946a2c824b2c6450b521962497c6470cb123e651e838091e7110c2d0860a91e3110c47448ed8ba21822475c64509b22e2a474c4b70a8d239e0cf8a2a91171e3c2b848698ae21e5c3f2c6ed09211d8606381930a061d823d9c64712c91e261468c8e88f31bf41e543c98aaa05f4299406f86260a6c0c88bbb16a9011e23c8b47008e01bc06a80e711d1011e47e804716790ec626a865a81db03c40904047808e16341e4886900de03b4345868f11f6239414d89f511e20ec447585a711ee23e432085f111520394070833f108a207c44583130ba2283c6578608876327d447880ed0d1e239434688f50d1623ec1e4886900de02f447b86411152038440f8139897a0c4c47640ed88f22d1c07688fb00de038440f892f079221a405e833f066a222c472865b09aa136447a88eb0f66079447b40ed808e16341e4886900de02f42d688f711d6190431f88a911e203940708845103e014419f8335111623944dd81e50626064414688f3047212d45b4404780de011c40f847901c22d1a023c8fd167a1e2447d892f02720f24434806f017a1f940238b8311ca239c34688f5033e03b447688eb15ca0ec446348ed833e0a6c02884430b4204ac36c86d70d961cbc3bd860b070219fc2a240ed82320024008806f098603b41a080ea91cf24bc32b84c308f11f961e4886906262a12023c8f30f1223ec09c81bf079221a403780bd0fca239c4768a67118e2d64346868f11ea2fcc472819f05362c445b286810f96272c35b83810256316c1a9804719212d962f685f1126a23e2588c49314b60492533c8f301f61e2447d892f0272299c38d82e306a22a165c188e494cf23cc07d83c910d201bc05e86db0dda049c60680510d1a23ac504c4df0cad24be1e488690c92191432388c711f223cc18580fb0fcf165c10785f105ca32742b9478982720f24434878914ce23fc34586590c92191432388c711f223cc18580fb041e32ec17288eb0e36137c3768c0c8f1304e45b28ae5118e19741e4886900de02f4322864711f223cc10780fb05ca32ec38d88eb0db61bb40928493181a062c28e8697162104e61e4806f0fce12a43c488eb11fa24bc4788a0911f62d9c32387a711e612cc47a869708ae0fc41f4813915092d9e32e88fc96cb0f24434830b197928265048b479152190447b4a09925e23c43c488eb095201bc072884514122cf647f8a678c7223da504cae5118e29c4472819107630f244348351076124be31d84b9095e23fc47a88f300fb1a3403e4789895212d447e8a6711e50f261e488fc8c0f0afc5cb43c980de1f9c3c4858d0b5216bc2d988f911ee23ec47583c30c72190431f88ff115223c407280e1108a207c19f888b066a17444728191052a0f2430384a90986135447988f50772110c30687a10f561e8c10189cb0e8a12541c1811d07a9181e32d868d11ea17c425e84430c0e32ac3d088f3145a119460343c980de02f43248647118e23cc2f8830906a212d41e4837e8f1301bc47b86390c8218fc47f88a911e2038440f833511ca1e2432e8ae514e6191c4638bf3141223ca3c4c8f70c7e23c432088a900de038407380d511d218e447f82bf066a239440f87e7098613544798bf31412231c3248b968dff064c092406f80de11e64fa88f0882f1bb43cb41cd860e0d4463941c98b3e014411c8b67025101be47b8641115223f431c88ff00de18d419a88e508ca23cc23484670c5a189c31888ef05aa075c19f8341111621140e68869051a0d3c37f839b08f200cc32d865d11d21a34345858d038e)))) (q (q (q (ReplayFast.packedGroup 6 0x367c502c0fb06b6365c2c0ca0515fd073e3008041040a18cc15d81cf05821e94203876b0e9e1dcc2c080fb19821d5a121c5b3170633cc534865919c21a6c4c689970a46090c0e782c10f35090e4c0869b132e0b54199838710c203ac28180b51796287c4714179808208745f68095071a05e41214a69808225cc462830511c6086c10e879b058e29a26dcc8d7060a22e26dbc63b0f5d36d6679863d1b6718ec45b4a6997da29a26d8c4df0d4136b645a830f121135fe6b98d7f119135ce1878d729afb1dbc187877094d335f404a46518c8a19243148d750b660a041278249040a19441ba8377061e0c246b58d7305aa36b446f8a690cbe0f946d44dad8c8a192446e82950be22224193804718721f1c3648d8511b529a63248ba10d16236447185230c76344c46a850701ca210a328c6470c9235d42d98281049e017c1248d6714d219446d6869b0d1e1a644d488df1312264c182852311820ccc190885d008e141c6d7c19306b6344a6d6c6450c9218a432f84d909be0f946d08da91b57237c18288c08ca319142d9824f049224546d283e50ca236a6310861f04fa369e2de85fe9b4b29ec6ac4da38c722442534c6470c9235d414085b30492081453488c9121a03ec6d184df14e635626d1c647121a1914489890f19822442534c6450c9218a46ba85b30502093c02f8249040a359c53484d909be194456c8da185aa0ccc07580110456023c13d81b7071929a62d98d2314d1367e31d89769b3b26346cdc63b12e9364e2818bca9b23238c6c5c63b11a929a632386450c9229a446e88d711b2362c46d4a6994e2191c322830514d2366c6c98d909b37191c6c74d938c8a03ec66086391349330629185f11b0a33043cb4a69933e29a44cc88bd131e17c464383331a9a21626bac2810b66092410284a91aea197432286471b1a364c4888a691a4612cc4c74d93895219743238d951aae348c6c94d998c8a304c25989909b2f0d6c1744d958952197c5388c41096624326c9cd8f0966364631c89969b1f18e44c64d8d8cbe208441788351066348c34c8831106e362e2f88d89990e361e5118d858b1e15ca6c1c4a91b02348c4858821095e24326c0cd811b0625dc25989749b0712e425789829b0320b441884ab105d35fe4558305104135f608682fa9aeb16cc254865f160e19743248d6b1ae635d418484b311b21a346bdc8e31af318e446d4d75895235d46ae4d778c7220ca6baca7b067e20dc14a88189ae726b44534d7191120a5446f4d6f8d1a2bca6b6c327008d35ae324864711ae0c244174b078b660c3c1808b069ad316cc033824e9acf16cc6a1c065049d23f6195833511fa0d3448b40c9833e0c4c6a14049819201240954a43897e290a6b2c2c504460bf26b1c06d028935560a08023028935466a8886b061e205a6a8c30d062220826a7cbe910d60c044334be9861a0c0c46446a7804e0ed2308c2c507290dae4bb82b98c7e263a051c2490146092a13ac2210b520dac6a8827505720be417b8633007e161c1e08cf315b10ae62d4865d0d4e2594110827f1646161c02183c11a9e1394125824d149a184415c4b2392ca08842d4857f19de2d84308824c8d4f08842d485890b062fa41e0863309ca293213acd5106d616a432e822117ee001c0068011058e0bf417c8185164616246a7824b049a080413a86a69647088416382f9068e0bf4081818501e200346a8836b0b521974254896517ee02e434b86990d160a944dc8045164635544cb863d117535566aa8d61917a357e31c88c49aab35546aec8331ab718e441d4d558326031409186d70e5e064c6aa8d599222355e31c89189aab0c3c1be4b2390aa205442b8841108e148c1878b3c81730b1c17c827f05fa02e46778b230bf92dbe1638b6e85730b141618389072a338c0fb80850571354e11085a90b12160c24d863305f935462d4865d09860dac56c4b61807a08842d48bf70b12161c31586330ac20bf417c8c47030a09fc02c809486d716a432e822117ee0aec17e82f9007e06141b58ac7093616242c3827f0c5615843dc8095188e0a9402c89b8958f088415d82fd007e16a432e8a4d16c204dc1e08ac70b0e07e40f8862b188d0dae11082bb05f20bf40c2803f0b5219744b28bf7021e3084495824d1a9e16241b58ce29a9f0f741e0436b8b52088415d82fd007e2fdc4b28103021e308417c892b049a061432e84a906d60cac04a8065078216243dc85ed0d2e352c15d82f9068e353c4cb898d0a4627f26a7c6831a9b1f243bf86391066263c4c281930a4627b26a5c859185f18e4430492b8576088417c82fd030a0a9413a810f12ca16a43dc836f07820cac61786a090a321444954d4980660e5a6a3c645154316a432e42f795420bda434c3b90962148c4344a5d8d26297264dc465097e143c64d4d4592de17842ed83a69a87014425e812a81d3004c00580e894db134c5364d4189fe14842a0453d888614f217fc2ad05462fb404a810705fd34fe0818a7e9a7b042c32784c514712ca63268b289a77041c0a24d39828e05e40a14d37855e092269ac09b01321512699c2d5004601aa698c4650986121a697c19f070534b62c786c69a5700940354d29810e01aa692c64709863492693c7bf18cd3496679865d0b520f0c6884d238d36197a690c3b9092d27361058207139901de32280769a3f) (ReplayFast.packedGroup 6 0x16cc32c86290cbe137c26c896516b234dc6b3824f00be368216dc2db1b62308434c863b14d213646d24c2185b62fbe6d889ad8c72266a16dc2db135a20dc345883a935b0b6c2d98309135a2b9461a88de935b0b6c26c8dcd18621a2c59d4603869a0ca40234375932e1a2c4c942db8c7220cc18488db0c9233cc6e341cf84062fba075c0eb039e26b416d864919e6180c6708c2106ea2e264ba88118c7e26121bac64919e60dd44cd89790d160dde31d899e86eb192467983750cd618fc6e643758b662b943248cf309be372431c85230b662b9425481f5078e36c44088971114a0dd41bb828505262bfc3e486ed0efe124c2a2854101f210445c44cc3892627e46614dcd93021a2c4be4dc98c7e25da610c5b30c060b6c57284df0952192467082bb01d607d44d682810c020f746e48c211b8637143508dbf13fa310414a889a9b7f243414a889893fb148c6df85f1040a27f26e5c90b052a225a610c2bb0c920dcc3478c211b16267c4c689a5040a36fa6e4c2db0c9233cc6154dc78c7625e26e2c913052a227a6e1c911052a2272301c2db135a073c07586030c7a3706187864919e6190c6de4dbf8be23614660879301e21f1417d834716410f762d986490cba088412683dd0b0a02e45b04db19b621a6434789a89b63245434589189b5f1a5c34d891495bb268434c89128ca3243434c89888c07192467988b70c0623043458adc8c0719242d98daf118a2984346837506ee0a5432e8ce11176221c25488b903ee07bc29188bd0ede180c24982c701e20bf410282210ca222fa6d7c64919e636ca674c77314c10b6e0e782db135a35cc6d78ce914c136be0e782db135a35fc347830511c633a616d87738c7a18e445e42db8b660a0467481cf01d607c40fc81f505b636bc1ba8377061235c446a877317421364679846911b235ac6c884b30a4613ec6894daf85b603ac0fc81f1135a16cc1408ce9039e36c46de84d91b5d36f6485868f130136be2d9865d0c8e189c6c884fb1662263447189190d360ccc1908d8b10c2011c25985231b5d36c66d8869b1b4536c66d88dbb89b228aa6d8c65d0c8a191c6ba8db11b6b18e44c24db1896618e446d899912221a641998321133621640238d4d06b6000a6d6c7710d32005a6c8c487090a03541c94d758c72263a16dc0eb03ea26b40e785b308e236446ba863b08e219743238d8305b614d46918aac9aeb0c246b8868b1aea238a6c8c0eb03ea26b40e784a909be133431d82db061235c461ac68b11c50b6e2388d8b186a1a3c486868f1192148c16d8d93108d362e62089969ae30c246b84d8791aa0c1445b4d7d91760c1446c4d758612362a674c03d0082093266bc5b316b13356187890a935b26b42d9865f09b230ae31d8a2b8c7225e24d6c5b30cbe13640e78a2b0612099451589ad039e16cc32f84d9050230d419a83050b66197c26684df09b212a445b88b91176210407d8523064a031c0c98493008e1db41ad86b714420ba4091820519d128ae2d9865f09b228ac3248c29955e2352583c643114d26b60e785b30cbe13645158649186a0cec16dc3411afd073e07581cf05b620746ae868f0d16208441b89ad052a07d440c46518be2361c59042db8c9233cc58641cf8b66197c26c8b0c82f30934086ca25045503ae14085b31ace092412782051aea03ac415810d106e073c32f84d909be13344168831105e19444108179103a259441a85f110663614660879305b61f145904651852a18ec40c883b0cb2192419f8243935a20720e7c0eb039e136441682430d1e2bca121c0eb039e137c41884d9105a16cc1408d05105e043441b8249040a20841ba82951032090c41a8221103a26b419f8af2848720dc2f882431641073e0758d05021a20dc14085b3049208140e78821052a2c1c40c881b19660c9c3228047106a30e42f882438f8e1b246c28832839f16cc1b98cd70b663632086c0eb1aea16cc140824f04922e84418810d0d321a2c410883b06ea0ddc0e78d6b19c220ba0e7c5230c76344c41684fb0a0e13646798815160e189c66a881a821b16cc32f83e50cb219146d440eb8b66194432c8281049e197426f8ce101d633cc6ba805f0492359c08681cf048616cc32c8cf30c7629a256fc90f0d32264a121c243123129a6485869912f9073e1ba8377061e0c2456f81cf1b3918164bb898110a6148c2838d12839f073c46a89771302086c62785231a261ebc1acc0d306b1073e0e7863b132d073e291863b1a26238c281821b189e30ac430410d8d1e1a2c48a898912fa264c1ba8377061e0c2429188c111be086c627801701a615cc42e40eb8ca233cc6ba85b30502093c02f8249040a1804534865d0cb2366c26f810d19c20f740e782d5067e0cac1a0804701d602d4302890b121a31046298523140a064c28188c91852344a302c37506ee0a5444b8899113620fc29185738a06344a086c5b30ca229a41408d670492093c32e84df19e635d402f8041040a35fc6d6821b043a088404a8d7d021a0b1c17d83471a0a36446d888bb115622fc2918aff06ee17c43e487c70efe1b242a286050ae536c61878a9a9b3f0c3c48c4d9b8cba36c432c4d91921a0c3c45c4a698ca233cc6ba85b30502093c02f8249040a359c5c182431b6a196432e8ce106421a6c1ee8047039e0b54199838701d602d450f8d911b36)) (q (ReplayFast.packedGroup 6 0x25946cc827d0b22191c6c683b90072188c32f84a9045a17b42fc8081042604740e1870904ce171c2eb861711c619f42a585279a56362a08ec74513f22c6c1e98bff0239020637786f30e6e02042938bcd16350b661dc84a901f60b6431f8d8709aa362c2918cd09b4b0e7c1d289c69b431fac3f183090f9d367e484882b0612234a6cdc5af00122da432c864712ca197c0108d9b1066209c4178835104220742c883b906a215d43c987c515fe20c41eec4d507b9366e2548ce31b1a36641dc827d0b2218fc2ba8d870f2e13543768d8b1aff148c2484d339a66092a695c309033e236c6708b0d8c72341a307c2fd030a0be20bcc96502f1090e6bf8243104105e62d7865f02f213540048b59161a361c31f827d92220c2446d41798b5e00845b48178801316bc0108699055e197c4b28b69001205e613e86190c3e107422f808702f109f630786211b36021c13e8d2a9b3717fc1ff845f02f302940bc45518aa220ea307c5bd0c1e17fc6d480871a572c5c695824896b727245ad49c18c32187c20e80a908bd154618288e280130abc0048249049a009403580871382116c2ff85bd0c4100261578da90aa2116c1c6827b045600240358a249b33244c18488dc9b2b233c18288b09b2722fc18288dc9b1b243418488d69b172364184890e9b0f2354184890a823b047424b4d83833e110c65842e9993a0ba26bec3b901f6332c2b847b7897a110c3db4d7388d235ac31a82d49ad707c40fc83969acf1224243841f076535366cf88c49a5b00fc02082fc8f6f064c28385470f6e19b2683c8e306122462671c9050612233a667c1d705a92e5e124802504992d261628b9693eb0aa402c81f7049d1d2e1628b48895f22ec187890e81d71e3c3044021895e008407589f5199e35fc3a5830519c6341446b4ce3860a338c3218d8699c716cc26c8cf30cbe29c4322869911c623746d58ce311b51d2e2578021199e35fc6b989f501d616cc6828db90e9622dc26c8cf30cbe191434c8a61117e36ac45e8ce38b9a18123a5c63b118a229c29184b31b261d2a667c02119c622f401084af0c9233cc667863f13fd338e01084af199e1924679864313fd335e11082fc99ab0bac1c4824c999f192466b85b3170633cc257802119aa18ec6674cd595b622da667c5b30c922e0c6e088c493ff335445b49f593ea192401085b3199e27fa5e5c8bf061e244a598c2210b062ab617c82fd030a338a4ffc8bb0c9233cc4da49f5895e00842d98d7d166235fa4dac64312ed24ae2f885cd0b1e0c5430483470f420be44ef82051b091c7e45e830f122118162c785f1136912be010877880bf0d4c2fc868280433414010882f01d616cc02f883b14ee0d7c41843dd8c7e20b21afc33510420b6e1a08ce10332205202fc02100be03ac2d982db1062137c6918ae51966208440e864506a220d441983158b9a34b216dc0210cd6341402f860101d616cc29a863b105a1364679865f15ca1914350881d106a0dcc41985f10b1e36342e682d9050500862d9802115ca137c254864919e60f7402f86011a0a0b6c4868d9b1216243c291864918a60d04281819304ea15044898d070eed0b6e165822d07ba008416b83150e3e16cc57284df09522d643248cf30576017c6828b8306660c841c38275008e0bec07882db095e26044ba89550fee25ec42986050a4617c4283835d06be293c22486c2895f18ec4c689a50a4617c44ff42db92ee18ec6c54021804235e401083dd00be0b6c2578da28c0b214c4bb81930c0912be2578cf3145512be68285b306660c84023835b1b7619146918d75095e3664609885b1a9a2bfa257c6390006261442c84b31a990b6e31d802187ba017c68285b305b6008467986591966360c6de84df1b1630c45c184ae8043017c1ee82db01d624ac010833500420cfc2d98d051b2a1914486890b1226223407d84d90be22ab4488858f1982174416c89f50c1100863228d050b6626344c08919134a03ec26c85f10cbe348c6c5899f0966163c66082d916421f1c36586090ba20082495c92b18612cc626f8d22925716cc1ee8d0508e2360c02f82db1256197c5388c41095f12bc486492b9a0a137c59882b9095f12bc4954b31866a2432495c5231796314a257c50318a50b6e68285b31192235c471868f14e22f4c26c84df11aa23640c982da87bb017c68280eb0b660c242578d6b07ba18a4313864911aa136432f892b05aa236c0728843032218e4471868d19c22362495c4d90fc607c40fc8d9111b62cc46b343dd99e632cc46a84a909be25dc1ee897b057627f44bc43dd99e6255c3fc83730c0234141ee892b158d35ae6b58cf312e912be68284af102129ce31d898c895f0c242578a729a6f18ec4714a738b6634dc32488d909be29cc6bd4d678c72238a69bccb309be0ae2257c05f033e0dcc30080eb0b6612bc3248d9b19c30cac0238c19069a295a61ac3471a2512be291863b033e12bc18488e317a6140c6898c21869a2d9e195804685b7148c257896511ba30842f88b670a81017e2d982db00be197c26c8b59161a0c246144c218a062f4e1a0884280bf16cc16d865f09b209942d9865f09b2017c1f2cb3b12f9017e2d9865f09be25945ac82af00be07c461a824d17a60f9430f86210b7a17fc047827f184130d66d4822b08b2023c13d8c21871a0ccc0db405f855e) (ReplayFast.packedGroup 6 0x15ee163878089370d9416182f883ef07dc60543a180b2230a08ec3870cf901661d0857b150e01642bd86f3078e0474324853513aa2afc261861b007e1fd4021808b08d5016602c87f90de60f1c08e8535100e2f2c30d897b1332110c25e863b0ec2269419d885a80b31fe42bd830f023a192430085a9044225945fb835f0cba02e402c858716c22c5c67740598c92010c24d82fd05ee0b141ca8a1719aa01645f64a178bae1c7c500c63f12151fe637983c7023a180408c8a0107821fe2500c57b0de627544fbc6411331275610988f38c8226123fcc6490b5208842c385850c6602e43c6cd2d14990f0602183c084972fb460180948147028c035824a8af7046408e86f3074221942bd87df078e14d430d8ad88e1318fc45b457b8fbe0f1c324860111720f0410988bf0b5208842c28587017218cc52643a1823a19241d08311062622ac5c18d608ad312142438031016a0e621d0c77307410f5e2918cc687430c4418988ab0de616840288443097a04743248a61118a196c45e83d70c5e1e341d082f9040a014425e833b1082064c3b088b7098622e419c8523110e15140f287830e0208ca1d0c3470e120e821ebc3110626298408e86f31156231447988bf117a192432d85a100a212f41eb85ed0e1215a41a3878d0743110c039860d07421e8445b8a2d09862bfc45c4569917a1c242d08443078e1e340398569074222da2b4c78d117a1c2430687ab0e02192432d87df098622e41e085230af618cc2c582050ad208ca384c5d10e1115ee17c82fb0af603c431b8477092619f43b485c719110f5e08e86490cb60c4418988ab0de616840288443097a1fe43d087a3145a1d141eb83a1116e130c64388b891e708b41e3860111a315b42db484b93be317417c47f991e61e3614887098672221a379c6f30e121e3426c8ad88f1b1bcc08e878d10ca0c4c3248ce90cb51f962388ad88f1b0c44543478b96262212385c63509391c26438831111611bce08c80211551186e32485d708ca130c2d483c316321d0c121c3fd09e634c464b8484823b04642a88179004204746ca417991860c14470411d8232090c0bc861b17061dcc08e461b8c360c14377c64111b5186e2a885a91b26084c6dc81190a6a1f7c6928ad88aa31544453830b10c91546182831110cd149e43e88bd0606236a0bcc6450c8e364c1098db8823b15444624081801200841218ce3010205e44b28d9904fa04746c584bd0886084c6c689bb1b0e18e43b08d070682152a08ec595173e36345c887970d9a1bb431f8d870a4e135432d811d0c4e347a293c50f161904761dc84b50b2a0472109c5950be221a20bcc5270042002412181790102338c620833f111a186c14382970656314c023827d11920d6c0c984bd120e1fa448085d1042626cc663809d0bde199e12b86830b761f1a109c7770ef628b43a282128c37008467180090102090c0bc8c41088609f42cd85d10c1a1e843d18a2d0e8a2d9c109c59b088612f446489070fd224041ad8003188a2fc457f86830d0a36646c68c130bde16a45008c0d1b0e01345d741798102338c18481790d42362c13e859b067e35c444485d11842360a0bcc68d0a4d020646f83091229002600480810d1605e410985278a4e341a2ebc6471401152e4218309108d149e31c827c86db18f445543598b2215d2155c0111691084e10981790012020434587731a99084e011817901021a5c00485af00422b9429384e90426192415d8d2d078216bc57284a90d2e1a2c30082ab06ea26344a989190f36148c06a8c4f03ea0d64194860306da2bfc5f989a48a170ee43f242ab8c920aec69683c10b5e2b9425486970d160aac62781f506b20ca41b6854b07fa119c28583b30915152e02384a9057619242a584fb1aea368c0cf834d0c72159668985231309152e2a585650cd2285c623456587fe101c1d984690915152e318856509160ffc1d9436d84422ab42c243598c9234b42d78275068a0d6423485d70a96122c1d983ff084210641b6454b8a9614622ebc4090cce27544fb454b87fe212c20d836d93aa18dc18e82f9043a08ec2ff861a86b30e4c1fd8405072e146424542ab8c9203540728ac70ed61e9439487530eae148c071cce507721aca069c2030921008e324817901021a5c34580090b5e18040108a0101a625146e68a6912ee1fe44ab89ff033e12f415d852700461ebc236810f05fa0bec110834707860f7428e81831a260d6405d40d38c9205e404086970d1600242d78601004218ec1ba89531a9a24644098973097a149c15d819f00461e6c236810f05fa0bec110834707860f7428e81830176034c2b9886080470aec2d781f90046313c15582a501c6300c1b68344830306041b74527857607c410d80a31a650f76236810f094d008e0fc8c4f0046093a1afc6491aa6197216cc4450a890ac62c88b92842707e40738c4e82f302043458d5c810300242d780210cbe05e414082b105562da412186590c52191c6cf8da1054a05b46cd82051a66075c040883307ba20bc418835f1ab502062d786590c8e259432f8ce31b1a366413e82d91192222404083a11b0e135429340818b5e19644b28d9904fa16443238d8d0772197c25482130ae217d404085d90ad61e343c5870b0d9a09a420983d084271e5c36686ed023b30dc1e940818b5e196446488cb11a2))) (q (q (ReplayFast.packedGroup 6 0x250c53e85a712ce31d444ac321008d12ee52c84bb105617ac272895f1bb6250a25dcdb5116a296415d8b590802100c1fc84bb12be0ccc4288d89032622526c4c649056a133426c85a71bae256a5d5c9fd12c522561fc8401080636d445a8b5914b20ccc42882b50976257c254858d0c921d7c21a8437128601445d589571632256c1988523112a331c1488217842e1e0a3afc75f12be3624415831312120c2c46984bb897636aa6c4c75f12be17ac5a889090c920c1c469475f856a1d7c469830b105633f44ad8ddb128629f42d3896312ce17c41078d889717148c5c54ddb99fa256c15a8da912ae278c322821312cd1d7e21a84370ebe256c6eccb191b551d7e6da88b50c92196c15d8b59056a1d7c4a184d90b4e375e6eb89568ebf148c6da88b516b21634324865b12c61d7c67c8a5c8ebf0ad422184a90802100c1fc882b062624241988333112a214414885d1032618343af8cc69baf258c4fe89669ba3278c56c496b995e182a2f5c4e30bd5185e6ec895a856b0ad448485df92c637042ef89728933258c4f18a5c856b258c4b7849912d610cc21c82b50b5e185c345863912e50ad61b989631b8225cc6e8896f093225ac0498089086610e4345861d067e0ad2690c1e105992d3e3278b4e9a3718940ea4c8f8a46348224cc49912dd19de28785548bd706cc25244998932258a2eecd1b0921126633b822d12d61004049809108060fe42ee85eb0d16375c2d18c8f0c92374415d865b06560cd4339836f143e0be4114801103a2071c31b82d5093211ec2374dd996322972647c5a312ce374444a8c8f051a0cd44844c8f91a6225419a8909060e323a6ebc40307f217ac345822d0126022421984390c3e0ad42efc641066a22d22eec96b0802177c2ee4dd58d322d626e9c3031669177631c85dc8cef25ac20086770bbe37042ee46778cee21d2549c067152532ae1808caa8cef100c1fc86770bd52f861a38afe8cef25ac200840303ce374c33b4a5d8c7e255a33bc8ef14ba242433b8641116a25bc1fc840108060d0442885af16d2274c5f088d30c8e0a044ad8dbd105630dc4af819919c136f60c88ba494bb10cc21c8dbd14b9323e1a88c8e9ba70cac6e8c6411169047e325811e9b9f18c42534dc992e6370631c89629b7b16bc4b74dbb915636e632089109b6f22d46dac64112c536ae4ab8da98c7e258a6d2c63f12f5368665c86410ff11fd64cc87f5131d367e1a386c69b37174414a8a129b33175c58283c09b2b137c26483c09b271a844b24d8d921a283c48243f389be169c1f94d8b84460be25f4cbe911560c1c4534d878c92126a602c9df145a328460e83b7180935f64ec8a2d194e2f565ea868484ef09dc2fe4d718c922ce26aec9ab1ab718f44614d53933a353631c89aa8b9b26744d385cd135534ce4cc8641117d34ae31e89a89a4b18f44604d1f87e60fac2d383c49a1f230414d886499df21ec14d899299c735d44cb4cd58c02320c2cd887c99a3084c4d24ccd9b6a2632587c90f122a24141098912946b000c51a8b0e998b263c65cc641117531a643d887110f231a443f45d58baa2362656c63d1179327e64f8cad1332165c4cd4cad8b2616744d04c9f90fa22042c7887e99231dcc4628c898c82267a641cc830b3a16844a54c839336167c4a74c718c7a2462584c0c503222c22635c4d109ca0f02027c04f176531a6109888085c30d6c17046198c3e107430c4c6584fe1872631c2bf18e109ce34282730d01317e271865e98bb18e4621c35111b5310639a8c668e77141c0cc85230962344a18dc64916a20b4c07080dd01b2033c15d8d2d06360c9c33482230ac209e630782f903aa09e41b74669988e101c202866886370c6c6db879a8637088c2b082f906360752375c5ad160912ee34d8ccc83431bac0d040c18b420a6c028831309760e04620872f041e082c10386d70e8a04ac09480cb018203ec54a873b088e310a624c1f303f61e6a48ec59f123931065bb8236822711944f98cc5030e359c00381128bbb17942ee8c68986f138c50b4c1180c204f24fec4ab13f90d261848348981b192464f45e9862617a2303c00f0c0d302e1868c1086bf16a41af4b938f4e2e4a521c465148509d63268274980710d421c858486c331241b04bff8c92320a3ffc5a10ffd2fde1858c6a967b148c59e4bf3871e36925f3c4b51af9046e217811a8173193405c45f3886217ca03fc42b00fd278618289e0939b00e44e64bcd806e324200dc30f00352a962178bfe813b10bc04e496995262a922b4c6310ad1181e0088606901325a440447438c9e1d0a54ecd2d15390aae00782aa9723163c5c84bcb895a343a5d7c5ad17cd2e4e0218cac941f0c2c50741f7855207da040c11901012d8e3278b6294131a5c50445898c8a16225b5c03b16d52dbe3278b6e87bb193c1ee4adf9b5e2b7a2efc5df18c92d86631889c874f25bc1d347ad80861eb23d3c0430f4d0f1602183c48787010c1e14b49808a317a58dc06715152c4e078818b02812c3606e81f905a92b1e2d7865e9567016c5dd8aad9a72045a529c0bd14a52936033814707e22acc0a146ff81f612cc37f4a2994520b8250bc5af0d2e197a507c20f197127560428061022e05123fcc8b1042622e23fac94b0ec3084c4c246f38626283a1d0c97f08ca262a02cc05915460e8230dc63d1355) (ReplayFast.packedGroup 6 0x139426e84d109522f744ba887712fa25e4429852319060a6c2218199198e1ddc3be8a2d0d96306430680470ba20c9c44b4bdd89a212a46da855f0656011c1a68bdd01e220442918cc297bb0cac19f8c4f0c9a27bc50f822504460dbc0ff817b17b936d632680cf01ba04c44f782230c7e1d3a6d5c4dd0682362a6d4c08500d9362e2af8c6b945626022afc63b186109de2c385850abe09da4fdc2210c9a31ac2d489fa9b1334545754d7197c20bea697c63b123126d626e89b49a2b137456c40d7819a035c3b54d09869a248e4918c58999f13442628ac08dab0a3436a43dd8e5631620c1c46d021e02ec0c183dc997b07c40fc878099770b540fc8d6699572b9432d85a30d41325e11082bb0ac207c413c4bc38cc22f0a4aec0e50da10046008895c9927168c3458b5898ff03540738c469813243418988789807042c2628d3d17760e525f6c22105ed2eae11082fe9747088417f824c96bb15ec6c58780965306bc0d280949647119406d814709122c0e0138d6695db002c00980150e9d2a760fb82a916061e021d7c3af091127a628b8d08874f27a41d34a93810e06ea52eca5d095612dc4a34a5d92ea12c44a2405780ae051a031c06314b92a3e031809494bb06a40a34a558b5216cc1e149fb8b0e161431982fd05f2040c13f8b22939b0cbc1a1804717f6228a4b7c10b12de175a4b9c697127d25be2328d3d177615f43088d7092d715ec60487808f5b162c3d6858292cf18cc1108587172e18424b1c21d01291846163861092bf102c009801507252576111878c92b70ebc246457b858a15ea251c03f0086128a4abc03f00820bda4a1c2951a5d063628a818c923f143c33f4909929a12d44c348ef91de21c42c8887e91df167c2c9894c91a7119c61d48b5833e32f41be411388ca044c251487597d61e74431408981122a3a17fc08905fd03a604480e8849702241254851811232ea415c08916510a9604482a48017022400540138112004a00ac08900291ffe0448bec8fe7022457647b981122a72235c08908d50a9e04482a6834f02240d344c781121ee204ac08901290eb611085ab098e31fc1df8b2b0b0e157c2b083a7075a1e023c7c32d11451d7e2428031090d1c762848515074d19fe24284871592325a33bc0a50156093230bc5a7160917ae1db8a388bbf198433183a68b931ad411a45598b5a197a227c5a316b10eb61d6844f07d113d64d5899709922632252c697187d10e6345867c886f268c4c588e1074225fc4a88abb077e085c01f89f30e8613d42798637090a121c0188c92886726344d2898112a60efc58c44038a8210442a243f9869a0df215ac2c305f9085e2b08631077e130455d89f30e8600fc2798568811325bc6e08973086610dc044895f0d1a36a44ab84d50ced022604482b512ce258c10b882b086a297210bc2b512ce085c4698403096603ec1fc44358b52191451d43f98bbe0ad44b3821711a6022421a84390b120814201849907f2365c47744998a461c7215ac4030bbe242404482b5086a10cc10989430b6612644158021033e1294259895709b20fc4572804511a603ec1a881291a2a2c82252c559056a177c48484030426250c24c882b094a234c324834d11de0b0c5d54559856a177c48484030426250c24c882b0112067c0108b2109771f2c4e5837c894b148c1a88c0f13f62c8224cc0890b66139454944298d1a2e7a201cdd912b510064b5838087f3234c6e08973121232ac19588b485171a3432d409d853e0a2c2e485cf013902260448874844f0ee42484217811221d411085a9180506d6268849e811302244b741ad939a0b92060c20f15a502260448db6812711a41cb408992c60ad404989090536022421a8401080610dc1fc8dc112e60d04346885112be06646708616812702243478dc8812318243c789b681130ad425d8909044e234c10b84bb1212089c4698351056a0a6c3af808912be06b44ad8559093220aa044c4bb1212089c4698351056a0fe420084030126214448f87f3085202440448b51105606d40c884a509be13544a180c112ad089e25d890907f21004201809310a236d445a875f056a0a6c113882b0322192432d84a916b216341c1872f0dae1bec58e8051128613646d542278c92196c25483f90802100c42882b516a233e4272895f12ae250c0cc85030886151c52a87828127024c52c8093056a12ec48488d30cb6085e32281cd12cd024e049895f035a256c15a84bb12120a6c3af821711a60d44113882b0ab32e8c473422789ba36aa10bcdb5116a085c67c89570682089a10bcdb5116a0aec5ac809312be3624049895f09762424415819f1b6a22d45ac858d035a0ad414d875f128613a402880e5189e075c5c041ad856a12ec484829b0ebe36d445a8435086e191c58c8957187e12a426684d1128620ac2d0805116ba067c3ff83510cfe234c10b8cc6812712ec484875f1b6a22d42198437173e256c2ac81ad1056024c4a184df02ce1552049c2b5012601442d0818b053605946678b808ab310cc21b84a50ab213542898957044f18ec4b940938c5208b421a8093087218cc15d82bf11a6089c507895c897736ac25d8433086e13542aa850f1b9112ee2f5882b0976234c6da88b512be37646eb895a9bb310d421b8dd89baf321444a45eb8976234c6da88b50ebe0ad42f5895f1bb6)) (q (ReplayFast.packedGroup 6 0x27323dfccf90d161efc45f88b91a1e230429188bd1bae011c60d834d0f9628dc4e585d1110e0d0c50588409baf192451d8cf90d1622fc45e88c10be2343c45c858d05861cfc3d086091b6b17446c2c32d110d1cfe2f889df145a361439f8b208f7f33e4345830d0f7e011c1a68db51b932bfc3e589cb18163706320899a9b6b261c6ae89888f7f0c3467c868b11e6148c19786411332266c42c829b183a06643df8382997f190442c49cd8886066465f475390b62174109884c827f042c232896f027e2eec06887531399336e66d86a09b5711641f84da1853624aa6c4c9fd10b1357614d81d890a31924085885099eb2264449821311410f6e4ca83db122d0636284818c93f70aec326810b014221444fd80cf01ba0e5261ac25103a90f6e1ed80b11346220c5758cdd186a262a66ec2bb021602844fd8db6999f17b43434c4781e227ea60dcc1b11511b3e19388a487b726541ed8916851f100c4d886ae83430a3c0d0405d8c9e042c42880a1028601741e143db8162078c3678883008e0d341ed80e101b6037c461885f139a0c34491898a87b715b4058813f13160f6c61acd5313a70d046e4819910bd0f6e058856d08e2230c18683db1ab92736327810b08ca0a8466e82fa8eaf2fec44c47538cca0b0c327810b08ca0ad46968c4703a22872367cd5306562baa2eecc9312fd13f62918d1280bb017430840a18c9e042c0a1814101421ee21edc047069a25fc1ed8c590e5628b460c898b027f042c09f43db92fe217c580898b18321f2c4e589cc827f193c51c846507861284243848909e60f6c297817d027d0aa629084fc854318d43088b62839f07bc12382a105520252058c0b109ba0dac05884dd09ca19242ee81cf0d9e33d43a98913120a2c3c48582130d66274a3a9c52309ba13942548753189e36240f881f912f61d5c667810310b6287c0cc850318691d4e32484dd0952033c06c80dd0262287c55883470f5e15cc3a94d898a46137427286490952333c6c4894510a6084c1dc819912fa034c4e9877713da37326c4c4e50c9213442af8b7b0c7e14ea667c341199e31aa68ac639130133d62688af7902234d256dc64311612a4e109897c94e71fe4460473b8c8622e20bdc17b15260dba367cd150161150610980168a771fd44cd4171930a36844c440b18162265207fca7301fd02c648b80b10576177439d80b10bba073c0b88ab914d505c64d184a9078625446d5885f033205c44c585230772124410189f90eee1f144f68aff030723f44d541718576193c5588db703061502058c0b1122d03fe0d18094816326d4461861b12fe131469a8523039e268c53589510772203449c896d095202c46b88199092214ec10189f90bea17e43bb87c51a82065c2018cf50d0902c629184a905ae04640ac832f008e0d3460c87cb0f921c9c3768319092e147c058817102a21b3c07f47c1872e1f02539c061035204f20c1c2c70305258e4ab896305ed26d62388ac09207086c3c045dd8bba245c3c5c4dd04c91ace31d8db08bbb1acc2ee84dd06d51d9e50f890313dd1ace4ca85dd8bba073c25486b310fe220c26884e509ba21e44388523077212444fc87c51832011c195878a8d6717740e784a9136a134427284dd0ece34d44a2897b0a460ee4539898115ee1acc4294a7386820cfc429889703320a34670476789ca12a456d8a730a46333c31d89a512a621841dc81990a061d9c6bf4ccf8652011c60c863b0f9226944a986ed077235fa539cadb09a229ca56dc4e509520d041958047069a2b6c2918c190f921bb46bf8d650ae706642b94adb8656011c1a6834109ca134425487fb124a261c4a388550332140c689833f11320a341bf872b0e6628b43bf805f0d06151c2fa811a936b17740e784a915722b6c4da8523134626ac535895107722bdc6b886b383321acc4f64af78a460ca40238537183126d655c89b495b70d044da8d71033237224dac98b098a25fa2eec5dd1156245c26e8a9a8bbb177445d89b513291e3e4c98cef03b117762ee8d15118517762ee861b09ba2b6a2eec5dd061a1e3a2eec5dd0f1f220c26e8af68bbb073c2548ccf0c8629ac6b881990f1e134426e8d3512f625141dc85dd112e0cb46c4478f833229ac25489a312fe2544262898b077217743c78d89808e30643df83f88bbb148c0cc828d0bba0e0a6b8c85f09ba214a667cccf0c8634d4197804718321f2c4e589cd09ba2afa69ac98b09ba25d20d0cd350471026604c81a09acb216c1dc884c951f00f45474355864e0b661bd837d051a066441f4197832e0b620c7c355031d2f765168aff1249211642a8c19108923fe4c68c1911fd129e29784a693f719346b241cf8c9a362415d81cf044227ec4f7873b820604c42a0ccbd05a9073e6c482bb0c9a12a45ee8995122e36d442f8199039e297c53585230a0615043bb8203145a124c0788d70839f36245ee8995122e36d442f819911060aec32684a912a237044bf84c51316148c6e489ab0e7627b41a38777039e0bea6e4c8fd067e0cac4518047051a295c60c4dc18576193423884e7021627bc17d8225044636dc16a8dc106de0cac6494dc1810a05ec09e802500d936de06780dd0f0136d66c48bdd1b570d046a94da98c722672661c0251b51324e31d89aa97bb2f7464984dd1b152f7626e826509ba36ac1b584e502ba) (q (ReplayFast.packedGroup 6 0x20fa164c5610592287227bcd53110613dc551898b13a6230a27bc4f71aa51ab64ec8a2d05c6192e65a86848b9f301c55d44f79106040425d8aa300ba2144580846511c2230c42f835101c2121c38e85cf1346192c5e18c590e56276451684f71b49173e42f819911c20d444ee8499867e228a080c10104c90e76102875486c31264171410182022a0a14fc351096e110c47887770f061dec3908a2d13961d1418b80030d0631141bf85b9053e0d845b5839c82ff05fc62c410183c612ec6488de11b160c1c1a887e10a46040462c89750e62191c3658449116e23a432e897d13b6163414d897b0b4e25144bc84430c1a174429cc33f112d1126320897882031f84291851d060e0664281864319e2276c6398b3b03320d44183850305360e04399877f11e20664183835105360e04399877f0e621b2c3958a2d0e4227642918c130cba16342928521085e046449885a71296246c60b832b0892011c29c8b15063218340a585cf0d5a0402498c9311332305c22485390c1a174419f889e8893375c29285211366151c224836098e70d4445f88b91bce343c1c0872b0e661ce43bf88f11161276e1838351041e31cc460832b008e276c62c4cf186a20c1c474c68b0cb6197c32385ad14ba37723f0c30706a233c41ee407f91961f841bf872b0e6628b43bf80030d06311446e85ef00ee01fc47488ce992337ac6484ded8d1615626f5cda318d6368c2af4de9934a19146f44cd399a60b826f4c9331349379e45f8a03118137961a08a0a9bc70cac56c4de180ba235402e8aae9bbf083c1704a198a4628626ecc6291b490fbe545803307dd334e38b8cd28e73276439c4da58c6a2f665ec82e28e73301c39c470b8136151a27ec6290e1512ee27e84dd132a13f426e84bb122d34de10782b0897713f426e888300ba13f426e84c51a6e11c46b888e110a212ea47cc29b11f2331a25dc3510332262c25d8afe89fb13f41b549db93b60b8227ec4fd04c930a620b857489fb34dc254805d1852219c43b883d06a2140c0cc888309a213f443c4c299a6e01740f18da509a212a46ec8ddd06a230a26eec56512ea376e5068c588acb0664281863f0ac937665bf8d709baf00dc01c82e69b9b01744704d379a6e373426e8d529b9b0d0469b84dd15d500b601683b29a6f34dc1b54c618c8a318269bc26500ba34dc5418da5860e30a269bca8303c6017413284d11a6e0d446d18ae11b3a157c57f87cb1396309c19e88969b470d0456c4d3791aa34dc1a08b0711a9231e4418851922e0c1c470413f86a20d3446340b19ace00cc244405d816204fc02e8d651b4619246598d4715ca0f0c32d85af10a21a8429d866b06d6375c6d2863f128a084c6e64dd78c7e25d26b2c2bb012635946b54da380ba0aec09f80b11b46078c049c06700b600f407082d503e2024c6b34dc9820636ae3dc81409b47017415d813f016235940f18d6b81c2050c16a8b0d007e07c46b583930911362610989a69acb033c081814295af18fc3d7405d816204fc5758d47198a2bac09f80b11aca2b5c3248a3b19e601742d78a5695af2b5c6b2c13f15d619240588ad9147633cc02e85af0c8214ea601c5af1ac90176327810b00ba119455880d1180529fe53f80df07293596152824c976f036c5db4cf58b6236aa66dc0df0f01332e31f897e856b00fc020808b011a255c15a836e94af29cc45f43db99ea227a09fc13f07b6338a499ccdb0cb50f6e09f83db016224cc0bd836a926704fc66243df8c82263a09fc3db0c9202c409f82bb15ca34b432d83df19561a8430085ad078621446c580e105aa27ec49989ef9b4636c2499cccd0a4624cc52b8639129621644f784b10332080c3bb89ec94af148c44289a5133e254c43088a503320a34634834714ae1a12634c2bb0c92287c17c80f1171308143df49fb864e07ec0f98d6708d219a2499c6490652011c666852318321f243e386ed0d9224cc31c89ef9332252c248c3b9096212424e6c0f11776359a499c9a5133e254c1dc82b10962125c10280f113dd0f7e1ed80b1027e05ec1ef826482f70d0432482bb1a5a2b94070893306560b542468487006611a41cb81c70c1e0be41b7817b010e051c1f1806c87bf0f6c32480b1027e196c34583410cd62b9415d832b008e0d344fd85a707be27342918aff0f961f244e5877f171206641bf8a1910ee0a6c6e64a19895628625c4c85310b6362442e49cd939a21e21efcae50216214450f83df02f605124fdc3db016204fc1958047069a192432d868b068219ac63489fb14ba2e242918aff0f921dfc665834119232dfc4294c69869a0f0c4288c6914ba27342918aff0f921bb43bf8c911997066450c85451b9a110c4a24c919aca35fa4e6c34d130e262442a8c390536066452b413f9b7604fc648477d8c821df23dfc2b109620ee4665477d8c7a267a09fca8901620f6c56c813f19f21a2c3248a3b0b1a1efc2b689cd117231dc68788c1117a148c25884430efa306c3e487c70efe1b2c663860d033217446dac84114170d0c443477d99f21a2c460856d0c9228ec63b8443027e22e425888bd0b1a0cbc4208199198e1df43658db50c19273605883db15b204fc67c868b139a011c1a68dc911e527361ed8ad9016204fc3df8cf90d16370405883db065e04fc3248a3b0b4e23cc291830d053619044a588590962) (ReplayFast.packedGroup 6 0x2b9c0a086310c6a189c234803d00b6062c07f8a3b0f820df410c824503aa1cac128825d0e420c5c023417189ba29ec21a8171130d10e646e88df11ae084c467443189ba02ae03385b3174e0fc41d580aa869f09bc23286471a0a2c6451c81870a5e0ff4284829f9932316a031c29f00c631aa14fc0630abd04362d786a080ff051c69c80a70375018e07e807f03c6018c4858351021a12a453d897d1a8e25ec1a78ad8821b01fc031890b06a203f40f1810d14f625f46a3897b04de0a7c45b834f86820cfc4298dcb033228c214fc5f112160d44180829f10a6316439589d9145a329c3438b2101e2147424f8974853f242c1978343008e372c0ec410d86a2255449087f709a213944ba89450a46043445b834106560cfc4298047112e066460c8ce10f961f2414982850e4e1dfc18b831904ae0524147410d86a20c040868523065e0d0c023889718321f2c3e489cb0dda26bc4be8c61044e25ea137ca550f6104366ed88528157118c04380ab021a19da031cc2d03c603f403f805d06a209bc25484ab096e29ec6a380630332190c1a7833f053e26244c38dbf14610a7e3238d050cba253c4a688930b1a13c2031c4b709560b241a0806284df01fc1a880fd03c610c40cc8643087229ec6a3829f04de15cc19f852311322624519898684df22e4460826f117d0a7e53d8351091e191c6828ad90cba15cc195833f0b1a14842928047053e253c4a6889309e3252c14a84bb8ba21b1a14fc50303320d4414f81a916750a7e450888f0fb20a7a21cc35109a21592218cda316fd0d562cd85d1088624da1a7c8b91a0a22c2164c84d1a0a2152031c4a914f612dc0318d0515b5018e2548a5d078a018a137cb21148a2862031c0670b662e9c1f8841900c6118a0d4c29516e228f41bf418f886210bc343407f81fa017446488d51b9a063c453832b17a6011c09f81a914f6237c03f8295087101fe281819906fe1cac51684f117e201fc2ea41a9895213442b9852311ad063e02e8afa80c706a403180cd13a90406067846d020a050c033886e81fb03f4671818f01fa09bc45d80e1121e21ec02e88d90976040419588f5067e226c146830706a2263c5fd81e50e561cbc4ec86fb166a2c544c880f11406050c5af899284df03f41ef418f81fa0daa080c99501fb03f46ac8101031e03f443584bb04de24341a782c911560384243882500ba232419588e506b60384335891312220d5448a8db10cb6197c31485ad07eb02c416a43559642288c060434f8c4e18d407e826f121a19ac080818f00ba232425d82c911560384195865b14760b544728db10b1a244419f834f03ae0d6c57f888d091a1f0c2e8839b0f0e15aa164c0fd1b710a6629184b10a7909be07e84bb0202063c3f08dba831f245c07ec0fd04de2b4207ec26f00ba03f41838d7a81fb09bc27b81010976017416480fd1af60d4414c818f06a23164420885501c22bfc1aa87cb008e288458a8b1306f90a6602e8d7b06a2119432382990e56276451686850a3a2f6214cc29918b20b6631c88588533316443042898d9e011a07ec26f09ee12ec02e8d7b06a20fd407e818f8e5627645168aff166a261c609893281fb12ec27b826f059201746bd835107ea23a40ac8c271236011c144837b031e0a643ab833d06a222e43ee88b31836148c36087cb19a61b7c3818a210e4e081c58a8317063203f416c475786a21d5c44f89318c8a24ca48dc3290ee523a64c688c51bd2148c194820f19a6011a1fac4bb020213dc13780db0c8e34c45e0816716450b660a883f504b50b263be826f89ee040425d805d0592219c1a882d91a9e21943f0832b10f2011c2918c190f961f244e587270efe0d0441e819906fe0c5c18c814904de0cfc431426f84de06643ea886d10e60a5412b829311020a3c34584b10cbe16b443842d980ba0b244338351020213dc25d82d910f22a1c432832b008e248c1a0883c90a30d0c211807885b30d442328647160220f462c88e90e550b2602e82c905b20c1c5f488d70656011c09f83411832210c3e5819913960dfc1468439867e222216cc2c909ee040425d805d05b210e4023813f10a2246c49889d3124631424e9c33f117124c63ab89311832248c3e5883f13962fea498c899130e304c51d828d184e280c2c685a70e6226244c289470d9617445ed491b808e0d0460d87cb13962fec5054757841e2cd466989d90a461cac3ab485191ae229c4918bd288730cac45c88a706a20cbc506885085b30b2427b81010976246c1a882d9008e10e4498872b18b2302c42a885d0a46280c669820f10b510e60238351176e145c316864112621cac6138c0b068622845b0843885b30d4419789310e560b62498c64106a228b457f89849237017437748f18e5628b42ea42c989ee040425d805d0fc22fa416447e18c8e038432d86791a61150e15f83928593040425d8b0109ee191c232805d0fc2229c420835103322144395873313b228b4619877f117e379c2e788b10886150c698875f01a21dbc164804717aa2c522a1c46509f6142428a85430e1a14746d28bc290a3316442042d9865a0b623f0c10109762c0427b864708ca0174377835110a223a43958c2718b2216c3f08a03008e302c42e48e986a235f2428c351041e2cd438c87170d921f14342851d16320edc2ba858d0bad1f865808755865a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b245c844178c8e008c27184168a0313dc20f80310046207441a88390012008441b88270b2a145c29e8647105e12b4280453d85162bca28bc021104e002441b859509521324417850187720b760018cdf0f920b7461144f7883e13da27ecd4f17d2219227bc63f11b60c1c43e44f1910a0c1c47144e19052207225bc061028d125614a88ec88eb197432d86970b6d10c615d843088e7138c68c828b12a511b63468b50889f13840d38141028e041c5474431865609e218dc31b189d06560ca829306fd107e20f8ab8885f16c453c44278cd6173220fc0231616138c32484178516157a1cec2210b5219246a384c91b2a162413b80b912ce1e3215cc5a91a8e3654263410d8d2e113a018c351021a2c1c31d834d021a011c1a384710586105c56080230c92138c17d82f9051603c40858103040a23144c6830d110a30dc3a582b9044226a43cd899f134a0f1401885f10b1e2e9c1ce8952882f008c1b9881b1076354441c80090c920084346883705f60be44138965173e19640788205106a20bc2c685f107390dae5d088b081bb255c15d8649143e138c17c8b510516042c0818ae5038e1a5c11f879b01ba00940a38553034e08941b5439d895a0ee424a84170aed0e3e65e888286d707fc2db80331a3d0ae64ab87f300c206c40a342a98c9a2e1212ec32b0d9d06a61a8813f0656238a0c0cb7506f9058e4ec8a2d073a0b8203fc07f118505460798426824f2914663410f867e2062086c63b069a011c1958c3080ff01fc40d402386e611c4011855e8197191c2668bc080ff016418988c10012219202ac46d021e1282011c023057100de24a8a5b024d008e56c825d00c612e40cf8341067e0cac0dc81e3008e0d3403f80c70a06344c21785210a46032c18483130872008c01b882300aa2cea011c89910c6008c01082751142224c44f8b71148a000a065c503018e0d340cf84b9083e2db203fc32b008e0d341a0819f189601fc189854b107a19245bd827510ba28cc42d407f86821f44424884f18960cac023834d033e12e41be872b0e6627643908a2d0efe2fc44228683055201fc4218b1505c203cc18b831904e2070c12b81510dc21b8c37286a90d8611cc065843080ff191c1958047069a0df439786fb0dae312c1a0810d16f609d442e807f10b504363238c4b06560d04335883d00020a345ff867900a2315432d41018c1e0a9412340bb85760b540fc81f1197a25ac087846d16de02ec13d8180806f12e40cf850306d60a540d4837f0e561cb43978733145a1b9c4e486d70efe31140b18475021a01d4038838f02021aec01b812288830c4c41144398102219a20fc4310e661dfc0cf84b906d6107a218c72f0e661b5c3bf870b0255107e25c854705521cac396872f145a272436b84b918ae063c0958475189a0e3c1e68101089a1d6c3ac87370bee1aaa1cac28d1239015628180c7033e12e4300800906fa1cb439787330dce272436b877f02c6015423a436b8a4a344a02ac01d00a90d86146881884bb018c585406995160ed403480a507d108662d987b2813717bc3a84055897211d42a3812b013631341e6844d00aa07de35e875c8377002448b41018d06040434241978d921b620b8c0fb06c1043628084410a8d04162d482210491040629285f280c7017407e8063100206ec0868171117603840808d73132a137421a8197090e0f1408241bb80c603f402e810d02e222ec4ca84dd086a29ec137834f0862024c0cbc80101c235cc16082bf15661e920b8c06307bd0436031836a80ff0a540ec406381fa018c03f87eb032e03846b98171020206ec2438917086a04341e28629020b041465d41bb89ba245a0cbc07f115631c40b8c07f00c603f402e8197121a05c426e843514f609bc2188b0e8347119c5cc419780c603f4262834f02e3245c03fc06301fa01fc0b880e10202354c26e8435078a0434314862702cf32ec0828486821b278c0868a3a820b2bf403385b3149a059c0a3410181c213142328489090e041420f81670a3213cc08082190c520af415f84fd09420d141ca81090e9a06ec1e181f70afa27d20b8c07f1ac201fc3be40ff8bae04344dd407f80c603f402e80ff00fe137421a8a7b04de0d3c2188a5701c2024c31486351436278a049c0e1012635ac2348cba82673164491872b130e340c4c4407f80c603f402e819702e223841a8807f065625b449c880d0682262c42f80470a46066419f8c1911461f2c3e489cb14421c9c3bf837f062e0c641408293052a0a1412b8149134e0a3c258895100ce298c2d880f1049a08146cb407f81c211945808489090e142408281a30202086431482bf09fa12842518393026607e43a6807f048e0f0c2be824e8433024c6b54101801a04020d1c17d0a5d04160708147028200f402d8093020a150a0cbc0ff00c611c402e84a9098a136c47083511a6a148c0d18199118625b449c880d12a20cfc19588a3008e306468987cb0f92141427f89cb0e4e1dfc1bf8319062e065c14281491199068e03184711ae20d040b8c8c301ff018c07e805d05962a8c26e843514f609bc1a7843108720d4418080ff02e231643958a2d15fe0d441808c590e5628b453d8987000626220b8c4dd14f610d43a9817081ff137406d8bb713d2145c07f8469016e045c04281a31a7205ac02d885081ff137406d8bb70a2e) (ReplayFast.packedGroup 6 0x257440a819909ee0cac40f46df8be2192415d882f0e7e1e8424a810e8d2f130c26c882f0a7b084c41341f389aa11fa050c22d06e607cc6bb8283014236a4213c6ab01f90a0e32486de814335dc116837301fa35dc0f98da9057634b4335822d09c62b942c68c2b01c20b5405086391336266414d8d1901620b3c1e08631113a069c2e982f90b160d1c0fdc5ed050507ce1b98d7700c607cc3558da883e707cc3248da883e71b846bb8697057634b41b980630ada19ac1168c9f0dea1e7c023834d0a7a17c414d82830c7213dc2138979113a062c26e8c4f03f605040f981030cd114f615d8d2d0dc225f44d388a109ae313c29e81fb03e6113c00b80871b911e7e31c832711391bd62fd89ac8d2f0aec070897d053624ac4bc45fb851a165c01d45b98d2e0ec201dc5f10ba6182414187a1068e212a01cc03b007215d210ac9d90e4228b417083170d0609c42dc82150bf61bd43cf47e1971a2fea3ecc1910de631b41c147d186260c3c43247b3935e312a326c64d19ad1d56264828a821b04346c94215842a0b82215c9d9115d08fe1978754847708fc11d4035885600d236ac64d17450c061808a28861b0c3436a44ab861e2c221a5c4ab1afd00463268010851f0d2c14742cf859e27ea35dc4b31a2d08ee110823a84f30b1413c454b8c9a2cc201ac0350a950406696810082670d34099439d8d760e721a7c4c3069d1ec63268c96875b19345ae42b98c9a0eb210bc64d042d043608682b88f0b164c4db41cf801e073a3aec64d1755004616280108eb318a44b3475789a225ba21ccc7d087101960328cf48ea306bc6084569807e15a202ac64f00a91d363d38d988e3f0f1c66a470b8d36317a381cd95172500b6211802c8dcf0aec63146e586563612371cc3d11451b860378ab88dbf19344d14099806a02622afc64f167110be63c800280df01bc018802308e2157c346863f0dbe2664217899b186e16bc5b4883300fa236c6218985078a03ec1f4894b17962f3c3b646df8046157c346896500dd1a9e32188bc885f1f9431f855f00620dcc19f832b1b86076402343e98b5e1a3426f8457085e28241f4862315921a9a367c5b314ed1b0e5a8882685cf276451682e70d0608142f685888d7b1a5c5b446bb8d2e2592354c4df15dd14ae4d689a88a270cbc196883d10c621d414a8b0880eb000c5118b9080df208c2af802300de01d408c85f708e2378c02380230d1a137c49d80310c7e112a23fc6490515112e4cc8d5d133501d6011806f1742157c011806f0062112c32180470d1a137c1e380750825112e2388de283ef1a34419899b13321aa40e688da80eb011c346834100ea07da209c8c11aba144a0fbc33f1142196c6ae8645113d01d6023868d03ee01d423f84ac83ef266c32d8d5d0c8a266203ac28d069a1a3429a81e500a620dc354865b11be191464689a080a70794146834d0b3a1744613872d0e5e1cc438386fb0d961dd413482390c1a01d4209805303ee112a289cc77199222fa037c64300dd12b642e8d5d10b501be25680230abe00c4037851311620cac023834d0656011c4a5868d06820cfc42688930322031c14681e506f21cac39789d90df61aec4678dbd166a251c295894c8d7719245ac82bb0b1a196c11884a91589144e2af803108e22b641958047069a18fc1a0833f10b222740c88b55051a2d02037c06f02ba22c2037cc83095a157c018802300de144c45e406f8abe18fc4cd806f0682216228bcb3f124d144e4608d0f00a20464335847100de2104289832f0002062c5c081e51bc913d614d857706f512b632184f51616157c01184e31406145c01180310d760d4425688b112961e243c244ad804600c431f859909c61a3445e8b9f130a12b41dc832b067e011c44e828d041e29445be818b1692309235dc68d0d522aba27ac0230abe1a3458584f50c8a2d4227ac5b71585129629a84f5094a2632355c6970d5319245a845f789be2e4c5d745cd941e22e22beca0f11b515de39785738dae1bec58e431b918a0dcc1a3834d06a2011c471831b064e037210ac317038608522b2c89d0aa70cf442c454b809601445c3419b833601345de45438c72266229ec2bb0c9211d42718817107620dc41a8da1106508ee10e823b0a03187c31085db0bfd00c60188ab889ef0d3451844e18b620a94220821d049111062d882a51a860252112c64f0e9625aa018c03106e6089431f871e844b00c408c822500122cec1b9803106260c2421c80230abe192414584df02ba0dcc0188313061210e4011855f0d1a08944b28b590c920a2c2548b9f05761104627832b047e011c17e80f10a2e0d3400187c90dda3434408444186e600c418983090872192408c80230abe1a345cf822512ca2d642c682bb17a2081419580470a2e0d3466f83b9102108962208030844733ac05141a7844a088c0d381ff004a051a20fc4e1001220da018c031157105ce141872b0e621c8451686cb06321a14306814d02e6111c21f85f285bb0dcc46340318046107c01882dd09c6191455084f685bb138441c8d6f12c900c655c8031083e13dc28082dd0fc9105e45e830111b50b7616e802309c618ec20b864709c6105c3148b0d08e20f140ae85b31635105e1458cb312a50b7620b881105ba145e31f899885bb0b740118c3716750b762ca83b9095a000c16e87c711b6)) (q (ReplayFast.packedGroup 6 0x16e415583f51ae632ea1fac0e701aa005a1e6c19f188232d4676436b924a232c0fb892886c3130c32482db19560f0a18dc64909aa16e423a885d002203942888a4b189e12342348d4883cf014c189811903ae07940f38c4f113e039c06a80110e8d0c562e486d8860f13544b942dd8986191c08942db8986119458c874307fa13cc14f42538a463102117c4bd096a260a0fbc35101f61aea0f3c0530322313c19380bd008e145c095417b80de31aa04cc0d119b5014e04c805315d505be28786910cfe27142338d4482cf00cc1c940dd8772327204cc16706e6037407e806305b60b744cf8099051621f204cc2dd01ba0dcc03182db133e0264183899882b7143c4e2867f0b8e18c4232860907822ff204cc05301ba059c0bd82dd06e6018c16d899f0d1a33e446d8417188614d407e856d039a374c0fb8715137a1c8c0f3804706320c5c04c85e3138a188c23640999ba61c6435a8715137a083c4b0889d0f3a0a344ee8253059a08bc0b7815b0131079e33289c5065a176c3ce81e7059a02f40d1428b8d1a143c367825b05150c1e322846c85bb014c06e81670c8205ea16dc05301ba059c31e817a857f037c00b417b86e603f445e80630c722314346850f02f61b3c4f1825b8c4e188c33f417b86e6018c31c88c50d1a143c67c88a701fa219427e817b117e379c3228a0311d61b0c2ce829b06a20dcc03188b3115a2c94395873105c627643908a2d08561b2c6c28c1711520b8418c83170d0a081c28e84ef04b6155c2aa870503620fdc206846082f70dcc031868d19f213f443288a706a2083c0e688c102f622e415f88a905c21c643648d3706d50afe3c48d8482f71a344dd416782ce01bc224416780a6043e37088b681fb138c03140dd80a61de2050c1a30a1e1a446a28891138901762ce81e50ba2309c4f3856a80a71b841b9805d014203744bf880f11c20384031853509ae03f44d583410a1e0cac0d1885f090e22440238d73067e220c16e88a3133a0c6c146859d164a0b8c02940fd9b520376050805d06e6037407e810f00c6137407082cf102622146b98167090e066415f89e2821f0dcc03184dd01c20dcc0bd810f1102059c4f18cf3012618d42438199057f15340a3416789ba038431486270f4e059a087cc5d021e2b3c26e80e1086a201c6b984870332051c2a68b5115fa18a4049419980ce016c6b3410f82f6038426e8639000621f440287c31ae62794243848909f619b45ef889d03ea0b5451382bf0582278c0cc874e81fb028406e805d06e608b408780fd035208b426e80e102f60b3c40988e309e226a40e689a50c8a34644f18473133e320c18388a505b6069a183c29b184e0b8e2e881e50e5a1cbc39887870df61b2c2b58239079a1832167c46d0c4e291a087c22d01420dcc07e80a101ba01740bd810f02f60b3c4d642db8c6a121c2448d67033315340cc42cf81c205ec62e866b09ba0a6c6bc83070c722c944cc88050e56191468c89d90856320c4a58175113a069c31a89cd05c5069e16782d482eb2c943958a2d0d0617bc34287310d961cb44f289d90ba619b430684ed0822111c171817518dd0666013814682f7137407085b9174218a431383f4821f017462e805d135a073414d831511b5037637080a100ba0dcc46a835100c6138c06e8877186e351c4be897912f6163c31c8981067e225c6e584ba81bb0dcc46a806306a20c1c515898108da19144bd89790f1214e2050c05d0dc220b441c881d06a2028440b80dd1a8e20d46bb883b14f60d041958837102a207c0878831069e04cc41780210a79043e34686cf137620cc4138075105d037625484d509861364418882f104e148c6bb883b068220540cc832b103e342460c8127083d028640e8351060e35dc41d80a1106a318432288370536037432e828b106616342d38831104e110c1a0881503320e0439886cb0c1a174408740dd9aee20ec050883518c220dc40e830706a212a426a84c309b220c441788270a4623e40cc8341102902866bb883b103a0c1c1a888330f12043a02ec6e106e6028406e817b12fe220c6b284d700b905ee06e80a10dc20dcc0d382db09ba359444281f302f50b6e324898108da01720d3c6e101ba028451584dd1aca2b3a06ec0a10dc220b441c88170c9233cc4138d7710762dec1a081f3106e09d4418834f106a084c41740a185760b2c3708373045a028416d80dd12fe203c4d580e1067e1b8c16a832b11fa0d8414189a3084e3374031850f13e2123457a8033034e0eb4307836f04fe162c2c183d90781109e26b80fc86c30a34070837300c6135c28781a3112226742c984bb0637269c34881fb9a8a19f206ec2db045a0dcc32480dd08da03f206ec2cb0dc2028416d80dd05761924696822d06e6260421389a501c233e451d84dd13521d5c16a86a10b1a169c4cf829b07820b3c058831b114a069c31885d103f6162a06ec2bb0c9234b411683730ada018c35584e308da2b944c089a90b1a038414d82d5133e11d422780871b56040c62488a501ba17446cf42db8dc202844168839107630840f9883106c220d4630883705360b6c261895d0bae01dc40a858d104e20cc0cc8443067e20642e88cb085b707cc41882db105d0d860f988310d2e20dc3458341137620544178199067e0d84670469783e620c42cb829b0d2e1bd436f88328deb) (ReplayFast.packedGroup 6 0x11a4233865702b617842ed840b01d2002c00a87c082b7163419785b704da056c458894b109a07ac449426d9b8223020adc7d10cca056c289886482b7014414d837b0e5e1cc437d86cb046e08140ad401b805a014c1a6801b008d07b6062830c803719941368c2100360c6c261846506c20d3a0f5c29503da12aa00dc26d18420d441a3806f03d6006c553422f91aa2da44be41eb879e22da00dc32f068e0d441368c21079a0f3c117835306ea105c00d86ef0c922da41a888df131207ac4c9401b96ea079c30083dd00360f6c377441789aa0a2a1bac34706a209b461083cd079e08bc1a9866b0d1a1a2c20b898906ea237c32481eb858609d40f589a0882f1a3434583dd16ea079c00d86ef0d161a341edc275065a07761ed889a80370a541c1801b0e5e1b5c0ee43dd90aa210c42b82750ea5077606284ab025604940f681dd009a24b44b08bcd13090f3e453864905862dec1548a5711761a341d843cd98422b621cec68b1b81032638f829b01910d86346891e819301445ba838317021cbc0f487d30dae263c06280c886372afc087431590f6220426a850f138a19fc2f085db11a509b613686e50c820cb444e42b5865a2262144c8db0c82229a136c263065609b443888b1051a1e7419784ab109909b6195822f065e09b43208beb10fa216414684aa84fb219445e859f00a205d2136c865117a167c0288175065e0644420422f82320dcc18781d30c92308403f88bb0d1a0ec403789fe805b00b46a9422580a60c3c0188225118625fc0fc80e705a905d60f2817483ef01bc4c041eb8772148c25e819f068e0be417d820501e2125c3b6876904061adc3648777025215141e7857483cf08bc4a4822f0966251a0ebc6471471074e1b983090871073e28e8b18834f01bc43b410d80de22da016c02d191218f401640d38736316a01dc30f03220314540837c805b05ec02981190076231406984c3005a0b741e1810d1a8e2212086c053023205ec069803b118a00b416e83c311c60dcc68384c3133e04344984121897a014436b87450192294c1e9410d92a6167c0298351098611942478813094a342c4d48861053606441c0872b05c622946b680ed945a27643258b14805b191c2618465091e267c1b982bb06c22b944dd84a51a1616344d48861032203b44428cbb1a8e295407380d5134a2c643cd85f10a3a15240f8874b0436316c1a3802d07661a1c21087cb0f8e272c365837f092a0a04452825d03a609b2076cae50b1a254c4cf822d00a211d414d831303220aec4098b810de6075c0f2872f189e1b5c12e80bd01ce03540908c470cd1034e01d8953133e23140bd805306e62634076888501a6238c68381a901f6043459e8996821b135450b8d47135201d44d240d3807623140768885131a254c4cf805302320dcc0d38997021a002406988610652011c47f834d1a4d034e029811906e604340048523096a056413a89a5077231a4069834707b904364d4810d19a1069e01d88c501da22144c68953133e05ec029811906e60ad41ce859b134a0ee42f88ca113be1e4c3d087c5092a30e414440ed8076254c029898d02f60c4c02880ed11c6069c0fb8996834f254c4c68a0f134a03ec1a884b5127a25c44cf830713520a6c07f419b968204a207fc59f06260dec0cd872b0e5e276437d81eb17ed03b601d899f118a05ec076899700a6067c4a9859f00a20c4c4c680ff10c2039419e8c4f114a075c0bac28d170103fe2918053033e0c4c07f83470e6a0df207fc52300a6067c15d86490b3e014418984b5143e31a417c80f103ce081418a812881db00ec4a98053131a12d44cf859f118a19240bd8051062608b426a8475060e26a414d85730e5e204c379831b10c100ee0bd805302320dcc31c88bd100a05d426184650c8e03b443e80ff0bae26ec6a385b90b1a29544cc899b14722c6416e81110a920aec62d841100761d2c10d81cf064e0dbc0438ba881db05ec0ba84650986252c402805302320c4c02880ed11b6310c16e81a7131e12f41e641a780a60c4c23284c3100a342c381885913361bcc356872a81db252c02883130c8e1194261837305760d845728d0b0b72163442c899b03221bcc14d872f17021b5c37d81d7046e313c10280bd01da0bf20bac98500a605ec0ba887d034e263c2918373082e310c13e8c40882f2614029817b02ea21f40d3898f0a46252c08c8373082e21641948047069a3104004810d0a75105e29184b502b2339413a87771332082e1018226834f261408c837309aa285c6a3899b1332069c46d8c4304fa10ba0d3c4d51a8e26644a58a171336165440286490576181c01d8327034e039c06a866880770dcc44e8dc3007505d64a5805300a20c4c4c284b502ea263c0cf852303ee310446d8347143e03c40948bbd0dae0a343bd889d13da154a0bac94b00a601441898985096a201420b88590636236c62180fb141e2664183899b19060cf414d889d145e082c0ba431b89aa342c3138053062608b408c8ae50636163430184f4882f0c4c0c8841711b6310c07d8cec882f1354189864915ca16e42c6899b053615dc37944118ebe3642206c29b0f9a2dcc47343f78626210c426885700a207da1fac8b9114e22ec13cc35101f62cf20e9c1d304f10ad615a839d060e220215ac2b511821af443242b589aa192415d82b508ea))) (q (q (ReplayFast.packedGroup 6 0x95c290856f0237046c5f983d082b7260c46c86b90e560d040c0409b80a600b400f809d082e079c04d894f1312264c291832b008e00ec60c81d30f921bb41a08275044e268204dc02d003e027420b801b00a60cac023809b128e252460c819f0f96272c19f8893052a0dfa09cc08118f6233a04dc41703ce0dcc0ad8081027215b40b1817f1a12026c4c2417f833e08b41a48bd28137110c0cf8d0916da256449287fb11ae22d4395873303361484516877f077a1a0c4d9873d0135058e1b980811306236435c872b16da1eca09cc33f0271056e1e0833f027216a426341398fea07742cd85d1052a12ec6c18990813b0274090412b832203144f0409d803e006c016805306e604e40ad864716f604ac195804700de25e43fb8955124225dc4be819f097a110c04e897b02fe020446a8163076e0d04429819b8b36110c25e8b6d0e561cbc45a89d90e4228b43a2852105c22c5418b868307a203cc0e185ef17e5058e0cf864716f625f411683490b52191c5b6872b116a0b9c0b1851d01e2373a0bfc5a905760d7c263857f0a9502762cd84430be2000c3e487c70efe1b2c6638ce7013a182a0adc01f005a014c08c83cd09d229ec6a383750dc225d44bd821312ed04e600f801b005a014c3468b9f12ca0f34037897512f225ec03a822f06121ae4395834116da214a090c06f02bd03264bd897d039a235200fc0c915120324029802d0036007c214806f10ee048434589ba8243130c4ae883d10e221ec25e819f0c8e220438f844302422db445a872f0e6614743a2877f13e62dc41db84fb01a60f42090c4650c8e074c2eb89bb05760b6c33885b68193007c01680c90d1626ec18d802d01921a2c00f89bb033600b402983cd00a20c4c037897912ee167c0cf815a8193014c00f801b005a066c0e78047024209b40d18aa90986032436880bd02723312090cc830626191c0e084c308ca257425181211292253c426817f18b2253439581f301da233a0f9c4c31296191c23282bb05b62b944dd85790c6e19bc62d839b067e01744494121898625745ba84650626191c02881f31326217425e8c5919da1cbc07885eb024107ce02884c312ba2dd4189811905360e0439786d70df607cc25e840d17fe0edc68841f386260a6c5ba8381131e0b8c4a041cf8656068c4dd832f06c203241ce88c081932dd4189829b07021ccc3bf80c9097a103466383b7039d032618980c91175068e641812b03460f920e0cc8302560dd40d1c05106261b8414d89790fee24844bb88e7033e12f422185e90e622de447c8401073e159c36585250a422c7c2f9419b803e191c3aa802c82571b844a241279312063c4c940a99306215c44d88d9051a36f201dc989132634241a0885c803f006c01680530076011c00f8aa9003e01bc3e880a9024e21e443b812b10f6063e6938c1882571a2c300853509aa143c18a86610cc604ac61d4127803e049c0c7819f1989063e3e8818f07f21cac5168641130a30644c7418f8fa222e445d8d0904fa36d20afcabf116d04ae22983c9171d049e02880a90d16007c3e88ad909aa143c07f84b50346062c0c885570a3a1a143e589cb17f636d465f864106862272054c01f0fa202a40f3826d024e21e443d84430a4622d2093c0ff00a20d4c14d8c0b0e561cbc51686fb18322efc4c740a9803e2a2400f805115b203fc25a87d104da143c26a868d053602a40c585570a3a1a143e589cb06f503fe4c286411171007e11f801f10e2251c18980ff129234241a0884c81ff03fc19f87ee81ff07cc1a088cf1b7a213200fc0ff03ce007c093887d10e61f54436887910f6067c2918c190f961f244e586ed0efe0cfc2a2840310c611141bf828518c221fc47783b910d2147c24b85f50381049e1a080510626079c5ba812702560fdc6848ced01f62362095c33f07b9049e5ba83130d1619245ac858d083e0a3419f889b107e342444c401f81fe079c00f8879110221ec2918c19033e049a00fc0ff03ce320c1a0805106262dd42138b790702066c395872f0e6628b436b86fb0efe063c0958bff046e007c1b583db0baa0d5c07d84470d62260c42a815f0a8d109e14d8cef1312342442e441f862615dc1c043dd930a0e5444c43db9102262446f885d00a212d407d8191178a2c5207fc23f068207cc0e983d700a203fc18383db0322249c0d1872b096a24244ec8b3511ad0f6e42a8843141e216a0d1c37d0a1e1354346872b0e5e28b436b86850256147405e85550ec6068c4488453076627142ed800a87af21e441e8867124e03ec60a872a81ff320c02881f303a603fc25a88551312064414d8b79067e292207fc05103a603fc4c488df10ba03ec0c88cec81ff320c02881d3053610b4054819110aa2164424884301f603fa054c50f09aa1a341c0872b0e5e28b436b86850256147405e85570aaa1d8c20c80a908c108fe11f83cc879f01bc4bb43cd80de25121cac28d16ee24721bac06f12f908fe037887712f201442cf834110ee0c4c4bc88530322056e0ba853880770cac197803b06e903a6062870e8077378c19580e9065e2dd43e8815b150e0cbc028832d06fa1e74397803b0df621641ca823e86eb21c41b0c8b1129621340f4803a86a722e445d8523033e23e2186c8b907ae22ea0adc7d104fa1b92074c66502321a3426a850f065e27141b0832d0c4e) (ReplayFast.packedGroup 6 0x7a425584ac815f00c44fb40a7861e0cb4197851310ea028e14d84ab197d027655f801e80bf18e44b0402d8efa007e00d84df00a604641b9801f005a1a34287805f013a230422b85f70e06282453680650c4e2b2c0b28a46813b007c00d802d0d1a23ac02f88bf117a143c26f8053023217c42c7809d0852008435488b9114e0d440ad86b9008e1e8424a86e4813b180400d83c700a61f444328413008e0cb419786e51082125465787d880bf007c00d802d0d1a23ac28784df00a6105c23f834106560cfc5d081d3008e04fc02f89a11102237c42e88a10322294202fc3730062227c4cc887f11ba371442d8dbd00ba034c4c340319aba31b40ec402d803e358400d8ba10a5600c402f8047069a014c00d802d08e2137c1e3809d114a0cf443089270e5628b461c89a50c8a169c6598ae5110a238c14d86851b7a1474219409d8036137c029809d196634643138d0b0146249c16c40a38e5628b461c8542813b027431c8564813b006c02989270e5627645168c390c7221f44cc829b0b4e2b9446d8b1505c236f40788205166e2612018c05f008e0d3400d8ba109be0dcc131834501ca342c5da86350c4e0e6c659852b005a0a541bd872b0e5a1e1c018899f110a17442ce81e50ad5017e1948d4b064e0af4029819100be0974035c6391139017e00d8ba10a56014c00d802d052a0e0c3958a2d00be1aa46828d1900d606a447186b9131901ae31c8c430007000c4cc405f803600b414a83830e621b2c39687870e5600c44cf88850ba216740f281750c1a12542b58045087617c41cd83f3134900c651689d900a6006c26f863910fa00c462188db00061a145ca89990a3a1ce44c240318c9217ec68c8998805b006c029811906260084568401f8036137c029801f008e043c5d0817b08fe0cfc34681d300de225c49d897d052a1a8a00fc17b0656043200dc01b003e2baa011c34110bd007e00d802d0682217c19f88a30656011c47e805312a200c44ca84bd033e008c4b6880d12720dcc4ce801f00d6316404e872b0e5e1cc439988830dae1d14365877f1a820d54051805f11c1028e32780bb017a039c06a81250f0203c4558405f945a1a0c34289d9097a08541708b150b22017c2b785f5042203cc08d406b803e00b419580230036014c08c837306120c4c47088830576193c11280bb01ce035416987811562086c3d8811104460dbc2da808700d6040204ec051072900c600d802d0682217c47e8023101e014c08c8373133a00c45b6872b145a007c2878465097e326c208848508320e6c210809d134e1a4464a8acb0aaa029c28e8ccf0c39027600d802d0682217c195804711fa014c5b6872b145a0cfc4518023101e0dcc001805d1346220c3d880ed11c100c6016832b0046123c00d880f00a604641b983090626238444180310c9e25fc1d080bb0a1e12fc169841104361ec421882230c5605bc2da409b869a063a03ac29509ed008e00d899d15d2026c00d899d12a2014c4c584b50782203449c802d0cd604641b98075132a13ac011819f0a4625fc0c1832b067e0d0402388a310be306404e8d091a261f2c3e489a7061213ec4e586ed0efe23840ca837f05760a1405189a30506169432682210f6215a42c340a38a4612d42c883b910d2125c2fa80f9051d01d6016809b00362544029898b096a25b4406893902320dcc03a8047069a007c093833f0682228c42f81910146238418480fb174a2e5414282930e2e1c6c39286db062e0c64094812504aa05240578ca881471a44287880f0576028c6b982d5091607e41d985e11792114c11d82f90c1e0a94632836e81470aec348833f01ce035416987810c0e086c312862303aa028c4e285bf0c2609846948246824f01d4023801b134e027600d834d12a226742cd802d101a24e4029833f0682228c42f82950ba206440b9837e813700b400d895100a6220c4ce809b008e0d34574805106260cfc1a088a310be06441ca409b803626745748075865600b200fc1e3003700b400f809d003610a41a740499306261c6528c668037026c00f822d003600b4029816302e2011c03a81270c0201fc0f3818102fe04ac0ac83df033e319c395872f13b21c845168bdd0dae2ccc18c85d517e21a1402484ef0602085458a821102a105fe45c88bb18f6229a093c07f03ce08b4093817f025605641ef819f18ce0d24478407580fe0f0408c864905562dec093807518ce1cac5168c3918321a0c4c385ed0442162203ac649078225244c1898f00ea26442d482210b1209dc5cb80b90f4905fe0f388b11176067c60d8a45061905c60f3817f0d162da4197819b025701fc14480ff01f605c40958856833701fc1fa417f80fe079c0bf819b0302068c4c4899302e2237a0c0c181119d068e0cd807f01fe33140cf8523198e1ddc51686b90ba9066e19782748303079c4a38171129105fe29d8cb90c82295a03fc11906e60c3c03f84ae82c7027400f84170059056e346815b172a03fa0adc9d90e2e1cac3e2868516ae0fe209cc98511720ad40f588548137027400f802d082e0d3c029802d003e027420b81e7003604641b9809b00121a2c5b48c61067e0cac023815b128e04e44a4415b82b6058c63d8d0917a5058e4ac89250ff6261446b898711321644633872b0e5e27643908a2d0e8a0b8458a831700be1a14341821101e6)) (q (ReplayFast.packedGroup 6 0x25b449c83c70626220c47e832b003e16c40238281052630640378d130f921f1c65e82d309f6141427f877f08d21514245844d07c21d6c4dc87371346172c12b85f50b7500d60008995134e00d403b805d00a6064416b807f08e2006c1e3832b003e011c4c584f70c9e10da01ac00100fe006c260898b00ee01740298191003f338403b401180a606440ac8001133a01dc03f801b02320dcc28784d300ea007c4d380a10d22115c4e28a6d1596155403e8d450bc605f4043846711462ba40298119139e01dc03f8001101e006c1b982d311fa0cac20884e106de004444182f713460c4c14681e5040a164c4e88378803f00044ce8ae9003601fc26980770a1e014c0c88001101e027402e80350626220c195837f008e1cac27b8a2d0d06268c14185ed003e088415c87ac80bb0a5424c4035800201dc24c8001133a01dc195804700a6064404e83810e5628b415d801b000201dc03f807509a6143c29a8471101e311461c86830d0a268c14185ed0a3a007c31b805d08d214a401a893518fe256c3e0407589a6143c31682b30bbd017603a898a806b17440c8837d0e621b2c2c685ab0c1a220c0f2805d1702103c01a409d984201da03fc00103c501f63488d450cf614b203bc0011aa501d61d08bf880df0aec16a824901ce035448140659a4a26a2024ccad133d00ee31c879a8063191430b402d8ebe12141d5895e803f18c42b084108007192415d8bd1011e09ec4e78a1e8003006c0168647099a32cc00d802d099a007c001805302320004037815f006234444dd85d70cf20f6462d40318036007c01686470002000c266806f02be0194018805300fe00ec023834d04da319c3958a2d18720124342851d13e60efc4fb404980ee22fa01dc46500a6067c03f801b065a0cbc1618a1d042e327c01d80a310c620f443e81eb110100ee45e86e5117e23044a18caf1b3500c60248001803600b42668647003e000c02981190656011c1a680310076074c633872b13b228b400084651a220efc34286830a3a12840788b1511ba17c446f80658d162be2000c03b06e6000c0298119003e0d040dc832b005a19ac00d81a7000219e45a38b4300de032201dc031003e0cac023834d06e6000c0298119068206e45ba833f003600b4266866b15ca29642d685a70cf2000462d83d91632147401d8313188100ee431888100ea21fa018c00300a6007c1958047003600b4266864710f60c4c32e85ad0b4e1e3c4c8402d8006006c0298119005a0084018803b07ea0f7c47982790ddd00ee037801b00a604640168021003e0f1c1958341008e00ec04d89750592136453d8d47026500ee0298003003e0d045ba832b008e0cfc018806f003604640168021130625dc46c889b09b22e9453d8295007500c600d8053023200b4010801f00062bbc26c83cf02421b8419589750136011a016c065003e000c0298031005a0fd4024807d10f209e4433407d80a601f4023809b11e501f60cf832d065e027413c888903da210a016c065003600b400f800300a60cac19f8341008e04fc03e809b07ae226446b87e1130e304c30b407d815221ea018c065003600b426c801f00a61924018804900fa02bc32b868b014e21e443e88810136011c196832f10c607ac41e40af80fa006c018804900ca007c2d68a87014f014c0cf80a3008e026c07f40a3865a0cbc43a80a3114207b442e409d913207b442a407d803600b426c864900620124029819f00ca11c400f83c710ca22e445e88b3115a026c2598523008e0cbc372884103ca0a341c1872b0e5a1cbc3988733145a1e1c36b86fb0d961dfc06189b1080601f432b868b118216742e88c17075215aa03ec28d03ca148c45687dd11660f1c2c685ad18ee06844608b21182e33da024c003198900c6032801b005a136400f800300a60cac19f8ae51842011c2d685a7007600c4024809b13210196016801f0006006c02983730626074c3e88c0910f6192419f819f0dd6218c6708295110100b60d3812100060f3c0298313003e0cac023809b00de25d200fc0030036014c08c801f0b660084016899703ee136457288e304f201f44c6402d803e0194016801b09b201f63238cb2805b006c00f85b300ca136457280530232008401680031ae9019600d80530232007c0108d050006014c08c8d8100de25d44bb815f0136148c13c819f008e310446a8329068e214c50f89ed01e228543bb401f80a6006c001817b09b2007c03e8065132e30fc52c898d04f2238a032c07d02f6006c029800309b2007c52c806480fb014c00d800302f6136400f83730d4216b403e8997110a2b94471835118ce1cac4ec8279131a119461985cf134901f600d800306e61a842d6805302f6136400f8ae500cb019400d800306e6032a032c0531aea00b631c8c4304a6261200fc37303a619245e040038006006c26f802d0d1a24ec00f806f013a16cc03e8657078a189c053850f148e01940b28c811b81019600d805302320dcc6e0845700ca2b2a053c4df0d1a24ec2d9807d078a0fa44be409d8006006c00f8053023217dc6e040038036137c016868d1276014c00f830f0596027428780a708521aa40018047027e056c3774003861e0b2c197828902720d445ca87170f8a190400140a78036137c016868d1276014c00f830f014e011c0578343150e1804187829b0896) (q (ReplayFast.packedGroup 6 0x34cc0248641117622e445888651a6e288c57f407f9ace122400380f2806325f408d803106e601fc5f789ba80ff048446088811342137403f8dd311be2964347877c80ff262408d858100fd048619a852a80ff13741b9899315be0ec40d9870b0c4e370446080e100fe0f8c244411b89ba14ac3478a7113c6043632285b681eb0384692409386e603d463584dd086a024c56e86991b5e2b7c08686510bae11943238d0514aa28e424e8109022b090c297410d886a123c2918aff078a1f2437680ab0922253a055c43509ba2bbc055409389ba2bf44f1865f0c5216bc049806481eb1a3c57e896501ea08bc4be894512f60b5c5cd8a7b055e16bc61b8647095225dc4ba852307720c9408685ed022314dc344410d8c32270430f838d06e2117a07ec6f10d1103d63478afd09ba278c53d862901ab024c13640158582035465d401383fa071c3d6400b88160054005801307260e5c24240e58bb209a420a856a81930a7411b40a78be2222c304409d83c208c2029c9ef122a014c2d7892f122a014c053882116d20272053c91500a616bc07e865e813b243405388ab1192020454d80fb014e22ac04e8905122a014c2d7865f095213544b2890f1226148c1dc84970eda1adc5108b1511ca18f448c832f108e02be06286fe814f0274482891500a616bc32f84a901da2d644b2882100122444464891301f60ee431f890b09aa243c29180cb0eda080c5108777162a2394194832b108e339448c409d922a014c2d7865f174229f426c890f104200244858abf11562d6429188c90c7603946074053813a03d4029409d8236244c4358905013a244405380ed14b2196c41088c90c8e02ba04ec9110222244404e84d51401027608d89050192194c6dd886b122603b4410890d141e232404e8c4f0ece2444487810d0a4631a2086c0ed1222061408a89d7067e355a064c11b122621ac48a810d024222ac3c580c8824303b45ac8c7d1041014e08d891310d624542d68ba114fa197c086882109b2032404080531155046e5338914822326ec50040f5922a16b426680f481ef03dc0d6410d93de36e44558b59119203b4410810d120a283c497890c821b27bc6dc88ab16b2232410780ed104203d426c84df099a242c487890d021a211c1a08d2e821b03ec05d86d313b20b92080c45116c903d64f7865e81cb1db448c86b70176314a04ec9ef122a027448285ad0cbe244404e890509b2280204ec911013a0394500409d93de043404e865b0c92018c040882081cb24544f7810d1222027448789bb121a12c408080bd0fd2241c480847b09ba20840648009010222ac435864916b20aec07280d50b3e01442d18bd1108e1dc4489820503a2064c0df83b9056218dc3cc87970d6e1c9c36686ed02460f4c027851f01e203d41d28bf305f62f341a3831d11ca096418b410d821a2442029c9ef122a03b4029410d940204344f7811109862962088c0a7121a04344f7891516d221ac67c88210c92027448780bd16b20aec07285a317a2211c48982050dba065c158410d813a243c05e89ef1192190445580ed104212f4088890d0c7e03ec48580e5108e1bfc3698203021a21ac4b28c8f122504360768821119227bc48a8a0f0219044632088ab01da0f1c4f789151402043e16e84c3127e0f0a086ca6712250276488809d01da029a04ec265122a135404e4101922236ec0738a0081ff26ec4864081810231f4435409d942e0272076c91101da355a079c027013503b6616890b01c20b3c03140d38ba619b2065c523092d03260dd8d5080070aec324800317a102ee06386fe815f283c48640a98c7a36c2053c6411155028e311846d00c502862618c5a813b21ac41083070b72192432385f71226363446440238522008a04dcaad028501fe07084d7028d01f60e381cb05f101de0d88b2900c501d62618cb30bae2954089405d85be0d6202ac0fb13c1014e5ac8a590b5a13a201ac4591695000e0018228804716740f28230803f0c240e988e080370034002879480230aec5a74001800226740008ae900020044470835100a60c2403f847100ee006c1958047003e1c7428786750cf6265413c8c6713160e8439584c113b21c845168b15062e1a0c34280f104a217b428e80230b89007e000801111c201dc195804706a2014c184807f08e2203c00d801f132a09e4633898b07421cac2608487082227643908a2d05a60b4458a82e1062e1a14078820504a214740ea80238c4a128200fc01b00fe134c000801111c201dc19580470682217c1a88053061211c440789270e5627643908a2d162a0b845ca83170d0a03c4102898b0742094428e8a430822376425082d31a350046000899d15d2000403b8023000226740088ae9000201dc24c803500022654029819102b2017400f805480df12cc5084055857600044ca807700fe11c4407801b00a623f4195837d008e1cac04d8a2d13160e8432786850a3a0154250811102a613e4037871d0cea18dc2b1878118fe0eba037c80f18b610441d585df074d007e03b807f0002203c00d805306e60c4c44188fd065616c403a898b0966148c00f8d13050213ec03781f1197a11a420840758576203c32780bb01ce0354169878109c2086c307405d80ee01fc000801b0982262c02e8d0916cd0176000807f003613044c5852309521804029819100ee) (ReplayFast.packedGroup 6 0x50e3a786410edd047e006800f000a047c00b81ed032e05fc3b5880f0e9205cc0a18795141e04fa0a1c00f001a0014407803d007e13740a180e10c7a1dba08fc00f001a0014100811f0f3508060f68173001e0034002819702fe1dac407874900761e9400087710426069c4f18795190a07f6192804683db003c0068005101e047c3cd868f0301075e407800f000a00340008dac82ff203c021803f0986075a080c64708d501a631f8a6e8077203c01d8083011a022c26a817f14dd00ee034880f001e0014006874f032e0a2c01d4069801e0014006818100d204043b54069801e00140068181101e01a400b8ba10e5200fc01e8aab0f2a1d240b98a0f03d901a6407818100d2180434d810d8cbe043432d4069901e060434d803f007a2aac002800f001a1d2400d80430e9e07f40cf81c300d107f60b9820f001e0034002880f007e00f4555879506161a6c060879914422e7c3b580fb05c907de0bd880a82e315b40b840358ada00d209fca67027d004e009813e800715b400140d381a604fa0f9c56d0a0107b64b9813e83d724ec09f41e9855204fa082c105027d079e630813e83bb2f0c09f41d98eba04fa0eac759027d074e5f6813e83a30eb409f41cf8daa04fa0e6c7ad027d072e21a813e8393351c09f41c78ada327a05cc0b9027d071613a813e838723ac09f41c18b1204fa0ddc965027d06e6415813e836b15b460641b1843e04fa0d6c561027d06a6110813e834f191409f41a38b5204fa0d0c5ab027d067e2d3813e833715b411541958b0e04fa0c7c56d078905f62b685b482eb15b41e14163937204fa0aac5a3027d006e0cd801a82033474407401b80361074210880f02e6010c01e800f000a00343d2810102aa1fc41f583ed095213342d985ad0b4e1ff43eb880b027e201407d820f19810556080800f000a00343d2801b084210941ff880f011a022c041817f14de02843fe81550302058c2f3868f02ea06843eb41758302201425e819482ab05cc4078083011a022c0bf8a6f0036109421080a10ffa040408c800f000a00343d283ff07fa010c020817b0bca1f5c0c7825f0616201c32285a30b0e00045038c7b0c5618cc3f5834702aa2f5a080c00f000a00343e7810102f9058e409811f8c722012080c01b0842109440784dd091a2ee407087df101e13740b1863d1025006e0078005001a05d40078005001a066c3d2811f0fae04044078173011a022c0418043007a067c3fe81a70fe216cc4b484d909ca1ebc00d80210c7631ec0d141a78336067c3fe811f0fae003c002800d0f4a04041ff81a19016203c0468043008217f41098589100d067e407800f000a00340cd83fd0116010c2978b1902f9066e407819b000234743f5419b801e0014006819702ea203c26a850d07fa022c34d865b0a662ee420c8554832f003c006800502f9047e0078005001a047c0ba419582e603ec028880b0b420c2c116808d01061f6c15b81e50522072411c818b0dee26fc1c6411f8202202c1ff83fd101e02342fe819f0336201c3228805032a2d4c08f4195901e066c403800f100a1914002800d0caa047c1d88ad6823f05cc0078807032a006c046808b0106001400687a50a5e047c3fe8c85032d06564078645001e0014006819509ba2b5a0cac80f007e00f455581630329066e0b9880f0116010c01e800f000a00fc00685f1041e066c3e78aab03421e9429787f109ca201424f8ad317161ff20cdc19b02e5068e5eb83251025067e080880b011a0ffc2fe83fd02e6010c020800f0b0a04fc0cf87f10342006c0cdc30b033620120d0c80f0116010c01e800f000a00fc0068aab0f4a14bc10981b50ff9067e046810107fe17f402180410b0a04fc405880f02e600f4002803f100a066c181830b0fbe1f3c53184e51515066e0b9820f15a61e64510808d0116020c170819797ae0c940cac639102505f60bf87ae82f7003c002800d02f605d2080c601101e05cc16b808d0116020c01e800f000a003400087eb1b5a05ec3eb817f14de05f409f81010fe2060c3ef89bb0ffa283c3e784dd01c2026a0bec80f00020034300800f000a05f2080c3ff0b5a04020c8c3b918520d2a0c7c3c7101e05cc16b8043001e006c16e8a0f0ff905ee40785af008200f4532411f8086010401f811e82e71f8c0b9817b0fbe060e32088048303003c006800502e905fe31f880482fb36b4533417b8fc600143738d2c82eb00043b841738c92203a0b8c27f0bfd05be033810b02ca2a64594416382c6196a031ca9100c504d65948135153105962678be482c71a3c031413f827e34ca01ac459010e16c430f8da70069057e135802b0401052626e865e81d312f402880e8827f052409f403380660f8c6b3415b86b618ec0184149866a05220acc647099a196a0a8c207038905262a189a4827f000448941398b3604ce02989168257019c262864f021634f45588a7f0285049e595806281a716943ac82a88127141c0694031812600c406e812192f2190407988b6823735546b140f3866a345206ec69909ba26ec4f18cf90cbe189c2d6807f01c20a2426e8699127e34cc34c89e30c4e13744dd893f0c46197c2d68cf900fe03cc242858d01ba190445c88b110ca0ee469b87970dda357c28788bb096235fa06ec87d1296261445e820f01ba374a079c0df0766120c5648419164e))))) (q (q (q (ReplayFast.packedGroup 6 0x4040d1817301a606a414181a1039a04c4132824b0202068c56041318c62106c12c848b04f1020e02180830bfa0732006c1d1035e021431a82c7058a04c4085813d005e1844034800c82630b14163863303a206bc043817301a606a414181cd02620bb42fe813d005e010a098c2830c6606a40e682c7058a059c0e881af010e04040d1817301a606840e98b2f02be2f8c0988147005e010c2fe41318262094c13c826508361fb20e8c101034605cc06981a905060684045803f0c6618d416382c503a6059c08581cd0bda082c15981d1005e051c0f689ab04fa18ec125897e83db08c40f687ed04f10ace0858101034605cc06981a1036606ac159420b83a6042c08081a302e6034c0d0838d041606cc159c12d026a12244d38a5d10be25444bf898b0a46140c2218a4e8557091c0b18061032d0a8e06882be82cb0a8c08f413f86560c7a093c25103660e32084c1270211032634c813e8097012c064408d8c9e00fc5fa808c80ef059408580770f7106c60d88ae2819f033c08182168543092433e40a78772029a079c00101e6242a0a6c5b3045e197a0a5c14b029a0a82154c121054f0004485423b8476195a152c8b701e703cc4bc4109821209820b0c0e10162051c5818bac817f02fc0b0428b818a0a2a07bc001122d017e02f80f68543017c4e3429f80be2f3214ec05f07750a6e02f86ae852b017c360429380be2a52147c35b041e0c2c55b428b86220a440f084791a41077e000888c80ff038426e807f0162313a02fc1df00be25c2108c1a704210a26232829e844b191c11d865a83bf08944598001066a241a07bc30b01ed03a618880e882a3077c0a8404d897a0132057c305015d0a161828b9485031a645424077810e01da13ec5350d3d09e629a84e6836f14d40db42778a6a146213ac53509d109b629a845e84d714d423142658a6a1172130c5350a5d097e29a85308403156c100425d8aba08020d9c1b30401096622a820084ab116c10042538a9e0802128c69d0401092e26b82008493143c100424389c6080211fc69b040108ee26482008473135410042378d1a0802118c695040108be26f820084571bb406542298646011a112c64112c1018e2d98ac300c5088e0d38658817302e40e04163823e08745a68a9881a7034c0b1422181c20b5210fc1af096d085e15d8a990ea2047c01f8bb10279085637e82cc8343068403381008423067c32e420b83560e32103c5970ba60a4436342038616377a100cd7504020004487420187be22ec19a899683ef01840a241ed8cf20e320ecc6350c4e11dc23e81d7028e018401f803c83af189c31a811f035e0d9c01e41cf8d262f1a0dcc1ad05060b1431b412b825605d469e40d381a6018401f4197807e0e3204ec291013906561c48089022b041c17b40fd820e006a07cc0fb162903564558d1d117502a605485d714aa26ec16d80011b5d02a6261864708ca175c4dd80ab14aa044c58c8109000236bc08a405d88e203c406a80ab0952137426c84d5131220dc4a783c1132603e407d805d11be163432981a300ca217457888fb0306082c1dc80f503261d043bb804d015217d42b8850b0f2d03d61ae85f901f902a6054853f087a202428f814d0d7e1d92054c4ff0a0a2022026c04d1765019619d833300c9017607880ab131203ec46f837316b236c402e83330152230202ec99301e202ac4c4885d00ba071206ac97d01e202ac4c48373039203d432488df01f620dc680885d01aa05246918db100ba2b7a06ac6290b66035207ac37317de196a055c6470986175c52a8a3880bb123c0c7805d09b202ac577883701f6237a02ec52301e2253c1dc84b101ea277c5168685068e18f44608a1f1336017446f40f58eee33944f688370316137407a8140830714742918b19131105be4d38031106d0016002816e826b001409a4077800a01da0b3c00502cd0606002844082ff00146b9417b800a300a0b9c00503b1047e0028b28820300140e74089800a022204ac00505fd0236002824a811700140dc4083800a0e62034c0050809010e0028406808300141fd403f800a1ffa01ec0050fe500ee00282a68037001404a400f8542042c6aa400d8c9e2d8c08584cb094d001608f880f001e0034002803d00761e940fb801b0b661ca43a7804102e60b5c046808b0106010c109876b1a2201a201ec00f000a003401d87a5023e07dc407801b0b661ca4020803d09a2084c3b5403d801e0014006811f101e006c2d98729008207dc01d87a50116010c01f821302021daa00dc00f000a003401d87a5023e07dc01e880f0082006c041817b08c6010c0bf86470ed6084c39483f107da13641da417f801e00340028181023e203c01d87a503ee0104046808b01062e0c3cd81830e52084c3b585d702fd060e007800d000a047c407818117061e6c046808b010633cc0bfc63b14dd010608f817b101e023402180410346069c0e081950b8217f208fc03b101e020c021803d001e00140068197023e1ca426c80010ee205fc0cf81c30d3225a20bfc00f001a001401d87a5032e05fc3b5852302e61d24107818303ae17c434087c70e9e1b245694183800a003c006874902e6083c0cb880f023e1ca426c817f0ed600ec3d2803d007e060c3b78a630cbe1e542d680fb09661d3c6608016823f003c0068005023e1e6c0008771066a) (ReplayFast.packedGroup 6 0xf601e804080f7083c172403d83be00f419a888680ef08e432d406b84722962021c2490cfd010603588a4807b190444e4035845e07aa017c10b098a34f4327846502ea2eec2508611169e157c03b827b03122a3a015c35b112900a62fa866680370ee42f88110802f187c31085bd02e1004e07b899d15d60cd46a6400f80022432005c1b30496051a002c00b00260014007894519f21a3c520400f802600140058a3e801b1a3c32d40058c92003c0068067000a16cc67984e5031e0fba009c22d001e0254005895100ce033c69f8ac080170034005812b0216193c54c80351562047c0a280830279002e007822d0026040c04a8013020e002c09a81370036003412184dd0056005a00dc0890d3205ec178838c802f2bdc005c013020e0f1c007800d002e002c0d981d7023e04b410e801b02f62964058868f00563672012c2131335006e00b800b002604b40eb8103001e08b41c788c3078e190c058897e802f004c1e3800f004a0184122812f007e2b942bd803d0c4e26746b38cca8017004c08383c7001e00340a3802f005200fc00d808d152e0b4c04c817d0c921d2c00b800a8053003c0a3802f0026041c0448103078e003404c80290f0205f45124029805202640a3804101b6036419d8ae08083004c0838089001e00bc08183c7001607d40f880410085002e324800f005e004c081800d01de11c467c868f00161d2c0248347006201a61098d8e8087099403d8be28017010c034804104ee002a04ccacd001e004c081822d012b0e3c5754029828e004c08380890206023417882f5049a025412885af04aa2a7412e8169005102561e3800d02fa08fc32d408d811a08c411f8d5280272a6408f8035028a004c0af80131532047c01a813d13160f1c00682790426120404c80db01a2269c5588a9f133a188c1b483650c72097c0a989ab09f21a4c0fd4013806a13740098242806b003c11e8061007e0bda009ca99023e192409e8b9b001a004c549897480271924558800d002600ae10983e4802f035c06685408027003c017876b019e1cea007c00d015a037c102821b01a6004c0a2813d017a003c0158035012a035c4c58d3510aa090c00b898516b61e4204ac0d3015a004c0a2813d01be086c006812b0107134404a403594be27ac4a8402b815a034c009813d01be086c157824f0b5e02640f1400f802602b406f80d3027a051400782430496086c04a401381be02b400980610482065a007c00d002602b4015800f15fa00d41c682af134d00d601f8385006a269a007c02b091e034c0568083001e0d1c01f838500c2051412782790b5e2cec018400f81a6037c0568013001e2cbc1c682fb12c6090432482791a75020e04180de81a7037c10e801301a5037e00982ab01120e1408a4083802633e4056821d04360264041805b027a034e08382f1165e006a041c02b015a004c4d3878102060abc3a881968057004c007800d005619244f18afd042625144fe894a805702b40098083071a00ac01f4083815a02240838013070a0bdc120813d1a762a7c2478099010609e2056c16502c5023607e838c8107019c09a8a6b071a02240838a9f027a36dc4da402b801a084c4a880670026003c0d782ad165e091c17882f3028a26744fe8a6a8027020c056821b043a034c009823f0462324c0154013810602b410d821d01a6004c19a868f1186190c0154013810602b410e800f023e023406f800d06e6004c4d586491b62084c4cf895313fa33cc4c04013810602b410d821d01a6004c080863b005504061b9869905461acc5344013810602b4102821d001e047c04680df0a4600343008213183a09f43e386c90026019c6b480fd9a76022206fc98b0d1e3332046c10b03ee0232069c11f043e03f40a040ad832a091c030803f05ee04bc007803d05aa1924006855f00ce25444c58d5b13561a4c6c482308107020c03380ad032a091a056c08314be00342728a7509b6019c09a84a9040a087405680f1020e06044d38cc1133902b610d813d012b36dc5604083801a020c01f838900c2091c127821b05e219543a8802b19261a4c0be4083812a003c0068b4f0106081405680f1020e04dc044824f0caa25442548089049e19544c583b901a608ac3cb40d38112093c32a898b077216342ba40ad8106086c0078b4f012a003417d864912a209e44c580990426085c4d388c30d26186a04ac243049608c42ee4083832a0bdc09b8246802f262456989848027253c569894a801f003c0098247049e058c17782eb071a005c0a2402b813225fa00bc65505762baa009c089034a003c083813d0026037c15d8ad880270b1416382bb0285003e314800f04820252007c05b0c52003c5cd857a801f018401f8163071a0b1c162805b002e0b1c03382c500b61ca400680130ed6003c268857a802717c42ca8869047e15ea006c1a902e60034082824700b601842bd808a801b05cc0068061048a0754045400d82e6034c0d4828303a2021c00682bb019e07c40fc855f010500360e8808702e6034c0d48283001a157c17e8103005607bc0d680130bfa10242de85c3015a047408081a31aa504760f4828303ba076408e40ad88de06e2015c1a9001a157c14182fd020607440d780870202068c0b980d30342059c041802f005602b40a381310bfa0ffc132815f8496078a098c1af028e)) (q (ReplayFast.packedGroup 6 0x49c0d9808500fe0b5c08d800719fa045a003c00700da02d2042c085030a046a01dc1b30076185407b8200826f18fc09041318c02037a03fc60100fe03ce34c80de80ff04c407986270c92191c46d863f11aa01fc09ac641003103ce07980190c86180406f89e3024104c6300812f8502037a079c9e301e6180400080530c7e04b619a83768257048c4a541298b5e21f2091c9850afa20ca05fc0bf0499047626680cc802f005c1c6411580ca2202082c8e3107626345078952815302a40008115020a355a08ac0a901c90446040804c807b0cdc01e410f84c6275a065c26306c502be13181fe80f3098c03c40a9866200f2032c9a700bb037c4cd863f00ba011c19088c1064a34aa02ec12106e601945f780a911be001441b89890c9233cc4a784b5078201740dd80770772266c06581830f7e27e410287c50c8223045f08ca280cb019442e812106b605bc4d680a913120dcc4d48db1066a23041428713015e01dc1248239029a096a054cd05015102d60a280b5028d042e07988b6820f047c1c64105867e00f2081c29111d9023e2e883a2810f021c04781b682030404000882082030cd43bc40fd845e0332077c52301f62c42072c0011221037e0008052801f191c00740cf8b3a033a011c98d110a0dcc4a984d90046238c52c8211047e36c4148899f0ba21812011c95309b2221406f81c3133e008c06689a88047083c0de86f70045037e4c680fb12a613644428373047e36c42598211041e33044cf408983ca167c1488443011102ee06f88e30b662bf432f883b004212a426c80fb1302148c249876d0d6e288405d8b1504522182068cc7b008d019e26c85b3174e019c1d583f104d606bc4ea80d1043d037e07281c501be16bc2d989a912a603bc109823e81df037c2d989530b5e26a40728c3113020714324821300ed037e324837301be36c432c40df81ca03bc0e286490cb2037c11f40ef81ca0714324837300320aec5ac823f1b62084c4a98b05130227f44cf40e58666322400c40df8426254c5828643130103663be801881af057406ac63d0031030e2f680c18c3e1864052c26d0cee021c05280bf944a066a05eca550bad0136076882080970064461401d86b60c5a00cc0011156007446080c9003a230407780c1078e012c2d788650186206c00c8ad5116e08e452c88a7021e173200cc0191172007446080ef13762b6200cc0c31036030425e8523044e030c060801d118203bc00088ab1036012c2d78865141e229c32483b9097a014445e8591115a1f743b687690dd21b14364804d07a60ac42b883a5073e081410482710bea361c45480190076184c0b6860f0c720a5414d862f118a0234352867d1082053c27d8193017d006600088ab0182030c40d801d1182012c2d78865141e229c45e87690d920ac41dc85910ae217b4324801900a212f436283d508760f4c1cd89f90f8a1db435b83c7091e03bc52c82750c3a035409180bd0c7223142ed85e1165a1c3206ac18b17c20e32061c8bd01be1374384404b917a007446080ef0096206c0a487088097007446080ef16b2229c06088bd0096016445c8a0f10ca2b1c11c870880b3191c11d404b8232007446080ef16b203041e3804b1172043c56c404b803a2304077800111562d6445388bd018216441e38523141e03ec5f388650f7e17b415782050c3e186433b826c803b012c06088bd0ee6007200cc0f1115a0814104820d05fa0bdc16382c5007e1dbc04b8019053d012e30080c1078e012c40d805914e6134406f405981fa069c02c804b1036278c6d940598002012c40d80c1078e298467e87f9034e3742025c8bd0e12016406084bd08860f1c00088ad01ae22e43fc8523034e035445380fd0cb206ec45e858d10ca01443b988c5011a21040c985450eee1e0c51686b70e0209cc342812901860d1c07882f7040a012c11a81db053d035606b88b900b203ec63d80d5008d035e07e89ba81ab03f406084bd078e22e43fc8523117a2ad406081bb10ca014425e8129032621041978d5e8183030445e40d380421542060c0c11162136438440b3874a0a7a02fc515039d0076069801d04722b6200ec37301ae231406f8a591036229c384832511520ce400e80d510c9007618580510492166c45687dd007a02342e8829103ca210448e86f70df227640a887070f0e2d14072877504ce09a42b58257003a0e6c0a58293091a017c05e80b281ab030445e860101fa00040dd865b01aa189c31180d881bf037c32480fd0cb5037e06f80fd8ee6035a07bc085034a061c08d40ef8d32034a06fc8a7000222ac3b988c501be03ae1ad81fc81b303646af40df917a030400088ab19fa00343138623034e0364300863f0061036645e83c714e6010c38440d780022982060c0c101a7000445540cf81d61e12060c8b1019a030203dc76d144201ea060c0c106e633a2060c0cf114e2304458865f18ee034c32f85b310ca22f445c8639118a03043c987c50f3228842f8820f190e0c94454835b0406365c344881b01e214740d9814507ce0802069c1591161033e324800d1ac1033634c8558815b21640568c2f06e6314a056c0ad10b102c619c803c815b190442040999222267c19d8858812b26ac0e48884805b1364016408d86760d046dd40898ba20e441e54025804a2612041c46908ca045a020c4d90421) (ReplayFast.packedGroup 6 0x17201ec081122d00ce002899c8063031404680168057031469040279b8e267a011c02310750096641800312a2167c4ce401983520a0c3c6400d8c82012a005c28d01962452003c007066a2b42003c00110d50016003863f0009001e0728005000e04b400c40078c8600160008119004e001415484dd001a0064026800b066a001c4cf401192a6084c4c6400780060464000804d066a26a40548291045a17442ce8007008217c430286c7019e26341a3801111c5001e00181190002013419a89a909ba254c086800700b61194034400d85520014013864101ca267c26e80030d1e29c467c80310b1a0b2c116899b11b6149c2f880b1041e027437b89df136d00161548003022a009c00084dd000a246443581cb00c609bc0518905001a00bc109890d0156042402f400d89ba08dc67d8042800b009c002802b150e137400681a70c46189c3478cfd0006018c0218641004a252a015c0271912001626e8003022a000408c801901520134070832100160cd40238885012a00140bf88e3133e06641ad85d10b1e051c51a838b08862bf44a94027804e13746154027804e0004076836c804f009c31e800b847e197c00c810b13c60384314862700160b540198cfe804f00040018119005628ac67c8027122a05bc46f835b008e0c8406a4031834e278a013c639137603940138984805f00044828213001d00ae51586390055001e02080e100b60e2c0a38141000e18d40418cc3044100ae335800319b200f401885d700b201840cf802f10fa236c31e8019015200ac10340618cd6000c66c84650ee6016e1c5816080b3000c4cd40318cd6000c66c89851336009e01e80270062016a013c4fb00b2009c2838016804f036c0d58d01028e121c54680270c4e28ec1f1806d013e05ac191815680b719b43da87bd145a1dfc65b82990082252a01ec00300ca18e401e805b0063174c018405f817a2c6202dc66d0396000c03287b50f7628b43658cb719ce016c682894a80b7072c0028003031e019c4a3403d800a13ec283805913e2005c06d81ab1a0234c410f809b016e016c0b5803d084601e202cc4fb0a0e123406d801680af0a442e98c1e809f08fc112404584620a8200bc0ad002d00de60287a0802f000442340098be2165c0484007834e196c00280a90576313c0458387071601f402b80ae8007001c0048d770005002600186390c02000402980c90006180400080530d32002401b898480130024300800100a6000c00b8523008a21641998772808b12f40714037937630aa018c0a901a9005e00486010002014c34c8007002e04844dd807704720324324865f0062048c09440318c72000a00bc63b0005002600186010002014c00480cd09b200c2004c0d70007000c00b86010002014c34c8007006e2b1c32f81550012221461f8a5902090026300800100a61a6401b80090006005c00686270c46010c09b40098c02000402980c90006005c34c8007133e0cec4a58859001200dc32d8a590c8e048a01bc0030c02000402982390242018456c40178c02000407e80528013180400080530192001c419869910fa04a40048ac7055e2da40a68059095208e446d894b130a048407d8bcb0772031c3b680370d6e0114092824d017e062c13d838c8007180400080530d32001c00180170242017c41984b9067621640c980c7009e21f40048b7b16d2191c46d80ef1309013e001801700be18040008053024201ec4a5800710660cec027885880f7001c41986010002014c06485ad023a37544c288db0a4603ec185807b181d017e001899e802f000c4cf86010002014c34c89bb00060324003801710fa017c6f68a590255017e26c8003002e21f4300800100a6001c41980991296013e0588335003200ee0f0803a8007000c3008001009e014a00bc6010002014c0648699000e16bc56382af173a2da426c833b00be029400b808703e5000e300800100a618fc09080c90d3226ec0428003110a26342d782af16d202ec29188e312a616440618be6810b18040008053000e0212001c6010002014c0038003010b20ec027c3350269000e09a80030c0200040298699009e02142d6807e810b197c26c807f866a254a027c6010002014c165804e80c30cd461840038c02000402986410d32000c4dd804f8c7e0a92001c6010002014c32080c9003202a42cf822d000e0c8402380610c920cd415d893d131a148c1dc80f50006313c0da810f01e22e243c6400387720aec324859f00a212f4116800317a206fc10282b10f7e1e5c36683d3009e02ca030c6010002014c32080c900320f1c0038335020900ee0c980e8806318ec09040078c0201fc16b80070b5e0004029869905022b1c15780310376090c083811f055e02fc00b806104da0ffc0b886188063001c34c8ac704860abc14085af00fe0b5c018838d027606c458b80c08063001c34c8ac704860abc14085af00fe0b5c13f80c10445001e300812f0c0203cc01d8047000e04c403f86010062056c4cf40318076011c098807f0c0218fc1ad80308077001c098832101b1001e098807f000e03ac06e400780fe04c40f38cfd000e048401d894b10fa26142cc820f032100ee09b8130800f180406f824300fe0b5c0d9865f02aa00ec093834701ba001c12a837104020974191832509e6270c28d81711801001e121865f0076))) (q (q (ReplayFast.packedGroup 5 0xc44015803b0e22252c35a801b0385007e4ce8009117a007c46d8a5904722af200fc87d01622674001899b052200cc4198009117a2fac192806911ee0a2c4a58035038e0a3a00dc20f0139005e4ce800500122b644198009133a0c9447b80170cc201a4001899b008a006c4a584d90386296446d803d18ea31ec43e82191309006e00488bd0006266c058828b10fa006c0dd4017801222f400b8aed00d2003c4bc85150cfa02c43168623133a000c002802d133620cc4a5828b10fa06ec036801b93761d8200bc663001222f433e85091579003e3538009933a003c488801f003621f411f8017133e000c0548bdf13360a4400480771b8d0026001899b0c92069c00488da803f003c4888067002e267c001899b0152006c43e829117be024c3dd86cb00ae252c6e380410b2e284a00dc017133e003c48880a90036019c00280271065006e00d80030152005c4cf8bdf1336003c488804f047e05344c281bb12961654053401b800602a400b899f17be266c0078911125a200c14382970642019c47b801f000a20cc013804f047e053411c8985037629644a5859511b612d41ad8a35003610fc0148aa4804f000c5ef899b0126141c0c987b70f7a252c3bf8d0500de261200fc027002f003c19a8910801f0dcc072400b9ab236ec0768c2d054e014c0018075046e003c1e3800b02ea084c017890d0986044c02f88d115c9002e00783c700ea08dc02680ed001624341e0801710d60064464811100f5006600182bb035202e400c4017801624340d3800f002e2442005c1a7009a01d411b800f097a014c2218911027202a42e88c2d054e000c23284c3039221ac0058051011201cc00f839b057602840ee818c801f30b41538905008230b415384d900ea08dc488804d015203b40298003001e00dc435805f004201ec46440378ba2002c302400f80a617c461682a709b202a4486800f08ca32cc435803700b901d661682a700ea241407f8c2d054e136452c81111192013407d807900f731ec09f4079985a0a9c26c8a59022223240e180530fce05344354075922201340768c2d054e014c1e3807502ea01e44868213172208e4195879914b2239451088c9022203e203cc647098629640894075985a0a9c07f81bb10d6069c00bc04d096a02a461682a700a601b4221852300c21ea43bf8cc70326005a036c23700ed017e61682a700a62bbc4828213121a017c055818704c20ff42848288802f0d0400b40698676005a033c333002d00e601c829c80cb000c086406382fe32ea030c59d011d01762ce8102802b11a400a405b8c8e01d2015c311005500f60698178803f007c01e40598006) (ReplayFast.packedGroup 4 0x2c03f8443000a0b5c02d83c1001e06ec3478321107626340238523140a322c10285ed0381003e19a8010801b0094009802709b20004005800500520f1c004800f045a00ac010823f002e2964006804f066a238c18580228057009c02080128043000c004859d052217442f8805d0f421ea43028a370d8e277c28e8177194200e41db807116320674417400f8026000400580090042003c003800c80430004005802700261364002801f000e16cc0108d0514e22bbc190898d1076034447140298002002c033801e804f2b6416580270215000e00480290c72000a014c00102660cd400f40278c7e0022012c6390011007e025801b8c820022001c9ab000626a200bc1011075002e0058916801f08fc0a64009801e0024024400f81ca003c347899c801f006c4ce80590376005c00789791376261400f8009117a0c9447b8017006620cc0348193018a26740078979137626142598024803f236c52c84d9003d00961ad8054802f006c4ce80170012053456c823900ee19cc3138042803f084c4a5401b90fa002445e803310660c440588beb06e62674001899b0522006c46d8a59001e25e426c894b079600c410a401b803e21f4058899d006620cc012800f12f2006c0344025800621f400488bd038e00940e18abc8037000c4cd8009117a)) (q (ReplayFast.packedGroup 3 0x126c1a3803f008e2bfc04b8a3517e231145b5401580020cd40054011800e004c000800b0036012c002800f00220cd441d4011800600241858088801f004c00d804b001a0572003c0090c72007c00380010016004c00680030012003c11f804f000a06ec00b858f004e08e403b807f00d6005431286290c4e188c031804301ce0c84169898d11c61e6c0238b91077203ec1ad879905d21c9c1028c350039003e00f800700260004005800d0012000c2e88027000a01fc2cd8011001e06ec0e481a30d1e130c3a6801911c5003e000800b001a007c009802700fe000c00485d119ce003c3d084650986191c60240118002) (q (ReplayFast.packedGroup 1 0xe0018009000e167414881e50026000400585d10022007c002800f088601843d087ab0f4628b43808745002a20ec47180510f9a192411982051946) (ReplayFast.packedGroup 0 0x1f01520094000800b0026000c11f8007045a00340328239004d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293614 : (runProg 6 (evenMask 217) (s2293614,get4 s2293614 0) p2293614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h92 h94 h114 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2293614 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z915 u114 114),(R u101 Z1895 101),Z2859⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3995,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2156,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,Z1395,Z2340,Z3515⟩,⟨⟨(R u71 Z745 71),Z4138,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1631 u64 64),Z2641,Z3763⟩⟩,⟨⟨⟨Z61,Z3945,Z61,Z61⟩,Z952,(R u101 Z1937 101),Z2911⟩,⟨⟨(R u71 Z365 71),Z4013,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1209,Z2219,(R Z3314 u127 127)⟩,⟨⟨Z567,Z4085,Z567,Z567⟩,(R u94 Z1527 94),(R u63 Z2385 63),Z3589⟩,⟨⟨Z780,Z4158,Z780,Z780⟩,Z1726,Z2666,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3962,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1002,Z2025,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z444,Z4030,Z444,Z444⟩,(R u121 Z1271 121),Z2251,Z3384⟩,⟨⟨(R Z595 u92 92),Z4103,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1545 94),(R Z2458 u64 64),Z3652⟩,⟨(R u1 Z814 1),Z1813,(R u101 Z2738 101),Z3881⟩⟩,⟨⟨⟨Z184,Z3978,Z184,Z184⟩,(R Z1073 u69 69),Z2060,(R u121 Z3136 121)⟩,⟨⟨Z482,(R Z4047 u60 60),Z482,Z482⟩,(R (R Z1363 u25 25) u59 59),Z2267,Z3445⟩,⟨⟨(R Z675 u30 30),(R Z4120 u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u63 Z1571 63),(R u121 Z2529 121),Z3708⟩,⟨Z875,Z1859,Z2793,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R u65 Z22 65),(R u65 Z22 65)⟩,Z921,(R u101 Z1901 101),(R Z2881 u64 64)⟩,⟨⟨(R u71 Z322 71),Z4000,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1187,(R Z2167 u122 122),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨⟨Z526,Z4069,Z526,Z526⟩,Z1400,Z2361,Z3530⟩,⟨⟨(R u71 Z751 71),Z4143,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1641,Z2645,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3949,(R u65 Z66 65),(R u65 Z66 65)⟩,Z966,Z1958,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z369 71),Z4018,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2223,Z3322⟩,⟨⟨Z571,Z4089,Z571,Z571⟩,(R u94 Z1532 94),(R u63 Z2401 63),Z3613⟩,⟨⟨Z795,Z4163,Z795,Z795⟩,Z1734,Z2682,Z3831⟩⟩,⟨⟨⟨Z156,Z3966,Z156,Z156⟩,(R Z1018 u92 92),Z2031,(R u121 Z3029 121)⟩,⟨⟨Z454,Z4035,Z454,Z454⟩,(R u121 Z1279 121),Z2255,Z3395⟩,⟨⟨Z602,Z4107,Z602,Z602⟩,Z1554,Z2464,Z3658⟩,⟨(R u65 Z843 65),Z1825,Z2754,Z3885⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,(R Z1102 u30 30),(R u121 Z2100 121),(R Z3155 u127 127)⟩,⟨⟨Z487,Z4052,Z487,Z487⟩,(R (R Z1367 u25 25) u59 59),Z2271,Z3458⟩,⟨⟨(R u94 Z697 94),Z4124,(R u94 Z697 94),(R u94 Z697 94)⟩,Z1585,(R u58 Z2561 58),Z3721⟩,⟨Z879,Z1865,(R Z2802 u114 114),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u37 Z1907 37),Z2894⟩,⟨⟨(R u71 Z331 71),Z4004,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1195,(R (R Z2191 u41 41) u59 59),Z3304⟩,⟨⟨Z538,(R Z4073 u114 114),Z538,Z538⟩,Z1408,Z2368,Z3568⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,(R u37 (R u1 Z1672 1) 37),Z2650,Z3786⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u37 (R u7 Z1974 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1227,Z2228,Z3332⟩,⟨⟨Z576,Z4093,Z576,Z576⟩,(R u94 Z1537 94),(R Z2433 u127 127),Z3617⟩,⟨Z802,Z1756,Z2692,Z3866⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z1023,Z2049,Z3084⟩,⟨⟨Z470,Z4039,Z470,Z470⟩,(R u94 Z1320 94),Z2259,Z3430⟩,⟨⟨(R Z621 u5 5),(R Z4111 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u63 Z1560 63),Z2479,Z3665⟩,⟨(R u65 Z853 65),Z1839,Z2766,Z3897⟩⟩,⟨⟨⟨Z261,Z3987,Z261,Z261⟩,(R u7 Z1148 7),Z2117,(R u94 Z3188 94)⟩,⟨⟨Z493,Z4056,Z493,Z493⟩,Z1384,(R (R Z2299 u41 41) u61 61),Z3503⟩,⟨⟨(R u7 Z716 7),Z4128,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1605 u127 127),(R (R Z2615 u49 49) u59 59),Z3735⟩,⟨Z892,Z1869,(R u63 Z2811 63),Z3916⟩⟩⟩,⟨⟨⟨⟨Z35,Z3941,Z35,Z35⟩,Z944,(R u101 Z1932 101),Z2907⟩,⟨⟨(R u7 Z339 7),Z4009,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2200,Z3308⟩,⟨⟨Z546,Z4077,Z546,Z546⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2379,Z3577⟩,⟨⟨Z774,(R Z4153 u114 114),Z774,Z774⟩,(R u101 (R u65 Z1704 65) 101),Z2657,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z996,(R u101 (R u71 Z2000 71) 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R u65 Z428 65),Z4026,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1232,Z2236,Z3341⟩,⟨⟨Z583,(R Z4097 u60 60),Z583,Z583⟩,(R u94 Z1541 94),Z2440,Z3632⟩,⟨Z807,Z1773,(R u37 Z2716 37),Z3875⟩⟩,⟨⟨⟨Z179,(R Z3974 u114 114),Z179,Z179⟩,Z1038,Z2056,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1346,Z2263,Z3436⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,Z1565,Z2485,Z3689⟩,⟨Z865,Z1847,Z2772,Z3901⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3991,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1169 71),Z2145,(R u94 Z3200 94)⟩,⟨⟨Z500,Z4060,Z500,Z500⟩,(R Z1389 u92 92),Z2325,Z3509⟩,⟨⟨(R u71 Z736 71),(R Z4134 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1627 u30 30),Z2623,Z3759⟩,⟨Z904,(R u101 Z1889 101),(R u63 Z2824 63),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3927 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z916 u114 114),(R u101 Z1896 101),Z2869⟩,⟨⟨(R u71 Z319 71),(R Z3996 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1183,Z2161,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,Z1396,Z2342,Z3519⟩,⟨⟨(R u71 Z746 71),Z4140,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1632 u30 30) u64 64),Z2642,Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3946,(R u65 Z63 65),(R u65 Z63 65)⟩,Z958,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z366 71),(R Z4014 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2220,Z3318⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,(R u94 Z1529 94),(R u63 Z2388 63),Z3591⟩,⟨⟨Z785,(R Z4159 u60 60),Z785,Z785⟩,Z1727,Z2678,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1006,Z2028,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z451,(R Z4031 u60 60),Z451,Z451⟩,(R u121 Z1274 121),Z2252,Z3386⟩,⟨⟨(R Z596 u92 92),Z4104,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1546 94),(R Z2459 u64 64),Z3653⟩,⟨(R u1 Z823 1),Z1814,(R u101 Z2740 101),Z3882⟩⟩,⟨⟨⟨Z185,Z3980,Z185,Z185⟩,Z1076,Z2061,(R u121 Z3137 121)⟩,⟨⟨Z483,Z4048,Z483,Z483⟩,(R (R Z1364 u25 25) u59 59),Z2268,Z3446⟩,⟨⟨(R Z678 u30 30),(R Z4121 u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u63 Z1572 63),(R u121 Z2532 121),Z3716⟩,⟨Z876,Z1860,Z2794,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z327 71),Z4001,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1191,(R Z2168 u122 122),Z3301⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,Z1402,Z2362,Z3534⟩,⟨⟨Z758,(R Z4144 u60 60),Z758,Z758⟩,(R u94 Z1648 94),Z2646,Z3782⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z370 71),Z4019,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1221,Z2224,Z3325⟩,⟨⟨Z572,Z4090,Z572,Z572⟩,(R u94 Z1533 94),Z2404,Z3614⟩,⟨⟨Z796,(R Z4165 u60 60),Z796,Z796⟩,Z1749,Z2683,Z3832⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,(R Z1020 u92 92),Z2033,(R u121 Z3039 121)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1288,Z2256,Z3397⟩,⟨⟨Z605,(R Z4108 u114 114),Z605,Z605⟩,Z1555,Z2472,Z3660⟩,⟨(R u65 Z845 65),Z1830,Z2760,Z3886⟩⟩,⟨⟨⟨Z189,Z3984,Z189,Z189⟩,(R u94 Z1119 94),(R u121 Z2102 121),Z3158⟩,⟨⟨Z488,Z4053,Z488,Z488⟩,Z1378,Z2274,Z3469⟩,⟨⟨Z700,Z4125,Z700,Z700⟩,Z1590,(R Z2564 u49 49),Z3722⟩,⟨Z880,Z1866,(R Z2804 u114 114),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3936,(R u65 Z32 65),(R u65 Z32 65)⟩,Z938,(R u37 Z1909 37),Z2898⟩,⟨⟨(R u71 Z332 71),Z4005,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1196,(R (R Z2193 u41 41) u59 59),Z3305⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,Z1411,Z2371,Z3572⟩,⟨⟨Z771,Z4149,Z771,Z771⟩,(R u101 (R u65 Z1692 65) 101),Z2651,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3954 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,Z993,(R u101 (R u71 Z1988 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4023,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1228,Z2230,Z3333⟩,⟨⟨Z577,Z4094,Z577,Z577⟩,(R u94 Z1538 94),(R Z2434 u127 127),Z3618⟩,⟨Z803,(R Z1761 u114 114),Z2693,Z3868⟩⟩,⟨⟨⟨Z163,Z3971,Z163,Z163⟩,Z1025,Z2051,Z3086⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R u94 Z1331 94),Z2260,Z3432⟩,⟨⟨(R Z646 u69 69),Z4112,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u63 Z1562 63),Z2481,Z3668⟩,⟨(R u65 Z856 65),Z1842,Z2768,Z3898⟩⟩,⟨⟨⟨Z263,Z3988,Z263,Z263⟩,(R u7 Z1149 7),Z2135,(R u94 Z3193 94)⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,Z1385,(R u101 Z2304 101),Z3505⟩,⟨⟨(R u7 Z720 7),Z4129,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1606,(R (R Z2616 u49 49) u59 59),Z3756⟩,⟨Z895,Z1870,(R u63 Z2815 63),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3942,(R u1 Z38 1),(R u1 Z38 1)⟩,Z945,(R u101 Z1933 101),Z2908⟩,⟨⟨(R u7 Z341 7),Z4010,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1200,Z2205,Z3309⟩,⟨⟨Z551,Z4079,Z551,Z551⟩,(R u94 Z1475 94),Z2380,Z3578⟩,⟨⟨Z775,(R Z4154 u114 114),Z775,Z775⟩,Z1712,Z2659,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3958,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,Z2011,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z436,Z4027,Z436,Z436⟩,(R u121 Z1265 121),Z2238,Z3351⟩,⟨⟨Z590,(R Z4098 u60 60),Z590,Z590⟩,(R u94 Z1542 94),Z2444,Z3644⟩,⟨Z808,Z1787,(R (R Z2722 u49 49) u61 61),Z3877⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,(R Z1046 u5 5),Z2057,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z479,(R Z4044 u114 114),Z479,Z479⟩,Z1347,Z2264,Z3437⟩,⟨⟨Z653,Z4117,Z653,Z653⟩,(R u63 Z1566 63),Z2486,Z3690⟩,⟨Z868,Z1848,Z2781,Z3902⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3992,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1172 71),Z2147,(R u94 Z3204 94)⟩,⟨⟨Z503,Z4061,Z503,Z503⟩,(R Z1390 u92 92),Z2329,Z3510⟩,⟨⟨(R u71 Z739 71),Z4135,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1628 u30 30) u64 64),Z2624,Z3760⟩,⟨Z907,(R u101 Z1890 101),Z2829,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3928 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,Z917,(R u101 Z1898 101),Z2878⟩,⟨⟨(R u71 Z320 71),Z3997,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,(R Z2164 u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z523,Z4067,Z523,Z523⟩,Z1397,Z2344,Z3524⟩,⟨⟨(R u71 Z748 71),(R Z4141 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1634 94),Z2643,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3947,(R u65 Z64 65),(R u65 Z64 65)⟩,Z961,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z367 71),Z4015,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2221,Z3319⟩,⟨⟨Z569,Z4087,Z569,Z569⟩,(R u94 Z1530 94),(R u63 Z2392 63),Z3593⟩,⟨⟨Z790,Z4160,Z790,Z790⟩,Z1728,Z2680,Z3829⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z1012,Z2029,(R u121 Z3027 121)⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,(R u121 Z1276 121),Z2253,Z3388⟩,⟨⟨(R Z597 u92 92),Z4105,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u94 Z1550 94),(R Z2460 u64 64),Z3654⟩,⟨(R (R Z833 u25 25) u49 49),Z1817,Z2748,Z3883⟩⟩,⟨⟨⟨Z186,Z3981,Z186,Z186⟩,Z1095,(R u121 Z2093 121),(R u121 Z3138 121)⟩,⟨⟨Z485,Z4050,Z485,Z485⟩,(R (R Z1365 u25 25) u59 59),Z2269,Z3449⟩,⟨⟨(R u94 Z690 94),Z4122,(R u94 Z690 94),(R u94 Z690 94)⟩,Z1580,(R Z2537 u114 114),Z3718⟩,⟨Z877,Z1862,Z2795,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3933 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1905,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z328 71),Z4002,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1193,(R Z2169 u122 122),Z3302⟩,⟨⟨Z531,Z4071,Z531,Z531⟩,Z1405,Z2366,Z3563⟩,⟨⟨Z765,Z4145,Z765,Z765⟩,(R Z1657 u92 92),Z2647,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3951,(R u65 Z68 65),(R u65 Z68 65)⟩,Z970,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z386,Z4020,Z386,Z386⟩,Z1225,Z2225,Z3328⟩,⟨⟨Z573,(R Z4091 u114 114),Z573,Z573⟩,(R u94 Z1535 94),Z2409,Z3615⟩,⟨Z797,Z1751,Z2690,Z3854⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,(R Z1021 u92 92),Z2034,(R u121 Z3040 121)⟩,⟨⟨Z467,Z4037,Z467,Z467⟩,(R (R Z1309 u25 25) u30 30),Z2257,Z3401⟩,⟨⟨Z609,Z4109,Z609,Z609⟩,(R u63 Z1557 63),Z2477,Z3661⟩,⟨(R u65 Z847 65),Z1831,Z2764,Z3895⟩⟩,⟨⟨⟨Z190,Z3985,Z190,Z190⟩,Z1125,(R u121 Z2106 121),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z490,Z4054,Z490,Z490⟩,Z1379,(R u37 Z2278 37),Z3477⟩,⟨⟨Z705,(R Z4126 u60 60),Z705,Z705⟩,Z1591,Z2594,Z3724⟩,⟨Z882,Z1867,Z2806,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3939,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R u37 Z1912 37),Z2904⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4007,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,(R (R Z2194 u41 41) u59 59),Z3306⟩,⟨⟨Z541,Z4075,Z541,Z541⟩,(R Z1416 u60 60),Z2372,Z3574⟩,⟨⟨Z772,(R Z4150 u60 60),Z772,Z772⟩,(R u101 (R u65 Z1698 65) 101),Z2653,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3955,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z994,(R u101 (R u71 Z1997 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),Z4024,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1229,Z2232,Z3335⟩,⟨⟨Z579,Z4095,Z579,Z579⟩,(R u94 Z1539 94),Z2435,Z3619⟩,⟨Z805,(R Z1763 u114 114),(R Z2694 u114 114),Z3873⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,Z1028,Z2052,Z3095⟩,⟨⟨Z476,Z4041,Z476,Z476⟩,(R (R Z1338 u92 92) u122 122),Z2261,Z3433⟩,⟨⟨(R Z647 u69 69),Z4114,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u63 Z1563 63),Z2482,Z3670⟩,⟨Z859,Z1843,Z2769,Z3899⟩⟩,⟨⟨⟨Z264,Z3989,Z264,Z264⟩,(R u71 Z1163 71),(R Z2139 u41 41),(R u94 Z3194 94)⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1386,(R u101 Z2316 101),Z3506⟩,⟨⟨(R u7 Z723 7),Z4132,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1611,(R (R Z2618 u49 49) u59 59),Z3757⟩,⟨Z901,(R u37 Z1885 37),(R u63 Z2817 63),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3943,(R u1 Z42 1),(R u1 Z42 1)⟩,Z948,(R u101 Z1934 101),Z2909⟩,⟨⟨Z360,(R Z4011 u114 114),Z360,Z360⟩,Z1201,Z2217,Z3310⟩,⟨⟨Z554,Z4080,Z554,Z554⟩,(R u94 Z1477 94),Z2382,Z3579⟩,⟨⟨Z776,(R (R Z4155 u60 60) u114 114),Z776,Z776⟩,Z1723,Z2660,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3960,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z999,Z2022,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z440,(R Z4028 u114 114),Z440,Z440⟩,(R u121 Z1268 121),Z2241,Z3359⟩,⟨⟨(R Z593 u92 92),Z4099,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1543 94),(R Z2456 u64 64),Z3645⟩,⟨Z810,Z1791,(R u101 Z2729 101),Z3878⟩⟩,⟨⟨⟨Z182,Z3976,Z182,Z182⟩,Z1060,Z2058,(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1349,Z2265,Z3439⟩,⟨⟨Z657,Z4118,Z657,Z657⟩,(R u63 Z1568 63),Z2487,Z3696⟩,⟨Z869,Z1853,Z2783,Z3903⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3993 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1174 71),Z2150,(R Z3205 u122 122)⟩,⟨⟨Z509,(R Z4062 u60 60),Z509,Z509⟩,(R Z1391 u92 92),Z2330,Z3512⟩,⟨⟨(R u71 Z740 71),Z4136,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1629 u30 30) u64 64),Z2630,Z3761⟩,⟨(R Z912 u114 114),(R u101 Z1891 101),(R Z2856 u127 127),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3930,(R u65 Z21 65),(R u65 Z21 65)⟩,Z919,(R u101 Z1899 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3999,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1186,(R Z2166 u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1399,Z2345,Z3528⟩,⟨⟨(R u71 Z749 71),Z4142,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u94 Z1636 94),Z2644,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3948,(R u65 Z65 65),(R u65 Z65 65)⟩,Z964,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z368 71),Z4017,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1217,Z2222,Z3321⟩,⟨⟨Z570,Z4088,Z570,Z570⟩,(R u94 Z1531 94),(R u63 Z2394 63),Z3596⟩,⟨⟨Z791,(R Z4162 u60 60),Z791,Z791⟩,Z1730,Z2681,Z3830⟩⟩,⟨⟨⟨Z155,Z3965,Z155,Z155⟩,(R Z1017 u92 92),Z2030,(R u121 Z3028 121)⟩,⟨⟨Z453,Z4034,Z453,Z453⟩,(R u121 Z1277 121),Z2254,Z3390⟩,⟨⟨(R Z598 u92 92),Z4106,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1553,(R Z2461 u64 64),Z3656⟩,⟨(R u65 Z840 65),Z1818,Z2753,Z3884⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,(R Z1098 u30 30),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨⟨Z486,Z4051,Z486,Z486⟩,(R Z1366 u59 59),Z2270,Z3452⟩,⟨⟨(R u94 Z694 94),Z4123,(R u94 Z694 94),(R u94 Z694 94)⟩,Z1584,Z2560,Z3719⟩,⟨Z878,Z1863,Z2799,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3934 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u37 Z1906 37),Z2888⟩,⟨⟨(R u71 Z330 71),Z4003,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1194,Z2170,Z3303⟩,⟨⟨Z535,Z4072,Z535,Z535⟩,Z1406,Z2367,Z3564⟩,⟨⟨Z768,(R Z4147 u114 114),Z768,Z768⟩,(R u37 (R u1 Z1666 1) 37),Z2648,Z3784⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3952,(R u65 Z69 65),(R u65 Z69 65)⟩,Z991,(R u37 (R u7 Z1973 7) 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),Z4021,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1226,Z2227,Z3331⟩,⟨⟨Z574,(R Z4092 u114 114),Z574,Z574⟩,(R u94 Z1536 94),(R Z2432 u127 127),Z3616⟩,⟨Z801,Z1753,Z2691,Z3861⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,(R Z1022 u92 92),Z2048,(R u121 Z3041 121)⟩,⟨⟨Z469,Z4038,Z469,Z469⟩,(R u94 Z1319 94),Z2258,Z3424⟩,⟨⟨Z618,Z4110,Z618,Z618⟩,Z1559,Z2478,Z3663⟩,⟨(R u65 Z851 65),Z1837,Z2765,Z3896⟩⟩,⟨⟨⟨Z259,Z3986,Z259,Z259⟩,(R u7 Z1132 7),Z2112,Z3187⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,Z1381,(R u37 Z2291 37),Z3500⟩,⟨⟨(R u7 Z707 7),(R Z4127 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1603 u127 127),Z2613,Z3733⟩,⟨Z891,Z1868,(R u63 Z2808 63),Z3915⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3940,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,Z1931,Z2906⟩,⟨⟨Z334,Z4008,Z334,Z334⟩,Z1198,(R Z2195 u59 59),Z3307⟩,⟨⟨Z545,(R Z4076 u60 60),Z545,Z545⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2374,Z3575⟩,⟨⟨Z773,Z4151,Z773,Z773⟩,(R u101 (R u65 Z1703 65) 101),Z2654,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3956,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z995,(R u101 (R u71 Z1999 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u65 Z424 65),Z4025,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1231,Z2234,Z3339⟩,⟨⟨Z581,Z4096,Z581,Z581⟩,(R u94 Z1540 94),Z2439,Z3620⟩,⟨Z806,Z1765,(R Z2696 u114 114),Z3874⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z1032,Z2054,(R Z3099 u122 122)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,Z1341,Z2262,Z3434⟩,⟨⟨(R Z651 u69 69),Z4115,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1564,Z2484,Z3674⟩,⟨Z864,Z1844,Z2771,Z3900⟩⟩,⟨⟨⟨Z266,Z3990,Z266,Z266⟩,(R u71 Z1165 71),Z2144,(R u94 Z3199 94)⟩,⟨⟨Z499,(R Z4059 u114 114),Z499,Z499⟩,(R Z1388 u92 92),(R u101 Z2317 101),Z3508⟩,⟨⟨(R u7 Z725 7),Z4133,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1623,(R Z2619 u59 59),Z3758⟩,⟨Z902,(R u37 (R Z1888 u5 5) 37),(R u63 Z2821 63),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3944,(R u1 Z43 1),(R u1 Z43 1)⟩,Z950,(R u101 Z1936 101),Z2910⟩,⟨⟨(R u71 Z361 71),Z4012,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1202,Z2218,(R Z3311 u127 127)⟩,⟨⟨Z555,Z4082,Z555,Z555⟩,Z1499,Z2383,Z3585⟩,⟨⟨Z777,(R Z4156 u114 114),Z777,Z777⟩,Z1724,Z2663,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3961,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1000,Z2023,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z441,Z4029,Z441,Z441⟩,(R u121 Z1270 121),Z2250,Z3382⟩,⟨⟨Z594,Z4100,Z594,Z594⟩,(R u94 Z1544 94),Z2457,Z3651⟩,⟨Z811,Z1799,(R u101 Z2736 101),Z3880⟩⟩,⟨⟨⟨Z183,(R Z3977 u60 60),Z183,Z183⟩,(R Z1072 u69 69),Z2059,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,Z1358,Z2266,Z3443⟩,⟨⟨Z670,Z4119,Z670,Z670⟩,(R u63 Z1569 63),(R u121 Z2525 121),Z3707⟩,⟨Z871,Z1854,Z2788,Z3904⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3994,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1175 71),Z2154,(R u63 Z3231 63)⟩,⟨⟨Z514,Z4063,Z514,Z514⟩,(R Z1392 u92 92),Z2333,Z3514⟩,⟨⟨(R u71 Z742 71),(R Z4137 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1630 u30 30) u64 64),Z2632,Z3762⟩,⟨(R Z913 u114 114),(R u101 Z1892 101),(R Z2858 u127 127),Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293614 ok2293614)
