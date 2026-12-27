import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 864796144299327646) (lf 136904835899561) (lf 10200743943)) (node (lf 46731190509573) (lf 15906480325) (lf 2023651) (lf 102265856147496)) (node (lf 8265006124671624773784) (lf 53332287234073) (lf 3383707) (lf 126456722931776)) (node (lf 62125695672361) (lf 53332689952801) (lf 3424585) (lf 131956831289446))) (node (node (lf 188423) (lf 55531042054213) (lf 68727060930637) (lf 14227767303)) (node (lf 10330573011789929414664) (lf 62128917192777) (lf 16712130793) (lf 105564659515436)) (node (lf 56628540153895) (lf 136904298930377) (lf 3408153) (lf 16913031292)) (node (lf 1396149973036613654) (lf 15772442787) (lf 3490135) (lf 1396149973036613654))) (node (node (lf 6198790635083801870468) (lf 127008023060679) (lf 139104127590605) (lf 10201096216)) (node (lf 10478164982626875818004) (lf 51132995510293) (lf 141304224653533) (lf 13893025846)) (node (lf 57727112241161) (lf 51133398294557) (lf 3375401) (lf 15034081376)) (node (lf 172627486793770) (lf 13208364209916567142438) (lf 3539301) (lf 172627486793770))) (node (node (lf 1140957193) (lf 8560262142083443769480) (lf 132507192058031) (lf 105563585773596)) (node (lf 18143888220177) (lf 119311441748167) (lf 141303956119745) (lf 117660227125306)) (node (lf 59926672416805) (lf 139103322218653) (lf 3522871) (lf 138552693194836)) (node (lf 1564735) (lf 57731139051561) (lf 3482023) (lf 1564735)))) (node (node (node (lf 1597573) (lf 175926223028256) (lf 136904835670185) (lf 11274616839)) (node (lf 30238650343447) (lf 778319) (lf 1859795) (lf 11274936360)) (node (lf 2617548835) (lf 119311441764505) (lf 3162383) (lf 13422362691)) (node (lf 62126769446953) (lf 12986944727638820388896) (lf 3162443) (lf 138554572243056))) (node (node (lf 1237127) (lf 117111747322053) (lf 132507057873125) (lf 15301927012)) (node (lf 1269787) (lf 101553310987325458780586000) (lf 16712016089) (lf 117659287601196)) (node (lf 88859811084653856798556166) (lf 6376104027) (lf 3522841) (lf 117661166649416)) (node (lf 1499305) (lf 130307766132933) (lf 3293535) (lf 1499305))) (node (node (lf 42334217805837) (lf 1646665) (lf 9298240007368015970476) (lf 116558433779736)) (node (lf 6375612447) (lf 121510599237829) (lf 1153060609606910172) (lf 125356540198966)) (node (lf 10920940888539839889416) (lf 53332555702301) (lf 3506473) (lf 15436734566)) (node (lf 1581243) (lf 9076843046387410583718) (lf 3539303) (lf 1581243))) (node (node (lf 10805715081) (lf 1794253) (lf 62129856946257) (lf 10469629980)) (node (lf 53328528777233) (lf 9076770979996205891734) (lf 3195139) (lf 131953878499386)) (node (lf 11068532859376786243596) (lf 9298167940976811278492) (lf 3522875) (lf 131955757547606)) (node (lf 35738356211743) (lf 136904835916005) (lf 3187075) (lf 35738356211743)))) (node (node (node (lf 1597603) (lf 565315) (lf 16040960235) (lf 12482723847)) (node (lf 118209782145171) (lf 1827023) (lf 827477) (lf 123156577386536)) (node (lf 24741763391523) (lf 119311441666201) (lf 3293455) (lf 14362001475)) (node (lf 8855301943827497320616) (lf 9445746397716005126304) (lf 3178833) (lf 8855301943827497320616))) (node (node (lf 22541666164741) (lf 125908377247941) (lf 130307900350637) (lf 16912449543)) (node (lf 10404368998033204142098) (lf 132505178546321) (lf 16980598971) (lf 131952938975276)) (node (lf 127005875298467) (lf 16846135515) (lf 3326235) (lf 131954818023496)) (node (lf 1581209) (lf 129757741859012) (lf 3408225) (lf 1581209))) (node (node (lf 1302673) (lf 99135164195684672269221896) (lf 7584211047) (lf 126454038577176)) (node (lf 14966579355) (lf 120960574963908) (lf 25636356158) (lf 138550679928886)) (node (lf 32438747504683) (lf 123709890978005) (lf 3375405) (lf 16912449615)) (node (lf 16980074653) (lf 62129454243941) (lf 3244399) (lf 16980074653))) (node (node (lf 1812111379) (lf 5436448837) (lf 13577312604388730732592) (lf 123155772080156)) (node (lf 53330676293657) (lf 53332287348821) (lf 3326211) (lf 13087801408)) (node (lf 16040452263) (lf 6510338135) (lf 3440961) (lf 126458870415456)) (node (lf 34638576148527) (lf 132506789404841) (lf 3416479) (lf 34638576148527)))) (node (node (node (lf 2483200005) (lf 1728707) (lf 1941613) (lf 1597575)) (node (lf 18143619768329) (lf 62127843418185) (lf 16577781975) (lf 16644374568)) (node (lf 55528088969221) (lf 123709622493337) (lf 3211543) (lf 16107724912)) (node (lf 170428463505446) (lf 15772459235) (lf 3391829) (lf 170428463505446))) (node (node (lf 40133852274697) (lf 8412670172895966150788) (lf 132507057823917) (lf 94568200896536)) (node (lf 15944730714125) (lf 14295916691) (lf 208915598770268) (lf 105565330604086)) (node (lf 1384489) (lf 1810525) (lf 3227943) (lf 14228774996)) (node (lf 2039961) (lf 61029808136231) (lf 3514795) (lf 2039961))) (node (node (lf 1695903) (lf 119310502125765) (lf 7449960495) (lf 92369446043676)) (node (lf 18144022470681) (lf 1540282755513507910) (lf 141304224751809) (lf 109963645616186)) (node (lf 129204227498147) (lf 123709890928845) (lf 3408183) (lf 125358553464916)) (node (lf 1417373) (lf 62129454243881) (lf 3375473) (lf 1417373))) (node (node (lf 46730922074131) (lf 5167947789) (lf 8892402629997261095088) (lf 16644276252)) (node (lf 123705863954585) (lf 48934106505241) (lf 3449251) (lf 116561118134336)) (node (lf 35737416622125) (lf 105784551419033653416149022) (lf 3547567) (lf 126459138850916)) (node (lf 4228341791) (lf 136905372803301) (lf 3441023) (lf 4228341791))))) (node (node (node (node (lf 1106053) (lf 1581121) (lf 128108474212521) (lf 10201653272)) (node (lf 1237015) (lf 15906611405) (lf 2023635) (lf 105564391079976)) (node (lf 8265006124671624773776) (lf 123709622509781) (lf 3178761) (lf 131954281152576)) (node (lf 35737416605713) (lf 106389051217826615441096736) (lf 3457353) (lf 16644882534))) (node (node (lf 319495) (lf 46734143692805) (lf 68727060930605) (lf 14228185172)) (node (lf 10330573015638421454856) (lf 53331750363153) (lf 16712130777) (lf 109962706092076)) (node (lf 30239724199971) (lf 8265118743802991411352) (lf 3424537) (lf 13422420040)) (node (lf 12282290327) (lf 1876069) (lf 3539287) (lf 12282290327))) (node (node (lf 24740152582149) (lf 7896134315035445444742) (lf 139104127590573) (lf 109961363914776)) (node (lf 10478164982626875768844) (lf 12544200349672429617172) (lf 17249050861) (lf 116560447045686)) (node (lf 57727112224777) (lf 53332555767885) (lf 3408169) (lf 15301640271)) (node (lf 172627486793754) (lf 9076870068535266394310) (lf 3359079) (lf 172627486793754))) (node (node (lf 5435957261) (lf 8560262142083443753096) (lf 1080995317913600174) (lf 10469531676)) (node (lf 35736342732825) (lf 9076798002144061571270) (lf 1157563659344281792) (lf 123157785346106)) (node (lf 59926403915789) (lf 139103053717709) (lf 3359035) (lf 123159664394326)) (node (lf 35738356244535) (lf 62129453998121) (lf 3539313) (lf 35738356244535)))) (node (node (node (lf 1204359) (lf 1441187619047604256) (lf 1925227) (lf 11275395112)) (node (lf 47830836387863) (lf 909391) (lf 137455464104146) (lf 13892911144)) (node (lf 2885984291) (lf 123709622509769) (lf 3211535) (lf 13423370312)) (node (lf 62125695639569) (lf 141302345490653) (lf 3195211) (lf 16913465468))) (node (node (lf 1368199) (lf 125907840344261) (lf 139104396091627) (lf 16107233392)) (node (lf 32437673631771) (lf 101553901283135817486237712) (lf 1153058410315186392) (lf 123156845821996)) (node (lf 88859811120685952352403462) (lf 6376087579) (lf 3195163) (lf 123158724870216)) (node (lf 1499289) (lf 1062977070778040516) (lf 3318163) (lf 1499289))) (node (node (lf 9887797112474236461060) (lf 57729796874309) (lf 9298226494919463764140) (lf 117657945423896)) (node (lf 2080595991) (lf 990910679573217476) (lf 7449862207) (lf 126456051843126)) (node (lf 10920940892388331929608) (lf 68725987057693) (lf 3522857) (lf 16107823216)) (node (lf 1532077) (lf 9076870068535266164902) (lf 3211625) (lf 1532077))) (node (node (lf 11879456905) (lf 1794255) (lf 13577312605488510992464) (lf 13892812828)) (node (lf 53330676293661) (lf 9076798002144061472918) (lf 3227907) (lf 16644522042)) (node (lf 4228259887) (lf 1826911) (lf 3350935) (lf 16644751446)) (node (lf 4362592311) (lf 128108608659657) (lf 3219847) (lf 4362592311)))) (node (node (node (lf 873787397950718084) (lf 581699) (lf 16846266603) (lf 12483354682)) (node (lf 118209782210711) (lf 1958095) (lf 16712130791) (lf 125355600674856)) (node (lf 55528088969251) (lf 136903762043033) (lf 3326223) (lf 15033172035)) (node (lf 8855301943827363070096) (lf 9445746397715736690848) (lf 3211601) (lf 8855301943827363070096))) (node (node (lf 40133852209157) (lf 125908377182341) (lf 139104127639725) (lf 16912539772)) (node (lf 981886983952629915) (lf 8855378520966094717072) (lf 16846250171) (lf 16644407340)) (node (lf 127005875364007) (lf 14832853147) (lf 3375389) (lf 16644636744)) (node (lf 2040001) (lf 129757943210180) (lf 3440993) (lf 2040001))) (node (node (lf 1433745) (lf 99135754527523827993837576) (lf 62129856897071) (lf 131951596797976)) (node (lf 14966579351) (lf 120960776315076) (lf 210014103650366) (lf 105565599039546)) (node (lf 32438613270563) (lf 139103322218715) (lf 3391789) (lf 16913129596)) (node (lf 1581229) (lf 57731273498697) (lf 3285391) (lf 1581229))) (node (node (lf 1812127763) (lf 6241787981) (lf 141303419363565) (lf 125354795368476)) (node (lf 53330676293649) (lf 48934106603545) (lf 3350935) (lf 109964048269376)) (node (lf 8781505959783715651750) (lf 6510338079) (lf 3473729) (lf 131956428636256)) (node (lf 34638576148511) (lf 136904835915977) (lf 3539325) (lf 34638576148511)))) (node (node (node (lf 78582687194285503361908741) (lf 1859779) (lf 62129722712165) (lf 13422362631)) (node (lf 48929945346057) (lf 44535388905489) (lf 16577781943) (lf 138549740404776)) (node (lf 1368103) (lf 136903762026697) (lf 3277079) (lf 2031683)) (node (lf 170428463505430) (lf 15369789603) (lf 3359063) (lf 170428463505430))) (node (node (lf 40134926082057) (lf 1630279) (lf 139104396091597) (lf 100065759117336)) (node (lf 51129237069845) (lf 14698602707) (lf 141304224768221) (lf 12214362166)) (node (lf 22542605918217) (lf 53332555817045) (lf 3260711) (lf 14362001487)) (node (lf 16711688345) (lf 1612349146718330950) (lf 3539297) (lf 16711688345))) (node (node (lf 1695919) (lf 119311039013063) (lf 7449927727) (lf 94568469331996)) (node (lf 35736342749209) (lf 1540282755513507862) (lf 141304224686305) (lf 12482895930)) (node (lf 129205167022243) (lf 139103322218709) (lf 3424567) (lf 126458065109076)) (node (lf 2072749) (lf 57731273269289) (lf 3408241) (lf 2072749))) (node (node (lf 15944596496389) (lf 14027432133) (lf 9445818464106941382832) (lf 138548935098396)) (node (lf 123705863938201) (lf 53332287332425) (lf 3482023) (lf 117660629778496)) (node (lf 35737416622121) (lf 123710025195735) (lf 3211591) (lf 131956697071716)) (node (lf 4228309039) (lf 132506789388489) (lf 3473791) (lf 4228309039))))) (node (node (node (node (lf 1204357) (lf 1441187619047604256) (lf 136905372803273) (lf 10469212167)) (node (lf 30238247673875) (lf 663631) (lf 2056419) (lf 11274838056)) (node (lf 8265006124671490523280) (lf 119311441764553) (lf 3326217) (lf 16644571200)) (node (lf 62126769446957) (lf 12986944728738600517664) (lf 3490121) (lf 138553901154406))) (node (node (lf 581639) (lf 55530236715013) (lf 62129722466349) (lf 15033171975)) (node (lf 10330573015638421438472) (lf 62127843385361) (lf 17249018089) (lf 13892943916)) (node (lf 56628540137507) (lf 9150593986187843141784) (lf 3473689) (lf 13893173320)) (node (lf 1107989974220062870) (lf 59930162274341) (lf 3211615) (lf 1107989974220062870))) (node (node (lf 24740957921293) (lf 8486430125394151096454) (lf 130307497500845) (lf 10201194520)) (node (lf 14832345243) (lf 121510599237843) (lf 17249050845) (lf 117659958689846)) (node (lf 10920688686960707141640) (lf 53332555767837) (lf 3424553) (lf 15302516836)) (node (lf 1414164371814563866) (lf 9076870068535266394278) (lf 3457383) (lf 1414164371814563866))) (node (node (lf 5435957257) (lf 12175328519692063703106) (lf 1076488969238724782) (lf 13087506460)) (node (lf 53328528777241) (lf 8191327264458147414166) (lf 1157563658807279808) (lf 125356808634426)) (node (lf 11068532859376786292772) (lf 121510330736797) (lf 3391803) (lf 125358687682646)) (node (lf 35738356244511) (lf 13282160193960349040712) (lf 3252619) (lf 35738356244511)))) (node (node (node (lf 1335431) (lf 1441187619047604256) (lf 7315742763) (lf 11543830572)) (node (lf 47832447000599) (lf 1712335) (lf 1024101) (lf 116559507521576)) (node (lf 2886000675) (lf 136904298930391) (lf 3244303) (lf 14227767363)) (node (lf 62126769446929) (lf 9445746397716005191888) (lf 3244363) (lf 62126769446929))) (node (node (lf 1630343) (lf 125908377215173) (lf 132507057873069) (lf 2031623)) (node (lf 32437539397651) (lf 132506252353741) (lf 16980599019) (lf 125355869110316)) (node (lf 127005875314855) (lf 14967087323) (lf 3244315) (lf 125357748158536)) (node (lf 2039991) (lf 129757943210210) (lf 3342687) (lf 2039991))) (node (node (lf 253969) (lf 44535120437257) (lf 1957999) (lf 123155503644696)) (node (lf 6375596059) (lf 120960776315090) (lf 25636487262) (lf 131953610063926)) (node (lf 10920940892388331913224) (lf 51132995575837) (lf 3309867) (lf 2031695)) (node (lf 1532061) (lf 9076870067985174806694) (lf 3228009) (lf 1532061))) (node (node (lf 14027071633) (lf 1925327) (lf 13577312605488510992432) (lf 116558702215196)) (node (lf 35736342700049) (lf 9076798001593970114710) (lf 3252619) (lf 138550948364346)) (node (lf 7449468971) (lf 53332690034775) (lf 3375425) (lf 138552827412566)) (node (lf 4362592303) (lf 128108608659625) (lf 3375485) (lf 4362592303)))) (node (node (node (lf 1089541) (lf 1614019) (lf 16846282987) (lf 12885426183)) (node (lf 6715326495144419672198) (lf 1712209) (lf 16712130775) (lf 126455112319016)) (node (lf 24741763391493) (lf 123709622493385) (lf 3457297) (lf 15301640259)) (node (lf 1499191) (lf 9445746396616225063072) (lf 3342673) (lf 1499191))) (node (node (lf 40134925950981) (lf 7822338331541218279556) (lf 139104396091621) (lf 85772107743256)) (node (lf 1286173) (lf 14430150867) (lf 16846119099) (lf 138550008840236)) (node (lf 6715398561535624495238) (lf 14967070931) (lf 3391773) (lf 138551887888456)) (node (lf 1384601) (lf 1892455) (lf 3473761) (lf 1384601))) (node (node (lf 1695889) (lf 99135754527527676485877768) (lf 7584210991) (lf 16644243480)) (node (lf 8191210140627843104918) (lf 1761367) (lf 141304224751857) (lf 12482797626)) (node (lf 58827831877675) (lf 139103053766869) (lf 3522861) (lf 117661971955796)) (node (lf 1581213) (lf 57731273498665) (lf 3309935) (lf 1581213))) (node (node (lf 115459056910483) (lf 7315529805) (lf 141303419347153) (lf 126454307012636)) (node (lf 87046200935750735069642768) (lf 53332287348809) (lf 3391749) (lf 12885549120)) (node (lf 1450033) (lf 6376087639) (lf 3506497) (lf 16644833376)) (node (lf 4228341815) (lf 136904835915945) (lf 3359103) (lf 4228341815)))) (node (node (node (lf 13221568645) (lf 1613893) (lf 68726792478765) (lf 13422878792)) (node (lf 10330320810210796666888) (lf 62128917192781) (lf 16577650871) (lf 100067101294636)) (node (lf 30239321546787) (lf 119311307448473) (lf 3326231) (lf 2031811)) (node (lf 170427993604118) (lf 15772475619) (lf 3424599) (lf 170427993604118))) (node (node (lf 79791760533807327459983364) (lf 56630687899719) (lf 139104396091565) (lf 102264782405656)) (node (lf 51129505521677) (lf 14430134419) (lf 16980599021) (lf 109963377180726)) (node (lf 57727112241189) (lf 68725987057755) (lf 3309863) (lf 14362992726)) (node (lf 1116998272919339160) (lf 1612349146718330918) (lf 3375461) (lf 1116998272919339160))) (node (node (lf 927837191354318982) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 100066027552796)) (node (lf 53328528793625) (lf 1540279456911376406) (lf 141303956250849) (lf 13893058618)) (node (lf 1417261) (lf 123709890928797) (lf 3473719) (lf 131955623329876)) (node (lf 2072733) (lf 62129454227529) (lf 3441009) (lf 2072733))) (node (node (lf 46731190542357) (lf 14832771277) (lf 9445818463007429755056) (lf 94569274638376)) (node (lf 123705863938193) (lf 53332287332377) (lf 3522821) (lf 123158187999296)) (node (lf 35737416605737) (lf 1008928926708908190) (lf 3342663) (lf 16644866148)) (node (lf 4228309023) (lf 132506789388457) (lf 3506559) (lf 4228309023))))) (node (node (node (node (lf 1335429) (lf 175926223028272) (lf 136905372803241) (lf 10470088732)) (node (lf 47830433718291) (lf 647239) (lf 2056403) (lf 109962437656616)) (node (lf 1335331) (lf 136903762043093) (lf 3178765) (lf 138551351017536)) (node (lf 35737416572945) (lf 12986944728738332016672) (lf 3539273) (lf 16644964464))) (node (node (lf 1122439) (lf 46734412128261) (lf 68726792233005) (lf 15301640199)) (node (lf 10805780617) (lf 62128917192721) (lf 17249018073) (lf 116559775957036)) (node (lf 56628540203047) (lf 1794139) (lf 3490073) (lf 116561655005256)) (node (lf 1581239) (lf 13134568226422339960868) (lf 3277151) (lf 1581239))) (node (node (lf 24740957888517) (lf 8486466157489704943750) (lf 139104127393965) (lf 13892780056)) (node (lf 2214846491) (lf 119311307530437) (lf 16980484317) (lf 123157516910646)) (node (lf 10920940892388331929636) (lf 68725987057741) (lf 3457321) (lf 15435874383)) (node (lf 16845856923) (lf 8781695141208057757862) (lf 3506535) (lf 16845856923))) (node (node (lf 82209907429036952849055752) (lf 1695949) (lf 1974385) (lf 109961632350236)) (node (lf 35736342732817) (lf 9076798002144061571222) (lf 3187075) (lf 126456320278586)) (node (lf 11068532859376786292748) (lf 139103053717661) (lf 3440955) (lf 126458199326806)) (node (lf 4362592315) (lf 132506789404901) (lf 3449251) (lf 4362592315)))) (node (node (node (lf 1597587) (lf 175926222913568) (lf 7449960491) (lf 12214255623)) (node (lf 84023517546408279781031942) (lf 1695943) (lf 1024085) (lf 117659019165736)) (node (lf 124256223805603) (lf 136903762043081) (lf 3260687) (lf 14228676692)) (node (lf 7084346957107568115856) (lf 9445746397716005191840) (lf 3342667) (lf 7084346957107568115856))) (node (node (lf 1122313) (lf 117111478853765) (lf 139104127639781) (lf 2031751)) (node (lf 50031738724379) (lf 132506252353737) (lf 16980599003) (lf 126455380754476)) (node (lf 127005338427555) (lf 14832853203) (lf 3277083) (lf 126457259802696)) (node (lf 1581225) (lf 127558718603460) (lf 3375457) (lf 1581225))) (node (node (lf 9961593105864873607174) (lf 99135754527527676485877828) (lf 7584211051) (lf 125354526933016)) (node (lf 6375596055) (lf 118761551708356) (lf 25636487230) (lf 16644489270)) (node (lf 1400875) (lf 68725718491165) (lf 3326251) (lf 2031823)) (node (lf 2072763) (lf 1908841) (lf 3211631) (lf 2072763))) (node (node (lf 1543675923) (lf 1053962173398220994) (lf 13577312605488242360368) (lf 117658213859356)) (node (lf 53328528744465) (lf 1777753) (lf 3293443) (lf 12885450816)) (node (lf 7449468967) (lf 6510338139) (lf 3408193) (lf 125359358771296)) (node (lf 4362592287) (lf 136905372803303) (lf 3391869) (lf 4362592287)))) (node (node (node (lf 1409392645) (lf 1630403) (lf 9224444023324234498218) (lf 12886007872)) (node (lf 1253401) (lf 53331750395977) (lf 16712130743) (lf 131952670539816)) (node (lf 55528357437477) (lf 136904298930389) (lf 3490065) (lf 15435874371)) (node (lf 34638307581975) (lf 15504023779) (lf 3375445) (lf 34638307581975))) (node (node (lf 22541666230281) (lf 8412634141899923931268) (lf 132507057823949) (lf 92369177608216)) (node (lf 18143888236565) (lf 14698586323) (lf 2072701) (lf 102266795671606)) (node (lf 8486322024707362447494) (lf 16846151899) (lf 3178785) (lf 14227767375)) (node (lf 2039977) (lf 61029942616103) (lf 3490145) (lf 2039977))) (node (node (lf 1433759) (lf 99135754527527676485861384) (lf 7449960551) (lf 138548666662936)) (node (lf 1318945) (lf 52232775720983) (lf 141304224751841) (lf 13087752250)) (node (lf 10994736874783114616866) (lf 121510733455517) (lf 3359031) (lf 123159530176596)) (node (lf 2072769) (lf 62129454243913) (lf 3342703) (lf 2072769))) (node (node (lf 15944596496403) (lf 5436448781) (lf 9445818464107210014928) (lf 131951865233436)) (node (lf 123705863954589) (lf 53332287348761) (lf 3416479) (lf 13893107776)) (node (lf 26941189365801) (lf 6376054815) (lf 3522881) (lf 138553498501216)) (node (lf 4228341807) (lf 128108608430249) (lf 3383707) (lf 4228341807)))) (node (node (node (lf 73735) (lf 55530505183301) (lf 62129722662957) (lf 1695879)) (node (lf 10330573015638421454868) (lf 62127843418129) (lf 17249018103) (lf 102266124582956)) (node (lf 30239724216359) (lf 136903762026649) (lf 3375385) (lf 16912449603)) (node (lf 1396149973036613654) (lf 15504007331) (lf 3473751) (lf 1396149973036613654))) (node (node (lf 79791760605864921497911300) (lf 98531217821735768159698950) (lf 132507057627309) (lf 105563317338136)) (node (lf 51129237020685) (lf 1744981) (lf 16980599005) (lf 12214460470)) (node (lf 57727649128487) (lf 53332555816989) (lf 3326247) (lf 15033172047)) (node (lf 1531963) (lf 1612345848116068390) (lf 3391845) (lf 1531963))) (node (node (lf 1187857) (lf 8560262138234951729288) (lf 132507192090855) (lf 102265050841116)) (node (lf 53330676293663) (lf 12617996333166656798742) (lf 141303956250817) (lf 116560715481146)) (node (lf 26941055131685) (lf 139103322218701) (lf 3506487) (lf 16644735060)) (node (lf 1135012671697289372) (lf 62129454227497) (lf 3457393) (lf 1135012671697289372))) (node (node (lf 46730922074117) (lf 14832738501) (lf 2056439) (lf 100066832859176)) (node (lf 123705863905425) (lf 48933972287513) (lf 3547567) (lf 125357211287616)) (node (lf 26941055115281) (lf 1843297) (lf 3375433) (lf 138553766936676)) (node (lf 864796144299327662) (lf 136904835899593) (lf 3539327) (lf 864796144299327662))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216e072885a90c7087416148618642217e1ff84aa90bb0bfc42dc03b0149216622083ac90af04540a64855823e07c40cc45278b72149a1a9c48507320d4c2644853840a21463cd852281ff11bc127844d04760f3207cc0f901fd213e1f182a104a921361cb849904820fac1e4484b89260fcc080484982420662423c02100460672422c3d50242051a421c12107b60522420c35b062e0b4a2cdc5f70b3520fe11882ca907b0e5c11683eb075d20ee22f839d078520e61bd82bb05c520de0f58206906b0adc16548338f3a17b220ac415091516262148399075508a611482ca89cf139c2c48264820b063415384708203090440a8489079101460808051020920c61298065049d20be3ae84db0ead20b60fa819a905708b41d5446b88a211aa414c39b0759209e2c58264904b1bfc21a870290470d9c15a82cc89e713cc2c7482186e2134240fc40509551f8624482cc8b871f842e1481d88a20ef240dc3970755110e22183ac8a6b17c429a4819886a0eb240bc28104fe132240ac24109320ba2409c493092a091a408c4810759203e11683ae901b085410b825e8b7f17c42df480b856e0b32404c26104be09ec11c44f989f216ca403c5190a5717ac29545538be2154a3d5c7ab0b7d1c3e387801280eb0ae403a46d78dae184c0094805837206d434c47a183ae1bea29dc5d30a75155e3f18206838f13dc3e281c70e4e1244396855710021cbc247873503b61a8c0eb86f3036e1a1c0be81cf0db2078c09087a09003124c1f484aa8aaf128c2ab470b83c61e922abc1c70e4e123c39a81cf0db2077433381d70de6076c35184910e5a1c9438581b9036e06b425486430d0e1af4071817d03c61e94102872f0ada0e5c28083af075a155c140842f097a066c137848b011a0aec39447fb8fb616ba3fcc79d0a811fbe0be86a28fc317dc2ec47d58aae17dc28f47cb809e099428585eb0b15071e0e3855b83661bca0e3c1c709ef06b435e41c7838e1a8c27b81b9036e190c34380e3100205f433382b5039a1ca436c808d03c6066c3f7855689ef071c35181b9036e190c343817d0ab607ac0be87c50f4a0814397856d0ade124c28084f70956155c2df83cf07d20fbc0cd872d0e62023408b841f0e520e9c15a87ad843a0b3a2adc1b90c8612a425183070e5202343d68735039e1b640f1855b04091eb6246872d0faa0da624482c7075d071e0e381db03b2072c33386d903c606e40db86430d0e038c1b483070e52187604682090ab71e7c0cd43698cce038c39a848d0e5a1874385855b059a0b3c3d6827f04661cac1b4801306620e6c3f0848a8ab71f1424182b509561ca41fc808d0e62066c0c4855b0f3608123d6c48d0e5a1c9438582cd0f5a10c41cc83ad07f21f2c39841c7857206cc0dc81b7035a1bcc32186870d7a1fe439a8801038e1a8c0e586d903c61fec28088038ada0822400c0e301e2199c39583170fff0d7416641c782fa123439681c70a0215b40f582048fd70fe425541c783d60ae43fd86d90aae1e940cd872f0106124c1f487eb038e01d23fdc5630aae078c3fd47f9835a1af40db868703661bcc15c81db03ba073c35186670db205f43fc81e3040a15b428085570ac61fee0cd87fb03851ff618b87f68fab083c2b685010fa91fee054808300e91fe607180eb0c861cac18f87f786b60b323fac1210fe707ac3d0c7a1040d1fc62ba85b78b7216da3f7c5010ada081a2f7c5ef0be216c23f6c2b505d11fae30e87250e160e5c1d683af09160a0415a82b7048609bc3e4c41107851f163e287350e66123439681b30de606b435e81b70d0e06e4321849f094a07ac3e485010ada081c104818901e21cc426e872a8fa70f3c3e945db8f52176a3f4c57309f6177c3e947e788da13343f2c7db0bb11f8e2fa84ce8fc3125424b87290d7a1f7e1b887c28f970fa4200872f0d0e11440c484cf0f6f08342fac7b70be915de2bb87cb09a1158627f85608fbb0d1407583848fb717dc2fa47d583d6155c3ea819b060e023439447d98962122a3eac5f50aae07ac0cd84d1010602341b582e70e511f163ea872d09221ccc39384d509ae1364253849f037206dc0d687310e561bcc32186870d7a06240f580f10f8a08323eac7d50e651f5e1cb83ed07891f563ea86bd09aa135c26c84a5093e06e40db87310e561bcc321868703d603c40c4820d0f6e1f223eac1ad0e651f4e228846c8fa30dc41c247cf81c6083a3e6c36b09991f2e27f85fe8f93155c2fa8199099e046c090844d0e5e1f1e1cb83c48f8b15b428085570bea066c2688083011a0dac39482b505cd1f0e0f5808d09a2066c3e0c5f90f7f179c2ad47bd8bf2179c2ce47bb856e122a3dcc0f104191ede2fb856c8f6b0ad4171450385720b3207fc0ff00b900fe027803f0a1217a4281457d8afa144e02784f30a251ece1a583848f630fe43d7c43907591eb61a8835904dd1eae2f8856e8f5317c42f747a78bee170a3d2c17d0f47048410287a183321e7e2b6879d8bee155a3cdc5e70ae11e6606180c1008e02b405587978002013c27485eb0a1513b600084eb89da13aa3cac4ff0aed1666041819a86bf17c42cc435386a60d7c13747938002099427585e50b191e461ad84c881fb155c0cd40f781fa03dc02e478f82420ef2229c08d05ee0b72093c12708a60ef21a4c29d06920e223c6c22d0595) (ReplayFast.packedGroup 6 0x9042e78489057a08642fb812f078622ee1d6841108c522e6071807d02fa083c2b685710402142c052809f006200dc041808d105e1c6c3a686eb0ed6078c38588b30f06041c40a82bd0b5520be0f580e300fa05f410785710a16029401b8031013e15b4100879d11721c7c3a886ed105e22ca45cc07d01c605f410785710a16027c0528037006215b43ce85e5105e1b6c36a85eb10251796071807d02fa083c2b8850b014a00dc018809f0aea16dc2b7835f0ada1e7438585eb105e023445b8089010a22842f284d709560fcc3a38717102522de24984950ecd228603e834507120b0c142821110250a06450865b0cbe19e431a86590cce19ec0be81e30076081c2b685710f3a151442486750e4219dc1f1814d022e19cc020c3e9072e0ebc1d6828100812286450867d0d021a2434286870c6e078c435807d01c615b42b882010a16027c0528033007222cc45ac153038122ce40988a382a20702450c8870cae209c32a488780fa038c43dc87b03c61a7c36c817d0076083c42880a490f708242b685710f3a142c04f80a5006200ec01b87090e4621a62f58813105f04740cc48278c7218f4321817d03c6081c2b685730aea1e7428a85b71092194438c864d068a1c8407583890542194a390c49309aa1c761f784aa8e33124c26b83950956200414a83cf07de193c3298623883e11c22e2c6df0c921a343b0875f0d8619b435385c50c4617c617787370e1a078c43580e302fa15b42b8857511161e7428585450eaa17ac187830d0e4e1d5c01d8523014601ec38785f110251c3e02282a30a111716353866d0d1a19242e286230c4b078c43580e302fa15b42b887a511161e742a2875b0eaa189439386f1905a0664332c0830c57046c2e74625892600ec180875709ae12ac40083cf0eb2186608b814c8b8b1a9c336868d0c92171430c862383661be230cc1e310d6038c0be856d0ae215d43d2888b0f3a142c2a2875b0eaa17ac15e86190e4e205430fc0831059186601d85e90be3047408881448b8b19b432485c5020e06cc37c81e310d6038c0be856d0ae215d43d2888b0f3a142c3ad875509260e7c2f585e90e4e0fcc12088ad079117a639b870d0076029405185e900f6204a2f5c11f033117a60228509052a0a941518757105e0e522f3c48705991796389873f0c4a1e5a2f0c5130b59177e17282e7093209121e5c39909150f1e1e384810795173610a82d0802718ac00945b98c6616e22d5c62f0b5516a630b85a88b8b188c387456b8c0e15aa137c61f04dd085e0168216846b0a3c11a4247851e091a121c28f048509161478244847f0a1c109823e84df18641374011802209ba004c00904dd003e007826e80271c6400945b98e42004a2d5c71d002516a637880128ad719940094217842e004a10cc2190025085610a801289e315ac278453f8ad614fa298c56b0a6114762b5851c8a0b15ac282404f8b56013a000c5ab000116862d585a88b0b17942e645398bca14e22bcc5eb104d13a62f584e889fb17a427e401b8af2006a2a5c5790a9515562bc85548b03179c2c044ef8be213ba2b2c5f10ac914262dc85088b0716e42d045178b721612033c5e100cd14562f085de8a2317842e2450d8bc2160a033c51500cd142628b8066809f144402744fd8a12013a27ac50d009d006e27e801a89df13d400d400189de0002278c4f10001212e45088a290270084443480d87c621a2132c28b04c9202617d887a8bef2034404403f803e00fa1a9c2f30ad1086e10d83528203126408045cf861e212a095c023025504a6011812885570a14155445d851611721bcc28906f100f600f803c847f009411f42a9850a0aa2047c021011d08d610b88128083085411a4027804e0102159c28d056502560148094826f00ac09b4135805604d21bec29106f908de10a823688c70a4c2314247842e091a121c217048511961498464848b085c122458b893209041e14569811a0b6a287c50f009d13a627480008ac704840a4454f87ce0f0a275c5790ad108062fb856283ff02c400084eb0a59015e100805703fd0996132845d0b1617ac2e744f382ae0994279854e91630dac17148af88720eca3ebc37706ea1f2a29bc04f0a1217a429b42eb89321f5a172c2e509060baa456c11b0331174e24c824105d5143e2e9850e914f1b8c1b886e09147228c4534239842a08e2455c24105c522a60aa81c0914f11ec23e8283082209ba452c44d099d09f613f827d04b91f3622687cc9147085410b825c91430a4c146847a913f0e5c1e1489d87f60eaa1b6c36d05b1226e1e187008b3b023407282db09f30e1427c859c91331f540514897877e22563d38540864b0b4416982b50649163e2c782649127028c448c851041d223e1ae831505a522362d983889117078c444c2050f3f1e7c42d4887811202143cb48858236052a42dc08d033514a6180886c8a470c0442d450b8bce148a27fc4ff0a511406285804e81fb140404680fc910715c43df88488a8f0fcc25544fb89f6151a440c04f0b2217a4284487f8f3605322a2c5e70a8921f61f383ac90f701f442d48798fe20e2243bc1e3024221243fc814a90eb0534439c20d0f371e6c2a24871854203c412b820d10df1e6c2c0486d85420e222c6c58d04c921ae071820890d3062401d814d014a219e2a385e10a49219617e80f1013d)) (q (ReplayFast.packedGroup 6 0x18f431a8655044613be0d9863e8447078c0be82070aea16dc177822306420c3c326864b068a03ac3e8422383c605f4103856d0f3a21243288493040217ac2ba85b70fb60bbc321888d0c9a0c3412181990236234201ac081008e088c01a811509dd23463ed84cf089a0f341cb88c98922193a446c1e30c820d140758389070a0a5c15081c1099e0dbc0aa82648f33171439d824b11a1097e08f825e8a4712443be424b919a0bbc467824b06420c3c44688c5068a0dc42ce424b80fa0bbc464824a8a430234463424b85de223418688c5036603941a2807d0c2a1bbc37a86f30076148c28f85210a4a142c3ce853506be13ec2d980c305860e24022824b117e21543cc488d83661bea39dc2ef02fa17dc38d874d0dd619e40f1807d01c6081c2b685710a160294250809e8bef05f417785f706420c3c39d865f0ce219bc078888a8e7705f403e80e3041e15b42b8850b014a027c04686e10e221cec0f184a08bef05f417788870cbe1814331866703c600ec103856d0ae21e7410087db0a16216c337830d0ce203c443d80a300f201fc04480bd8382070c2688153065607fa01fc52d0161006e2e2803f017a17dc446801b0d9e1e860d986b88037006c17f82f305fa1e8446848d98022003c2d547a18f42235c38384e10eed235e26c84d70df91e86465855b8f42235c2ad488d8d0618ae0d986988bef1acc2cbc1b30d4102f631f81b30ca9006e00d80bd11a1050e0a88796817b233405e88cb09b2135c37786f50cc21bf403e834501ca050c2cb83ff11a9050e4638143011a1bea2cbc1f5005e165c3ce84a11059165e2cb85af05860e2410e829504c5128601b80310f3a21a212fc11d1025050e0fa88c7014a020c28f879d109206643158700817b02f433081d70cf502f6465807d11ae11fc11a87a109920234446851f0aa2165c2ec80a1013e00bc20c84a10bee097c1308435043a0a540f882c3030202f4238814302d1235e42f81b311ab124437f48d3883e075c37f412f879e052c090812e8037006c468c70503ae1e2a00dc8cd0036233e0d98660919b06cc369401b8036232e0d98706832f157c2c182dc803701f40cb801b11930234446851f014200ec2ad488d811a05da0cbc07d09b2135c26a86f30dfa1c0c1a280e50a460366150850b1119006e03e87a10956156c01d819701ca036407088c5072a006c463c0a10a3e05de3ce882c80370a541e7817703ea006a459c471114315142ee41f183661c0a0bbc03b0a8215fc45f825504ae084c14382231026047c0bb814a8037008401d807d0f3a08042f588490afa09542c3854b117e07c40238223022a006a0f8c1b30dde1bd445941978f42156c01d84ab079e01f4052851f0a421494285879d04020d7c27d85b3032e23141a2838905860a8c11188bf105a01f41a282c304220e2414288a103e222ca45fc11d022205220cbc07d00760294292850d0a3e1e741e78395052a095c111882d0a1a00ec12a8287042613ec0108089117e07c40cb814b029205fc0888812917f17ac42488be918b06cc37e48bf8a1a09542be817f008a019a3d0c4950f4115f6143857d047d00fe2e2803f0d3a1b3c368867f0c761adc32e88bf05fe0bcc17e86bd0d8a1b1c24a84d7117122fe0be80e3041e15d42db85710a1615bc29a856d0fb601f404f80a5006200ec35e88bf118a23060f388c0918b135c36388c3868a1f42460c4d106d60dc41c786c6917f020c30786bb0d8a125445c84d70d8e0d141c280c106d60dcc03982e7011e0af410c8519020e13a245cc85f0e331244364403f807e1c6432d865f0cf218d432c867b02fa078c17f82f305fa081c333866f0ce215b424a84d70f3a12ac42483f30ce91c66091867d0d0218dc34d869903c621ac17f82f305fa15cc343868f0d22145424a84d70956217c1ca83cf080a1a4c14a8697083e188e0c284708247048c35986b50d3e18e40f1886b05fe0bcc17e856d0d461aa4355879d092a135c424861f89560fcc357412382fa048c32b863d0caa078c103856d0ae61e7428a88490ca21c6432682fb05e2190c378864a824705f407182ff05e60bf410785710a8a040437586ed0db21b84371849509ae12ac42f83f30dca1b9c08b8844820305f4071820f0ae614542b885450ada1f6c3ce82fd05e60bfc0f1870b024604043b5878304820a0430f82e485030dac268410185e604043b686f10f09040617982fd105a22dc041809b025e12ac26b87630ee222b4080412f879e0fcc1ff814d022e1de2091c7330e6a1cac39788b709ae0e5439084ab10020a5439883cf0c461cb201fc281007e196c32f86790c6a19640be81e3040e15b43ce885b109219bc3788674807f0924097867d0d021a2434286370d361a640f1886b00fa038c2b6856f0ae215cc3ce82010a6a142c28a885b013e02943478089092a22e445f88b3007e048c0cc48bf808e030c1a2869109ae217c45ec4910d2522e60c1804500ca030c1a2869109ae0e54255885f055e0f3c34986230d2d04be09786390cae18f432086010c8a19540be81e3040e15b42b985750f3a08043ed85150b6e21242f586510e321c843268653068a03ac1a48389070a07041b9836f099e0a9c20787ca825f01f407188b90d661ad434f81e310d615b42b8879d0a16216c42480a5013e1aa435788b7005e020c1f98721102a) (ReplayFast.packedGroup 6 0x83c446c56d0fb623923d0c7a10de206b435b81db03ba1a7432e817d111a038c03e820f0ada15c43ed850b10ba1af445c849511821b123d0c1ad0f4123960f3882091c703c407186708e33062407887190419181e24a86068c1b006c26a860d11c306b4366460d8036183446fc1ad0d6d237616d88d98b36147a306c4d90036183446bc1ad0d71024e049837d05c5183626b86f10312183424984970d961b1c07888d383ce1edc04c460d8de206b430648cb8eca045c35448c3872e0fa41d647198aea16dc2b885810a16239a306c18909ae1b1c07881e7041a15b42b885750fb6142c2c085b70132183436586bd0e3222ee41086c48e330fcc26a887b0e31221e1e183c902e2118a43dc241072e21341e18171117521c626687bd05b1217e19d83430b1d211e20c844d08d920be0f38827840e1cee2fa80988de306b431d464585460a5c2ad409988a2133a00dc01b0132232c3c546258b02177230fc30f10bd026600d8099119a1baa301c00911c517ee1f983c48133006c04c857c8b5b002446c41c5809e143c2a6852f02ae02c40e2457d83ae1c122adc36f06e61f2a277c03701de0292125c03b07c6053204cc01b013213ba0b1c17f008a05a204cc1f50366076c0b186fd0df202642ad87030496216c42486fb009a1c022adc6a10df20604125885b10921bec2ad8701061a0f8c4008395071e234c14a836b08e21f94268424b8d421efc2fc84d106d6092c1c7416381321a8437c857d02c61c0c2d688490e021c84125c1dd049516b637c855f0f7e149c2fc84d106e2156c40483808ab71bec37c855b061e1bca0b1c6f50dde18540c084a102c515f6072838183ba1982111c011001e00242d4409989b2235c26a86f90c2a1bbc37a86a10e060bf40c084a10132058e1c0885b109220b40cc86fb0e02020c042811b023a173c379803b07c60a84111857d09f61454033814d02c611c22bec2a105fa16d429285fb07122174267833b068601fc2278792870315742af87bf0a1a149c2db85f90c1a134426786f306d60dc422684510df622dc380830f04820fcc47240998942060437a86ef0c2a037407785130702216c424882d033221a437d857d0e02020c04c811b022a173c37983e3109e05342a585868703060437a86ef0aba1efc28a85f909a2133c1b7837107021134228844f0df622dc380858f084a11c41e783e307be1bcc37f8241113d088e01d882d01120bf4434857d00fe0294111884e8943047c22a81990f82133a00dc01b032a04be10181bc82030c34255404d861a1c8200dc01b0ec2195c37684a10d6a013433d873b01c601f4080812e809b02d40268656817b12443bf404d83c617142b6879d10b61f6c026882d0c0613440428089065602c41bc85310b5901360f185c50ada1e742b8850b0fb608043b080f105fa1d4438f86310ec2238403c807f017a013443444a189421d82303c3f30bef0c3c25545e9807606241f188708943078c32b81d90cf6038c03e886b0ada15c43ce850b10b6212442e86f084471434292401b83b6006a091c0010a9a055a00dc1dd0036197c34f86df0c7a038c39d807d024604be417887a8037006c00a800303c604bc26b84d5094218e432486410c02191431a864d0ca6088c2e2812301d615b42ba86030f3a08042db80ad015e06640e08349023a05543c944a189ae128432d86a711ba230c09144a18942078c26a84d70c0e15b43ce884910b61f6c10081c1105a211c0cc815301060214044811b0c4a237c2f487550b9e1d6a097c1e300360054001812f0c72192431a82230b8a048c413856d0f3a212432885f18926151a097c1e3025e196c35380e310d6230c03e81230ada21ec3ce885b109222dc30f44a18bee17c4336412f83c617142b687db04021e740e0882d108e133c2688153010a0224145836b0c4a04bc2fb85f0825f078c2e2856d0f3a212442d88b70ae215140be838f095617a41f9812f0e2e12822f4c0e303c617142b6879d0bd615c4285857511d217a417e88868c4b198c05e45e982fa19b439386250bd123a63ab86710202221a00dc1dd0035239e078860c91cb0f0c24482e28ccb216c0cc819b0cca1b82306c2fd00760f8c150885d04ae0b041c446078b8a1aac35880f103120832301c17d040e070c2b2856e8bcb1e7442445c582fa081a00dc1950b8a006c30686130c0e180c0f1873b0202179444340d981ca0d1417e80d9101121a60fa8869105923760f180e310d615b42b785710aea1e741af850b0b6e2372279c11d015e13ca471c011001e1b5a2b5c011001e15aa378c76d0f0a1bc439a48e1814a027c018803710d1237e03e80e303c621ac2b8850b10ba15b43ce885b109215d42db856f06be135c3e288dd05fa1d8c378877091bb01f4052809f006200dc46e834507120b0c142821110d12376389873f10d11e6601d8301109d006e2e2801b0f321a0433f86590d32234446dc1b30d05234631b807d05de078c071886b0ada15bc2b885750f3a0d7c28585b710b60294347830f061a1a1c3488345071209341614799803617143cc86b30c721a742cb88c38cb601f434f82ef03c6221c4358321061e15c435586a90a1602344324799803617143cc86cf0c7619743d0888d80fa0bbc0be80e3041e15c42ba850b0b6e029401d86bd06420c3c36388c30d891e6600d85c50f32))) (q (q (ReplayFast.packedGroup 6 0x1adc0eb81db0da61a7c0db8681022e04840be88971089005636c80b30dca0f4c10e86eb091a1bb43fe86e30c221b5436d826906aa08dc166801505de0c7c18381ad0c7a1b8435b823d011a114c2d1859f03ae13fc2b0850d0a2207743698831077e0eec32f80f102de049404f885b00ee07a43cb40b38dd61b7405983170366031442082d3120a0d741a883590762077c2188602818b1bac30980b3037218f40db8681036606b435b86dd045a08c436c80c50912120c15a82b70dc2090c301808d05f2065c37383e9065f1f2446141978242034611e8196818b08b436c803b04621b4c18b86dd059a1ff43ff835103be197c301843107320eb446183cf07f21b9c374812103121f3c3cd814a81671bac0d686b70dc6128c0d981b703721b4c340863d01e20cbc11682330db20c0401d88330dae0ae416688130572184c041808d00ea1b8406283330bbe034405948338dd6184c37184a3037218f40db8681065e08b436c803b060208c40d986d301e206b435b86dd073620cc166881301060234370849505d2177c2458245065a12fc40088c3002210a427248138146147c3ce881290670ad43708569811a028c28f859b0ad10cbe25186eb037218f40db8681035a1adc16982cf120a0ce415a832f075e0ec4370891d07d2106404686ed0dce048425c88330339128e37588cd0dd606b435b831f0c7a0c1c370808d0636184c12186d901e20bbc0db84a309521a0401d80a30a3e1e740ce811b02421b9c490c3970791247e041836b0bbd21fe43f820e923b1b74263836307620e6430145698dc2229c2b4491b87fa206248cc5150ae5245e24a83070f69182642d860906a5245626e84ab07de1014122403380661e5a409c1eb0335149609081eb041a0ef42888572824f0624090851f0a4a1e743d384fb024e052c01b88130339244e0d686d08783048442483c1122314442ae490f806201ec052490d82b6043a485c117108a17942a045c987b604841df85c90ac22122484c22d120f0ebc482c489059d240e0ea865e8bb7176c23649018a1616ca47fc6d907e61b9a266c371099905fe01d83db0242210c45f819d029604540bf881291fb124c1e483c311f705c409a4101892a04021cac4dd055e0c841ca440d838601cc0e081c3081a02c4298858e91f301f4071885c832f065c0ce46098b06157a143c285050e182431282548f9f06243e748f783ea23d641087c110b507ce0fa88490f8202620f2c3970f5d031e0f28209018e070a044c08903e505ee0bd81ed040d23ce24d839f02620f12478c1f5099d116622c84ce8e8719c40ec86aa81bb037404480a28e2b032c0e146278e861c5431387ca91df061433e48ed91da13b442bc03110ad23b6088811d028d097e0cc825f033523a607684f4834b069405148db87360ec2468c03102320532084c14d0212052a095c12b029506960d2814a83e707cc0cd489d80f21e4a440c881055121ee22684168b731d4c0088009001e16e2223c0f1041110f621a84c881c300dc07080a4802710f4223874b002200240078012901306040c486a08d1300dc07680a48cb703ac104433b86760e12306c021003e028a1c0c1d707011826142828b08dd14ee13982710585130e0ed81dd0cb512f61428289070d106e24c83eb10f50d2627485a506f107e606781f883ef0a2c14484cc83c70dcc0fc406383ee1154267401b80361a04346869b0d3206b446d867f03c60d2431b86850c121a2420d88d110d615b43ce87db10b61344347836b092a0e3c255869100c61a5c24883f90d25106e0ee8658869318dc34286090d12136426b84d50d061a4434b80f10836018e07882fd03c601f41a2886b0ada15bc2ba879d04021f6c29a85b70332070426884cf01860d241c4816f081e018c2ad441b83c608242b6879d04021f6c41681990382070c11584d1099e0214044816f021a0cac05881290a7614ba115c1e70131006e00d822b0da206b43c543918a7204aa115c01b0c1a08aa19ac4510999096e227841b08d907e60fc84d084571d3c32a875f0986096c3c381d703b6077438286b30cf205f4071807d041e15c4285885d0e660cd424284ad095e12f42d685230456227219ac8ef0991096e26186eb0e9e19543af825b090a12b425785ad03ae077425e87050cf206240f3882f01c601f443587830ae2142c42e87331012148a12dc6cf03ae077433c85230e0a0624071807d09921d3c220842f0b5a23a43828189041e15c4285885d0e6615b43ed88ed072e0fac24582bb066a1dac0f388e5099e1dd4226838f0722096c1e144c38d9e130c0d38704901308ac1f583aa8fcf0f6422887e689871bac32a875f09861e1c26d877503b61acc460856d0ade15c42ba87db0a6a142c2db88e5101221960ee867890130bf4078807d068a202443284ef0182030c1c480ab015a0124155808f0a3a1652477c4350a45130e3af84c30a45229645283c48fcb1f9423644c383121954375875f03b61acc46085710a16130c0ee867901c601f442e873307d623a2476c49b11d1130e26188eb0f060e5c1d648eb831220ba474c82f0f05183600d860d11cf06b436148c183ce1712283c1e710d5139e417875a809705a40b2804b02aa139c28341a58236020c0d242238dee088a2b5c0090ad5024e04982e88f4307b40f784f48c1b006c30687a09173) (ReplayFast.packedGroup 6 0xbd43f24537886e10a42dc40f58a6e03d238ec1eb0da118661f08618887f028c3ea819e84ff125421f871d080a0fe41f782450efe06e40d6800509221d82002c2b50f6a034c13f800501291c7624a84aa887f125440f8495087e1fb43b084ab07f202f221fc4950e3a0912216c43f085a16e2482c905075521f6415822d063a241211ac23510f924361d0890c805700ac01683c683270a3c14983c683230644029819289471264251422584220892322c2890c89167617e859c88ab0a2c22a479780461e5a3ebc2890fad156e144855a8e1f04e400d4093893a024a074c0e90e1d204e1f5881280d31014034487d805a245240ec39710f910ce21a881c802710cc009461f892a187a2d6c74f0b5920c62598830846b00b411a4247805a091a122c02d0489247624083ff101d244611682ce824f023417b812691ff214404f48fb8242034246fc35106b200423e6c75f056a1daa304c3710c1104b6096849b07da2482121c02d048517be1eb84510b3d11f610e83ae81e70a8c0798388844b087c112879288cb11f4232847a8b170c04150858a84ff0b3c166827f046d162e072834b071217bc25c44a38482162c3e682e287a30f4422884a288b707b422d84ce9173073c45c8014919b1c040c286ae914f229c26f84d90f11229e38184d50e0d225e26e84e10e051f061b88352834302340fa81a10f822082232c41108c916761a2859c834307d40d046eb8dd6225c3ab82f70ea9225e17e82f30ec51bae324864d05e2192a335c1cf03ae1bac0f3870488c703c44194239803a08e220ac41508c515ae335856a9123124c1cb83e9065f0cbc443459f847a0bd41b8859e90cf0ad43fbc3030fed212e3a7842f088216b221dc74f087610ac2d6483380760c040524831896212d42dc433f867e0dbc1c2481d87ce206a0f2c3e703c9205e22f839d0789204e1cb884d11f6162a406c2b5060e0b323fdc0f1041d0a063ed82808f97115c3e54797823e04743cb40d1811a0be406847f58b4615840ce406986421374157825d04c20074013806900d60e541c9832d10951fc60788821014613fc2ff47e589a21fec1c247c9856a0c1c24a89170fda034c16687bd865a0df2080c4dd02011e6e04185de8ddb087448246e98fca133a373c14b0ff2067a03cc07900fe13a2312c4710c4a095a372c09908a21f92371c41911851b86249871c8dbf0ce416646db8636207a22ac455089e1f2a36cc20910a2028a235c2a107ae11aa36bc0e50f651b561e8845107751a7e1e8881c8d030dfc27242df89a21ef416f466585420e1a32fc7f1070d184e15a82ca8c230e74245460386aa0b322fbc4050ad117a63f8820c8b930a841f1846e8b830a842e045c7883e11b22a3c4930636151a2e0c2fb071116d62e183ba8b3f0eec2e3858305b115a624a85f68a4b0fa4080450d82fa242a229c189106d0ef60c487f48167062407180b287370f640908451033a24441de43338736203a162c4d70201049e072809e802b1bac22986eb0372005208ac7db1041031611e85c8802b005436f848f0dda1bac24886e5018a06cc36981150dd2049c0d686b7086a1b8c31e80f103b61a7c46187a50dcd049e0d681eb0d6d045631e86eb03661b4c0d686b703d6045437380150dbe1bac0d986d30312031437180f10e32083436c856d0f3a199208ac6eb03661b4c06286e301e20f640c484510a4903163758333002a1b7c37584910dca123c37681b70d02077432f81db0d3e075c36986d50db601f407180c5079e0fa41fc83ff0dce1ba436c82ff11f2203408a8111035a049c35b40c5891e1bb437584d703ba197c0eb86d301c601f40d681010d6e1b84179808d013e147c3ce81eb10b502ce44888f8802b1bac05986e5037218f400a82b50dc206b435b808d036e1a0424686ed03661b4c24181db03ba1a7c32f811702fa038c062835b058a131437184ab05ee0f3c2b4803b0db20fcc37388450f36083a062c0b30dca1bac0db8681091a1bb400a81b30da6076c34f817d022e077432f81b90c7a06b435b82b50dc20adc24384830dba143410e82c7018a1b8c26b84c90956205c20c83cf0c060e9c21585c10dd2152c422824b11fd031624686ed03ba197c07181db0d3e05f408b808d05ee031436c83e1007615a2062c1eb018915a60a688670145143642082d30dc60bbc18f831b01d618f436c83e1007605342a485270146023446f44a38fca133200ac6eb002a114e0db8680802b1bac46f86eb002a0b3c18f863d06361b6401d80b30dca123437682d10ffa1b8c1b3865f01ca0c1c37082ef0ad1005637580b30dca123437687fd002a0c6c16683670cbe06b435b81b70d02233437180eb03d60314199c1b90c79031619980c50dd10cce39086e703b61e9434f40c5831208342b6879d0fb6031404c86e6818b199446f4015843a1bac05986e5091a1bb43fe86e30db2005406282cd0e420ce437483dd035a1adc19984d90da606dc0f581b90d0218f41fac3010bd10cce150849309560fd40d981b90d021b4c31e803b01e20c0412b838903d314342da41978312092a062c6eb060e1b8418f863d01661b9424686ed0ffa06cc45386d30f86237a00ac6eb01661b9424686ed0c261b9c1228015032e031437041978ffa125418382e305d2034c1be40c58db202cc37283d3091a1bb4375823d035a)) (q (ReplayFast.packedGroup 6 0x249218ec6990e820c743db81eb0ebe0e8c32d856d0aea1e743ed85b70d3e1dac26781991092113408d8783020612641cb82fb0b860f9c1e2469f86e21cf218ec7450cf10c463df85f909a10c263ce85990ba50196032838885eb0e5c345841a80830c4418f877506220c7c3828311063e1a640d5804106220afc184831d063e1a7c36781eb10fa1dac39982f50f1521f6188831f0612010415f869f0ed6184607586108bd306242f48664862306e43ba831103721c12403c7530dfd0c4618881b90d310c460dc83110f471b043af431180820bbc3db81eb0ebe19e41a280eb06221dac1b887e48623010433c80eb0ebe1edc0f582ef06221ccc2e187410f461fce0ed86b28f4707ac0be820d0f46155c2b68783089a1e7424c83e7072e1f7645683c48f6f06ac367404180820c7c3ba8041063e1c14020831f0356077434c831f063a1f740f587b70e661e2c06288210f0617fc3ca85c50d66114e22987e9891a1df2229c1e508a61e1a3eec31f0d9d1ede184831f0ed51e3e257821505a11d4e1f480068e9f1e0c3a5c3db0e651d0e2e28742808306e43a24007872e23f400380408e93046c1e346b783d6079c35b47458ebe077436047418a461d7a149c5e705251cf617887dc86ab1d9c4758768865b0d54196410f829e043a39cc3710ecd1c960e586b48e2b08b41fd825c8def0fec43e433b86de0cea36ec48f0ebd1b06247878a8b9b08642e6455b899e116c22b855a8d4b1dcc49a882e8d3f19e418f866c81eb081c104818701e91a2e21a83fb0759197e3ed88210e21037e06f83848c8f10d440e46118cd6076c0e786b3002a05f43db88e48b871dd41a2870501d61e1c0c4856b8bd221b226fc48f0e0d11ee0f38479911a196a206c71508190e7e256861082630e7c098444b88620ec221cc437085216b2203c22f059d0e4e1ac85ac826304c41e44365879608521b1c21510350a461a88290831f032c0c74357842a0eba148c35906060a44004800f042e1ed2137c3030c260856119823104de003c0088214866f0d5c1b285ac805b08bc1694029805200b4174432d86c6088a189c72f05f21d9a172c0f10cbe0822002c2b5000a0ba2149c2d307521322133c2b504cd004e009892a8523004c46f400980260022007c013001d004600980108437004c10d40f9802603e202ec01300b903de00980f6851f0e5c118848b096612d42d6428d8576212a136c35506c616b2135c23b0fd9099e182878c832712b425785ac831f01cc0588807011d04061fc8100822b1e2c3bb830d0ed9024e26e827e80b71e0c3b586cf0f9a1d7c399824100b61ed404983370915040e3c1876b0e6621343be40958eda1e143b087350482245a02dc48904820c143da8093065a1f8202cc1150419004e4a580130e9d0156090869e8027016c009826b04da099c0d986f7031201543a480590ea6077426b81cf0ad61d0436e80eb11a5016600980550e920f640d986f7031209ac136826700b207340e5856b0d4a108c04a87cf128502563f4801280b31b7400980550e9206cc47586f680ab004c0d986f70312016c09c828f04d6016402a826d0522099c04a875303ba135c26281cf0ad6040c3a080eb11721cf448b81b90035025604a893e82eb11b42e1878e80b706b40c7874100b61cf400981b30dee062436081eb12861e7c3dc405b802606cc37b828f0522245c39c805b061e0c4c39286470e3207ac0ba405b892a0a3c14882e3035a06e402d418f851e0a440d681b9031e1cf424a830d00b60b8a0c7c1b90c8e06cc0d686c10dee04e40c7832109521c940c988fb0e91063e00981eb03120a34148839301ae222202dc28f00b20a4402d4115923211ba04ac3e9113d004e3a780131285016e17282bd0129004e3a7874b002613543a9805b127d004e3a780130e960a341498477080e0fbc202868b0e921c9408a873d11f605d60d686c0822b1d3c02d8745051e0a4448b894480b70154009874b051a0a4c3a783f908f2016c23b84df128e063c37b84dd0e8205d41478291093e129c0d687af03721b04244864703d60b8c078820d0e7a04542b640138e9e252c3a580130e8a10e435281ad0d820fe444f8749024211ec216c17d0fe5004e4a5874b002610b40d6844a88f706cc37b444b87de1d24352844b036605f437b444b8d821a940d9890b0ded10b61d1826d04ce112c26a813900b60154146829308f606cc0c74193851e016c14984930786064c1cf813480271d2c1358013091a10b2105c1870415252e4a3868a913f0a3c1498493113d2526071888a921707ac4854947836e1d3a4a2c4910e71250e0dc8646928302140ce493f891a1d12458c5650ab11e86190830d04851b56246875884c70c841f982628bf7124c2fd43358f4e1f6c36a8335047622c21c8c3910f4124f63be893b891a1e2a49cc48d0dfd24de24687788fab16e40f587d4926b1a440c48772926712343bd4931891a1a4a497c48d0edd24b6233892907ba1a4a495c43112550b7e34886870d1e19fc34a863706e208f404682de9257111400849278d221a1c34789270d2922ee45d86c6925324a41ef83e30e5924a63bd83e10e61249e2f78696924b07d40cc492386361e32490c0ef006e028a48ac4290759207e0d986ce8fab1234368451b8a1e146c04745b983d61b222bbc577088d0bd61a580eb06e2) (q (ReplayFast.packedGroup 6 0x171a105c3750ed5078e073820a831b10d410d891a82cb08f422883d70775037e0e78724807f18f40e58638800f001c3ba8007007e06dc348403f800e1dd4003820307e2193401f80df0d5605f42478777039e077400a867111c608142b685710f3a142c47c872b035a1b1c416892512921c2c041811b0a5a1d8a0aac0ed0a01037e0ed831c80cb17142b680438f3a1f6c4448924807f001c0f586c7035a1dd2003c48f00c2001c01f878b03ba0a9c33c403f8086001e030848f036e0194003869b01be077400a81550cb1001e03282fd01e206b4030848f000e111c2b885750a1616dc306807f0676037c00a8155007d037e0e781cd054e19ea032c1ad036e0184247800704060fc415f86570c6e18ec0e788fd03b607742b6863900a21e7408b870f10921844327403f80ca111c2b687db03c615c42a282010f3a1c7c33d86d102ca076441689250d6a070c042813d11da00fa030c1e7002a123c03081cf0f15026e2db84bc80c307ac0f38015035a073c368404b83521a62021c2030b29001e10182bf01360a2424781b7035a1c7400340218042146a003c289013606b4145871f0d361b440c686090eda010c03080070f121c641de87350c0e1e12003c3450cf606b436886090eda1a6c2fb827f09520af434d873500761b4417e80f10e3e1d441068571009615142c084790546210c0a682c104a21e141f0823b000e1dfa030c69b035a1b4403087890312037a030c0f10e3e18c40d686d1031a1d442338061030e012c223418d81e20bf42d785bb0f3a1f6c3ca84ff0f7201fc0b240438512026c27281ad0da21a6c3a886310e3e0a2c07882fd0676063400a81550cf60bd41a180430421012e17e856d0ae21164285807e808705f42e2856d0ade15c43ce82010aa6142c416840d00fe010c02542f582aa19ec23386310e3e018415ec17d0423076435a418d85fa03c404d84e508ce0a240d686d10c621c7c223856d0ae21e743ed850b00fe05940308345039a19ea0b2c187031901fe03f87bc80c30bf410880f107120cec106856d0ae21e743ed854500c201fc0c6803701e60592030c5710a1615bc1af856d0fb603c417e847900c10a2e1f8809b091e195a048c2bd01220b9a144c6c101370fc4145828905ea0e1429781b7013514ee1bc85a10a79026e34880e3035a1b1c0ed86ab02fa0814071807d0ae2142c42e856d0f3a1c4c39f809b0d12243c12f409b81361baa297c1eb098706b4363438585120e1204dc72b0ada15c42a284c30106026c0a2811b024214b62e7877089fb0b7446c80a089df23fc10644c38f3a066a1c2c1dd0ce10bd61448774855717841bc42898516073c155801500ca05561a2807d03ce0a22032c1dd0c0a198c33484c3039e00540f380f105fa08242b685750f3a08043ed85b703c6133c19d81ad0cba20b449280850382070c0b7810d02aa02c4296852f0a6213b4287885f00fe0192155c28b03ba19e433582a7868a01f4144c0f105fa196c03285750b6e03c417e82f505550636144825e81bf0bf4078820d0aea16dc14e833b0ae2142c306856d0fb6063406f83850b820dac1b882a70d0a188a153c7db077a21f43888709054e1c5a23cc0f109de061c42942a7861e0c22032c5710aea142c2db8065014906360c682a710f2083222cc79d04bd0aae17e8389067615b42b785710fb60d7c2858060842303c417a4165829a0514090811d00f2172c24883e480c30bf43068289014a0b0c29d8211049a188c155404382d20594021806102aa054c44e80a4873f0e7c3a042ab8556164c2c8857908b213f217ac3730fc90a2e1f8828b0ca6165417a881885f70dc432542f589aa0bec32681dd0c6a0d1417a42fb8c9a1bac17d85f70c850bd626a82f50c9a180432084b703ba073c47e80510c6a0054387856d0aea03ac23c84c70fb616dc3f2864b099e0e242fb844d052a190c23b80f3052e0fbc2ad865091fb076c103817d0c710a2e1f8864d0b2a0bd414583450de3077431a42f583d61bc2145c59507e2193414586eb05f6190c0db88c90c6e06b431d82f511bf0ef43284611898e1842145c3f1119216541f8828b103306dc31b428b8b2a0fc432684b7027207740ed81cf00a218d431c8015003603ac23c84c50516192c30f86428b2b0fc432a4409881215a2282c5050b29188e267862309a11ef601880a4853b0d0c14e83888c470dcc22a461191861942301c399075915ae15a88151159134e15b860287e306d4020439f87e20e7a229c6cb0d9a1b142f786bc87bb0f7420f82a10c450e7e1cb881881bf0dcc06f428b830a15aa144c28b0512134a020c1b900810c76247877680831dd40dc804085d3125440682cf045a091448b82e901a61ef2020c705037206ac020831d0d321b3c3c5876b03d620842ff87950ac207ac2e286b31092114c3c1431d8d3201043b581dd0c2219e2020c699073e0c7415a804103561b3c0f5862f0f1612343be82cf045a22b42b685c50d66076432d8678915b1e743ed819b0f4b247c26845998b3220521cfc699063a01040d58823056a0b3413687a50f0612641cf47a58cf203ac36781eb0f4a1fca452c48f0df1227e1f483970926221c21788c2911b0664444c11b11491cee39d865a90fb1154267474589aa1faa188c31112491cf603981228d3f090c3a9431d83720c7438245c38242) (ReplayFast.packedGroup 6 0x12ac3258651090208f409083db0f5e18e418e85c48187119c061839704b90316090842c818718ec0f58467031220dc12e856d0aae124c1f4879d089a1f72059c1b9091a193a01ec17d07be20dc01e808b883e045c2b785710ae616fc2a28515074e05341268470810320dc2b687db099e113c26885730a2a15bc3d4879d084612e4238832904e60a940cd80cf0c4d01ce0f5830706360312020c3190081019e24b83488093013432a82a901661b3c247878b039e076c00a86b3009201844024049809a00d43c381cf002a076c35981dd0cf21d3438d862d057e1e0c024839f0d31015e3ce82010fb624940e084cf02de103c02b845d0a7e175a024c035118215b42b7879d04021f6c29a882d124a21540e081c3099e1344067811d081e02b4057845d04ca17442eb834d009213b4289808101ce030a030c8831181017e090884906221e74064403581b601344328073076a019c16a8061009a1b3c003837f03d600d402f808b002a21ac2b6879d04021f6c04481c300c61344057853b00ad022e0398067009a017c34c80db0a4612641cb83ed0fb20a341d6407381b601344328061009a1e0c36781eb006a0d0400a822b0bea21aa033c061009a1b3c06d876b10ca00d404682f303d609f407e851e80c3017c0d6804a80bf017c01a8139012e080c02681bc80bf06b406d8865035a018402f834100ce005424d8007006a21ac206856d0e661f6c120830b09a2133c1b5844d0ba60b8c24481a30799019e24d871b0c5e18b400380350312036c25b8097057e1dac033867906c21c3c06b80f7041a04cc2b687db099e11342918397079a11641e24067806a0bcc0c480e310d601f4277856d0ade15c404587db0a6a0d7c28584d1099e03841ba828508aa0b0c13c80c280bf06b40c48783068220bc00a405d832a0694095853905fd00d601a80db009a219202bc129124900d601a804d04ed00d61a08015009a02cc367874d0e3618b415481890942081c2b6856f0ae61e7410087db0aa6249441681c10386133c08e81f900e6103c0578035010202e405b879709e200042c7854d053e055c03384250276058a01ac04d01661b3c1a0801505520624103856d0fb6133c10081c3015e02a40e0840f029e1e744168073124a12841de86550406015c06d800709221fcc2b687db099e1134268836b03f2020c08e811b0ade0d7c09c874d0e3618bc316846702ba00d40c8810302e60b5c07c80d500ba017c3cb87d7050a089c16144bd8f3a17aa1a0c1cf01b50a161a0834d10f909de13b8698803f0a1400f428b85ee1fc200fc01f051512860fd84a0862307d41884091893a0242098c49b026112a6124892c88f310d429b42358f4208d222cc3eb04850d2624d87828553013432a81eb0f6d09f6071807d013d09de0da865482ab1acc08ac1cb0029036e247804d0f1502f634783bd0d8902ce02681ab0ca9029e06d8154809b06dc00380bd014e0b040268007017a029c26b81cf002a1a5c1538695105e06140ed867c814f22f4026c007017a135c02683210be2029c04b8069022a218430f83ff0902125c22181cf03ba0054059835504ee038c0be888b0d9a23ac3654115817a001c02680a7012e01a40e78015000e135c19085f109221de4475877a814f02f400384d7009a0c842f880a710c21204345849704f9029e003804d06420afc08a80a700d1045605e8007009a073c00a84d7064217c415488eb02290aa60dc865084ef1ac447586ae822b06e4329403d822e05f40f383df083e17142b785710ae6154c2a2851502c605a40a68471008e09dc01e85050551013608a8007017a0134102c4d705820a9c102872f0e620ef427b42c189ae0b02102c4d7054e07740e78015081a02ce33b88eb0ce9013608a8007017a02cc1a481cf002a079c0e7801503ba076c33386a301c605f4102856d0f3a06b435e894910921ca4026872e869302f40e7801503ce12440ee81db0ce61ab407188f902fa214a059c0b30e620624396861b0e1224a408a8007017a0dfc0d686bd03d620dc2b685710f3a08043ed854511a2073c00a8089124a20b4268885b03860474042832b069102ce08a80bd09221dec05981dd0ce5103647c88510a0d0e560d686c8822b06e408a8007017a135c46482c187f210d410d83ac854f0b044004115800e02f426b82bf035a045411c827d8372097201ac56d0fb6133c227856f07c6094401a84250f25097632988df0c7508e6292869e822b06e446440bd800e0a9c247809305aa06e432b869b057e01a439a81ad0da223ec3c2869f0179024e1bf811501261db2053c235055e0c84202825d04c2029c11c827d072903262b680c880d30c8411a80688677072c35440c58c860314325431d8ada1e9c1df42ff81b623a2095c10902550a9e24782a70d360c7419d81ad0da21e240c482070ae21604248877f07d20e5c1a1876d08361cd444882ff07c600ec11d838588fa094a1a1c79f040d0cee0f58912863b123c0dc865685fb230c42383c482530704086812885eb072c33e42c18f42224215ec88507890a9e247869b0f121e141de8912853300ec0a5428b806e00ec44040f5877a1b42064c17b0412032407a428983d6220a01cc0ed0072224a13fc189104d0946374856d0ae608043ed85150386134423880af019a0a9414c8454831b136c0c64211830a))))) (q (q (q (ReplayFast.packedGroup 6 0x344061869c81a306241cb83b50846034410385710f8a155c2a2803b07c6113415e40d1831207ac35e86bf0c1e00ec1f181cd0cba038c3e7887f0ae215cc08885450a2a052c23882a501c102f605e86970d2a19fc22881eb099e17fc3ca8837030a0bd205ec317017a1cc43c086cd024207ac0688769056a051c2f2816581c6200a05ec0bd02ca072c3574165877a072c34e40bd8312108c05e872f0e8e1c5c36583e303d620dc2b685710ae61e742a2851510ae11c4152825e817b108c0c48245077a0f6422887e70d7a11b41b585d9122e1e9c0b280bc83ef0dac48b41e3836e078c040803d03ee00540f3804d0eae1a3407882090ada1e743ed88210eaa12540d686c30252249426788490eba046c226875b07f21f1a0fbc1f7009a1c9c3ab868d035a1b0c3868737088e15b42b885750f3a142c0e586a703f2073433641f982fa0c04078803b121e03a412f41f783d6013447341e3810200f40db81ad03c607a6026868c83c7068c26e81010472013439386c30eaa23ec3ad41a3809a1b0c3ae812983120ef4061875a81cf0874309409b83ee1cfc2fe80f10135024e07382d8810302040d1803d012e040c0948081035a04ec11d86d103d60c1c15a87350efe0f84049877701e206d42b88208836b0c0401d85810f5a094a049c73507c200f40f58307056a0b5431980930ffe1e2433d818901c608342b6808b0d6a04540d5c7db0f3a1e944164129810204a40d1c1b70d3504a60408735007a1db4081803b035a1b440d181290eed068e39a876d11f61e1404681eb05f21c7c3a8877f00be1e240c4819187c2081c01c856d0ae21e742a288d104bd05ee0be887e810312340c8810301020ad4183872d0c5200f404b803b035a1b242dc813b02f605343b7417b807a0ad418386290ffe08d4339877b02f61f3a040c103010206460db869281031cb401e803b0eca02043b7812907290206396803d00761d9417c81910ce606b436485b9011a23ec3bc805f0ef624a40ec81890d5a1b9c08f80808323038c0d686c90b72023436c417b915a15b20b9c1890f3221bc3dc41638cba199c338803b0251056e1b6833d09f105661c381e904a9055e348868f0fbe19fa0a6c30101e215dc48f86d8828f1ffc33b405f862e017a09dc307092a001209bc3710aed04ce18082f90ec504a60f5808d0515040e02680ff8daa1d8207dc399122903e61a8839281ef136c21e40eb851e0912073c4cb077503860f6839081af06243b380c30d8903561ad84d710c2120c49140c9890e12cc25a80c7842a0b2a061c1eb072e0fa42498073906e15b43ce87db1119017e26e86e080930e64214882a808313743f5403d8406012401e875f0caa18b43a681ab036a2014367804103d60fc41bf80730f0e02cc3c5848d0efa030c33c835d0ffe0b4c15b82150852073440e801500be1e0a061c75f0406010436783f100e61e1c059878b06fe07ac3a6862d016a030c19c835106b216b420584290dee1ccc06486b303ca072c3c1874f002a048418889250ab215743ce85650a2215b40e183bf03c605ec06380af047a0aaa064c1eb0c5e1c6c2e2856d0ade1e743ed87a909a2133c25c84270332066c424811f01061e0c132856b0415030e367875f0c5e140c16685e705a61f8415b87cd046608b410a82190e6610a4414881d079e1e0c11e80c303be056443d83c08187056c486841702e204da059c4d306b6136c21d85e70f2101ce10186cf07e207ac316871b03120ef43c180730efa0e5c41e873307c602cc3c5835b10ce0b34169876b090608740e781dd106e005433c856d0ae215cc3ce87db0b02145412881990336133c268846902360b5c07f40b3877a1e0c41e873307c60624233820307e207ac25b84e3016619e410380fb06ba15b4140838e8167080c23384b709c606240f5874d0e3620dc2b6856f0ae61e7410087db097a1ea428a84d1099e0dac22780b30842108c35981cb002a24940e084f3038502ce25c847106720a541c6407384061b3c1f881eb091a1e2c1ad82d3043a076c359803f87be045c20f85c50f560e9a01ec1b9036e06b4324863b0c6e07ac01f8657007a193405980c30ca613541fc843511fa204403984aa818702cc0dc803d0c9a00fc32b81b70c6e06b423380c304ba124c44f8397100220f412182b5101a12ec24540b3837200f4326803f0cae06b431d81eb036e18dc059865311fa01cc39082890ca102ce0dc864f007e195c37881b9007e195c01e864d018606b40db863708ce09740c4863b03d603ac10680b303b618e2059c56f0b7e0f7c08b841f01661bb41d340c3837206b40db86370c7607ac17783070636192c32183710bd203ac37840b38ae614542b8854507be062408b808b0422051c321844d023617ea039c0c30ad900f60dc803f0cae06dc31b81ad0c760dfc18b84d706b6076c0e781dd0ffa18e431e8635090612ac01e82930c9d00f60f5850d007a19441f78652807f06b40dc863b03d606dc31b80b30c9a123432780c90ca60fe401f8493072e079431c85c50ada1f6c410864b060e0ad401484a3115900fe326865100e6048406286390f6200fc244831105d20bea064c64d096e18ec0f5820308ce062441b825d09ca15b440080c38fb60c1c410864a816706b40dc863b03d606dc31b83170166030c329806909ba0fe408086431002) (ReplayFast.packedGroup 6 0x17400a81e70e6600f434c803b032a1d34316817d118215b410087db003219e426881c303820cac0c780cd02a200e417783010ffe1dd201cc6d9007203c4155401980ba057410180b503bd005e097802b0f16017400a8733007a1a6401d80d10e9a18b438d876b04860be400b86b3003201be0ec867880331acc01e82f903ce00ec316871b01c621ac36c856d0ae2020c04382010fb6142c2a284cf121e070c0e080a902da103c03a8123020e042c08685ab032e05241198787079e22ba00bc1e702fa23042b6856f0ae208043ed85530f52142c2a284d1099e0ddc1ba844d01ae02fc0e181c102a2005c053852b0162021c03880a0802f1b640528087016207fc2988019002e03ac0b4405d80561a6402e812f005601bc0e586b280df00f4015873301a2044424e80930eea0c040ca80f3007a038c015878b0b8a15d42db85710a1615bc3d4856d0fb60ad416a8733007618bc3a6871b0db20294041806f09a20dac06785df011e0c0c28e877506960cfc07584b8822300ac0df815500561ccc01e876b05f2090c01d878b0e9a18b438d817d0b8a15b42b785710fb6154c3d4850b0a8a13442678375089a035c05f80f3839a19e205fc17d01c6243c44980a5010e13c407584b9069e02fc2c7840f02cd03ae213841d0b1d035e0888109028a0f3c3a4874e80bb00ac34c812f01a207b40f781e100561ccc01e803b032a1e2c3a6809703961acc0be805d0eea03c418087fb112615b42b885750fb6142c2a285b708c601bc06b82d5093a0ad401081a501e61d3c19c828f0649035e399874d0c5a1c6c3b5824306e2035c26686650f06019c2268787072e153a02ec02b01a2072c35981cd0cf2017424e8093856a024c07c80c589660f2a049c303056a184c07580c480bb05f40158733007a1dac17c824301a207b40f0803b0e9a18b4071820f0ada15c42cd87a70a16151404983b5072e126c02e83cf07c60f0c3c3845f075e085415b828e81271ccc3c1874f047a024a097c02b0f450346015893c8187025c0974081822e05ea015c1b70056030c3bb87350c66020401e869b01a2051c00a81e7035a1b440268761060e0ad43e481ab047609142b681730b8a1e240f286b4828f1254101814707d20e5c0268761060e0ad4255848b09ca12cc25a847906c5051e0268761060e07da068c03d0056030c3bb80810eda034400a88f71225034602687610eee1db4121873500760c0407880d10f0a124c1f483970792046c0a386d103d6023421f4147872e0fa42498203033e22440ab881b028e11e20abc231058e20c424540d18eda1cd447d8912818706dc015804d0ec20c5c3198081007a1a6c0d686d103d6034415a849502021e241de8785072e200406187ff002a19ec0a6c1ab02c90346368869b0e6a090c3b688fb0f0a124c1f4839700be0cba062c0c900e500ae0db802a813710dc1d5402b8056078c040803d0406034404d801503ce06b406282b5092a1f24014824507d20e5c40084e503ca0194223856d008619fc35e803b029901960f386c70d22019435540c58406090c0ab80c502b5026e04d82b5092a1f241228397091612cc25a8215059d026e0d682030486026c062c49307d20e5c40083c309ca11cc461409b8266025c04d82df02b204dc09980970136031416f409b8266026c0f581ef03da19fc35e86bb0c1e1b1436386cb007603c406b41f7856a0ba20cfc49707d20e5c40083c309ca11cc22f881b042a051e25a87ba826704cc395813305ee1ca2068c02b03c6020401e83070486051c00a81e7035a055c0ad849307d20e5c1e1844d01a2133c2ff8795088e1d0a0adc1e702b2111c2bb856d06e21e7436288490ecd051e1838243035a03841778097028e0b7c0d68147060e056409b8307035a03163628767018a0cea0acc72b0ec61b1c47d8770828f0bbc183809b048607ac0f781ed0cfe1af435d860f0d8a1b1c01d80f101ae1b2c070c49307d20e5c1e188c306d20ebc208848b096a085206bc371047a0f6c0ad81590b3e0a5c15187ca81a3038c3f1820881870ad424584b301920e2c1484073856a20e41e5826e80830f5c1ec8686805706dc0f18081007a00ac00a81ad03ce01cc33f80410d2e030c34a849307d20e5c021856d106e141c0c2865903b219f2020c31702020104347848310b61ffc3ce81650cb1030e0f38099105e17fc0c287950cfa141c0ec865880e7079c039849307d20e5c02f80c30d9a010c2b685c50a0e1ac40ec86768187062410385710ae6151428a80bd01861af205ec189072e0fa4249803b07c602f2039c1e7062e091403980d10d961e040c488370ada1e74416885b0106035c45b87ec81a323ac0684073862e0fe408080410902120c3d787ff00e5034612286cd0e62048447d831103ee0d5205ec14b02360bf2015c1e3010200f40d683170056017c1fc81010082120424187af0ffe01cc33f868f0cb207ac071861c80e701cc357869d0d4623ec3544073890205f403980c5116e1cbc1898675011a00ec071889280e71af436586c50cba00ec1ed82f9047a038c10785710b020e12015c0bd09260fa41cb81cb005619f434b867f030a07ac039402b862e124c1f483970396034436686b103d605f4103856d0f3a1f6c26884cf06d611341e183c50056090c08d82b50f36067a068c31709260fa40e588010312)) (q (ReplayFast.packedGroup 6 0x62018c03b011d00a6002801700020b54014875f0f9a1fda014c029000a005c0ee8679039e0054399803d006a10343c3818d0d3100a600b800110ce00a2015c1e7015d00060158015000a1dac00b80010eea11ec4324001807a001400b81dd0cf2038c0ed86b3005600540f3803104861dac104856d0fb6000434c80fd031a00ca000c02b002a079c002803d01c608242b687db099e11342b885450a16005c01887330ed60be4121862d0e3600ec0be88f9121e035c36c888b0ebe021c1ad80010a7a01643c380f7090e12b43c740598132018c1f1812a80671b3c3c3812d01321e0a018c01700620014399803d0ed60be43a6862d0e3600ac00a81e703b60774359867901c606a4367808d1116216c0bc81830f7e157c2b385270382070c051809f02a602ac03880328063005c0028733007a1a643be802b002a079c01d81db03ba1acc33c80e3011d00ae0e78016805300143a040198c8a08941274005836e00c40028017005201343468307056a182c02e803d104600640d68659002a053433f402980621254002801700520c1c3a2803d00ba219c00c8015035a1f2412283e9072e110c03284470ada15c42b980430a8a145435e80bd0d9900a6002805d002e00a421a81ad039e076c00a88c3009a1b0c35380610eb500a601e801700620014014805d00e601343ae875703120f8c150817301e2016411d845111221d6a014c4d702020a9c10281ad0eb61d741de86c2800b00a401e801700ba00c40158495012e0134346830700ea1c8412281ad000901d618388230cb21a1c348830101e2125434b84a9054221ac17285710aea0dac2c085b70f6a21b411d833901ce093a015c86703d100a603a8017005200c404583070e4200aa045c075002e00f4049803b009a1d643ab83e101e2076c04086a680eb005c01882c5079e00a41868721007a219c0d6804d03b61c9c0e7875b0d861a9c01d801502fa21da014c03d0062017400b809d039e0054494849500ea0c1c15a88230052022c39586670cb615b40d681ab0d79022e183882311c60ad424a803b01161dcc33b83010cb61b642b8808304d606d2045c3071046022c0b9823b0f91022e0c4803b11c608342b885450296008c3b787130116130a03ac92900e601d401d803503121d64310870d0eae1ee4078830105420fd42b988750bd2016410f83a50a2a0dcc1b7810508a90276018805d002e00f40e78015035a219c026892900e61b0c3ac875d0c421c34045c4a1031200ec41b856d0ae215cc045879d0402151428a882d0382070c468810904b61cf2039c727006a1cc2018c05d002e00f403981cf002a00c40d681dd014101be26a83f909261c84219883b05920854257843c80db121c25684af018d00c6036813300de0fe426a8435035a076c0ee80a5088e02742b6803b006e00c43ce865f0e4621a435e40a58ec619c435586c702fa252204ec8e304121b642b685710aea08043ed850b0b6e133c45d80a5089a023423b81c30ec619bc14a80bb071101be036809d00de02c4394409d8ed21dcc47b88e080df01b412181ad113e01bc053406d8582081412180b9035a077444f806d0d7a1cbc1de873080db0274054818901c601b205cc24300ea2244475875a814f114c363407380ba005c01e81cf002a01cc3438729014e076c3f740b18312029e0d681dd0d7a2524333407380e6029c3478691015f03c447285ff0f2a0822053c1dd007604cc47181ad014e058c23d86d9011a1b1a053c1db0eca023c354409d8d2e1da4366867700760be404680e3113220b2039c07303ba06b4050809d00be02a407180a6815319bc32e88fb0ce9029e104835b062e135c2b687db09a20dac1c6884109a6179c15682370f2210ac00440a18d1e196433f8507011a05dc2b6409d925200ec0d6809d05f219bc3b480e3031221d40ed88ca813b00ec04e87690d9a19dc04680e30db10276494803b03120a1c03680e30cde19cc331865d011a0642036c35b062e135c106856d0fb613441b5838f071a210413d806d056501ce0398093809a1c9a047c17d10e6186203ac04d0eb901ce026868d0eaa00ec17c81dd0cda038c36c808d11cd01be099892702b20ef407887390bd1017600b804f83ce00e60e78014805709143e44019856a0c1c24a84b10fb20e5c12281f706b601ca00bc0d100561ccc00b86cf00720b5400c80db0ebe1f340f5862f0c5a1c6c027856d0ae21e743ed858109a2133c1b5844d033622b40cc808305de0c0c08d816f0eea0bac3c1824508ae02641dc83b705da19143c3824f09020ff423e404f807a111c104877501c6013a00cc02b002e0062027c67906061ffa01cc02b002e1b3c0f5803d0e661dac01c86b301fa15b410480e300dd00e601e874d03d6023417c862d0f86216c1bb85590abe1e743df85650b0615b42fc82dd0412081c267823d01c603b40c281790cf2013c0e685d5002a22a422e4019818600f200bc1a9032a00ac34c805d002a04bc00b80190d6601bc15a82d500561e2c0f38733007a00ec317874d0c5a1c6c071886b0ada15bc2b8857504021f6c3d4850b09a2133c0e181c106d602b405580af02da103c01c82ef0602177c1bc80830b4a169c04e85790a1e02e414d81870a1100e607186d9014a008404780bb0172061c2848519097209d42bc4019825e005c15a82d50056) (ReplayFast.packedGroup 6 0x140108865003e00143ba803d01c600b4015402f85ee1f42015c0050eea008400382bf000200f433581cf041200542b6802b0fb61dac3e6849d09a20dac04882cd04da12fc24583a1080e16aa016c021000e001400083050ed611ec01c4029800a1dd43c3802f004200a401e80e3032a001c15f80010492073c01680150ed6234c24e805a805f00140038001060a1dac014803d01c600b645c8020803f0014010800700020c5400f80b30f0d007e002801f00530624025401f800a00843f980050efa00840e78015007a038c014820d0ada1f6c00080050042001c018831506b60dfc15f862f00c608ac26784d10f06019c226836b0fc2122c01782b906ee007c479802d0b9900c618a835b090e08a40c9402f805e1daa00fc41f01c608242b98515079e0fdc2388699022e00fc43f8271003d00a60278020800f00143af8007004200a400080050ebe00d43c3843509b6086c3454029800a1d02010c021000200c4116800500521dd415f803d00b200cc223856d0fb620843e682ce806700f40028001004200c402c80330d3208b43c580290eea079c00a81cb0d6605f43fd856f0ae61ea428a804d0f0e0fec0e68679069612e420c890480b30084002803d00521dd400083050ed60dc42bb800503ce00540e586b301e60014014877500420004182876b06e20bbc018822d0f1600f4078834b0f6616c43d484b90832108c3c3805787f60eca014c005006200040108315006600a434c80570f0e09fc41e878280af012418a82af07f61c544158057085203e2024c31509120e6407c878c8053079c00a80050f1600c40008021062a00f401481cd0d6619e407180330d3205f4107856f0ae61ea428a804d0f0e0abc1fd871500ae012407c405784ce0162026c42309720ce43c68489107a203c3e987828067100c4844031800a24f2017c7cd115500a60f38114804300143d1401986360ffc4844005836e0004010830f092a0064002803d039e00540f38029035a111c2b6879d0fb600bc15a87c904821344267836b05ce020c41686cb08a21b3426a86da8053080c002803d012e00640ee8051039e00540008021096e1a440148569098a20343874029880a0fcc3528770804306dc0d6800100520c6c00c8005007a073c0ed81dd002a1adc010802b088e028435486c50ada01843b388b707e6151c02184c50fc100860528690803306dc0008021005e0c6c1168019056a0b3a00cc001005e0c6c01083ff003200f401881ad009a015c0198059907a091a02bc91d0db5013636687df0ed100ce116871508ea2412018c001045a0ffc002803d0d221d8c3b988af035a1aac363817d03d60d0a017c04d0d1a00143ab800100520c3c01e81ad0d8607ac22385770ada0dac18485e50eb500a6002803d009a1d543ab87df11cd008601e8001000a040c18d80210eee1a6c0d686d103d6111c2b6879d0fbe1db415a85e50b321e12010c005035a008401e8001000a040c3e48241125e24c424685b90ef21b244418446804300f4497848d0b7204dc3b24019836e0004002820308ce139400c83ff00420c6c48e84aa804300d434681ad02521b0a00cc1b7000a080c23384e5000200f400c85470052005401881ad03b200bc01080330ee223343fd403183ce238c0d68209006600ba014c1cd11c606b43ea82090ada1f6c014802f8d3603d43c24019806a03fa002c0050002006426b854706b60354190803d012e06dc0d681dd039e076c00b80150d6e00bc3c086970d9a19dc35880e30e1500be10180210d5e1de434a86cb119a19d44a4803f01ce1d9a010c8eb11de20ba00cc005000200641ff83211211006601e80970002005c0178019004200540f3803d00020afc12480310d6a076433d85070ada1f6c11581b7035a1a6c368818909a225241b58094806306dc01840338ada1f6c1158936806300c424686ad03b219ca018c001007a141c2b6879d0fb608ac24686930ef206240d686c9105a24944a480830236173c3b24019804200540f3803d012e000400b820302ba077c447821d036e00bc0c282070ada15bc2df80190efe1a6c20f83df022e0e9a010c1cd004219cc246867a8043072c01e80e30042037c24686ac804300f404b8001002e0084017c9330f1100860db8020805312342dc80990ef100860008185041e15cc28a856f0b7e15b400c877f0d36107c1ef8117010211c410883a7005e0a54228821d04c61e1200cc7db0f3a00f40008321091a06b42dc86c90132134442d877906d60c243b2400580020c8401e80970032005400b800503b6135c02686a70be21d740c284e68033073c002c103000200f404b81ad009a001400bc1b700d100160d181b70d19000601e80050e6600a43ba801700020b543a6871b039e19ac0ed81dd002a1acc33c801900620ad432d856d0f3a1f6c010869903521b3c492882d09a2133c08d808306d611341758783048a1cec17687870902246a010c65b0ada080401985710a161e742ba830101e200ec0be8833121e03a4449807710d20082019c0ab0385008645180208063001401480070ebd0066002801703ba19e40ed86b3039e0054335803d0e6600a43ba830101e21d34316871b0efa196c018856d0ae215cc2ba86990b0214542db833f07ba06a436787db099e13443ce830100ae249441683d308b60ee422b8125010a))) (q (q (ReplayFast.packedGroup 6 0x27640b80568137151c02b40999186015a04ac41b00ad024e3038056812320f402b408f909a015a045c81500ad02264008056810f090402b408588c2015a040c45f00ad01fe1f4805680f3126402b40758926015a039c3eb00ad01c61e3805680df0f1402b406d8792015a035c3c300ad01a61ce805680cb0e5c02b405f876a091a02ec3e700ad016e01d856280b30e64225405780ae06cc3c1405780021c02009c01311b5014e00b8704809f070c0e080ab015a050a01fc4510b6a11b2014c03f00520d6c26b806d0992110421783a9098e20d41114029807e10041ff8028807f00fc0db804f005100fe407848907320cb44914029807e005c2338683113e00a4121403f8de61bf400b8701048a17bc02c403383ea06aa014c6fd0de60fc431f8301002e0c1c15a84670c2e00ec46b80330f921b4c11d884f0b0216cc01f866103a21394014403f81ca1b7c2944039888a10c4111401780ba005a01ac5ef0de500a600b82a107c604e401a80390f3216042ee80290d422024010803f08e21b8c3804029860200ec00b80390f32161c27f80dd0b0216cc2bf87db04021e7401486fb0c2e185437a86ef02ba072c36981f5006620b442a8925099e134437c8085023a113c1b780d9038a03bc03f829d0f2500e601a801700521bec180837f007604e40ca82490c2a1bbc11d87c90df200e4380823f0ea615ec37f80210232044c0e584e900f21b4c04288c680730f8c09081f30da6072c3508809007e228400e4035802e00a437d82a106fe0f8c09c8195049200d43508809049615242a285170bba1e642e484710476114420f87c9100e1c0201ac01700521bec0ca8301054200ec1f181390492185c30a86f502ba072c36981f30e0200cc37c80d9006a1e6412b823b0442201a01ac4a103ea15fc2c3879d04021f6c2a5882d0112249426784d10496021408e844f06de062c0e2403383ea0dfc12487c9060e0ad411d803880530654180803b011a00a401984ff0da6028c0728060802f1c0c0db8683037206b431f86b900a61bcc00b80350df201a437d88fb0e02017c37e86830d7223dc369806106e2023417c803b01ca2374051403591aa005e0d681b70d0606e431f80530e060fe400b80350e02016c02b86f880b70c5c18386fd048601bc070805b0e0d014e38186b9080a005c187831b06421bec37c86fd00d6014a02bc8d5006a1c04381864709bd014e3e086b8806b005c0d686b9037218fc02986f311f61bec18686fd006a1be4177805706be1244247870707020d1403e886300c9015e35c81b90c7e1bcc09086f50dde15642a18849003a05ac0bf86a1039607d43694053835a1ae409081b90c7e005c18d8321061e1be437e86fb006200f633081dd09bd00c6046803d0a3e1e740ce401d87b60a6200bc1b900ba1c0c31f80170de61b8402b40178e06005c31f805d0e061bf400e81ad036e1b842fb84ab0d721a0c38086fb048e120c1b88121011a098414a80310df21fd41a9403185ee02341b88031059a1bfc016833906ce19840728383039e16bc013c1770da5007637e863f00ba1c0c0d681b70dc217dc25586b90df6120c1b8808d05ee014c013801d059e1be416d806b891e168c38384ff007a0e02029c06b00a60ac4232405789561c0424a84970df61ae447d805680d304ec18386e10489019638186ff104a0fe41d9406391ee1b4a030c1cd0cc10176453893900ba129c018405d914a229a02dc3f10c7e1b4c01986fb091a0c1c01886fe80af06dc341403391ee1ae2018c1b70d0600c401984a50e0e229c02b82cd0982180c1964031836e1a0c01881b90c7e00640d688010de6091435c870111f601663e486fa8067127c019405780621bf40dc863f09120adc15a86fb05ee129448483af075a1bcc10e8215083210c401d82a107c620243124033896e00c427283f9035a06dc35c868300ae241c01881b90c7e08b410a86f3056e0b341988033072e1eea019c70105d200ca02bc3f901f500c60dc863f035a06dc35c86830062015c24f84a500b2122415b82b50df624241d783ad0de6090c10a841111f6226a02cc2cd059e0d4410a83650732104c1d64057806206dc34181ad0d7206e431f801910021bcc380824511f61bec24a8101101a0ad441c81f106b207cc11180c50da5013e26b87fd06b6120c14984aa806306dc34181ad0d7206e431f86ff0062013c24382b50df6023449c870709ae21043c881cf03b6087420c86d300420e9c0bb85bc809f1ff449c8706809b108c25c404b8966122a024c4eb0ac206640e0811b021d00fe150846b08a20584237403d80fa049a01cc1ab0afe1e6201ac31f060e18fc019c8fb0df500c61f083d507be1bcc38088970a8d00b6246870680570c1c121402985ee0dc42d182db011a235a010c6ff0d42045c341401f842a026a003c28308910006002801f0d9e07ac01e8007057e008400081cf002a00a4136835b097e131c3ba87df088e1dac3e6856d060a1e7410087db105a070426784d10106053c226836b0056105a014c005003e1b3c01e8007057e000401487750fbe1dac3e68305059900ae24082e68053001c002801f0d9e00840e7801503ba19e40f5803d0a0e15b43ce885b10ce1daa00fc001000a0084003801f005608b40ee8679005210d402b402b845a0d6c18a80490f1a0adc42583b0803f) (ReplayFast.packedGroup 6 0x71a008c73307c61e1a007c02b079e02ac3a580ff01561d2c000846700a6003c03380610d9e004405586cf0e6606c432a82f9007602340e48015124a1484022855f0a4e028c0ea80b70199003e01580ab08720adc20c874b00ca00042338053001e0f3c01c8243091612d419880150166069c36781d5008603342f68100807301940358085089a01b40558439034e0adc05581390d9e04d424584b5002a01242ff88f0805724a4055873307c21df2007c0ef007200ac0078788807304e41ed80410e6100ae0778001079e019407f842f00720f8c3c388a7005500e63998039005701d401580a481df02ac075878a81db035441f40eb815602f2073c17d01ce1c0a002c1ad03660012074c2b5060a2442009c22d0116004a067c62b00021a0a023c0c5008d033633c8001119d02fe19a85d8815f11441ec81748157119c0d980ae8107000435c40398de6136439a40038366000400186f9017e137a001c0bf019a000a017c0e5005e240409340038366000401c800301d21982001c10d01ca1c1c1a5801708ce1a0400a81b9035a1ae40db800511ee07cc37d809b056a0c1c37980030b5e14a2006c00d059900e600081b3017e1c1c45281b3007202fc3834039836600e40638083036606b435c81b70d06005c044809983e6026201cc0390133033400a4039836e033c00080af035a1ae434181f3094e129406280cf00021c1c0d686b9010601d403280990086106401c85ed0972123c19c880b01ed020e2468082800f05740034039807202aa010c15d004103a60ec80aa81cf057440440cd839602aa065c1d3015502c649080b08027004c05540bf83b602aa050c1810b8d01e60d68078811f10641d8407d81861e3202cc0590155018623f848100ea00cc3b54011802206cc030407981f60222030c011015e01e409080110282046c23383df07c6020c077823b00021bcc04786fb011a024437c82f309fa0b7403e85a30ac220b40304079802201e4000810c8107000437f4079802201e405081bb0ca60f7c1f1864f0032190a03cc0a10022000403c86530376005a03cc0a10242004408d819507be0f8c05f808300f206ec327407980ea01bc22681bb01de08ec3248643012a01e43254083819e06ec3278083011102fe000810d002102860088467014202be0008016814306cc00840838272033405f80c70152190c1f0864e80f30dc41788870808b07d441688b10385004600880238efa02f449d401182420284008878707c61ccc048848f01f10046008801500020724382401181960284008812100461e74416800100f21c12011c0cb01420044090806500021c1409f813d079e008c2a887af015601e441685590aca01140b4841901fd01160fa80010e0a1c6c02280e680f3020c074876b00f20aec05782e701b21b72074c08d00e1032e23380a100220c9c090806507460004382871b028204fc09e83cf023e008c3d780ab0392005406580e783aa19e2065c1f50696043c075841d084e039c1328585099e17fc2fe856109d60f94074882d0386032c076410f83ea12e42f685f3040215540228168814302f43c54011802202763af80010e0a02060eb86c080e306c432a4011879e048408d80110f0e024421c80a1042a02740408079048601c2008c3e301221cca007c3e30e6900260088009001e085a081c4950205034e08b83e103020a84069410d837218fa083c1f5038103be03a807f020d02c6077819c806f11441ec812108460604058846d03f607f42ec85e30f3a152c4a0803682170364001410986021952069c41f1166092a034c4d300f201a2060c2b501670364166408b81860302043c0e1016501a615a830500d1003600682d280bf035c061809100be1c52034c0870116034c3da404b80d2012a055c0ab0d65041e03280dd80d60294208809881a7034c06e40ab8002165a027c07f0141011e05f80aa808b011c022804e820b06bc34c410380021bea027c8b5009d04061a584b8801b0ae4117800c80c304040e480608203240c36940ff80ca0eb207ec1cf03ae1b4a037c07f00ca01ba07dc0cd017e02a207cc0010df206cc3af40f780021be202dc12100b61fe40cc40cd817e033412140f581f60d5a060c2b701b61e32056c0ad00ee0302079c067091500160de80050d0502f60eb80010e0900de05e8036809f02f402740eb817a03aa078c0bd0f2503be05e879681db02f428940e7817a1632071c1a70d9d038600084af095a121407081af0e0a088c200885881c303840eb84b1002a000425784ad0e0a088c34186b9002e11040f9809881c300040d381ad0e0902f605e81b30e99016e1ed805a803f09a400f40df86fe0c8a028c37f00a103761bf837c815f0dec05740db86a202ba06cc303015d035e15780ae81ab0d6405740d186b602ba067c4e1015d033618680ae818f0c5c05740c589ae02ba061c315015d02fe19080ae817b000437a402b813600ac25540bb852e0d1c1c4404983ea0122021c1f5008502be0578774806f23b40a5803709e902e608d806c8167019424540b187b2108c0c086e4815f00044624033856a01e42454003800600ca006c0030431002e032807f075d000e001800d001600042d481b30c5d015e07080568087010c02b40ab8be2015a054c75300ad029e0988056814b221c02b40a19036015a04fc81300ad)) (q (ReplayFast.packedGroup 5 0x6b435c80030156039c00d8707002e108c003800b01ee092424686ff00fe019402f8243056a03b401086d3008607d42a086e90296113408d80408043002c07b82b500ca001c025803304460cc4064400780361c1c49c8021000e009c2d44021801603dc183831b0486008403f80c7063e18fc37d80a70d72015c03140078042002c07b801b0466001a013c02100fe01d400580f7060e0c6c121806500d601b40b880ab05721052003c00300ea0c1c18d8243015601fc0328369009e01ac1688411000d008600580f7018e0c1c37d8017063600d200dc00b01ee005c086801b0052038418d8307018e1bcc37d82430bde01d403f806506d201b43ec80f302361b4c0d086b88037043400d80c50042005c37f8003036e034c341402180360314086800b01ee1bcc18d8021035a1ae401380690df5009e47b80fc8043006c06286ff000606e400b80ab0042001420f80e707a1008600b8451001603dc18d80030df6040c15a81b70d0602fc024401b8dfe000c0dc800b01ee005c055801b0de6026c0d686b9004e1bec20480050042039c02a88951089009e0d686b9021a023400580f7035a1ae404d81b9002e0e6c002401b8dfe0434001800b01ee005c0db868300361bec06980d11019006e08681b70d0600ec00180ab01ce06b430c86b90a82073c0468026801700f4023806711aa019403f8075021a06e415f8051091e1c1c0e781b7003601bc04481ad01261ae437d800b0062096405c406f80ea06e438381cf003602240d680df01520b84043401b898a006a023c8d500ce0afc02380c509bd019e00b81b70d06123c38380fd03e6235a02fc06500fe01d405580dc80a302d4028405383aa0332024c3df0141011e0db8078800b06dc002404180ea01ba01cc73301561cc200fc6550156194a004c08b018608b406b83fb0e2a1624004801f091203b2007c0390082003c3a04041815606cc01c80010e060f7c37f4039800200e402080ab03660042020c00f013900e6007800100721c14040875e807300e40558095000206cc00786f90072010402384de808306cc00086fb037218fc00786f9091e1c1c1b881ad010623dc2ce801503a2033201cc3d90002014c0d983d90002014c0eb878b0dba003e00083cf001e00e4382804107aa0f643be8787045a16240d881d70caa1e2c074876b00be24241b482d1008a0cdc06640458e3600bc0714041807201043c5800f01221fa2020c001007215f2017c34b06e20bdc046802f11ea1b5c03d807703fa16bc2dd879d09fe02c201cc0ab000207c4007800107be06cc015c0190dfd004638183e30de5003e0078011000207c4007801107c6) (q (ReplayFast.packedGroup 4 0x14c3b58655008a1a62003c78b00321b72000c00b036602f43c586dd00021c6c05e80010016069c003401981d20062009c013003100a602c8018804f023c00c402380fa0062010c08b0031006e4848018801f08b400c4007801601c43c5800b020a006402986cf057e032c0e48015001e0244399801b0f9a1dac00c80d901221b3c060800706720084026810b0bd9008600c80650f0e017407a400f80321b3c0078139005e1dac03080210e6601cc199809e804300641a580e503ea18b404b806502121f941b78021008601743c384230b15008601d834b01ca147c29985410b5e17b448780ad117e02ec25c841d01e1006e0fa803b05f20234290885b0ab2157c2b28527038602dc05140198002008a002c1b30f15000600081b30009005e0d780ce80231b3c05586cc80170004002c0050e09002607580ab00121e2c05587e8800f036c405400583720014086800300361c1c00b86ef0c2a001c03a8497006e1ae2003c007035a1ae400180ab01ce006c3838017084602ba003c00b01ee005c055800700220f7c0154007801603dc00380210dfe01fc0328019000602ac073801b0e0e005c211810d0de600ec150830108fa1892010c01b0059001e00d8707021a002c07b800700760082003c01b0e0e002c07b800700431bcc0488938800f) (ReplayFast.packedGroup 3 0xb034e00040eb8004800306c440f8001002e002404c8001000604841ec84510846060423685e30a9606cc00e86548007000400387090c36000c32140098362005c008801f0196001c01c81c90002048400a85c303ea15642ae805b0aca13ec083815f0039000e01b80030e65001e0eb81b30f1606c436e8001020a001c061801b079e0024010800f001a0ce406a878708a200a4211802a801b000400381050186006c1e7800f0046003424480130032009c0c0803f004a084c32a803701c500ae02681810bb500a601485ac803300243c34007836606c43c581af000e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  intro h58 h60 h63 h64 h90 h92 h94 h122
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1602 u127 127),Z2688,Z3895⟩,⟨Z458,(R u101 Z1937 101),(R u121 Z2936 121),Z3983⟩,⟨Z807,Z2241,Z3341,Z4074⟩,⟨Z1195,Z2444,Z3654,Z4158⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1726,Z2767,Z3921⟩,⟨(R Z570 u28 28),Z2028,(R u92 Z3087 92),Z4002⟩,⟨Z926,Z2266,Z3433,Z4100⟩,⟨(R (R Z1367 u25 25) u59 59),(R u121 Z2532 121),Z3722,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨Z188,Z1799,Z2796,Z3946⟩,⟨(R Z675 u30 30),Z2135,Z3198,Z4040⟩,⟨Z980,Z2336,Z3508,Z4119⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2619 u59 59),Z3783,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z1869,Z2839,Z3965⟩,⟨Z769,Z2198,Z3309,Z4057⟩,⟨Z1089,Z2371,Z3579,Z4138⟩,⟨Z1553,Z2663,Z3830,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2693,Z3899⟩,⟨Z499,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121),Z3988⟩,⟨(R u1 Z814 1),Z2253,Z3382,Z4079⟩,⟨Z1200,(R Z2461 u64 64),Z3661,Z4163⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1749,Z2780,Z3928⟩,⟨Z599,Z2033,(R u92 Z3098 92),Z4009⟩,⟨Z940,(R u37 Z2278 37),Z3439,Z4106⟩,⟨(R u92 (R u90 Z1422 90) 92),Z2579,Z3755,(R u92 (R u90 Z1422 90) 92)⟩⟩,⟨⟨Z267,Z1818,Z2803,Z3951⟩,⟨(R u7 Z714 7),Z2154,(R Z3205 u122 122),Z4044⟩,⟨(R Z994 u28 28),Z2344,Z3514,Z4123⟩,⟨(R u94 (R u90 Z1527 90) 94),Z2644,Z3792,(R u94 (R u90 Z1527 90) 94)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 Z1891 101),Z2862,Z3969⟩,⟨Z773,Z2220,Z3319,Z4061⟩,⟨(R Z1102 u30 30),Z2379,Z3596,Z4143⟩,⟨Z1559,Z2675,Z3866,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u37 (R u1 Z1666 1) 37),(R u101 Z2729 101),Z3907⟩,⟨Z535,(R u101 (R u71 Z1999 71) 101),(R u58 (R u57 Z2954 57) 58),Z3992⟩,⟨Z865,Z2258,Z3388,Z4087⟩,⟨Z1230,Z2485,Z3689,Z1230⟩⟩,⟨⟨Z155,Z1755,Z2786,Z3935⟩,⟨(R Z621 u5 5),Z2056,(R u121 Z3138 121),Z4013⟩,⟨Z958,(R u101 Z2310 101),Z3449,Z4110⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z2592 u82 82) u122 122),Z3759,(R u92 (R u90 Z1432 90) 92)⟩⟩,⟨⟨(R u71 Z320 71),Z1840,(R u63 Z2811 63),Z3955⟩,⟨(R u71 Z746 71),(R (R Z2168 u74 74) u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4048⟩,⟨Z1025,Z2356,Z3527,Z4128⟩,⟨(R u94 Z1536 94),Z2648,Z3821,(R u94 Z1536 94)⟩⟩,⟨⟨(R u1 Z392 1),(R u37 Z1906 37),(R Z2885 u64 64),Z3973⟩,⟨Z777,Z2224,Z3327,Z4066⟩,⟨(R u71 Z1174 71),(R u63 Z2388 63),Z3616,Z4148⟩,⟨Z1564,Z2680,Z3875,Z1564⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 (R u65 Z1703 65) 101),Z2753,Z3914⟩,⟨Z551,Z2023,(R u121 Z3039 121),(R Z3996 u60 60)⟩,⟨Z880,Z2262,Z3424,Z4096⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R u121 Z2519 121),Z3708,(R (R (R Z1363 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z159,Z1763,Z2792,Z3941⟩,⟨Z657,(R u121 Z2100 121),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4035⟩,⟨Z970,Z2329,Z3501,Z4115⟩,⟨(R u92 (R u90 Z1436 90) 92),Z2613,Z3763,(R u92 (R u90 Z1436 90) 92)⟩⟩,⟨⟨(R u71 Z331 71),Z1846,(R u63 Z2821 63),Z3960⟩,⟨Z759,(R (R Z2191 u41 41) u59 59),Z3303,Z4053⟩,⟨Z1056,Z2366,Z3574,Z4134⟩,⟨(R u94 (R u90 Z1543 90) 94),Z2654,Z3826,(R u94 (R u90 Z1543 90) 94)⟩⟩,⟨⟨Z444,(R u37 Z1912 37),Z2908,(R Z3977 u60 60)⟩,⟨Z791,Z2232,Z3333,Z4070⟩,⟨Z1184,Z2404,Z3620,Z4153⟩,⟨(R u63 Z1569 63),Z2684,Z3883,(R u63 Z1569 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1606,Z2689,Z3896⟩,⟨Z493,(R u101 Z1939 101),(R u121 Z2937 121),Z3984⟩,⟨Z808,Z2250,Z3351,Z4075⟩,⟨Z1196,Z2457,Z3656,(R Z4159 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1727,Z2768,Z3922⟩,⟨(R Z571 u28 28),Z2029,(R u92 Z3088 92),Z4005⟩,⟨Z928,Z2271,Z3434,Z4103⟩,⟨(R u92 Z1375 92),Z2541,Z3724,(R u92 Z1375 92)⟩⟩,⟨⟨Z259,Z1813,Z2797,Z3948⟩,⟨(R Z678 u30 30),(R Z2139 u41 41),(R u94 Z3199 94),Z4041⟩,⟨Z986,Z2340,Z3509,Z4120⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2641,Z3784,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z1870,(R Z2856 u127 127),Z3966⟩,⟨Z770,Z2217,(R Z3312 u127 127),Z4058⟩,⟨Z1095,Z2372,Z3589,Z4140⟩,⟨Z1554,Z2666,Z3832,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1630 u30 30) u64 64),Z2700,Z3900⟩,⟨Z500,(R u37 (R u7 Z1974 7) 37),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z3989⟩,⟨(R u1 Z817 1),Z2254,Z3384,Z4080⟩,⟨Z1201,Z2464,Z3663,(R Z4165 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1750,Z2781,Z3932⟩,⟨Z602,Z2034,(R Z3099 u122 122),Z4010⟩,⟨Z943,(R u37 Z2291 37),Z3443,Z4107⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z2588 u122 122),Z3756,(R u92 (R u90 Z1423 90) 92)⟩⟩,⟨⟨(R Z269 u5 5),Z1830,Z2804,Z3952⟩,⟨(R u7 Z716 7),(R Z2164 u122 122),(R u63 Z3231 63),Z4045⟩,⟨(R Z995 u28 28),Z2345,Z3515,Z4125⟩,⟨(R u94 (R u90 Z1531 90) 94),Z2645,Z3794,(R u94 (R u90 Z1531 90) 94)⟩⟩,⟨⟨(R u71 Z366 71),(R u101 Z1895 101),(R Z2880 u64 64),Z3970⟩,⟨Z774,Z2221,Z3321,(R Z4062 u60 60)⟩,⟨(R u7 Z1137 7),Z2382,Z3613,(R Z4144 u60 60)⟩,⟨(R u63 Z1560 63),Z2676,Z3868,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1672 1) 37),(R u101 Z2734 101),Z3908⟩,⟨Z538,(R u101 (R u71 Z2000 71) 101),(R u121 Z3027 121),Z3993⟩,⟨Z868,Z2259,Z3390,Z4089⟩,⟨Z1234,Z2486,Z3690,Z1234⟩⟩,⟨⟨Z156,Z1758,Z2788,Z3936⟩,⟨(R Z649 u69 69),Z2060,(R u121 Z3149 121),(R Z4014 u60 60)⟩,⟨Z961,(R u101 Z2311 101),Z3451,(R Z4111 u60 60)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z2593 u82 82) u122 122),Z3760,(R u92 (R u90 Z1433 90) 92)⟩⟩,⟨⟨(R u71 Z321 71),Z1842,Z2813,Z3956⟩,⟨(R u71 Z749 71),(R (R Z2169 u74 74) u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4050⟩,⟨Z1028,Z2358,Z3528,Z4129⟩,⟨(R u94 (R u90 Z1537 90) 94),Z2650,Z3823,(R u94 (R u90 Z1537 90) 94)⟩⟩,⟨⟨(R u1 Z398 1),(R u37 Z1907 37),Z2887,Z3974⟩,⟨Z778,Z2227,Z3328,Z4067⟩,⟨Z1177,(R u63 Z2392 63),Z3617,Z4149⟩,⟨Z1565,Z2681,Z3879,Z1565⟩⟩⟩,⟨⟨⟨Z61,(R u101 (R u65 Z1704 65) 101),Z2754,Z3915⟩,⟨Z555,Z2024,(R u121 Z3040 121),Z3997⟩,⟨Z917,Z2263,Z3427,(R Z4097 u60 60)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R u121 Z2523 121),Z3716,(R (R (R Z1364 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z161,Z1765,Z2793,Z3943⟩,⟨Z659,(R u121 Z2102 121),Z3187,Z4036⟩,⟨Z973,Z2330,Z3503,Z4116⟩,⟨(R u92 Z1439 92),(R (R Z2615 u49 49) u59 59),Z3764,(R u92 Z1439 92)⟩⟩,⟨⟨(R u71 Z332 71),Z1849,(R u63 Z2824 63),Z3961⟩,⟨Z764,(R (R Z2193 u41 41) u59 59),Z3304,Z4054⟩,⟨Z1067,Z2367,Z3575,Z4135⟩,⟨(R u94 (R u90 Z1544 90) 94),Z2657,Z3827,(R u94 (R u90 Z1544 90) 94)⟩⟩,⟨⟨Z451,(R u101 Z1932 101),Z2910,Z3978⟩,⟨Z797,Z2234,Z3335,Z4071⟩,⟨Z1187,Z2409,Z3644,Z4154⟩,⟨(R u63 Z1571 63),Z2685,Z3884,(R u63 Z1571 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1627 u28 28) u30 30),Z2690,Z3897⟩,⟨Z496,(R u37 (R u7 Z1962 7) 37),(R u121 Z2939 121),Z3985⟩,⟨Z810,Z2251,Z3359,(R Z4076 u60 60)⟩,⟨Z1197,(R Z2458 u64 64),Z3658,Z4160⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1728,Z2769,Z3925⟩,⟨(R Z572 u28 28),Z2030,(R u92 Z3096 92),Z4007⟩,⟨Z932,Z2274,Z3436,Z4104⟩,⟨(R Z1393 u89 89),Z2560,Z3752,(R Z1393 u89 89)⟩⟩,⟨⟨Z261,Z1814,Z2798,Z3949⟩,⟨(R u94 Z688 94),Z2144,(R u94 Z3200 94),Z4042⟩,⟨(R Z991 u28 28),Z2342,Z3510,Z4121⟩,⟨(R (R Z1473 u25 25) u61 61),Z2642,Z3789,(R (R Z1473 u25 25) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R Z1888 u5 5) 37),(R Z2858 u127 127),Z3967⟩,⟨Z771,Z2218,(R Z3314 u127 127),Z4059⟩,⟨(R Z1098 u30 30),Z2373,Z3591,Z4141⟩,⟨Z1556,(R Z2668 u60 60),Z3854,Z1556⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1631 u28 28) u64 64),(R u37 Z2710 37),Z3902⟩,⟨Z503,(R u101 (R u71 Z1988 71) 101),(R u58 (R u57 Z2951 57) 58),Z3990⟩,⟨(R u1 Z823 1),Z2255,Z3385,Z4085⟩,⟨Z1202,Z2482,Z3665,Z1202⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1752,Z2783,(R Z3933 u60 60)⟩,⟨Z605,Z2051,(R u121 Z3136 121),Z4011⟩,⟨Z952,(R u101 Z2304 101),Z3445,Z4108⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z2589 u82 82) u122 122),Z3757,(R u92 (R u90 Z1424 90) 92)⟩⟩,⟨⟨(R u7 Z304 7),Z1831,Z2806,Z3953⟩,⟨(R u7 Z720 7),(R (R Z2166 u74 74) u122 122),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4046⟩,⟨(R Z996 u28 28),Z2347,Z3524,(R Z4126 u60 60)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z2646,Z3795,(R u94 (R u90 Z1532 90) 94)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1896 101),(R Z2881 u64 64),Z3971⟩,⟨Z775,Z2222,Z3322,Z4063⟩,⟨(R u7 Z1145 7),Z2383,Z3614,Z4145⟩,⟨(R u63 Z1562 63),Z2677,Z3873,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨Z35,(R u101 (R u65 Z1692 65) 101),(R u101 Z2740 101),Z3909⟩,⟨Z540,Z2011,(R u121 Z3028 121),Z3994⟩,⟨Z876,Z2260,Z3395,Z4091⟩,⟨Z1341,Z2487,Z3696,Z1341⟩⟩,⟨⟨Z157,Z1760,Z2790,Z3939⟩,⟨Z652,(R u121 Z2093 121),(R u121 Z3150 121),Z4015⟩,⟨Z964,(R u101 Z2313 101),Z3452,Z4112⟩,⟨(R u92 (R u90 Z1434 90) 92),Z2594,Z3761,(R u92 (R u90 Z1434 90) 92)⟩⟩,⟨⟨(R u71 Z322 71),Z1843,(R u63 Z2815 63),(R Z3957 u60 60)⟩,⟨Z754,Z2170,Z3301,Z4051⟩,⟨Z1032,Z2361,Z3534,Z4132⟩,⟨(R u94 (R u90 Z1538 90) 94),Z2651,Z3824,(R u94 (R u90 Z1538 90) 94)⟩⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R u37 Z1908 37),Z2899,Z3975⟩,⟨Z780,Z2228,Z3330,Z4068⟩,⟨Z1182,(R u63 Z2394 63),Z3618,(R Z4150 u60 60)⟩,⟨(R u63 Z1566 63),Z2682,Z3880,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1712,Z2762,Z3916⟩,⟨(R Z567 u28 28),Z2025,(R u121 Z3041 121),Z4000⟩,⟨Z919,Z2264,Z3430,(R Z4098 u60 60)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R u121 Z2525 121),Z3719,(R (R (R Z1365 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z163,Z1773,Z2794,Z3944⟩,⟨Z667,(R u121 Z2106 121),(R u94 Z3193 94),Z4038⟩,⟨Z974,Z2332,Z3505,Z4117⟩,⟨(R u92 Z1445 92),(R (R Z2616 u49 49) u59 59),Z3775,(R u92 Z1445 92)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1865,Z2829,Z3963⟩,⟨Z765,(R (R Z2194 u41 41) u59 59),Z3307,Z4055⟩,⟨Z1076,Z2368,Z3577,Z4136⟩,⟨(R u94 (R u90 Z1545 90) 94),Z2659,Z3828,(R u94 (R u90 Z1545 90) 94)⟩⟩,⟨⟨Z453,(R u101 Z1933 101),Z2911,Z3980⟩,⟨Z799,Z2236,Z3338,Z4072⟩,⟨Z1193,(R Z2432 u127 127),Z3651,(R Z4155 u60 60)⟩,⟨(R u63 Z1572 63),Z2686,Z3885,(R u63 Z1572 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2691,Z3898⟩,⟨Z497,(R u37 (R u7 Z1971 7) 37),(R u121 Z2940 121),Z3987⟩,⟨Z811,Z2252,Z3372,Z4077⟩,⟨Z1199,(R Z2460 u64 64),Z3660,(R Z4162 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1730,Z2773,Z3927⟩,⟨(R u92 Z589 92),Z2031,(R u92 Z3097 92),Z4008⟩,⟨Z935,Z2276,Z3437,Z4105⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z2564 u49 49),Z3754,(R u92 (R u90 Z1421 90) 92)⟩⟩,⟨⟨Z264,Z1817,Z2799,Z3950⟩,⟨(R u7 Z707 7),Z2145,(R u94 Z3204 94),Z4043⟩,⟨(R Z992 u28 28),Z2343,Z3512,Z4122⟩,⟨(R u94 Z1483 94),Z2643,Z3791,(R u94 Z1483 94)⟩⟩,⟨⟨Z360,(R u101 Z1889 101),Z2859,Z3968⟩,⟨Z772,Z2219,Z3318,Z4060⟩,⟨(R Z1100 u30 30),Z2374,Z3593,Z4142⟩,⟨(R u63 Z1557 63),Z2674,Z3861,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3905⟩,⟨Z519,(R u101 (R u71 Z1997 71) 101),(R u58 (R u57 Z2952 57) 58),Z3991⟩,⟨(R (R Z859 u82 82) u89 89),Z2257,Z3386,Z4086⟩,⟨Z1229,Z2484,Z3670,Z1229⟩⟩,⟨⟨Z141,Z1753,Z2784,(R Z3934 u60 60)⟩,⟨Z609,Z2054,(R u121 Z3137 121),Z4012⟩,⟨Z956,(R u101 Z2307 101),Z3446,Z4109⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z2591 u82 82) u122 122),Z3758,(R u92 (R u90 Z1431 90) 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1839,(R u63 Z2808 63),Z3954⟩,⟨(R u7 Z723 7),(R (R Z2167 u74 74) u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z4047 u60 60)⟩,⟨Z1023,Z2349,Z3525,(R Z4127 u60 60)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z2647,Z3820,(R u94 (R u90 Z1533 90) 94)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 (R Z1904 u69 69) 101),(R Z2884 u64 64),Z3972⟩,⟨Z776,Z2223,Z3325,Z4065⟩,⟨(R u7 Z1148 7),(R u63 Z2385 63),Z3615,Z4147⟩,⟨(R u63 Z1563 63),Z2678,Z3874,(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u101 (R u65 Z1698 65) 101),Z2748,Z3910⟩,⟨Z546,Z2022,(R u121 Z3029 121),Z3995⟩,⟨Z877,Z2261,Z3397,Z4093⟩,⟨Z1358,(R u121 Z2516 121),Z3707,Z1358⟩⟩,⟨⟨Z158,Z1761,Z2791,Z3940⟩,⟨Z653,(R u121 Z2096 121),Z3158,Z4034⟩,⟨Z968,(R u101 Z2316 101),Z3469,Z4114⟩,⟨(R u92 (R u90 Z1435 90) 92),Z2601,Z3762,(R u92 (R u90 Z1435 90) 92)⟩⟩,⟨⟨(R u71 Z330 71),Z1844,(R u63 Z2817 63),Z3958⟩,⟨Z758,Z2177,Z3302,Z4052⟩,⟨(R Z1046 u5 5),Z2362,Z3572,Z4133⟩,⟨(R u94 (R u90 Z1539 90) 94),Z2653,Z3825,(R u94 (R u90 Z1539 90) 94)⟩⟩,⟨⟨Z441,(R u37 Z1909 37),Z2906,Z3976⟩,⟨Z788,Z2230,Z3331,Z4069⟩,⟨Z1183,(R u63 Z2401 63),Z3619,Z4151⟩,⟨(R u63 Z1568 63),Z2683,Z3881,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1724,Z2766,Z3920⟩,⟨(R Z569 u28 28),Z2027,(R u92 Z3085 92),Z4001⟩,⟨Z922,Z2265,Z3432,Z4099⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z2529 121),Z3721,(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z164,Z1791,Z2795,Z3945⟩,⟨Z670,Z2117,(R u94 Z3194 94),Z4039⟩,⟨Z977,Z2333,Z3506,Z4118⟩,⟨Z1447,(R (R Z2618 u49 49) u59 59),Z3776,Z1447⟩⟩,⟨⟨Z334,Z1868,Z2833,Z3964⟩,⟨Z768,(R Z2195 u59 59),Z3308,Z4056⟩,⟨Z1077,Z2369,Z3578,(R Z4137 u60 60)⟩,⟨(R u94 Z1550 94),Z2660,Z3829,(R u94 Z1550 94)⟩⟩,⟨⟨Z455,(R u101 Z1936 101),(R u121 Z2935 121),Z3982⟩,⟨Z802,Z2238,Z3339,Z4073⟩,⟨Z1194,Z2435,Z3652,Z4156⟩,⟨(R Z1601 u127 127),Z2687,Z3886,(R Z1601 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
