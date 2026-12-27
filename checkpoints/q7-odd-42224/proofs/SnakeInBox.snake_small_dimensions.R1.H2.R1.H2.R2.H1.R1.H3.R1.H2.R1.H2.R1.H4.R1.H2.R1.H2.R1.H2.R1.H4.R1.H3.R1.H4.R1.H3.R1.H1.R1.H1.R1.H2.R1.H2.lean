import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2063207 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100065759117336) (lf 155653) (lf 155653)) (lf 106113677910169) (lf 1564735) (lf 6913024035)) (node (node (lf 918828891648401540) (lf 1638472) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663461) (lf 1613893) (lf 69826438291503)) (node (lf 47830433718291) (lf 4228243495) (lf 13758931085) (lf 8255135803)) (node (lf 1286173) (lf 4026941460) (lf 14832853147) (lf 3244315))) (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 3422855203) (lf 69823216672799) (lf 130857387475110)) (node (node (lf 3288604689) (lf 139653412798566) (lf 3288604689) (lf 3288604689)) (lf 128105521160357) (lf 14362935495) (lf 1974385)) (node (lf 118209782210711) (lf 26941189365801) (lf 132505178579145) (lf 572024230805094462)) (node (lf 8117414157133615939724) (lf 855785096552431766) (lf 123709890863261) (lf 3178813))) (node (node (node (lf 22541666230281) (lf 109962706092076) (lf 22541666230281) (lf 22541666230281)) (lf 3020201989) (lf 140200551866543) (lf 128108541313192)) (node (lf 1543675923) (lf 102816082649251) (lf 128107668906183) (lf 141303419314385)) (node (lf 101715631349911) (lf 91880723694654925561987088) (lf 6241804309) (lf 17248952545)) (node (lf 12819112095) (lf 4501284810151336230938) (lf 123710025162911) (lf 3260747))) (node (node (node (lf 756688309946753156) (lf 105565599039546) (lf 756688309946753156) (lf 756688309946753156)) (lf 56628540203047) (lf 35738154827808) (lf 16175177963)) (node (lf 1946361877) (lf 130303739125925) (lf 1925339) (lf 811059)) (node (lf 10404368998033204142098) (lf 132504104607913) (lf 122060287959190) (lf 3211529)) (node (lf 35736342732825) (lf 33539064438813) (lf 53332622934048) (lf 3228003)))) (node (node (node (node (lf 1204357) (lf 1245208) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 69823350956091) (lf 61029808136231)) (node (node (lf 385041) (lf 123159664394326) (lf 385041) (lf 385041)) (lf 468400752277372964) (lf 5167947781) (lf 132507192090799)) (node (lf 47832446984211) (lf 11879702699) (lf 8707854109071898083468) (lf 2105533)) (node (lf 3394345040695296950284) (lf 1499191) (lf 6510321755) (lf 3178789))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 3615787041520735256611) (lf 106115691405495) (lf 7047274537)) (node (lf 9731940489) (lf 8560118005452542083208) (lf 44535120453701) (lf 508967238280806448)) (node (lf 963870386419851410) (lf 62125695688745) (lf 132506252353737) (lf 140203773386943)) (node (lf 2214846491) (lf 855785096552431766) (lf 1826911) (lf 3350935))) (node (node (node (lf 9740061028098951421956) (lf 126455380754476) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 94569275629730) (lf 7084410014100092207262) (lf 8255283307)) (node (lf 3025491222364862709779) (lf 1053937981860438178) (lf 8560262142083443769540) (lf 8892402629997261095088)) (node (lf 119309428072601) (lf 106114751783085) (lf 5503483924) (lf 1157564758318907584)) (node (lf 14966579355) (lf 105015911211163) (lf 140202699612319) (lf 3211601))) (node (node (node (lf 1155085) (lf 1523770) (lf 1155085) (lf 1155085)) (lf 100616656707747) (lf 141300197744829) (lf 16175177901)) (node (lf 1946329093) (lf 6936768500368374268044) (lf 6241787981) (lf 974951)) (node (lf 102815008792731) (lf 8855301943827497287824) (lf 123709622509721) (lf 3162383)) (node (lf 53330676293661) (lf 11658630518499585654812) (lf 123710025212121) (lf 3211631)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 69823350956079) (lf 4353927054535982366758)) (node (node (lf 1433745) (lf 139652339056726) (lf 1433745) (lf 1433745)) (lf 97318121824421) (lf 13423386756) (lf 140203773485287)) (node (lf 10256777044239291965458) (lf 11745452199) (lf 62128917192781) (lf 1810621)) (node (lf 121506572230805) (lf 531458844581576742) (lf 6510321693) (lf 3309863))) (node (node (node (lf 13221798021) (lf 117659019165736) (lf 13221798021) (lf 13221798021)) (lf 93469629776035) (lf 106115691372719) (lf 62129453998121)) (node (lf 10805715081) (lf 32438747504683) (lf 44535120453641) (lf 132507192107217)) (node (lf 17593863946260) (lf 62125695672361) (lf 1008921229187940496) (lf 1153061708313116862)) (node (lf 2080595991) (lf 101717107875993) (lf 53332690001951) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 1581121) (lf 16040960235)) (node (lf 1220629) (lf 26941055131685) (lf 8560262142083443769480) (lf 1007735)) (node (lf 7969822190145161576596) (lf 132504104607919) (lf 531476438915366982) (lf 3227907)) (node (lf 8191210140627843104918) (lf 855787295844155546) (lf 1144037465621446814) (lf 3244381))) (node (node (node (lf 86321394720901) (lf 109964048269376) (lf 86321394720901) (lf 86321394720901)) (lf 127005875314855) (lf 141300197728433) (lf 1957999)) (node (lf 86321931657363) (lf 8707709976289488437388) (lf 7315628109) (lf 8523800663)) (node (lf 120409073885339) (lf 417811) (lf 123159866687640) (lf 3293455)) (node (lf 53330676293649) (lf 103916399599773) (lf 123709622460577) (lf 3342703)))) (node (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (lf 123708011454609) (lf 69823216705591) (lf 130857454854342)) (node (node (lf 5435957261) (lf 139653010145376) (lf 5435957261) (lf 5435957261)) (lf 101716705222823) (lf 179226167279687) (lf 1080995317913796782)) (node (lf 118208171548823) (lf 16040452263) (lf 62127843385361) (lf 69827243663423)) (node (lf 121508719730837) (lf 105015777091751) (lf 15101305051) (lf 3178801))) (node (node (node (lf 22541129293829) (lf 131952670539816) (lf 22541129293829) (lf 22541129293829)) (lf 3020202019) (lf 140200686117023) (lf 128108608430249)) (node (lf 14027071633) (lf 129204361732267) (lf 468418346611146760) (lf 141303419363505)) (node (lf 84122774184073) (lf 35737416572945) (lf 745555) (lf 17249067201)) (node (lf 6375858207) (lf 105565532782744) (lf 123710025195735) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 1490998) (lf 92919001391241) (lf 92919001391241)) (lf 30239724216359) (lf 35738221944865) (lf 1941613)) (node (lf 1946329107) (lf 59927477723173) (lf 876635) (lf 1007715)) (node (lf 1269787) (lf 106114751766673) (lf 122610110881991) (lf 3293443)) (node (lf 53328528793629) (lf 4362575931) (lf 53332690051105) (lf 3277151))) (node (node (node (lf 95118293049477) (lf 126456722931776) (lf 95118293049477) (lf 95118293049477)) (lf 819750800968704162) (lf 9445602264933595545760) (lf 62129856897071)) (node (lf 85771907383428) (lf 4228259887) (lf 15906513101) (lf 7986667575)) (node (lf 837756402579759250) (lf 3959840803) (lf 8255168603) (lf 3277079)) (node (lf 87046201075363972919787536) (lf 12953559213) (lf 9445746397716005126304) (lf 3277179))))) (node (node (node (node (node (lf 286725) (lf 102264782405656) (lf 286725) (lf 286725)) (lf 123705863954585) (lf 35738356244535) (lf 1594332549051342882)) (node (node (lf 918828892453732493) (lf 126457259802696) (lf 918828892453732493) (lf 918828892453732493)) (lf 22542605918217) (lf 5167980613) (lf 13503521126143666995246)) (node (lf 30238650343447) (lf 7449468967) (lf 15906611405) (lf 13946306040904549089338)) (node (lf 33537319477269) (lf 3355738132) (lf 14967070875) (lf 3326235))) (node (node (node (lf 11074084997) (lf 131951865233436) (lf 11074084997) (lf 11074084997)) (lf 6644080675) (lf 96111964126363120197550110) (lf 1908841)) (node (node (lf 5436088337) (lf 139654083887216) (lf 5436088337) (lf 5436088337)) (lf 6789194545579406164104) (lf 15436677319) (lf 62129856716849)) (node (lf 819742003801809042) (lf 35737416622125) (lf 132506252353741) (lf 572024230804963390)) (node (lf 8117414155484147122316) (lf 104465954168998) (lf 15101304989) (lf 3244349))) (node (node (node (lf 40133852274697) (lf 117659287601196) (lf 40133852274697) (lf 40133852274697)) (lf 10773096719422698307588) (lf 140200551866527) (lf 131957033337000)) (node (lf 1812111379) (lf 129205167055019) (lf 128106595147913) (lf 141303419314353)) (node (lf 119307817394327) (lf 91882494582086001678942224) (lf 6241689621) (lf 17248952513)) (node (lf 14966595743) (lf 4501275802401721630746) (lf 140202833862815) (lf 3293515))) (node (node (node (lf 900803498022609028) (lf 109963645616186) (lf 900803498022609028) (lf 900803498022609028)) (lf 10846928735012546469922) (lf 106115691421881) (lf 132507057873069)) (node (lf 1677893637) (lf 130303739125901) (lf 15705260236) (lf 679987)) (node (lf 10404369013426501156891) (lf 132503030800529) (lf 118761685827734) (lf 3326217)) (node (lf 53328528777241) (lf 4362575917) (lf 436900847076114464) (lf 3195245)))) (node (node (node (node (lf 1335429) (lf 131951596797976) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 35738356211759) (lf 4353927054535982596166)) (node (node (lf 385055) (lf 1753174) (lf 385055) (lf 385055)) (lf 468396903785332744) (lf 1459208065542299652) (lf 140203907735783)) (node (lf 47832447049751) (lf 11879702695) (lf 1712209) (lf 17248919773)) (node (lf 3394471143134332141588) (lf 34638307680279) (lf 53332555816989) (lf 3309861))) (node (node (node (lf 13221601413) (lf 102265856147496) (lf 13221601413) (lf 13221601413)) (lf 11208532131) (lf 106115691405487) (lf 57731273269289)) (node (lf 10805715085) (lf 8560118009301034123400) (lf 57729259987013) (lf 508967238012370992)) (node (lf 1253401) (lf 62126769446959) (lf 123709085524113) (lf 140754603065566)) (node (lf 2214846487) (lf 104465886920854) (lf 53332690034775) (lf 3178821))) (node (node (node (lf 9740205143287027277828) (lf 131952938975276) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 92370051022980) (lf 9371810785588751483038) (lf 7449960547)) (node (lf 10403094675) (lf 1053944578930204834) (lf 7969930299079227113608) (lf 9445818464107209818288)) (node (lf 119309428007049) (lf 132503030849709) (lf 6174572564) (lf 3162371)) (node (lf 12819095703) (lf 855787295844155546) (lf 140202699579551) (lf 3244369))) (node (node (node (lf 24740957921293) (lf 126456320278586) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774371) (lf 106115691389089) (lf 132507057627309)) (node (lf 1946329093) (lf 8707709976289488486564) (lf 7315529805) (lf 974935)) (node (lf 120407194837147) (lf 450611) (lf 119311441666201) (lf 3211535)) (node (lf 35736342700049) (lf 106115557187757) (lf 123710025179345) (lf 3244399)))) (node (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 106113677861009) (lf 69823350956063) (lf 4353927053985891008550)) (node (node (lf 1433759) (lf 1835104) (lf 1433759) (lf 1433759)) (lf 101716168335525) (lf 13691822212) (lf 140203773485231)) (node (lf 100615582834835) (lf 12819226795) (lf 53331750395921) (lf 140753327849660)) (node (lf 121506572230797) (lf 531458844581576726) (lf 53332555702301) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1351717) (lf 106115691372703) (lf 7047028777)) (node (lf 11879456905) (lf 32438613270563) (lf 44535120437257) (lf 132507192107185)) (node (lf 13745371906056) (lf 35737416605713) (lf 1080978823225868432) (lf 140203706269886)) (node (lf 6375596059) (lf 106115288604825) (lf 69825498701855) (lf 3211591))) (node (node (node (lf 110510650499205) (lf 109963377180726) (lf 110510650499205) (lf 110510650499205)) (lf 25841275035683) (lf 35738356260913) (lf 15906726059)) (node (lf 1677893651) (lf 59926403964965) (lf 8560262142083443753096) (lf 974947)) (node (lf 7969822186296669536392) (lf 106114751766697) (lf 531476438915366934) (lf 3252619)) (node (lf 1318945) (lf 103366643761306) (lf 1144036915530088606) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360931) (lf 141300197695665) (lf 62129856929895)) (node (lf 86321931657349) (lf 1433647) (lf 7315496973) (lf 8523800631)) (node (lf 102815008776339) (lf 3959873587) (lf 119311374549144) (lf 3326223)) (node (lf 87045020344130017658339344) (lf 12685107373) (lf 9445746397716005191888) (lf 3252619)))) (node (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 69823216705583) (lf 130857454854310)) (node (node (lf 2214731785) (lf 1884262) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 179227241021511) (lf 1144046262788374702)) (node (lf 118209782161559) (lf 16040583343) (lf 62128917192721) (lf 69827243532351)) (node (lf 6936696433977169445004) (lf 105015777091735) (lf 123709890977949) (lf 3244337))) (node (node (node (lf 22541666164741) (lf 139649252048936) (lf 22541666164741) (lf 22541666164741)) (lf 3020234789) (lf 105015911309487) (lf 132506789159081)) (node (lf 14027202705) (lf 102815948431523) (lf 128106595147973) (lf 132507191877809)) (node (lf 101715094462613) (lf 62126769446953) (lf 679955) (lf 141304358904033)) (node (lf 3468267126628559306774) (lf 1531963) (lf 140202833862875) (lf 3162443))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 56628540153895) (lf 35738289143856) (lf 62129722712109)) (node (lf 172051) (lf 2213825486369090469900) (lf 181426532859980) (lf 1007699)) (node (lf 32437673631771) (lf 132504104607917) (lf 122609976533143) (lf 3326211)) (node (lf 35736342749209) (lf 35738222026797) (lf 53332689952801) (lf 3318163))) (node (node (node (lf 112710479093893) (lf 131954281152576) (lf 112710479093893) (lf 112710479093893)) (lf 1035923583082487970) (lf 9445602264933595480224) (lf 69826572574767)) (node (lf 85772108734596) (lf 7449485359) (lf 14027432077) (lf 8523833451)) (node (lf 981871590655615122) (lf 3959840787) (lf 6376087579) (lf 3326231)) (node (lf 88521357631641) (lf 12953559197) (lf 9445746397715736690848) (lf 85772107743256))))) (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 35738356244527) (lf 1892455)) (node (node (lf 918828892453707908) (lf 131954818023496) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786647049) (lf 42336097181701) (lf 132507192090855)) (node (lf 47830836387863) (lf 7449600047) (lf 14832738445) (lf 2105581)) (node (lf 51131384569877) (lf 32988704571412) (lf 122060556427418) (lf 3178785))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (lf 2886000675) (lf 96114251527134608856825886) (lf 7584161895)) (node (lf 5436219409) (lf 8560118009301034123428) (lf 15436792007) (lf 508967238281003088)) (node (lf 963857191877664914) (lf 62125695688749) (lf 123709085556881) (lf 572024230268092478)) (node (lf 8117414157133615890572) (lf 104465954168982) (lf 14832738461) (lf 3244351))) (node (node (node (lf 40134926016521) (lf 123156845821996) (lf 40134926016521) (lf 40134926016521)) (lf 95119098552483) (lf 140200551833775) (lf 1925227)) (node (lf 1812127763) (lf 129205167022243) (lf 128107668906181) (lf 9445818464107210014928)) (node (lf 119307280507017) (lf 91882494649641645491191824) (lf 6174687300) (lf 17248821441)) (node (lf 10671579287) (lf 4501284809600976371738) (lf 140202699612375) (lf 3342667))) (node (node (node (lf 900812294115631236) (lf 117660227125306) (lf 900812294115631236) (lf 900812294115631236)) (lf 10847144907794660253730) (lf 106115691421873) (lf 15906726061)) (node (lf 1677893637) (lf 130304007577765) (lf 1679437) (lf 549504032302579762)) (node (lf 10404369013426501148690) (lf 132504104607889) (lf 122060220711062) (lf 3178765)) (node (lf 35736342732817) (lf 4362575901) (lf 53332622835744) (lf 3244397)))) (node (node (node (node (lf 1335443) (lf 139648178307096) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 35738356211743) (lf 4353927054535982596134)) (node (node (lf 148437157003280) (lf 126458199326806) (lf 148437157003280) (lf 148437157003280)) (lf 468400752277372936) (lf 112713432342661) (lf 132507192058031)) (node (lf 10256632915856673923090) (lf 12819243183) (lf 53331750395977) (lf 1941725)) (node (lf 3394471143134332092428) (lf 34638307581975) (lf 6241869853) (lf 3211559))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 11476967587) (lf 106115691405471) (lf 7584161865)) (node (lf 11879456909) (lf 8560118009301034107016) (lf 40136939708425) (lf 508966138500743216)) (node (lf 18143619751945) (lf 35737416605737) (lf 132505178546321) (lf 140754603065534)) (node (lf 4228128799) (lf 106115288719529) (lf 69825498701915) (lf 3195205))) (node (node (node (lf 9740205152083120300036) (lf 139649520484396) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 94569074278532) (lf 9371810785588483047582) (lf 8255299691)) (node (lf 10403111059) (lf 1053944579064422562) (lf 8560226109437932765320) (lf 9445818464106941382832)) (node (lf 6789122479188201341064) (lf 106114751783081) (lf 1761367) (lf 3187075)) (node (lf 14966579351) (lf 104466222637226) (lf 1008928926708973726) (lf 3342673))) (node (node (node (lf 24740957888517) (lf 131953878499386) (lf 24740957888517) (lf 24740957888517)) (lf 100617059377319) (lf 141300197744817) (lf 15906480301)) (node (lf 237589) (lf 8707709976289488486540) (lf 6241755205) (lf 974903)) (node (lf 102814874558611) (lf 483379) (lf 123709622395033) (lf 3244303)) (node (lf 53328528744465) (lf 106115557187741) (lf 123709890961617) (lf 3285391)))) (node (node (node (node (lf 2483101701) (lf 102265050841116) (lf 2483101701) (lf 2483101701)) (lf 123705863905425) (lf 34638576148527) (lf 128108608413863)) (node (node (lf 11678236816) (lf 126458870415456) (lf 11678236816) (lf 11678236816)) (lf 92919941079177) (lf 1630279) (lf 140203773452463)) (node (lf 118207768879251) (lf 16040452267) (lf 62128917192777) (lf 2089087)) (node (lf 121506840682637) (lf 531454995955236886) (lf 6241755165) (lf 3244331))) (node (node (node (lf 1122313) (lf 1376296) (lf 1122313) (lf 1122313)) (lf 24741763391523) (lf 140200686117047) (lf 132506789404873)) (node (lf 14026940553) (lf 10994736874783114616866) (lf 468418346611163204) (lf 141303419363561)) (node (lf 17593863946248) (lf 62126769446957) (lf 1080987069898653840) (lf 17249067249)) (node (lf 4228112407) (lf 105565532897448) (lf 12913153249393756520478) (lf 3227975))) (node (node (node (lf 92919001325701) (lf 117659958689846) (lf 92919001325701) (lf 92919001325701)) (lf 30239321546787) (lf 35738356260897) (lf 16040943787)) (node (lf 1677893651) (lf 33538393350181) (lf 745549) (lf 974931)) (node (lf 7969822190145161576584) (lf 97318390276241) (lf 531472590289027094) (lf 3260675)) (node (lf 18144022470681) (lf 104466155389082) (lf 1843297) (lf 3162463))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 7121298999747529801888) (lf 69826572574827)) (node (lf 85772108734610) (lf 3288719403) (lf 14027432133) (lf 7986798679)) (node (lf 120409073901723) (lf 3691405347) (lf 1794139) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 12685107357) (lf 8302034753247350751392) (lf 3187075)))) (node (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 69823216705567) (lf 1071984270166769830)) (node (node (lf 3288473609) (lf 1966192) (lf 3288473609) (lf 3288473609)) (lf 101716168335497) (lf 179227241136199) (lf 1144046262788341934)) (node (lf 100615985488019) (lf 8781505959783715651750) (lf 12396644407632368042000) (lf 69826438225983)) (node (lf 8117288054694580748428) (lf 101717107859607) (lf 14832853149) (lf 3309873))) (node (node (node (lf 40133852209157) (lf 100067101294636) (lf 40133852209157) (lf 40133852209157)) (lf 24741763391493) (lf 105015911309471) (lf 131957033582792)) (node (lf 7674638256168252833928) (lf 129204227498147) (lf 128107132035271) (lf 132507057856721)) (node (lf 119307280507029) (lf 62125695639569) (lf 6107619411) (lf 141304358904001)) (node (lf 10805829787) (lf 67624059232283) (lf 123710025195679) (lf 3195211))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199971) (lf 35738289143840) (lf 62129722466349)) (node (lf 15944596496389) (lf 3984766962290204688420) (lf 1794253) (lf 1007667)) (node (lf 32437539397651) (lf 132503030833297) (lf 122060287959238) (lf 3350935)) (node (lf 53328528793625) (lf 4094124077) (lf 53332555735073) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531652258) (lf 9445602264933327044768) (lf 69826438324327)) (node (lf 1237015) (lf 4228243499) (lf 14832738501) (lf 8523833435)) (node (lf 981886983952629915) (lf 4093943829) (lf 4501428942933745877018) (lf 3162395)) (node (lf 106113677910173) (lf 12684992669) (lf 9445746396616225063072) (lf 92369177608216))))) (node (node (node (node (node (lf 141839281831940) (lf 117657945423896) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 35738356244511) (lf 61029808365639)) (node (node (lf 253969) (lf 139651399532616) (lf 253969) (lf 253969)) (lf 216195324652584968) (lf 4899512325) (lf 140203907735787)) (node (lf 47832447000599) (lf 4058562945784431853606) (lf 15906480269) (lf 2105565)) (node (lf 2213753419977885646860) (lf 4026826772) (lf 1810525) (lf 3277089))) (node (node (node (lf 10000375941) (lf 94569274638376) (lf 10000375941) (lf 10000375941)) (lf 6644097059) (lf 96114251522628260181950494) (lf 7047274569)) (node (lf 2951695242168969035784) (lf 8560081976655523119240) (lf 1646665) (lf 508967238281003056)) (node (lf 963870386017198226) (lf 35737416622121) (lf 132505178579089) (lf 572022031244836926)) (node (lf 1302559) (lf 101167352037526) (lf 1008927827197264028) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 1409068) (lf 40134926082057) (lf 40134926082057)) (lf 95119098552453) (lf 140200551833759) (lf 7449976939)) (node (lf 3422740499) (lf 837765199746654370) (lf 128107668971721) (lf 9445818464107210014896)) (node (lf 119309428007061) (lf 97318524526761) (lf 6174687252) (lf 141303419248833)) (node (lf 12819095707) (lf 105016045559979) (lf 122610245099679) (lf 3178833))) (node (node (node (lf 900812294652559497) (lf 123157785346106) (lf 900812294652559497) (lf 900812294652559497)) (lf 10847144912193109418018) (lf 106115691421857) (lf 16175177933)) (node (lf 204821) (lf 130303739076749) (lf 5436448837) (lf 1040503)) (node (lf 87421711769747) (lf 8855234388183685070992) (lf 123709622509769) (lf 3244301)) (node (lf 53328528777233) (lf 4094009373) (lf 53332488618016) (lf 3309933)))) (node (node (node (node (lf 10872832132) (lf 92369446043676) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 69823350956087) (lf 4353900032388126785574)) (node (node (lf 1302673) (lf 131955757547606) (lf 1302673) (lf 1302673)) (lf 468400752277356552) (lf 13691846853) (lf 140203907735727)) (node (lf 10256777031044749778962) (lf 16040468655) (lf 62127843418185) (lf 1941693)) (node (lf 86322065875085) (lf 279253416822489110) (lf 6510321741) (lf 3227943))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 11476983971) (lf 140200686117051) (lf 7584161833)) (node (lf 14026940557) (lf 1400875) (lf 57729796874311) (lf 132507192107241)) (node (lf 144128933447761928) (lf 26941055115281) (lf 132506252353681) (lf 140754602934462)) (node (lf 6375612447) (lf 106115288719513) (lf 69825498701911) (lf 3227973))) (node (node (node (lf 84122371432581) (lf 102266795671606) (lf 84122371432581) (lf 84122371432581)) (lf 94569275629700) (lf 9371806279240076607646) (lf 7449960491)) (node (lf 84672462880915) (lf 1417261) (lf 8560262138234951729288) (lf 9445818463007429755056)) (node (lf 7969714099905612644488) (lf 132503030849705) (lf 47834326425623) (lf 3195139)) (node (lf 14966841503) (lf 104466222637210) (lf 1144037465621479582) (lf 3178845))) (node (node (node (lf 9887797112474236461060) (lf 139650460008506) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005338443943) (lf 106115557105825) (lf 1080994218401956012)) (node (lf 172037) (lf 8707709974640019669132) (lf 7315497029) (lf 8523800679)) (node (lf 120407060603027) (lf 417827) (lf 123159866687688) (lf 3260687)) (node (lf 53330676293657) (lf 12953559227) (lf 123709890896033) (lf 3309935)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 123708011454617) (lf 34638576148511) (lf 131407143297191)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (lf 128104447402149) (lf 56630687899719) (lf 1144046262788374758)) (node (lf 100615985504407) (lf 12819226791) (lf 53331750363153) (lf 69827243663455)) (node (lf 121506572181645) (lf 531458844581478422) (lf 12839366271999406604316) (lf 3309867))) (node (node (node (lf 13745036271621) (lf 126455112319016) (lf 13745036271621) (lf 13745036271621)) (lf 2751766563) (lf 140200686117039) (lf 132506789404841)) (node (lf 11879587985) (lf 102816082665643) (lf 468418346611163144) (lf 132507192074417)) (node (lf 17593863929864) (lf 62125695672337) (lf 712787) (lf 17249067233)) (node (lf 6375596055) (lf 101717040758936) (lf 12913288357382577635358) (lf 3260743))) (node (node (node (lf 110511187370117) (lf 123157516910646) (lf 110511187370117) (lf 110511187370117)) (lf 56627600613411) (lf 35738356162593) (lf 130857723322538)) (node (lf 1946329107) (lf 59927477755949) (lf 876621) (lf 974899)) (node (lf 7969822190145161560200) (lf 132503030833321) (lf 531476438915268630) (lf 3285391)) (node (lf 35736342749213) (lf 1548349) (lf 53332690051153) (lf 3211615))) (node (node (node (lf 112711552868493) (lf 1572928) (lf 112711552868493) (lf 112711552868493)) (lf 127005875364007) (lf 9445602264933595545776) (lf 69826572574823)) (node (lf 83572884127876) (lf 3288719399) (lf 14832771277) (lf 7986798647)) (node (lf 120409073868947) (lf 3691405331) (lf 6376104027) (lf 3227927)) (node (lf 87046201075363972919820304) (lf 106115557073053) (lf 9445746397716005191840) (lf 3219847)))) (node (node (node (node (lf 9463472261) (lf 1277980) (lf 9463472261) (lf 9463472261)) (lf 2885984291) (lf 69823216672815) (lf 127558852591782)) (node (node (lf 5435957257) (lf 2080894) (lf 5435957257) (lf 5435957257)) (lf 128105521160359) (lf 127008023060679) (lf 1144045712696983726)) (node (lf 118209782145171) (lf 1450033) (lf 12396716465226405969936) (lf 572024230805094494)) (node (lf 8117414157133615939732) (lf 105015642742935) (lf 15101305037) (lf 3326257))) (node (node (node (lf 40134925950981) (lf 102266124582956) (lf 40134925950981) (lf 40134925950981)) (lf 2751766533) (lf 140200551866551) (lf 131957033582760)) (node (lf 1204243) (lf 129205167038635) (lf 114912455614601) (lf 132507057660081)) (node (lf 88520954929289) (lf 62126769446929) (lf 5839151123) (lf 141304358772929)) (node (lf 10805829783) (lf 4501284810151336230954) (lf 140202833862871) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 56628540137507) (lf 35738289045536) (lf 1639370194860736556)) (node (lf 1946361877) (lf 130304007577771) (lf 1925325) (lf 811091)) (node (lf 50031738724379) (lf 106114751733905) (lf 999917878962077846) (lf 3178761)) (node (lf 53330676293663) (lf 4094124061) (lf 53332622934096) (lf 3195235))) (node (node (node (lf 918820095555379332) (lf 117661166649416) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 9445602263833815416992) (lf 69826438324271)) (node (lf 30238247673875) (lf 7449468971) (lf 15906480325) (lf 8523833403)) (node (lf 981886983952621714) (lf 4026941476) (lf 14967087323) (lf 3195163)) (node (lf 123705863954589) (lf 864795044787617948) (lf 7181492323) (lf 94568200896536))))))
set_option maxRecDepth 524288 in
private def p2063207 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2752539c6470e3d29c63bc876f8ede02324b1c10f0f4f001c4b1877488471e9c211474f8e9e001a537c051054529b6068819e94d7096c1454a698c5e2272533c6a50d5a19d419e88d694cb0af417548f78b521cca05bc0b711ed298e08f83a494c316ec397474b800e090c3a587f50f110d2e1ae834b0129297e06d88b6917f0aec1e647e980b622fa3a8c161000e1d443c047bd89b61a0c3de87f70fd1297609083a48a07140c28282ec94b715a42b04a598d1e1b2a52bc11b0abd295602f815694a70fc4528c2bf0799293e27b85030d95293607389ce949705ec1e74a4394860232524c5df09521542523c6710c41291604681f314871da43fa8784948319c43634a3f8122023c2274a3d806a053a212c329067a10943d3c7a701191dbe3f6876e90bf1b9c42f4a3b84660a9a51cc36b130d28de2c083ce946b1bac37688549467219c43785af10c922fe29688be946301cc0cd4a2f880211ea516c3eb085e11ea515c6870cc61b2a514c3b308fd289e01a84d0944b14dc2a24a238396033a510c4010799287e1d283a3022e246250ec11b02a1286e13683a2943300b407c48a18dce228250bc4fd09ee132250ac43308620252509c23b106928461b588c0941f1bb442d4883910618cc3138836910720bc314888291db0d7c4764447888a111c04a4a0d82360552505c0590179282629b8554940f14543564a058dae0e02501c0fd140316a42b049ff8caa0b224fec24505760ba24fdc24504d627e615d823093ef09bc346861a93eb0d8c4f9c05d055527c629e85ab0aa127b603989ec93df25244a789ed840e06924f5c7f50e96001a3d7c7f30f5d27a617b86a693cf09c44f2c05f055523ce1d688f293c703b44e6c9cd07011f163e284da93c309441d549df86da0f641c049dd86d60e524edc517096d23d61d383a5062e23d24ecc4010755275e073813693ab017c26749c9806a27224e9c6db0a8d274608180ff116d273e1c189cd8dc6151a4e5c5a90ac92726128828c938f041c37c8392879705a41e549c586b20d2404a4341868222c6458808c9387078c2f3476b8ed602324e0c32d08c126fe1b3847a937b07240bf49bb8cda264a4dcc271074526de0f48460936b14dc2a349a581c226924d9c5150bcd26c608f83a690bf1bb442f47bf8f7e136a4d7c11b0ac526b62ec8130935707bc09849a982360e924d3c401074526960f189a3808e04da450c6e91141268608d899f87620e924cec0e70a91266e1fd82090e26141c0d2499986c21b3a09fc13f0545265e31d86ce932b09a41d147c1847a0a3a1edc3db08b51d5e26d87570f81264e03e82f0882b096420a83909323011c099498f87ba262a4c6c3f3057e0bba4c5c36d1181233610188cc9313046c1d349878dee096c1c8498581ce0e1a127c429079d0926124800b049d260e065858102f52606109835f076611f24bfc08d084e1e9e3b787ed0f4d25f60e1897b816e025208cc1190ac125e634389778cc21b124bac6850c3125ce08b809492e3074c22e434f869e02524b7c49f0c3125b61b28351012925ae21a872e8f77046c2b0430f816e0c3c04a474d8e9a1eec26d49698cee16bc392496786da0f641bf496587260e44084826104be22da4b1c7f70e9d258619f851b0d59257e2528639094125761e785830e65256e04e809b08bd25660e485830b9d255e29b855292ab0e04393c6e30a911c9639386d10e49254e37f83be92a31b5c36e8722929f01cc4a4494d8de610641c9494b868e0a8a499c56d1265252649f8947812a25160b4843d079d24fe15b893e9287127c2b249418f7a136a49fc43b079907460b481d0927b213c1ee883c92771104221809492731cdc49bc5bf0e5d24d615d83d29267082c0a74931887a0e9247dc42b11f524be15b842b079924b62d7872292230f3c1e981c1122124ae1a38094925310041d249278d1e1cb2463c8c70129249622083cc924709b421d83a092430f8c1ec883e923f10dc21c8094923b0aac11582ac923710a41d2491984da025248bc3f5079d245621f83a4922710041e7491186260252487c3e5070d2436345872c911315b42b5888892171de43dbc7ed0f6d242624f8562920f10d41d2490588fe070423b490384d20e9a480c4350e592226470888891ff0dac1c848fd86d60e0a03fc2e905d6141c03f48fb885a0252479c26d11e523e613483a091ef0c3447ac1c1012923ce21883a091e3080404a48ef869a09b415548ed869a0252475c2ad055608ac12648e98b0e1c4a473c7750eff1fdc3bf48e58b22152a3c9c7f70f25238e29484d091c314dc2a448df90ee237610b889291b707240bd48d988321c8a339c6790ce6235e04684db0ed61fdc3de48d58b2207a42f048d3838a033409148d183c21182467c25b0c19233610a809491970d84100847c9193023402687690fea1d7a463c169079d231637b860d0dc20e52461c07305e11dce3dc875d811a1d743b948c184760dfa45fc073017922f6117827c91770db41c048b985e20bb411682cc831714bc2fc406d831a062c036815d02b622de003808d0e9e1fdc3b54753800e1d463a98750916b0dac1c048b3800e136c3a887f30f7d22c63b487f50f3122be1f883c905d907fe10781ff012922b613086790c1916c608585b1081a22ae2a986e3072522a644d88a78c4a2272452c33508b5) (q (ReplayFast.packedGroup 6 0x9541444a8f87222a3c1c94b1783d61d62585c2dd05b613cc0374af980f200ca579c28f043a0a3220bc41707252bc60f7845c8113202457988690112039c5a08713113a19a41b68ad707052ade29185f894e719b42714a67953e22722bec66911391076375895681132cf407386e70c5e1bfc57b8089083a1dac3ae87dd14ce2c2c200840916821c4c32c88770afa0c7c23d4a678c5e1b9c57b841d01121dac56e8a7303de299c2008b410e26196455b831f08f621da533c6e70c5e107437f8af701121dac5398a670dc62b740f1877f15e2058457c87930e461c841e285d90cea0ad411b8a4c96171c8c3908b0b0b6a19d429b8b168afb1d743e6876b0dfe1ab43538b210a3a19d44d187d50afa07da59ec0e7167a2d061eb8b3f86da2a5a59ec62f0e26196444f8a9b10ee2cfc3388b3d0d4d2cfe396890108720edc23f836d0706271456b4b3d863e11fc23d8435076d2bce57988689677108420f876a967306d40984b37846e2c0a59ac40113c12cce02081eb026d2bce57988089663079c2f34b2f8d5a2adc28d876a965b1024595c33b07b2116a3e9ca910fa52ca60f8876a964f0a2400a828c87b710241ed4b258b121782591c7370e6a225a590c4e909ce152a58fc33b08bd2c7624588e0963713bc2a54b19807600741474b1795221f5257fc5110b1e177a578c00500020dec57f4a918a8e13b42a447d38eae1f4c2cb47cf96161da43b787cf0fb216d429b88e10a8e13b42cb40898dce010409b80a3014204cc5538089083a18bc356828d0d560a3c3238677043a2a44371837306f615241338aef803a1e363a7878c9523087437f8aef15221f0c3a7801d047a152c278865e95231e343eb8a9104cd2bbe10e853b01fe1b94133876d0f1915f629c815f0b1a2c2c2be4a918dfe10644e38723161616d2539c1370076268c3b487ab15222bc44da8aef11c1299e56e85470b1e17742ec8a6714e61f52588c31f05112bce57980e713be2c4258ac40708b92c4e193840508b52c4644f873910ed2bfe3178add0ed61d64581874f0f6a011c4c88515097212dc29d81010906127457f86e4883b1bfc580841d02612bce54d8af2961f0ce40f5845e961b076c0db8130961714e42bb854695e71b9c5794afd8b5e0442579c6ff01ce0db41c18237047e21dc3a287431126227457d8aa715ee2bf44d18af2814f07b40534b098a7216242d6857c960f14dc29d8b058f4e044220ec6ff036e1072581c7690ed61eac3a7853b0a8e1524276848a960306b40d7872283ef290c0fb4aff8bfe1f5257ecadd0ed61d3c29d85470b1e17643ea86750e3d029e020833d0a36029a578c131026e2a9c01d876b0ede1eb43bc8af102212bee37f85b308392be61988ab70cb619743ea4ab78d5a1a9c2888ab695ef1bfc20d8af58cf61c82579c76b0f5a1d3c578c53b0a8e1524577c58f09152bb6338861a95d710243914ae987f22b62573c00b01ed2b9633b86ef0e3d2b8e1eb83808197032c07b4ae18bca1a8c3924adf81fa04c256ec5390b12151a56dc6ab0bb61c9220ec41d0e452b6623f84790866271256bc23b108d2b5624a86710c312b4e11d838695a316cc0884acf8822104c3ac47c78a3e1d343e34acd8dfe10244964acb8ca21a62564c1ef03c22072563c0e1158b16442a34ac3862e09ea560c6ff12592afe37f8ab4957b16242c787c4957719c43534ab9846e08fc52f450d8a2e14345544ab78cea1f52496c6f112592ad637786770e412ace3ac87b509352ac60e381cf0b092abe1fc8aad8cd21c4a555c6590e252aa62d685b311ad2a9e02081ed026d2a960238631051d2a8e09b813100822742064c53b01fe0322550c84b153f199c2714a9d8a76151a54dc0e713bd2a663a08712952f039c1c04a6d82b229b254ac08d0fde1a0a549c51111ad1e5e3278007800e1e5c15a48e7818a0584473810e87b70cb41ed4a9188321bcc1b9894d07222a3e12c825513a12a3612a823505151dce3b9849c86cf023c1b34a8b8de60e42544c6910c312a1e297873b0d9d2a16128839501fa053c14e815095070fc44614a818eba1f7253fc6910cad24ae1aa892a94fb0aec1228269046129ee21483eb075e11d44e28117074929e61a983b308e929d652884e2929310fc1ea494180b614b405e47f986de0dc43a947f782ea093a3fac7e1079d1fce21f83cc8fdb014405e43cb87d60d241ac88fb079602523f1c36b07251f860bb800e8fbf0bb433184e28fb70fc44a447a98df229d23adc7a90eb51e7e3d4879e8f071ea43c1477b8f521dea3b1c7a90ec5136e3ed84da811b1f6c04640078fb6001a3aac7ed0ea9180e3f986028f1f1fcc3c747778fe61dda3dac7f30f691db63fb876c8fab1fdc4a0474f8fee1d3a3e1c7f70fc51eb63fb87ac8ed31fd43b4477d8fea1df23b8c7f50fa91c0e3fc87028c071f84301476d8fbe180a26dc7c309b502363b8808c8ed31da404647598eda0232003c759000d1d563aa80068eb71d6c00349658dea2592036c3e100d927be1f889ee884b0cec2124a1f8762287a2d8c6f90b61253e1f8894e933716944cd48ad8dee22b2465c3b3119527d631d89f4931b19944c649798e6a25e24a6c373129923be1d688ee93ef18dc4fb49ff887e1cca45ec3111179260e18a89fe832306444c14a778e7e16fc2fb4a758a6e041c2a949d5893e) (ReplayFast.packedGroup 6 0x1c4c28480d101ee1d2424084910706175444485f512a132b632286570ce21c8435386ab0dfa13ac26d4cab81de036c3d38bb8995303bc06d81ab17a5329e6528245106932961f8893505760b9c63682ee87970fc449a82bb05ce0f2c651cc6d05d90b9e1f882e7117d328649589fc8fbf0aec1f883cd07a6071c173893506961f7a64fc36b138d0b9e15d893507e201f403984e311f624ec1e981c70fb61134606831b05ce195a64ec66509c51f7e176866b0fbd326e02289da9933106454540e981d21fe249ac3f102e224d264bc0e70a8d035606a8a9c992b0cf41948aa8992710bc1e64c9184821fe2647c2b30ea532363308712991701e41784c898e460c1438f442b88560b0c1e64c8786da0dfa642c2330b0e2932641c2b705d132060b883ce98ff194c1e64c7d913e31ee207885898f308fc11b875298ef0ebc1d24a438b7e15a42fb41f5948607d24fcc24513f131d61f883ce98c70f4c0e78c6295db09445764663857e198c342865698e703b41c04c7182e21612637c3b300b2053257ac6f315e9032606a80c88ecb16bc3b24c4d8de23132455c6f911552e7e37c8b9e97b31bdc5ec4b91875a2e425dec00b1779022613f808891df0eb44774b7786da2dda064c377019129be1aa8a6e98531cf46144b098dfa2c22461c3f711852a866368aa097db18d45f64c6d8cca29ca635c57d108d2abe3a18aae98d305b40074c6788b6118420281f10eb13196117827a98c70c4c2264c618afe174a62fc2bf07a530b61fe86650e251fd60bb800d001213843fa8c2d07a52cf61fb8b3c98bb10a41d14a6f848e29ba62ac565098215825c8cc5517222852477c8ef04da0d3462e802305493176048806311dd316e50a8a5d01293166136843b0745315e1fd85a50e25315623b8479069a2f9a629c11f0ac9314628b81f10bcd313e28b85e4989b16bc49686db0aa1312e1d381cb074531260e78564988f03f45044c45887e1cb2621c26d088a0e8a028c35500a2091c1564b5f96be1552620c52d099930fe11c8752838b03340e24c3d8dde10443408720987716442f04c3988322b0261bc4ff092530d64398335108530ce43c8335109130c63cf87c4985f106455f4c2d86260b22615c42908ed30a621b8926984f1bcc59d876b184b16cc3914c238ca21a7a610c05f0559115e02e82ac85eb07c422b83bf043e0bd445b4c1f83de268a0e2c1c50249307630d84c10c41306e3428620983309d41d3402182a200840aa4025804a124a60bc3d908b93056004800d0495304e270865507a603340bd4c118676116a607c6e7081e1c8a0dec1bd12f5303618983170461302e11d8828981303b44da4a658cc62992141c2830729301e13883a6980b044c1d34c038a2a177a600c6770c192ffe1d9835f069a285404a83a9822e0ea22c5c58b0b5a177a5fec695086e1cb25fdc3e517f316444f14bf7813a25fa5fac3b1022e05525f9c27117e30ec44c4490d8e6a243206bc0d707012fbe3458bde97cf08345f34bed8d0a25ba5f5c6850c352fa62ce8bc297cf07f404a4be5833e066c282808097c7027404f86ac97c308245144bc38b4a138a187c43508f211dc5e1830e97bf16fc39d872a97bb1a2c39581cf0e592f6e04f809b0bc92f664c3825b0dc218325ebc4970c212f561b5837e97a7096412a88b685070a0c0994bd182660354072874e85030dac140845a979f1bcc30f825111fd0a061c8828106fd2f3619c8bcb83e211825e4c1d302992f1e07e83a6978b1dac3ac874f0ff2034c1c04bc3837e0e92309c2510c252f06208841311ad2efe33d867511ad2ef6123807905e20ba432982cc97771fe45674bb9818204325dbc27507552ed628a85e497670f9422e4bb189fa124a5d7c5db0d552eb63518a930df61c82597c015026d1d9622f8725125a077c0f8867b0cea1bf446b8b2f152613c42ef406f8ed21d940374ba38df62e8a5d5c5370aa12ea64a88390974f1044195845e974b031c0864ba38dfa235a2afc0fd0abd2e8637e871e9527146c5494b9f820e271c3718552973b12542ab4b9b86d62a5a5ccc48b172f1d6c3d84b958a2a18c43554b9383de117a07dc6db16e103d607a800901f52e46106835f08fd2e3e0f18130971b10345c5c1df08b92e261ca83910eaa06d45c3c779021d2e160aa8153040e03e25c1c74f0f6612625bfc31116fd2e060b683ce96f71bcc5bd4b7f845e0b221a7c363069d2df607081e102612dee1b5840f07252d5e11f8b5696f31ed43df40dd8076037409b4b7781be2dd61ef838096e71b743904105858a08c2080c105020222da1bac37506ee1d3a349c6930e592dc637885af0e3d2b56378855115aa1c7a468c33b11a12dbe32586e48ce71ab4353851b0a2219ca5b6c3730832261a461c35911852dae34486ca96d306ac0db85e096cb101c5b2845c86f70dec5b3c53b0dc92d960d483c096c70bec3de441586e610525b0c3730206105a5afc6df0c1d2d76343872a95eb1f5459d8af511ad2d6e193841108b52d6631a82750c3517d62d485f4967b2cf423a4b578ed62d5611b874e96a70dcc4c34b5188321c825a7c41907892d363e4851e969719fc3904b4983d611825a3c6750e412d1623a8a5d13892c6658c848a9687022441a4b41886a24da3f3c3dd167d136e26d87e70cbd2cf64618a148f8300ec3e04235846a))) (q (ReplayFast.packedGroup 6 0x3484695811b14e615ac68083d919f60cec14482511a2534be1be85469a4f10046084a739a4e348467d87371a5616fc39586910d2a233452185990b3e138a3ddccfb0e6e1bb41f283e307b229cc2df872b0d221a543dd881317d223342fb47bb8b7e1eea539c7370dd628d440d884310ca168c616843f196e29845394d2790ee34ac69086ed10b234bc449811b19f61b5c1c080ef01b60dfc4608ad7046e1d4c3a78c1701da207c1fe8d269a5f34bc698c3e5103d34be1ec83e307ae046c67d8d27908e21a421f82e51702349c0074d2d81e6348a695c6eb111534a64f781711785349e3ed8d2581e6013c691c207029d348606588089a3f0ec413883a097ff09c45ff4d1d80e605fa68bc3650d9d34562e287329a2310d4684c11b18ed23c610988f09237046c48d4cf58802117257cc05501e62be2672c40b0656116a668c207012929fe15f8a7e993b203c64e8826958b03b45624c178da21b5c5898b650ed60ce46334c0786ba1fa610387e894b716fc52d4b558d8a2d0605d86c6966b111c50f4ae3894626ba507c6d707020dfc00c80db16a90bd60ef82f4940b016c04a496b840e055a4afc3b1180d228602a802102a602dc01682a290b7116c59a82868d1703c400744d981b631e2107c66d0b4a305a065ca05041e1ba43768cfb0e7e032c6848b4110b5032e09584d9140a083c3768cfb1142339439f85bf12d60f5c42f893717fa1a44345842f123e213c06583df102522866688a3490bf1cdc39544458c42257c30d420f99ca083c22286e9141d111610788a11a122814374887907b21cdc435843f126d083e107885f140a136409587370dda2b8c42885bf07ca0f8c1ec872b102620f442786910b4632dc3368c7109c5083e1eb8a0509b21b9c095820f0e6e2b8c2df89370e5610fc348868b177a111421f87370196111a5decd1713f70f941ec88148197168c0ff87130bf2149405d80af0cde06940d08bbd0195083e1eb85d510fa0f941f183d9104a33d4426886f13f61f6c107835500e606840b8816d001e091c3f6898d0a4a138a502c4d919f61ba43768d111a2a216c0738a05075a0f5c6874d158dda136467d8d1110b23346138843519a1344637686e919f6136436b8d15112a039c1c0885710ea0f5c1f283e307b220744228867087e2e044fd83cf14a2003c0b887db048e34442714d1599ca1bb43748cfb09b20f5c68a887910b60f941f183d91042212443582e5087e294468dcb81079e003c3ed8171048e0d5468cc9bb09c534563768d1510b1345e43083df102d345643b80e709b209c467d81ef07b204c407e8d139a0a21a2571c6eb15c621ca688c3550cda2a0a687c739061d343604a8d0b82d2245a684c6e90dd62232571c6eb0dd228d4446827115c5341e652889c9a0b10fc1d54ca58c5a2202571c3e507b2206c432843f194a245a480c33508c11366374889b19f6039c36b8ae309b21ce407386ed0dd61b5436b888b10b210d4480872f0d2217141c18c9719de161c53987129a0318cc44044d989b2039c6808cfb0dd620c43768829105a1cdc49b843f10560f6450244d990ee04ac1dc8d010baa136437586e919f61cdc44585bf113a234639587c98d16226a26cc0e70dda1b5436b833b0c5e23441c083e31666325c4ce8a9109b2011c4c8828d01fa09441d3885889b32c643d687af0f921f443f2851d0b2e1ab426c865e9a07039c1c14d01912621dc0f786d7152e0f6467d86ed02560ee4073885910d210fc56f83a499ff0f644154cfd8cce14843624cfb8dce227a67cc4470e5e1cb42e58cf78d1e0252187c30f120133d644c85a3104932762ce8c9c99e7094420083a099e31a2c30d4cef94262b5c4134ced839e072c2b0417f833606942c0817e99d725642b04ce9873211ea673c0b100c1339636b8a9691a30f944684c178e921c4a274c5e109d217925a4c409182d088654b89850dc608842a4801d178a0cfc5a448a587c62292671c33f08bd338604f86aa99bf07c466ec33f08c12cc628d8b3099b7094407e83a099b31d6c3dc4cd7841229e266ac3ef079d334e469856499a30eb41d14ccf892e154245bc21d116d061603c81a2830706140c185e0999b08d4356828f13d6145428d875f0095332e2c389e280cb1dec55e401f8336007c0324cc986da2dd2663c3af041211d2074c0e9070d331606d8380998701e407981a499831b6c5724cbf98f21efa65ec5af11a932ee1178278997303f42ab4cb78b4632d61fa87129357039c4d54cb3959e2f2e1998bca996305b45c0839b019d32be0f8875c995b096c1c74c8b848e322a654c247004e0bc264cc3731931329e2a7860e994b07141d54ca3870e161c1eb8712994310a423c4c9381820e52545c36b081e2a2a16ec32d04760b7256dc37701fe0e52501c59d09c524d61288c5c91131bec55447df9896316404a46d381ce20221cbc38701de1fe21c7c3970dae0e3a2fac275176e04ec1d144918dc21b4c1c843cb94061c8a1b4c0db0e9d0b9e56d845e85cb0b943ef889c85cb0fc449a82bb05ce0b9464987f3079a1004221893b1942025c41a887710b231b419d86ed05de08cc3f188ff08be32a447e42e587e224d415d82e719460f2c35083f1001624d415d82e7059e003418f8ca5046609141728ca70c5e227c37383cd080202dc1868369017632b427185a5034a) (q (ReplayFast.packedGroup 6 0x2fcc43985af076209c41d3814581fa1072028c01f076209c45378051103a1f7c6958989094229dc44b83b1074e0e8c0a2840108ba116c18f832b0546344c11980e880a329bc00f80511a5615bc1d88271023626c468f8c190802003c22e80f300aa2f22028c3b104e20f641f1886717e621142b783a713f21f6c31c811300a2003a537c01f1a5229cc3efc3b104e20f941f18bbd10220e9c4fc8a6f0fbd34a600f8d2914e734ac53949a784e2269c4964d2b876209c402f863905560c7c4d3845a9a53007c1d8827107b20f8c694886f109a0e9c4fc87db14df044c537800e9a53007c5f983b104e218141c4812b0ade129c02f863918d20aac1a3835518960252627c1e7189d007e43b801f1125349e689846108ba348619c8ace9a27075c0f2875899f731e407440d786e2035a26cc5e109d216243ea401f803e15ac2538605071204ac26c8b63176e242e5c58bfb1216206a5b1c3e514b6209226cc01f16c6227c5c5856b094e18141c4812b09b220c4485c5af174a107424d890b018d2e2e2098b8a818f2ee408680c7070113662b584a70c0a2d6c67d84d908c211745a48339082621945598ba489b3077c0f88ab3174a21943ac896709b2277a67dcb5b0ad6129c30283f5182e118422e83390802104c5598d13174a0e5a60bc3f516b6129c0ef81f115662e941cb8d111a4e083a5d2c5af17550e5e421875904760e5c4604b63803e227c1f183d907ae15ac2538605071204ac5b1882b1062209c2d78537083a154424d87b30f721ed43bd8c171a26178427484010b121f5437d892c96c70f642b584a70c0a0e240958b6310ca28cc5d24b6382560e2430284a70ad631a41eb8cfb1a2610045b14d138ad6083c2d7841d0bc203f42c38d130749083e48b817114a6344427186a1041d2d8e58f845f1a2216bc496872509d21bec37e8b629a23223c684cc070fb533ee22a84a70c0a33ec2c785890bb21c8c36d86fb0faa1ecc24d8551111533ee22a84a70c0a32f4445425384a61da265ec5af125a313451285df0df61bf424d84e716f131a61f188430b5e2e9629b841d0aa2126c3d987b90f6a1dec60b85e109d216243ea86fb16e224b43258413174a1b9260bc53703be11545dc892d15ba2a4437d87be81d303a41bf4bff97f615bc40c8825101e204408d832d047623044e0845b10b60dbc1b881f1159e00fc3a94bbb90362b3440a4a0f93f62fec412880f141e205200fc01f15712ede5fd882495732fec40f4a5f90862b3441f401f9076007a507c36d0dfe10245a4894792ce277c22d823f128d20ee1eb83fd07ea08c441d884d131e21ba118c2311056209c1b686ff0812259c1df82d108b508c660b8b5b141e2d244b38afb13be07c41184a0f907e0cb44e088c108b607c45dd401f803e227a22cc1f1157108c611b8a5e803f15bc08d8bff046215bc08d855d003e11645db840104ef1854595845b08ba20ac1b686ff141d007e1d383a5029a09dc00f4459846215bc08d855d0296116406781590c2a2cac415836d0dfe10241e04b2b9656305e11f80ef070d18561ec886888b3003c0088b2b19fe24846808079034a05fc0cd85a50e1a1c1c0478959038e123c2988565075600cc30b861504a208cc362828908b20cec5a4886c846315bc08d855d04622ffe0a380f101e63064007423182362ffc172824904612ffe08d8bf1029a243402780a918d2066a5f8ccb1001e243403888cd034a09242ce85a50e1a138c33182bf14a2341c176865708020c7c33882e711392cae595836d10d12cae1c0837f10d20bd606d86ff08122d2417a845a80f7169403d81a49513077c2f0401f8896023c0e3801e94ef09c431b861e94e70ec413889890add296e4458cbd103d290e4188cbd101d28d65a4845b141f277c4b380db01de0bd227ac14309e92756078895f81e6003a4a3c0db05e908c613a8231176e04141e486d6919b081c466490d8f76251a466c04f00e2217e0d280330b4a123a3ddc27708760eaa36bcbe9033d15760a484f5840e23d2187c11f019e25646294217823e33ac0674023804600c426640cb8dd2226c37680cb19f60c3c2ae890d146a200441485bf0ad213d45f786d707661cfc10b8a770bf613dc299835f0e2211fa36bc6ed121a214467d8a35019620042ae85690b7e1b5c39b885f0f760e0434a80ed119a204c2d18a42921b24341388d2b17e2348249bc981166924362ae830f19f61bac06587fd1062046c52d46d182da033a2aec6d10dda216227ac56b093e017c31c89d51512134427a84e30b8a1572368ccfb061e1bac69086d10e7210d41d78bfd11e211f45ff8d0910611b466908d2b0236257c67d890d087e1004187882d10661b44415490d9a4234ac08d830f1a3e20d2368c3d90da21b5c1c080ef01b6116c22e82f506fd201e33682f0861f1bb41878d2110b233ec688890c80eb169403a81a4861f33ec48687390dd6032c36b8a35100e0ebc18783d707f22304421490d99f61bb40658a731a5624342b4880510021cdc5f789371016100421f8b2b1005243643b86ed10b233ec48686d71a420e04068837f15ae224c07680db141e207c63c83fd182e21a421f8a511a520f3a486c6ed10b234ac5398d2107b233ec36a811b1a62243456b837d10d2151c48a85871a27051c4f7490d87b233ec689889d121a34ce21f88689a27) (ReplayFast.packedGroup 6 0x15ac07e894f02860b9a4a7c9a711190b9e4a785af05ce250643287178dfe10241b683d914690b9e2d7805f094e0ec462c8095012e250444786770c4a0b9c2008acf07461ed412884990c210b9e33b85af07622ad41738717063e30d412882a314fa091c007494f8762253c04a841d18b22bac432494f812e10744a0888f0cee2b9457f87250df61bf45e0494180be18ec1a78941123a0ab4014800e89eb0c3c032801f09e9246648c83a089eb15ac252805f076209fc09583a5074e1004134831709ea0c9c60c85af129e053406888d5177610f404a896911c2208c240863b1881253e1d284010a6e0e240e988f5012e16bc2a989690e461c9422f84e90eca1bec37e868118620d0a27ac4f5129d0c3e00f8065176e0ec418780d10ade046c1d28401094622bc6038546915f1b6c45747178db21c5c306430f80ca0ec42b7811b074e09a400f84a3061e2edc0078055029a074c4e54c1997f620824e5c9cb180f164440f49cb939617825dbc56f02360ec45db8bff81e22fce07983a704d2003a5dbc56f09462b0a575c6ff15d52b0e08d83b1074a0e9c27a8317029a0164624809494bf176422e4a31874e2b0c1d248af93961c8a44cc40114dd22562ef8b0108b3028c52243db88aa1782118c777018d04f65ed828e80df1f7c439406590ee007c032811b022604f40a1806f113220cc5e48833112a18a4252812b030227e45b18867108a0fd43ed82e500e627b4007819b0b3a1694271856f0cca26345298c07115e18fc05d802280df01bc5db8065023601bc07e89a7064d01be44f8065023603f403789a7106101be032813d023603f4037801f071204ac2b784a704621164204886514661072118c3fd071204ac3ed89ed0b0e08c4200817f041d08c64d3823080df007c1c4812b0ade129c03783db14bd01be0c083f5146210042098411079a0abc03789a7108501960328892979320745b2c3e501ae33ec5ad8d2696c70f8c1968a6f047627045ad8413051e283e04d81f493f31bfc1b683d916922c4c5b281f50812028422d49b787ea21ae5e389f880cb019444f4105979227e2032c10500ca290c0328105003e04ac435490b903607a41f280d7136e117467d8d2090d715bc253839987120e641938a0f174a15745b1890a8abb16bc20e83f307120f2420088bf13f10f2629b85af12d224b439286fb0dfa1a045f9807087330c9c2d7841d17f620843b28810864f2fec40d407188be13a41e48327092e1ef2032c10500e201944158acd106101962b784a7003e0e2409583db14be0ff422c84010812104c5198865083a05fc2c3855d07560e940a38065034a27b40cf8273045608bc03e809502d631b4271871307320baa032c5870256051c0a481a5033e01e403e800f017e05bc271810d0c8a019222cc4590b5e2b34496872510d61b6c37d86fd0cee1a0420e83c917e7077c0f8869c88b3223443286ff12ce2bec5a489df187a11621edc3db10d628cc4328765083901c6082856f094e007c1c4812b00e20b945e38401146220dc41888270b5e14dc3b28552978f0fd45e44a3185ba24b42d785370df61bf4392841d09e60f240ef81f10d3a2d6c3408c688d3b2e8c3b78a910ef22ee2038c3f5128a04142b7801f071204ac0388837106214dc2d785530eca209c49f869d074a10044b48d0910711a7641383f50302051c0a482db001e01e404a819b034a301c0b885a5193a1a7427182bf0cad1d961f18b8b018e1de43bb8cb30ec9225e19984608ecb2e2c392845d0d0207c43b7407187ea2514082856f094e007c03886d704f628141d08401112e1d94118494f93aa053244bc2dd0ecb27542d7892d029a1bec37e81d309e60f2236bc43b07420c441e643c988be13a42f283390f8d0b76537884280e3007c1fa81050ade051c0a4807113f2100411885af0e4a19c416e83c9129e066a16ec3f507a605c416e44f3867618bc3b242dd98da195c5e189ee85b705b4518809484632234314888d1a220cec33b82e680e305240a3801f07ea2514082856f13f232c4200843b00e101be1f1823b065a270416e838705b607c407784f300dd05fe20985af136a10742f08bb903e21ddc567407194de210c424800f0b5e313429b862912d21c94304884b012a01c44a081a5063e161c22d8d2f05110416082801f0ad6128c1d383a5062e100413d817f141e08c4225cbfb101d08c644b83f3178d05fe08283a7003e0e9418b8c650ad6128c0bf8c49089505fe2b584a307ea1b5a082c149028e007c2b5823117f6203c0bf81051056102413b4231803e15ac251817f0462283c5e383d707e62ffa5e3cbc90802225c15d86d7978e0f4a118c17f0292051c00f856b0946041441d82310aca16a44ac819f0dae1c3415e86570ce21c9435cc40910d10e663a486b90cad041625182e507ea2f241cc85650492256408286d697930eac11783cc82ff007c2b584a302fe159440f85a911a92f1e4ac8564912f225c5378a7787ca20420bfc147003e15ac251830f029205fc1fa89450aca25642e78a738b3a067a0bfc149028e20ec0bf823100f2003a118c921046105fe539817f0756024c13d4a7382fe071c0cd4a6f87c60cb422d49f987560f34188827a934f16bc20e489788b6117419681e910211f7e2c88c0880a321cc2d78271134e1b6c5e38552803f014443a887d003e)))) (q (q (ReplayFast.packedGroup 6 0x31641fa80fd128a240c562868b0161095e1d8867d01e2095a0a0c63b0281095e1d8811b17e619f2118c11301e2054a107ccb90fd1050629684d0809f013c44940b7836a154a054cbdb0519013e43b80b7009e20dc05480d117f61c5c407882b01e603c400782e5087617d205bc141041e02da0a0c20f0152013c52d80f301e2050407880f3001e0b9442388990be905064a7800f05ca03f41cc8140841f02a406884bb1572046c05480d1003e03cc078800f05ca2f1c2008256828329bc42440a9815220d2063c5371492289205bc12b071218545c58b5b179a0bd451988650ede255c3bc80c6815302a430a8b2a81532fec40f80a9016e013c2a681410b5e007c0a283f5128a02c417283f50fb6081c0a7805b17e102de2d7801f12ae03f405b884682830fd44a2801f129e03f40a0884905ca24fc3ed82071a4a0b6c0074141803e0f8c491855d182e220a054c0a9103d02de1f1860a8153013c00f83f50152251433e80b1022605043ed86c912d502a6054888d016e050642182dd07c6248c209841103e20e5a05bc3f505ca02dc089814107361f6c007820f04f6233205bc93f05ca251405b800f05b6081c48640b7801224343648d2c81530fd44a2811b04621eec04a8207029e02a4675819a809f04ac05b883310ea09cc00f80b710ea013c419862902562d9440e8b6313aa0b94422404f906604ac027827390ce2d944fc404f906618a40958b65103a2d8c42282e507e2013c3ed893f128a081c16d869d02ad013e1f887db127e251410389ed05b616742d2800f09c6013c696839b14a5035e06b8cfa82771f7c40b40b790ee04ec25f80b682ff03444ef413b803e181409d8273016e0e24095817f148620c407980f10b5e255c007876505ca209a0bfc0d1025605fc48589d505ca136442142738236158c51883a7074a128c006800b04e610f404a8a05170902c60a981510dae02c404a46c98fb60b9434ec04f001d19f608d815302a202c447a463f814a17922aec32d0476248c2ae828e8c170cb411d892310b615760e98a3c84632b8c11889b6827704ec43b42f58dfe102417a44d987c62b4a1ccc401178d04ee1cc813b097f034425dc9df10d104ee1cc813b01a212ec5fd880f01e603c400782e5178e10ee413843b08020f8c3918a5f139912ee55c812b071205fc1cc813b01a2007c07980f1097627541728bc708020b7225dc605136e100400782e504af095c21dc6dd19de0e0a1ccc0b710ed0bd61ec836d128e117212bca010e4508c621e843b012a281469140b7816e16bc29b823101fa154a118c0b70256095c2d7854d0c0a2e9446a84970732203a0bfcba50b5e107429b83c9082610440bf82310b1e162417a8bdb0d3a19f446b42f58b12163c31484970b5e0a3c146823f0c121c7c37d8abd0f7e1dec3d78bb91639095e05b8ba5092e2b342d7841d0a6e181400f838902561d9412b882f104e20ac1fe886b128a24fc2008a05125a25a4392814f0d02074c26c85e5014a117a12bc12b07122e942d7841d0eca153430284a5003e0f24314840108260bd411884bb029e074c2f284610a16132c24088e101de036c1be8bb905121dd412b874e897700d44f0828c8463104c19c845304622b3a17ac497159a1814431855d108102de05b888a84f7245c0b883f5079a08b40078029034a16942718a530491085e2d68b24816f2ae400f84bb138202dc302811b042e18fc115c2f510d1085e049843d07562f1c13d40b7803e181457180b700ae08ac10b811b097e281205bc22b003e085c08d814f03f6081c04a80b7097f003c1398c0d075502de04a81d3169202dc1d5830b062212fc41586291246182c41f807907fa15f417844bf83a624c403c83f105d102de0e98401016e0c4c21d845d07ae248403c82e88457007c3028ae3042e046c11989d900ae12fc007822b0756073c2b044bf80ae046c00f8563140a12fc007827307561004186831b0876259c415862914de182c41f886d0cd21b224ecc60515c6085c08d814f03a607ec1038095169227640078273075610ec43449d98062134c2858a010bc9270624a89ae8c7f259c43444bb803e181457184bb098626ba17ac2f513bd12ee00f860515c6085c08d814f03a607ec10380950976003c13983ab080210ec30a845c897702540e98563097618fc0198079126320d449188468c1719dc30586110db209444ec8ab48c7f181401482490c7e0b3c1a586a118d60ff45a482ed056e21a2491c3e31381007e00f889e91f3122c2a2487b80aa2b141a38247061f09b415142e78dfe1c8200fc01f112501be22e845b01420c8c0fa4065939628d200fc01f05ce01942d485af10e6046c2b584a30ac90196173806501fa046c20e887280cb0b9c0328817061e01ba3f4c5510db61b7c3918cf30c1d0196173801f10f201941d8830f10e615bc02f87e9080223e41d0826d158a003c0788ac28fd3017c1d88ac112d2218443d89230c762b14498834f012a1fa447544d98df61a745b481ab0b1e13645a685e4861f01941d88929061d2b1602a80f31587272c0a68a3583f60252187c01f0ad6128c0328723115e1bfc430830f158a205a187c3b11246268421e80951206272c187868a8cfb19f45b842f580320f641b682f493970164103814c89eb07ec668430f81e62b0a173c065061e13d40898117003e) (q (ReplayFast.packedGroup 6 0x2f4a139c05f091a00ca115c2390d9107ee22d845d11fe028417b88b68003227c0008892829305c42ce81848003000443b406587ce2fe2000c00103f604ac032858f07ae103c22e81df03e217646078a8b0e4a0c0c5d1406580ca0f5c1b5838101de0522045c589011616cc279401188be00442f34065881e16bc1158ba8803f16cc544401185ee09ca000c1fb081e0194000801f02562dec54580fd098a1b0c115894110860c9c172825700222754007814900aa091c03c8587029e26340d181d302e2117c271831f137508ae20785af0cc608ac2d88ba50e4a07c424b83030a120e5a262c1fb16f603f4545840f17f60194000827f003e04ac2a683cb0ac21b5c37f86fb0dfa16a44ac872506061314008814909e71c9455e84f30f3e157433b845f096a0d0a279c58f0e4a2af43de855d09e51316408883f18c6245a0a4c40f15162dec1c78b69021e05243bc825d0ede02960f8845f014a179a008c0ef002223f2115c40f0b5e0f245d2872512a218241c8406580ca21da0a4c75b0eaa1d3c3bc810f0116021c5b48c270df62af2032c00100ca15bc25381fb081e0dac38b801f1516094426288fd002208ac193894102920b944ea44c59516094420784a706d6034407781490457198c1e485b103e225920a4c05f064e25041728257001e091c03c8033131a131424682a909c6052426c406583f61c5c000801f00ca00441198a8b059e09fc3b280bf01b614ec2a48481157208ac1728af9001d00460088ab904560b9412b800e8ecb08743a54065951609445bd80fd17f615ac2a6836b17aa259c1c183d701a203bc06d87651032218c1728257001e015412383990292252c032476584a20b3c13f812b0eca188c683886915720d5c1728257001e015412382a68ecb103c3b2808b010e16cc0ef8b69181e2ed422f86fb06861e7c55e4765821e1dd43bc87770e9e1edc12e825f093a1d644ad89da8e2f07ec4238877081e1b0a36bc3e3081e0dac22e838103be03bc06d8b7b17aa043c11c87a689b30fd426c46d1848e091400741fb803e21440008bfb0da2204c41e871707fa213c1728257001e091c0798079131a2fa40d289ed03f602541a38c828da3214463e86c28d931d3c5e5876a8d870f8c5c5845b08ba0c8c19987590ed61b0c2c785d917461c8a361c9cd01de0da43fc823906fd1ad61f188c080030004449469d8b5e300a1e5c3cb0fc50a061e6828107a5198e2d7840f181e1b7436d86fb0dfa0e442d885510e4a179418186090c7f2a4c34187bd0fe2144c3ae455f87ae0fd4639881680a319dc028450d977e2e8c39045098e4a1c8c33d8aff174513ce570845e889714dc29d810e871f036c54e42dd87fa2ab2140c1c702f5095e1fa80f102da2e041e982bf056e095c0cd819f00fa280a13dc16d18be138a0c4c25b0c52184446284950abd02662c880ed08b2151c3c087590a76079c0b285e701320622000c00110ed09de5b9839084e702940468bad0f3a0d0a000cbfb0002203c286844a818f0a34038cb2700950006225840f003e000403888310b5e0b741e48c0f0df61bf447f80c70e4a0c0c2c78abd0f7a15745da4071889600042078a3911fe096444585af0b6213cc2848070800320d4225840f00020f5c1404231881e28e2000c44b0a9a103c118812b04e6000444d849f04ee03f44844277871e0e4c12886dd148e1c82000c44b081e08c4440827704f6103c2a6812b16f623fc537884701fa096412a82e50ac2000400789590b0e061607981848897007c42c427b81e209ea038c5af081e2c7c60786db0df61bf42a880710e4908c62258875106608c45e4444b889621da22cc0ed139e151c29d8c78889708c422c844a8c1703b445a455d83be32ba22cc23108b214362078d310501116600f8bfb102508c64498835046221da1bac5e108b2177a118c231003e31ea13dc1150da108c643b823106ea09ea284c1f1072d0dd62b58374889b336424d4375894e18141e4888a84f7340400f823110b215bc095883b14de09dc423888111fe095412c82510fc61534000858f04f6186c30f8671092a1c943908c9b111109ee32186630cd20b942a680010b0e1c4c36186c10d6a18842ac8c7109c601f44c985090062092a12bc1c1089908c600f812b0462129c2b5825704f60f2212bc257111908c600f812b0ade153442c88830462226a000cc5116d21dac3ac83750eee000408744d982e229ca25dc0a303e912d6050863e8877143425a43c9974a24b424d86fb0dfa32f41cdc7b30b1e1f521ccc07910bd0e5e60787250df62a521bac74f06ea14ec1c980c10a8d0bd637287190c190b762d78829081e303c36e8391174a1824392427b8b5e24b462689510db6261c1e4855284af04ac12b856b10aa20c4139c629081e08c212bc853105e103c441823184b6261c6568bd906ee254434085b3021e1dd43bc83750ede0ce459341458a7216da09dcb1316ad007e00f889e8163077c58a40518c1a1b64572404f9982154a00fc893009e0ec400f80b1027609cc028413b809e007c43c825710e604ec1d885af041e21c402f81450461083e3138497041d08c61d882311206257c0a942578762007c08d89af04ae128c40b805f02aa074c2b085a9187509ce13883b1023626c468f89031142003a058cab9009e007c12b888b0b5e0ec438b886912ae) (ReplayFast.packedGroup 6 0x99c4134257908e095c172800f04160154079824712660e6242dc79f103d214625d86ac90031c54331826304861e7c22888131002082c2d183f5114a099c41e47cd8f9a2cb443447cd86761e7c12186630baa098c38a8451107e18bc13b845b08be0f5c0e988430f9a2024423881f0b46099e12b82e504cd210e0d58b010dba0e4a3e6c4bb141e1f34356483f84862162244c4890a9509de33d825904ed06ce0d981b112a20e4a3cfc3e501da090c351c8b510b1090e428861504c6198c2ea824310a2116c19f832b08ba074c45288090d460ec441f88430b460ff43cf86ff06da277c53683c08f3f198c2ea845d03a61e7c0fa89510356255c1c0886510a703442b48a1c9087210c40a483f908620fa428c6631012090c13188a5108a207c2d18945108e0b9449f8851012921161fa83f310211a8e35182430cc61754131861508b63044195882b10871e7c37f87228d471a8435142438d42090a3cfc45d08b602843cf422b848208aa0fdc37d03f5062637b818886d303bc1b444f789ee13e4389422b87c608aa1e5c0cb07950e661fe83988abf0fbc2af46d58daa22ba028c6ef00a10b6e1f882da82930fc40a448378de22e9240cc0cb13b9092e1f9824a8daf1bd436b414180ba050213dc3f104f51ffe1d7891a8fc7084c63747db81961f8a3c5c0cb11fd1c6e1888cba8d47090c131866310121c6c1eb86a3103e168c17288528d47098c452884684870f941218263106e202422d831f0762188c45489e71a0d090e1f2826310121f6c22d80ed07021b7455a87210d4603b41c0836f070e11740eb845b06560cfc19a827f011a344c3c58243002a226c0748d2b097222023edc3e50e37116c19d883484c71c541318c7c84cf330c0074263881221a4133826308021c6c31288090fa70ec43c6c9b911351c6e20086630e360f5c1f188430f1a207c42d88468f1b1fec3ff8b81190222fc529800f09c6091c336878d0fb51c6e200827f0826104433185d510120ec44d089b90fa6211419a884310321c6c42dca7d10a71f6c428c9d513d91c6e2288c350e3630ca40cc82110361c6e38d8818908b1754404846103ea025c50f47d387e60fd44088821066a19dc3e9478d86aa264a133c6b904c6099c404866308020f5c1f1878d1087168c2cf859914ea20423c6c3e307ae100440f8b810f1a211a133c66304c620dc2098411081e007c2ea826710691e3645f800f01e627ba133c33b08c212ec50786ab15e60a34147867704ce08fc3c6478f86e20e02131cc7b10120f94200883b134220cc2008809076226e41f280ed07020dbc13f8411081e2b3c3c782631086189444680e911c1210e07683810dc203a44708c0111192106317828c90772d9441a48378c5e20d228ec6a70d5613ac28e412182420252419c33f03ca1182074c0e90ef60e023f8c723161a1fc2418c1e11765088607382208f77039c098813308aa1eea417c0e703c20f944eb87bb8702261400a87ba8e3719dc20086d90e36183466d804e9033189433b85370826104420786630baa206407780db01da1f4c19f8acf0ff21d4c30086e48fa71f4c23047bb86de1eea40cc53707020e1c370836f06e218341318aef0a9107ae0f58ce28afb1bec37e857c8fe31c84391867b0f9d15f636d857c8fd32ccc22a8acf095a275c3fc802307051f4e25d86aa8f9b0b6414747bd8b3631c23ddc7f9178a1e7466e47b78b3e19b438947a78b32138a3cfc1af03e91e760ed8b168f13011c146477b803a1fe23b2c6cd0d9e198434f41678c760d3c22b826d0549047608e8167019d115e31d834f08ae025238bc4a50e2d1d8e02c81568e2f18ec47146d78a6e333a364cb7f09c2292a361cc9915da1c82331c71508a200422d8c01d0a9512b607284ac823f047c2b045038a0614145278315117115f63e989d28abb0bdc088451f81ce2b7406a8cbe8a130c04306404d8a96179c09b809f164212cc28f804d09e71d8c3e64011802221da09acbdb026912b601d813687b72a5c64889848497199415f82ea822322c41a1408b8b1e14442f34023802a039c0208047166d007e1b88cc48023224c00880230b1e13cc0f789d715e22a5c4d5840f003d008e00880010da62732008cab9004600441ec88690116103c5458b7b09e607bc4eb80e708be256c47e82f7017f005410e89d081170f5c2c783e309e607bc4eb89ab01ce03f441a884705ca007c1c182330116100442c8a53122e0e941d5817105323462045c01512b602fc2d9824b011502fe22f831f0466211c08880bf000a003c12180790f120bc43b48ba70af904461ed892d0e42044417d8a7087b7163c37d8ba3157a0bec3bd8afd0e49007e371836f06e2267400b874f13d61dd43d5848b096612b42f28ba515a1004601183e300020f6c284840f151600440f788088023007c0084509803e0e3c27981ef13ae26ac0738a4d0bce00544da854b1642044425987750f5a122a279c0011011008e55c800100462164545825504b2202436981ef13ae00ec551402387b221a4000827f0772131401187da87931bf42d6872284971bec391402385ca09fc1f188090da607bc4d58c1f01fa22041d28a310802181458f83c917262274635888b063e14b431a849f1506008c12544c587c6211a1edc6fd0b5a0f6c3914397846e2c1a0fdc0190fc603040fd4327808a))) (q (ReplayFast.packedGroup 6 0x76c11041e18b921cba0b2c43f074504162d08ab6806f00dc05bc06b113d00de03580e701961004228812b006e153429b80b708a607840f784550d460e241c086e106da27344aa8a9102ca1e943e884270b2e0bcc18283010aee107407e83a507560ee4138810510d11026312860c820b0784228812b08121cdc39a8ac907ea0412204c72d08121a6432a87f311520fd430688208d47114c22a80e70d451ae61b5885888a7039c01b840108a21c5c1eb83e507c60f6409889b501fa041c2c3885910d215340958453020a207a229c6a10e6a184a1bcc73505b90a6629b80cb0e5e16a42a980fd0a9a11440958409053216ec1bc4299825611442a6853701961cbc2d4855301fa1024396868705320de654d886685330e941d5829f06f20ee414c8a67150d1026396872f1a0a10242c186b9079d102648a83b91a0a0a6414f872d0d0e1cbc204877b08a6173427181c909ee1ae64a483f30565114e5438378881319a4159870f0fe50a7e1d283ab053e0ee2082c7f3122a0ee4682826d128a320402182b30e661cb439b85cc806f039c200812b006e078422a81050e6e24e440d8b9b070221541b6886514c21cb41fa83cd079e19540e284e307561edc5bf4105806e07bc4494037911601ac07384510d721c5c1eb845307ca0f8c1ec878113ae2b7443484010f3604c407e83db025600dc40988231022102448a8d05020a294449f869910420a4c14c87331a2a189433985cb09c6196404a807705e100de200879b0256100409880fd006e0bcc423885900870f3415f83cf02d2102448a8d05020a1a641498299012a1cb43828a82806f10041e783db12fe2a9c01b80428ca721744258409020a31b432983ce8f371a8439a872f0e5a16a42e286870bc22a8447447818d721c5c1ec83e307ca0f5c200806b01ce102c20688fd13ae2b7401180150f02207c434840d081610044898043879a32040b4879b0086232404b8bdb0b521ccc18a80948f37212c41c8c6d0ca51e063508735009a1cbc39685870b8a1a1c55087128e2f2e6c38b477b874a0eac1dc829f05321b3a38bc0e700d60e0438b84608d73100449c889280872ed402186b88e2f0db417c83db17ee275a36bc51b0bcd1b4633888f68d732a042db46638b521ea230ac655062a1a62244c5870111104629c854684c7149c1ae826288130cfc1dc8914816f06e405b43db835a2ce21bcc73b0e5e1cb42e18cf686871bac5d543238b06236a159c65516fd095e072848882cb1dec4c2406b80d603a654d8868813b0de4159895280d71ae412b86e70cc61754074806b013a116c22e80a103b605941a1832301ce1b420b2c25702ca212c1ed835786461d6204ec06b01d21b9c33181650802027430a881e86872114204409d8822095c0b2884b07b62b3c3ce889680d70eec35c827f013a078412b806b08b903a635c827f0dce198c0b282cf07e602741ab889c813b095c0b281e101c211742308137082202741a180e90f351b46373857d0f9e1c8a361ca1313091ae612b86b919de261235cc6e70cc6059441d881f113a19ae2d1866a8347068c0cf80731221095e1f282568cd71d0416e465385ca05a40b6800f1256322a204c84706af1d0433483570e263214204458d8466293212bc3d70dce198c0b2845104ae2ef449085a3059e0f646358a9910d9095e373866302ca0f8c63582570e82227212bccb7103d07d6390872306061f3a074c0ed01d22552088c0ef04820e1a037c1f50b1a17540b2825710b22274088881f0e82168c16e884707c61b9c22e884300dd095e373816503ea16342ea8809113a1d0432988350762044440f820b0b460b7442383e300de11740d781ab160210742be885311150446373858d02ca07d432980ed07ca095c1c0845b08ba1b740f281d70e420bec6898c910221194e0b2889d0e822d9440f85a305ba29bc4234409908a1edc12587a70e25095e076890e83eb1c5463e840910d21634200880902ca227430a881f03ea220412b883a8c2b1d042d183f5190232dc6468a6683eb1b9c20080ed07ca2d941c088350dc20ec44d089b9111607d444d4613908a3234389866915423204408458d8dce198a209c3910726098412f89d0873316bc5cf435581a6031409843278ca60f4a133c6f30d850046065801084c719ac36740318062003a12bc56d0762017c4d089b90e2d07d6200849714121b5c07e871d0c260e820c6c03f064d061e313888082cb07d40b280e71062095a0b2c6b903ea05940c380e704ad061e37381f50cc60594200840f082610440738187031a098c1f1845308aa04c44eb80fd04ce20f44098b81117e003c03c86d1131a168c1e683cf19020adc0b484e303fe025433681a506aa32a2133c5d50d420cfc1cc88bf14a222a42be82671a3620821ccc8490afa1894133433f84e20eaa133c67715ca1aac04f87ce84c708840fa418d83ea039c09584110826103c22883b9031a20a43f48220831b10041d280fd0f75061e1eb822082cb07d441881f503c22e9c209882e80d7104c1f2801f01c207841ed8781159e01ac0c3818d0b1a059212bc1f50dce07ac33185d50afa1fc2121c567094507d6065824303ea2bdc43441f58cc6098c121883f0baa1e7c30a845b08ba0cfc42181f48487216c33185a31012082c400871504c6090c3e68451114a1f6c07e825707ea) (q (ReplayFast.packedGroup 6 0x11dc21888f091370fbc3b84899942a11f2375c4350dd5225e1d7888d88f211fc1b28a149113161c557441b8662106a441c2d905aa1a9a43ec3b308da0ea447644278196109a43cc475079e05a4476450187c6118411d850090eb0ec413882a883f70ec42ae8c43166a13d40478d1c835706ac0fd438587be0e12435c10712990a96152826f0129219e2148c2b061711e418581bf12f50a0600682bb05ca0a0242fc30b04f121761f38ad290b716cc58085e08e63037c5c7469f8d1e10dc39846058c0a1a7a38bc6050e2d18563028614898b131444d42998c0a0a62154c2a91135215e678889a90a7181456545778c0a15da133c267113521264ba889a8ecb18143b2483f94fe226a222c445113517d62fa889a907b250c44d483b983a226a418cc1b113520be5fe889a90532f3c44d482792de226a410cbed113520765f5889a90372f7444d481395aa226a408cb591135201e4fb889a84df09bc44d46178c2e226a135c26b113509d613a889a893f127c44d468d8d1a226a34ac69511351a46348889a8d0b1a1444d427184e2226a31bc637113518e631c889a8c83181432046358c6a226a400c60511791a66302869884fb181413e46218c42226a30ec61d1135186e30d889a8c3f187c44d46198c32226a34bc6050d2d129630284a48c7b181431e44a38c0a128a3f9c47b08f20d4c1db453387be182a0d5c1ab08b913ee27d85328fe3011c53547e985b21ab209ac1ed02691f4607389b48f9f00dc03747cd87660fbc0f5847906be23ea3e0c3af19410c8e396872f0646260c1e64323801a0c8c1e7469f86361a7a3cec05f02361e7447988f0890b1bfc24247bd875e11d418f89c5022e05344e483a08f770fe453d893f11e1001e37f80068f6f10a41e647ab80b22cd23d3c05f0ad6055a34ec5150b161a742d785930bca313c0ec8bbf01d21aaa0a1c8f1028623ca3d2c0ef12aa00741c3479f80be0ecc15646138b22184a3cec56b14191e6e23f847906b223ea2aac4290aa91e5e1fb88fb125e231a3c7c3df06fd194e1f68789041a2f9c47d86528f1311e43bd847e8f0323ec686477b86ca23ea3b8c3b303d51d361fd8be08e2f14b4048863b0d9a308c2cb46eb8e7a24da351c3ed0852331a09dcbcd027519ae266814b0991183e19887c084ef107c13b44b38dfe23620eac10303aa04c200bc5910dda038409b813111ca2b744e985e10c1e12cc04f8103002e139c24587ab0ee21da43a685b7083e2d2a329c35108ed184e0ec85e08c1f16444e145a188fe11e421988ec8abb0ec408989cb166915561d689948a03116c144828f035a0c0450744c58c6a1a1436340d381a61e3a154c05f0c720aa210fc583137900ae01585010925045608a856283d711fc23b821311f5068e0b881a281870e541c881b5021d001e0f5801912a60f04390864f043e030c003448583d6006420c894d1932254c39080c1043a1e5a027c6f1009d0116022844d867a0a32213c6ff16a1106e11d8288877f1cb4189c3130cad0cfe2ac84a085ff041c29b85550f520e544e3825504b609640dc8ab3093601045e887b285bb18ac3c4418b9276062c39781c9079d0a7e200878a8023004443e4299879a185439642938a5a1b3213dc5af0aad098e47d8c7e83df0f1c18982c683d7106c1df82ff0e41076e26e84e10cdd06de29b841d0aa2042422641058aa615440858ab281d31c7c39282f9174503362018b52817f06fc09240b7836e1f6a03bc21511e20002035c6eb092e189c307403d807a121425c404d8a1e1464286404381fa1f6a01bc0b700d60f64434806b07ae013421f803700862b240ed80e8808702fc01bc04d00d60f5c21f83cf006e1144095804301d224fc52880cd020a2c7c0ed83e5103a203c22f89ab063e03f448a8d05067e0a4c34c89ff039202544ae8a7500ee201a0edc7370f6e298453a40cd927e10fc1e787350e5e160c0e48323012a29d4066829f04c5010e026843f00d60f5c228812b03b61a840f7893f03d6010a0f7c03703b6211c19a845e83b701ac1eb804d087e32041c4845102560f8c0ed8a5117860de432981eb81ce2b7a0edc3d7190206040ed87350c261cb42d2868709c504161f28822809b0134698806a81d30f8c53b404d809a02fe0f7889300d60f5c0748298809b00dc22f804d03d60cac05f885881d31cdc2d187b7185a03a427140bf806e039c3ed89d70f1602fc47e404d806e117c14c82cf009a109c42e404d85320b9401b845f0e6a19ac33482dd0b0e16942ce827b01ce275c2a58105149a005c42b82850099041618f806b07ae13140828834898b322c00744278fb6275c3c581050206256c2ae4299898a01aa0edc3e3109504161b580e70196041411f88fc820b00dc5878a8e81d316ec3de406b80d6227c0ed842711261684082843f01d104162d0873b0d4204142138298820b041444545a1806e168464f88588b43041407388b510a9090e17b845a83ff142c3524105820a076e01b81db1139041621381051125062e04a893b124d041601b85bf17de090c07e87db0b7e2fbc12180fd0e762d7442c8b7d17be1a3c2df873b103e07fc67c81050316166c27145978a5a265a121c2430ac915de2b28c550945090e1218560884f07bc213445386d60db44274427806e11721dcca670cc22272110c1c10891076e22d832b08ba) (ReplayFast.packedGroup 6 0x2c9c146874f0962088c2ef85e50dca29142c98ba2826b1d6429f8c78818f108420f87690f321d7c59d840f0b5e2acc082827b0a7e0e3406380e9850a0d1411e8a8d0e9d00fe37685af009213b4096804f083e10842078135167609941ca828b0512042401f808d95662eaa01fc5af011a1fbc01f874f01d2154436d86df16e208a4327868281d316bc2a784b10bbe1794522858b0b262e8c3ea8b6f01d1099602485af027b0e3420e41358b5e12d409e412d809210842d786ed020e13b42a98135072a14fc09680e317a504b62d781070dda155c24a804909da0e54128804f0aa61b6c5b886710c3a188c20f8421026a02343c88ab30a7a099410e827d176a252409688fc84fb20d431b889c809f01242d786ed009e041c27685530aae0e5436d860916e1013e02485af0dda013c12d862904fa0bd4276c6e30716154a17ac2f5072909f62d786df04fa154217acca705e9013e02780490832103c20085af083a0e2c3ef818d0abe21dc41a83991016208c043c3b3010d0e663b8880884fb1b643038b70831b20ac401886110da20541b087430e99013e02485af009e18941c6805082171b1c02f891d04f9021e104887880930e642d786ed115624b439289510216042436d86fd0df619c41c8855104a20c0c24a86090c3a18fc31185df010e1da4046810517461d7c3c884ed09720634024800304c9021e2d786ed125a1bf439286fb1156042c4a8839106061b6c2a886090c7e177c1288671092a18743118109010e2f6c25c84ed0f7e150c2438753043a23f2051c0a30bbd021e04385af125a1c9425a86db0dfa1bec2a8863f0936177c3d987b50faa1fac27886ad0d05252628a8c03177e13b425c40a98b5e12d405449478e8e237423e44b58b5e12d2488c3ad0e8a16844888205128b23b423b4943875a0d844a1874708ed250e3a38910813704c404d813292830eb41388c5c81c708fc07188fc82e722c40b98094927323ec23d444d80e622c2020c041089924de294820b0ada17f2499c05f110d0b5e35582d70d4924c650a8a1b18b5238e3a388e2924f23b41af81691161047608980f11396047404a491b8816116a01cc33d00720a3a48bc4030355244e47d83cc8d270d8c38b4413861a1a4a107c097082507e62d7820e80db07e40364911942a08642d0415d82ba057c459490f8ace17ca1a5c34b0d9524361028219012918ae1f78c8d0b4e10ac3c0432f8a5e17ea190c25b008e18ac16e8a8d047a0c8419789d092170fb4484c21108f5238e29785f11131225e108859b0bf11fc631d87f0908716fc39742a780ba0a9a2e7c5830b9d1b363a38219040a1b320fbc6710c31026e04d81f68fbb32644a68c3904aa258a292c08f0a4a17e42fe86f58ad2174a33cc5230bf90d9e3a28842864f0cc4552409381260d9a192c6f5112d063e0c780270a0e03dc3fa832709c507661b0847681d7079c0ec85db064a1d743ac87dd0b6e15e456e857b078603ac06c8c8e864b19e419286aa91b714bc48f48a18bee02e42f948938b7e2d72421c59f0e251fc629486ce8f3b0cec55246cd812a25b434686cc8ddf15b446e85fc890b1bcc242401783c6005a0dbc6f9036d104e37b8412841f1bbc10741058df204120d6c1ad108518ae31587f084ef1bcc13b41b38de606ca09fc3b3027d1bd61d788da8de30ebc45046318dea333a022c631008909ee378827a870f18ec1c3476387661d8a08ac56b022912ce37984b28d3f0ebc3ce45a1875a16822eac73d0d3d01de048807680031d0c000456f8baa15ba2b8c5d50ae1169e2ea85a68e9317543a445318baa14c229ac5d50a69173e2ea85ce8b9b17542e645d18baa17422fdc5fb112517e62fc88928bef17dc44945f38be6224a2fec5fd1125085610a88928433086444942038406224a102c205112516e62dc88928b37166c44945998b32224a2b4c5691125159e2b388928adb15b444945eb8bd6224a2f7c5ef112517b62f688928be317c444945258a4a224a297c52f112514ae29588928a5314a444945c18b82224a2e1c5c3112516f62de88928b7716ec44945bf8b7e224a291c5231125167e2cf88928e771cec449420b8416224a2d1c5a3112517a62f488928e8f1d1c44947418e82224a39bc73711251cfe39f88928423084444947458e8a224a41fc68512ed000639a874100011dc61f7874306c21dc2406c0bd0056134a211c49f0c3d0f6e1388988870f0d8447142678cca20fa069c17118e9004620c826680030004008401581a6032c3988b7701be078c1c08137070e22d436e836f002a0f6c58285af125a2f6c644842287b70f6c6124001806e032c000806f101904fe478826d027e23ca0d5c36b01962f541c081ab07250c66089891484fb0c6413e48ff8c76308247bc6710c410aa613582a88ec7084c3b146c98d921eda3c6c271075a27d450a878c91d330a404a48e38766279246dc8a1040308044b64115893e045222fc32b0816117a46cc6370c39078648f81e1012922a61d688a891ab1a1432b48cd8c6e1d0c1b086610d0a1b1a464c05902a9231e47881548cf7107c33d89e90f151e3e1b6878e917f1a8459187c90c6e22f6396872b0d8e2d540e7893b061a111c22448b99946273a45bc123039606fc23d48b191f60f3a457c3e7070122a61f78429079a093c2d08c2b037b0c240de48a1912e))))) (q (q (q (ReplayFast.packedGroup 6 0x21bc28a859106da2ba42ef85e701d62132036c18d113e0ec41438139027e168408b829b02aa05341b088ff08fa100403683b1031a04e409f85a104fa09a408b829b02aa05341b0847d142a15a447189d51416009c0af406d894603442b783fb103e01ae2c886d50a8d01460c6889f00da0d141d8813f022e014417a83a50852056c436806b1109057e1ab83f90109056e1cc806d827e0ec413e811705360534134826d158a1a2a035c81f0dfe0a1c13e82510762045c09f829b027216840a68051074a03441a28a15012e10041eb8451025601ac37086010bfe0e644a983c102be056c03682b107f2212a036c76b0ed2235c3c987850b2a01b415a439985360ec409c813f0b42063408b814d02aa01441d28465142a15344718a0b004e2ba404283578a0a031a1a2c3b1027e045c02882f5053604e42d08287074a119415686a10c790cce33b8ab50db2183214dc27d027e04e41d880590536226217ac05f0ada0552028c287027204fc2d0818d07620144199834508fa0d841fd82f4868b100450a842908ca1c5c4518ac110d90cce2a68117027e0ec41998a1500b215bc0aa4333933e045e13e826d0272045a13ec139027e16841d8827d11da11941d44117822e0e7c4c0809480a304fc0c68139050e0ec4199827d08fa09441348a15073e01443f14333827204fc2d0835f08ca287a028c625068a16bc028413f809204fa0a0c3b1028211f20c6c139166a10d44c0414197ea23b209cc18d066609b44788357028204e439c889086af0ec408d88c9126104e60a0839902721ce44434139831a0ccc136838d11e205041cc839b02720ec408b88ed055a188c1cf8475012a044c143826904a223fc39c854d094a0d5c007439b8762241c499815487330a1c0c6833304da23c412883b1073203f41cd4399892e189c3748b5e82830e641ff814086af00bc1ab43ff81fa269c3a24399831a0ccc13688f107620e6a0a0c71507320634199826d071a23c41348251050e0ec41ff815517ea044c08d839f11da0254252887f001e11d43cf8141005e188c1abc4cb06ae14aa1ffc3b100be0164498887e87330634199826d11e20ec41cc839b85ce05521ccc287094e0634199826d071a23c413483b10226045c09c88ed012a003c15680270fda1b0431e438d91e20ec43b1897302a10cce1d8887d05460b9e02c8a15143d06363a283330e860a1c0c682e702860ec423a8a1500b218f4156418d876206341b088fe831b0634199c35f08da287a0c6c69f00be0b9c143814308a20ec4095827f08ea1e7c1518401142a10d4214839f0c46094413487e311160d141998969158206040c6434593aa0d12173c287076211c423489a905ce017c2b6879f11fe0a8c31182510e720d5e1fd8343868622441a2c7df10490d0e44583338b5e014417ac7df104507e60fc889e85cf0ec423489a90ade1d12152c2a5103d0b6e4a3856d0c790a9634f856d0fbe222a143c271076226243e98435019610044a082870ce2227c1738868850f09c4222427d87620a8c09f80591131080e10a8203012901ee27180f300f509ee1f18967016208e43a9820718cd09ce16783fe84d714ac04a4265914217dc110c72b0e5e111c49d831b044108f629585fc840f0ccc1ab418387b2245a0a4c3f101e22e0449d84410886081c16d4135848e03cc03c814904e6138a096c26b084503a62fc85f70a5215ca063c4dd0a4617e40e785d2811b15b452a408796f2126a027c343144a12a42ef4049869a23c201fc0490832103c20085af0dda04b401f84ed018e03a4027882d105620e41f78743027a23f404680d1101e266c104847b09b20d9431584e2809f01242078877009210042078419009e04b401f86ed018e03a420f83b3010e21b409a863703060f5c1198bd4810f16bc0438229814614dc2a28a490209021e3b883ef010e164441141d9833e009c0d040e9900a200c3fe83991015031e37680e9025a013c024841f0842106420784010b5e153438a86a1018e025c25a80a30a36161c35585e50d5a19c40e981e70cb208a411e81d910061fec1f783cd0f020c44222423d807e20d2114c8610e9232d440b41d9876621a41f78475124e207a0c1c3b30e860d844658981054904f61f7874319de0d6c49788f108f504d6415886110da1d0c0ec40e9807e04b40278049083e108420785af0dda13b409a8b710db61bf437d855101d2028c09e839b093504f624a86230a9a1bb42538517095617940e988e10ade034430f8835150a2022074cab3174612bc07441358b5e013c31186ed00921c642768671027a0e542d786231756153c40940a381461782046c8fd03060dfa01fc04f0092107c21085af0dda00fc319808d007e18cc376804f0092103c2d784b517b608a45b886db0dfa1bec2a98551071a126c14387b3026a1f52114c6ed0b5e2f6c25a803f0c66188c02484ed009e19c438c813d050e14dc2a886e50936088c325876d0f6504d628985df0b0e04d209ec251071a2e7430e4135847603ee534887701532abc423403f8dda04b40278049083e108420785af007e02a4063c5af018e2acc08289f101f619d45df8a9301d313a42ef85931489031e2d7869d148a2ed201fc03f0b5e1bb4096804f0092031c054c13d0151031e2d784ed083e10842078b3b0ed21e6406381350aa61544084838d01d2) (q (ReplayFast.packedGroup 6 0xf6e2cd839a878f094412d86231a02108c44543c19a02127c44543bd8a521bba099c10702650ea61f582110b3605c422681a087470f9c63943a1806e20221cdc59f09c50e662e185fa872714a439d85f2871b080c2fd438586e610644a943779912028c3b5435795d2211a1aac25b0dee233c462860113a10d361ad8846868f0fac423430d861a1cb21a2c3eb125d057e1d9815f11e210dc1a68476868711e423f8a3f03960c3404a433393060b1c188861a865f0fe4423415f88f211fc21c88ec822f2ddc43440ab91521d0c1d68429074609446878941114e2444055815f068502ae1d68429049e0e8c13688a902be155462d8a5d06be298c23a817b0d9202ac3f08247022d0c762d68ba08633077c594430f8b121512185c5450a7614e445942f5860a142200cc68700322d72173c81b0f921b1c4b688bc85b72d04298406b84ea204403542cb86da1bfc20c83c085630c0c4e8415f875a057c2148878818b0dac1c082b10fd1027637f83dd06d6032c4a683c1013a1c8c57d837f018a15ec1208750856323f416a88b480231bfc00842ab87ba22ea152c745121106a645987c501921e0c1de83550352058a024c0490f9909160ee842104890a6e2c181c90b9909ae48685f70bfa170c13542978e76224a148c6250ce50a1e1c7874f06d216c447e427d915a0984205849084d32da42068392849b07c436b407180e22102122c103036616cc0dd42298d0e195c1e3872c8183112c2ee85db0452151c060810e847b1d1438940438086053210bc91f137d07e60e485ce83ef07dc35240198e5a073c2e640138026006414541e986ee324a0e8c5c303a106fe3768629119d06f61bb8b6682fb1d1c23c817d08ed06660768cc8831b0c2c23b417d840a25b20b3c24f037a1eda0afc7b717ce0c4462e40cf84e218e4067415b8e8e1fc20a1c73d0baa24342fc412d8c7204b20a0c5ad0dfa085c6448894827f14545ca86d10bbd04e629b85af102504763a18764823728542348692822f1c1417840bf875a0e8423e80bf043206fc004800d049a0a8c0b3806281d716f42fc40cf875a10cc50a88ed13e5021639a872e80ef16ec2cc85f880db215c3e4863500d7128431040518762222c075856b00a2128c1ed40519116033c04283b1136209b403b80d1023615942d4840100da01ac02889510701033e445811b0762240c007888b0236033c036806b0762015408e8ac5022e074c0f4814d01a21f3c412891507020db440a411d91160ec41368988822f01b44458117010903ae04280eb1116074c036811780d633d2075c0851116046c1d8815500be01644c4826d04e203ac04a40cf810a222c08d83b10ad226241368271019e23d404a82f501d7073c2518a56819f016410a8154810b26844454077876219f42b4811b023a033c62981c70b06173c48a817c80d701ac036c02910ed01ae1d8811b120601b449089fb00d621ec007406d87ca0ec408d89a1087a316404a8059122a032c03b814d00da1f3c412406d8762046c5ff406b87622624136811c80a3014459a889e80a30ec402c889f063212fc08983b1074a100418c855d029a27ec4b84031868e0c3a014c2e7076201ac4c48051005203ac0898117006200b4007403180520ec403680eb01fa01ac1438031070e1bac042403180521d8c1d8815704120e3402880eb0226045c018806d050e1294035815f11da0aac31e84cb0a6a137426f800f02f6091c09f8739027104fe2188697063a0b2c1f788b0822f01b40148287094a01ac1d8815f11da0aac028800b045a045c31d813f071a1d8c2188c43063a1a5c26f84930a6a132a09fc06b0762057c47682ab022e18ec028802901d6044c1438a19132a1a8c2008435027d045e03583b102be23b415582870c7a1bac036802901d603f4042c88b03f2269c443406d805201ac1d8815f11da0aac14388dd00da18f43758117128e1d1c2e9857f142a14bc2fe406d8762014401488dd02ae03ac0898a190e8a0ec446e81570282168450a8199047900a603583b100da3014014406d828601ac1d8815f11da0aac02882870016091403683870dd615bc16d88e30e8e285450583570e9a0212036c3b1050e26542008435085204fa014c14300d60ec40af88ed05560a1c028800f0052285416d84750ade0fec15240298052131c2b7852f0c7901ae035839f07620144148826d11e211d4384847c805300a43f6406b84da23c4134806d01a231dc0c685a113aa10a421a840100a20944119806b050e1ba43a188a70666056a0c6cc7708d20ec413688f115d201b402883b1005a0a4414b88ea80d72094035886e82bf10cc1d4415b80a208cc436806b104504fe44f889d157e21a2075c3b101d504e621a83b10e5e11f42e688dc822f23744a38747065e2852075c8f3118d01b61d888f311e20532035c36d0709014603683b104fa094414386e901d601ac028869f1352221420086250665014607582870dd201b40288117076209f4128888f0c4a04e2035c0eb050e1ba403680510762045c13e82510c4e01ac447813992520cca035c28701d601b409f811707620a6c0a680d102aa09f412881390b4215a44d4840107f6129c25186270dd20ccc035882281d70a1c0368051027e045c1d8829b029a055413e8269027216841eb818d1122228c4ea88250d3e1ffc2b48625110e) (ReplayFast.packedGroup 6 0x12d62fe85f90b7215ca15bc4a3100d080647d82190f1107ae100877b03d5080623c820103d506160b88149056e0b940c2800e8033138400c42bd857a195a017c02f1761105e1b98b69082d036629d80d90a8d12c635b86af05d5110e1d08876837f06fc4234027804e211a1d4c443108d0cce1d48846859f0b3c1994217859e085a0edc2cf03b500c60188846817f0b3c05f434b8696211a0a4c149108d04d609a884681270b3c049426784ce211a0fdc1fb108d0a06140884681a7034c42344af9256211a255cad9108d063e167818e89531e5c423449b8f76211a24cc7f3108d125e3cd884689231ef44234323859e0c8a1a2c345108d07be16781ee8347068c423447d859e2f92238ccd7108d0de61bc884688db317c42344699916211a159c2cf0565092e1258846830b061442342e585ca211a232cc2d108d113659e8846888f0b3c3fa444594ca211a212c2cf16fd0ff65a2884687f3230c42343f7859e2b5a1f9ca79108d0fc64e2884687c329ec42343c393fa211a1caca2d108d0e4e515884687172944423437794a6211a1aec9ed108d0d6e4c6884686b324fc4234355859e24f2039c073108d0ae615c884685c70b8c423435386ba211a16fc2df108d0d261a48846857f0afc42342bd857a211a19cc665108d0b86170884686430b3c337407980f2211a15dc2bb108d0c761fe884686370d4c4234083859e020a040c2cf01010b2616782c8858f0b3c16342ef85de211a176c2ed108d01f603e8846861f19b44234249859e0922175c2eb108d0bc61788846860719a442342e987e6211a123c247108d0b761ac8846856f0fc4423420f8802083c47d428d807e005a145c5690bed08c618d869883eb161c14341a981ce1b6c37d8549152200740d441e98afa07d20e8c1d111d9027620c809c837f0fdc66b415f856e211a0a9c3ef0582244a024c049113501fe39c815e804f0ba41d9878b1032100407e8cd714f2084c03f8055004e054a0c4c303060a1e2a05bc1b9016d05761748846803714e42d686fd09aa1b9c42d837715ba0c3c60187ad0036122a084c6770025033637d8b46813f0dcc4c384010212027c06688768213096c64c889e813f004c33887390e5901c61f082d30cba05741e1404586d607a411b837e8027004c02080450ad21bb40df81890db216a42df871f113d0116022862904b601c4146888b06520cf4145809f118a06d40848b5680e3011402080130256096c31486ed05ba184411886ab096201c4279851c85bb011419d8877008a0cc442383f90026010446e831f013e10043a2847a84630cf467041e986d60dfc45a823f03d1011644e80410026096c37682dd04620c7451c8c990802222c3a0862904fe2f5c438886311ba0fbc022431d808214a4009856d0e2a1d0418e887311ba0ef42fd85990ba6073c0e48cd516da219218ec8770082004c3a0818b07790b7644f888b05ba0104009825b0c521bb45eb8881077215b42cc85bb07250b76020801304b618a43768611092e22043a0818b0e2624dc1eb827d8c16207a0c5c5870b46302440f409f8c522f62020c1bf0bfe1804370862917b2096c46281b5002604ac020827d10ee100c20586b510d2211c1f9809f113a31ac00087130316161c04b82870ed5027e19d809e84fb010438a862917b2100412d81bf0bfe1b8446281b5002604ac39c80e504fa106c04f8401063e0be4212833d08f61d64104881f07be035a04fcb95051a1a9c355809f09d601c432f87c30ec109f639c825b0c52227413e847b063e0d6c56b828884fb30a447840e587ae0fe44608846808318a45ec8401037e17fc36c825b118a06d43768013025609fc1c4889f18fa00fc18e8b6d0e3e107c43b888b10d216a41f781890ad6220404c881f0412010444e8001008b04f4588847a80832e540228c95007729140454013901200dc4048013007622743a0825b0c5223145ec838b037e09fc1c48877088e326443483ef076e1112009c03b04b618a43768adb17b223140df8611020e040c30085ff05ba0be400980410931004e3d987b90e9e1d740098aa680832f6417c889d04b62314190884700820ce40f6851710ee22242f3404184b6231408183550eba039201dc25b0c521bb413e8adb118a06fc3088041020e040c30082dd06521d641aa87b5007612641458515003a12e213ec629072a0cec12d827d00822c9c1aa439590ee06fc12d86290dda184430086e104b618a43768adb072a041c16e86ed04b61b841ca8491080218043a2831f06620ca419e884713a20fe4152847b103e074c06e444784b61bb4370889f09220e5420081071086222a16ec2dd164e2e0a222c987080221dc0be889c83d307a45c444438cda0fe43a1835b0a062aba21ec41916da127c64c872104a223da219c33d148910862d786ff15c907ce28a876f1552235c3c38bb50b1607ca207c3ef01550fae66f80b118ce0cac3ac4205942a11da0bcc5b90bed047e2dc811f0b0a17dc10281788237046c06742ad80ba0ab405d84d2871b16641cd42fb8d5a0bec35240e581ca2af456e825711ad06ee294838c836716cc2108b69036606b40dd43c784b6188c1e38a691a020fac44f803f0a52103c43b87470d9a10cc2cf883f0b32138a219c03f0e8e14a41de85f90cc62022207c3eb07ff1f3c44f43eb94d2188c12d825110ad))) (q (ReplayFast.packedGroup 6 0xfbc035881e8237046c0c88741017e016c2cc80e1096a074c2dc8081103e2024054815b0c6e037c09880fd0aed046e0c88741017e016c2cc80e1096a24342dc85851012020440f80a90d9a128c0ad88ef19a502fe02d85990e8214a405f85b9121d02fe0b581790a52038402d87410b320644054802f06c218ec4a1878d0236047413680be82f314a402d87410b3203844048081103e037c4458859020e04c40e986630bf105ae040881f01c2202402d8599032202a40adc3e70d850206070805b0e8216640c880a907f6084438980810a5217e42c1819f0342063c091c80901d71f9c43440818e82016c2cc819107f60844075871301c202a426e802f096a14bc35f808108f6160c0b8816b02de2854074844f02460edc15b856481c3016c3a08599032223741de80e10ad212840ad83fb0e260c9442c80eb0766051c0cf858302d6225c4b686bd0d6211ec30c8401147220d20adc15b103d03ae0c8805b0b321d04389847f12da1afc075415b80b616640c880a907ce1d040dd886907de0124192883514222162070c74100b616640c888dd015213742fe85f70a5e16f42c1896d0102207c0bc815b0de211ec47d83e701c220d20bcc74100b616640c880a911ba0ef40bc85f70b7a17f429780950b5212841eb83ef110221a4445836d0a6e230431888350d1a09bc46c408187f606840ec8080842b21a4445886b10b1080e0e2858480b700bc44f805b02850646017889f02871f3c43b406d8c5220d202dc06d0322202402d83ef028607be08b881e839b284c1bf419180da050c40f819100b60fbc19780290972050c40f882b037703b41b688ae833b03b422988ae8323050c40f805b07ae0fbc0768453070101de2298c0b06fd016e0a1881f0e82198401787130b0e01dc0f78203033a11ec23f81cd032208544048325043e016c22781cf0376128413282290441099633088d50e3620c2114c0130c822902110cc0910a9087e2f6856d0d961b3c3208684842b04ac10a419184061d043308713033a11fc23d80770286207c0c88809042b0edc2148116832319843a08713033a11ec0e68143005e0642101c1ef0286207c25c834c823315a42e0811883df01dc41a4191864a15a402d8ced089d016e0ce847b11f610b429786cb0d9e1a1432a8c130c820f4c02d8191029d01de1b087410cc21c4c0ce847f08f6056c40485870286207c0f786cb0d9e19541508077096107be29788fb022d07363448312833b24342f78b6a82b7237451441438e82168c1fd8c8c818f1ae41bf406d80da2a7c3a084e306ce315c1eb83ef103e01ac3a0859f0152148c01788dd0cf217e42b485d3018e073463b80e187ee114c1bf406d8e82138c2cf8a9f18ae207c1b383ef07ae02a4291806d1056284c643406d8e8200bc1b086cf0d9618dc302806b0766251a035c117101100be350802f00da01ac2dd8a6680d7038403587410286236c39740e18e1a01b203bc0e107ce2732036c20300d601b446e802f0e8201dc1cd874100d607bc0368143077a170c4b680950d961b3c3e4872913021902036c06b0e822024036820303de243410a81430e2606742e183ef07f625b440f815b16ee20aa10ac2030e8201ac0f7890d00ee00bc1cd420380d614bc48f8741040501b6035874100da14bc48f82038e5e170c474406d80da01ac017874103de243403b839b033b050c2fe85bf0ae501b6294874100d607bc486807704fe01b40ce85e90e260fbc5a1419d80d600bc1cd814280db1d04035852903de01b40ce41ef86a229620cec095121a0e62036c06b0e8214a40178091043209ac03b839a80d71d04035819d00da167c291867903de080c22141ef8d1e0c34365419d8cce01b6035802f0e82138c2dd859904c901ae01786a100d616ec533844300d616fc3a0819d117e0b9c311806d04a2170c2f587c906961b2c18f883514260a220cec06b0b7e222c2b6806b0b5214dc318888080d700bc3a0806b0a4614bc2f6872f0e561a3c04a81c70b0a138a059c483116501ae43b806b0e8200bc01b8809042a0e342fc406b8e8200bc1c682210bf100be3a086870e56198434386570b861d04343866105ea1b2c1a7841306960a5c017806d0e3609d462282c6805f01ac2f487410d0e198417a86cb0b86104c04a80b312fa0d3c4b6897906960a5c2528641099600bc5d8800b058e31141da8157088501ae3a086870cc20bd436585c308260254056897d069e25b41a58979052e323432b872d045207bc2248273001a002c035821f0c82067449b80f685eb170c33087410a5e0efc04a424786120b22020c1b30082091c38e8a38848f0dd464486810db20bd4392415d895e091c0ae416186e616d43eb877f0faa05843278b4e835b032c05b81ad1769082e105881e89db0c3c27144eb8bfa31842fd44d983da2f8c4eb41798b3205e226ac2e5103d131e23a840111f6016402144bf86d60f8c1bf8b8d19ca08aa25cc0ed10b9117e0768adc85f3084440f42f783121a9c17b82f90f1510c633d834186821ab21cac63b0525080639f839482fb1d1c100817c86571b9c57b42b1885e1cfc486872f05620e52096c12d022a003a158c5c307e1095e24d83af126a106a0f4c32b175e117a0d4c7db02061e2c10e86ed019a07a41e481a915ea1c842c7825705610d5e1d7832f06ae23c4218834908ed) (q (ReplayFast.packedGroup 6 0x3c079835c810b18042044075800205f2002c36f0b52032c1bf821d10b20e442008005010a2272002c0cb06de0dfc10e83910802206405b822304720e04002818517f6207c01b8cdf19ca1dbc5c3831d01a21c542d480cb0a6e16ac37287030c8a193420487330d2a21a4369817909ea034c03a84e2830b16a406583d906da259c3e7801f0f4a227c0c281a5031f0fac3a9821d031e21620d2c3d90f4a007c0d1875307d5068e01b880913be03444b383bb17f6207c11c8237106a064618e81fa830b1f3c44f81851139063e2018390830b0f643d2801f17f6207c000827b02fb0de4395868717d1051651281450a8905e604a893b1a1505ae61f820682bf0cb428040c5867618b41f1823b08c21e742808a6f051220cc0eb80d70189056e0af8924828710fc1c5413f8362239a093c50b144d03161808758817f16fc44f40ad9a0e229c15440398072114446f83b30e8a1f3423f807f90d20f7418d403988a2237c01488590766017c38a87450f9a11fc1a1831b116a034401c827c804f00a442c80ad116a23f41eb802700bf01fc44f40278052216431c823307ae188c02f83b3007e19dc44588830ad60c6c15182511002009a056c02910b218e422888df0e8a1f344348c2f113e01fc1eb83fb04f901ee43488090a2a129c6528451015a20d403d85df0bce06bc0e983e110b21bb405f8401085e227c01f80cd04ee04240f98773090610ea05fc8090a2a179c0e983e110b2177c0d7883508a202fc3ac8459148902fe13b8329027e227a03dc80910d202b441a83470b1e164440f82e50412126c42c86ed017e0ddc5c08c8100f6003a05fc451080210bc44f80cd035a09dc0f940ad868e14542538ca508a209fc01488590dda02b42c4858f0b22207c238807f0802227c06681ad09b610c2056c02910b21bb41a3831b076609fc22885df0bce06bc0e98475080210bc47d889f00b2006c06684310086136c0688b1a8157025c47d81bf103e164459840638aea145420c894d15ee2bec25980cd01fa16a42b28495087612dc24181f309b62f8a018c88110120eb40558d0f10d2045c44f86d306da207c0568383172208cc382831b075a113423483f917ce018c01840bb89b20d02056c5150176039c05688b505562164055886881770f5c28a80e707ba21a40558859018a23f2056c45107de0fec434881f002a20240148859070a2f5416882d30d5900e63f183b304121d341fd814d11da11e402a81c708f900be07283d7005e21dc0a1844302b20f9444f8267103e1cdc1ed8713030a13b2017c0e507ae016c13f83890e8a00e4217882f005e0a94158890d042e02fc2d18479015a02ec2fe8147034900e63a280e507ae016c44e827f071200e41a2890d092e0edc093881f01da23f4119815b1162020c4898095057e0b7c0ba836709c5056e486874500b6023c16e847b0496100434d878b04a2186c3108643093e12f426084ea824f1d141a2890d0666168c23284a90a4a138a072c12702b60dac44f814307021d14076808101ca1c4a093c15b06d61cdc305881f11820c74093871282b7168c13e415987c62842093c31d061e0ce4271859d06d60e0406881a310d2027c0c188770e721b4c417835d03c1020640f8a11063a0c3c19c84e30b3a0dac1c0837f01a212140d188688073020444f814302120cc437381590072049a0acc7450dba04e432c86ad0d4e142c33887190722094409387450422168c2fe85f90c4220ec19f413987ae1c4c2d1812787ce207a01cc89f02860f5c1988081046a09dc13f81270cb2197432d82d90072168c11e4039913e09dc08486e70102006c3df87d50c06309c0de80390ea5049e44f81430dce1ab4353850b0cea049c28d8511184e1f5400dc5890035049e3508389113e168c10887450bfa17e438985a903b61c8c20082a508f2024c37a83b6823f0f5c0a1805b07f62fe440f411d8da60e0208dc2db0d8903ee35886af0cd503a60d2881e81c314b468b40818c5e227402d83ff10ee18bc44e8633110218a444f827f0e86020442c83c7007e222c1e08c99103221a407e85630ad620241db828d0ca6207a040c6290c5e22741ff88770e8618cc440889f0c46020444583c1104203841f7824f03f2108c2b2839d10cd0386317889d10ee1d0c434898f01f60d5c1d4880909c62ddc043c59d103d0206317889d0e8618a43198623010221a437f898f16e20d341818a40810322743a1862308520fbc1e7832502b21b4c5848537027220dc54886fb010d00be017842f07de02044868299105d02061f7842f0646020205fc84307da242c5c08479024e07441db408184020d2415840678b720a2a02dc0e11012016c3a08599032202a42708081103e037c05f80670ae6047408d83ef02fa23ec38983cf1226160c0e28175084a03a42f9896d0756074c35e83b7026e00d41f38a3b1309047605f80e100ce15cc0c8802f0e82023c297821909d5046e0708809010207ba033c081103e0384404805b0e8216640c885b90b0a046c297811d0d7e019c46985610be2045c041c3ef1271019e040805b09ba16640c880a9023614bc04185b90b0a02fc24780e101ea047c1f781750f6e103c04a82c10492019c01987e0823f046c0c8811d0d7e016c2cc80e11012020440f87410152047c47183ad02b50476070808100b616643a081910e26) (ReplayFast.packedGroup 6 0x23944d28cc91172120c243880910d208dc0588459071e274c20088fb0f7e1d3c42d8721012e19fc3b541fd834a07f2100c1fb0e86047c07681fd810e1c4a0fdc30303f603444c7811f10d21b4c0768171035e021c0cf41fb860609fc50988fd0556217408f885910d2046e0b8824e81670ecc0d7847e814722043a1805b0146198426f86850236188c466864503de20d41c781fb1172152c208801d046e02ca0fdc7430cc2047c26f805b191a0604466883503de0e3c07786d301ce0c940d7885904ca034c24a87dd193621a45e980c70f160d9451741f98c6e2662051c74300b6138c33381ef03e207e43a1866703e203b405182e901520d3428281f483f30f9c4f141f585e207ce11988b883e306940d1871283df161c2c881e9834a1c4a0f0c6350525077e09e887683b30f4c2c185f9015e0f0c0ae87e083af0acc164822d054d074603981a0838f1c9c1c1417b857e138423683cd038e05ea0e2c17b07a906fe0888166837b05c40cf415780ae03cc0ab41bb8b5205aa03ec07d05e106e60bc823102d506060c085a681f3060407c417b830205ea07ac18101e9066e0cd881e8343068440f419f833e207a0dbc31d103d06d62d1881e836707f440f407380e6207a0cac195103d065e0cb881e80f301e440f40f381e6207a0d8c20d103d06be104881e835b0fd440f41a587f6207a078c0f1103d01f603e881e8347169440f417182e2207a0c9c193103d05a60b4881e82df05bc40f416d82da207a0c8c715089d063e38a85d0830b1c5434d417d8e2a174a0bcc72b113d05ae397889e82cf1cb444f41658b86227a0afc691113d056e2e4889e82a7110444f414d8872227a0a4c437113d05162e2889e8287172c44f413d885e227a09dc435113d04d63e4889e822310fc44f410d8e72227a038c65b00e1034e37981b2818f18ac02d40c38df20bfa060c03702bd005601b801481631dc409e40a586c60e52051c4df07510216237816680eb0d8c2cb406f8122054a028c66111a9013e05784fa808b032c022404b8b76227a002c3a1025600141f2881f009600042d1404b87c60f641f280b1103d006639b889e800b01bc44f40038e7230bc44f40018002000c1f1801f0222001442c400380320004001804b10b2032c2f081df071e177c051803706d601443d280750f16102c18c87590f5a1ddc061804f144a139c245407583be014410e82870632102c1214051806e0df422a85470f161f6c225821d050e1dd2025c00100322fec40f83ff08a2161c1bc889d014a032c1ec836d003e1e940c740198002000c4b3801910b22f5447e80db01de0dac06580370096178405185df04d211543c587db00a20a1c3ba8319021e098402781b680a3097412f87590eee0302025c3ff17f6207c2288587014900661f180c680030ffc0018bfb103e00dc4048075063a021400c896701a6161c2d2859d0bc2028c2ef838f139e074c28580d101de0144086804b113a00045f4404b806e1454317833b05120a3c02587610ebe094c3a740518762014420e80fd0f560532086c82b0286138a069cbfb103e01d41ff896701631144052401997f6207c001807507fe114400c8379014a069444e4019800602c40428bfb103e01d418e83ff0b0e177c2858be90286000444e8aff071e0ffc00c882b19fe0fac0d187a50ea50066322838f046e08fc069830a800300041c9801906a633e2069c645003a139c4598add06fa20d409d88688163021403a803707fe20245fd881f0762014420e80fd122a02c42c389b501a20642058c38907fe00dc05889df034632aa058c45107fe2fec052881e810b01d41ff8bfb103e11440ef85e10b0e02941ec80b080eb00dc40483e300ea077c491845d036a1074028883480eb0f8c00f8111006e20241c48bfb00ea08e43a78775021a10740288a1280eb0f8c1bf836f0ff21d3c3b3820708c2116c0f8831905fa2c2a002c3e3171a2f54115816b1235000e0c285a907fe000c002889d000234cc3974005806e0ffc001880907121c540c2800507c62294480833519be06e44bf83050bb61aac3178625106a0ec4138816510d100165fd881f07fe000c0c285a908a20294434843f0e0e1cba001c3ff0e2a06140018005113a01d442c80b707fe2fec40f8451014a161c2d2859d049a0a1c3b580850c4a21a413384e2814b0c7443482e502b6034a042c18903d101d61f188a51202044419a801f19be06e42ed85d9097e25fc3aa875b060a1f643d886ab0d520514316865d091500161ff80030b522fec40f8859016e01d43c5840b000901d61ff85a9000223445fd881f016e0984002c00500ea0ffc38a8bfb103e14e429b853b0b6e08ac3eb81f506f101d605b83ff0b522fec40f8075116a151c1f1858706f101d600083ff17f6207c06d822b02f900161b5800117aa0e0c1f183790b0e1cbc1b48401014a1daa001c36f043606142d480cb17f6207c2288715000a0f8c03a889d010a0874113838310b202dc12a825d035a1b940bc864509ae1934324800310d2341c2218835029204d400740038006258435287590bae14543d788f8835b14e429b85410b6e093454041798af21c0c3b787570b1e0932042cbfb103e16a400283e300ea227442c83e307ae06142d48bfb103e11443c584010436032c399872f0ce2021434a870701a721a4221814902f2)))) (q (q (ReplayFast.packedGroup 6 0x7f407c87130b02093c07dc0ed199221a207cc0bd03f903860fe85990e2602f61eb83ef01da02e645d8868816b2c0c4e889908137026c5808130816322c40b48094814b12ac0d981b107e20812051c47708f20d24486409182220e9203bc84502e205b4271800f057e01e4176406b8802059a030c13b02cd015e0b288ec806b311c0a7402b90b2056443b4021829a052404a400d85c602f2004c743001204d40b3814d12da052404a81e1027604f42008179001a15fc0a280a909421864310863704a200843c5807680431e2c1aa400d8e86002409a8167029a25b40a480950042138c02d80090e8604d40b3814d02f2173409d896d02920254010800d119a198464682650d9606042ac855b016a02e442c847f076e053c06880f301e2003c15e8025942623f2006c743001204d40b3814d12da052404a813b027a05e402d832f034a118c23380250c6e00342e6802109c6198413286cb0ab2156c05a8155022e00aa010c6670a4e1b2a006c0250c6e00243a1813502ce119c23181a5065e0f5c0a6896d029202540f081790b5204ec09e8401028a1284010800d04f21882010c05b025215bc4458077173e00ac0a8802101f100ae3fe898f100500960048743026a059c0a6896d0e1e1b1a004c11f004a015c0518009093e18d402d8859007e04da012c025060600ac0518009093e00d402d8061076615c41b084e10e8618d40358175100e025429680a500ba075c406846b079901ae1b088b107a602440eb80a480c300d4030808f02ea22c2030c0250606002401a84e101461d0c4b680610c2e10940f0891280c3016c0518009093e063c4b68057004a0c0c01a87430c6a018420088fb03c219c4386858502e2073436e812e80c31d0c028868d0c35015e01283030146002424f8495006a13843a1805b064a202402b87b70fee111c212812508520eaa02bc8370fce2192012c0a30012127c01a87430c6a016c07081fd0e2616044588025064a01aa015c0a30012127c01a863500b61d0c01580e103fa1c4c2c088b100ae25b4012888d11ea048462540578d8e11fc23b868d038228540c8402b8e1a0c0c0518009093e00d427086350e8600ac30d842500ae11fc23b81e103820c5c50a88fb0321015e02d874306ca25b44898ab1031a11e41d28025036500ae38683030146002424f803500b61d0c34686170d6611fc23b88f10382063c04a820303620e9c3a184770802028c004849f00b6009447d81e10ce20672012c025007e0664427402590aa14cc4324009806a137405187430c6a187c30c86710d1a02c4004802b07661c6c13c800b092603ec0708913004a1aec02b4025804a052c266402b814618d430c868d001223c433880350e86016c0f5847f08f225b435984010396073c0fe883d025e1bfc3ef8864801302c405186350c321a3430f80350e8601841b08009053a0a5448284568013016c05186350e8600d426e861902461ac401285710c3e02c4030836101961a343388575094e1a842668c370056002445b85650b52171c04a8097017a074c38f85e509d21bec3e34123814618d430f80350c3202c4030874300b607f438981f90b0e142c09185e680c31a3426e87430c6a016c13c83b7001a002c249812701c21c4c030857f099e13342b886bb116e20f2093c6b30d6211fc67384cc8163028c31a86190d1a187c01a84e109ba1d0c02d8325101202c40548713084a1acc35887b7004a15c409081270aca070c04a81170361049e674888c82430e7c1ce818c804b132401284d081631d0c1928809014618d430c868d006a016c2c380870e1a15fc0f180e1024215c405881270bcd0486090883c8247078c404405780a2100409786ff10d1014623b847b11e20eda01ac0a30c6a1d0c01a80570012014442484e30a42199c67e80e10e2607e434684fd099a018419282790c3d014601a80a30c6a1d0c091861719fa138c330805101c2131406382cf0699048e01a8057014618d440e84e30e86028c29086350cce1b143678351069a1c4c27e81f901c207c40b981230dba073201ac0a30e8618d402d81f5093e07ec40e84e30a42199c0f880e10e2607e436786c509fa0d343388035039a1b741b58b7110a907361f381cc83f718d4117861700a233f427141f5814618d430c80a30c6a002c3a186710d0a1a3427185210cce07c4070871303f21b3c27e8a17069a133403088f1029611e4200819d825e1b741d1412f81961c82091c671014618d402d849f0c2e067202bc0a30e8618d400780570246207427185210cce1b3c1a68247025d067601a8b7110aa04de0088864825f028c29086350e86199c367834d01c212340f88913033a00d605187430c6a016c1928a1510120eac2b881e301be03f42698035025d048e31a8743024614b429084e30d0a198402880c70d8e0c44163834c824718d402d8743107e138c333848d03f21b3c362885f0c2e0c942b884c880af028c3a1863500b6208424f84e30a42199c0f8848d099a00d402b80b19012037c0f18136815f0d8405940a3814602c4057830300b61d0c03281a5010e20d41b088070166048c2708171088e22c41e981b105922b9c0cf40af80b6028c05884dd0e8607f405783e703de278a057c0ed069a0cbc02d8743106a07e429880af03e902c644080a30aea1d0c0fd81fd04021d0c02d81ef0196) (q (ReplayFast.packedGroup 6 0x745ea8859075e00bc1098a1508ee263c0428868805f1f0401a4025803a20d4009832f06720c3c271802510121b4c4e68587116a2cfc42c8869006601fa012c32f00260ce418784e3003a20d41ab885906d60e0406880ed0102021c0d780a7011603a200ec83500260f5c00e804714260f9c1ee8869004a039c68186e306d60dbc1b881c71522216408d83b906622a943078b971631009602383dd10d20f9c5098835003a0f5c0098659101206bc3e0885900a200bc01280d101b603bc02983b9010e06f2029c331199900be02d81b50ad200bc44e85f7021202fa028c835003a011c44583dd10d2284c1eb801300a200fc09e847b063e0a2412d800903b6024c2e6816a80a3016c01780511139011e41a801d07ae004c32c80cb18d60ce418784e3008e019c09580e700d2216404c8aa70e1a00cc434811701120db40e981b10366340c4eb84ad1346025411b828505e61a9c581867115f60182019c0e70256093c3db83590fee046c0bb82e105c60aec04a80f5134a239400788810902014c019409980260ce418784e30b3201fa034c0cb106a00741eb8013008e019c073812b18d619641c4836b01c623f41db82370506040c0348aa705ee02d2034c01306720c3c2718c6b0606166403480a3022e2ac417c83f108fd019e1eb801306720c3c2718c6b0cb21144065880906ae216403382f7013221a41ef8087013e018c37f843d1101027e0d7814502d6100455880210fb60fc403980fd08fe03a40a3856081330d5c42c801306720c3c2718575077601ac04381af00d901ae04c80b70c25019e2cc88dd00cd011e1eb801306720c3c2718835111614dc035812b01ce325c2c3804710b201fc3ef8aa7023621a4044836d03a606c40d98d03095a04c404a823705e6040203fc12b00fe045c17c808880ff0d143db8429121a0b7c23d404781ce0dac0618047026501ae0658835003a0f5c0098339061e138c445853718d60c0c32c880906ae216403587df007e0bdc04381af00da21a404f807f094e0284053817902d619c401086a5012e175c08240a782b6160c1f881d1004211ea050c03f08a226d420b80d106ea03a42d4808b80e600840b5407f9102190c250851503ed01b61a2817103a202c2035c35710b220d400e801306720c3c2718c6b060619642cc88dd00d221a404f806b0ada17dc2d484b3009501ae32184a100221864025867103fe17e2034c345005e214c035405184b6106a00eca6900da0022009c0690026036400e8041809200a4434853310b1007600980d901da20d400e83d7065e0fbc4c58868803b004c41a80d910ba01a400988350e26062c445811901b201441ab83f110b203941ef886902f63054125401380d2014432284e109be032c0f78041113a0e3c00988b9139a2b742a5823307ae0074389818100ea20d45098a69046e0d5c07c88b310b221a428884ef0906022c20b84150d5a0284581407587ae012403f80b2802701a4065812b01da06bc0d28013009200a41d980b310d2216423c831b06be0f74200802107921f6c01f813f0595004e03480ed035e0344020889d03de0144228883514d2004c1ab8257006b263c4344013906a29a444e812b0c8a216401a86710026057c13b801b01a62a4c35584330bcd00d642c8835113a032c32b871b00d6188430d84950c8620ec24f84c3006a222a035c10900d628e2020c1ef00d204ac22880cb0012029c03a80ed034a0c9442c80af106a004c51c8671080201040b340a78c4601b40c3836100520ecc085838680eb07bc034805109c2137c45c89cd04660f5c38983250302216405380af004901a6028864509c2137c40486d300d2227402d81ef015222e45098239048227341ee80d515ba152c43488b3018e120c03a8880815301a444e805b0da6014427084df065e02a40c081f3014f0d3422282eb05e20ae40ca8197032601cc03c809508f6288c007406990121b4c028864509c2137c35080bd03de29344e6823307ae03542a587130302038407c886900d20bc418d83f1106a069c534851f18f22a9c3ac851109de0bea034ca4d0a96007406a89cd07ae1a84034819500e6047c41a8a690a3e08dc053851109de022c24182fb03ba2c0a08fc27f063616843a5847b10b2087464c802081f311b40c9835a81c3007456e82ab142608e416a82d910d2103c45988590a222bfc04584830d5202dc0f68189160502f605e80d9836a07a205ec6d3017a03e438940bd901201442c38711017a332c1ef886902f610ac0b982dd0b1a092a05ec13913c5014607084e303e2036405e859100a221a41ef89e280a3047c404859107de012409e816702d60f3c1e681c905360c544f180950ffe0f9c16e8050823f16440f189e307be21a42f0813d037502f60f880bd06cd03660f880ed01b20d9c07cc3d707de02e206cc1f101da164406c8809149a005414683df10b221a420788350e62151c11b823f16d22c1a06cc1f10b2203b4272819910d20fbc0248713106a14144f183e711720d5c1198237047e216422f80d901a60bbc17888b301320abc18f867f083e096418340e183fa047c42c80f901c20fbc299886881c3047c42c80e103fa1c4c2c38581051a14cc4048869009228dc45888350802025c3c5845901a609643ac40f9823e21641b581fd01da03e4389857f02d604f45ba8868823f) (ReplayFast.packedGroup 6 0x6c40d9813101fa2462009c401157e033a008c00310b206940048743113a1d146838030801f039c0958aa7047e08dc011875913ae1d4c0e98489071d00360018859034a093c3db8359023605a40b684d5057e02c41f8800f09c601cc0d881a3002200b4074400b800621640d280090e8622743a2810d101200a424d883510d229a44048029106a0cac0658afb075e06bc00d800b092203cc078800f0bea0ff4210888a801711442008a15012e00ec286400386d6000c005801307020aac0068868802704ac369400d80121d14086800b048a000c01f888b034a1d0c44e80e711fa2b7450982d505b20a440108639093e187c413882905662882005c003001204343a2803f0196002c43483dd0832253416583c9027d002e0048743021a1d14001803f1012032c005836b034a2274228801307020dfc00f87a501a208e43aa874f001a1de42c380870346034c0a084e3021e19143ed88b31676144432e8aff066e1c743544013901200243a1810d0e8a000c00583b3034a005c00680870025005e01f888b113a034407980f111fa003c11982d505b202b435380210cee04b2009c013101200243a1810d0e8a000c01f800b076606bc44581a5001a161c0d180d309c61e9c404800d0b0e0ecc0d7889d08a222046838515180626cc16b867103121c7432b8a4500860b0c162809700aa05cc0074013901200243a1810d0e8a000c01f800b0766222c0d2889d0cb21c2c00680d101e603c447e8c37001e08cc16a806f004202c42b58027055900361d981af033e05a447684c68017227441a8a1314d2106c12a88fd003603bc06d80530eb6196c32e87c480070dac0068a97001a00241b581a50e8622740658809035e000c1c0886901de036c1bf801309aa002a009c8350e960fcc10e829e801700240868745007e0dac006838101b603bc0658743113a000c43480450016095466c400d80121d14086800d0e86227407388fd002621a420c8c99129a06a410e80ff154e07b4597874a802700243a2810d001a039c47e823315ba09140d2845107760fa43d187a10efa058c0648c79106a0c6c125801109c6021c0124011861e01f2006c00906d606943a1889d019620240d7800310d20034043806c80071d14086803f0dfe106464c8003129a2bec19583c9019a04fc1e28225056a1e543bb860306f6043a006c0090e8a043401f8809035e222c0d28743113a11441dd828107d21e8c3da800b106a0ecc1f980ab080223ec03d87db00b2220407e856b02a9002e1dd800b00121d14086803f101206bc44581a50e8622745348109093a0034440856b022a003c079807902ae03a40cd8473034601da006cc9b00f5002e00487450196043401f8809035e222c0d28743113a11443858339061e138c0058869129a12cc07e85a9000620f44408d0700c5002e0b881d1034223ec17183d08013007400580170012003400a80411011003600e81a5001a21641d685a1036206cc50a8944801b00241b5811d001a005c005801d00920274434400d86d60694004801d063602cc08e4009803a0f5c00688090012216420783ad10d2045c1ee80a480130034404801700160a3400b800b007e222c0068809048a0dac1eb801d0026039c56e88fd00220f7412082d510d200bc44e83b9001205c410783ce805f196435082910042127c31c861f0c3209bc32881848023002c00b800d101209141eb801d04fe004c32c8451060631ac19c830f006a138c043802510d230bc31c8010804b05c403681b11161005e00b802f10120074073802510b2103c05c4025805e202407388b5002f00bc404800b003a00941ef8869081e216401c8016804b0f5c00e802510b2103c1d680a507ba21a2012c3d7002600f41ee8869004a1a8401983b8804b0f74434813d005e202407383d7001600740098659113a00e444588fd004a05ac16a86710ca2050c01086a90d4e0c84476850b0c46229c27f8477093e108c14e84cc807b0e2401788090016007413f80130cb21144065830318d60ce418784e30e1a00cc4348b61006a00e4445814503721614469883c8073039c08387d1135a1ea201ac8811a0e145417b80ba806704f40b883ce805f0074009870f00bd008644e88811a0e281a006c01d009221a41ef80748017004c387801d00722444404885906d62a5c009805b0016076c00e803912222164404889d0cb211441ee83e710d20be40da80e7001a23f42be824104720b54010802f0642141c27c81a10bfa17e40b4856702f900be07388fd04c631fc04b84010351008644e80cb1102341c17b86ad013614644e8400d88a2077c0b5805708f5002e00e891110b200e40098339061e138c2cc86d3001a002c45a400d80260ce418784e3003a00e44888859101200840068869042a1bfc20c8567079500362cc831b12220d14486849901062ac40ec852b00ba0032010c01d00b600e40098339061e138c369891110b2202444e88fd0aea0c6c13f86590196220468382f7004221a408b86ff083221ac4a68b61193212cc213804d01fe08740b0803d0e9500862cc8451068a243403684b50106075428580970861002e025816b0b0a2ac409e8021029221a410c83df02de01cc07480f700160b340ae4025827a059a00ec01d004a284c0178985101100be0128a13003a00bc1f78c8710d100be41a80251426))) (q (q (ReplayFast.packedGroup 4 0x1c00280ed0172002441a800310ee1f3c00c805b006e2024174800d10b204440df835907161a643e9400d800e002e076800310ee001445a4009800e03b402d889d000621dc3e78019000a29a419d80e513be21644348111037e0ba41c58671071a2aac3534007800621dc00081b7000621dc3e780371012016c00c820b036a1c4c19c830f09c6012c2fb85850bf215b40b8804f10d205fc074400380121d140018065000600243a2810d000e00541ef88690016103c1468858801700243a28003000e078c086883501ba1cc406f80cb051a164456389cf13a6216c1cb4007800603ec00487451012001c41a80030e8622741dd831b101203b42c889cf046602ac03d8881004e1e7a003c00900061d0c44e8745021a032c534800b10d20db41ef8afb06561e3c1c080d7000e1f943ac851b03ce0cf435586ad0c8e1c7432f85930bc5002e0048743113a043400187450776126c42c8277003601aa001c0090e86000c42c800b001a2024007840f01d5003e00487450e86000c42c800b001a202444e8835142629a4193860f01ce340c52681c706de0dc42c78b98801b227401483af106a29a44c7841b126a21a2005c0090e8a04340058743113a0034434832b01962bec1b6812b000621640d280e70706003c41a831b075a0044009847503a6) (ReplayFast.packedGroup 3 0x1ad44b38401080a101c41a82410472059c1d88671011a1aac35388810a1e146425d865b00e21c0446b400b801221a4001818310ed002600188770f9e006402d80371012002441a800d0016216408881bf0762287c3e9816b0122023c30a804b02260712005c00b001b000c43b800700b6227419a87cf003200dc40481b5035a1c4c32c800f1a0e003442c8abb037d003e0da8019035a1c4c105805b0ada17dc2fe816509ee14ac190809502a631fa006c005006e06ac230840b081a2142004c00310ee001c02d889d066a1f3c00c8005005629a406281bf08c219c406081e50a3a035c3e54007800621dc000800310ee)) (q (ReplayFast.packedGroup 1 0x2c42c800714d23294312883510ea08cc1bf4007800621dc3e7800b10b20024434836d000e016c44e8335003200dc404800508c2277c0e980d1114a) (ReplayFast.packedGroup 0 0x621dc000800310ee00dc404800500b62274004886906da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2063207 : (runProg 6 (evenMask 217) (s2063207,get4 s2063207 0) p2063207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h26 h28 h44 h50 h64 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u60 := (R (R (R Z4155 u50 50) u114 114) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2063207 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3943,(R u1 Z5 1),(R u1 Z5 1)⟩,Z790,Z1553,(R u57 Z2503 57)⟩,⟨⟨(R Z296 u69 69),(R (R Z4108 u50 50) u114 114),(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,Z1712,Z2824⟩,⟨Z497,(R u7 Z1146 7),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨Z652,(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3975,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z819 1),Z1572,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 Z342 7),Z4161,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1011,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2859⟩,⟨Z538,Z1183,Z2049,(R (R Z3233 u64 64) u191 191)⟩,⟨Z702,(R Z1388 u89 89),Z2370,Z3598⟩⟩,⟨⟨⟨Z158,Z4005,Z158,Z158⟩,(R u26 Z881 26),Z1594,(R (R Z2697 u114 114) u124 124)⟩,⟨(R u1 Z389 1),Z1060,Z1852,Z2902⟩,⟨Z578,Z1203,(R u42 Z2124 42),(R u126 Z3304 126)⟩,⟨(R u71 Z739 71),(R Z1470 u157 157),Z2415,Z3666⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4050,(R Z188 u67 67),(R Z188 u67 67)⟩,Z935,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u126 Z2781 126)⟩,⟨(R u42 Z453 42),Z1109,(R u101 Z1901 101),(R u57 Z2927 57)⟩,⟨(R Z621 u5 5),Z1226,(R (R Z2219 u105 105) u123 123),Z3352⟩,⟨Z770,Z1508,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3954 u50 50) u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1557,Z2613⟩,⟨⟨(R u7 Z305 7),Z4140,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z992 u28 28) u148 148),(R u42 Z1730 42),Z2836⟩,⟨Z509,(R u71 Z1158 71),Z1957,(R u126 (R u122 Z3197 122) 126)⟩,⟨(R Z674 u142 142),Z1341,(R u42 Z2330 42),Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z833 u145 145),Z1580,(R u60 Z2656 60)⟩,⟨(R u71 Z361 71),Z1020,Z1819,(R (R Z2883 u64 64) u184 184)⟩,⟨(R Z545 u67 67),Z1189,Z2054,Z3257⟩,⟨(R u7 Z707 7),(R Z1392 u123 123),Z2382,Z3613⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4012,(R Z162 u3 3),(R Z162 u3 3)⟩,(R (R Z912 u90 90) u114 114),Z1600,(R u37 Z2708 37)⟩,⟨(R Z410 u137 137),(R Z1072 u69 69),Z1865,Z2908⟩,⟨Z591,Z1210,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z3315 u124 124)⟩,⟨(R u71 Z746 71),Z1487,Z2424,Z3690⟩⟩,⟨⟨⟨Z247,(R (R Z4059 u50 50) u114 114),Z247,Z247⟩,Z945,Z1636,(R u126 Z2794 126)⟩,⟨(R u26 Z457 26),Z1123,(R u37 Z1907 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z628,Z1233,Z2256,Z3382⟩,⟨Z774,(R Z1524 u62 62),Z2462,Z3820⟩⟩⟩,⟨⟨⟨⟨Z35,Z3961,Z35,Z35⟩,Z800,Z1562,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z321 71),Z4146,(R u71 Z321 71),(R u71 Z321 71)⟩,Z997,(R (R (R Z1762 u97 97) u106 106) u114 114),Z2843⟩,⟨(R Z519 u3 3),(R u71 Z1167 71),Z2025,(R u126 (R u122 Z3203 122) 126)⟩,⟨Z685,(R (R Z1363 u28 28) u155 155),(R u42 Z2342 42),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z859 u89 89) u113 113),Z1584,Z2666⟩,⟨(R u71 Z365 71),Z1025,Z1825,Z2888⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1195,(R Z2059 u103 103),(R Z3262 u123 123)⟩,⟨(R u7 Z716 7),Z1428,Z2389,Z3641⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,Z917,Z1606,(R u101 Z2729 101)⟩,⟨Z440,Z1077,Z1869,(R u57 Z2919 57)⟩,⟨Z595,Z1217,(R (R Z2191 u44 44) u171 171),Z3321⟩,⟨Z754,(R Z1497 u125 125),(R Z2433 u103 103),Z3745⟩⟩,⟨⟨⟨Z284,Z4067,Z284,Z284⟩,Z952,Z1647,Z2806⟩,⟨Z467,Z1128,(R u37 Z1913 37),(R u57 Z3011 57)⟩,⟨Z635,(R u57 (R u26 Z1245 26) 57),(R (R Z2272 u106 106) u124 124),Z3388⟩,⟨Z778,Z1534,Z2479,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3968,(R u1 Z43 1),(R u1 Z43 1)⟩,Z804,Z1566,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z338 7),Z4152,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1001,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2855 u103 103)⟩,⟨Z526,(R u71 Z1174 71),Z2030,Z3226⟩,⟨Z697,Z1372,(R u126 Z2358 126),Z3545⟩⟩,⟨⟨⟨Z153,Z3995,Z153,Z153⟩,(R u26 Z869 26),Z1589,Z2683⟩,⟨(R u71 Z369 71),Z1053,(R (R Z1844 u44 44) u164 164),Z2894⟩,⟨Z574,Z1199,(R u57 (R u42 Z2070 42) 57),(R u126 Z3294 126)⟩,⟨(R u7 Z725 7),(R (R Z1446 u90 90) u124 124),Z2409,Z3651⟩⟩,⟨⟨⟨Z184,(R (R Z4044 u50 50) u114 114),Z184,Z184⟩,Z922,Z1620,Z2753⟩,⟨(R u42 Z447 42),Z1094,(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨Z599,Z1222,Z2201,Z3325⟩,⟨Z762,(R u26 Z1501 26),Z2439,Z3754⟩⟩,⟨⟨⟨Z290,Z4074,Z290,Z290⟩,(R Z964 u67 67),Z1655,Z2813⟩,⟨(R (R Z491 u90 90) u106 106),(R u7 Z1137 7),(R u101 Z1934 101),(R u57 Z3015 57)⟩,⟨(R Z646 u69 69),(R u57 Z1253 57),(R u37 Z2290 37),Z3427⟩,⟨Z783,(R u126 Z1541 126),Z2485,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3944,(R u1 Z6 1),(R u1 Z6 1)⟩,Z791,Z1554,(R (R Z2511 u33 33) u50 50)⟩,⟨⟨(R Z297 u69 69),Z4109,(R Z297 u69 69),(R Z297 u69 69)⟩,Z973,(R u42 Z1723 42),(R Z2829 u39 39)⟩,⟨Z499,(R u7 Z1148 7),(R u101 Z1939 101),(R Z3129 u62 62)⟩,⟨Z664,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3449⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3976,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u1 Z821 1),Z1574,Z2647⟩,⟨⟨(R u7 Z343 7),Z4164,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1017,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2869⟩,⟨(R Z540 u67 67),Z1184,Z2051,(R (R Z3234 u64 64) u191 191)⟩,⟨Z703,(R (R Z1389 u89 89) u123 123),(R u126 Z2371 126),Z3601⟩⟩,⟨⟨⟨Z159,Z4009,Z159,Z159⟩,(R Z887 u50 50),Z1595,(R (R Z2699 u114 114) u124 124)⟩,⟨(R u1 Z392 1),Z1064,Z1854,Z2903⟩,⟨Z579,Z1205,(R u42 Z2135 42),(R u126 Z3305 126)⟩,⟨(R u71 Z740 71),(R Z1472 u157 157),Z2418,Z3668⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4053,(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z938 u3 3),Z1633,Z2783⟩,⟨(R u26 Z454 26),Z1112,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2928 57)⟩,⟨(R Z623 u5 5),Z1227,(R (R Z2220 u105 105) u123 123),Z3359⟩,⟨Z771,(R u26 Z1511 26),(R (R Z2459 u64 64) u176 176),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1558,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z314 7),(R (R Z4141 u50 50) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z994 u28 28) u148 148),(R (R Z1735 u33 33) u50 50),Z2837⟩,⟨Z512,(R u71 Z1161 71),Z2011,(R u126 Z3198 126)⟩,⟨(R Z675 u142 142),Z1353,Z2333,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z840 65),Z1581,Z2657⟩,⟨(R u71 Z362 71),Z1021,Z1821,(R (R Z2884 u64 64) u184 184)⟩,⟨Z546,Z1191,Z2055,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z710 7),(R (R Z1393 u89 89) u123 123),Z2383,Z3632⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4013,(R Z163 u3 3),(R Z163 u3 3)⟩,(R (R Z914 u90 90) u114 114),Z1603,(R u37 Z2712 37)⟩,⟨(R u65 Z418 65),(R Z1074 u69 69),Z1866,Z2909⟩,⟨Z592,Z1212,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3317⟩,⟨(R u71 Z748 71),(R Z1494 u89 89),Z2427,Z3691⟩⟩,⟨⟨⟨Z261,Z4060,Z261,Z261⟩,Z947,Z1638,Z2795⟩,⟨(R u42 Z458 42),Z1124,(R u37 Z1908 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z629,(R u57 (R u26 Z1239 26) 57),Z2258,Z3384⟩,⟨Z775,Z1528,Z2466,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3963,(R u1 Z37 1),(R u1 Z37 1)⟩,Z801,Z1563,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z330 71),(R (R Z4147 u50 50) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z998,(R (R (R Z1763 u97 97) u106 106) u114 114),Z2847⟩,⟨Z522,(R u71 Z1169 71),Z2026,(R u126 (R Z3208 u125 125) 126)⟩,⟨Z687,(R (R Z1364 u28 28) u155 155),Z2344,Z3519⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,Z864,Z1585,(R u60 Z2667 60)⟩,⟨(R u71 Z366 71),Z1028,Z1831,Z2889⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1196,(R Z2060 u103 103),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z720 7),Z1437,Z2392,Z3644⟩⟩,⟨⟨⟨Z180,Z4038,Z180,Z180⟩,Z918,Z1608,(R u101 Z2736 101)⟩,⟨(R u26 Z443 26),Z1083,Z1870,(R u57 Z2920 57)⟩,⟨Z596,Z1219,(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨Z758,(R (R Z1498 u89 89) u125 125),(R Z2434 u103 103),Z3746⟩⟩,⟨⟨⟨Z287,Z4071,Z287,Z287⟩,Z954,Z1650,Z2807⟩,⟨Z477,Z1129,(R u37 Z1915 37),(R u57 Z3012 57)⟩,⟨Z637,(R u57 Z1248 57),(R (R Z2273 u106 106) u124 124),Z3390⟩,⟨Z779,(R u126 Z1535 126),Z2482,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3972,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1568,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z339 7),(R (R Z4153 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2856 u103 103)⟩,⟨Z529,(R u71 Z1175 71),Z2031,Z3227⟩,⟨Z699,Z1373,Z2359,Z3547⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,(R u26 Z875 26),Z1590,Z2692⟩,⟨(R u71 Z370 71),Z1054,Z1847,Z2895⟩,⟨Z575,Z1200,(R u57 (R u42 Z2074 42) 57),Z3298⟩,⟨(R Z728 u143 143),Z1447,Z2411,Z3661⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,Z926,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2757⟩,⟨(R u42 (R u26 Z450 26) 42),(R Z1097 u150 150),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2924 57)⟩,⟨Z602,Z1223,Z2214,Z3327⟩,⟨Z764,Z1502,Z2444,Z3756⟩⟩,⟨⟨⟨Z291,Z4075,Z291,Z291⟩,(R Z966 u67 67),Z1656,Z2815⟩,⟨(R (R Z492 u90 90) u106 106),(R u7 Z1139 7),(R u101 Z1935 101),(R u57 Z3116 57)⟩,⟨(R Z647 u69 69),(R u57 Z1254 57),(R u37 Z2291 37),Z3430⟩,⟨Z785,(R u126 Z1542 126),Z2486,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3945,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,Z1555,Z2594⟩,⟨⟨(R Z298 u69 69),Z4110,(R Z298 u69 69),(R Z298 u69 69)⟩,Z982,Z1725,Z2833⟩,⟨Z500,(R u7 Z1149 7),(R u101 Z1940 101),(R u126 (R u122 Z3195 122) 126)⟩,⟨Z671,(R (R (R u26 Z1313 26) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3469⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u1 Z823 1),Z1577,(R u60 Z2652 60)⟩,⟨(R u7 Z344 7),Z1018,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z541 u67 67),Z1186,Z2052,(R (R Z3235 u64 64) u191 191)⟩,⟨Z704,(R (R Z1390 u89 89) u123 123),(R u126 Z2375 126),Z3609⟩⟩,⟨⟨⟨Z160,Z4010,Z160,Z160⟩,Z891,Z1597,Z2700⟩,⟨(R u1 Z398 1),Z1067,Z1858,Z2906⟩,⟨Z581,Z1206,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u126 Z3306 126)⟩,⟨(R u71 Z742 71),(R Z1473 u157 157),Z2420,Z3670⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4057,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z940 u3 3),Z1634,(R u126 Z2788 126)⟩,⟨(R u42 Z455 42),Z1115,Z1905,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z625 u5 5),Z1228,(R (R Z2222 u105 105) u123 123),Z3372⟩,⟨Z772,(R u26 Z1512 26),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3959,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1559,(R Z2616 u179 179)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4142,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R (R Z995 u28 28) u148 148),Z1751,Z2839⟩,⟨(R Z514 u3 3),(R u71 Z1163 71),Z2022,(R u126 (R u122 Z3201 122) 126)⟩,⟨(R Z678 u142 142),Z1358,(R u42 Z2336 42),Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z843 65),Z1582,(R u60 Z2664 60)⟩,⟨(R u71 Z363 71),Z1022,Z1822,(R (R Z2885 u64 64) u184 184)⟩,⟨Z557,Z1193,Z2056,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z713 7),Z1425,Z2385,Z3633⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4016,(R Z164 u3 3),(R Z164 u3 3)⟩,(R (R Z915 u90 90) u114 114),Z1604,(R u37 Z2714 37)⟩,⟨(R u65 Z424 65),(R Z1075 u69 69),Z1867,Z2910⟩,⟨Z593,Z1213,Z2170,Z3318⟩,⟨(R u71 Z749 71),(R (R Z1495 u89 89) u125 125),(R Z2430 u103 103),Z3696⟩⟩,⟨⟨⟨Z264,Z4061,Z264,Z264⟩,Z948,Z1641,(R u126 Z2799 126)⟩,⟨(R u42 (R u26 Z459 26) 42),Z1126,(R u37 Z1910 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z631,(R u57 (R u26 Z1242 26) 57),Z2267,Z3385⟩,⟨Z776,Z1529,Z2472,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3964,(R u1 Z38 1),(R u1 Z38 1)⟩,Z802,Z1564,Z2630⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4148,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z999,Z1765,Z2850⟩,⟨Z523,(R u71 Z1171 71),Z2028,Z3211⟩,⟨Z693,(R (R Z1365 u28 28) u155 155),(R u42 Z2347 42),Z3521⟩⟩,⟨⟨⟨Z141,(R (R Z3993 u50 50) u114 114),Z141,Z141⟩,Z865,Z1586,Z2679⟩,⟨(R u71 Z367 71),(R Z1046 u5 5),(R (R Z1839 u44 44) u164 164),Z2890⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1197,(R Z2061 u103 103),(R u126 Z3292 126)⟩,⟨(R u7 Z722 7),(R (R Z1442 u90 90) u124 124),(R Z2404 u39 39),Z3645⟩⟩,⟨⟨⟨Z181,Z4042,Z181,Z181⟩,Z919,Z1609,(R u101 Z2742 101)⟩,⟨(R u42 Z444 42),Z1087,(R u37 Z1875 37),(R u57 Z2921 57)⟩,⟨Z597,Z1220,(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨Z759,(R (R Z1499 u89 89) u125 125),Z2435,Z3750⟩⟩,⟨⟨⟨Z288,Z4072,Z288,Z288⟩,Z958,Z1653,Z2808⟩,⟨(R (R Z489 u90 90) u106 106),(R u7 Z1132 7),(R u101 Z1932 101),(R u57 Z3013 57)⟩,⟨Z641,(R u57 Z1250 57),Z2276,Z3424⟩,⟨Z780,(R u126 Z1536 126),Z2483,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),Z1569,(R Z2643 u113 113)⟩,⟨⟨(R u7 Z340 7),(R (R Z4154 u50 50) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1004,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2857 u103 103)⟩,⟨Z531,Z1177,(R Z2033 u39 39),Z3231⟩,⟨Z700,Z1375,(R u126 Z2365 126),Z3550⟩⟩,⟨⟨⟨Z156,Z4000,Z156,Z156⟩,Z876,Z1591,(R (R Z2694 u114 114) u124 124)⟩,⟨Z386,Z1056,Z1850,Z2897⟩,⟨Z576,Z1201,(R u57 Z2076 57),Z3299⟩,⟨(R u71 Z733 71),Z1457,Z2412,Z3663⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,Z928,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2769⟩,⟨Z451,(R Z1098 u150 150),(R u101 Z1891 101),(R u57 Z2925 57)⟩,⟨Z605,Z1224,(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨Z765,(R u26 Z1505 26),Z2450,Z3757⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,(R Z969 u67 67),Z1657,Z2817⟩,⟨Z493,(R u7 Z1143 7),(R u101 Z1936 101),(R u57 Z3117 57)⟩,⟨(R Z649 u69 69),(R u26 Z1305 26),(R Z2299 u173 173),Z3441⟩,⟨Z787,(R u126 Z1546 126),Z2487,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3952,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1556,Z2606⟩,⟨⟨(R u7 Z304 7),Z4113,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z991 u28 28) u148 148),(R u42 Z1727 42),Z2834⟩,⟨Z503,(R Z1151 u151 151),(R u101 Z1941 101),(R u126 (R u122 Z3196 122) 126)⟩,⟨(R Z673 u142 142),(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2329,Z3472⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3980,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z827 1),Z1579,(R u60 Z2655 60)⟩,⟨(R Z360 u136 136),Z1019,Z1818,(R (R Z2881 u64 64) u184 184)⟩,⟨(R Z543 u67 67),Z1187,Z2053,(R (R Z3236 u64 64) u191 191)⟩,⟨Z705,(R (R Z1391 u89 89) u123 123),(R Z2377 u106 106),Z3610⟩⟩,⟨⟨⟨Z161,(R (R Z4011 u50 50) u114 114),Z161,Z161⟩,Z902,Z1598,(R u37 Z2703 37)⟩,⟨(R u1 Z401 1),(R Z1070 u69 69),Z1861,Z2907⟩,⟨Z588,Z1209,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3310⟩,⟨(R u71 Z745 71),Z1475,Z2421,Z3689⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4058,(R Z192 u67 67),(R Z192 u67 67)⟩,(R Z943 u3 3),Z1635,(R u126 Z2793 126)⟩,⟨(R u42 (R u26 Z456 26) 42),Z1121,(R u37 Z1906 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z626,Z1231,Z2254,Z3375⟩,⟨Z773,(R u26 Z1517 26),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3960,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1560,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z320 71),Z4143,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z996 u28 28) u148 148),(R (R (R Z1759 u97 97) u106 106) u114 114),Z2841⟩,⟨(R Z515 u3 3),(R u71 Z1165 71),Z2023,(R u126 (R u122 Z3202 122) 126)⟩,⟨Z683,(R (R Z1362 u28 28) u155 155),(R u42 Z2340 42),Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u65 Z849 65),Z1583,(R u60 Z2665 60)⟩,⟨(R u71 Z364 71),Z1023,Z1824,Z2886⟩,⟨(R (R Z567 u28 28) u140 140),Z1194,Z2057,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z714 7),Z1426,Z2388,Z3635⟩⟩,⟨⟨⟨Z178,Z4034,Z178,Z178⟩,(R (R Z916 u90 90) u114 114),Z1605,(R u37 Z2716 37)⟩,⟨(R (R Z436 u89 89) u105 105),Z1076,Z1868,Z2911⟩,⟨Z594,Z1215,Z2185,Z3319⟩,⟨(R u71 Z751 71),(R (R Z1496 u89 89) u125 125),(R Z2432 u103 103),Z3742⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4064,(R Z269 u5 5),(R Z269 u5 5)⟩,Z950,Z1646,(R Z2802 u114 114)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1127,(R u37 Z1911 37),(R u57 Z3010 57)⟩,⟨Z632,(R u57 (R u26 Z1244 26) 57),(R (R Z2270 u106 106) u124 124),Z3386⟩,⟨Z777,(R u126 Z1530 126),Z2476,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3965,(R u1 Z39 1),(R u1 Z39 1)⟩,Z803,Z1565,Z2639⟩,⟨⟨Z334,Z4149,Z334,Z334⟩,Z1000,Z1773,(R Z2853 u103 103)⟩,⟨Z525,(R u71 Z1172 71),Z2029,Z3225⟩,⟨Z696,(R (R Z1366 u28 28) u155 155),(R Z2353 u62 62),Z3524⟩⟩,⟨⟨⟨Z152,Z3994,Z152,Z152⟩,(R u26 Z866 26),Z1588,Z2680⟩,⟨(R u71 Z368 71),Z1051,(R (R Z1843 u44 44) u164 164),Z2892⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1198,(R u57 (R u42 Z2067 42) 57),(R u126 Z3293 126)⟩,⟨(R u7 Z723 7),(R (R Z1444 u90 90) u124 124),(R Z2408 u39 39),Z3647⟩⟩,⟨⟨⟨Z182,Z4043,Z182,Z182⟩,Z921,Z1614,(R (R Z2748 u113 113) u125 125)⟩,⟨(R u26 Z446 26),Z1091,(R u37 Z1876 37),(R u57 Z2922 57)⟩,⟨Z598,Z1221,(R (R Z2195 u44 44) u171 171),Z3324⟩,⟨Z761,Z1500,Z2437,Z3752⟩⟩,⟨⟨⟨Z289,(R (R Z4073 u50 50) u114 114),Z289,Z289⟩,Z961,Z1654,Z2811⟩,⟨(R (R Z490 u90 90) u106 106),(R u7 Z1135 7),(R u101 Z1933 101),(R u57 Z3014 57)⟩,⟨Z644,(R u57 Z1251 57),(R u37 Z2278 37),Z3425⟩,⟨Z782,Z1540,Z2484,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3974 u50 50) u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z817 1),Z1571,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 Z341 7),(R (R Z4157 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1005,Z1799,(R Z2858 u103 103)⟩,⟨Z535,Z1182,(R Z2034 u39 39),(R (R Z3232 u64 64) u191 191)⟩,⟨Z701,Z1384,(R u126 Z2369 126),Z3551⟩⟩,⟨⟨⟨Z157,Z4001,Z157,Z157⟩,(R u26 Z878 26),Z1592,(R (R Z2695 u114 114) u124 124)⟩,⟨Z387,Z1058,Z1851,Z2901⟩,⟨Z577,Z1202,(R u57 Z2080 57),Z3300⟩,⟨(R u71 Z736 71),(R Z1469 u157 157),Z2414,Z3665⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,Z932,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2778 u50 50) u62 62)⟩,⟨(R u26 Z452 26),Z1106,(R u101 Z1892 101),(R u57 Z2926 57)⟩,⟨Z609,Z1225,(R Z2218 u105 105),Z3351⟩,⟨Z768,(R u26 Z1506 26),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3767⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4106,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,Z1658,Z2821⟩,⟨Z496,(R u7 Z1145 7),(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨(R Z651 u69 69),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3443⟩,⟨Z788,(R Z1547 u90 90),(R u57 Z2499 57),Z3941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2063207 ok2063207)
