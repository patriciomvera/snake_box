import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2398613 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033983072) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 1695943) (lf 139104060407996)) (node (lf 2214731785) (lf 3557187619) (lf 104576584825608357357961242) (lf 3359031)) (node (lf 88520954929301) (lf 35738221977629) (lf 1013431976714698912) (lf 12886007872)) (node (lf 106113677910169) (lf 1613893) (lf 1941613) (lf 11275206696))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 58827831877675) (lf 14698602707) (lf 1024097)) (node (lf 14161191059) (lf 1499191) (lf 123709890978005) (lf 3293511)) (node (lf 32437539397651) (lf 1564735) (lf 130307497681061) (lf 16912539772)) (node (lf 2886000675) (lf 1630279) (lf 1957999) (lf 11543642156))) (node (node (node (lf 1122313) (lf 125358553464916) (lf 1122313) (lf 1122313)) (lf 130304812884133) (lf 9003002017000365523092) (lf 3547567)) (node (lf 86321931657349) (lf 9076653868811560468630) (lf 9298167940976811344028) (lf 3359067)) (node (lf 121506840682651) (lf 140200551866551) (lf 131407143297191) (lf 126454038577176)) (node (lf 125905692565667) (lf 972891882211819716) (lf 2007251) (lf 116560447045686))) (node (node (node (lf 42334217805837) (lf 126459138850916) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 123709622509781) (lf 3408153)) (node (lf 84023517546408279781031942) (lf 105016045559963) (lf 8265145767599913156766) (lf 3449251)) (node (lf 14966595743) (lf 106115557171361) (lf 7584129097) (lf 126454307012636)) (node (lf 127004935774371) (lf 6241755205) (lf 16577781975) (lf 109964048269376)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 97318121824393) (lf 123709085556937) (lf 140204310257855)) (node (lf 10805715081) (lf 3959840803) (lf 14967070931) (lf 3359035)) (node (lf 119307280507017) (lf 106115557187757) (lf 7181475939) (lf 1695879)) (node (lf 123705863938201) (lf 55531042021381) (lf 68726792233005) (lf 100067101294636))) (node (node (node (lf 13221601413) (lf 15033172047) (lf 13221601413) (lf 13221601413)) (lf 129205167055019) (lf 1744981) (lf 794689)) (node (lf 14161240211) (lf 1396146124410372118) (lf 121510733455517) (lf 3244363)) (node (lf 102814874558611) (lf 69823216705591) (lf 1099008066820260036) (lf 10200973336)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 140203773452463) (lf 12885426228))) (node (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 1540282755446358086) (lf 3162383)) (node (lf 702645114753925252) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3277151)) (node (lf 121508719730829) (lf 140200551833759) (lf 1108012517094375590) (lf 92369446043676)) (node (lf 125905692565637) (lf 972891882211819656) (lf 2023603) (lf 12214730806))) (node (node (node (lf 112711552966797) (lf 15435956326) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 123709622509721) (lf 3522845)) (node (lf 118208171548823) (lf 855787295844221082) (lf 53332690051105) (lf 3416479)) (node (lf 12819095703) (lf 869299194305118368) (lf 925769) (lf 94569274638376)) (node (lf 127005875298467) (lf 15906513101) (lf 8523833403) (lf 117660629778496)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 6789194545579406164104) (lf 941365585509941392) (lf 140204243140798)) (node (lf 14027071633) (lf 12550824099) (lf 1810525) (lf 3350935)) (node (lf 6789122479188201341064) (lf 139100906021037) (lf 15369789603) (lf 15033491552)) (node (lf 106113677861009) (lf 125908377215173) (lf 139104127590605) (lf 109962706092076))) (node (node (node (lf 73735) (lf 15436734566) (lf 73735) (lf 73735)) (lf 1053944579064422562) (lf 1531274456545656852) (lf 3195139)) (node (lf 46731190542357) (lf 105015642841239) (lf 123709890928797) (lf 3391829)) (node (lf 981871590655615122) (lf 106115691405471) (lf 9003074083391570215076) (lf 13087473688)) (node (lf 1351717) (lf 40136939708425) (lf 925745) (lf 15033172020))) (node (node (node (lf 110511187435657) (lf 14362214486) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 119311441748167) (lf 3293455)) (node (lf 17044108140563) (lf 1531963) (lf 140202833862875) (lf 3514795)) (node (lf 8117414157133615890572) (lf 4362592317) (lf 843877) (lf 105563585773596)) (node (lf 30239321546787) (lf 1679555) (lf 1108019663920054450) (lf 116560715481146))) (node (node (node (lf 1302673) (lf 17046683760) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 119311307448473) (lf 3309863)) (node (lf 6715326495144419672198) (lf 1548349) (lf 123710025212065) (lf 3277185)) (node (lf 1318945) (lf 565315) (lf 1925227) (lf 109962437656616)) (node (lf 8486322024707295297670) (lf 13758931085) (lf 8389615677) (lf 12885819456)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (lf 828759099802173576) (lf 5704933395) (lf 1040481)) (node (lf 82814444134824463330082835) (lf 1387141674136125460) (lf 68725718556749) (lf 3178821)) (node (lf 7969822190145161576584) (lf 139101174472861) (lf 6778806341) (lf 15436144742)) (node (lf 7084274890716363292816) (lf 125908377182341) (lf 1135037413930598572) (lf 117659287601196))) (node (node (node (lf 1122439) (lf 16913129596) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 9003002018649834406084) (lf 3318163)) (node (lf 46732801122309) (lf 9076653869361651925158) (lf 139103053717709) (lf 3359063)) (node (lf 85837127663781805736280084) (lf 140200686117047) (lf 7449927719) (lf 116558433779736)) (node (lf 55528894341157) (lf 119310502125765) (lf 679987) (lf 16912449588))) (node (node (node (lf 7379454313395251101828) (lf 126458870415456) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819226795) (lf 9076798002144061571222) (lf 3178773)) (node (lf 47832447000599) (lf 94905178124558541550600218) (lf 140202833862815) (lf 3482023)) (node (lf 6375596055) (lf 106115691421873) (lf 7584145449) (lf 13892812828)) (node (lf 56628540137507) (lf 1794243) (lf 138554908639444) (lf 12483166266))) (node (node (lf 1433759) (lf 797232803100295312) (lf 6376104027) (lf 3424565)) (node (lf 1253401) (lf 68723570860085) (lf 123709890961617) (lf 11275395112)) (node (lf 53328528777241) (lf 1614019) (lf 15906726059) (lf 117659019165736)) (node (lf 3288670247) (lf 647239) (lf 139104127525053) (lf 1597519))))) (node (node (node (node (node (lf 1106053) (lf 15301640259) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 1827023) (lf 1139544861982818492)) (node (lf 3288473609) (lf 3557187603) (lf 14967087323) (lf 3408183)) (node (lf 84122774184073) (lf 33538661785629) (lf 1013431976446263456) (lf 1597575)) (node (lf 123705863954585) (lf 55531042054213) (lf 68726792478765) (lf 138549740404776))) (node (node (node (lf 13221568645) (lf 14227767375) (lf 13221568645) (lf 13221568645)) (lf 102816082665643) (lf 14430134419) (lf 1024065)) (node (lf 10403111059) (lf 34638307581975) (lf 139103322218715) (lf 3342663)) (node (lf 50031738724379) (lf 35738356244535) (lf 125909316706469) (lf 17046757502)) (node (lf 11208532131) (lf 56630687899719) (lf 110620845065368920025317422) (lf 138550008840236))) (node (node (node (lf 22541666230281) (lf 126458065109076) (lf 22541666230281) (lf 22541666230281)) (lf 6936768500368374268044) (lf 9003002018649834291348) (lf 3178761)) (node (lf 117108525703317) (lf 106115288719529) (lf 9298154428528259072156) (lf 3277149)) (node (lf 103914386186389) (lf 140200551866543) (lf 1108016365720846534) (lf 10201464856)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 2007219) (lf 123157516910646))) (node (node (node (lf 95118293082253) (lf 15301738596) (lf 95118293082253) (lf 95118293082253)) (lf 26941189365801) (lf 119311441764553) (lf 3490073)) (node (lf 100615582834835) (lf 103916399583387) (lf 9371954918371161129118) (lf 3187075)) (node (lf 10671579287) (lf 106115557105825) (lf 7584129065) (lf 10469900316)) (node (lf 100617059377319) (lf 7315497029) (lf 16577781943) (lf 12885549120)))) (node (node (node (node (lf 1204359) (lf 917571) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 123709085556881) (lf 140203773386943)) (node (lf 11879456905) (lf 12550856883) (lf 14967070875) (lf 3391803)) (node (lf 88520954912905) (lf 106115557187741) (lf 106993846205060452603936802) (lf 14228185172)) (node (lf 106113677893777) (lf 97926681079912863791333380) (lf 139104127639781) (lf 102266124582956))) (node (node (node (lf 11074183301) (lf 15301640271) (lf 11074183301) (lf 11074183301)) (lf 837765199746654370) (lf 1531274456545771588) (lf 14167666970339222224960)) (node (lf 1220629) (lf 105015777091763) (lf 139103053766813) (lf 3260747)) (node (lf 120407060603027) (lf 96114251527134608856825886) (lf 1099008066820260004) (lf 102264782405656)) (node (lf 12013854883) (lf 8486430125394151096454) (lf 1076488969238724782) (lf 647220))) (node (node (node (lf 92919001325701) (lf 123159664394326) (lf 92919001325701) (lf 92919001325701)) (lf 3154468903) (lf 1540282755446358038) (lf 3211535)) (node (lf 954846693886673028) (lf 105565532897432) (lf 105785658228184424664121374) (lf 3293535)) (node (lf 8117288054694580748428) (lf 7084410014100092207262) (lf 1108016365720617126) (lf 94568469331996)) (node (lf 774711505958748292) (lf 972891882211803272) (lf 1859795) (lf 138550679928886))) (node (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524526761) (lf 119311441666201) (lf 3178785)) (node (lf 118209782161559) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3441021)) (node (lf 14966579351) (lf 869299194305052832) (lf 925737) (lf 100066832859176)) (node (lf 127005875364007) (lf 14027432077) (lf 8255266875) (lf 123158187999296)))) (node (node (node (node (lf 1597603) (lf 13422420040) (lf 1597603) (lf 1597603)) (lf 828759099802173604) (lf 1728595) (lf 140203706269886)) (node (lf 14027202705) (lf 12550824083) (lf 68725718605909) (lf 3408193)) (node (lf 7969714099905612644488) (lf 139100906021021) (lf 15772475619) (lf 15301640199)) (node (lf 123705863905425) (lf 117111478853765) (lf 139104127590573) (lf 11543371820))) (node (node (node (lf 188423) (lf 917583) (lf 188423) (lf 188423)) (lf 1417261) (lf 121510599237843) (lf 3227907)) (node (lf 46730922074117) (lf 105015642742935) (lf 139103322218701) (lf 3424597)) (node (lf 981886983952621714) (lf 140200686117051) (lf 1099008066820014244) (lf 109961363914776)) (node (lf 29140078338083) (lf 4899528713) (lf 1007699) (lf 15301640244))) (node (node (node (lf 110512261177481) (lf 138552827412566) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 122609976631495) (lf 3326223)) (node (lf 30238247673875) (lf 94902964506261946789871642) (lf 123710025195679) (lf 3228003)) (node (lf 2214846487) (lf 4362592289) (lf 6913040457) (lf 13087506460)) (node (lf 30239724216359) (lf 1794253) (lf 16980549861) (lf 123157785346106))) (node (node (node (lf 1433745) (lf 139654889193596) (lf 1433745) (lf 1433745)) (lf 97318390276241) (lf 123709622395033) (lf 3457325)) (node (lf 7895918115861830975622) (lf 35738222026805) (lf 123710025179345) (lf 3342721)) (node (lf 18144022470681) (lf 581699) (lf 7181459499) (lf 11274936360)) (node (lf 1384489) (lf 15906611405) (lf 14020088513050138345532) (lf 138551351017536)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 828759099802157192) (lf 14430150867) (lf 1040449)) (node (lf 10134659219) (lf 1387137825643986964) (lf 51132995575837) (lf 3195205)) (node (lf 7969822190145161560200) (lf 139100905906333) (lf 6778806309) (lf 917511)) (node (lf 8264866511433774596240) (lf 7822338331541218279556) (lf 1067481769849749676) (lf 123156845821996))) (node (node (node (lf 1237127) (lf 17046683727) (lf 1237127) (lf 1237127)) (lf 130304007577771) (lf 8117540287063797563540) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 9076653869361651925142) (lf 139103053717661) (lf 3408215)) (node (lf 85837127663781805736230924) (lf 140200686117039) (lf 6912794663) (lf 117657945423896)) (node (lf 55528894275589) (lf 119310502125705) (lf 1666398938913718322) (lf 17046683700))) (node (node (node (lf 24740957921293) (lf 15033303136) (lf 24740957921293) (lf 24740957921293)) (lf 16040452267) (lf 9076770979996205891734) (lf 3227927)) (node (lf 47832446984211) (lf 94905178115550791936065562) (lf 140202699612375) (lf 3359091)) (node (lf 6375858207) (lf 106115691421857) (lf 843849) (lf 116558702215196)) (node (lf 56628540203047) (lf 1925315) (lf 17114783975) (lf 138550948364346))) (node (node (lf 927837191354318982) (lf 1466419) (lf 6241869851) (lf 3473717)) (node (lf 1261025489527685140) (lf 33539064438813) (lf 123709890896033) (lf 11543830572)) (node (lf 87046201075363972919820304) (lf 1630403) (lf 16040943843) (lf 123156577386536)) (node (lf 2751782921) (lf 778319) (lf 139104597410012) (lf 14227767363))))) (node (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 92919941079177) (lf 1958095) (lf 2089087)) (node (lf 9731940489) (lf 3959873587) (lf 14832853203) (lf 3506487)) (node (lf 101715094462613) (lf 68723570810925) (lf 1013430876934635680) (lf 13422878792)) (node (lf 123708011454623) (lf 46734143692805) (lf 68727060930605) (lf 139649252048936))) (node (node (node (lf 10000375941) (lf 14228774996) (lf 10000375941) (lf 10000375941)) (lf 102815948431523) (lf 14698569875) (lf 925793)) (node (lf 12013723795) (lf 1396149973036711974) (lf 123709890977949) (lf 3162443)) (node (lf 102815008792731) (lf 34638576148527) (lf 130307497435301) (lf 85772107743256)) (node (lf 11476967587) (lf 98531217785703672605851654) (lf 140203773485287) (lf 139649520484396))) (node (node (node (lf 40134926082057) (lf 14227996756) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486540) (lf 1761367) (lf 3211529)) (node (lf 117108257235077) (lf 106115288719513) (lf 9298167940976408625308) (lf 3211615)) (node (lf 103914654638229) (lf 140200551866527) (lf 1108016365720846502) (lf 138548666662936)) (node (lf 125905692598437) (lf 936859236700815496) (lf 2023651) (lf 125356540198966))) (node (node (node (lf 112710479126669) (lf 138553766936676) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 119311441764505) (lf 3522841)) (node (lf 118207768879251) (lf 102816351084699) (lf 9371950412022486253726) (lf 3219847)) (node (lf 12819095707) (lf 7121298999747529801888) (lf 827465) (lf 138548935098396)) (node (lf 127005338443943) (lf 14027432133) (lf 16577650871) (lf 13893107776)))) (node (node (node (node (lf 1335431) (lf 1597552) (lf 1335431) (lf 1335431)) (lf 101716705222821) (lf 123709085524113) (lf 140204243271902)) (node (lf 14026940553) (lf 12282388643) (lf 14698569883) (lf 3522875)) (node (lf 119309428007061) (lf 139101174472891) (lf 15504023779) (lf 14362402902)) (node (lf 123705863938193) (lf 117111747322053) (lf 130307900350637) (lf 105564659515436))) (node (node (node (lf 13221666949) (lf 15302516836) (lf 13221666949) (lf 13221666949)) (lf 1053937981860438178) (lf 1531274456545771540) (lf 3162371)) (node (lf 46730922074131) (lf 105015777091735) (lf 123709890928845) (lf 3342667)) (node (lf 120409073885339) (lf 106115691405495) (lf 1062975421309026468) (lf 105563317338136)) (node (lf 12013887651) (lf 8486466157489704943750) (lf 1144045712696787118) (lf 14227767348))) (node (node (node (lf 110512261111941) (lf 125358687682646) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 1540278906820018198) (lf 3244303)) (node (lf 954848892909928580) (lf 101717040758936) (lf 105785658223678075989245982) (lf 3318163)) (node (lf 8117414157133615939732) (lf 9371806279240076607646) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 1026915284114751620) (lf 12175328519692063703106) (lf 1859763) (lf 139650191573046))) (node (node (node (lf 918828892453707908) (lf 139653412798566) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783085) (lf 123709622493385) (lf 3326241)) (node (lf 118209782145171) (lf 846779546229620890) (lf 123710025212121) (lf 3359103)) (node (lf 14966841503) (lf 869299194036617376) (lf 7583899689) (lf 105564391079976)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 8255135803) (lf 125357211287616)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 5839167571) (lf 1040509)) (node (lf 7674638256168252833928) (lf 837769598262853778) (lf 51133398294557) (lf 3522881)) (node (lf 7969822190145161576596) (lf 106115557073053) (lf 15504007331) (lf 15301927012)) (node (lf 123708011454617) (lf 125907571875973) (lf 130307497500845) (lf 13892943916))) (node (node (node (lf 319495) (lf 1695856) (lf 319495) (lf 319495)) (lf 59926403964965) (lf 121510330785941) (lf 3252619)) (node (lf 46732801155093) (lf 135802505322663) (lf 123709890863261) (lf 3490133)) (node (lf 1286173) (lf 106115691372719) (lf 1892455) (lf 10201194520)) (node (lf 29140078370853) (lf 4899512329) (lf 1007667) (lf 15435874356))) (node (node (node (lf 110512261243017) (lf 139652339056726) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 9076798002144061571270) (lf 3358995)) (node (lf 30238650343447) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3211631)) (node (lf 4228128799) (lf 11806208975238779502624) (lf 6913040425) (lf 109961632350236)) (node (lf 56628540153895) (lf 1925325) (lf 16980549845) (lf 125356808634426))) (node (node (lf 1302663) (lf 106114751766673) (lf 1008925627905638600) (lf 3375413)) (node (lf 7896026202252887867526) (lf 33539064504365) (lf 123710025179297) (lf 10201653272)) (node (lf 18143888220177) (lf 680003) (lf 16040960235) (lf 13892911144)) (node (lf 22542605918217) (lf 14832738445) (lf 139104664527069) (lf 139650862661696)))) (node (node (node (node (lf 4630585349) (lf 13422690376) (lf 4630585349) (lf 4630585349)) (lf 32438747504683) (lf 14698586323) (lf 8523751521)) (node (lf 10403094675) (lf 11363464594523139899412) (lf 68725718556701) (lf 3227973)) (node (lf 1269787) (lf 864795044787617948) (lf 7315693637) (lf 1106032)) (node (lf 1335331) (lf 8412634141899923931268) (lf 1135037413930401964) (lf 125355869110316))) (node (node (node (lf 1368199) (lf 17047347326) (lf 1368199) (lf 1368199)) (lf 130304007577765) (lf 9003002018649834406036) (lf 3449251)) (node (lf 86321931657363) (lf 9076626847213796245654) (lf 139103053652125) (lf 3490135)) (node (lf 88521223397525) (lf 140200686117023) (lf 131407143526599) (lf 123155503644696)) (node (lf 95119098552483) (lf 119311039013061) (lf 2023669) (lf 102266795671606))) (node (node (node (lf 24740957888517) (lf 138553498501216) (lf 24740957888517) (lf 24740957888517)) (lf 12819226791) (lf 9076798002144061472918) (lf 3293463)) (node (lf 47832447049751) (lf 105016045559987) (lf 140202699612319) (lf 3539315)) (node (lf 10805829787) (lf 106115691389105) (lf 843817) (lf 123155772080156)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 17114783959) (lf 139650460008506))) (node (node (lf 1187857) (lf 3691421747) (lf 6376087635) (lf 3506485)) (node (lf 1261021641035644936) (lf 68723570860077) (lf 1013431976714764496) (lf 1105972)) (node (lf 106113677910173) (lf 1728707) (lf 16040943787) (lf 125355600674856)) (node (lf 2751766537) (lf 909391) (lf 139104597409980) (lf 14228676692))))) (node (node (node (node (node (lf 1335429) (lf 15435874371) (lf 1335429) (lf 1335429)) (lf 101716705222823) (lf 1712209) (lf 14093884496544365527102)) (node (lf 14026940557) (lf 3691405331) (lf 14832853147) (lf 3522871)) (node (lf 88520954929289) (lf 68723570810909) (lf 1859683) (lf 1105999)) (node (lf 106113677893785) (lf 46734412128261) (lf 68726792429613) (lf 11543150636))) (node (node (node (lf 11074117765) (lf 14362001487) (lf 11074117765) (lf 11074117765)) (lf 129205167038635) (lf 8043744303020015894674) (lf 925761)) (node (lf 12013756563) (lf 1396149973036711958) (lf 139103053766869) (lf 3195211)) (node (lf 120407194837147) (lf 34638576148511) (lf 134705543946405) (lf 94568200896536)) (node (lf 12013838499) (lf 127008023060679) (lf 140203773485231) (lf 12214255668))) (node (node (node (lf 79791760605864921497911300) (lf 138552693194836) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488437388) (lf 52232641470487) (lf 3326217)) (node (lf 117108525670533) (lf 101717107875993) (lf 1826911) (lf 3244383)) (node (lf 121508719730837) (lf 140200551833775) (lf 1071983720075411622) (lf 139648178307096)) (node (lf 125905424130181) (lf 972888033719779464) (lf 2023635) (lf 126456051843126))) (node (node (node (lf 95118293049477) (lf 139653278580836) (lf 95118293049477) (lf 95118293049477)) (lf 35737416605737) (lf 123709622509769) (lf 3490077)) (node (lf 100615985504407) (lf 855787295844221098) (lf 1843297) (lf 3391869)) (node (lf 14966579355) (lf 869299194305118384) (lf 827433) (lf 139648446742556)) (node (lf 127005875314855) (lf 14832771277) (lf 8389615675) (lf 116561118134336)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 1008921229322191048) (lf 140204243271870)) (node (lf 11879587985) (lf 12282388627) (lf 999920078253867162) (lf 3277119)) (node (lf 119307817394313) (lf 103916399599773) (lf 15772459235) (lf 15033171975)) (node (lf 123708011454621) (lf 125907840344261) (lf 139104127639725) (lf 13087637548))) (node (node (node (lf 13221798021) (lf 15435874383) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430763) (lf 1531270608053633044) (lf 3187075)) (node (lf 29139004497941) (lf 105015642841255) (lf 139103322218709) (lf 3375445)) (node (lf 837756402579759250) (lf 106115691405487) (lf 1099004218327990436) (lf 10201096216)) (node (lf 8338730055520019054755) (lf 1646665) (lf 925805) (lf 14362001460))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 11879702699) (lf 1540282755446259734) (lf 3260687)) (node (lf 1237015) (lf 105565532782744) (lf 123710025195735) (lf 3408225)) (node (lf 8117414157133615939724) (lf 1581121) (lf 7584145509) (lf 102265050841116)) (node (lf 1368103) (lf 1695949) (lf 1728691) (lf 12482895930))) (node (node (node (lf 9961593105864873607174) (lf 16912449648) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 123709622493337) (lf 3162407)) (node (lf 118209782210711) (lf 855786745484361882) (lf 123710025212113) (lf 3383707)) (node (lf 8191210140627843104918) (lf 869298094524989600) (lf 598057) (lf 13087604776)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 2072701) (lf 126456722931776)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 828755251310133384) (lf 6107603027) (lf 1040497)) (node (lf 1812111379) (lf 1387141674136125476) (lf 53332555767837) (lf 3547567)) (node (lf 7969822186296669536392) (lf 139101174472877) (lf 1876069) (lf 15435874311)) (node (lf 123708011454609) (lf 125908377247941) (lf 139104127393965) (lf 116559775957036))) (node (node (node (lf 581639) (lf 16912449615) (lf 581639) (lf 581639)) (lf 90673421238059478307651620) (lf 117112149942421) (lf 3285391)) (node (lf 46732801187861) (lf 7010591510958326464662) (lf 139103322218653) (lf 3539285)) (node (lf 51129505521691) (lf 106115691372703) (lf 6913024071) (lf 13892780056)) (node (lf 29140078338053) (lf 114912455614661) (lf 811091) (lf 917556))) (node (node (node (lf 7379382255801213173892) (lf 125359358771296) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 8191327264458147414166) (lf 3490067)) (node (lf 47830836387863) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3285391)) (node (lf 4228112407) (lf 106115691421881) (lf 925799) (lf 10469629980)) (node (lf 30239724199971) (lf 1794255) (lf 16443547861) (lf 126456320278586))) (node (node (lf 1433735) (lf 106114751733905) (lf 1794139) (lf 3391797)) (node (lf 7896026205551422750854) (lf 33539064504349) (lf 123710025113761) (lf 10470088732)) (node (lf 35736342732825) (lf 811075) (lf 15906726115) (lf 116559507521576)) (node (lf 2751782949) (lf 15906480269) (lf 139104664395965) (lf 13423370312)))) (node (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 32438613270563) (lf 14295916691) (lf 1024113)) (node (lf 12013707411) (lf 1387141674136010772) (lf 105181121531399715726917660) (lf 3227975)) (node (lf 32437673631771) (lf 1135011022429847708) (lf 6778560549) (lf 16912449543)) (node (lf 2617548835) (lf 8412670172895966150788) (lf 1135037413527748780) (lf 126455380754476))) (node (node (node (lf 1630343) (lf 123159530176596) (lf 1630343) (lf 1630343)) (lf 130304812916909) (lf 9002984002601856041108) (lf 3514795)) (node (lf 117108257235091) (lf 9076653869361651826838) (lf 8265136760400524181660) (lf 3539287)) (node (lf 103914654638235) (lf 105015911309487) (lf 131407143526567) (lf 125354526933016)) (node (lf 125905424130211) (lf 114912455598217) (lf 2007267) (lf 105565330604086))) (node (node (node (lf 42334217674757) (lf 139653010145376) (lf 42334217674757) (lf 42334217674757)) (lf 16040452263) (lf 9076798001593970114710) (lf 3375385)) (node (lf 84023517438318590189256710) (lf 105016045559979) (lf 140202699579551) (lf 3252619)) (node (lf 12819112095) (lf 106115691389089) (lf 925797) (lf 125354795368476)) (node (lf 100616656707747) (lf 1053962173398220994) (lf 17114783927) (lf 13087801408))) (node (node (lf 1140957193) (lf 3959857203) (lf 6376087579) (lf 3522869)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 1013431976714764448) (lf 12214919222)) (node (lf 123705863954589) (lf 1859779) (lf 1071986469458690218) (lf 126455112319016)) (node (lf 3288670217) (lf 1712335) (lf 139104597278908) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p2398613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x277e23389de93c713544284585860a124414c829f112a09ec2da85b904fa06d4359842d0b0a1abc37786b90c2a1f643e4878110e20cb42ef82c30c220aec26384d5019e25ac42849e18c3e1fc24efc50302e202d433b867d0dd21b4433086b5088610c40208381079527762be822c93b7174c0e3852a93b3014c10c49d784fe0be414e49818b7a16fc4c0462d8dc618b400049d58dbe1a724e9c1190236026c07b49d18bb614542e848ef858623ba4e7c27106cd273614c88a908591ab635683cc939702d44e4c0ff11560a624e3c27f05e60a624e2c27d0551270e2e3843893830bdc14c49bf894e123a474c2bd057609744744443816a03fa21dc43b0b82110a4dec5b3085926ee13e8974937303540698630912b0be444a49b78b7210b2359c5f30d6610b24dac0d9054d199613a826d00f519063208664936722ac07f49b182ce04ca034c59700d126be0f382b8935b03b415e49ab8d520f324d4c0eb08b513a627480fa9333028c4cc43838706231a4d3c0eb057526961c08430934702d421749a18fea267e3138870933b0c640c3860113370fdc0a846ab820e084231bc3cd0c6e1aaa034c069048d26660b181328cc71b443314997872a14ba4cac2f504fe227a4c9c751038e085c295852f07de008c1cd48a5830622924c8c0eb0579263e28685e111a91d7e253875e931702d414f49898dde1ae24bcc28b065a0ba24bac305052d24be04e8487026124060c8827705920db2459c5c90bb60b9c174822702ce16ac309468f8c9e1b5c3474887838e085a32cc08f00f502ee00080bb0c5a1b8c32c475f883a11023aac50d12011d462eb81c7073214ba3a4c7490eaa15a43b1474992ea24bc3ae874908ce1d643a986f70ea2262c1dc83ad0a261d8c2af875f0ba6162c2944751925e1d743ac8753110e25e43a8875f0abe1d8a3a8c92f0eba1d643a986f70ba617fc45987630aae189c3b087511312183430885a9067a0d6c03d840d0a011d26497875d0eb21d4c3b1855f0ad6155c3af87490ec22624313861f0c2e1d443b287670ba6263444385ff116613fc1ad8610931b174c28685a50b161514307857f0a5607840f28333038a08aa4c4c5db1311262e4c587610aae1d8a4c5c5131316150c2ed8978931716944bc49898c2e1d9a4c3c0e700f5261620e84389307143c294498183ce15224bfc0c5087d25f630c876692f70e0446349798ece25de30b876292eb1d9430f876292e70ce430846a5811e095403d462f8c5e1a941e6497184fe0bcc14b496f8aea16b4130825b05cd25b61d389090b9615224b5c415089525a62f482d48d671bac37086b292cf0ca41534965844a0b9a19fc223067d258e1c8852892c30e9c22f495f8d4e0f3219fc33f05cd199e26c86108c7f18fc333495d8bbe0aea4adc12502dd25661a1834500f5255e31089558c3e216a4a9c6190fb9254630b87f0929f13542ee8610929b157c3f8494b8c4e1c72478c32f11e125261378366928f088c19782e6928b18644244943862617fa48fc91f00f525061a082ba923f088c1a182eb05ce04a448f493f88e2030c089493d8b9610f249dc4090a0924e62ea84bb126f0c642ff49358c3e1d0a499c7eb126318943f8492f8c4a1d8a496c6290c4e216a495c33b067a01ea494c2190346086a493c32d057524960f1807a924722a4217492191520a7248fc291002924762ea83170bfd246e28685289233164c29546938d260a7a48bc5df06920aea48ac3ef07da17ea489c1e7042d24463138742921f21bc2c9890d8ba617ea485c5db0c2124261d385e108b5241e30b8746920b15443f649038bae24061c8852e91ff077c14682bc91fb09f414d48fb8672177c30748f98c4a1c7247bc33706d923d600a837906f60f1a479c27d054923c6198807a91df078c473c8e7066a23b62e482be91d7094c474c15f00f5239e19a82b68db309bc0f182188cd3190433446738db219ca472c6250f41238e137807a91c318943db48df843608640d181cc91bb0ccc17448db8666184232ec41d087918e631c865c91b3174c2c983170bf923262eb85cb0a22232421f48d78bba1162440c5d5110123561d3854891a71e8413887f091a3174c2c985fc8d2721f434948cf88e202fc08b48cd892e10c2465c6270f6d1ff63fe8014919302fc00a48c7882a10ba462c473032a0462459c4d10bf6162c45948c382ce04c2460c6810dde197a325c06f079a192c37286a6917f12ec2ff48bd895e10f245dc41b08b51a1e32086868ddb1bbc37648b98a1a151245bc163014603c245ac4bb0c0522ce2c883de9163059424748af896a12941ef467f8c8219fa456c0fd115719dc37486609153225c33e48a7817e107c21e48a5832601ea451c6db0b75194e03780470c921b8c321463b80de18ec32948a1823a05ba44fc1b5052d22760c2819700f5226e1c0842e913318f437548978c7e1ad244ac27f05311b9e37486e6912710942e848918dde1a02318c00100de18c4372864a8c6b000431a8632911f108422f488d84fa0a6234ac6410d29222e19c83410639222637486b0910f128c25983de910b01c4039834a910700041e686330dbe1aa2440c4af0bf521fe1ee84c28c7b18f433c487d8dd219da0bfc18d02fe01ea43dc315031e0daa1edc3db002921e61c8843890ef21d4430855710c521d62af855110d1) (ReplayFast.packedGroup 6 0x185412288af0c3e0f3c070849106da0b0c49787d90e861e0438e827f016a0a6433e86d10ade1ad440e842d0a36274e20a8850936f120c30844c3936e0a62122c3cf01c20c24145836b0db6274c44e84c304460fcc1fa824493a700ec01e87230bbe0b024abc5ef0852274c16286e106d921ee005803b000600e406681108cb7056c4ab89e110f609b413a88870cb6199e30f871d00f618543338870923f03ac22b46678bbe199a443c339110e196c0a448878c2a1c8a43dc87b0dc3187c19c88e28d03015408d46798c42216a335c61f0f41056e30f815a89f715d42bc88870c1d056e00087a112ae056c30f861513c213ec3e4849104fa19ac45787d9103a1d8c2f380b70d020a6443186790cfa1b8436886eb0d6a156c2f9843110d215bc2c083810a5a1e02457c30705f21d3a335c5ef08520f3c457826d04ea1c74438889d0cd522be2f78429079e0c2438e887106660dac278889d0c22088c443c5c905cd13ee41a87c9103a13ec138891e89f71c7418a818f06de21ec4438491123e0b243ec880d0e8621c417c88af016a24ac27d806310c616340e28246923f15bc3c04887910e1014201883d0666184a443c18f110e09b413a871d0cd621c2443c87b066621c2335c3330612221c4f9464980de1924371866a869b01cc038834c9167169430748879166199a36bc40307fe140a22ec03b0072231222bc4570b8e1172347c1cf05490f5e2f083a708b90f3e1e783d709850cae195868f00dd193e36b864e8db7121c174439f86f20e7a35cc30906660daa0adc61f0f92187c00087a102b62782358c0b713991a0618380b709f5146e233888689f709f414c86790cfa1b8436886eb0d6a10b421885b30a3a17ca0adc15b0c2a187c310849110e2216c41a871d10c61a0428d885108ce221c27d89de8d03187c310885b000202dc05a87630e860c540c785670f02234c2f8c2c906dd146e20a827d085a1abc35a86ef0da21b6c33e829b0532146c2f885ba82b7185430f8621092221c442d8835101a1c740ad84fb09f213bc1f3840d13de221c49585810b1a2144308861307be10542e485db090e12942d5876304b60c1c05b82ef0d66179c3ec415b8c3e188442d871b106609f41d7849113be214420a891f08e61d0c05a80d9085a1abc35886b50dde1ba436886810d72198433e89b5055225ac07d80fd053609340ad801b03ea0204329491f8bde10a431086150c3e277c428887110b61c7441a849113e21d0c4e98503098e136448f80b70ec60c544f9805100c609d404a49f3925601ec136836a923f27c43a184150e3a203441a827d085a1abc35a86ef0da21ae433e8449053222541d082f1060e1f641e083c90ec60e54028891e93e3105405a80d9085a1abc35886ef0dd21ae4330844d01fa0e8402083c893bf187c38e88350c42216c30a887104fa124426a8467110e06540c787430ec602d44ef8307053127be38e883509de103449586110b8a16f42ed88690a5607144f6c55d0f0127ae1d384548a5b0714286852c93d31054216492585760ae4073892493a7061c0ca80e0926b00ac0664001800224be30f88e38c2a21c244fc5570ad2206a39bc16900f513b61b4836f02d2238a0a4c337066a01ea000c00112ae052427689e10d3a1cdc30f87808e6f09f41828491113e19d433e86ef0da21ae435a861f0e8620d438e81950ade2074239888710a2105439b840d125624ba443c5dd09aa140c2068886925f09f444f867d0da21ad433a86ef0d721244239873709de18442ed855d10d11cde28184c709aa2144224842b07420e041e0469d8c3e1f222c2c27d113d13b64ab873713c208cc21485ef06720b140ca836906da177c308860f09de13b426c82550d3a022c08d8119028e026c18f8585125e033414582ef000e08b239bc001126905264ab80010292177c4e9872d0dea1cdc19c82c30c22279e27884d906da279613b88e293a70b1c4f08195067224041b6826f121613bc276869c9217177c308487f868e0d2403d4677881a140a299c0eb023105264ab80010852052449a89e109de13e427d82330bde242c11985ef13c20b2433b82c90a6601c402789d28a670b241f383ff0a661044495826f00aa0da443f811a93c7187c428487f828e21fa485c4f909f60b244858277009e24041b7811b0666051c18f490b85920f9c27d83ff0a6610441378055118a00ec074807a910f24ac3084149800224d44ab823313c20654164814904ee09bc34e847309da1aa432d84290bde24ac43f84b5094a221c30f881d0ab621a2443c6130b4a0f7c30f880c90ff184c2c2890b0b551aa630f871c8d3b140c20184d900f619de01d8039023105262f7819505920db41b78333063e052431985330cb7187c41a4633809e0252299c2c906da0dbc199833b067a0c7c03d81470a6516161ea887e8a6700ec01c8110898b14cc2df852c89831054226415383ca16a42a240e1898a0f4c260404d809a221a000c9e112ae02d418284910b0a19d433b86790cfa1bbc37486e10da21a0434486610dd61ad4218842d082616e42d984150832105c2f9861f0c2a161c2c4858310e202d41b889e3106621441e685dd0d521b7c319865b0d3a00041c5881d003a119c07e80cf08b1000642885dd0e3602d41b88385076a00044e480fd02a60384308832106660a943ec81a105a9)) (q (ReplayFast.packedGroup 6 0x5843084a3f83620a7a51ec01f0056085a51dc1c300ce091c121857904610e6e288852f0a5616441cd4a2d945a14a251cc415089128de0678118946b106c21c4a338a261742011c0c5087e008c08b4a31894e10f2517c39312fd28b6017839a945709f405a84e912ad28a625385fe944f0cec2d54a25831609dc1b748c18552230407e4a23882a10b422488890d75288644b8684943f09842d54a1d816a1ff250dc15b0ce92866225865f01f5285e2868548942b11c421f4a1384ba097c3074a1184ae284a0ddc1bb0535259600d801d1421199e148896482530a4c09482e88cab26d432a8666942706a411649278516249a508c92305351a5e27f850509b21a5a507c4a109a213fa4e0c0af1381261e162814905720aec0f58986941b179407588ba94170a3414783789413175c1c8852f0b7e172c21f4a078b4e183a502c25f03d9195632a86848c9b0c9c192864c940717042944a01903a21444c7886890730a1406a883893fb13544fe495d867225724ffc50d0a5500c601889dd0c9527f623384fe93f710842e849618bc225824fcc5b30bd617b41f086ac93ef09341544839864e0a9a412c8390026002400886ee8ca320943284043808605d407f49f58b2e27c24f9c59113e320d40098009002200524f7c27f12ad11e623c842d13cf0f8424046c38b26218a24fc9d5071510be1be837f0ba10f8e1f1843087c310b41f0842e890318dc361849e8247105c091849508f212024efc479099127761ba8371085d264e2f08992937f164c2e9860288f3105c23c842c8eeb02d44e346498c9205ea365c7750012004c00886ca88330c5c20c495f871e14a237dc58b0c05194600486fa84d306d44c5867b0ce619f41348239046e018402e80d088330dbc1b483370cc9034605a827f043e087411089ab0d5a18d431d84190242034432847e58fca257a43cc1770ec500ce0048878806300cc01880fc937315d42d5499d813603ca32fc9890cbd264e1d3850d131e150c12f85ad03da15d40d1852a931b09542d5496f8c1a0984308469f8c9a1a7c1b944e981b2105433a867d1312198c44b866709d210b24b6c16502da123a4b3c7f90535026620c80d3013109a6134805b047124f6004893c92bf004c00880090dc9255e05a8298927b004400986c090f3004c00886d28df7004c37d4811936a199c19084c70c21203e10e8630870b0e14218480d8d0a195422648098a5e14ac1f7839a900b01c413c48018bb616942a1426d8b4a144c2bf42258b7e24f20f7c32d06120b14112836504da199407381ee844b09c4164836483df0a2c15b82bb0bc60b9c11281ee8fff0a4c21d809d05d11ff613e870305321fe643e86828fef115c22c85e107491f7e2eb850f0ba11e3e145834105dd1dbe149829107b10a0e2eb887885030a0414186348ea70fcc1f784408e630a2c1a082e68e1b012404a470b8b920ba2384c5d70a611c1e478807b024a0baa382c5c30b9e1102381c27d054d151e2a385c50a951bee00886e2802b1c7400a46f78e221cc2377c7210ddd1ba637a86e88dcb1c0437246e38e161ff236fc70d0dc51b7638c86de8da71bdc36e46d18e2a1b4a366c7230da11b2e37c86cc8d831bec36546918e0a1b021efc70907bd0eb6383869086f700fc1bd43ab88020eb21d4c40107510e9620083aa86e70fe41b983a487bf1c0c1ef401380260f7a004c00907bd004600883de802b203400a473190020052377c80f00291ba639880148dcb1f7c00a46e38ffe005236fc80900291b763a980148da7201400a46d190220052366c76f00291b2e3c780148d831fdc00a46918ff200521ecc3d900290dee1bd801486fb0df400a43d187a200521bcc37900290dfe1bf80148cdb1a4433646478d22191a037c6cd00dd1af636686ca8d431b3435043778dbe0dda34fc6df0d3d1a6e372895e8d171b9434d466f8dc619ba32bc6e90d15194636886508cab1b4435e44818dde120204cc6ef013116ee36e85ba86ef1b4c1bb44818d82120204cc6550131194632b809880df1944037464d8c9a01ba492c40313cd13b601d84ec91d70b1c49248c9806626e245bc00913250ff62ed898c81c30ff407048af880a25ba451c37f1191194e0188652910f17844b6475f897a26723aac5db02a51b8620e89be867f0a2c19f46d9850a259a285c2c30db1077601a81dc86ef0ddc285438b86e20e2a266c3fb099913261fd84c889970fec26540478062011a1d2c0370749037e01980de8d4b101435246d58bae1d52208c5d50ebd0e6e1bc839a80b300e402c40578072015a1ffc3ff0821103e1ff840e81e700ec07940f7807603da078c03b01e107be01e81ee8b5710142d541ed807a07b20f8c03d03e1138e20184e2884f0df4213439d86f20e722d6c4050b59139620184e489c3100c27043ad86f60eb21d4c37b07510eae1bd83aa81eb00ec07a46b584b62772353c03b116d1a5e206807a8d1b135427f46898bc20e9c2a14667882a0364225464f8c9e01ba32dc56b10b5168e08e814e8a37159c2b5886289e31a5c34643cf8dde1a22047c08f11d50f3628881ae848b03b415d415b8dde228a070c3cd0b461a9c37286d480030004335815b085217bc32d80e1079e2784122826d04ea221c33340ef8bca03bc15d42458bde10a407086e1048a13c4485892e848b17bc21489570dc2) (q (ReplayFast.packedGroup 6 0x291a57ac0a7025d2b862e984b315c12bce18c889895e3004400480130ded2bbe00481ca95db18944224aeb87320e5c574c3df0022004c1bc4ae78c4a21a236ec0110026002436e4ae58c4a2142571c5d709722b862c885fa92830a2c4a049e193c21fca4f5c46713d5167e2ea84d508361184257859f11ae2b442ff84ff0136051406448bf8baa22fa56fc92d0fd51a46009869095bb0a2c2e84adb8c5224c256cc56f0ad62072352c6a511f5217e09284e0807700ec01e82b68ecf217c25b876695af12ac3284ad58a1a07142974ad3814e123a560c1a303d922fe18d88be907b106c41e440188022b0239bc4010e6d235620088d493cb10044f24a8188022a0232cc4010cb10afe20082be84a310041284a638802298a078c40101e129862008a6095131004544489b8802226a528c40114a1261e20089868833100420c400988020022008c4010021199620086648e0f100438340138802004a0f7c40103dd05262008148811f1004047487f880221fa4acc40112b124ae200892a89db100427648eb880223aa45bc401116d229620088a4913b100444e48f1880223c203dc40100f505fe200817e8db7100436d801100120f7c21742138eb2084a568c439005a10f2543c50d0eb201345434acf811a024c10c4acd8016000c064483d88c60a0a41ac6c310dd20c61c8843a905b12ec25384b90065100641a85570abe20c441684010bb620f2565c3031119101606782b688031004202850d0a85287606c8a1c80b311cc02c4ac9883e0df2563c1a903d92b160da829e934f17944d34ac3896e0c4c3004aa7850a2a9a523c5dd148d20f630b883c95830c2c51288f104a12afe28d878082af055c07d4abd908202d439f4abb800e003c08280ca9573187c43848ab915603ea55bc41501b21132321c2550b5918b63168642956b188c4f04ab38c2e21ba558c6270fe52abe312886e955b175445f4aab8c4e21ba2b1c5450755156613e89b48aab2aac2aa88610ab2218a2aac5550ac621a2555c77d0f02153c3bf4aa98bfa0fcc2ff4aa786520a92552c33305cd275e19782ea913312dc2ff470587321c12114c32f04520b9a2c3c3050b0e06e42f389d7113217ca551c12d05d12a862bc82e68e6f00e41b7836904a6022c39b4a4389aa11a427f4a41892e02dc51dc4151399289e2bc82ee940704b424749dd8b96280a45ec5d5094e17ea23cc2c9009e04421cdc9dd08f102b62e9839a813302b404c459f883622f22ccc59907aa167a134c30304d111e61fd84788807100c520496587ba289a0e8c03503a11b5e05c89648d2f1b5c34b41238bda048a46ac2c311a9226e161889a8737001c1cd49c1800e28ea474c30114851c1e1858706916f29fc474404d809a22da02bc2c300ad0a1e13f89c081330a1c04c4a8d8bae2a3245ec5d5117929f62ef8a7c935317944d4495f8a1a257a541c9f30f4123b62f288ec93eb179454146fb8ba61bea4f9c58f13e924f62c589f28d871b0c3d048018a2620023cac79512790eee01f83ba875700fc1d543a5807e0e92549c83d00122a4a4b3c27d016a259c15445bb936a1a1c2dd4a9f8b7a17144044a9d8112016254cc2f315312a6e1c8843e95330c8c3fe4a978b1e17f254ac071009e03dc08c4a93907a004c00886cc95230f941ff4a8f8b8a16f42954a8b83ce178c50b4a7184ee29c253ac32d05160ae246ac5e303ce0e9c46a854904ee09bc54548d583ce23542e685c503ce29d2546c3911305226e1288a25029116de2c585fc8a0f141c2db889b0a5d2a2e2e68a8880af142c0f1826f00ae008410943a9807e0ea202bc07300ae142a544c14901de01ea543ca6700ae085a4e7c317139d012613b8049043509461b3836904de29420f8c007003e28f4016821b0a5e094428681f0950b14540f085449507108c076845e95030dbc1b3833b14a129de1ea8a76933b05ac4ce43ed887e10f41f6839c94ff00ec01e82bc94fb078c1a382b894f7084c010821894f315ec2e841638146058a53aca7505720864029814894ef0f7425f4a75807200f410c4a73865a0d9a116c5790459100e20284030c19290603d892b14820db2538c0530435058e0b180f2917b118445e4a6f89a218420f4c28d03d20af2536c059023129ae08a801f023129a6146837a94cf084c0458216935b02dc057873891db0a3c4d647598a1a071c0df837b0a910eee1dd83a880671d6401942b791da0ada4fdc6250c2e217a32cc15d0cb1152e2f083a70a95223e2ee89fa8dbf0f6436f837b0076177444740f187be0044009837d06f61b7c26a85dd08be115423480f094c3004c5304a65884a02742474a63802200240644a61802200241ef8295085d292652482a8857f0b2413b826f029201ec07382be917703ac2f28465117529762ed8a5c94bf157c3ec49878bc6261a52ec5a90676183a489c2c7122508560f3821494b70b1c073811894b3189c3ec4a57816e0e0a52ac50d14a7174c2944a51831605f403d4a4f8a1a263c5028688949b174c2ff45f1830e17c2352c3390bbe0da41b38a410d49289e24189b7144e1832506c3a71419258e2eb89629497187c3ec4127824e123a456c27d052d18c606c827d016a22b44ab41d183a607443184a4983ea03f2523c4d508aa115c21180f102d21842522c2a90b721132521c0af02ee26ce4d9829e9483) (ReplayFast.packedGroup 6 0x253c26a85dd0c1a098422283450bda16ac57b848101e22b8458645ed8aea15ec2fe85fb05ba12442e887b7082609f44e644818946108424782e10bfd11ee311886e82ff189c0bf862910b505fe31387630c4e2c745af8b811196082c5c286750cfa225c1e78b5f09ce02d42f7817f101620cc3ec885104fe27a420a83e10556056c16a82d70ae611ec24042ab8bd617b43fd417f896e17ec44c85df129e13541a3860d0aea05fc38e8b1482ff12dc2fd85df09aa18342ba894f068e24f438e85ab10fe05fc28689fd0a022b6444780930f020aac53d4b858eea1f625c0c62717012e0e570858b14c12e064658b1d04160d3c3a4892d096e2d7c2fd8b7b16ff1f2450e885096f717744a784d516f6057c5bec60d04c20d2a3dec27d04fe1ef25bdc94f09aa27f4442850107d20ffa5bcc93d10c52dde0af834a96eb1374308449f893e1b1a56ec7b5143a1f1a279c34105710ec613f89cc8417082c1a9c61b133d0d4625985970bf50b3e48a859114a9082e1a9835116ea105458e88cb016a0c841a780f912ea189c3e485df0c22183c2638a19019e24b40ab87d90eea09fc33a867d1392262444b80411472231c1d083b1070213cc40e415789b2177c53784450852055c4a08b07075621a4167820b03c616ac1ea857b0afa15d43c78ac30c7204c456e80050ba60e7c43184f30aa62072279c3c509e60f1a5bacb190642253c4964b738afa096c2d54a2d87be28b25acc7810aba2afc56c88690a1e16943444a2d802210ba3b2c765096a217236dc2e70c22183c55485ff09b615f400986da9187059c24584e085830fec461415785160b04167894082ab05540ab4975816a2d8c464c0d91155230e1fc8a39104d0e1e24588c2854f1ad430742898afa2842140c0b3070d087e144821f12d1099e4c5878684cb28b429541db8c6a0a040d9897483b30a9415381db03b22322041c08304ce09943294ae995a210e41c68ae8968b2d645a249b3815e26ca5a2cb450d5b0a4c1bd45898b12160c3564b71815e1ff2589c39112062c4c504402f805e0de25a4c0c500290b062f181e7058118e60548b48885f0024009842e81bf19c431c80de96bb0a142f48b5d154d0e1e1c3843096df02dc180888c9663178c5984b118bae2c42592c5e3164929fe2ef8a7e96db0f9c1f48600962b12dc58a4b398bba2ce2133c2ff04cd2cc61618b309647000c5914b118bc62c42011c41b004507c60e381f094ff0b1c53f4b358bc62cd2452c5df114929ee2e48a7a8cef064c33b469f8a1a2d0201bc0370d3d28be2388a2e941b118c506404d8b92013256ec5df15b911e60c8847896a3174c5a840ed8bca03b2587c4af161d28c62e98a30965b17745964b078bbe2c1a4a0c5df128122ce2ed88b28a9b176c2a648358a2e20d2563c257158d2dae28689188d27174c3494b6982ee02c407d4b67819e13023fdc5b30ff526462f2899096cb12945014b6384fa255a5b0c5910f291a4600880090d212d7e25b894296bb0b545adc1a103b92d56027811a8cef11cc33b49e7813a0bba4d7c5e3135d03b621180ed08b11a4e25e86928cbf130432f80fc8ff7279c4de44f189e21ada397c5970fc91a4e2c8860284cf099c0da869306a91a2e2cb860286eb1a2c1c5437186ea0dc43fd89a30e5d2c4e06288a29463143c58949db8a1e162c4ed49238baa1074518419f833e07721c4c055022506ee05c8389124602e40dd42ed85ce2d541764b598a2a2d5e1488b4496ab059409848938526224a587c4a7161d2d4e05b888c940b15242a181a314092d462c98b28969f06e414f4b4d919e03141bd491383ce178c3ac8912969701541c883c692e309fc4b84b49891a109a5a3c2f10bfd2d162ea85d09537175c54d482d905a1d6a5a1c5cf14d226a25a0c5d30a5d2c060f18210943700ec58082b692e3286c4b84b2789562bc2261c87d1112130a01cc039164d2cfe24b80b713d1297e52f87d48d431a84338469f87f21a7a0f4c5e303d1190e2a485470a26190a59ec0bd01821bba454c8a9053d0086010802f0789229626a80eb08d2115c01f860d129e0984452887e8f7f189c3df4b3b8556223a59cc90116672ccc3084b0383721e6a011c0eb08ca22ec011837a809b170c2e681e7009a2c0a59bc02d0a5d244631287428dd3002400986e88733175c1cc472d92221cb2473c2c5165e07ac4734b25858e079c5928a1714d20af24bfc2c703ce0ada1ccc39912fd2cd60f382be9667137c03d4b3183ce0afc10c4b2f8322060403d4b2d89b6183248cc5d3038a2462374c0110dd12cae08a811b01d2013c03d46d18012004400986d096530c442fe40f1801203c2452c8a50ced29fe53f887f11d51f7e3ef8aea964f014403d4b2580960b1c0f382b7057a29ec51e808f02212c8e0258a6b022e023c01582109573136c3084873957221ca57bc46715ed2c863138868963f278458ec6231555278e4f1885296371f9c31388449633189c4284b1790a2189c3f44b15863605fc2cd83e90a0115362d285130a99226e18c889a9627162c2984a7b8b9a079c2a48a7b14d12c46286875116061742587c4b915e12c365828b0b90c62c262b2881c960f0d0414582c0960b15a42af88189607079c5348a169603078c03d4aff86260ba2534c28f14d12bf630f886295f7187c4224af9895a11b449d4af7874e)))) (q (q (ReplayFast.packedGroup 6 0x162c2c88878847f0bfc5a741cd895e175423689151276102421c8a350ee9022625785d508da22042ff83450112030c45381cd063a08fc43c89151276102408583ca847f162c1658183032604c411f895912961c02165c5750aee290c28284ff081a0e1c11f860912b21c7401e87150ac6153c2a68718847f15d430785c9144d0736257846d0baa22042ff819515f221e42c58575039a0d5c16488b30aa907362368195095e1a3427f84d90baa229c47d80f70a0a103422e811912560efc265860e811312bc2ea85ff08da022449c857b039a08fc43c843706760d6c5668696847f24e42cf84af0baa17fc236891512761024265843906c6065c20f80c90006007c20183c314ba0eaa0e6c5d5095e17fc04489390af611b41b0835715f210dc43c4089839a02243f88701095e1754165855f0fda0e442bd82f30a4502260e6846d11020d1425785d50bfe0b2c2ef823f111602220e6c881039a2a0c3138342868b12bc2ea83510b1e21e21a1c3850f19073623684af0baa0d0c3f881cd0abe1fb45708391146221e21a1c2330b3e12bc2ea85ff110211b44558343063a051427f8af909b221e42c58345086f22cc43b43458aea15dc304834b1426158c2a688768687220425785d508da2d7c1a185c90b8e132c568838d019221e4005809d144e18244568958868717545af84af0bfe22042368089068a0d0c16e84370872107c0648003003e1a5c03d84f7115b103427e44f788da13dc1e54437871a10dc43c85770ba1022644084af0baa11b4308860f09b215d443c8915127610240cc8089079522ae2ef823f063a222c4a0899d0c2108fe2ef846d028a141457c840d10f215d411f860e913312bc236841d0506175456883dd07a622042ff859b062222fc18b89a109a2283c3708a650192060c097488f81b22a6243cc3df00260024008837906fa10e20fac5d5124610f42e38a2c833f07d40cf445188a20ea2397c89113ee0caa1c2c58f0e5d02ce059838490eb0b9c5b9860e8ff7143436a82830ea206fc564477589fa058407844f38bbe13ca37dc5c3128d17b62f68a1f14dd1a5618685fc837309fc0dc82f5052d191e1878a510446275a2f6c4d10c19148e49985d30a4622043f8858b0b22164c3f2831d0822050c37084d10c2e1fd22bdc391095e11b444082830876162c2c8841d14c5069613688b3034a096616f8259045507363f881cd0ad61db20e6c1cd037e15ea0e6c02b0dca02844f085ed039a191c347c7e10cd315a43f846478fe218943f584af08da0a0a2f6c1c50af725343f6453d8b2a163400845238bfe17f455484a70b161f9228fc3d307ba166a265c5c70b7a12bc21c44498896112406e80368953176c5024481883a12a4247447d8a46174223dc41f083a04ca193c1a3034e0ae20acc32702b21c0a191c285064626d2153c5df054e1e3a22fc311165217fc25389f2885f0a4c4f34421871e28b2122c28f04890ee6039827313810ede26d86e086e322ac4464355815e22321a9c3f30b390bce2ef831305160d0434986fb154604a421742c1837222b2155c1a705290856448868e84171134227847d099506ee464888c8033186c00c899e824f137409340198c4e06ec00c87b705e61f620ddc627003206ec3db83010ec506ee58e80190c52189c10582150b82216c56181bb13e50856178889910b5082e3db82ff0f4106ee2688b6482af235c1dc845e803300641a940f18912139200cc92d11960064078820b016a085458e85d302fe17bc20a8629085203e40ab8341161a0ebc11f807d14b21dd413f81ba847f252c43f4157847e0064078820b119602d410a8b1d0ba616f42e186110c1e131c313886902ae1f643ba8675131228e41d08981157d055e2638415069e03e40ab80cf02c6286457f8878847f006458e85d30aa205fa0ddc6750cfa06ec4c4889705820dc446385190ace147c4b889f90556191c02388e8842b03c458c420b81e2082c465862716fd03c64968019163a174c26a8b0d01e221da0bfc62710c503c62e085bd13d503b656e884e8033006449640838922269200cc62701e2177c0bf80b108f603b442880190106085424884a313e21694400860d0742131c511421581e2177c23d801901060ab41a087d902fe188c05881770bfe17ec1aa890f048208fc3db827f1392010410a8abe86ab05fc09a888a855b29bc45989f0810703c423d801901da214420a871d0bbe05fc0588177026a0d3c5548ae109660d442fd83e9157e079c04180cf1432131c308850110fe0ab404780890431020e0f38b07063900660768851106605fc0588177041621a41db84210bf6124425189e913e21adc2ad88770aba1a5432086690a1e1e041aa8b6901fe04ec48c80d700321e8404187b68843177c21086110c1a0d1c4dc442189a221d45bc43b795c221da076c5df02fe04d426a894f0c1a0d241a080ed0b4a0edc4f884a30842123c097828f13ea14f444743b7929e2aa41a8888a81db253c1a385df09aa183438e88690b5615d42bd855b103a21dc5ac84670a56260c4ed80ed037e0de2078c627041603c45bf87b681e305fc058834f01f2177426a847b129e183413080f116ee0d2c0b483b70b4a120425984a313e112065bd85fa876f253c26a85dd0c1a098407c88690b56156c2ba881d08ce291c28188d7076e277443b40f18f92) (ReplayFast.packedGroup 6 0x150401b41e183c200da1d3c3a7006d150e2d480368a7f169401b45158a2a00da0f3c1e7006d144e2ed80368a1b178401b43df8bc600da1e4c5350b550eae2a38036874b151401b43858a9200da1b0c543006d082e29a887680ef14fc01b40758a2600da01fc50d006d00f629a83aa807714d41d2400d8666191a001c0030415002e13e83010d61000e006800b000600ec01f803d0e3a185c366854d0aae00da01dc00d0006002c01d83c9094612cc1ef403b86c21c74350871d0c4e1c043128711070a01d400585ff0bf60bc4186812f00ee0c841ab835b00760f7c2a783e90c12140201dc6fd0006002c00683850da600ec26886df0dc2073443d86f48a9f1c7431387010bfe17ec186803b0c4a1c44150854e80ef1c7431387010c4a1c4401d85ff0bf60c3415080770bb629bc2a7cb830d1901de38e8077006e16ac2a786130e2a134457083de870b0034001800b07920e1400184b70e42188c006800b09621b8c00086fc870b082c38e83850bfe1a862e9868d8abe1c521c2c20b001a000c0058319070917b61b5836904e20b322d8c2f716a50fae1f583fe8b5f237449c838688af177446d41dd86e61a840ee403b8e3a185c006800300161b3437f86270e020ce401d82c30ad61be21e4c8f90ded0e164a586e486c31c8c30b871c84171aa439040d1813a0a6a01bc965006e1ed410580d1108602dc3b08b210fde2b9c42c84b70ba624da01bc861070a21844b287b50416034442180b70ec202ac5738859006e2c843f78195063212dc3af814d02a224dc2de83c908e60d821e4cae710b200dc59087ef032a1c6428284ff010e122c0b3807b0dba139419d8a068417082c43b4385806e2b9c42c846916421fbc434861710da0e141b0c5651035082e5738859006e2c843f7819506c2213c23483c9108616bc43585d3128e21a430b886d08ae1a344a783570415115e01b8ae710b211a459087ef032a1ed438c886d09aa115c4a785030f8e0c8449587fd011a28da2d7cae710b200dc59087ef032a1ed430a8001148621b21b0c36110860f264b2803715ce21642378b210fde0654257888109fe16442c588690dba185c268886c86c311141d5842906c2206c2d78ae710b200dc2398b210fde06541648055118a0f1c1e4811b013621a4016840d0c3e0334276831910d50d862b4886881db0b2418684f706d209dc47840898c1e184404486b505ce0bac14983868113003c148838705d1020e25785fe806f21a401b861f10d500de43480370112210a01bc965006e1d0400c87ef0f6a020c43b85d3128e25ca041cae710b21d0400c87ef006e1ed425b8761050e1f5c186887715ce21642e9820a806f2b9c42c87410f6a02d433e889710ee174c57080370922128c10584310dba17e41c08982806f1d0433e8663010600643f787b510d215ac3bf82c30f8e02d4573885910ee174c30b8af30ec2203c4368947113e15a433a8989105e1c5c46585ff0fae0d844fe884f01da18c44ba80d9064a020401b4083810616be3bf856b10d10346434861f011221aa041c965010621a4044cae710b2185c044889e8107210c43b874100321fbc3da80b515ce21642f681b1038a1e7c434861f10d6174c4a3898b15e616bc2d8867d0cf62b843b088970ce608dc11c805b00ba018406886dd0a1e162c2fd80830a51034600c87ef15ce21643da882f100e1c5c23b84a301a225c22f6c869113e21a430f886b10ee185c43685d3128e1d0400c87ef0f6a02d457388590e3229c4495894f109e10542f68491041624944e6830d12861ef22f6cae710b21d0400c87ef0ba621a430b8af30ec221b457087b5016a232c2fd87d70b160a1c36e867d0bda225c2e288c707022d024b9c9ef12e3232c3eb496590d6187c434494795ce2164178820b168d250e2ef897283df2cbc0f7493b866613ea499c317152d24662388b4a91d30154164821a91970c34526453388d614ca464c3ef0b3922d613f82f9052d22b616484f6915717744958b32914b0c642f848998836119421e42db84fe0b6a022c0451365217e2ea88b4833701cc03c819a841712cc25185b70db902660908098806f193c01b86c90415203e06a817301f519de199894e870b13542ee8719032a19dc5218503125625941f383850db91dd60fd80fc8d2f171430846478bba183a2cfc36f06d20cdc4f2457b893a27a222bc0eb08d2135422b88a507490c3e18785638c8e053a2aac4c7006e113a1d1c055042d0e7e02a8465058e179407588bb11fe2d3408b4105821a041422d429b891626c20aac02907e20e7a037c0d9016a09f435786b71122262433f86410ab20aa4260829b01fa03ec0aa824d1492006c040865300de0e8c338819e8a4709fc2f4815a8093071c02444f786de0d9c0c888f089df17a416b8969023e048440744cb94d629b222ec3130666250c2e185bd11ba2a8c42f86108787227434b43bf877e0c1c3a443bf8c3e278c0dd8742871b29e430743858c22281c277869686c716f44e143518f7a0a5a0facb1316961d440df837a839b03645b840898112073423684af044a175421e85c7083e10ec1c88393071a173c0fa88810aea0d1628d8877100215141bd81e10efa157c55f41cd88da12bc044843b10e20e441a14089895e11b42ea8899011221c444081cd10f2162c1a1c55f10cd0bce0d185448597)) (q (ReplayFast.packedGroup 6 0x234c18a83da8cf30e841d38ab710a118ce13b86328ccb00343324677883614342e8466785220a4c00a466590e2016430c80838baa020c42d46598c2a21ba2cfc4b9094e27c202cc92f10dd00363ec80590019000e001859e8beb000c44d40ed800603b22ccc0031159158e00188aa806f000c01b43c380060f0a017c003005d07d600181f489ef000c27b44f580062c4a279c0030e45122e0018b2e88bb000c595445780061c5a217c0030d4910660018b388807000c37e440180061be21fbc00308010fce00186de87df000c4f243db80062a021ecc0030cb10afe00182be84a3000c12843d180062a221dfc00308050dfe0018a5086fb000c505437980061a3219fc00308310c3e001876e85cb000c33242e380060de2156c00306fd0a9e00183d884b7000c47a423b80060f6a111c00306f907be00183d082c7000c383414980061fda09ec0030291023e001808e825b000c43f410580062562079c0031255031e00188ea8153000c478407b8006228a03bc00300f5003603387f1066613ec0068aa505d6170c2e485cf05220a4c3088015070e122c063875313e100363f88333001a184c30887fb0a25003600187f1066601dc03380a909f6122c0b389f107e60fbc00687ff08760e1c09e80c301e5003600187f1066601dc03380a902ce003423784f501e70da4096836a801b1fc419980670152122c172885b1186177420d800d0fde03cc04486b5155a16942eb859881e727cc2d740a9866613ec38582e90c1e03cc2e182910bfe1ad443780a90cf103ce1f989b713e1019e03387b6815308ec11181ee80cf000c42287f1066601dc0548763025203cc4378001020a199c00a8067061e04943328679031e1ae2082c00310de0ccc310885b031e13ec1b4836b0b3a0fdc1f4814f02a214142808167021a04b2079c003066604a427d80f3054e232c2ff816310c6166c2e185bd0b8200341fb8aa50fde1ad42b2825b000e207452883a706d2054408280ca854f0fcc25589f082c7000c19984fb119611742cd818f07ee2db41b4836b02a21414280810d09b204b64f282cc81e7000c33389f3002a04b425580670ac502a63f8833300ee1f2409a80a9060e0c0c43787a10d8603cc42885670f02234c4e7881b0922125c2ff885b0df607ba054c0b7026a09f41998b530cfa225c054886f01e621444f48b3f0922216c46585ff041616f41568597011103ce19985dd08ae022426d89f280b31f643f8833300ee1f24178830d06161edc437876304fa016442280a9811602a442840598fe21f64186886f00b202a633b867880b31fc43ec87b7066601dc3e48059061a21bc185876306120bc430288330e36214405486210e86183c42d8575032a11bc1a9859d07d2141202cc7f10fb20c3443787b7066601dc3e4827d06161d8c17885130bba2144045884500b2028e2ad881c811702dc24e8a3a80b31fc438d88330c0a1f6419980770f920bc4186830b0f6e21bc3b185dd10a202a43a1862110b606542e385c9061216642378a0f05060d4c51387f10fb20ccc03b85750c261f6417187f106160ccc0b38387000a10bc05180f30c1e000c3ec87f106161d8c186886f0f6e0bc43e483330c0a20cc38d85dd10a213840548743032a0db4088811513ca022c02c40f38fe21f64186886f0f6e1f24185876305e20ccc30288330e36003438a885101521d0c16489ec815309f407c80af039a036444683bf0cea05d40b9872e80ef1fc41458163015201dc51340a9861a21bc18485df00ee1e3c5088a75160e0b1430882a70c4205ac007885b0cee03ca03bc30b0bbe01dc1c3861080ef0c2c3b18309061a166443787b70f42177c14585810152028c583894105861e043078a13036a1f5c03b85d10bae1acc42241638fe225e40b18233067e21bc4a1848b15050cfe3f8873102c608ec19f867903df000c44e86b882c707bc4bc873105162a845088b0702c619dc42d84f30b5f188443744f3800625e4398828b1542284458380a303de058c2ef8a7508ae1fbc36d860f011216bc26d86b10bea1ad452889f11576266a0f7c00305160b142798aa10e62284412b81ee89df0bec277481b90661c6c16487430f6e02c403789e8900f2d0c07582c514d520061818ac48d67127405b83070b720a7433e863d112e1bac4de85f28b7316d42dc86b28a6b14d44c647fb8a6a2dca01bc7fb006d12a6254803682a7054c01b42f385e600da3f7c53510e906960d280368faf14d44dc42cf859e00da156c2ad006d1f1e5a280368f6b2a1401b479f935e00da3bfca8b006d1d865b580368d3f1a7c01b46438c8600da3afc913006d1d6650280368eab283401b41e983d200da3a0ca33006d1c8e59a80368e4322e401b404d809a00da38eca7b006d1c664bf80368e2f239c01b4715916600da388c91b006d15362a680368e032c4401b46ff95aa00da37ecb31006d1be6592803687af0f5c01b4213842600da37aca87006d1b7e46a80368dbb258401b454b8a9600da36aca17006d1b4e3ac80368d63297401b46898d1200da354ca55006d1a8652780368d1b261c01b45e392be00da2f0c9ff006d09b613680368bb7200401b45ab932600da2d4c755006d14b629680368b4b274401b454f8daa00da2a4c887006d151e4c7803687fb0ff401b4545921200da0f5c1eb006d07960f280368a83) (q (ReplayFast.packedGroup 6 0x38c3af41a58b1617f40d285e0866305f4198836a8ce312cc2fd4505827a065c001447f850a17a428282d70ce211fc35e84c88fa7063c25b85008fa3119c27e47cf830a065c03b47c386161ec60c7836a8f57177425b86108f3715ac438443580e210d23c9c0eb058a065408c880700a204f44d3478f899e11523bdc41d09420a0a176c13105da01e411644e984fe0a6433a8891107213a44da89750c620c94324c0810c910eb62e98a530a560e040d888a908610bee1d682fa80df0eb403744ef875a13ba2c4c3ad0b111dce1d6888283b30eb40ec41d1875a0742195c3ad06551dc61d689f88c9b0eb43264649875a1922134c3ad04d1192e1d6864a80630eb4018462f875a18ba31bc3ad0c6d1a6e1d6869a8c770eb431d464f875a193a3a7c3ad1355194e1d68652853f0a5c14f827f0e9d1dbe002800f03951d763bf81e711da0ea23adc5690ee11d3e3e880b70e9d1d5e3ad89570e491d4e03c88048e7b04d406447358c2e1eda398c6170e851cbe0098aee8e2f0da41b7833705c9122624485d0891b12342e84711830a01da387c46700aa065408c836d01d20fba383c40d032e01a237dc46708a91bde1d3846707811b6e0ca8114875b20cc1d686da8d1b00fc4b1463389fe024427e45f589661802271c923087a138c23643ad875a1eaa2f1c46d0bfd0cd6239819509f10bee17d83348a0b0ca45ae408b860e022a281c2c90d19096e238825a88670fec21944e7859217d217fc1910c65000e161800285830bfc160447589ce11d225fc4e7097d103e273840e89c7139c27144e189ce1382034c50300d11406280806889ff13fc03444fd89fa01a227cc50500d1064e0c98068832f065c0344183830601a20c2c18500d1133e2678068894b129403444a3894601a2250c4a100d106560ca806888c31184034446988d201a2233c46700d111ce239806889b313e4034440b881601a2206c40d00d1135e26b806889ab136403444d389a601a2268c4d100d112de26a8068895b12b403444b5896a01a2259c4b300d110262048068896312c40344189831201a20c6c18d00d112be25b806888df11bc034446d895e01a20c7c18f00d10fee236806882c701e40388162875b0eb43b9856b10650fe62c589628787174c2c885e2875b1bec38b87610f261c44409870700d21bdc1fc870f0e0e01a4419861710761ac41fe8ae10786128c009801100120eb21fcc71110260fec1fc847308ce11b439a88271046006405a8a3914461f8c35f84910cfe232c4f787ce8e4714341d383848e2f1c5c415470f8e1e1f8a38bc55f10651c462b488328e1f189c41947078c4a20ca37dc55710651bde18282f5060620dc3e787570ba62d7a36dc61f106d01ee1c8847100f51aae007800701911a96289861084e709cc13580768d1b122c0f186ab11dd01a64aa80688cb70f7c53a45f583222d52201c055080513d62ee8ab884b70e442eb805509ea24640df81c7007a096c20d80bf087d1516042821a899700fc2e8443581ce132a034c0690f610a76231854480d32174034829d086a129c2ea85fb0cb617d2323c0f316ea01da2fac77b07a6216c1ee859b083a17542ab8569007e205c3a88903072206fc20886f7013e174428989fa886b24b4034885d086a1dec2ae85f500ea216c32388570b16258c2b688168c8f159c3bd45f5886a1dec57885f50ace215a2fac5d5072e164438844358fd6216c4fd85d50aae157c42b82cf07fa2bc2219c5d5161e2ba219ac21f09dd031e16485cf0b8e10cc21a83350236013c09e80c6866b171c2e7848b03220cd406341f588e207d226fc48b02310f6628a83df051a174214ec06910ba24b414e8b0f123a1faa1cfc5d50bfd0a763f585d512650a061cf803b117501a656f80690cb61dea127c49b0501066e05482e880d30a7441f885d10b6093c3e1827d13f601a4190833303362d8c50e86751096224415281cf0ad2155c2af88170a8e215a0cdc7d30d1a17d2034c27d016a1c3c41483d9111a0bc4034884b00de27a424885ff0ba617d2034c0b504fa0f6444682f111fa06c407c85dd0c8e184426f84db07de1bec1b585a703362bc436d80691606215a1ecc3d9109617742ab855f0c221c5442b84db0ba61a9237dc2f106d60dfc3ae83030f3623642fac55f10ad0f6606c86751122262440882a9098214ec289424f90b60a7441f885d049e27ec19c85f504de0f622fac2c3016a0d9c1b682f102e2255c33e866301f6033c2ab84f783ce0ada1ecc5f50586216c1f7833713f6250c0b582b709ee079a127c2c304f609fc3e9830d065a0b9c4bc800314e6093c1ec429d90ba1cf432d829d0ef513de47d891707921f5c2e18a770bf50a7614e83ef10b61bec19e85570abe144c38a88570c22174c26e86a4853b216c164883f114a16643ae87d309ee09fc14e87c316a619d444886fb0dfa0db424585570d611bf61648321054a073c079804f04311bee4fd885a853b16643e9827f059222943ae84f7107e02dc42d829d06da0ce44fd429d8592122c47781e3019e03ac0838211109606c420a829d0cea262422584c7128627ea2ccc30d0b311be609e836c89ef0bc417b84f70fa51b7e2e9858b0bf516de2e985b68db7174c3498b270bfd1b0e07986108d73039c15b46b3858e1e7a352c2cf15e11a3617882f511a21e6a1edc34f0f42) (ReplayFast.packedGroup 6 0x6540e3c62503731864438419d858e08442818113809e1be2046c43b07ca2a441ce8071011a175c08d8113114e226416280f681070c34041419980ea15d41d2418d8326060c03b4177883e088a0aec1bf038e0052082c86316f2243201ec2330639002e3148b1d007a04140a288450032002c3a18473161905162ea85e28017041401e861b10e22c74311862900321d0c0a287a100161f24403818d15060924300414580321d0c0a28763016e041401e88630c3621c458e8629046608fc33e8897161a082c55f815d092209244f485db074e21420aec5130bfe18042df85a902ba13f427c84d5032601da0aecb6d081a166c03b857509aa18320a2c105007a186c4388b1d0c522ab425788450bfe00642df8743031213fc27c84d504162afc58685a9025b103403b4105807a218c30d8871163a18a409680ab042a041418d84af06261e843ec81b90cea26240a2884500321d0c0c484ff098e12dc428896b019e2afc1c48b0c828b218c2ea89230876089421e89150b8e107c2a889f1161a14fc1c98344820b085409680ab007a186c4388b1d0c520d3c3b180b7015e21143a185d508da248c35e843b087a27cc48a85c7063a27c42ba860f020a064c0ee84f8825b00f43148b0d033a00f40bb8b1d10c60b045868abf0c52092430d8871069e04b426384d5096e134442889f102ba21142ea86bd122a0fa41e5843b09f20154029814503310b064e3823f0fb20c443d0415d8cea19f44c4889714720e0c46383a1103a0e0420483c0825b18a458e81770492186c438834f0c6613fc27e815d13e20fa42fd85bd0c1a1844096810504c22dda0aec629163a05dc12484ff0c6600f430d8871069e0f4c0ae884500321d0c0c482c10b360c742fd81050b7a1842160cb1d0c4618a430d880682bb0f4c45e89230dc2166c532814502ba0c4409742498966128c4f84177807a186c43881770466002c3e4818d8bbe082c55f80750a7e079c1d24177807a218c30d88710f4208fc33a889102ee10dc190888b0f9209f415281cf041601d4289853f074905de0bb803d10c61e8411f867513122244178861b10e22c7418987d9042a063421b4215807a18a4586819d88e60fec407418d84fe18a458e84af07aa00f430d8871042a21440c684ff09f2131c26a819d03bb1034586419d864209fc0f9812d07fe01dc3e483af0492223c3fe82a50e86033c02a8113127e02f40608845002a28e40ce853b03b90636190818d031204b43a189b50f9108562ee84b709fe18cc306815f0b4e01da0bbcabf007b2c7431485d3007a24f42fd85fd092212cc23684af05e227c442287630a1e04fe05b83ac807b2c742e9861b10e2188c314834f09a2128c48785ff0bf600f418e813f00e606342108501110a10342ef881d0c1a1f5c01f856f0f021dfc0f383a916762b3a09fc4a309a20f4c09f884500321d0c0c4850109fe11cc1ff413f894613442408143027e10442808391152100f658e85d30c3618a425185ff05e221c426883d306261d8c01e8845083a1b8417086110f5610842ef885100e61f2410a8743015e05dc0dd421588de1fac1ff84fc807b2c742e9861b0c52128c43885fb09a200643a18215020a0d5430887ab0bbe00f43e482c10aba156c2928781103a015423983c6842b00643a18b1d0ba6186c31484a30bfe0c4c3b1887109a201cc319847308d220741d4842106420d0417087c9091e09f45b785cb0b8e156c33a82150709108630d88710c5213441ee83550792184a160cb1d0ba6186c31484a30bfe21c426880190e8609f4189876316de02dc33a867d1122225c1608321020a0b841528633091e073c23985cb0b8e114440e83018ab60e12160c7ab0d2e21444bd852e824f174c49e85e10a561314547855b0b9a143c210881c8017002c3d082a10c3618a458e887106021d0c352884516de1d8c18d84af0bfe18042e082c109a2049c50188130b7a183430882610fad204e30d8871069e144c5be83548d4b11bc2ea845f08da1f642fd89c7058202ac32e430180320c0442288bf0ec50d5630d86a510e10c061808354901f1d0c00c88448b4314540f0872287af073c2d085390a1a1c82191c72307ae073c06789c480170c8c428867511221e8430d86290c462c7443885dd096e1eac190870311e6033c0e7880f08da211400c874308d21164209800a901f243c2a4c20b161a119c2a443238cea22443d086290c36188c58e88710646211420a80190e86002c4878b0d08e6002c00c874310e21e844038a83101e13fc26a881280171244257800b0e91204e438890f0bf613e41058abf161a16fc2de840d02a601da407c0190e8621c40c4819303061d2403b800b0922243c2fd820b157e16fc2de8152900f21c425184d1121e13fc319820b0306144c4b7807686471e8445f85d508da117c2fd87d915060c8c26886e10e8611bc3ff84ff030604ba402c0bf1691096e12d820a85832de41608a828fff11bc23688a68d0311cc34047f784de122a3f5c47105050bb6008801305d900960a68025029d1f8e0e389968cb70154238811a8a0b06541b641858586000c282818507de0d9a324c0fb0c9203f2195c2c303ce196a151c2a3049a02bc446867d0cc6203c07e837101020caa042c087010a0f120cdc3ef04ee04940cd475f818202f436646bd8baa11b42fd44018802))))) (q (q (q (ReplayFast.packedGroup 6 0xc9e2b487a0863b0fec3bd42f38476128c526403787f600da122c5d304890b0628882910ba10ad601f859d0a61023604684f8855f0ccc1b581290f5603d61f780f509aa256a0d4c49907c50086157802105860df2010c7a1056a0abc21788e500421e442b2833706f21e7418f85ef0ba6156c2b4883503510086472802084cf00e42994021855e0bcc01082d90f561e92010c2d904ce0e243cc82c1055e1aec20a833f0f4a177c4a18327098e13542258a39019e0e844ae82b7051e284c3608077081a0082133c3830e4e0cfc0d8831d10fa0b04178826687130bcc1574383855e000c1bec7690ad61e8219fc2af067e0bce19c82f2867f0b043c3831d06f21d2c05b833e86f30abc18c832c86ab1354280433f8f0e0c7417883370f1609fc14c867d112e19d44c4831f05b21e9447282af1286131c16087ab09a21e644f488c712d612441c080cf12ba17342e18b410bf61e742af8a82866f0abc186832d8cd61e8a18ec2af085e0bce3d282d98c2e1e820d1c1e703450b063d082b50f2e0b0415787a105b21e8c4a188fb0c4a1af4268823b0aea166a16cc5ef0c3e1e8a160c2c10f2d0b4e2ea830d15510b1e1f781de85831e8430f87a315c6157c3ce42bb88c228d215ac6170f490ace2af87a0855f1e34140c6270f4109b6288890284d7174c2654245863217f42ff84ab0477162c5b041a98bfa17ec0d484a309661e52112c4a7130906a62fc83dd0a261c5429f826d0c1a05b412c81ad001e16940d4854d08a6031c2368426842b11bc36d41e3831211bc25884fe82a7017402d828502a5077e0ef871106d9077e0cb836c83bb0db41b3818f063d06f64ae816b1285068e1618337027a0fbc4ec419d80ea15fa0afc48d091d044e59f80b71241041e2c8858b00210286251850081230e845b3408f85a616d416c402f811e024401785e501d60b1c23480a1168626440f181e701ce22dc03b82bf02da00ec48f40e7809e064c08c40a1805e11a404885e501d60b1c5358b2303260abc45b4091805e179407582c7134e173c04784691686116453584d70326286a047c629005e039c001802f058e179407588ff011e1b94048804b0232041c591815f03c601dc0508192820f03ac16389a70e32173c01d89a881230b1c025853308d6000c2f280eb020e269c15b85cf03c611640b08090820f000c1638b2302be078c048c0770fe218940c9408f805e000c2f280eb058e0a3c4768423048a079c08380550a6611ac45b808f0122241410d83cb0a4e11f2083c02f058e23b40f38423007626a4073c4690143000c498402f8f5e000c3f486270015009e1358b00800700bc001820f058e067408381128007000c16381dd07de0862001c02f058e078c100848b00060acc1b6400383c6122c001802f037a039c15a82af065a0ce401582c70402077c01384290346237c050875f0c2a0892050c02f126a028418f85d30ba2071c290850f0bf612cc25180108347078c24582c7067e0b02073c02f03c6122c10a4027858e068c01380e7063a1b8a10ac201058e0db2073c50b005e0b1c07340278346142c01782c7004e039e01581bd01ce0d520d1c02f058e068c49483ef03bb0cdc35c402783ba11bc15d802704760a0429a801511f60852140c1dd08de142c24582c711ee0aec0138281054e186417986cc83bb142c24582c703ba296c1aac3ef00ee08641598900868b185c43141dd858e077218ec28f01c625740c8884885e70ce4163890b06da13840ca42e18c321eea15ec19508de046a15dc0e3017e06f2102c6190d79077647784de837b0b1c477848b0221067601782c7040a013c09e82b68323185c4224153843e13ba017c2c7037a0af40ee82bf033a000c013802f0322044408c846f02a60d6410d41538576054c170823f05c2154c30b882085c320742a9886282a716f42e28152833b06740de82c7009e082437c42bf80aa11cc08c42bd833a078c15e419d837a000c163819d07de0d6435c42bd81ce0acc4808076844b0c6459e42158c3a1b320eec191038d06f63fb8502832300bc53f83391201054e59b8a9e818f120c270402f858e00bc06382110a060abc1b640c7805e170c2e68027058e0fbc0c080e7022202e4297820a817300b41be402f8b9200bc10482be805f013c09e82c70a060db2013c1e709e6067427982c7004e013c38e8378804f054c0c8807300fa10040d881e707be0b1c0ee86b313220af4190833901c6009c0de851505e616b41ee8575005e02e419582c700060c7c061811b038e11ba05cc3df0baa1d0406385fa805f13cc1958403084e0f642ec831d103a1f6443187b710a221143d0827f05ea229417087630172248452b402783ce0b1c0ee89910d660ce41ef82bd01c60c840a9819100e601f420084f30656100c0178215002e00ac01381c30e1a046c11285ad07aa0f74207899908de13640a582e1063b08fc30b856110410b8638d880b103a1f6443187b710a221c442287a10ec609fc52b84f105f508960c882c7023610040f383df08060e942df8075044a166c20784d90bf60b0602c82b18c2e21ca11fc61710cd08962e585bf07ce102c2208474842b08ec15685ad07490776146828f0b9a054c0c8807303ce0f7c16383a503ba0ce415885ad022200ac11d41dd9202054e1ef8379027a173438c80e700ee054c27982c706da) (ReplayFast.packedGroup 6 0x25c31081e2812f0a5c0d981b70532179c16a82d7044208d404b85f30176076c24984990e9d078e02a804b00061f24190832910e214140f183ee841f015400587f100061f2402587030db20c8443886210a0a0fbc10781e389aa078c34b88088713002c3f8818709d90bb628b82ed0236015458642ed830e0b4e16587f0853f0b2403c818108b9090e232841b146a229c56882e281db03b42cc41198486008204dc1190136046a03dc5d70b9628bc03d42838b1a16544f8426d8b6e092211cc30d05d2170c34a42378c4a218a021c0b1008610b41f084950061074e48881d2844b184430783c90fae0f541ee838d0bf612fc20d84e083f704f41b341d383a61ca20fbca7d0805074e0e987430ba607da0fcc1a307cd075e20584f883a7074c2fd87430abe1cfc0e9872d0e621d1c3a185910b161ba426885570ad21ac428987330f9e0e2432341d38e86074c0eb858b03ef157c39f41d7895e1c9439681d312660084181846d135a1ce424887430d2a1cac13f82990cfa225c4f4873b03ae15a439941d78706241a0eac5d50449074e25184b30dd107461fd8282838b26fc01041c18836107c0bb83a90da609b2047c32511220f3c479824b011d056619281d711e5054e18685d50bfa175419982d3011213ec2ff85c90e16129c17640db838a23a2034c51304d5017e2ba857d0bfa170c1734035806a146a01cc4a30da100d62b582cb086e15ac0e781d503ee00d456c805f108a00fc0fd892f0a260e141d286210a8614fc1d085130fe201a406d86790e8600e4239837913e1036e35f867f116a1eda034c7f10a261f641998611098e134451c89f10d7e00e432087430f6e02d40e0405f859624bc3f8803f12c6144c1d2853f0a86017c010859513e2188418e405f8bde08cc1a9862107f604b201acad903aa00fc2b581f903ee00d40f9880b10de1144422805f0c321edc00587f100d2160441a858b0492293446582f106321f6414f815312ed01a630c85d30bf617f424884af05e20eb405b897680bf15ac3db81d5078615ac438803f039e144c1d2853f13e211dc2a18385074210dc0f98451108a10542e9880b0ade07e40fb81d3006a0a8400587f111b201a432380210b02003403e82f5132a19d433d8891131219cc22484c1047208dc0ac80db0442074402f864a88a300fc150896312060e4449e8411083a0c74015861910e2144c254826b0f8e069c223c09f052900ce2528032886f073c0ea856f06ef15ac21b41c181b203f20c6c41501b220344da41538cea19ec19483cf0ce6054a070c6ed0e9e038431b83770c0e1b2429184470991054e0a98238807311cc0c6838f081200e41e5415783820082008c013001200441bd406982ae17ea01cc06909aa00e21bcc4d106f1112e06c80b50cbd10de500851a885f144c1c2803f10c50ab628a82ac885709fc17b8a40884f07140104033806612cc3b24033904a12bc019442185921412201c1df073a18421f3c04d0f3d0f96142832912d10f8e3ae81e70de90f4e1ea83dd0b6e1b7c18c84be878313541634309861200821cec4d507dd0de638386c2867f2b9431283378ec6290442243178666273c04442e185920bcc245833b1291055e24284a70906128c25583dd0922174c01f86a90a561a542fe8381072a06c4178831705c2144c4db826b064203cc13d81a7052a072c052809f02ae11e457283370f8220b43d681cd0e710cde20a842b0d5e1adc448867f066e1e9c4da8728866f044c3ab42e187ba174c01f82e10b561a2439181e50b590b862e985fd05e200fc29581b10d2a129c25184ab12a6095c170861d10a90b862e985fd05e200fc29581b10d2a129c25184ab05c21d343d387c10f7a044a170c5d30bfa0bc401f852b0362129c25184ab050a2514170811312f9095e3b187c90f6e211442882850225094e1b4836f069a05a4129807684571ad4115825707490cb618b802085e70da41b7833d07dd0b661438a5e8597002c3db42b38566162c2c887f10fca1a3c312831c822f045454e8116856724c435e423b85660b6417983190fc208ec1fd83190baa12ec35e832d0fda0c74165432d86322532193c61902890bce55682d9908a1f9c18c82f30abe2102159c2b305b10bce52686930b6e2b5a16cc7e705b22bb425742d9863229342b2884085672ab418c866884770c644984021865a0b6401082f104760acc3ce85d305e50a06306860f067a138211dc23b0ba60de211dc7a5064e1e1c01082f10bfa17fc5548281095608ea140c02105e20a043c6874b097e0bdc24384830f160ccc3858610864f1e1c01082f105021e342ea81450c321e942fe89390bfe2aa43a584a705ee1e5449d878a848b01d42fe8aa90b3503b63fb80ec84771894541402185b200843c4878704fa0cfc3cb82810f1a1e9419b8799082a19ac3d183270f2209143a580b71482273424882b30f3a174c3d085fb0aae08ec28986b10c8e13443e78389881a1402122c2810f1a0cfc3cb83370f3219ac3d1878700421e2412283190f3a159c3b48389114a1c9c50e8a2b06421ec21c4c66b0f460a043c682450f3a159c3b4855f11a50cde3d2833705021e34472838388ce12dc3d5870701e50bce17985fc86fb11cc0ca811a867f0cdc19f837985661e72096c7cf09fe13e426a812c867f0cb43d086250d7a0c7411d43378f22)) (q (ReplayFast.packedGroup 6 0x26240f381a307e60adc1c2809110a100c63e4809705a60b0c01885cd051a0a3c02680150fc6028a018c8450f92025c012876305a6000c3a180b105861f640358031092e02f443787b704fe18641d8833f10e2104c2f2833914fa06f41128068817b1f2431080318fb20b4c03580250ec6000c3a180b110161c6c05d887100b217a446c80210f6e09fc14386750cfa0f3c3318897024602f4190813d05aa0b5c03e8221043a047c17d824f006102f616980030e8600943b187d901761edc143867d0cc621c416180bd03be0db428581710082110a05ec2d305861e7c0018743004a1d8c3ec82870cfa225c33a8989012e02c41f780ef10a2105429185370a0e1134100840481770b0c19c8a7d0782242a04bc2d30176174c4378621012e24ba05dc2d30b86019204bc5bd0b860b0c19c81f680d700943b182f70f6d01961618b0d0416068c3cf402988c2235a012c2d30052025c437831900ca063c2578251144a29341b7886304e20fbc2b2816502da20740a780250a021024035406580ca06e204bc92f00cb00a404b8743026a1c6c03280bb108a00643f887b7016a0fdc1ed82f30fb208cc17a831904fe27bc43786750c42000444880f50f9213a442885dd096e1f4c27f8467103a2c342ad803f0b52100c19080f3054a073c56740bb85a600a405d83f70fb102ee49c886f00ca00a404b874305a2179c05e823305fa03a43db827f0c4212c407c885101ea1f2406c80bb06420d6407985590ffa1a0c055887d0cae22d416b81b1023a15140a540bb805224e4168886f017a08cc3db862101ea1f24258806501f20bf40ee83ef04ee135434b84ff0a020fec1ff8a91103a0ea41f4856501761c2443140f58672242c1ce81dc81d3019401482f2817b00a41ed406580ca21bc3db800b0fe218840c74065859600a43f8837f06320cec128402985a602f4437831900520dfc0c781c701ea1ac4526820a80530b4c05e886f063203a43ec87b7012e1d0c0148845016a0b0c3e4827d069e04d438d806506d60fbc13b826f11a60bd45b184e90cea214444883cf0ac6027643881c70bd20ca436c84d705ae033c450406585a602f4437831901d21f6404b8743005221143db82c30f9204d438d832100ca21c41a681c70bd212bc52688630aca207404e885108ce13fc26b807704ba09842a8854a813b02d413e841500de19542dd85090735019616980bd10de0c6407487d90f6e025c3a18029108a02d416187c9069e04d438d80f3067a03d43008a4d0bfe027443185bf00c601942b280210b36207417a857509d21544344885081eb0c6425784bd095627c42db8b0d0416144c2ed853f074e0a0204ec601149a053c0a8809d019604cc1dc851e817b03a43ec82d30f6e025c3a18029108a02d416187c904fa0d3c09a871b00020be444a862109d219d40c7892f10a20f3c3e984b709fe119c58680f5017a0d5c3d540f584ee08340d940bd8bce0dac05e8321010e168c16b40e985a60c2c161809701d221bc07a8331024a0d7c19980a9038e12bc3008a4d10c6159440e8053081a025427c850100c6119c28f84e4824b0c2c168834f0f620dac0e3800d0c02050411c40f5861609c41f7835d04de066c0928163052208b411c40e986161884497818f055d00a616982c3069e025c01482d10616199442f886f0c4224bc258818f066604a407c80f50f8500a621482d3069e08ec3ec82d30f6e0b0c3e4827d069e025c3a181350e3621bc17c802901560a6433a867d1122198c41c8621125e12c40c780f910a203644da83250c9100a6437862110de03a416984b1031e00a41ab805901f2050c1fd812d10621ac42a88862828720741d4856510c6175c2ad803f0a261c5436a82030bc22324297402985a6063c25880e902a20534497802907f620742b288630bae050c0388277010e11ec1b5850108821824268829b014e1f7a0a1c92f017a0fac1aa83ee805310ec27c802907e2021c03540f988c212dc27f40e985a609c418a86210962063c0a88063017b24bc079836a812f025c16482d2812f1edc00587f1012e188443783190f6e002c3f880f9012f1edc00587f1036e09440db80970f6e002c3f880030f9209f40c380c1017a02ac1788319028e050c185829910de1f6433a889101d2207415f8473019e1b64438812d04de1412074c00b0fe200541d7855b055a078449785a91202144c1c28077075203a426a816e836f025c3db800b0fe2000c3e4827d015606dc178831906b20a64437867511221bf447141b78f6e002c3f881b710de0b8449741b78f6e002c3f88003030e12bc17080ed149a094c43182bf1611025e16587f1030e025c4378319036e12bc4528369029a05941f741b7812e21bc16587f1063203e617081c6812f0b2c3f880970042234c18a85f0812f18843db830504660b2c3f880030f9217bc0c3809708de11a43408845103a0ea4000892f07ee02ec58582e10d0203e4480850507de135428081b387fe2a441f484c481f30d64079804f043502ee13e81b1052e19d4586855b112200fc2898385039e0804152832103b9025e3db82ed10c6002c3f8818709ce045408d80970ba6175c43788450002188449784ff01e60e74282409780161fc400187c904fa033c07c813510161c6c1c482f106320c54185886f00421f64107868310fa195c37382970362) (q (ReplayFast.packedGroup 6 0x240c17b803105921d0c0bc80af06e206ec067885104160a72018c1a70f6e1f640128763035609ec00f803107461d0a018c2f702f202bc4e48041042d00a614a80278b86173400f82d30fb200943b1800305860a3414780270e861edc00a881d02f20a1c05787e30cfa071c331833901f6033c10584f6803f007401487c9003e00c42e185cf051a0a3c0138015103a0e4c1fd843e80630b4c01487c9003e0074018881d07f6019454d8a09083e0572018c2d300521f2405d83af0061007e16980290f92007c40e8027017600c616982c3103a000c00e80590baa15942ad886307be0f8a013c01d0b9e15942ad870110c5007e05582d300521f2400182c3003a0d3c3ec802507f600c42e685c30b9e0a3c05c87b7019210e401587e3003e1244236886310de161c01088d300b2009c19c81de80630b4c01487c9003a00c4026806503a2172c3a88176809b0b4c00180250d5500c616980290f9202ec438801d08da1962014c7b705a6007401480ab004a1d8c0578743032a0b2432d82bd009600c410a846f09ce1cdc18f827106da03cc02c4031832a11bc236808c80531f64012876305ee0a1400e82d3053219d444883cf00521d0c23782c9032a00c443886d9019e039c15f80590baa11b427f84f9152210e41b1804d02da0aec078404d903a1f644388aa7039e00943b182f7050a0b4c1b683ef013a0ea42ad864280630a6433a889100621bf4210403185c20654237827107de0c7c26a846d09fd00a63ec8285004a1d8c17b82990cfa198c33a8891003a1c6c41c803110e200a442889b501b206ec19082a901fa05c40ba804d064a18ea026c1cf10a20b4c4388675131200741a787d90d461bcc31585e7009a131c22783b30a760dca026c613009a13fc1fd881d0752156c2b2842e809b18f43758491094212b42f989f10b0214fc2ad820b151a2072014c41b096e00a406787fd06421eaa018c7d9050a00943b182f7053219d4448801d0bd20ca455386d9039a033c428841b08c2073c30282990cea1bb402c854908da0f5c41e8607098e052200ec2d3069e1f64012876303e6202c38d884500620a1402687b705ee02dc14c86750cfa22441e789890dda225c02e80971072048c00e807f013217a41948aa70db207340e780cf10a211fc2a483d70c0d02661a7871b10e218ac28986b110221bc4428864f00fa158a03fc285064a0a9412583e505aa18ac2d985eb0de20f8431b401d850a02dc17b82990cea224441c80990cfa225c31f8497119a05e44e5813b076a007403f8653008e056431640978f6e21143ec8031050a00943b180b705ee0a6433a8891009a0b4c3a180b30c3210ac438885105c21ac404b841881670b4c3a182c90f6e21143ec8031050a00943b180b705ee0a6433e88970cea2244026880b0166214420a88c702460f8405e88710a260b843588097080502f61e788910bd20ca455386d907ca148c12581a101ba14642b980e081671d0c3db88450fb200c414280250ec602dc17b82990cea0f3c448804d05a607cc22280b310e217a41948aa70db20f9416b824b16b6047c09080de81670b843d5809786b21bf202ec0310f6e1f640128763050a2114169834f0bde022c310800110a2016425b805d0e860654030c46909fd01763db88450fb200c414280250ec602dc17b82990c7a1bac2f3849d0be616042f7805901162144310867d112e19d4448804d05a6202c38d80991072048c21881a907021474431803f070614b42d4881d0042158c05985830b1201f43b981590c75016e248824900ea15d4344885113d228844da404d809a21c430c87b7108a013443887d9004a1d8c018805d0e86185443780b100b60ca42f482d310161c6c17b87fd050e0354069820b0cea19f446c8891079e1bb444b802111e60f94091821f0a72088430389df0d8e1b1431a824f0d3501763ec8031009a21c4194884505a600943b18195059201743db405b8f6e0b4c42280310fb20a1402688710bd20ca402d874305920654012876300bb0bdc05b87fd019e156c15f881c80b710540c685370b7501363ec8031050a2114169805b009a21bc3db80250ec6022c428838301450136169805b009a17243ec8031050a211401287630f6e0bdc05b8b530cea19f44488989112e156c40e838310a227a440884910e861544082847306f1016e02685c90b9a211416987d9004a1d8c24b862110de1edc17b80b7085621441058551075a0f4c5bc84db165a184413083c8809b1edc422804d004a1d8c24b86050fb200c415082d310161c6c17b80b716a60ec421584c30cfa1884209841710a2156c367863f112e21bc2ee881d0416154446685d311b20e042e880210a22016c3a182c900aa11ac1e383cb080e01740b8811b013607c41bd405d827604e4275806100ba047c24f84cc80b702dc17b8b530cfa225c46684970aa218fc26186610d06156c1428179088604ec00e805b00c20e2c0ec89d50c990136018884505a61f64012876303e601343a187b70ab62074048838310a1024620a80b1050a0bdc0dd81cd0c6205d40b983250dae194a026c84505a600c43ec80250ec60654164806b0f6e2d4c33a88911312156c40e8383057e21440678415138a14ec2264031908a0b4c3e4803100ca218c16980030e860b0c3ec80250ec617342e487b7050e159433a881d0416) (ReplayFast.packedGroup 6 0x43c33e889713d2215413287e30a5606fc36680e5133e1fd40ca82c9057d043e0f9862501a5042e3bf81e7007e0f7c3808751038104262588748820b267c3fa87cd0f361e1406982c30abe15a42ab886703f22082081c18f0e91032625980c881b706b404e405d80ba036a07ec61f001503e605a84e8808b06d40bc8303008903d63a28019108d03ce3998019102903c613f83cf02b615cc16d40d380161e02034c6170c4e1fd4312861f0fe61b7c2e985fb0b221f9426886250c4e187c3f986170fea174c046855700d2144c16e8610811b17fc55485b709461f92034c6270c3e1fcc04686170fea18942b4856b0aae0b3c3f0876d0a2600fc03480d30fc61f9425184d1084a0a9c2ff861103c206fc16f83cc8043236401040e98506008206dc0db0041039e119822a81c308cc28f40df8466091206ec2330569034e11981a481931a2c01040bd84661d4a05dc273004102e638b8020816708cc39740a984661dba052c6ff0041028e4998020813f08cc1a9409d8466096204cc53d0041025e1198288811b2d4401040898ec20082042c2e50041018e031802080db08cc0364083844e008203fc2330b3901e611e802080d7163c01040678b1a0082032c31b00410176138802080b708cc0e54059846609e2026c233045d012e2ca80208077165c010403184660c7a014c5930041009e1208020804b0c44010401f8386008200ec1c90041003e13a8020801b0c54010400b8596003c00e87f1003e21bc18682d1004a002c0e38619001a0ccc28980270472180418b8611011216fc2ea85d3090e059c0638271097e0fd412382030e462c32005c00f003a1fc419587c90f6e09f400f886f010600a40188321065e02a43e7827700961a542e98863161221140058743003a014c206809502aa1bdc01d80848097002c3a1801f10de003c0418845003a0cac3e4827d004a1d8c057804b09462de42b2805b1039012e007801d06561f2413e800b0e86007c437830d0bfe29342df85c30b7a218c4578565103a1a241b0803b90a20e840c64031803e21bc00787b700160074195830d006200ec2ff85bf0b8616f417388af15420e940f28a110f9e17b201dc03100161d0c00f886f001e020c422801d06561f2413e80250ec602bc18684910492128c2bc8aa116f22a0c17585cf0526159418186a7070e20744e686dd13a500c600f886f001e007418686950c0216fc2e185bd04920b9c114857d0f9e0da41b58207074900a6007801f10de1fc4186801d05a2003419986010e2a092200fc00b003e1d0a005c7b7003a003c00587f1059200c4437892f0666188428986b1080500763db802910de00743a18031801e002c07687f080531edc00e8743004a1d8c00587f100061f2413e855b00622074422808b0c4221441c188e2803b0074437801f801e00943b186230c4224bc30a87f106661eac3db8851060e007c14580ba803f00943b180af001e0b4438d87c9111a073406c82a30cea22444e2401d801e007400f82cb004f21c400780250fe2005422f8152803f21c42e185bd0baa211400c87f1061a0ccc3f7401d803a174c105401d85961fc430c800f061a17f42ff84a30aa22de200ac7f1061a019c2fe400f804a0b4c00e801f001e00543e482c30c42186443788710baa0ce42ef8a7d037a08943cf40158f6e003c00a801f003a0b4c012876300520b243a181790c4202bc30c81bb10de21c442885d50096009a014c7b7001e005400f801d004a1d8c014803b02f218840578619037621bc43888510baa012e20d85dd0ab61744105881d0a1e167c41e403b805200743a1803184b6028a014c01f0c42071c43780270e860b4c358848b003a1754289801f0052106c20e82810a7e167c4f885fb15c624541f48b0d00aa11c41e54029803a175400780690b4a2c34402865a804f1edc0078015003e0074012876302f202bc0dd837110a2033c20d829d00d22c32007c7b7004a1d8c00f80150052207401387c9001e1d0c310886f02f2007416980af0c3206ec43888510aca156c43183fd0d622b8c4f88563076e01c457a401580d61f62007c00f014a00c4169801f0b9200541f7816b02d2186430888708063009c1554015802a003c05282d30592009c10881ab0529005600780a5003e00a42e785c3003a040c0258109002a0fb40d3862110de248c093400f85a60b2400f80290b9e17242e1801d0062003c00381ab034e0164027805d00ca0134232845b07da00ec109404d8c320134438406580ba0b4c014881d006206ac0d38059059217242e6801d07de060408a846507760c0202ec2d3003e00a401881ab034e0164027862110de0b242e4810b0c3221c4079861106da0fbc58684dd024d016616482168063009c14a82d3003a201423c801f0052173c2e485c3000a1884437803100b221441218465053e116c22c859f07da138c01d83fc80b3007c014881d05a60b242e485cd003a111430c83a910e201341048300809b172407986110b9e170c1df836d00f2043c063843c8063007c169801d100a0b242e48111091609bc30c887114260862014c01d05a600c401480a5009a1d0c1648055119d013601387c9006200a43db87d9004a1d8c17b80a5013e173c00f801d02f202bc0dd8851053a118c54d820a8063009c3e485cf0b9a007c00e82d30fb200943b181a70f6e)))) (q (q (ReplayFast.packedGroup 6 0x185c2b4851b04161df40d181850412020c3e2884d01221f52073c0a30b7a16fc0cf851b0416185c3be81a30f6a06b42bf817f01cd028e420819f07ba0f543d98695014617f42fd87d505ea06f424881cd04fe02dc431820b139a185c20a81a302cf0824426415b90c621043d98195053219f444b89e9109a15a440c815b0f8a146c3be816706421ff416480cf057d067e0dc88410baa067c36884b90bf506e60cf86d103c2170c1a28237037217d4431830d0faa07ec3e281790ad61df4161820b0f3d07ee259851b0f66218c586856908120cd439f8091109a05343e841e1833e1b442fd82370965067e11b84a310c618042fd85bd033d06a60aa8200833f185c0aa81b306b6080c280840d160906660d482e703661fec0b640b9817205f40c5808503f5063613b820281f7025c15c40c18c2e002a052c179017e06b204ec1a507dd02060d6809d0afd01be00d886e80bb06b41b6818100b100de0bc836c8037157c2ab856b0ad2219401f8783103e189402e874500de073c0f081e70f961ee401b801b10a6143423383a7008e115430b814c808f170421187e3044500de3dc805d0e8a189405780b5108e042401b401b81b2271434286630d06222443e827d103e219446088fd01f606c400d80811206011c4238645082a268c1f0837480bb15a440f855f10ca15ac3c185570c4a1ee4558805508021f2c23982c900ba06541be82bf013602ac06780a5039e07844e286ef0d06030443e8aca814b0e8c51e81bf0ddd01be2ab855f10ca00fc2b4881f0e46214c312856b0f061c7c3a287b902a61fcc0ae820f0f9601bc423868d0bae0e4401b80a5013e067c0cc406f807e105405a806f07c2231c0c683a1070a067e30b816c831b02d420a80d9031a130422586bf0dae19fc343838b11fa0aa434c824d0cde067a107c27f04fa1f6c19587ca841b07042ff4135826a1db2104c14d01f2013a0f1c0bf03c5081e0b681ac840706740cd8076840302fc0bc81b283fb175451441f98592061c1b741b9837a06e430041f7837a18020fac17f0abe1fb2034c55f00d21fb20a7c063029d030e061889883e3128432e41e382de06b20eec0c3021210ea0edc891131229120ecc5d10c720ba20e8c16f036502562068094810f021c0a041358ad60b4a01ec1350079073609a84be806304d401840cd826a0332036c13500d904c609a8130825f04d4097414f829e1d22032c0650e91072e2578748839312d43a441c7894a1d220bec17d0e91018e0318748818303043a4418b83161d220c3c1870e91070e25d874883830c4c3a441bd86321d220dcc4bd0e9104ae0958748836f18142d6404f8c1a013a0d9c611009d06b6307804e8353184c02741a589aa013a0d1c53f009d068626e804e833b0cf4027419b8676013a0c9c347009d063e1a4804e8313136c02741818a86013a0bfc333009d05e619c804e82e3182c027416f8682013a0b6c513009d03e62ee804e817f177c0274019803203e2002c005017d00de2ab803681e317ac0784169805e0f8a06fc5bf01bd059e164870e82c7174c167415d858607e20adc4730f25056628783f880af000c02b41338a2e04ca088c5d50ffd03960058abe810f021c1f5407b80f60442017c02f0efe11141d440bf817e03920aac4d1009d054e1a781518c4e0b4a041c0830339053625b804e8297218c0a58605047d052e170804e829302bc400414782fe1fb20a1cb790bf9046e239811a828305443a4411b80a2064c08d413f954e1fe42d8413b84fa00d405a80d912ce07f44604139958e15fa099cb7910dd04b64f4842d10a2104c28683a708ce1e3a094c491095e09243a4858b027d049e186826d1195031e2558748806700cc3a440158ad616bc2ae81f30ad62afc01f85d3078600541fc83910a9e258c4f8802908a2107420887c907b200ac02d401583e615ac55f85d30aba0b4c3db82cb038e008400a851307a61ac43ec89f10c8e09fc4ca82f500e219d444881270f92250c26d80c710a2293418c8336824f00843db82f504fe06d41508035054a0c844db84f5149a0c6412b41258d7a16442c58118824307ac1d240f581ea1fca01bc56b0abe15a43c18865006e207a030c4cf00c102c605880af0f59047e26988b0823311b423785d510f103ce07987e0822f02d420a85b9139900ce09a8032820b188455740bb8c3e034a00fc0bb003e0462072c0e3022d03260c4874880730cb405180c9007217fa061c0c30e9100360068748809f21c42af81c710e2219c158804f10921af42c5859101ca2a4a027c04f0e8e21c415888670f76267c3fa85d3038e041408f88cb149a17ec3ee82f10632162c2c88b630e922a4c33a879b1122155c2b4803f1042024442a8467099e0c8a08fc04f0e8e1eec05a88710562219c4cf87f50042071c24884a309661d9c54983030b16143c1d6404f809e1e6c3c2404f809e21ca088c5d7072207d405f841f1429013e0f980d30686043c0f980d30222162c2c88a93009e039618e85691041013e088859101ca07cc06985d3021e0414150899f0fea0b242b4882100aa11cc1be81f1009d04561818b52809f01543fa804f05920df452683190199013e3fa8195059213e404d804f00aa0ffa088c90d01cb174c08781050f7612443b3846d094612cc4248a93016e162c28780e516a60bc42db40e59092) (q (ReplayFast.packedGroup 6 0x37e0a1815b1459027e0a989e101be041407d802301ee02bc0d481790146039c04f804681bb02cc06e409f83260fec05480b3013e06341f4802b0e7a040c27c40e7804602bc0d48179014605a407d803f0261037e0a989e1015e008c07d817901ee04140d480a301be012c074861f1049037e0f48046815f008c104810b0c32042402340a781f6070c0de86028047076c0b680fb007e077c011846d028a1af40a1815b02a6078406f81bd14c2055407381b30dc2059405340238c4a05b40578023022207a40c98133083a10440f9802b034e199c22341df815e01ba0edc2090c3204240608046821311b407d81e903be0fec0dc815b10f1011640e80d3008a1eda06cc029040902be2f780eb0412083c31081fb0d3a2ad407e82cd008e06c44dd80fd0cfa198c33a889102da00fc04e87590742042430f80d30e86214405780d90eea076a084c3fb0212040c27c840d00d5083e0fd86210412053c0ef80988417188c09a41fb8326053e30f8022814f029c0974099803a055c0fd816d007e03ec3ac837b013204c40b481a3027304e403a4141807e03ec0cc814f0aea050403f404795b2011c06942098c2a2aca023cad90eb5008e069856f1039001e0238006803f008c00f4125824a001a093c127000d04ce0998006840f1c1400341298252001a017c02f000d042e085800680f701ec003408d811a001a00ec01d000d07ee2138006805300a400340898112001a010c021000d03a6074800682af055c00341c5838a001a0fcca9b000d041e083800683ef293400341f58582001a06ec0dd000d07ce135800683d31a3400341e38b6e001a0f0c2b3000d077e18e8006839b1004003415982b2001a0dfc7e3000d06ee3ae800683730f0c00341ad8e42001a0cfc77f000d00fe01f800682c7058c00341998bc2001a0c9c54f000d063e3508006831b20c4003418b8a8e001a0c2c69f000d026604c800680930124003417d84ca001a0bacb41000d05ae1cc800682d32bac00341678da6001a056c0ad000d057e49e800682bb1d44003406780ce001a0adc58b000d053e2978006829706fc0034147872a001a025c04b000d050e2c8800682830e5c00341318a52001a095c4c5000d04762e9800682330e3c00341118722001a07dc5d7000d03e621a808481ef001c1ef815d058605a2077c0070bae1782075c0b90f71039e00385d702aa128420e815e8047145c003400580060b14232875501d600140f4802281cb186c4a840e38c2e034a06fc30d073d005e34480170e46097c0db40d581f206240d9400f801a035400780df010901d60b6807503460e92012c00d004903863bb80030f81037e101817d06d103561b3836f0316080a068c187059206f41b4818d03f102460758a6b1686269c048819304cd033e0c0820681971a442b786ca80c7018c0a780d1028102fe250841d03e22994097848e8077065401d40bd820600341b540b98c3e1eda051c16d034606b2047c40d066900c60ca82c502f20db41b480bf006202f41458927011e06a4071813080d705b4101805c807700dc04281a50401009616280b880331af401d806b004a04640aa80190dc1026e0aa85008123063c0774007800e157c072401988da11bc0888018804b00940a2408f817e078c0b780fb05dd02061f781a50365001e0038afd10c900e60d9836b034a021200fc5d503fa050a00cc4ff030604ba003c007028d005e2bb85750d11001e11b88630c2e0204003830d037a0cb417880e7002e1cfc00c8841003e1f141618201014a05e40d283ef041606040ef401f8faa03843d98b0d075e007c426841b041215d4219401f85b219d44488839131202bc13f820b01b226d40dd816d06420c940ba855503650066073820b00321f141618201014a05e40d28181058d006600381bd002e1cfc3d9830d0faa082c58682d910c615a433a889101020cb407080e703e602440fd884d0da215dc04e40178102001c2fc80e700060b240ca8017108211bc08884ff029a069454a83ef04060db200bc0e700061f140ca82c90f66001c18687d504fe020419680e1037a0bc44318803085202dc0fd8b5302b61b4433e8495093615c42ba88970c5e08242b48699109a206446380550d0211cc1c5809b002e0332003c8630c2e00e4040800701c21ecc073814b030a1f1439f886303e61c4c0a28841157a2d8c33a867d1122225c2b48b0d0416037c04785c3003e1f5404e884d0122006204ec467029a0c8a00fc16d0106007c0c087ce811f17fc55484910da227a42ba81668073001c3d980e710c60bd418187d50206072c2ff85c30c2e007e1a781f5033202741b540078f66039c0c287c504fa052c39f808110061c4c035803b0da207f4251803910822af42de85c1068a055400381b3091e2234190817f0406047433a867d0ffa1f5403e808f079e225c06a863b0ee20b5a003c7b302aa06cc247896d02fe080c0cd87d5032e0bdc09580630282032c0038231003d020e0bf81ac8103020411b86bc81031ecc42080a3010208dc0ca88630106039c0a580ed00060b242fb87d50f8a16c433a88910ad220642398055057e13fc04d80cf02d603dc36c814c81cf146c3be408190c618940408083839607da040c0a30b7a16fc0cf80830c020cb42b5820b0c2e1df40d187b50101020e39f80e7014617dc42087b3033e) (ReplayFast.packedGroup 6 0x48c1348851025a098c0ff8415088605cc09b80f10085004e000811d000e03dc0238001037a047400380f7007e06e4010801b03c607dc063800980260024001401b823a0f7c14780a903e6066421281068007016c17181748003001c00080190006029a00cc02f00aa0732001c001000e0064104806f0006006c16286210075006e3108030803300640a7806e80330004003820900de002c0bc8187058a000c1a780050172188401b802501460164019808e801f11ac0484001800a000400d400d8b8606fc5344001800201ba005c3df007e06040904001800e082400080b90c42002c0bc80a3035200144d68307001a127430f874313e2046420486f713c615ec08b86b70b0219fc51f812a8003001c000800b8016011a000c007041205e41a783df007e0ebc00686210352040c05180b90002003c182861f01a61d0c4f881b5016a0464204898b0dee140433a867d13c6131c0d289890cc628e44b583a106e6035c1b083c50d460604020866d00ee03fc03e817a801f040c015801f0a02102430f89f080170f7c0f3819f01ee015c16183a90b860f440dd816714cd001e00e800b004e003c04f803902da047401f8019000e01141a5888516ee069402781a314c2128c08f850109fe10941ff81bf077a0a9c0a58184800f001c16985690c4e1f82003c2d30f7e001c01a8089000a0b4c58d8049016e045433e8897162e189c4f4849100d1012631387a8806b04740e5820c801f00740058027006a003c0234039823a050c3384035803a002c013800f02da04740dc8035008a080c0cd8197081a00e40f68ac10356066406f84a3013500e6022816d023a00fc03a83a514c205c40504035823a049c18685ff03c6128c030400f801e00840b6811d000a00fc00c81630f9e00e4022819d04060fbc025803502fa056c53084a302aa17fc1ab8049054e109456981f2809706fc0368053012901160b6811d0366028c0aa8a60800f16840034039861a05fc040836a804f009c0724035829602b2013c01d00160304013876b0ad61f22013c00f000a064401186170f6e034c3ec8035027d008e30b8126801f04740e581bd0bfd002e00e800b01d60824037869d001a0c1c13e861f16a6022c33a8891007e034c428856f013a2072006c00515f5002e58f80eb0412002c00e800d008e01bc081834f000a00fc1828afb000202ec30f87c9013219d4448809d10a200d409d88f30e860c842398335014613fc204815513e1003600e8103069e05b4002802b001a003c16680390066007c013850108e6008a019c1c7039200cc0008650807300fc0d180670271009e081801f09fd008e0868086803f003408181a500c6021410180bc80372ad407a400782da00fc0a683a7000e1bea005c00b0c3e006a00ec10f008e0056312801501a500660b681810095001600e801f0046009c09280230c322b6c00e80270216006400f80fb058a001410084e102c201c4035402787be007c07d841d094e0f640f9828f00be0a9a011c01d003e03ec01f802702da008c2378125007205540228183017e032202fc0c5040d008e0118ada804f0394011c01d003e008c013846f032a00e409240278046009c02f80470032007400f811108e2064c0dc815903aa02ca030c56b0d95017e00e816d0032007c07d803f00f6057407680d10752058c1c2806d06c2103c12f82ff0346080c03b8a61034206ca013c01d004605b400f80fb007e119433b802700be050c0ad8a61094e062406a88a701861b840ce812e80bf05b400c801d01f600fc2fd88bd0bfa12e453081a30146036c2bf40278046009c00e803f01f6106c00f846502da0c340bf804516ae020c02f8aa9031e032a013c01f08ca106c0b5801d02da006407d807b01da03440b1840f00da0bfc10180d501462982011c01d003e03ec011861908da11bc08481450d7a065409284f900c20bc40ad81f103aa2a441d480ab00e606dc1d581cf0e6a1ef414c86750c2e22443e48aa70fb1008e00e830d064d006600e8079003e008c0138adb003101e60e180650389009e06c801c8047008400ec01d0046042c053401d8046042c104801f058a05e4082846f03520654051836d02d20774018801f058a042c07c801f058a11c40f4819302ae007403c802702ee0d940fc810108ad008e011807f014f04d41058aaa80ff008c00580fd1561012e0f281ac80470824082802301d6012c0378305029e07a40c9858103620d4431e86eb00fe12442f985e7149501fe00f819508de023c27f8203034a033c03b4023820a012c104802300fe027e0a8813480ff008c01f801f02da11bc02280fb032a05fc05181b3019e05a40d280dd00ee12b40eb402382da03ec01f815d004605040d1814b02ee1744187829302d207bc03f8130804700fc1b0801f01f601ec0ae87b500460ea204cc7c90b0a034a025c209003e083c04f846f10de189c3f981950072012c04c80ee8097012c0338824813f083c557404581f6107444981f502d60a9a01cc155094213fa015c17f061200e2011c6ad0ced007e01180af013e054c015801f02a600ac0bc80a302161af40d481090286057c365856d0d2100ae0858134803f027c0e98021014e050c0158625003e01140de402b815e027c0118179014600840858111032602a405981fd082206f4015873c814f07a405386250089))) (q (ReplayFast.packedGroup 3 0x2112004c0050012004400081530012003408e800707be06e400a8931026a079c00b8075011a1f9401e815503a1005e00480e4802b022409a400d800a0034008c0f30ad20b4a006c001023a001c1ef803f037200544a8800b002e04d40f3819f037e01d40068011009a07cc212822302ce06ba00bc11d07be001401f828b02de07040ec82e70d12025c0c54015823a00a403285fc8013001c000811d01ee011c000811d000e03dc01f81b90042006c00b8179014600540d48008802f00040098021000a074c058811d007e18640c8802301c6185c3db871b10161f641818149025219d433e85fb0cc6225c2c0801702be) (q (ReplayFast.packedGroup 2 0x14010801b00060654239800b00a2103408d83cb005a0332005c3df007e04f41b6805903d609541d240038032008400d83af058a04741ef82a1000a00fc47083030c3205e4052800b0402122c007805d06da01c4028809309c2122413d828d0006051c0ba83c503621504006811306ee1de2006c0e10ad6) (ReplayFast.packedGroup 1 0x42ab80010aba034a000c001000e002400c809e8003001c00480010026006402382c50032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398613 : (runProg 6 (evenMask 217) (s2398613,get4 s2398613 0) p2398613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h52 h58 h60 h64 h90 h120 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398613 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4090,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z997,(R u101 (R u71 Z1997 71) 101),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 Z339 7),(R u57 Z1244 57),Z2299,Z3572⟩,⟨Z573,Z1512,(R Z2485 u128 128),Z3910⟩,⟨Z790,Z1712,Z2753,(R Z3995 u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1032,(R u121 Z2102 121),(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u65 Z422 65),Z1341,Z2356,Z3649⟩,⟨Z605,Z1553,Z2574,Z3936⟩,⟨(R u1 Z823 1),Z1765,Z2806,(R Z4013 u120 120)⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,Z1120,Z2168,Z3339⟩,⟨Z477,Z1393,Z2378,Z3733⟩,⟨Z682,Z1592,Z2639,Z3955⟩,⟨Z897,(R Z1865 u116 116),(R u121 Z2933 121),Z4041⟩⟩,⟨⟨⟨Z267,Z4153,Z267,Z267⟩,(R u71 Z1175 71),Z2250,Z3433⟩,⟨Z519,Z1476,Z2430,Z3861⟩,⟨(R u71 Z740 71),Z1644,(R u52 Z2659 52),Z3975⟩,⟨Z947,(R u37 Z1910 37),(R u121 Z3039 121),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,Z2048,Z3256⟩,⟨(R u71 Z365 71),(R u57 Z1253 57),(R u101 Z2313 101),Z3589⟩,⟨Z581,Z1528,(R u57 Z2493 57),Z3920⟩,⟨Z797,Z1732,Z2773,Z4000⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4118,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1064,Z2117,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u65 Z431 65),(R (R Z1365 u28 28) u59 59),Z2362,Z3665⟩,⟨Z631,Z1566,(R Z2588 u116 116),(R Z3942 u90 90)⟩,⟨(R u65 Z849 65),Z1813,Z2850,(R Z4019 u90 90)⟩⟩,⟨⟨⟨Z179,Z4139,Z179,Z179⟩,Z1129,(R (R Z2191 u44 44) u59 59),Z3382⟩,⟨(R Z487 u90 90),Z1437,Z2404,Z3754⟩,⟨Z698,Z1598,(R Z2644 u116 116),Z3960⟩,⟨Z909,(R Z1869 u116 116),(R u121 Z2938 121),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z4158 u120 120),Z293,Z293⟩,Z1194,Z2256,Z3458⟩,⟨Z526,(R Z1496 u125 125),Z2439,Z3875⟩,⟨(R u71 Z748 71),(R Z1655 u128 128),(R u60 (R u52 Z2664 52) 60),Z3980⟩,⟨Z958,(R u101 Z1934 101),(R u57 Z3118 57),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1017,(R Z2060 u120 120),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u71 Z369 71),(R u121 Z1279 121),Z2329,Z3613⟩,⟨Z593,Z1535,(R u121 Z2523 121),Z3926⟩,⟨Z801,Z1752,Z2796,Z4005⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1075 u69 69),(R (R Z2143 u44 44) u58 58),Z3319⟩,⟨Z453,Z1379,Z2368,Z3708⟩,⟨(R Z647 u69 69),Z1582,Z2592,Z3947⟩,⟨Z864,Z1822,(R u64 (R u52 Z2877 52) 64),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z185,(R Z4143 u120 120),Z185,Z185⟩,(R u71 Z1161 71),Z2198,Z3388⟩,⟨Z494,Z1447,Z2411,Z3763⟩,⟨Z704,(R u64 Z1610 64),(R u60 (R u52 Z2649 52) 60),Z3965⟩,⟨Z919,(R u101 Z1890 101),(R (R u121 Z2945 121) u125 125),Z4056⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4164 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1219,Z2264,Z3505⟩,⟨Z540,Z1500,Z2465,Z3890⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),Z2700,Z3987⟩,⟨Z969,(R u101 Z1938 101),(R u64 Z3162 64),(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1021 u116 116),(R u57 Z2074 57),(R u64 (R u60 Z3270 60) 64)⟩,⟨Z410,(R (R Z1311 u28 28) u58 58),Z2346,Z3632⟩,⟨Z597,Z1542,(R u52 Z2544 52),Z3930⟩,⟨Z805,Z1758,(R Z2801 u120 120),Z4009⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4129,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,Z2164,Z3326⟩,⟨Z460,Z1389,Z2372,Z3716⟩,⟨Z675,Z1586,(R u52 Z2601 52),Z3951⟩,⟨Z882,Z1846,(R u57 Z2928 57),(R Z4032 u90 90)⟩⟩,⟨⟨⟨Z190,Z4148,Z190,Z190⟩,(R u71 Z1169 71),Z2219,Z3412⟩,⟨Z503,Z1471,Z2418,Z3830⟩,⟨(R u7 Z723 7),Z1634,(R u52 Z2654 52),Z3970⟩,⟨Z932,(R u101 Z1898 101),(R (R Z2998 u90 90) u124 124),(R Z4061 u120 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1231 u120 120),(R u37 Z2278 37),Z3566⟩,⟨Z546,Z1507,Z2472,Z3900⟩,⟨Z771,(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101),Z3991⟩,⟨(R u52 Z977 52),(R u37 (R u7 Z1971 7) 37),Z3204,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4091,(R u65 Z19 65),(R u65 Z19 65)⟩,Z998,(R u101 (R u71 Z1999 71) 101),(R Z3209 u125 125)⟩,⟨(R u7 Z340 7),(R u57 Z1245 57),(R u101 Z2304 101),Z3574⟩,⟨Z574,Z1517,(R Z2486 u128 128),Z3914⟩,⟨Z791,Z1726,Z2762,Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1051,(R u121 Z2106 121),(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u65 Z424 65),Z1358,Z2358,Z3651⟩,⟨Z609,Z1554,Z2577,Z3938⟩,⟨(R u65 Z840 65),Z1773,Z2829,Z4015⟩⟩,⟨⟨⟨Z158,Z4135,Z158,Z158⟩,Z1123,Z2169,Z3351⟩,⟨Z479,Z1425,Z2380,Z3746⟩,⟨Z684,Z1594,(R Z2641 u116 116),(R Z3956 u120 120)⟩,⟨Z902,Z1866,(R u121 Z2934 121),Z4043⟩⟩,⟨⟨⟨Z287,(R Z4154 u120 120),Z287,Z287⟩,Z1183,Z2251,Z3437⟩,⟨Z522,Z1481,Z2432,Z3866⟩,⟨(R u71 Z742 71),Z1646,(R u52 Z2660 52),(R Z3976 u120 120)⟩,⟨Z948,(R u37 Z1911 37),(R u121 Z3040 121),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4095 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,Z2052,Z3257⟩,⟨(R u71 Z366 71),(R u121 Z1274 121),(R u101 Z2317 101),Z3591⟩,⟨Z583,Z1529,Z2511,Z3922⟩,⟨Z798,Z1735,Z2784,Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1070 u69 69),(R (R Z2138 u44 44) u58 58),(R u64 Z3288 64)⟩,⟨Z440,Z1368,Z2365,Z3666⟩,⟨Z632,Z1577,(R Z2589 u116 116),Z3944⟩,⟨(R u65 Z851 65),Z1814,(R Z2855 u120 120),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z181,Z4140,Z181,Z181⟩,(R u7 Z1141 7),(R (R Z2193 u44 44) u59 59),Z3384⟩,⟨(R Z490 u90 90),(R (R Z1443 u90 90) u124 124),Z2406,Z3755⟩,⟨Z700,Z1600,(R Z2645 u116 116),Z3961⟩,⟨(R Z911 u90 90),(R Z1870 u116 116),(R u121 Z2942 121),Z4048⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4160,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1209,Z2258,Z3469⟩,⟨Z529,(R Z1497 u125 125),(R Z2457 u44 44),Z3876⟩,⟨(R u71 Z749 71),(R Z1656 u128 128),(R u60 (R u52 Z2665 52) 60),Z3982⟩,⟨Z961,(R u101 Z1935 101),(R u57 Z3123 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4103,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1018 u116 116),Z2064,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u71 Z370 71),(R u121 Z1280 121),Z2335,Z3615⟩,⟨Z594,Z1536,(R u121 Z2525 121),Z3927⟩,⟨Z802,Z1753,Z2797,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4124 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1076,Z2144,Z3321⟩,⟨Z455,Z1384,Z2369,Z3710⟩,⟨(R Z651 u69 69),Z1583,(R Z2593 u116 116),Z3948⟩,⟨Z869,(R u52 Z1828 52),(R u57 Z2924 57),(R Z4028 u90 90)⟩⟩,⟨⟨⟨Z186,Z4145,Z186,Z186⟩,(R u71 Z1163 71),Z2207,Z3390⟩,⟨Z496,Z1468,Z2412,Z3769⟩,⟨(R u7 Z710 7),(R u64 Z1616 64),(R u52 Z2650 52),Z3967⟩,⟨Z922,(R u101 Z1891 101),(R u121 Z2977 121),Z4058⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4167,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1220,Z2267,Z3531⟩,⟨Z541,Z1501,Z2466,Z3892⟩,⟨Z759,(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37),Z3988⟩,⟨Z970,(R u101 Z1939 101),(R Z3183 u58 58),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4109,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1022 u116 116),(R u121 Z2093 121),(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u65 Z415 65),(R (R Z1312 u28 28) u58 58),Z2347,Z3633⟩,⟨Z598,Z1546,(R u52 Z2545 52),(R Z3931 u120 120)⟩,⟨Z806,Z1760,(R Z2802 u120 120),Z4010⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4130,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1106,Z2165,Z3328⟩,⟨Z462,Z1390,Z2374,Z3718⟩,⟨Z678,Z1588,(R u52 Z2604 52),Z3952⟩,⟨Z884,Z1853,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4033 u90 90)⟩⟩,⟨⟨⟨Z261,(R Z4149 u120 120),Z261,Z261⟩,(R u71 Z1171 71),Z2220,Z3425⟩,⟨Z509,Z1472,Z2420,Z3833⟩,⟨(R u7 Z725 7),Z1635,(R u60 (R u52 Z2655 52) 60),Z3971⟩,⟨Z935,(R u101 Z1899 101),(R u121 Z3036 121),Z4063⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1235,(R u37 Z2285 37),Z3568⟩,⟨(R (R Z569 u28 28) u44 44),Z1508,Z2476,Z3902⟩,⟨Z782,(R u101 (R u65 Z1698 65) 101),(R u101 Z2738 101),Z3992⟩,⟨(R u52 Z980 52),(R u37 (R u7 Z1973 7) 37),(R (R Z3205 u125 125) u128 128),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z3211⟩,⟨(R u71 Z361 71),(R u57 Z1248 57),(R u101 Z2307 101),Z3578⟩,⟨Z575,Z1518,(R Z2487 u128 128),Z3916⟩,⟨Z794,Z1727,Z2768,Z3998⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1054,(R u121 Z2109 121),(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u65 Z427 65),(R (R Z1363 u28 28) u59 59),Z2359,Z3661⟩,⟨Z628,Z1564,Z2586,Z3939⟩,⟨(R u65 Z843 65),Z1788,Z2843,Z4016⟩⟩,⟨⟨⟨Z161,(R Z4136 u120 120),Z161,Z161⟩,Z1126,Z2170,Z3352⟩,⟨Z481,Z1426,Z2381,Z3752⟩,⟨Z690,Z1595,(R Z2642 u116 116),Z3958⟩,⟨Z903,(R Z1867 u116 116),(R u121 Z2936 121),Z4044⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,Z1184,Z2253,Z3439⟩,⟨Z523,Z1490,Z2434,Z3868⟩,⟨(R u71 Z745 71),Z1653,(R u60 (R u52 Z2661 52) 60),Z3978⟩,⟨Z950,(R u101 Z1932 101),(R u121 Z3041 121),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4096 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1007,Z2055,(R (R Z3258 u125 125) u128 128)⟩,⟨(R u71 Z367 71),(R u121 Z1276 121),(R u101 Z2320 101),Z3596⟩,⟨Z588,Z1530,(R u121 Z2516 121),Z3924⟩,⟨Z799,Z1749,Z2786,Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1072 u69 69),(R (R Z2140 u44 44) u58 58),Z3317⟩,⟨Z444,Z1373,Z2366,Z3670⟩,⟨Z635,Z1580,(R Z2590 u116 116),Z3945⟩,⟨(R u65 Z854 65),Z1817,(R Z2856 u120 120),(R Z4025 u90 90)⟩⟩,⟨⟨⟨Z183,Z4141,Z183,Z183⟩,(R u7 Z1146 7),(R (R Z2194 u44 44) u59 59),Z3385⟩,⟨(R Z491 u90 90),(R (R Z1444 u90 90) u124 124),Z2408,Z3756⟩,⟨Z701,Z1605,Z2646,Z3963⟩,⟨(R Z915 u90 90),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4049⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4161,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1210,Z2260,Z3475⟩,⟨Z535,(R Z1498 u125 125),Z2462,Z3880⟩,⟨(R u71 Z751 71),(R Z1657 u128 128),(R u52 Z2666 52),Z3984⟩,⟨Z964,(R u101 Z1936 101),(R u57 Z3124 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1019 u116 116),(R u57 Z2067 57),(R u64 (R u60 Z3265 60) 64)⟩,⟨Z386,(R Z1282 u90 90),Z2336,Z3619⟩,⟨Z595,Z1540,(R u121 Z2529 121),Z3928⟩,⟨Z803,Z1754,Z2798,Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4125 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1083,Z2150,Z3322⟩,⟨Z456,Z1385,Z2370,Z3713⟩,⟨Z652,Z1584,Z2594,Z3949⟩,⟨Z875,(R u52 Z1834 52),(R u57 Z2925 57),(R Z4029 u90 90)⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R u71 Z1165 71),Z2217,Z3401⟩,⟨Z499,Z1469,Z2414,Z3820⟩,⟨(R u7 Z713 7),(R Z1627 u28 28),(R u52 Z2651 52),Z3968⟩,⟨Z926,(R u101 Z1892 101),(R u121 Z2978 121),Z4059⟩⟩,⟨⟨(R u71 Z327 71),Z1222,(R Z2270 u124 124),Z3563⟩,⟨Z543,Z1505,Z2468,Z3896⟩,⟨Z769,(R u37 (R u1 Z1677 1) 37),(R u101 Z2729 101),Z3989⟩,⟨Z973,(R u101 Z1940 101),Z3201,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4110 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1025,(R u121 Z2096 121),(R u64 Z3272 64)⟩,⟨(R u65 Z418 65),(R Z1313 u58 58),Z2348,Z3635⟩,⟨Z599,(R Z1547 u90 90),(R u52 Z2553 52),(R Z3932 u120 120)⟩,⟨Z811,Z1761,(R Z2803 u120 120),Z4011⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4131,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1115,Z2166,Z3333⟩,⟨Z467,Z1391,Z2375,Z3722⟩,⟨Z679,Z1589,Z2632,Z3953⟩,⟨Z891,Z1855,(R u121 Z2930 121),Z4034⟩⟩,⟨⟨⟨Z264,Z4151,Z264,Z264⟩,(R u71 Z1172 71),Z2221,Z3428⟩,⟨Z512,Z1474,Z2424,Z3841⟩,⟨(R u71 Z733 71),Z1637,(R u60 (R u52 Z2656 52) 60),Z3973⟩,⟨Z940,(R u101 Z1901 101),(R u121 Z3037 121),Z4064⟩⟩,⟨⟨Z334,(R u57 Z1239 57),(R u37 Z2287 37),Z3569⟩,⟨(R (R Z570 u28 28) u44 44),Z1509,(R Z2482 u128 128),(R Z3904 u90 90)⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u101 Z2742 101),Z3993⟩,⟨(R u52 Z986 52),(R u37 (R u7 Z1974 7) 37),(R (R Z3206 u125 125) u128 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,Z2011,(R Z3237 u59 59)⟩,⟨(R u71 Z364 71),(R u57 Z1251 57),(R u101 Z2311 101),Z3579⟩,⟨Z577,Z1519,Z2488,Z3919⟩,⟨Z796,Z1730,Z2771,(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1058,Z2112,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u65 Z430 65),(R (R Z1364 u28 28) u59 59),Z2361,Z3663⟩,⟨Z629,Z1565,Z2587,Z3941⟩,⟨(R u65 Z845 65),Z1799,Z2847,(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z164,Z4138,Z164,Z164⟩,Z1128,Z2183,Z3359⟩,⟨Z484,Z1428,Z2382,Z3753⟩,⟨Z697,Z1597,(R Z2643 u116 116),Z3959⟩,⟨Z906,(R Z1868 u116 116),(R u121 Z2937 121),Z4045⟩⟩,⟨⟨⟨Z290,Z4157,Z290,Z290⟩,Z1193,Z2254,Z3456⟩,⟨Z525,(R Z1495 u125 125),Z2435,Z3874⟩,⟨(R u71 Z746 71),(R Z1654 u128 128),(R u60 (R u52 Z2662 52) 60),Z3979⟩,⟨Z952,(R u101 Z1933 101),(R u57 Z3112 57),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1008,(R Z2058 u120 120),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u71 Z368 71),(R u121 Z1277 121),(R Z2325 u125 125),Z3610⟩,⟨Z590,Z1534,(R u121 Z2519 121),Z3925⟩,⟨Z800,Z1750,Z2788,Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4122,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1073 u69 69),(R (R Z2141 u44 44) u58 58),Z3318⟩,⟨Z452,Z1378,Z2367,Z3707⟩,⟨(R Z646 u69 69),Z1581,(R Z2591 u116 116),Z3946⟩,⟨Z859,Z1818,(R u64 (R u52 Z2870 52) 64),(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z184,Z4142,Z184,Z184⟩,(R u71 Z1158 71),(R (R Z2195 u44 44) u59 59),Z3386⟩,⟨Z493,(R (R Z1446 u90 90) u124 124),Z2409,Z3759⟩,⟨Z702,Z1606,(R u52 Z2648 52),Z3964⟩,⟨Z917,(R u101 Z1889 101),(R u121 Z2944 121),Z4054⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4163 u120 120),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1213,Z2262,Z3498⟩,⟨Z538,(R Z1499 u125 125),Z2463,Z3881⟩,⟨Z754,(R Z1658 u128 128),(R u60 (R u52 Z2667 52) 60),Z3986⟩,⟨Z966,(R u101 Z1937 101),Z3158,Z4074⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,(R Z1020 u116 116),(R u57 Z2070 57),(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u1 Z392 1),(R (R Z1310 u28 28) u58 58),Z2342,Z3620⟩,⟨Z596,Z1541,Z2541,Z3929⟩,⟨Z804,Z1755,Z2799,Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4128,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1098,Z2152,Z3324⟩,⟨Z459,Z1388,Z2371,Z3715⟩,⟨Z656,Z1585,(R u52 Z2597 52),Z3950⟩,⟨Z881,Z1845,(R u57 Z2926 57),(R (R Z4030 u90 90) u120 120)⟩⟩,⟨⟨⟨Z189,Z4147,Z189,Z189⟩,(R u71 Z1167 71),Z2218,Z3408⟩,⟨Z500,Z1470,Z2415,Z3823⟩,⟨(R u7 Z722 7),Z1633,(R u60 (R u52 Z2652 52) 60),Z3969⟩,⟨Z928,(R u101 Z1895 101),(R u121 Z2980 121),Z4060⟩⟩,⟨⟨(R u71 Z328 71),Z1225,Z2276,Z3564⟩,⟨Z545,Z1506,Z2470,Z3898⟩,⟨Z770,(R u37 (R u1 Z1678 1) 37),(R u101 Z2732 101),Z3990⟩,⟨(R u52 Z974 52),(R u101 Z1941 101),Z3203,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1028,(R u121 Z2100 121),(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u65 Z421 65),(R (R Z1314 u28 28) u58 58),Z2353,Z3645⟩,⟨Z602,(R Z1551 u90 90),(R u52 Z2557 52),Z3935⟩,⟨(R u1 Z814 1),Z1763,(R Z2805 u120 120),Z4012⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4133,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1117,Z2167,Z3337⟩,⟨Z470,Z1392,Z2377,Z3724⟩,⟨Z681,Z1590,Z2633,Z3954⟩,⟨Z894,Z1857,(R u121 Z2932 121),Z4035⟩⟩,⟨⟨⟨Z266,Z4152,Z266,Z266⟩,(R u71 Z1174 71),Z2222,Z3432⟩,⟨Z515,Z1475,Z2427,Z3854⟩,⟨(R u71 Z739 71),Z1638,(R u60 (R u52 Z2658 52) 60),Z3974⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),(R u121 Z3038 121),Z4066⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1242 57),(R u37 Z2291 37),Z3570⟩,⟨(R (R Z572 u28 28) u44 44),Z1511,(R Z2484 u128 128),Z3906⟩,⟨Z788,(R u101 (R u65 Z1704 65) 101),(R Z2748 u125 125),Z3994⟩,⟨(R u52 Z989 52),(R u101 (R u71 Z1988 71) 101),(R (R Z3207 u125 125) u128 128),Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398613 ok2398613)
