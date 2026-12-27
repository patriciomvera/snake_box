import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125359358771296) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 1777753) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 104465954168998) (lf 8265145767599913156766) (lf 3359103)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 7181459499) (lf 100066832859176)) (node (lf 2886000675) (lf 8560262138234951729288) (lf 16980484317) (lf 123157785346106))) (node (node (lf 11074084997) (lf 4228259887) (lf 123709622509781) (lf 3195205)) (node (lf 86321931657363) (lf 1531963) (lf 106993846205060452603936802) (lf 14228185172)) (node (lf 85837127663781805736280084) (lf 106115691421881) (lf 1135037413527748780) (lf 12483657786)) (node (lf 125905692565667) (lf 15906513101) (lf 1024065) (lf 12885819456))) (node (node (lf 40134926016521) (lf 1450033) (lf 1810525) (lf 3490135)) (node (lf 30238650343447) (lf 68723570860061) (lf 108203214782563847118798886) (lf 100065759117336)) (node (lf 12819112095) (lf 1613893) (lf 1007699) (lf 13087703092)) (node (lf 96218610196643) (lf 114912724066449) (lf 3547567) (lf 13422420040))) (node (node (lf 1302673) (lf 1387141674136125476) (lf 139103322218653) (lf 3457383)) (node (lf 1253401) (lf 139101174472877) (lf 57731273269289) (lf 98966515908636)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 8523800631) (lf 12214460470)) (node (lf 92919941079177) (lf 121510330671253) (lf 3408153) (lf 16913129596)))) (node (node (node (node (lf 1597573) (lf 139653010145376) (lf 1597573) (lf 1597573)) (lf 97318390292621) (lf 48934106603545) (lf 3522869)) (node (lf 84672462880915) (lf 104465886920854) (lf 53332690051105) (lf 10470088732)) (node (lf 50031738724379) (lf 105015911309471) (lf 130857723322538) (lf 109962437656616)) (node (lf 93469629776035) (lf 1695949) (lf 115457101795695841518534718) (lf 138550948364346))) (node (node (lf 13221798021) (lf 4228243495) (lf 119311441666201) (lf 3195211)) (node (lf 117108525670547) (lf 94905178124558541550600218) (lf 57731139018789) (lf 15301640199)) (node (lf 121506840682651) (lf 106115557171377) (lf 140203773485287) (lf 1409103)) (node (lf 125906229469349) (lf 13758931085) (lf 14167666970339222224960) (lf 1597519))) (node (node (lf 92919001325701) (lf 106114751783081) (lf 68725718556701) (lf 3277151)) (node (lf 84023517438318590189256710) (lf 68723570810909) (lf 130857454854342) (lf 13087473688)) (node (lf 12819095703) (lf 97926681079912863791333380) (lf 679987) (lf 116560312827956)) (node (lf 127005338443943) (lf 1008921229322190992) (lf 3326217) (lf 125357748158536))) (node (node (lf 1187857) (lf 1387141674136010772) (lf 9298167940976811344028) (lf 3285391)) (node (lf 10330573011789929414664) (lf 9298010295745849426076) (lf 7047258153) (lf 13087506460)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 974953) (lf 123157516910646)) (node (lf 101716705222821) (lf 48934106488855) (lf 3522845) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 139653278580836) (lf 1597587) (lf 1597587)) (lf 130304812884109) (lf 6510288981) (lf 3506487)) (node (lf 46732801122323) (lf 106115288719513) (lf 123710025179297) (lf 12214255623)) (node (lf 102814874558611) (lf 140200551833775) (lf 130307900350637) (lf 123156577386536)) (node (lf 55528894275619) (lf 1794243) (lf 140203706269886) (lf 109964048269376))) (node (node (lf 581639) (lf 16040468655) (lf 123709622395033) (lf 3375445)) (node (lf 99516071190661) (lf 103366643761306) (lf 15369543845) (lf 1106032)) (node (lf 8117414157133615939724) (lf 869299194036617376) (lf 1076488969238724782) (lf 15302230116)) (node (lf 8412526037914533249156) (lf 647239) (lf 3252619) (lf 15033983072))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 123709890977949) (lf 3228003)) (node (lf 118208171548823) (lf 139101174472891) (lf 1908841) (lf 117657945423896)) (node (lf 1318945) (lf 117111478853765) (lf 2072757) (lf 126455917625396)) (node (lf 1384489) (lf 1744981) (lf 3244303) (lf 139651399532616))) (node (node (lf 9731940489) (lf 34638307581975) (lf 105784551419033653416149022) (lf 3391859)) (node (lf 88520954929289) (lf 69823216705591) (lf 7047028777) (lf 117658213859356)) (node (lf 106113677893777) (lf 57729259970569) (lf 8523833451) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 103367511405016791359471638) (lf 3309863) (lf 138552693194836)))) (node (node (node (node (lf 2483101701) (lf 16912449648) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486540) (lf 5973385241) (lf 3277119)) (node (lf 29139004465157) (lf 101716973658265) (lf 1013431976446263456) (lf 12886007872)) (node (lf 981871590655615122) (lf 9371806279240076607646) (lf 139104127393965) (lf 138549740404776)) (node (lf 95119098552483) (lf 6241755205) (lf 1040449) (lf 117660629778496))) (node (node (lf 1630343) (lf 12819226791) (lf 14967087323) (lf 3490133)) (node (lf 7822230218758660702340) (lf 35738222026781) (lf 61029942616103) (lf 17046757502)) (node (lf 2080595991) (lf 680003) (lf 7584194609) (lf 17047060606)) (node (lf 30239724216359) (lf 1695943) (lf 3350935) (lf 1597552))) (node (node (lf 95118293082253) (lf 3959873587) (lf 139103322218709) (lf 3506533)) (node (lf 118209782210711) (lf 139100906021021) (lf 57731273498665) (lf 10201464856)) (node (lf 53328528777241) (lf 8412670172895966150788) (lf 1040503) (lf 102266795671606)) (node (lf 10920940892388331929608) (lf 12544182333624451366932) (lf 3358995) (lf 15301640271))) (node (node (lf 11879587985) (lf 11437512780695877238806) (lf 140202833862815) (lf 3187075)) (node (lf 7969714099905612644488) (lf 106115691405471) (lf 128108474212521) (lf 138548935098396)) (node (lf 123705863905425) (lf 128107668971721) (lf 8255135803) (lf 109963645616186)) (node (lf 8560118009301034107016) (lf 122060287959190) (lf 3522857) (lf 126458199326806))))) (node (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 102816082649251) (lf 53332287348821) (lf 3424565)) (node (lf 10134659219) (lf 104465954168982) (lf 9371954918371161129118) (lf 3383707)) (node (lf 1269787) (lf 140200686117039) (lf 16040960235) (lf 102265856147496)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 16980353213) (lf 125356808634426))) (node (node (lf 11074117765) (lf 7449485359) (lf 119311441764505) (lf 3211591)) (node (lf 99516071190675) (lf 94902964506261946789871642) (lf 1876069) (lf 14362001415)) (node (lf 85837127663781805736230924) (lf 106115691421873) (lf 1957999) (lf 12886310976)) (node (lf 99517413531813) (lf 14027432077) (lf 925793) (lf 138551351017536))) (node (node (lf 79791760533807327459983364) (lf 11216124835161333678096) (lf 51133398294557) (lf 3539287)) (node (lf 47832447000599) (lf 35738221977629) (lf 108203214755541699262988326) (lf 102264782405656)) (node (lf 10671579287) (lf 55531042054213) (lf 1007667) (lf 109963242962996)) (node (lf 100616656707747) (lf 123709085556881) (lf 3178761) (lf 116561655005256))) (node (node (lf 1433745) (lf 1387141674136125460) (lf 121510330736797) (lf 3539303)) (node (lf 48929945346069) (lf 139101174472861) (lf 7584161893) (lf 100066027552796)) (node (lf 123705863954589) (lf 127008023060679) (lf 7986798679) (lf 13893025846)) (node (lf 128104447402149) (lf 990910679573102740) (lf 3490073) (lf 17046683727)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 130304007577771) (lf 6510288983) (lf 3359031)) (node (lf 1220629) (lf 106115288719541) (lf 123710025212113) (lf 11275395112)) (node (lf 87421711769747) (lf 140200551866551) (lf 1941613) (lf 11274936360)) (node (lf 1351717) (lf 1794253) (lf 17114710238) (lf 139650460008506))) (node (node (lf 73735) (lf 7449600047) (lf 123709622493385) (lf 3244363)) (node (lf 86321931657349) (lf 104466222637226) (lf 13134568226422340206660) (lf 15301927012)) (node (lf 121508719730837) (lf 869299194305118384) (lf 140203773485231) (lf 14228488276)) (node (lf 125905424130181) (lf 15906611405) (lf 3162371) (lf 14227767363))) (node (node (lf 92919001391241) (lf 106114751766697) (lf 105181121531399715726917660) (lf 3293535)) (node (lf 100615582834835) (lf 106115557187765) (lf 130857454854310) (lf 109961363914776)) (node (lf 14966579351) (lf 125907840344261) (lf 13651140118577370775602) (lf 117659824472116)) (node (lf 127005875314855) (lf 5839167571) (lf 3244301) (lf 126457259802696))) (node (node (lf 1140957193) (lf 103915996881045) (lf 9298154428528259072156) (lf 3309935)) (node (lf 10330573015638421438472) (lf 1564735) (lf 57731139051561) (lf 109961632350236)) (node (lf 88521223381137) (lf 1646665) (lf 974937) (lf 125356540198966)) (node (lf 97318121808009) (lf 52232641470487) (lf 3178785) (lf 125358553464916)))) (node (node (node (node (lf 1597603) (lf 15435956326) (lf 1597603) (lf 1597603)) (lf 6936768500368374268044) (lf 53332287332377) (lf 3522871)) (node (lf 29139004497941) (lf 101717107875993) (lf 1013431976714764496) (lf 12214919222)) (node (lf 120407060603027) (lf 140200551833759) (lf 139104127639725) (lf 125355600674856)) (node (lf 55528894308389) (lf 1925315) (lf 1040509) (lf 12885549120))) (node (node (lf 1122439) (lf 11745452199) (lf 6376104027) (lf 3391829)) (node (lf 117108257235077) (lf 104466155389082) (lf 1062977070777794724) (lf 16912449543)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 1144045712696787118) (lf 15436447846)) (node (lf 8412526040113556504708) (lf 778319) (lf 3285391) (lf 15301640259))) (node (node (lf 7379382255801213173892) (lf 797232803100295312) (lf 121510733455517) (lf 3375461)) (node (lf 118209782161559) (lf 103916399665325) (lf 62129454243941) (lf 123155503644696)) (node (lf 18144022470681) (lf 125907571875973) (lf 1876181) (lf 12080513076)) (node (lf 22542605918217) (lf 46734814781461) (lf 3260687) (lf 14227767375))) (node (node (lf 14026940557) (lf 11437260579116744491030) (lf 123710025195735) (lf 3539315)) (node (lf 119307817394327) (lf 96114251527134608856825886) (lf 128108608659657) (lf 123155772080156)) (node (lf 123705863938193) (lf 99135754527523827993837576) (lf 8523833435) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 103367511432038939215052822) (lf 3375401) (lf 139652204838996)))) (node (node (node (node (lf 4630585349) (lf 17046683760) (lf 4630585349) (lf 4630585349)) (lf 8707709974640019669132) (lf 6510288969) (lf 3350935)) (node (lf 46731190509573) (lf 106115288604825) (lf 1013430876934635680) (lf 13422878792)) (node (lf 981886983952629915) (lf 1581121) (lf 1135037413930598604) (lf 139649252048936)) (node (lf 99517145063587) (lf 7315497029) (lf 8523751521) (lf 123158187999296))) (node (node (lf 1122313) (lf 16040452263) (lf 14832853147) (lf 3539285)) (node (lf 7822230220957683957892) (lf 68723839311931) (lf 57731273252903) (lf 92369177608216)) (node (lf 4228112407) (lf 811075) (lf 974947) (lf 100067638165556)) (node (lf 56628540153895) (lf 1827023) (lf 3449251) (lf 16912449603))) (node (node (lf 95118293049477) (lf 3691405347) (lf 123709890928797) (lf 3539301)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 7584161895) (lf 138548666662936)) (node (lf 87046201075363972919820304) (lf 1630279) (lf 974951) (lf 105565330604086)) (node (lf 10920940892388331913224) (lf 12544200348022960848916) (lf 3277079) (lf 917583))) (node (node (lf 14027071633) (lf 11437512784544503480342) (lf 140202699612375) (lf 3219847)) (node (lf 7969822190145161576596) (lf 140200686117051) (lf 128108541542600) (lf 139648446742556)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 2072701) (lf 13893058618)) (node (lf 1342130966160039970) (lf 118761685827734) (lf 3309867) (lf 14362214486))))) (node (node (node (node (node (lf 1204357) (lf 15033303136) (lf 1204357) (lf 1204357)) (lf 1053937981860438178) (lf 48934106603593) (lf 3473717)) (node (lf 10403094675) (lf 101167352037526) (lf 9371950412022486253726) (lf 3277185)) (node (lf 32437673631771) (lf 140200686117023) (lf 15906726059) (lf 105564391079976)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 139104060407996) (lf 126456320278586))) (node (node (lf 13221601413) (lf 3154468903) (lf 123709622509769) (lf 3342663)) (node (lf 117108257235091) (lf 94905178124558541550665770) (lf 57731139264581) (lf 14362402902)) (node (lf 88521223397525) (lf 106115691389105) (lf 110620845065368920025317422) (lf 1597612)) (node (lf 95119098552453) (lf 14832738501) (lf 925761) (lf 139650862661696))) (node (node (lf 79791760605864921497911300) (lf 97318524526761) (lf 53332555767885) (lf 3359067)) (node (lf 47832446984211) (lf 68723839311925) (lf 108203214782563847118569510) (lf 105563317338136)) (node (lf 12819095707) (lf 55531042086981) (lf 811091) (lf 12080242740)) (node (lf 127004935774371) (lf 123709085524113) (lf 3211529) (lf 117661166649416))) (node (node (lf 1433759) (lf 1387137825643986964) (lf 139103053652125) (lf 3195245)) (node (lf 48929945346057) (lf 103915996946589) (lf 62129454227497) (lf 102265050841116)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 7986798647) (lf 116560447045686)) (node (lf 101716168335497) (lf 1761367) (lf 3522841) (lf 17047347326)))) (node (node (node (node (lf 1335431) (lf 15301738596) (lf 1335431) (lf 1335431)) (lf 103915460059277) (lf 5973401673) (lf 3408183)) (node (lf 46730922074131) (lf 101717107974313) (lf 123710025212065) (lf 1409159)) (node (lf 102815008792731) (lf 140200551866543) (lf 68726792478821) (lf 116559507521576)) (node (lf 29139809902627) (lf 1925325) (lf 17114710206) (lf 12885450816))) (node (node (lf 188423) (lf 11879702695) (lf 123709622493337) (lf 3260747)) (node (lf 99516339658901) (lf 104466222637210) (lf 13134568226422340206628) (lf 15436144742)) (node (lf 6936696433977169445004) (lf 869299194305118368) (lf 140203773452463) (lf 14362706006)) (node (lf 99517413499013) (lf 14832738445) (lf 3195139) (lf 14228676692))) (node (node (lf 110511187435657) (lf 97318390276241) (lf 123709890978005) (lf 3318163)) (node (lf 118207768879251) (lf 106115557187757) (lf 127558852591782) (lf 10201194520)) (node (lf 14966841503) (lf 112713432342661) (lf 2072805) (lf 123157382692916)) (node (lf 127005875364007) (lf 6107603027) (lf 3162383) (lf 13422690376))) (node (node (lf 2214731785) (lf 846777897163456660) (lf 9298167940976408625308) (lf 3482023)) (node (lf 88520954929301) (lf 34638576148527) (lf 7584161865) (lf 13892812828)) (node (lf 106113677893785) (lf 40136939708425) (lf 7919698008) (lf 126456051843126)) (node (lf 128104984289445) (lf 103367511432038939215151174) (lf 3277089) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 138553901154406) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 5973385289) (lf 3359035)) (node (lf 46731190542357) (lf 106115288703145) (lf 1013431976714764448) (lf 12483354682)) (node (lf 120409073885339) (lf 7084410014100092207262) (lf 139104127590573) (lf 126455112319016)) (node (lf 55528088969221) (lf 1925339) (lf 1040497) (lf 13893107776))) (node (node (lf 1237127) (lf 12819226795) (lf 6376087579) (lf 3424597)) (node (lf 99516339626117) (lf 1548349) (lf 1892455) (lf 16912539772)) (node (lf 2214846487) (lf 565315) (lf 62129856946225) (lf 1409136)) (node (lf 1368103) (lf 909391) (lf 3293443) (lf 15302418532))) (node (node (lf 1155085) (lf 3691421747) (lf 139103053766813) (lf 3391845)) (node (lf 100615985488019) (lf 103916399599773) (lf 7047274597) (lf 125354526933016)) (node (lf 18143888220177) (lf 7822338331541218279556) (lf 1876149) (lf 138550545711156)) (node (lf 10920940892388331929636) (lf 48933972254741) (lf 3293455) (lf 14228774996))) (node (node (lf 10805715081) (lf 11437512784544503578662) (lf 140202833862875) (lf 3252619)) (node (lf 119309428007061) (lf 106115691405495) (lf 128108608659625) (lf 125354795368476)) (node (lf 123708011454621) (lf 128107132035269) (lf 8523833403) (lf 105565599039546)) (node (lf 8560118005452542083208) (lf 122060287959238) (lf 3408169) (lf 123159664394326)))) (node (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 6510288921) (lf 3547567)) (node (lf 46732801187861) (lf 833265998702641304) (lf 6913040483) (lf 1105999)) (node (lf 981886983952621714) (lf 4362592317) (lf 1135037413930598572) (lf 12081004596)) (node (lf 125905424130211) (lf 14027432133) (lf 1024113) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 16040583343) (lf 14967070875) (lf 3359063)) (node (lf 1237015) (lf 33539064504349) (lf 56631493189671) (lf 11543969816)) (node (lf 6375858207) (lf 1614019) (lf 974931) (lf 102266661453876)) (node (lf 30239724199971) (lf 1958095) (lf 3482023) (lf 16913031292))) (node (node (lf 112711552966797) (lf 3691405331) (lf 139103322218701) (lf 3359079)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 7047274569) (lf 139648178307096)) (node (lf 87046201075363972919787536) (lf 56630687899719) (lf 974935) (lf 13087719478)) (node (lf 97318121824421) (lf 12544200349672429617172) (lf 3293463) (lf 1695856))) (node (node (lf 14027202705) (lf 105015642742935) (lf 140202699612319) (lf 3416479)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 7449976939) (lf 11544100904)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 68727732019261) (lf 116560715481146)) (node (lf 102816082665643) (lf 999917878962077846) (lf 3178801) (lf 138552827412566))))) (node (node (node (node (node (lf 1335429) (lf 138553498501216) (lf 1335429) (lf 1335429)) (lf 1053944579064422562) (lf 5973401685) (lf 3506485)) (node (lf 10403111059) (lf 855785096552431766) (lf 1843297) (lf 10201653272)) (node (lf 32437539397651) (lf 105015911309487) (lf 16040943787) (lf 13087604776)) (node (lf 11476983971) (lf 12175328519692063703106) (lf 2089087) (lf 12483166266))) (node (node (lf 11074183301) (lf 7449468971) (lf 123709622509721) (lf 3490121)) (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 59930430971973) (lf 15033491552)) (node (lf 88521223397517) (lf 106115691389089) (lf 110621361578709332567638062) (lf 13423181896)) (node (lf 125905692598437) (lf 15906480325) (lf 794689) (lf 13423370312))) (node (node (lf 92918464454789) (lf 106114751783085) (lf 53332555767837) (lf 3277149)) (node (lf 47832447049751) (lf 68723839311901) (lf 131407143297191) (lf 10201096216)) (node (lf 14966579355) (lf 55531042021381) (lf 811059) (lf 13893009460)) (node (lf 100617059377319) (lf 941365585509941392) (lf 3227913) (lf 123158724870216))) (node (node (lf 927837191354318982) (lf 11363464594523139899412) (lf 8265136760400524181660) (lf 3211631)) (node (lf 10330573015638421454868) (lf 139100905906333) (lf 7047258185) (lf 105563585773596)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 7986667575) (lf 117659958689846)) (node (lf 128105521160359) (lf 48934106587207) (lf 3490077) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 138553766936676) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 5973401625) (lf 3473719)) (node (lf 29139004465171) (lf 106115288719529) (lf 123710025179345) (lf 12080701492)) (node (lf 120407194837147) (lf 140200551866527) (lf 13429788193594314408012) (lf 117659019165736)) (node (lf 55528088969251) (lf 1794255) (lf 17114579134) (lf 13087801408))) (node (node (lf 319495) (lf 12819243183) (lf 119311307448473) (lf 3342667)) (node (lf 117108525703317) (lf 855787295844155546) (lf 13134550210374361710628) (lf 917511)) (node (lf 8117414157133615939732) (lf 869299194305052832) (lf 1144045712696983758) (lf 15033794656)) (node (lf 125905692565637) (lf 15906480269) (lf 3227907) (lf 14362894422))) (node (node (lf 110512261177481) (lf 106114751766673) (lf 139103322218715) (lf 3514795)) (node (lf 100615985504407) (lf 106115557187741) (lf 130857387475110) (lf 116558433779736)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 2072789) (lf 125356405981236)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 3211535) (lf 138551887888456))) (node (node (lf 3288473609) (lf 1499191) (lf 1826911) (lf 3359091)) (node (lf 119307280507029) (lf 34638576148511) (lf 7584161833) (lf 116558702215196)) (node (lf 123705863938201) (lf 57729259986953) (lf 8389615675) (lf 12214730806)) (node (lf 128105521160357) (lf 103367511432038939215151126) (lf 3162407) (lf 14227996756)))) (node (node (node (node (lf 1409359877) (lf 139653412798566) (lf 1409359877) (lf 1409359877)) (lf 8707655931444491223180) (lf 48933972287513) (lf 3391803)) (node (lf 46732801155093) (lf 106115288703129) (lf 1013431976714698912) (lf 12885426183)) (node (lf 120409073901723) (lf 9371810785588483047582) (lf 130307497500845) (lf 11275206696)) (node (lf 55528894275589) (lf 1053962173398220994) (lf 1040481) (lf 116561118134336))) (node (node (lf 1368199) (lf 16040452267) (lf 104576584825608357357961242) (lf 3473749)) (node (lf 117110136348821) (lf 35738222026805) (lf 57731273482311) (lf 17046683655)) (node (lf 4228128799) (lf 581699) (lf 7584210993) (lf 16912842876)) (node (lf 30239321546787) (lf 1712335) (lf 3318163) (lf 917571))) (node (node (lf 1207006482650996740) (lf 3959857203) (lf 123709890928845) (lf 3457381)) (node (lf 118209782145171) (lf 139100906021037) (lf 57731273498697) (lf 126454038577176)) (node (lf 35736342732825) (lf 8412634141899923931268) (lf 1745077) (lf 139650057355316)) (node (lf 10920940888539839889416) (lf 12544200349672429731860) (lf 3326223) (lf 14362001487))) (node (node (lf 11879456905) (lf 11437512784544503578646) (lf 140202833862871) (lf 3449251)) (node (lf 6789122479188201341064) (lf 106115691405487) (lf 128108608430249) (lf 10469900316)) (node (lf 106113677861009) (lf 114912455598217) (lf 8255266875) (lf 13087752250)) (node (lf 8560118009301034123400) (lf 999917878962077846) (lf 3457321) (lf 125358687682646)))) (node (node (node (lf 10000343173) (lf 3288719399) (lf 5973286937) (lf 3178821)) (node (lf 46732801122309) (lf 864792845361676440) (lf 7181475939) (lf 14227767303)) (node (lf 1286173) (lf 4362592289) (lf 1067481769849749676) (lf 12215222326)) (node (lf 99517413499043) (lf 14832771277) (lf 1024097) (lf 126456722931776))) (node (node (lf 22541666230281) (lf 8781505959783715651750) (lf 122060556427418) (lf 3408215)) (node (lf 30238247673875) (lf 68723570860085) (lf 108203214782563847118798918) (lf 98966247473176)) (node (lf 10805829783) (lf 1630403) (lf 974899) (lf 105565196386356)) (node (lf 88859811084653856798556166) (lf 123709085556937) (lf 3514795) (lf 17047249022))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 123709890863261) (lf 3408231)) (node (lf 7896026205551422750854) (lf 106115557073053) (lf 7047274537) (lf 11544002588)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 974903) (lf 109963377180726)) (node (lf 101716168335525) (lf 121510599237829) (lf 3375385) (lf 16912449615))) (node (node (lf 7674638256168252833928) (lf 855785096552431766) (lf 140202699579551) (lf 3441021)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 7449960491) (lf 98967321215016)) (node (lf 2617548835) (lf 8560226109437932765320) (lf 14020088513050138345532) (lf 117660227125306)) (node (lf 102815948431523) (lf 122060220711062) (lf 3375413) (lf 139652339056726))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5c31886330c721a0c33e864f0c1618f42f08607121e09e445b80e701d20994114813d0032074c0368844870715ec1e8859f0b26167430087fb1036201449c86b10fba11044ae86d9129e126423784790706027437b82df1142013402c824f00fd228644c8067048e0cba1c1c95d0db20f2c35887dd04aa157c47e83d709a218c431c86830c9e18f430383ed04c620ec1ad82b50f0e0e0c02688a092bb0f2c2af8097018623f41eb84d10c6218cc341867d0c7a17841f880e906b600ec1c146018b3a1ac43ee859f100a164c40d8255088211dc212894702f605d436c86f7012e1804164826292731ac43ee83d10802101c20c87fb0db2253c4a3448b8d621f74245893892b7137c2b6495989de1e824abc36307e917de13285f703a90f4e2a283d3095d255606683f892a7069c259495187960f5a44ac2830502033c44a494f82da05ec234494d804e02ea4a5c14900cd23b62ac88ec92930bfc17e8066928f11dc24c8939878a24e24a2c4f1128710542b649418abe1db23e5c7cb09e2137438a47cb8f961c22437c25110dd24fe188831300cd24f61e284989277034c07f49399132163a416c38d105911b61e583f088d311b41c58468926f14fc29e89268c03106404b86070c9e18e41eb853d0ada13442128600926b00d401c83fe922f16743d046018932054404b86010c0e19f432785e10c72245c1ee803b06820e12499c507040924c60ff8188925f013c0fb492d80b205ac09945ab8cf216ac00045c78cea171a43dc28f10f524ae125832a925316c42f9492784c6212c1eb4925858a1e92317c62f070d248e209809701d524860c984e503b503ae075884d04c5247e12b82b704c5247612a82789237024c15e826290ef0a14141823910ed2466273856c922f025c075491580a20e02489c54107ad20ee15f883a922306d414248718a920f5a2fbc8710bed18d62bf863507ad243e061856704ed24361ae84c28bcb093c12380668b8317042f245cf8b9e017a485c84d01d5242624e84be920f051c08e45bd8b7a17da482c4e90ad9240e26a856c9203072c14048ff883215b247ec55d0ad9195e2b6853b0a7a12bc32b83d891f7035c14248f98abe1dca315c62b070d23de2af856c91eb19542fa48f381a60fea244c48901cd23c61a1886891df034c14148ed8ab6205a475c0d305260a0a474c4ed0ad9239e04b83d891cb156c20a88e389ba15b2470c7a511bf169440d43af85c605b42c283af0265237607881f08c5b070c14045b3870e16cc31648db83720bb413a45e38c9e178a10dc2d70402086a423c167108d2366069828491af20242d1881a91ab0d8c27984cc91a715940dd827491a300b40178278919f13640dd81d4919b06ec27081d691971a0c31e48c985ea0ab237ac17704a20a6c19846198ba619a430c46eb8dd61bdc27186f50b3a153437c48c788e60fd2462c0cf00cd1bbe0e584cc8dd7231c37588c50ded1bae37586fb0b2a1bda375c56d0dd61bc420386ef0dee16742a786f88dd71bac463c6f30b461bda375c4010dda1a2423b86f70b4a167437386f90b16163c11e830500ce05f424c8495078a116437548c58b2a1bec2ae855f0de21b8c23b85a50dce230e180858e8dd71bbc20a86ea918301e41188066917f095c15b8260917b127425648bb86d213dc1b248b98a0614cc11e8237055522de1e583ee916b15d415248b382da05bc3cd46358cfe19dc31a48b18ac20bc413b48af82f60cca456c8ab00ce043418482ac915707f418382aa8bcf11e42c745bf8b7e179a0a7c10d029d0c36186830f00cd22a623b858e914f07fc158487d85ee21f2452c5990df52286450806691470c2c14148a183fa0c34155489f8b4e1694402489d856e1c8244dc32d11330c0c1828066912f07dc0c181f8912b071c033489390960f6210ac1ff042922461628736911f072c0fa488d8a9a2062445c36307f522260e18284910f09541324885893a1354257488386021632440c015067a0cfc1c0487f8abe095413a487d85f2019a32bc6570cda18da43dc1c710e921e611788778282019a43ac2fd04fd21ce12481c703ed21c62de86048bd317042f4486f8492019a32ac67d0ca906ce0fc81f7030606ca436c2fb0559177617d858e8b6f16dc2ee486b880e21a61e583d890cf0d8c26648658e6a092c3d04863885e029407e4861888e10441ee47ad8f5a00523bbc7770d2a005242fc79d02f6200242ec5510aae1fc242dc1470231216630586830bbd215e02f83870b9e19ec31446138b82184a340c6830d01215627a84ca90a7117c228839690a3103c3e246098b821822427c0e9109b180433e85e0909720f43034849880e1f12423c17900cd1f2e26f87ca8cdf19bc2a5484580be01142e686790b85210e2b284c10a8e09e22ebc059043916e602f85b90bad21060b4817d00cd20fe0c98260907b16fc31c483b84ae098a41cc21d043206141034837880215b241ac4070ad9197614a832a8b97194c2d8c6830cb916be341860a8243000402f85ad0cf6173a02bc1230242015c08385cb000216c42d748338cda195a418c25504c520be33e8632905b0e5423545bb8b76180a415c5a10f2120a633e8600904f05cc0b18066904b0b7c0ba832e87270e4c00a4823837613042a3827490431f9c20587e8903f207c40584db1019207e27184d51025) (ReplayFast.packedGroup 6 0x1eb62ea86048f1f127426c84ac8e8f1d1c3c747638a0614c2339c7630026002400886728bbf232c2ef44138826025422383d6846308c429847a98b1608f42c7421780e6085a3d3c565037613643d3448981860f2c20985ff0c0e232c2f1883d09111e9e24e84c2891319bc24483d68d4305140a6843e879f1a84132403d807a075a040c3cf017e02023c7c01300220024336477b80260044004867089ff025c131400189fe00042fd81fa8ca3004c00886508d07004c341475d921e19bc175846f0b1d1d06308862707e1094e03082528ac3158413a44c98a521322392c80109d21c42383c143010e037a374c5290a111b261f18085055919d633a840f0cc11a9e12a868704c61a86414860c8d3b1a7442886ca8d3b103420f86d08d370c2c159468d86160aaa023c04700fd1a261668247049e21f4033810d055d1a1e12a82768d07004433243fd8ef60ff233ec2d5115919be2b3866e802b1ac400a467b8d4e19ea33cc6b50cf119d634386748ce71a4c33946718d3219c2336c68f0cd9199635087ac8cc31a9433246518d121982327c6ab0ca1193635c864e8c971a2c32646458d1a192a30dc69b0c890ee61dc88ba872f1a7430d433f80720cfa1b4c3b906d10d961dc836486cf0ee41b3436187620d821afc3b106bd0d8619b836086bf0cdc1af401380260e5a004c009072d00460088396802b1ee400a467b8f62005233cc7bd002919d636480148ce71d7400a46718f1e0052336c741002919963d780148cc31ba400a46518f6a0052327c7bf0029193638380148c971c9400a46458f4e005230dc7a900290e461c88014867f0cfc00a433d867a00522e4c61b0b91017e326805e8003193400046418c9a192a250c675094116b633d85ac8c4319ec332461d8cf618822e6c6790b9917be33c85ee8bf318742fc45d18cfa174230bc67d0c2d189e32786408bb3193c31345d58cda198221bc683086d020634180808a9719cc2a545d18ce2152a250c651094110de322843681031764040405f8baa017a2e6c5cd00bd16d62e8805e800316d40004895852622521c3c3b5070d254e20388fc91730ef445c484580562112337c4090cdd0ebe23283ae918313d44a9421b8a26086a45ec4d5117922ee19f88ba916309644584873851e21ca0dfc02f037d128619d84a08a4f0ed42934349866a0d22238c3b308e101160158044808700ac021436180620d821afc03106bd032601680c8878f0ef44604355867a0d52029c03300a50ede1db83c687930edc1e440db806a036a06fc03501bd14c61de8530839f00dc0e7482192c22082241c3bb09050d5e19e83568a5f0ef42974533877a14ca242c3bb090912061dd848086d30cfc1b44365867e0d921b3c33f06cd037601a80dc926708dc499494f878a019a49bc49d0981245623b849490f30d8c264466f8796030c1f7466786c624522edc5db0ba7174c02f4629820604c22d6c5ad0001185627484ef1019180634186148bcf01e443c452581ae0a0a234c6830cdd0e260ff82aa870f0e1c29286290cf6199a09ec603027a0f442bd896b08d20e2448b8601048e093c4bb85e68c73101c20c86d081b3036414146018af60f4423489710c0212342c788528c0315ec1e8894f12e2257c4b7859d071211a42208331051e214c4b9846b073e25d43c386d90e2e1ac412b809704c624dc303856d0c9e13c431c87cd07ae18041e587fa92eb10042038419093211dc36849738872163a438c87104c5257e1c48469059a0cbc4af8973108211ac0fe83ab075a08624b9c035006e0a224a7c57b07a2253c14889710661214e2ce885292d704f44b5891712ea091c127897712e6179e2ce86b100ce164c2f3881a92f7034c1fb4979806a00dc13f4977860225dc4b9894892ef164c35c497592e220924b9c59d0fb925c62ce830110a7164c40d46778b3e2012305c1931019180e2ce8734827b167409e45e18a06163209ec73512d604f42ce8593122e17843b784410abe0954429896f0f0e1f3437b856f082a02743058263101a180c30386770c9e19fc31c856d0afe0f7426884f10a160d044a9871692df0b2415f86e490a715ec1e8838910a6091c12786b1103621044b74853859a206c17d832f091a163a2f0c7dd0ede1f342af85e1049625ca2f0c6b105be05d41998825082a25c4220897505361e1c3dc86d910360afc42980971132178402c880d0a22069c10e49758abe25ce4a2871692e325c41de83bb0fca0bec2c8497182ea25c412786b112de206a4b8c82505f6206a4b7c2fb059a25b62f388a092d7167c4b4c59d1009259e278856c8bd717ac02f4695882a10443e345eb8b9a19e42f5431980c6018418c46698a52163230cc3bb076e12621fec6950c021dfa1c7c36307f90e261c4838f08d50bce179861900bd174e33485d291f3156447c496588221064369496384aa234a4b0c411080e1fd24afc43b055925762ae855f0ecd0d6619e8358928f0bac1974939859a0bec197413d8b3a1dbc2ce8735027a245a31ec11f08d518ce04e89268c170b2404e85e08c0310944a345e184aa157c13186030c0e19dc327867f0c7215b41eb83dd0a82129c2bf448b85360cca1c1c55f120904f62c9859d0b3e206c402848b0af616742cf85931036201449c86af0fb609542af836b088218043fd83cb070610c436c80970186)) (q (ReplayFast.packedGroup 6 0x206432c858504321184344889f0f4127962d285950f46272c40e49e38b42245a4f0c5a10e7d277e2ca881893bb0b143ad405d85aa01741c44931838a24c2305c7170c161d4a4edc9d7103127662d287a293af16843d049d5900e274e2d18818862f1e8c11ac5a51031083e12a890e80bb07fc00688a705aa017402c801310fa0c3415881450cfa0c5c11a823d041e14224e8c5190a26004a272c4d909ca204a2b0c2f10ac1229e16a8115114d273e04b83d6939b16743b749cb85f60aaa4e4c2f7055d252e02d821c8cd7017c33545058a0a0aaa03bc03306660cb411780771295271e2d2876e937f0a44141499188ee109c24a4931833224c2485c193093a09542b281bb04f2183430786550b7a175448584ae8f7b136424e85650376110c3d684c28a43111c04e83cb0806249a219c115087d02363de843281030234040451d8a3a0e342904433876610ca485c4e112150dce2b1837292e70e544b94121805e0482411c5651045260e2b3897c929f15944c147b1813e1ec230cc619129d04262bc810892370a3c4c84857800e215a0abc2c302ad21de01b88768ca313d43284021851e008211dc4f304751cee12b891a8103097404045d785be175a28ac4070a291966289873a877300e41dc436980720da21b3c03906cd18de3f28009137d0f3e12a8097079e09e22a5c90f0c26152a2ecc1fd05550f6624e83cb06ba10141a184c30c6e0f621b9c40506ba0f2c24e84d7068612bc32986591196176441e83f106e60f6405e803b011603f24e2c2010561270e030804b01be03fa4e0c44d08ae004a4dfc7e50026004432649bd873a0eda029c1cb00a526ee17a82809373072c433c4f710cd26464dc89911291014e27a84cc804321cc0e3824900a600840f9436580720d92029c06300a621ca06cc94901b2019a183c1c7060e0a02495c2e1125526e6195832d0492266206bc0d707fd243626b849d1219172e2e584be936f0ccc19583031331134e1c684d2806f00d401b8284936b071c188828081b7072c1424087810e036a269c39508cd0b9624e84d30959050e172826c81b7050c06d49b188ea163a00fc0fb003e03fa4d6c44912e1151e20b84eb0a8d06c6002800f036107d60f9807703e9269e04e80930d9d1bb616482c30f4519460d5819d067e13321dec6ed0ca108e62d18595101108d611a823903110eee1de83bb0b15266e4cd827887fb0ff44d640ef81de0a123bec29b04a209244a48067050f033c14347798196218a361c0d308460fea1fec9a50eea26ac1fe8779134e1b0a3bcc9a50eea26ac3bc89b10efa15b24d8c4e30f0d26ae4d08788934f1c84457c29b05c2092c45747038a16269a1fec9a50eea1c0c27489ab0f021de41fe856c934f11042c243fd87fa1b0c4d087890efb10644d347798aba157c2ac877f0eb217f43c543fd8e060ff43bc89b10efa26844d9c54f0f1126c60c984e9013a26be1a184150cad0ff61fe89ad8f0226ae2d1878687fb1e1c4d08789134a1dd40bd859507fa1e2a4d4c52d060616321fec4e9134a1dd42a783fd0ef9269e2a7877c911f0a4c44744c18526033c07f42238446087c26049a58b4a1e1a4d1c34310d526660b8816100cd08ee46a823b10f1122e0b6848a93270c04196832b13320f1a4b9c43912e6264c2c549a18b3a1e1a4cfc40d0ad92676087843e909f107c2b643fd92a60ff20dcc4090186095404b884f09fd04860dc81b70241266e0e980e8921715940dd88cd06da130a31bc5d50c6d055e0498157121609a24ccc13f0505151e1a18546932f13940c981d490af069402d821d0426141410345738202020c06f45718ae215ca1f6c3cb07d915ce2b98856932b02f41fb478f83261e3a41fc255107d264e1818530932305c44c7c2510665216613c885901d118fe1e583d707da20bc31f498d812e1a9a2a3c0970a8d262e23485fe93130fbc2ef80e6835f06840d7839285670acc15582cf0231261e16282bb0e7908161198204930b065c13247b18032006c4c2466f82220ab2313c90f0c4e19ba102c1870409151e0c987b10a8e15144c2c89304c91ec60c987b0930706ec46984c513031754307494f892a126c23c894e92ff113423a8494918b0a444a4828105060734462425b84b609742d6497d881e15b24bbc47707e925d616f8332847708ec0e7496f85b625ba313c6270c2121a6204886892db22644b64971881225423e3c7c706c61fd22ebc24f0bad25be1968333049e2262255c49f095525ae3e687fb11aa204a46dc25911b522b612c80c11159258615d82bf0e7d257e12c88d29223107c3e148d186020a0a45dc8d10d2117f618088a8848717f4121462f8a8215dc2bc83990c5d22de2aa880e915b0bbc13b47e185160c0414047d58fc2004c00480110cf11a0e3ea868290a3075c05e89108f7f1cd439dc5190c8f1f7400980090022005221bc4370e6914562ae88b68897157c39d44438326221a219c43307ae0f361cc83cc886f1454406439987ae0e641ec43cd8b66191c2254109879a04242218433086d1ef619c833507b110ce1e6843307ad17ae04b891e82b717ac0ad47b986720cec23441ad835a09b23cac2e10f291ed604280b88d07002434147b1895e196c32c8609107a09942a488e68f2b0ccc19682ff0bc91dee3ca877a8f5f055c37b465180121942209c84b0825) (ReplayFast.packedGroup 6 0x72c47d89b909ea194401081f501b125de212897692c310840ba845b1229086e10d855b0f3e25062d288128437086c2af89c70eb5244620c89108437086c4ab821b10cf168411a4417895a1ff21dcc4cf0772132a10dc4130396086c29e853f0a9e15ac433892509fe181c41e89410f22105c4c649418a7e13fc303883d0826072c433853d0a9a16944f249358016000c00685a5002924963cb85a50fdd15ae2ae856a8f0b16943fd456b8ff60c462d287988437086c188855b12810c4610d88ed141a235c2ad879f056e15ac3c2421b84360c442af89dc8623086c47c88d7082603842af83110eb611dc16182b70b161b8c38f87590a5211842e38519086619ca10dc8d708261564070821b124a0c44162856b861622a2162c25f0ad6258416287748ad7281c3d143118aba1e64162856a84370ad446b84130ab2038412f857b043615ac23b854f1152162c1858529126224d4188830b0cfa24fa498c9cf104f0b0c15b86e48cfb118441385850a9a125c1e1807d00e6147c099813110ae1ed210dc2b5090e1ae43d282c3056e1bec3ee87390f1624c433e8173049a01640988115022219340d2804704360f0c31b4a118b4e1e7a503c2b70f11273e3ba82bd0dcd15ae2ae856b0f31235e4e7855b13f2157c3b688d7140e104c147830112561cca506c55b0aba1fe24e7c9f911ae104c2af8a0d139e1da2506c55f141a283e2d1876e941b104c46b89cf13f128264ae89cf83960c0414782808ad715742ad895d0ff21ff40e5856a8de31bc440684e70f991dfe18582888de313b427187c88ad70b0c15b86f10efe0c2c2b5870185b20ab22b5c0870511104e2ac856b08261c6c2ae855f0e1e1c0418088a908261c442d1871693832704294858a9383115c21089c10012004419f83f48e4b1674406453b8b3a1fba256c59d0ff5104e2af856b0a7612b420983011399104e25684130a7622a42ce8a028a77214c256c4130ad61c944e7855d0abe28242af84ad08ee153c4548301060a0c0c3b587650d26151c42080670ebe0f142128498895b157429d853f0fee283c0c984e908ba153c3f3809704ca181441984ad141a1cb24bbc36312ed273e2b584130e4a156429e853b0a7e2074408819309d2153c3f98097083209943038605107a20cc4e784ad0882283439c47258e4a157c2ae854d1411283e2ae855b12ba1fe41808883136214a44ea4a098ee217f43fe49d58012004400986608e4b15642b4c54d1039104e29e853f13aa025c20c85690826167c37984490592249a209c9d50832025c2b5853d0a7614fc5048413100e2004392819304ca181c302883d1066273c25684410e5e28362858a0b85c21612209ca090ad2275404b825f0a7a14fc2d1860b0dee104c132470380220024009867a8ad315a44b4859f0ad315a450489d50832025c2b5853d0a7614fc40388010e4a0b8c0c987028ad3274c50489d50832025c2b5825f0a7a14ec29f82e30b4615a4406860b0e0709943038605107a20cc4e7870309592826504854d100d28262a689d291af156446b4a07940e20524eac9d50fd2168c3f74a078b3e200a4eac9d512d2167c4eac54f13a9231e2d188128ad715ac32bc7050b4a1c5a2b5c56b13f227cc32b895712d61e5c2ae879908ee156c3cf858b0a52231c3c88547131b15343ce48c786c61094463877b08ba0efc249496b8a9e255e48b87a28caf168432b4851884a255a32bca070b4a0f4432b888d1319195e4f989f90b4a157c2ae855b140625ac4fc89f308ee22a42c5823d13f210944f9847701c2097c14f8a070b4a025c2af855b10261dbc30a880d0c160d8c1c783130cae00d41a0806710a20f1401d837c92d7109423b88a906d6204c3b7896b04fa0e3a503c5a10b4a2064502c54f0fdd280e2ae87fa93f327e4500c89f0f350d461a883e293ff169c4fec59f0f4527ee009861a93f3169c4fbc5a30f4127d627884ef0f9927ce2ac87a50ab2237a4f8c36707e9279640684170f99264e4c988828fbb202423086fa882f105c3ee41cf839e279202ec1cf00b901de0e7807690df073c43749b7839e26da4e0c1cf13811df60e7877c81b3073c06c491b839e246a4ccc1cf133125b60e7896c92df073c4b748c5839e23123cac1cf0f2900260e780088023073c00845e5839e1792009c1cf002525260e789488bcf073c2f3493f839e24fa450c1cf11410c360e7830c9133073c44c4895839e225243bc1cf10ed211e0e788469083073c420489b839e226a33ec1cf0cf921f60e7887c80cf073c0334827839e209a4eec9dd0ee127be096813308760472448c8910e4527b637686f9058a1b9a492c925103927ae20b84ff10961f72428c53f04ca181c30285e30b7a2144074498d901a26343e648f591ea12ba4c6c5470fdd1f961a783e28fbb0d0c47343bb818626320e7c3bb0fca16543ee4187830e073a4f4c0cb0509171e23082d90b0916d602185c70b69279e0dd8272929706944a5456184b2158210fc21f03ad09760c981d6817f097405f827893cb119422a801293a3185438b484d8276039a13dc7eb012e1b52139c27b0a7e09ca02ec05d0b4221343d0859d00b9229e09e8796909b0b540ff89cb10a60172344c84d01cd170e32a878e8b5716ac2e1405d80ba07fc00688a705aa279c4f285a30b4a27442c2821908c21a243cd49e785aa))) (q (q (ReplayFast.packedGroup 6 0x1a6c42883808d37073420c85798de215b2283c5a51019140e2a88866891f02544d64445936219a432343d98cb21cd21e6c41912050eee25d856c8703207c2b643458aee15e41e6431f888a0d1218ec76f07761fea14fc23d06290a2612a82570eb1079e0a0831483cb137c4a940eb81d6166446f40eb863e0c7449484090796219c49e8097039a097c175831b01c213fc2d2876f0b1e16342378989017a227c00287870bd6095c2ff860701d6232c41e803b07da21a42b6835b06da0d0426883810f99001623c89b107ca0f4442688a30efe079c1b48813053e07940da81c70a620e3428385030d36171c08c80050a9a0d64406838107b21f320f3c2830512079c14f438186fe123c1c0493d90ce154448642378a0e08dc29849298f0a0bac454889e8df31be422f8806921b16943a9485b8766216a426c90d053e228a09bc137109913fe04b84ff0812244e061868890b70ec41f687d6838310f442d418983820622343c753056e1e1a1aac3a906a9118e2a8875284d3062c134435181261a9a059c0b306a10cf6014833c880b0274202445388c6114c343490d83960a22438c54d0aa21d3a2dbc5f10b6e03220dfc2590aea06fc2b0479b813a0b0c41845658aca2642273c4e7128508562b282148807100c3cd466789ee199a2a5c5670a9519ce0e68870858f0b1c339483985aa20e200fc003003d1a9e0e686a6921707342b6421589b20852372c5671219199e21486668777159c1dd44e189c2242a1ecc56307b10f3e0e683ce89af05e426b419f85a6067a343c2d5132915160e686868287121c0a14233875225da0c3c233030d0f6e2a283da8ce70c6c15d867312521b94056c29901590f362a083cc9073017441c48f1880e1fea476c4510865212e28b85110e8d10162028831109623c227fc25509fd02d6008800913f5029e37c80a7016920e609781330222016c00a41bf854a042e0c081be805700c4015802f11da076206ac0d50216022233cc04b0201135e218893c815b068c05643d989ae0f621ebc3cb080e0f5a05ac0b50df10d560128354816b02d433c46c7846e20e22efc46d0bbe03a21e6c3cd1225187628c877a868b0d141ee43398c3a0d2219ac339066a1eac47386c6828710744b286ce815b02b40a14909834609b244ec4d5121105fe0bf81be9127027c1a38893013e261216cc2d9113906b615581ad0561270605786ea835b051408c40b1816206b24dfc0d107ed265608889c5002126460dd84df098a210c1ad8994842b06ec49b419f833e08524a8c19512a1262e26c8963093a1834414865508860f54257490d837624324c3c09d106125fe016802f04e525de0128356882702ac209489d822a22724a8c347095d24a639b82bb0e41218e11c8804867f218c059833e911f072c27a8651111d21c612b887091db24a4262407581a603f407d807510ed1b8615c82b70dc1057e001804902be09140d281c703e122fe05580a10cf5057e02480ab02d603dc0af806682d7012c0b580f690e3262c45f453d905220bc4384033806614f244ec455025d04b64f78145025921d605180b10ce11e6e223809d12a11db61fe87828d831b043d285970f351b062d38599101119f644e871c8ce7261c1628754843702840558678839b086c2ad855f039a283447686d70eda19cc33e88028ce70734506855b0abe1db410d86d701a623b43398301137d19ce0e6855b142114fe18086f50a7d15ae37a847f88fe163a0e6c1cd0aba15ac43a86730d820c04454841691f31b6c368c59d0db11b06339856b039a21d418d855f04362574360877108ee109c0bd8915027a1d944bf89c08ce715ac0e688750abe086c368895d0d8211dc213817b0b16126424a8529073e113c33946d18ad621d40e6855d04360c0445486d1052205ec4bc87950e59235e39b82df0df121d62af821b10ea23e446b81cd0ad6258618080d3137d23e62ae8a030b461fd246bca0f0ed121d636985a30db117f6180829112f2264a2b5c21b0bfa15ac4fc842710e917f60e6855f0aba235c4fc85fd0f321d6c23b80d307f1211e2ce87a28bfb219c4fc88d7039a157c47c84770b1614a429685fd006a034c4238991089e117433948f98aba1e1246bc21b10eb1b1435cc5a50db107362ac88f904361b7435c855d0ffe034c46b89f3052205940e6887491af27cc2ac821b0dba23e414886b90e721e544e3477d83961df223fc47f00cd05960bb816500cd225623d858a904b03ec08080d10096019a3afc0090022004c32746fb8e5e144c381453f852614fa371c52d077119f606984270bfb11dc1fc453f806e24fc44a453d809a019a06dc29301b5007e024801f01fa179c01381f088270284338421b91ae086c2ad855f0df6104c50685fd0ed9104e2af841304361bec46b8a0908ee230c29e89cd0ee114f6070841311ae086c2af86fb141219f423b88c312ee1d7c29e853f0a9e15343b289eb0ed519f623b88c30cfa1dc415f82c90eb21c7c37182fb0496209233ec4771186258415a869304be162c45489a90a520bec44c87590cfa0af437149618a9e25843b882c90dc51bee2ac86fb138f20744dcc59d10351bee2ac86fb1237153c3f946fb8ab2104c10d88f9051e23b40e589bb0f1603842ae87ff0d7226e437d89c710221f4429e853f13d51bee35c82b5057a246c37d49c7851e) (ReplayFast.packedGroup 6 0xc4a443c78006179a1d5c003127d0e2600188a0861b000c18642d5800622620e0c003078d04960018840816f000c44d40af800621f2033c00300cd016e3d082fb0b1e000c3d082fb0cd6016c43685e1087a051c32383ab074e0b5436483e3038202dc09280af065a111419742d580061e8417d866b00b621b40a382d5085a1244196832f10de155c14e42d58f42016c436843d100a0b542a785530a390b5632c820b8b3e206202dc7a100b61d4c2a889cb05aa082c2aa851c8417082c0fe863485ab19dc40c405b80061fbc3d082fb08061bdc3378423103204f439a8389002a016c16a810d0bca19dc0ba893888470bec33784230e691116437829c8847000c1c48659002a045422a805b0845100e3d082fb0cd61dbc08f84030592206439a84370bba1fec20383830e2e219449585c7088e20142ec86348807047c12a855f05f6261c303883d0f0a20642ee87fb080e100c2b688050a9a0d9c22285190dad177617d85dd0dae11ec32c47858efa1fec2cf87af10091a363d0868d0f0d1df604e8449080e0f2c4934763881a238a335c7a10cd61a3616687348cd71e8428288c90cd62064461843d0f7d19ae3d0868d0e6a082c45586770c6b000c42089388b8f1f6c357829b052a1b643a98095026e25c226bc00308ee22a426b88988a93150c2a48634896b12d43354231896a08c211bc4b5046d0c762e3831c8e6712d43b1471590a20c72222c44506391ba6480831c80a7014c18e46b5911e0c72358c77d06391ab642a831c8cd319a418e46678cce0c7206dc0db06390ee61dc831c871f0e3c18e44e5896a1392328c65106391aae4d4831c8d4b12d44b9469990f20c7211dc23b06391a4e462831c8d1f1f1c18e468b8dd20c72264c4c9063919ee25a87ca8c67230418e453191aa0c72297c88b063907260e4831c898f131c18e41c5838a0c721b1c363063914b6296831c8a5314a418e41cb83960c7227ac4f5063913de27b831c89e713cc18e44fb896a14c2267c4cf0639132e265831c899b133418e4369896a14ba1b3c4b5103d00de25a8368806b12d427d400d896a0d9a001c0030d59002e12a82c30c65000e001800b001a00dc2af86b10a9e153433286ab09c615b42008407006a1a9233ac32f065a092c14e4039857a261a01ac039006a0fea1d1c3a3076d00de0068003001619ec3588595001a000c005864d0d26169434c803706021a3c4bc88a9039a0a3c14886750f0a1a2a33dc67b0b461ac201bc693051600da356c6b50b3a1ac2325c013040d170604283a8863b25043cf831d118e200c399864b102a22bc38a854d101613a42a787ed12a61fe42e0831d118e200c21389410f3e1ccc325881505c205ec356896d08ee135c4f8475185360b44360832d04a221f236bc58d0b1e1b5c49982aa8daf003c0e082ac863b204c18e859d10290c7618e854f0fd90c7643486d708320c743a881cd0ada153440f48698c9620521f0c05101a6215c43d816487bf0f7c1f081008cd70bec33540f382ca03cc43d485b80a20a6c0fc4857885224ea427c333065a093c43e484d85361b0223fc89908fd17ae171848a824f26642f581fd024e086218ec64b04be0c72040c1070101205e060815301cd1ebe17d88a88f0b13bc2b6477f883224122e0c5c1102d1c06199832d05fe21ba1ebc44907ad192e2ce88128b83165440942d585aa108e2f5813088270bac2a242c589e2213a088c2c51122017420982d500ba04cc097805b022219c219fc05108460a4c06986c311120cfc07e43a9887a241a012c02507520d621aec0a10156199432588bf08220e0a107c6950822222c40141378186025c12a81cd0c6218ec2d788cb0c121704107827908da099407480e7026e08a44cd801900da211402f835d0be205fa377c1cd04ae15d423446e3819a0fea360c333065605dc43e40c984f209d409d80c88d37210430c4689851209821a8c0c306a118760e6855d0e95074e30e872282ff074c0bf44eb893a0d0c27588f511991a1e2b784688c3b144c30e45cb839a127426c85cb0f1d0db62218605106616f42758193093a1ef4466836d095d19ce432894a8cd70aac11b858c8bb30bdc2ec45eb85aa26640fe89c88b93107c48c45358a6a233a28fc38b072a147a2e3c1c90dc5149e39a85a50e45140e0bc81650d8112a6145828083b7064c0ed447d876a19ac29343cd80c6093442b43818882015409143458d1220c219ac42112290c2e4898830800b166400288de851b0a34484415788fa2672002c5a50a06055c343800482af169400281570a061d4c16186f682af219c2d385a5061620142e381570cb10c2e39785c707b2055e23a88ec81d716843aa4087839a2412002c59911be227c49e838101d6073404b877f10ce1534283857b0796169c20c83d101c20014185869b06d6021c03489a50bd6095c0ab4087926a24fa002c335070203ac49e81cd012e1dfc433854d04be10642c7858d08de169440980050f0e17ac2ff88cb07da15b41ad84d10dde2742002c46f07960c6c0708005017a021c4c487010f5d0cd649e81cd10ce15341e6850682af17fc3038893119620f442d833510d615b425284e9095219cc31783450b9201140ab477f87021e1218ec8150aa21d42075c38101d624f42d2831c8eb321c445b87548703227c2818419121a219c2a681cd08ee)) (q (ReplayFast.packedGroup 6 0x2ea1c4c47501750d7623b80ba866b115c05d42e588be02ea16cc45d01750b161df80ba84cf116c05d416f82de02ea0b9c1730175099623080ba84bb10b405d417588b202ea092c1750175004621580ba8013099c16287c104ba073413280bb05ca1e4c00884d10fb616543f186ab024a0b6422e844f001214a44a9858b08ee1f5a008c25d058a1f0413280bb04ce004438581cd0fb613bc2ca87e30d56049416c845d12a61f5c227800906c6132216cc8370b8d099e2a787d280231534133400980260044004839684cf0b641338334869b0d8c26643358a9e1f4c19a8407069a1f5a19ac7d9066a0b943c9434d858a1f043f1825d08ee1c5219ac2c50f82153c3e987e304ba073435587db09c60cd447f86cc866b04942a787d30fc60ecc1d8829b0862014426b866b02021f5c220808b0c7d0b16162870b04ca02ec1728793066a1b341a187df115e1ca21a1c59d0fb50cd619a87d30fb613b419fc1cd11fd0cd617287930fb613b413280bb04ba07342ca859d0fc61f7c22c86ab024a0cd44cf87d685cb16943ed42c5839a13c42b681cd058a1b3420d840d082a02ec3e982670fc61f5c3ed85a50b3a1e4c3ef817b05c90ca6262898104f10b6605d82658b461f6a12ec7db04ba127413287d884cf16543ed425d8fb6073413387d909aa097433185f9076a0ec416c87290d9a16742ca85a50b461f7c3f1879301760b8445785fd0e161d840c985cb0a72233a172c45906690b6626d81cd11fe16743e9854f0fbd099e3ed82658b3a15343ef4261883e238a12ec3b1076a12fa122c403065508e6126824500cd08b60b281c711ba21ea05dc969017508ae12582db0cb9088e12c8686844305dc33c420f82ee0b520e7c3630dc502ee05d874d0aa2201a0d8c16501fd02ee05d854f100d04b619f800d0d85049e12b82bd04c102ee05d8a00821f02bc15640bb81761fa44038805039a153440084e311fd02ee40386d301761c44093829b0fd217ac09f86f30f0202740878257025a1da44c385ff0b5e218c0d6892b0e5d06b614d81cd05d61a9c13a80bd036a0c0c16a8165009603fc0fb840109a2242a096c13f0f02095c14d85eb0de6043c3f4809d100a04b40d68331060208e20d6c29b039a059443d81c7017a034c07881f10fea062c1e582670bfe232c1f7846f118608e209fc2d10ced04ee2018330825b0a6c41083e10d29043e15a82bd0cb21e0205dc805100e02ec0c9813e817713bc36981cd100e1654404856d104225843698769025a04fc27787e9021e07342b68415080e1bcc04e88870c0a16f409d85ff0b5e208434a84010cc6097c25181b10d561a3c0b2847f0dc601340e7858f08f61c0c1e081ad004a0e9c1a683a500fe02ec2c283290201073e20082eb0a8a02f410741b1919e14dc10a41ad8d561a3c23f804d06f904ee1c6839509a61cbc37d8a0a825b1da40e684ef0fd21b4c2b6831b05c622cc096813b027f1534400413b8ed209542038415039a04ec2ff86050b5e16f409f82eb131609d4294868f036a133a09dc395071a1da42038415021e196c0e8888707aa221437d85290d1e1a2c0c384ce825b153440086d305c6073427787e9021e15b44108407082a100432d81d10e5e04b41ae81cf0b0a142c28c86fb05ca11ec34783f4825b0b8c1d7870308aa11ec49682d50b1d043e18d825f0c1217e409d878104ae0994130872f0116027415a854d0de617f440088b3075e1da4096870308aa04bc496810f071104b60e88513027e0b5402c85d7036204b209fc32f0cd20904467413b86360bec16885fd0ed2221c045809d0de622cc1d782d90e0612d4334412784961cba064c2930dd102a60678066813f0af4133409186361cd443282df0bc101e602e8127002a02a441c4041865a08b409f807900cd00fe12f84a30c161c5c3ed86af09ca01042a3803e80831c5c272849d04be128c30587db0d5e0104443836d0bfe18142d785bd1066254410140418e2e139412f84a30c161f6c35780910082027c41f85ff035a1812020c1bb093a09540e684e1068613ac25780410ca6196c2d785b10bf2258c37288cf027608842ed80c8813f027c38b81bb09ca127412a825f0946182c0e687db0d5e088c2de88330baa233c12e82030f1e12bc1e9821500de183427e839b0ba2010c2be85c50c42143a111c09f0e2e139424e825f0946182c0e687db0d5e183c10185f50caa12bc1ea856c840706ec12a81cd04f2258c09d88cf04ba088403785b4835b1c5c2d789630b62085411581bb04aa073413c813b09ca127412f84a30c161f6c35787b70b7a20cc467825d0f1e12bc1e9806f09fa0e6c234857108f900fe0dd849d04aa073404b83cf110e1ef42fb80c3018217fc302835f0b6216f4312822304ba00fc2dc418984060622007c00f03fe01740d646c180b61ac62a7868d90a6206202dc7870d1a016a001c0030e011a6e001875087c3000c1f040f3800603ca349c003109d19de001884c88ff000c23f41278006049a281c0030a0519ae001869a867b000c19e465980061b0231ac0030d61059600181648c33000c41245e78006264a2b5c0030ad51796001886e8bc3000c4db40d9800603622eec003133106be00181ae8bb3000c4b745c78006186228ec0030d2512460018794888b000c2f2439180060e42211c00311010e4e00183928807) (q (ReplayFast.packedGroup 6 0xa401381a50e5610bc059853304420df41cf83c88a7f08b403185790b9e14fc11681998cca066439545cf8526172e06588d108ea1fca2bcc063045a10e42bc859b006a171e0d386448b670c04149858f066210940bd459b845a018c0ce80348af3018c116853f835600d2299c17b04ba040221cc0cb014a10d20d8c87b036110d6149887b02ca03da04fc257013d0786116829303c2012c201827e87db03fc2cb83b4845b14fc1f6822d103510ce2c987ce845b08b400183ed0b261cd4170881887db0a4c116853f0b2a0ee42488738875701441d880fe84370b8c10d42858b361932116c3db045903ee149833109821792054c1650526088405480fa83e3165400a40c988721092031c1cb0c6a07c4064830100c606641ea406383960a4c46c80c906020a14065851d00c60eac0d283d58e6a165439c43b98b2a271a1d7c59510210eae1c9853307710e762d1837b8b2e206a0f8c29303e208b41abc04b02750c761f1839d0aa60d5a14fc5c90f99079e1df84fe82cf05e40b38066801707342d38867053e153c3f7800500161b6420083b10af1002e0f3829f0b32206c43385a7000a1b64005876f063a171c3fd8407121610d42d983d90b9a161218ec1cd0f9a1bc44a142d7874e019a0f3c86705ae079c43386f7013a281216bc2e70e69079e14f85a7039a172c18e856d0de210cc14f85cb063a219c40682d70b4e166440d81e708de0d741c487fb0c8e0dec50242d7923e1e1c16b873486f707342ff8607119620f41f689a310d615b41ad87cd06821344162837a83cf169c43385cb0b9a166440d831b08b20fbc2c5858f07560c3411e81e6863b169c43385cd0b32206c20083af0b9e0fbc1ea831d0c8e28142cc881b0b4e001420386d90ff6059c2698895047a019a18ec2c50a9e0c743e645cf86ba1fec2038a04875f100422c835d07121fec323840f075e1b640bc83d28b9b0b641e186468b970a7c2cc881b10ce169c0e6800b0ede16cc2b684010a9e1fbc0028407082a1b643fd87cd0b8f0d742dc83ab09a516e60bc83a7017516ce268836713a21bc4264852903960d8c1dc457d874e0f4a219c3b1002215f214fc54d10cd055e18684d28017002c39a826f0b32169c433881b0a9e1fbc3cd86f705ce09942c283d90712055c219859910360c6c2d9829f0b1516d60028a048b6716642c7881a8afb1b6400287ee838b07141a644b9836a134429184b9099512361a6838f036a02f42b1431d882a1fba005c00b0ff617fc2d7855f0b32169c2d0886710360d74269858b05d608f42a280bd063a05d43f780050db20ed41fc431d90360d74446831d0ada100422c83ef0282019a18ec3670de20ecc297400b8abe0f942d385990b42219c2a787ef080e0f2c002856d0db2223437883b10016157c2b6881b091a0fbc1cb831c80171104132800b0dd50c7640d888d07a60d9c4e886f1074e0c74033448d800a1b642af856d103605e40b38067111a0d9c18e89d0886b206c1e1838907de11640b387a900cd0f6e124816484871234121437f80a210bc080434782f60cc21a2c28f000610d40b485e50655056e073815b01d10bce14781cb137509c61388229012620c430385e3102e03a41a2806d05e501c6039807106fd026e04d834707b625422b8c401070500f60ca803c8ac7073448e45478822242a087c5e504a20434087453790a6154440e416b90ae034c216887681ab032c050816b01aa019a055c0ab0142193206dc0db01961ad228dc7c3081a242a22ec23108ba17920b9c17300cd0be60b082f9065d143e1f7839f01750b2e16582fb08d5140e18282d50bca05f41994435880605f400141bf84b215d40df82a70be210d4320847088d70a54195832d02d217921d2c3a508d513fe1ae83f489fb04941ae842089e31b1c10c44eb8a762172272c38b072a146a270c16902fa019a26bc125065d134e1ae858e897b0b34349832b02fa02ba25ac4ef103512be069829102f603fc026840311dd109e21e842689130f143754203839a095c13185ff0b5e22b4244890f09fe06e4176815b80da056a004c009040504de00481368243002409042f380120bca24dc0090c5d056e004815a893300242d94497801216e224ac0090ba5124e00485ce80bf002402f448d80121732243c0090c55120e00488448903250c3e6447d80a6072c47d836488f313b43844477883215642b6425380ca094a23ac5950fdd11ce196833305fe1112234c8cb0b5e157c20c83cb018611a41f884bd04f1119e0b4806688c30ecc028817b01fe0cc406885e488bf0e9c0be80ba88bb0e5c2c8445b86c60ecc1bd434382f603ea004c00906861f7a22cc3ef00f60f5222bc2d90b09002600485510e8911461ae858a889f0ec40bd83d2837f0bc40df444d85921df2116c29b045910c62b1876284430a6c11041cf8852073a1f0c29107c1000e1478002858f15ec163442d80c6140a059c42f016510ae24384668793121c1e44427890e120a212c487090102ee24c80ba8843125c05d43ef892a02ea1eac49301750f4e24d80ba82f305e405d417d82fa02ea0b1c1630175059e0b380ba82d305a405d43cf88e602ea1e2c45101750f0e22780ba8783113405d417b82f602ea1dfc42101750ed621380ba8767109405d43b1886202ea1d7c3c301750e9e1e280ba8737123405d439788f2) (ReplayFast.packedGroup 6 0x6120cec3cb0186243c204874083371a042438387093212842c486490dde0fac23841998342011a0cbc0c3012e10242ef419184ae0af4290418b834e011a0c2c18505b21be20c2c7d504ca0ef20c1c29b068d0536031814d0b1d05e612c82f1116905ce3ab816b8b2a1d4a0afc491008d055e4af873c829f0b34023414d872e1792067c0cf0b1d050617d892b0dad04ae14d812b02ca0c0c124832a82770cb41998319029208bc033412d85c2011a095c32d06660c142f2411b8536011c125892b041e0cca07ec33301f7092c02340f78e761db2078c2cd05c21e22065c3bf07e9029e0b18172813f07344a240898b161634182842480f70f6c34d4047814e01ec38f80890e56157c023872d080e180c39b856d013e153439840478e7201ec38f80890e56157c0238727082a032a023c0470e4603c4079c3b306ba134c22f82d481db168c21b40dd89c20fbc1e9839705ad035e1d38156819f16e418640cb91d21cd200ec31d07a5005e00b801d03ad02ce17d832f0cde134c2f280dd072e053a055c55f12b501ee293807b05161c740e682910d7a0a3c37e80ab11fe13bc39a407b8a4e02cc05580cb0e3a033c03d86df013a035a03dc52705c601ea06bc0cb0e3a033c15a80d70e42095c13185ff1196029c39c80ed01e3168c39a40ed8a4e230c23780ab09a61cb428a80bd11a1035e29382d100f50356141804180820caa067c5270bce0f52065c55100f502ce18083d480af072c27b80568157022439540a9836a24dc0e540a78b2a1cd2052c4f70389027e27187348113153c03dc6030e6d01d612e834280c7018c233833080c705f41984057851e0bfc20185e5125d011e2d28734805323943e840238546150c154401f803e008c01480d305260ed446c81c7039600d443b806707560534006897a806b012c0bc80fe804723ac014401f8b4e00a4031800300520a4c0698889004619c402480ff11de000c149801f0282071c03387a10b4605e2011c029006a022c00180470e7e07343c686970046034c14988fb0a4a028405281b503961b9c3cb807500a2215c214816b02a221dc1e386e3114601a40bc807b06b61dd4223841101121e7426a849d0986198c32f86090bd220bc04f831f032e064402b408989f207e4258838480eb00a414988fb039600344798063876a000c4fb40358526034c444800300c619c447d852500ea071c0e58429001a00d2031c00301a60a4c02480fd13ee0ed2023c29301a62224001887500ea0ed42a889fc806b0a4c03a83b501a6035404480d7028a10f421388a30235008e14980d31112000c15a8035004621d41468722804700d4069800305261cfc011877511d6228c18383090f4a019c025842d07d9008e01a829301a6222400182a112621c8c011815f0ce100d615a829301a6222401a82a1056e0ae415d80470dc219f4011815f0cd9011e2a88737014e0a3201ac0d3052600d42cc8537114615441638788806b0a4c0698889006a1cf433e88270046057c3bb40358526034c4518035058616643ab40358526034c4758309060e019c02588a3085a03dc452829301a622242cc80aa80531fec0018310804f16940054023852623640e380d4800708b400181eb05260784078835680070a4c02388d9008e0a4c0cc85e5045a008c0d880cb000600a401a802703d900d60148003004606c40658047052606642f2822d006a06ac0f6403580460884149822d0362032c014833d0006018c01b8047033217940fb803506fa0f241c585b3073900a6001802300c600dc02382930332179401483d1045a001c0c2819d019e02cc054822105fa26d411f8369071a0d641e4837c8167011c14981990bca000c01181b101da02ca067c047052606642f2859b03ed000e0238293033217940fb822d00c6033c0ce8035052608b4011817b020206c4065802907a2033c0cd894d052605ec08080fb0006100c095857c819f08b4011829302f6040401381b10196018c01b804703321794014818b067a1984067864f06e6186c1be83a70275033e11680270196171a011c0470526033c4f48022819f08b40ce80f3008e0a4c0cc85e503ee018c01a83b101670cc4180839c804703cc0238293033217940fb8063045a02cc09d81ab00460de401a40b3808e0a4c0cc85e5072216cc0f8864c808f08b414981c703ba0594059827d0661008e01180468167071c0b28003045a10d413580b305ea0c04013829303ba078c0e180cf036604b40558593043504b6116826b0a9a0ba2067c1c702ca0a4c248885313be2072059c22d038e05940964029852600a40c180cf0166172c332412d83ba0a4c19840b3805221cc11682930165033e0c18873045a0a4c09680b3804e10d406780b2830708b41498183112e17940ccc2ff050d04b60cc825d0872018c1c9812d046200544418284825b066412e887302ca0a4c09682ff066104b621c8063025a07b61c885970b6619320ccc87302ca0a4c0d884c10167179403381f704fa1bd2014c063045a0a4c0f681e30a7e0f8401480b30ef206641ba827f07390dd603183e1006e10bc1be817b074e100c07d41b1852606c213fc293060209fc31680cf072216ca0ccc2930ef210bc116833d06ea06641ce83010c590666149817b07be0f4a059c7ef0b460a4c031822d0a7e0f84014817b0756032c0cc4029806e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1a032c0cd002e00fc01e84df0abe02dc2d08064816f0d741da81bb04b202ae1fc83f5017a0d6c194407d82f60a5c0e24065819a005c01f891709a60bec4d040638b2a16643d0403f806e00ec2a883b8807715443464037805600f40668017076a06ec26f855f006e183c2ea84c506b605ac27f8756806f00ac01b873f019a005c0b984d305d60bec0ab4037921a00ae01d80370b2600ac0e8803e80c303c4023403f807e206201dc03d019a095400b83b50376157c1ae803b11a60bac2c7403b86ba137c30785d5098a0d6c1fa4037903600ae2d2802b037600dc10a89970cbe14e42e140378b3a16540238017019a00f401b898d0f4500de1da817b006e2074407835d12aa0fbc05d86a5073e1f5428881af09a6162c16a823700fa085a01bc12d0a9a2044269828706ba0b5418183250b1602ec03982370e660862015c03d019a005c1da85f30b5e16c42ca8565042a0d74014c3b90a9a204200bc03d0376065413985a5036600dc01480170f320a5c3a5802b0be616c410a827e8057265c1414017806e153c01e84df0abe06cc01580e1086200ec10d801712a61faa01dc54d006d00a60ca80370b4a033401e802902f6087c0ca85a5007a0334014817b04921e62014c195006e169426f80630052153c4a98796805306cc26f81bb00c603740ec803b00ca00dc01e81d104de018401480ff01be0524198832d05c2094a014c1950b2a033401e825d0762040401484ea80c306cc26f81bb00c603740ec803b00ca00dc066803d03a209bc03080df01fe0974080895309d5018e0328037036606542ca85a5019a00f40dd84df03a209bc3cc87ff0362076401d806101be03fc20080aa80c3018403182e1016d019626f855f036606542d280cd007a06ec032879902f606c40ec803b010610041d889670f8906c601e80cd032a16943cc817b006e137c2f985af0b62208c175812d065901960ca803709be157c0d9802b0b4a033401e80e10376019406e81d900760404041817b0e7e09ac1204101806e137c2af81b30056033401e80e1076206c421880170a9a1f22041c0ff0106040206ec1bb09be157c2f980ab0b5e16c426283e9108501962a88037806e011a031c065060a094c0314037807a03340ca85a504e61e8c0bd8595103a1ff426f8037050a10c413e828d01ba0cba146c17b050e111419283970b1d0a1e199832d049e0b520d9c273036609ac21887fc850b0a5c2ec426b8862153c13541b3832a1694139803d01c2137c0d986970f46154439f8241802e26320d9c195008e09042ca8273006e033401e84df02f609f4197833305d60a5c06e854d0a9e06cc3a582490e9106ce139803d01c2137c2af8255129e00c400b856d0506101c3f540dd82f6038435987cf103a1d541d882d50606005c1d381b3009a01fc06e880f07120df402c834f074909f60238273007a038426f82b505c20b6c35987fd11ae1d5400b880f04fa261c117427d8376137c2af827d0bfd0a0e3fe827f8a9a1fda139c59d032b06544eb8272832b00f4066817b032a09cc3a98297038a214a0cac1950ff509f613e856c832b065426f803d01c210c435780170aa6203213ec5af0b62158c1f484c484e709cc40c4017837608540c986630c12184c2fc8017088509ce3fd854f032900fe2a787ef007e1534406426b91ca1f9a12dc2d1055906c60d8874a8493137c11fc55f1069086e26f855f106a03920cac0ab080e1fba066c0ab0816168c06687fa81cb13ac3a440cd819a168c055841101c903362d180ab08221fbc2cb85a30156167c2d3840b083600f426f855f047e02f406880cd049200c419b835f0c46065430785d5043506562cf81bb09be157c13c88430ac6096c331865f0eb217e432a819503ae006c44242498376131433186130bf209e4139856304d6096417582490aae1cfa124c58f08f616344d98237056508fe2d180ab0836100401e81bb09be157c11f84c50cc6184c2fc880d01c2137c2af85570ea609bc12a88bb049109ae07088110d6e09242ab8756849306ec3de8193002f005c004423f86b60fea0a1c2db008d00f601e814309be157c11f859d11fe039211fc03d0a9a050c0558419007a08be2a987f0845b23fc3f840e58aa61fba071c3350fa900f60a181bb09be157c072822d045e17cc47f80ab083e103c40682150cc6184c11f84eb0f561d2401e856301c61ef211fc0e5028608b4118c54f103108be0a180e50b62086c116c5a30b4a137c0558983083e16540c787cf0ffa1e8c07983b8831f10640c7821f8a9e1e5a0c7c4190a9e1f9c3f980f3122103960a1859d0b4202ac3d08853081e107c2cf859d017f1fec07987cc807b00f405f803106be188c12d85ad04f2063c07281d6843708544064143828623e2107c2df008d050e2af81f109be15b42a781428403080402340438b8a010c249821f124107e6281846a83e3154435f86d903e2165436e41f7879e0fba0f8c6b90d8a1b642a686d509c6153c36781cd0ada18e420a80f30d9507b64da814c83d704b41a2405780ae1ba20f1c12d0b090786276894283bb144c02341c58bb2011a0e1c519008d06f6173804680470bb42d7860110fe0894011418985da06f443f4117822e062403341b38762117a0d8c4310e8506ae2ad889c834f13e40d3885a82bb12542f6815c834310041f74185878a) (ReplayFast.packedGroup 6 0x1ae12c809d057a098c2ff85af0abe22b4040833f0c0e20f42df844710c20564491812306e2006c0358483008a06242d540f181ae206405487530fde1e1c046825900ba1bdc04e82bd04c617fc2d7803b01121b6407f85970322206c3fd811b0d5603c42b540ff81121b6414d80d7103202a43a987ef0f0e023412c805d0dee027415e82630c0e20f42ff85af0076157c3db80ff0ff6101c1e5886b021215b41cc81011036046c35580f10299040630085af0aea0bc42b088b102f21bbc1128181018e1294280819a81ff1b6406b881901521d4c3f78787011a096402e86f7013a0af413185ff0c0216bc01d808903a20f9407f881b0aea0bc42b088b102f20a9c112810b020a041c2db40ff8236134c078c3230359035e04680a90ea61e1c02e86f704b21fbc044831b0af611342cf813d0ff61a341ae80d70db205ec06ec3b507dd035e05487530fde1e1c046825900ba1bdc04e82bd04c616ec33f856f089215fc2858607107a00ec20c833f07ba0d04253880d016f18cc02340a98152022414a8551008e0b6c0fc868c81531544105403b8152206c2cb803a815b0d9c47f403b8152206c2c9881908c61fbc054881b00761b642c98819015a0cfa01dc787011a02a440d82f10fde022402e86f702f60a6c01d8753057a027435380bd0756035a01dc03b0ff602a4046826f01ba0ed4044829b02f604ec1d580b681bb0374044403b815203c401d875281e302243f7808d0f0e0964054881b0aea0bc407886d9053605ec02e86f7057a027435380ff017a13741d587cc81ff1fbc11f808c81e30f2c203855f033a152c25b856c81bb0b7434640d791ca1f32067c23d09f502a63f780a9082202342af859f0ada2064056c54d06cd02a604687ef01121e1c02e86f703a202a405686d90832033c3a9833f09ba1f3404a80f30ff5033e14a82dd03f102561e5809504b20af41858351037205540a982ed0f62120a056c7ef01520224046855f0f0e017437b817b053604ac05682dd0ea6261c2ff85af119623943e680f307561fec05e84070796158c1dd83f081531e1c046825904de1fbc044805d0dee20642b780a909ba1f3407987fb019e1b640bd829b00a20eac1d8808301ae0e5c06f40d782f6117c16a818307de20b422e40cf891e11a431840a9903202243c3808d04b21fbc18d805d0dee02a43a9833f027a113436c87fb02f60ed408040a981120a540a181f8811b1fbc3b78089011a153440c859f0166214a046c08900061b6404680a9016611dc40d40b3851e0c040f640a9811202344068787051e02b402e86f700061b6404a8419088e0e742cf88830602179c40c85230dd20a0416e855b01521d4c29e865e815b017437b82bd05821d4c048c5511031023614786f106ce015a044c9db0f42002c2314085877e0fe203cc5570ea5017605686d900ba035c3d0405d86360174042881905c601e40928865066501e603c837a810b167c02e831b024a011c432897480f3017405686d900f21fbc00280910f4101e61e88079019e1e8203cc09100bb02b436c80dd052a1d4c0e6805d0fde1064059881900f21774092837b0d5615341b3856c80f30374059881905c60c6c03c8865065d01e606e80b310320b8c03c8787015a1b6402e87ef08320a543a981cd051e1dbc08f86af05d6021440d839d0aea09942c2854d101a17243e680890ff60ecc1f783cf07b1022604b8255079604dc313854b093e0232042c0dd016620641718079052a1d4c05686d900ba1fbc16a83050112021402cc059008d02260e6826508ca1154323854d11fe13443788367099214a41b18088810b16142a681310266021405c811d079a147a059c0790f0e037414a8753015a1b6402e87ef012e0a3c3b78255039a0c6c08f86af027a0afc41d859f040617fc09288530ff6180427e835d11fe0fbc26883b30de203c4059832109a503c612881e9076e26f41d084b2816715bc19780f105d601cc31482a680f3037416782950ea6073414780ad0db201e440c80b305f203fc19382fb015e0e7413285850a9a20342e487cd009e0e9c03f83d3084201641d9851f090903fe16782a10636135c197839d00b61614094825a81670b3c0874079859e167c42981250165017607f80dd06360b3c15086c1027e043c023831b059e0a84360805d08a601e209fc2cf063619cc023405d80ba19cc00a40ff8a9e1e1c06e82950ea60a3c3b78255039a0c6c05686d9023e1abc40c82bf01fe022c13185ff0c0e16bc2f188ad0b3e214c1338125027e1fec061840f121e0bb40ad40ff903203fc023413f877e04061ae83ee81ff037412582df0b3e099c092813300b203c642982d5065d03763d080ad0db2035e00280cf8fde168411840cd8ea6002c3d040ad815a1e84023886505be122a056c00b0ea602b402340b7801a0fea055c1fd008d01ee03d813e80cb084c023403f834a011a01ec75b003e1c1201bc3370676130a015c91b1039005e01e80cd002e0ed426f855f007e0d7401582150cc6184c032825909a6162c175823d13ce059c05e80bb07ee003401b80f301ae1dd2032c35d037602aa015c02b00ca1d6201bc0cd007a005c1da803f06ba134c2c5823d02ce02ec17580370376137c2af826f0636169405b860f0baa13141ad81e707ee13ac0688315019e120205bc35d13ce02f41fb800d01ae)) (q (ReplayFast.packedGroup 6 0x4b446b4147801e274205ac41f0169050603983a2827f07341b3897c803f007c02983e506c900061138000814f029c37540d5871200a2017c28b01aa12a2016c02d005e158c348408b817a022c353413b8b4a0472099c2010a1104ae0e6856f04ae1ee2094c35d005103f618d885f053603f2079c0f3075e2032079c80d0c2a1fac2af85a50ada07843ce87c9080e03cc3fb412782661baa092c1870a11047600e80cc81e303c437540b5922202d42a787ce816b20ac05a80290866153c48840b5883e1074200811d06ba049448881e7001a049c09483c1066a02d2094c45907de0b54270852d0b21049e2948450824b1074079811d883a161c18d840f023a063c3fe411d881e12b2055c0ab09c201e2051c0a30f45046e2718553101d03761e780dc822f059c1da8618821f1d944a9876682171c14002870c82130f0c16c877a81d7025c20483cb0a92249a005c01d0ea6002c07540f1823e0612075c753103204f43f740e98e7e229c3d1408581d61cfa01fc085007e0192068c1cd089502c60b786ea8097012c04189c28057083c37540298a6e1d5c0e680b10dba206c01484e311fe00ac3f940298052206a058c10900561fcc4dc881d01e21c6c07485370eae1adc085881101620774470812d0b0a11041ce87dd02f602744a983830ffe10543e8844307061054200819301c209540e685ff0c0e18142d7883d0b7a20cc04d80090a5e02f4068827700ea251a085c9b90ad102c601587f313722074078871b01d20e0c2008411080e237c3ff87a5025a05ec08580b10c6d042e1e181f6821303c425a871a805726e41e8802a820b167404940f181e2271a080c3530ccd03c60e880930b4a153c3f9854d1022138c08080e90a6e1d5c0e687a502f60a6c07885ff0b5e07842b687d1080e0eac3ff80bd08261182052c429014904060e880ff8b46024a078c0e90a6e1d5c03d878b01f617ac01c86ea81d30e7407440ef84ce1baa074c0ef01d21c6c3b988df03d61e92077c0e90772024a074c77311be1e944e385370eae073402e854d0a9e1b74408877f0fe5010e2d6804281af049437540c987fa064c09340bf80ea0cba059c29301dd011e07d8046814b13dc02880a5039e108a058c1c308ad02be16283d2815b005c29a88bc80bb0a44096815f02ca0bf402e832a815308f40b340a38db600143f84093801e1c5a023c1a7008d02464258046811b12f4023408989e2011a042c239008d0206239804680fb08ac02340798cea011a03bc9c5008d01d6222804680e30834023406b8412011a02ec247008d016e10880468093144402340418a2e011a01dc21d008d00961278046803b00742a8820b0db22064429886700fa1e8200ec0910fde00143d0801d0ede0a2c02382db10a60c0446880410fc100763f7855f001e1c5c2aa80158c2a23fa007c00f0db200ec40c85b5007620642a8800f0db2007400a87a105e61dbc2af803b10320b44150805d004a0e7402d82fb04b616140a0858f0dae153c2a6843b028e032412587ef08560eb410e81ef03be23fc1a686f0804b007400a87a105e61dbc3a98255001e1b642af803b1032153c024806b05d60bdc05784e104a21534406829f0fde003c36c855f002a13dc02783a700fe009422d80710ff60d6c0ce406b8076206400e800f0db20054179876f0abe0b44035854d101a0aac45c85050b921f3427b84cb03920814270867480d700ec40c801d05a216142e682010555012600e803b10321e8416880150542016c17d85850cd2173201dc00f00921b62007c01d00761d4c2a8800e8077005400e800b0f420a6c01d881910a60bec2cf86ab029900ee005806a802b005440c84630016005440c803b0db201ae00e807b0f41005600a806b0ea500562bd803b0db20074007c299008e0b4c0d18555016201d413684e50146003c00a4075803a0a6416981a3016209b4051801503fe003c0cf82b1049a045a035c03b0db2002c3d0829b003a164c40d82fb0b3e21941a3403b80762064024c01d00ba1bdc2d0859f10a6164c3d082cb05f6134c3a987fb059202cc207805d0dee024c00e82a10d5e1dbc4188351018609c42ff85af0ac500ee2ad854f0a9a02b43f7401d803a00ec2cf8230803b022400e876f01661ac401d401d807601e4044803b00d6022c02e86f701261b640bd829b06fe14cc024801d00ea0974110825f00ee0ba4125833105aa1a3200ec17b04ba05d400e406b8f0e017437b82bd04b200ec044806b0db21ac413185ff0b5e097c04081ad03050206095817b04ba092c2f282e9072e05d41f7406b8f0e096402e86f7057a098c30385e30bfe16bc2af803b0d5e22b4035881b010202143fd890f01860c2c175827901d205440aa808d05da125a046c1b50ff615b440d85ff119600ec312808d08de0fcc1b784bb06c102362688591011a0fbc00887cd06ca1374266408d87820cd432385290aa60d9a042c35d010a02f435382eb09a50206044841f081e02fa035c03b0b0e1ac201dc08906361e1c02e86f703a21edc35787ef011a157c12c803b01521d4c15e809d04c617fc30385af0c02232c340883d01ae03c420c833f115a0424035808101fe15d4178856106a206fc25c858881ff0c6c357881b0b521aac3ae86850ff61254034847e810309641768275044a05e415285a90a8215dc34283990931) (ReplayFast.packedGroup 6 0x153c014403982b215b2014c9170f46154439f81cd0006001400784e3124a00a447f86c48053000c002800f09c607440148953007900a648b87a30aa21cfc0028029039a000c00784e301661e6409483b5037a06540548523047a04240c3849d09ce1e440a680670202060c1ad83fd097e1eb401c40b38006001400784e312a500a60d1819f016216140e981dd01aa10fc0678029032a0fbc2108115028a05941d88141062a049c0e580b2819b143425540278b3a003a002c657019a0014013854f046903e64a987fc819b16840024027827600160018005004e245c2a887a2804f1cfc48b87a3004e07c408c8419010d009e48b87a30e7e0464013819309d202744d78791010e0ec42038799015304a40de83ef01520652013c4e902ea042449289530f3204a41da81bd032a148c0c38185002e23940b3875b0f2202ec0b782d6800b001438280cd0d76009c37f85570215001606680f9000a24942a780fd046904360f886da81fb168407c400587a200140f885a1014503e600184e9019a1b144ab85510a9e1cfc19f8924819b278c06680fd01f22492081c8fd037a1ff207ec5570a9e1d5207cc00313c603e41e8813a819b000c4f180f904be169406640f981621e8c0cf81a30b0a153c2a881d3124a1cfc06a81cd07de139c1d8879081e7061c28440ed8b3a047206fc3ef01f204a438340dd851e037407d809681bb056c14784e1038e0a02001c0030e4a203a060c333065a02e60bc807480d70434035409581de09744e081be807f164c0af4015832a0cbc0c480748007000c283879c800700540768002802b04b400a4023876604a4246401582ae1d3c00a83450ed6095407e86d500061ecc35481dd03861d7c2a783c30fd609ec20c809501aa00fc0ca843f10620bac0af81b1020617fc30386a70f0601a40118601107a030424b849b054d02562ca880c807f055c3a780d5032a10fc350815f036205cc3c1817d057a044c02c81270172001e0038207007d005638981570e9e07342a787eb012a005436a40958006153c21b871300ba1dac2d180f281070f0c0bd80dc80f706c40ca40038a9e055c3a781cd0fd602540aa817b101a04cc0bf80fd00f6000c14d85830f061dac01c85ff0b5e07843e483b100a20eac1f78083017a052c06f88b1025105fe04a81550e260174079876a82db03ec0b64095901a168c04a8133833e065a04ac1e30daa160c3f5841902ae1d3c0bf81cd0b2a15b40f0861506ce1c4c0c38345037a04cc3b587f7012a1e0a0bfc17f0ebe0554096845682ff05541e181e282ef03540d741578e4a097c3ac41558b462032040c08102c205c403a8244826f05f44c7411b82b60642080c3b5031226fa073c1890bc9038e094819481870f0407140a582b60a4428e8177004a0cc204bc15b066101b600c890a80af00642b6402f82b6050c01740458e321f3c40784f9003201141a687fd0aba015a022c80f0e321f3c02287fd03961dc42af801900af154c41a87f0808b203c00c81cb0ee2029436d855f0aa608b200cc4e309b613bc27687190f9e168c08086db00ae06d40e58771026e1d5402280190ffa0ecc1b183f50b2a04a200cc55f081e0062022c1370eaa040436d809702361fc200cc0c30ac618442f1860d105e20a412a880f10b2221c073801900da154c02287f10b8a0f2c4738399067104de27188b6820313b43e784e3101e13bc38c804713b1029608080a480af136c271880f09a213b43e7834d0ffa13bc38c86b30db606a43aa80270f46015c0e28771045e103c2ae83cb012e04dc1cc886b02aa0d6c2664155812e0f2c061815708da055432187b10c12184c1a4888704f2187c11485ef02fd06a62a981a901460a5407d81f2838b095c12a878905e61dc20dfc1ad0466049a0d5c5230355034e0698704837b04a401440cb8252032a0dcc911082a1b2a0d9c719002e1dc20d8c17902e6019a0d7c15b032905b614d816d0665065e0cb858483430efc09483f88263016409840d392b2034c0d0879d12161b1420c85531249068606986c509d2242c20c896b124901ae098806b055d034e3d084ef01a606bc492809d0b4602c42ce87a30b2a067c0d1858503a6242c06a81a0835f153c42340d389de0734069875b0b3a16542d187a30ada04642008407013e1e643c88129032a0e3c17580bd0d4d034e27781cd035e1e6406985950ada168c094840107f106be27781cd0b3a15b43d184070233153c492407784020e5403b82ab028a04620d6c9c101de0f8a0d3c523031d06960c38029099e04a41b2404f809e0e9c02c807e819f00a4067819482c70fbc22c816300cd047e0a081268233047c08c413182621baa097c12f0dd5068e0de86ea82c7058c375419f84ca1baa0cec2e50dd505860b086ea80b30164375417182e21baa0b6c16d0dd5066e16786ea832f0b8c37540a181421baa08ac1150dd5043608686ea8227044c37540298b1600a20cac58f005106462c68028831f16440144189872e00a20c3c52900510616295802883070c3c0144179860a00a20b9c303005105be189802882d711ec01441658a5a00a20afc2fb0051056e1808028812b102404a4009832600220acc40f031d055e2b3819c82ab07340cb4137881204da088c11113d9054e2ad826080af0a3c02b4151876212ba0a6c3b10b71008600180208293))) (q (q (ReplayFast.packedGroup 6 0x1d2002c0050b3e006c0188551000a155c3f88411005e1dc440c855f00ad012e0c384ca8063012c2a789d30009002604e84d908860db43de85ff0c0e181401885af107a16f4419809b001100f6015803c80ab00ac0b6404b800a168c001804b09d200143f785470ea5012e07f8004807306c40b0832c806b0cac1998171036100a60b5836307fd006e00d89f70009006e2d38005803600140968029000a00d40308190806b00a400281b102fa0094199402d832a039c02d402980360014014802d000500ce09887b5024d00b614d81f1051e0a5418d80af01a200e2014c01b000a00a4148828b03e2001400d815b01c6046c0bb81af025a00cc01a84e10b0a05940c281c30e8e04fc4ea4029803600a4016403583120e6c05f4029805200140bd80338036001409680148053006c014802d8aa20a72014c005052e006c0198321064a0c9c0b981b102f2057c18d8003005200b40a68035076a06f405480bb00e616041fa8089001a131c0d240358a9e0344025803511e215b2025c0e50a361f9a01ac56d03c22122016c54f05d604a4016810e8067000c2718146805b153c0688081005a096407080690e1a03943f3869f0f56032415e85ff0c0e0e0c2d785bf0802103413b827511b61f0c06280c702ba00cc1d3812100fe0f4c04c8380805b034441a808101a20384034870f0d461d2c0648193057a02742ff8607121626bc35385af0b7e10043e288db00660e9c03f83d300aa1104091813502b900a60cf80a08037001400d80dd005202ac0018005003601c43b8855f01f601f4021808d066202bc3aa817b0db603dc19f85ff0fe216c42e4856d0f9e103c05c40298156001400d81b1026e050c0018005003601c405580ad036204dc15a8179015e05cc17587710abe1d540148129006a00b436d4035876a045c0458034805305f43b887fd06a20434014804b0f9e10143f840ad8362052409b40ab8006001400d80710ee20a5414d86db015a025c3aa855f015603dc2ff85b10b921f3c057856d11fe103c3f880b98ffa032c094835b06c606ac0c740af89c6003a056c005036201c400d829b0db6000c2af800f09c6260c3fe8129005902ae0a780ab0555025e07d804281030ff439e404b82fa09740254071804e006a033c059026217040934061865a0cac0b481c080b7035c0cd832e80970a6c025401b800a019c0d7805b000a019c0178755039a006c38c800309d20182033c01b00b61c6400184e9000a1dc42af80670102063c29181b300de0594270856d0802106403887f08103157c274802d0361019e3b8855f00c304a402fc97d0ff9016e082801b0b3a017c00281af00b5017e00180050036167402d802f0252187402f405b800613a4002806100ce063c04084e10ede025c3a9801d00b60efc4c187fa812f13a419f83830fde100402d40818a46059400b876e80cf04a44ae805e80c3000c002876f036213a42af8061005b00b42b640618abe017e27481290ada103c3fd402d8802117c05a401b80360014016810d0ee20136148817b012d00b600d802d0da1010e06b802b065d00b6002802d0b3a010c0d7876e808705ec0c4807506620a443b7402d82b6273200dc0050006006c38c810d02f601343aa805f0086019c3f8825d005a0cbc03a8189031e0fbc29183350782005c03787d4805b064c274855f06360ad40308383107e17fc30285af0b7a20cc46d807100de06ec056802c80e301c406183ee80e304a406a87fd081a1f3c3ea8335015d01be0c3819080cf0e0c20380e30ff9010e086804d0eaa064c0bd84e90f761acc2af831b05d6057c0bc81b102e61e24064807500d20af42ff86070c0a0e0c2d785bf0b7a236c43f8545036e02f440c80670fe206843fe840d018e03143e7804302ba0e9c0198099089e0e0403f40678802027c20387cf0ffa04a422f405f80061c64002817b09d209bc040802b0fe200540d880cf01e2017c0a687cf082a23940c3810280bf04a407c401b800a006c368804d828605ec14b80c08037041407e80b9000a000c2ce801b07061004026807502d2062402d404d800602e400280fd0b3a04042ce826f00361d4c198829d065e053c06483fd009a17fa016c26f005a21fc0ea81d705de01ba026c25d00b60624026405b831e0fbc29183350782005c0c38646809b16c41c1855f0252035420b840d0f9a013424e87a707ce088a026c32f00ce0e9c026844f00fe0cd4038805b01e6191a00dc4e90abe0c6c175815f036201a43a982c904aa03241fe85ff0c0a15bc09585af0c0216f441982a7054a25fc43f854511b6041c09c818100be048412185fb03b607ec00d80cc81fb041400280030b3a03f4080c17b0db103f62ce87ef0ea613a418d8953027a23dc20083ef0252105a06fc3a7089d02e613780810172167400e40b9800a09bc040800301720412067c02b01ae057c0bc81b102e601d40508332817300ac06b859d01720cbc03a8189001615c41f740b98056035c137815f02f206c40b9807506660a7400580a180b2049c09880a101ea0ea40b140b38312069a04bc09700ea06240d7406f80de090a033c067012b05940c84081800a035c015855701020a7403c80b906650206077800501ae09744e08095035a0f4c097837701bd00f61488080805301441d885730755001600280290b4a003a014c9170f46) (ReplayFast.packedGroup 5 0x1c022815b063600b4012859f00de012406b8007002a01040d74013839601c40298021051e0d9406c807300b607d2004c0d5029a01ea003c035007200a40688007005e011401380231032006438c8771005a1fc400489870bfe16bc2b68407013e1ff400987ce80131bb415e80090f11008e4e68033059209542ce8987089a17fc2d780930ff6027c3e68069004500ce016853a804f0344013802d0fe200cc3e781e1001d00ce0e8836b010100260af809509c20052003c0070011007606980e90221001e00e8045000e00a406b831b005a0054015801b053a00cc0248041007610841d8804a809312240ce80f1027a1a0a019c187009200ca01dc0d700820fba00ec045000e1d544f0802901ae0054015801b053a00ec00e804107de1084025c0f5023d010601580d70312019c03a81b1008500ee244819d00fa1d1c0c38033824a012a00ec3b101be0fbc22781b101aa0b140464007800e00264f18316800f015402e80090052007403580a7005a03ec043802b00f200ec0bc81b10082012402c8065000e192c244803280bb002406885930f9e003c01681e10fe1013e07d8097009e06c2004c00f06d607442ce8008805300d4044401380d2018c34c805d00fe061c0da8563017a00a404580130062015a040c009001d01ae0b2806a807700b404380fb01020d5401d408d80de1d1a035c1c900d5012e0d280690095022e02080490fa900560af814f002902262cf89d2803f27d400f8092808b164c4ef401f93ea11e2004c0090089000e00f8002810f062c0014047808e000a041c0090505020605b800280ff0664001407d8122000a03bc0db000501ce23e800280e313d4001406b8d5a000a029c053000501a6279800280c708ec00140618fca000a02ec5310005016e32880028093012400140418082000a02bc4b3000500e62aa8002806b153400140318696000a017c0250ea900b62a98002804b16743a9401d82be00b2004c4a3000700bc001400581ae010c015806b00e9000e01c802500ae00142c98031103200740188009005600d40018463033e016a004c0390012009623a800480130094004801d800a1564001810d0efe00d2004c009000a00e42ca801c80130094001803509d2015c002859500c602740c98061135e1f344a9800900ba1dc40a887fc80bb01743b74009888202740708003088600242ff85af10320ec40028003025a17343fd8363039e0fec03b80bd11620202031c4630ea901860018057103204b402dc0870b0a101c1ec80830ff5015e0318004807300142c98031046100d604980318b2a0012017c597000900962c98004803700ac01a80250072)) (q (ReplayFast.packedGroup 4 0x4f407787ee8023000c021809300ea02cc00b400b8862000a003c0030052001c0868005006a054c3e740078b3a000c00280290012001c2ad895b0125001e001800d0d3a032c00340098b26165401a8818800f02d40dc86ce800b00d401c80030012002c0038755005a1fc400287fd1032101c26d890a8017000c00386db0ab6206426d822d0006001c40c84db00121b6c2ad80890016017a004c9df000f164c016859d000d0016044817b0762001409483ef0a1e002431e40078006001c3f7809303ca1fea003c0890766001a005c011000f04a422f807a800b00140018089000e002c3f880470e32137c4ef803d0366148c0de89530105002e1d889c101de0182002c089000e00b41d885930b3a002c01d803f0009001e003808900061b6c2ad80130e32137c016822c8027035c4ef804e800f0414019859d0006137c2ad88ff0db1000e01a8039000e00b400980150006006404286ed0276034a00cc0070026000c00a808513fe02c4433802d0039000e001805100ed00560098007008a0292009c02d002603b4051401380261d5401687f10db6106403688188027001c0228015004a167c00c8013003e00cc19f86d08033056c0378177005a269c1648069006611242ce86d90c8e00c4162845b082e0f5c075863b0a1618241348056802b) (q (ReplayFast.packedGroup 2 0xed41fa40018052001c004859d004a1dbc001801302be0a24175801105920014007867b0af6156c04981bb002e258c4d5860d0c1e15bc41486170baa20ec34482a5006e023c04c818d0d5e0002009c00501261dbc00180170a46063c09487cd00161fea008c17b0636006c015876f0022057c0d881730142) (ReplayFast.packedGroup 1 0x85a50005000601a800112ad000e016811d000300e40148009000e01340018029000e0024002800d0002003c00280350f9e002c3fe400f8252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h120 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4147,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1058,Z2223,Z3564⟩,⟨Z410,(R (R Z1389 u89 89) u123 123),Z2430,Z3880⟩,⟨Z598,Z1586,(R u37 Z2719 37),Z3982⟩,⟨(R u1 Z823 1),Z1868,(R u122 Z3201 122),Z4058⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1137 7),Z2250,Z3633⟩,⟨Z467,Z1447,Z2511,Z3922⟩,⟨Z675,Z1633,(R Z2805 u120 120),(R Z4001 u22 22)⟩,⟨Z897,(R u101 Z1934 101),(R u64 (R u60 Z3277 60) 64),(R Z4075 u120 120)⟩⟩,⟨⟨Z160,Z1182,Z2329,Z3722⟩,⟨Z499,Z1510,Z2616,Z3943⟩,⟨(R u71 Z739 71),Z1712,(R u57 Z2924 57),Z4021⟩,⟨Z944,Z2050,Z3339,Z4103⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1310 u28 28) u58 58),Z2371,Z3789⟩,⟨Z546,Z1541,Z2657,Z3962⟩,⟨Z787,Z1788,(R u57 Z3012 57),Z4039⟩,⟨Z999,Z2161,Z3433,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,Z2227,Z3570⟩,⟨(R (R Z436 u89 89) u105 105),(R (R Z1393 u89 89) u123 123),Z2439,Z3898⟩,⟨Z609,Z1591,(R (R Z2748 u113 113) u125 125),Z3987⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1889 101),Z3237,Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1146 7),Z2258,Z3663⟩,⟨Z473,Z1471,Z2557,Z3927⟩,⟨Z682,Z1643,Z2843,(R Z4006 u22 22)⟩,⟨Z905,(R u101 Z1938 101),(R u64 Z3288 64),Z4083⟩⟩,⟨⟨Z181,Z1213,Z2348,Z3754⟩,⟨Z515,Z1519,(R (R Z2641 u113 113) u123 123),Z3947⟩,⟨(R u71 Z748 71),Z1735,(R u57 Z2928 57),Z4025⟩,⟨Z950,(R Z2061 u120 120),Z3359,Z4108⟩⟩,⟨⟨Z334,(R (R Z1314 u28 28) u58 58),Z2378,Z3823⟩,⟨(R Z570 u28 28),Z1551,(R u60 Z2662 60),Z3967⟩,⟨Z794,Z1817,(R u64 (R u60 Z3057 60) 64),Z4043⟩,⟨Z1007,Z2179,Z3458,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4157,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1122,(R u60 Z2235 60),Z3578⟩,⟨Z450,Z1426,Z2468,Z3905⟩,⟨Z631,Z1597,Z2786,Z3992⟩,⟨Z873,(R u101 Z1898 101),(R (R Z3262 u123 123) u128 128),Z4067⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1165 71),Z2267,Z3707⟩,⟨Z480,(R (R Z1498 u89 89) u125 125),(R u122 Z2587 122),(R Z3932 u120 120)⟩,⟨Z702,(R Z1657 u128 128),(R Z2855 u120 120),(R Z4011 u22 22)⟩,⟨Z914,(R u37 (R u7 Z1971 7) 37),Z3322,Z4090⟩⟩,⟨⟨Z187,Z1225,Z2359,Z3769⟩,⟨Z526,Z1530,Z2647,Z3952⟩,⟨Z758,Z1753,(R u122 (R u121 Z2979 121) 122),Z4029⟩,⟨Z970,Z2117,Z3385,Z4113⟩⟩,⟨⟨(R u71 Z361 71),Z1358,Z2404,Z3835⟩,⟨Z577,Z1566,(R u60 Z2667 60),Z3972⟩,⟨Z798,Z1834,(R u57 Z3116 57),Z4048⟩,⟨Z1017,Z2194,Z3505,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4163 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1126,(R u60 Z2239 60),Z3610⟩,⟨Z457,Z1434,(R Z2486 u128 128),Z3910⟩,⟨(R Z647 u69 69),Z1605,Z2799,Z3997⟩,⟨Z891,(R u37 Z1910 37),(R u64 (R u60 Z3271 60) 64),Z4071⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1172 71),(R u101 Z2304 101),Z3713⟩,⟨Z490,Z1503,Z2601,Z3938⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1677 1) 37),(R u64 Z2874 64),(R Z4016 u22 22)⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),Z3328,(R Z4096 u120 120)⟩⟩,⟨⟨Z287,(R u57 Z1248 57),Z2367,Z3782⟩,⟨Z538,Z1536,Z2651,(R Z3956 u120 120)⟩,⟨Z771,Z1763,(R u60 (R u57 Z3000 57) 60),Z4034⟩,⟨(R Z995 u28 28),(R Z2141 u58 58),Z3401,Z4120⟩⟩,⟨⟨(R u71 Z368 71),(R Z1365 u28 28),Z2418,Z3866⟩,⟨Z594,Z1582,Z2689,Z3978⟩,⟨Z802,Z1861,(R u57 Z3124 57),Z4053⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3515,Z4142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1060,Z2224,Z3566⟩,⟨(R u65 Z415 65),(R (R Z1390 u89 89) u123 123),Z2432,Z3881⟩,⟨Z599,Z1588,(R u101 Z2729 101),Z3983⟩,⟨(R u65 Z840 65),Z1869,(R u122 Z3203 122),Z4059⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1139 7),Z2253,Z3644⟩,⟨Z469,Z1468,Z2541,Z3923⟩,⟨Z678,Z1634,Z2806,(R Z4002 u22 22)⟩,⟨Z901,(R u101 Z1935 101),(R u64 (R u60 Z3281 60) 64),Z4077⟩⟩,⟨⟨Z163,(R Z1206 u22 22),Z2336,Z3724⟩,⟨Z503,Z1512,Z2618,Z3944⟩,⟨(R u71 Z742 71),Z1726,(R u57 Z2925 57),Z4022⟩,⟨Z945,Z2052,Z3351,Z4105⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1311 u28 28) u58 58),Z2373,Z3792⟩,⟨Z550,Z1542,(R u60 Z2658 60),Z3963⟩,⟨Z788,Z1799,(R u57 Z3013 57),Z4040⟩,⟨Z1000,(R Z2165 u105 105),Z3437,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1106,(R u60 Z2229 60),Z3572⟩,⟨Z440,Z1421,Z2463,Z3900⟩,⟨Z626,Z1592,Z2753,Z3988⟩,⟨Z864,(R u101 Z1891 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4064⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1149 7),Z2260,Z3665⟩,⟨Z477,(R (R Z1495 u89 89) u125 125),(R Z2562 u58 58),Z3928⟩,⟨Z697,(R Z1654 u128 128),Z2847,(R Z4008 u22 22)⟩,⟨Z906,(R u101 Z1939 101),Z3317,Z4085⟩⟩,⟨⟨Z184,Z1219,Z2353,Z3755⟩,⟨Z522,Z1527,(R (R Z2642 u113 113) u123 123),Z3948⟩,⟨(R u71 Z749 71),Z1750,(R (R u57 Z2929 57) u58 58),Z4026⟩,⟨Z952,(R u57 Z2067 57),Z3375,Z4109⟩⟩,⟨⟨(R u7 Z335 7),Z1331,Z2380,Z3824⟩,⟨(R Z572 u28 28),Z1553,Z2663,Z3968⟩,⟨Z795,Z1818,(R u64 (R u60 Z3058 60) 64),Z4044⟩,⟨Z1008,Z2183,Z3469,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4158 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1123,Z2236,Z3579⟩,⟨Z452,Z1428,(R Z2482 u128 128),Z3906⟩,⟨Z632,Z1598,Z2788,Z3993⟩,⟨Z879,(R u101 Z1899 101),(R u64 (R u60 Z3265 60) 64),Z4068⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1167 71),(R u37 Z2278 37),Z3708⟩,⟨Z481,(R (R Z1499 u89 89) u125 125),(R Z2590 u113 113),Z3935⟩,⟨Z704,(R Z1658 u128 128),(R Z2856 u120 120),(R Z4012 u22 22)⟩,⟨Z915,(R u37 (R u7 Z1973 7) 37),Z3324,Z4091⟩⟩,⟨⟨Z189,(R Z1231 u120 120),Z2362,Z3775⟩,⟨Z529,Z1531,Z2648,Z3953⟩,⟨Z759,Z1754,(R u122 (R u121 Z2980 121) 122),(R Z4030 u120 120)⟩,⟨Z973,Z2126,Z3386,Z4114⟩⟩,⟨⟨(R u71 Z364 71),(R Z1362 u28 28),Z2409,Z3841⟩,⟨Z579,Z1577,Z2676,Z3973⟩,⟨Z799,Z1842,(R u57 Z3117 57),Z4049⟩,⟨Z1018,Z2195,Z3508,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4164 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1127,(R u60 Z2240 60),Z3613⟩,⟨Z458,Z1437,(R Z2487 u128 128),Z3916⟩,⟨(R Z649 u69 69),Z1606,(R Z2800 u120 120),Z3998⟩,⟨Z892,(R u37 Z1911 37),(R u64 Z3272 64),Z4072⟩⟩,⟨⟨Z141,(R u71 Z1174 71),(R u101 Z2311 101),Z3715⟩,⟨Z491,Z1504,Z2604,Z3940⟩,⟨(R u7 Z722 7),(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57),Z4017⟩,⟨Z926,(R u101 (R u71 Z1999 71) 101),Z3333,Z4099⟩⟩,⟨⟨Z290,(R u57 Z1250 57),Z2368,Z3783⟩,⟨Z541,Z1537,(R u60 Z2652 60),Z3958⟩,⟨Z782,Z1765,(R u60 (R u57 Z3001 57) 60),Z4035⟩,⟨(R Z996 u28 28),(R Z2142 u58 58),Z3427,(R Z4124 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1366 u28 28),Z2420,Z3868⟩,⟨Z595,Z1583,(R (R Z2694 u120 120) u124 124),Z3979⟩,⟨Z803,Z1865,Z3158,Z4055⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2220 u105 105) u123 123),Z3524,(R Z4143 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4149 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1072 u69 69),Z2225,Z3568⟩,⟨(R u65 Z418 65),(R (R Z1391 u89 89) u123 123),Z2434,Z3890⟩,⟨Z602,Z1589,(R u101 Z2736 101),Z3984⟩,⟨(R u65 Z843 65),Z1870,(R (R Z3208 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1141 7),Z2254,Z3651⟩,⟨Z470,Z1469,Z2544,Z3924⟩,⟨Z679,Z1637,Z2829,(R Z4004 u22 22)⟩,⟨Z902,(R u101 Z1936 101),(R u64 (R u60 Z3282 60) 64),Z4078⟩⟩,⟨⟨Z164,Z1209,Z2340,Z3733⟩,⟨Z509,Z1513,Z2619,Z3945⟩,⟨(R u71 Z745 71),Z1729,(R u57 Z2926 57),Z4023⟩,⟨Z947,Z2055,Z3352,Z4106⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1312 u28 28) u58 58),Z2375,Z3811⟩,⟨Z555,Z1543,Z2660,Z3964⟩,⟨Z790,Z1813,(R u57 Z3014 57),Z4041⟩,⟨Z1004,Z2170,Z3439,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4154 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1110,(R u60 Z2231 60),Z3574⟩,⟨Z444,Z1422,Z2465,(R Z3902 u22 22)⟩,⟨Z628,Z1594,Z2758,Z3990⟩,⟨Z866,(R u101 Z1892 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4065⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1161 71),Z2262,Z3666⟩,⟨Z478,(R (R Z1496 u89 89) u125 125),(R Z2563 u58 58),Z3930⟩,⟨Z699,(R Z1655 u128 128),Z2850,(R Z4009 u22 22)⟩,⟨Z907,(R u101 Z1940 101),Z3319,Z4086⟩⟩,⟨⟨Z185,Z1220,Z2356,Z3756⟩,⟨Z523,Z1528,(R (R Z2644 u113 113) u123 123),Z3949⟩,⟨(R u71 Z751 71),Z1751,(R u122 (R u121 Z2977 121) 122),Z4027⟩,⟨Z961,(R u57 Z2070 57),Z3382,(R Z4110 u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1335 u89 89),Z2381,Z3830⟩,⟨Z573,Z1564,(R u60 Z2664 60),Z3970⟩,⟨Z796,Z1822,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4045⟩,⟨Z1009,Z2191,Z3472,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1124,(R u60 Z2237 60),Z3589⟩,⟨Z453,Z1431,(R Z2484 u128 128),Z3908⟩,⟨Z635,Z1600,Z2797,Z3994⟩,⟨Z880,(R u101 Z1901 101),(R u64 (R u60 Z3269 60) 64),Z4069⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1169 71),(R u37 Z2291 37),Z3710⟩,⟨Z483,Z1500,Z2594,Z3936⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1666 1) 37),Z2863,(R (R Z4013 u22 22) u120 120)⟩,⟨Z917,(R u37 (R u7 Z1974 7) 37),Z3325,Z4092⟩⟩,⟨⟨Z247,(R u57 Z1239 57),Z2365,Z3776⟩,⟨Z531,Z1534,(R u60 Z2649 60),Z3954⟩,⟨Z769,Z1760,(R u122 (R u121 Z2981 121) 122),Z4032⟩,⟨(R Z992 u28 28),Z2132,Z3388,Z4115⟩⟩,⟨⟨(R u71 Z365 71),(R Z1363 u28 28),Z2411,Z3854⟩,⟨Z588,Z1580,Z2677,Z3974⟩,⟨Z800,Z1856,(R u57 Z3118 57),Z4050⟩,⟨Z1020,(R (R Z2217 u105 105) u123 123),Z3509,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4167,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u60 Z2242 60),Z3620⟩,⟨Z459,(R Z1444 u124 124),(R u57 Z2490 57),Z3919⟩,⟨(R Z651 u69 69),(R u64 Z1610 64),(R Z2801 u120 120),(R Z3999 u22 22)⟩,⟨Z894,(R u101 Z1932 101),(R u64 (R u60 Z3275 60) 64),Z4073⟩⟩,⟨⟨Z155,(R u71 Z1175 71),(R u101 Z2317 101),Z3716⟩,⟨Z493,Z1506,Z2610,(R Z3941 u22 22)⟩,⟨(R u7 Z725 7),(R u101 (R u65 Z1692 65) 101),(R u57 Z2921 57),Z4018⟩,⟨Z928,(R u101 (R u71 Z2000 71) 101),Z3335,Z4100⟩⟩,⟨⟨Z293,(R u57 Z1251 57),Z2369,Z3784⟩,⟨Z543,Z1539,(R u60 Z2655 60),Z3959⟩,⟨Z783,Z1773,(R u60 (R u57 Z3002 57) 60),Z4037⟩,⟨Z997,(R Z2143 u58 58),Z3428,(R Z4125 u120 120)⟩⟩,⟨⟨(R u71 Z370 71),Z1384,Z2424,Z3875⟩,⟨Z596,Z1584,(R u37 Z2703 37),(R Z3980 u22 22)⟩,⟨Z804,Z1866,Z3167,Z4056⟩,⟨Z1051,(R Z2221 u123 123),Z3545,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1075 u69 69),(R u60 Z2226 60),Z3569⟩,⟨(R u65 Z424 65),(R Z1392 u123 123),Z2435,Z3896⟩,⟨Z605,Z1590,(R u101 Z2742 101),Z3986⟩,⟨(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z3211,(R Z4061 u120 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1145 7),Z2256,Z3658⟩,⟨Z472,Z1470,Z2553,Z3926⟩,⟨Z680,Z1638,Z2830,(R Z4005 u22 22)⟩,⟨Z903,(R u101 Z1937 101),(R u64 (R u60 Z3283 60) 64),Z4080⟩⟩,⟨⟨Z179,Z1210,Z2342,Z3746⟩,⟨Z512,Z1516,Z2639,Z3946⟩,⟨(R u71 Z746 71),Z1732,(R u57 Z2927 57),Z4024⟩,⟨Z948,(R Z2060 u120 120),Z3353,Z4107⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1313 u58 58),Z2377,Z3820⟩,⟨(R Z569 u28 28),Z1546,(R u60 Z2661 60),Z3965⟩,⟨Z791,Z1814,(R u57 Z3015 57),Z4042⟩,⟨Z1005,Z2172,Z3456,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4156,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,(R u60 Z2233 60),Z3577⟩,⟨Z446,Z1425,Z2466,Z3904⟩,⟨Z629,Z1595,(R Z2777 u22 22),Z3991⟩,⟨Z868,(R u101 Z1895 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4066⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1163 71),Z2264,Z3670⟩,⟨Z479,(R Z1497 u125 125),(R Z2565 u58 58),(R Z3931 u120 120)⟩,⟨Z701,(R Z1656 u128 128),(R Z2853 u120 120),(R Z4010 u22 22)⟩,⟨Z909,(R u101 Z1941 101),Z3321,Z4088⟩⟩,⟨⟨Z186,Z1222,Z2358,Z3763⟩,⟨Z525,Z1529,(R (R Z2646 u113 113) u123 123),Z3951⟩,⟨Z754,Z1752,(R u122 (R u121 Z2978 121) 122),Z4028⟩,⟨Z964,(R u57 Z2074 57),Z3384,Z4112⟩⟩,⟨⟨(R u7 Z340 7),Z1341,Z2382,Z3833⟩,⟨Z576,Z1565,(R u60 Z2665 60),Z3971⟩,⟨Z797,Z1828,(R u57 Z3112 57),(R Z4046 u120 120)⟩,⟨Z1011,Z2193,Z3498,(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4161,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1125,Z2238,Z3591⟩,⟨Z456,Z1432,(R Z2485 u128 128),Z3909⟩,⟨Z641,Z1604,Z2798,(R Z3995 u120 120)⟩,⟨Z884,(R u101 (R Z1904 u69 69) 101),(R u64 (R u60 Z3270 60) 64),Z4070⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1171 71),Z2299,Z3712⟩,⟨Z485,Z1501,Z2597,Z3937⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1672 1) 37),(R u64 Z2868 64),(R Z4015 u22 22)⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),Z3326,(R Z4095 u120 120)⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u57 Z1242 57),Z2366,Z3780⟩,⟨Z535,Z1535,Z2650,Z3955⟩,⟨Z770,Z1761,(R u122 (R u121 Z2982 121) 122),Z4033⟩,⟨(R Z994 u28 28),(R Z2140 u58 58),Z3390,Z4116⟩⟩,⟨⟨(R u71 Z366 71),(R Z1364 u28 28),Z2414,Z3861⟩,⟨Z593,Z1581,Z2683,(R Z3976 u120 120)⟩,⟨Z801,Z1857,(R u57 Z3123 57),Z4052⟩,⟨Z1021,(R Z2218 u105 105),Z3512,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1135 7),(R u60 Z2243 60),Z3632⟩,⟨Z460,(R Z1446 u124 124),(R u57 Z2493 57),Z3921⟩,⟨Z652,(R u64 Z1616 64),(R Z2802 u120 120),(R Z4000 u22 22)⟩,⟨Z895,(R u101 Z1933 101),(R u64 (R u60 Z3276 60) 64),Z4074⟩⟩,⟨⟨Z158,Z1177,(R (R Z2325 u105 105) u125 125),Z3718⟩,⟨Z496,Z1507,Z2615,Z3942⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),(R u57 Z2922 57),Z4019⟩,⟨Z940,Z2048,Z3337,Z4102⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1288,Z2370,Z3786⟩,⟨Z545,Z1540,(R u60 Z2656 60),(R Z3961 u22 22)⟩,⟨Z785,Z1787,(R u60 (R u57 Z3003 57) 60),Z4038⟩,⟨Z998,Z2154,Z3432,Z4128⟩⟩,⟨⟨Z386,(R Z1388 u89 89),Z2427,Z3876⟩,⟨Z597,Z1585,(R u37 Z2716 37),Z3981⟩,⟨(R u1 Z814 1),Z1867,(R Z3183 u58 58),Z4057⟩,⟨Z1054,(R (R Z2222 u105 105) u123 123),Z3563,Z4146⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
