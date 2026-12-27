import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 141841429315590) (lf 3490145) (lf 141841429315590) (lf 141841429315590)) (lf 123708011454617) (lf 8560262142083443769540) (lf 1117024664621465800)) (node (node (lf 5435957257) (lf 13422362631) (lf 5435957257) (lf 5435957257)) (lf 7449468967) (lf 6107603027) (lf 8892402629997261095088)) (node (node (lf 100615985504407) (lf 16107503728) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 8265118743802991411352) (lf 141303956250817)) (node (node (lf 121506840682637) (lf 15436636262) (lf 121506840682637) (lf 121506840682637)) (lf 1441187619047604256) (lf 1843297) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 5436448837) (lf 7584194637)) (node (node (lf 1543675923) (lf 16912449543) (lf 1543675923) (lf 1543675923)) (lf 1369129474381430800) (lf 1761367) (lf 2040021)) (node (node (lf 10330320810210796666888) (lf 102266795671606) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466222637226) (lf 68725987057755) (lf 3416479)) (node (node (lf 4228112407) (lf 14227767375) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 1044936280432255112) (lf 663631) (lf 7584210991)) (node (node (lf 5704425491) (lf 126454038577176) (lf 5704425491) (lf 5704425491)) (lf 132503030800529) (lf 1777753) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 13087752250) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 123709890978005) (lf 3358995)) (node (node (lf 35736342749213) (lf 126458065109076) (lf 35736342749213) (lf 35736342749213)) (lf 117111478853765) (lf 61029942616103) (lf 3195211))) (node (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (lf 130304812884139) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 954848893111279748) (lf 131951865233436) (lf 954848893111279748) (lf 954848893111279748)) (lf 11437512784544503578646) (lf 136904298930391) (lf 1153060608667254972)) (node (node (lf 102815008776339) (lf 116561118134336) (lf 102815008776339) (lf 102815008776339)) (lf 106115691405487) (lf 9298154428528259072156) (lf 3391773)) (node (node (lf 87046200935750735069642768) (lf 16644964464) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 44535120453701) (lf 130857387475110) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 8265006124671624773776) (lf 8560262142083443753096) (lf 7449960491)) (node (node (lf 9731940489) (lf 14227767303) (lf 9731940489) (lf 9731940489)) (lf 12819243183) (lf 102157552558725185994768402) (lf 1007735)) (node (node (lf 118208171532435) (lf 12483657786) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184553) (lf 9150593986187708924056) (lf 1157563658807279808)) (node (node (lf 8117288054694580748428) (lf 2031811) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 141300197744829) (lf 53332287299617) (lf 3506485))) (node (node (node (lf 188423) (lf 3375473) (lf 188423) (lf 188423)) (lf 6715398561535624495238) (lf 7315628109) (lf 139104127639725)) (node (node (lf 3422740499) (lf 11543969816) (lf 3422740499) (lf 3422740499)) (lf 132503030849709) (lf 52232641372183) (lf 974935)) (node (node (lf 10330573015638421454856) (lf 109963377180726) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 104466155389082) (lf 68725718605853) (lf 3178761)) (node (node (lf 10805829787) (lf 15033172047) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 9445746397715736690848) (lf 3522881))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 163834346455083) (lf 1712335) (lf 132507192090855)) (node (node (lf 5704491029) (lf 11275567132) (lf 5704491029) (lf 5704491029)) (lf 483379) (lf 53332287348809) (lf 8389615675)) (node (node (lf 7969822190145161560200) (lf 116560715481146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35738356211759) (lf 139103053766813) (lf 3277079)) (node (node (lf 53330676293663) (lf 123159664394326) (lf 53330676293663) (lf 53330676293663)) (lf 954873085387358340) (lf 108203214782563847118798918) (lf 3342667))) (node (node (node (lf 385055) (lf 10469212167) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 132505178579145) (lf 13577312604388730732592)) (node (node (lf 30238650343447) (lf 12215189558) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091735) (lf 136903762043033) (lf 1720442135784570974)) (node (node (lf 981886983952621714) (lf 131954281152576) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 6510338139) (lf 3522847)) (node (lf 123705863954589) (lf 99135754527527676485877828) (lf 62129454243913) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 1368103) (lf 1794253) (lf 15906726059)) (node (node (lf 10805715081) (lf 15033171975) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 51133264076869) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 1695916) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1116994424628641944) (lf 6241869851) (lf 3195139)) (node (node (lf 8117414157133615890572) (lf 13893173320) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 141300197744817) (lf 12986944728738332016672) (lf 3424567))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (lf 101716168335497) (lf 15906513101) (lf 139104127393965)) (node (node (lf 10403094675) (lf 10201096216) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 103367511432038939215052822) (lf 7986667575)) (node (node (lf 88520954929289) (lf 117659958689846) (lf 88520954929289) (lf 88520954929289)) (lf 103916399599773) (lf 68725987057741) (lf 3326217)) (node (node (lf 10671579287) (lf 16107044943) (lf 10671579287) (lf 10671579287)) (lf 1630403) (lf 7181492323) (lf 3260743))) (node (node (node (lf 6198790635083801870468) (lf 3473789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 1712209) (lf 1080995317913600174)) (node (node (lf 117108525670547) (lf 105563585773596) (lf 117108525670547) (lf 117108525670547)) (lf 3959840787) (lf 53332287332377) (lf 2072701)) (node (node (lf 50031738724379) (lf 131953878499386) (lf 50031738724379) (lf 50031738724379)) (lf 4362592287) (lf 123709890863261) (lf 3424537)) (node (node (lf 35736342732817) (lf 138552827412566) (lf 35736342732817) (lf 35736342732817)) (lf 98530627489893313900199942) (lf 108203214782563297027211302) (lf 3244369))) (node (node (node (lf 1302663) (lf 1409031) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 123709085524113) (lf 141303419363505)) (node (node (lf 47832446984211) (lf 1597608) (lf 47832446984211) (lf 47832446984211)) (lf 104465954168998) (lf 136903762026697) (lf 1720439936224313406)) (node (node (lf 51129505521685) (lf 1695811) (lf 51129505521685) (lf 51129505521685)) (lf 864796144299262110) (lf 6376087639) (lf 3260711)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 132506789404841) (lf 3277149)))) (node (node (node (node (lf 10000343173) (lf 3506535) (lf 10000343173) (lf 10000343173)) (lf 96218610196643) (lf 1794243) (lf 7584194667)) (node (node (lf 14027071633) (lf 16107044871) (lf 14027071633) (lf 14027071633)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 811059)) (node (node (lf 18143619768341) (lf 15436447846) (lf 18143619768341) (lf 18143619768341)) (lf 94905178124557991190806554) (lf 14967070875) (lf 3285391)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (lf 141300197630113) (lf 141302345490641) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (lf 1044936280432255142) (lf 15906611405) (lf 62129856929895)) (node (node (lf 1677893651) (lf 13892780056) (lf 1677893651) (lf 1677893651)) (lf 132504104607917) (lf 999917878962077846) (lf 16712016089)) (node (node (lf 119309428007061) (lf 16644489270) (lf 119309428007061) (lf 119309428007061)) (lf 139101174472877) (lf 51132995575837) (lf 3244303)) (node (node (lf 14966579351) (lf 16912449615) (lf 14966579351) (lf 14966579351)) (lf 5704851525) (lf 860229) (lf 3424585))) (node (node (node (lf 147339658526733) (lf 3383707) (lf 147339658526733) (lf 147339658526733)) (lf 1053937981860438178) (lf 53331750395921) (lf 62129856946257)) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 119311441764553) (lf 1711436586065690716)) (node (node (lf 87421711769747) (lf 13087801408) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 9298167940976811344076) (lf 3195163)) (node (node (lf 53328528744465) (lf 138553498501216) (lf 53328528744465) (lf 53328528744465)) (lf 7896134315035445444742) (lf 130857454854310) (lf 3391829))) (node (node (node (lf 1187857) (lf 12482723847) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 8265082710607389065360) (lf 132506789224625)) (node (node (lf 84023517546408279781031942) (lf 14228455508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 104465886920854) (lf 123709622395033) (lf 141304224686305)) (node (node (lf 88521223397517) (lf 14362894422) (lf 88521223397517) (lf 88521223397517)) (lf 35738356162593) (lf 123710025195679) (lf 3244331)) (node (lf 123705863938193) (lf 119310502125705) (lf 136905372803273) (lf 3342687))))) (node (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 8560226109437932765320) (lf 1925227)) (node (node (lf 3288604689) (lf 13422878792) (lf 3288604689) (lf 3288604689)) (lf 7449600047) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 118208171548823) (lf 2031784) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 9150593986187843240088) (lf 141303956119745)) (node (node (lf 121506572181645) (lf 16107044931) (lf 121506572181645) (lf 121506572181645)) (lf 1441187619047604256) (lf 53332690051105) (lf 3391797))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 882786900221427845) (lf 882786900221427845)) (lf 127005875314855) (lf 6241787981) (lf 8389501005)) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (lf 1369155862660497424) (lf 52232775721031) (lf 2072789)) (node (node (lf 84628054144109948558278664) (lf 105565330604086) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 104466222637210) (lf 53332555816989) (lf 3449251)) (node (node (lf 6375596055) (lf 14228774996) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 8302034753247350751392) (lf 3375425))) (node (node (node (lf 110510650499205) (lf 3449251) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 647239) (lf 7449960551)) (node (node (lf 1946361877) (lf 131951596797976) (lf 1946361877) (lf 1946361877)) (lf 132504104607889) (lf 53332287348821) (lf 1024123)) (node (node (lf 7969822190145161576596) (lf 109963645616186) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356244527) (lf 139103322218715) (lf 3178773)) (node (node (lf 53328528793629) (lf 131955623329876) (lf 53328528793629) (lf 53328528793629)) (lf 117111747289221) (lf 61029808365639) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125901) (lf 101553310987325458780586000) (lf 13577312605488510992464)) (node (node (lf 1237015) (lf 16644276252) (lf 1237015) (lf 1237015)) (lf 11437512780695877238806) (lf 123709622509721) (lf 8255299679)) (node (node (lf 120409073901723) (lf 117660629778496) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405471) (lf 9298167940976408625308) (lf 3440925)) (node (node (lf 87046201075363972919820304) (lf 138554572243056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 44535120453641) (lf 1908841) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 8265006124671624741008) (lf 876621) (lf 7181459499)) (node (node (lf 10805715085) (lf 14228185172) (lf 10805715085) (lf 10805715085)) (lf 16040468655) (lf 1744981) (lf 974947)) (node (node (lf 118209782145171) (lf 12886310976) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184537) (lf 1794139) (lf 1157561459784024256)) (node (node (lf 8117414157133615939732) (lf 16912449603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691389105) (lf 12986944728738600517712) (lf 3522869))) (node (node (node (lf 319495) (lf 3408241) (lf 319495) (lf 319495)) (lf 8486285992611741450374) (lf 100344827939109294114897932) (lf 139104396091597)) (node (node (lf 5570256915) (lf 100065759117336) (lf 5570256915) (lf 5570256915)) (lf 106114751783081) (lf 103367511432038939215151174) (lf 974903)) (node (node (lf 10330573015638421438472) (lf 12214460470) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115557187757) (lf 53332555767885) (lf 3211529)) (node (node (lf 10805829783) (lf 15034081376) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 1695943) (lf 132507192090799)) (node (node (lf 10182981046451145187346) (lf 11544002588) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 417811) (lf 53332287348761) (lf 1007723)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 35738356211743) (lf 123709890928845) (lf 3326231)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 954875284410613892) (lf 108203214782563847118798886) (lf 3490125))) (node (node (node (lf 9961593105864873607174) (lf 10470088732) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 132506252353741) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 12483625018) (lf 47830836387863) (lf 47830836387863)) (lf 101717107859607) (lf 123709622493385) (lf 1720442135784570942)) (node (node (lf 1286173) (lf 16644571200) (lf 1286173) (lf 1286173)) (lf 105015911309471) (lf 6510338135) (lf 3178785)) (node (lf 106113677910169) (lf 99135164195684672269221896) (lf 7584161865) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 56628540203047) (lf 1925325) (lf 16040943787)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 51133264076821) (lf 1007699)) (node (node (lf 7896026205551489900678) (lf 14228488276) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1531963) (lf 6376087579) (lf 3227907)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 141300197744801) (lf 12986944727638820388896) (lf 3473719))) (node (node (node (lf 1368199) (lf 3506545) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 10403111059) (lf 13087473688) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 119311441649815) (lf 17249018089)) (node (node (lf 119307817394327) (lf 123157516910646) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021037) (lf 53332555702301) (lf 3195149)) (node (node (lf 12819095707) (lf 16107823216) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 893027) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167038635) (lf 53331750395977) (lf 1080995317645164718)) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (lf 417813) (lf 48933972287513) (lf 1711436586065690716)) (node (node (lf 10404368998033204142098) (lf 16644522042) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576148511) (lf 139103322218653) (lf 3473689)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (lf 98531217785703672605851654) (lf 128108608413863) (lf 3342673))) (node (node (node (lf 1433759) (lf 1409159) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 132505178546321) (lf 132507191877809)) (node (node (lf 47832447049751) (lf 13423149128) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168982) (lf 119311307448473) (lf 14093861976347205419070)) (node (node (lf 10477894764999764770828) (lf 14227767363) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 864796144030826654) (lf 6376054815) (lf 3309863)) (node (lf 106113677893785) (lf 99135754527527676485861384) (lf 136904835915977) (lf 3211615)))) (node (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 1925315) (lf 68727060930667)) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 12544200348022960848916) (lf 679987)) (node (node (lf 13745439023113) (lf 16107536496) (lf 13745439023113) (lf 13745439023113)) (lf 103916399583387) (lf 122060556427418) (lf 3293443)) (node (node (lf 6375612447) (lf 131954818023496) (lf 6375612447) (lf 6375612447)) (lf 7121298999747529801888) (lf 141302345474257) (lf 3391803))) (node (node (node (lf 1188963496839159814) (lf 3424627) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 1044931881915957384) (lf 14832738445) (lf 7584211051)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833297) (lf 122060287959190) (lf 16712016057)) (node (node (lf 101715631349897) (lf 138550679928886) (lf 101715631349897) (lf 101715631349897)) (lf 139101174472861) (lf 68725718556701) (lf 3260687)) (node (node (lf 14966841503) (lf 16913129596) (lf 14966841503) (lf 14966841503)) (lf 5704884293) (lf 892997) (lf 3457353))) (node (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064422562) (lf 62128917192777) (lf 62129856946225)) (node (node (lf 954848893111279762) (lf 117658213859356) (lf 954848893111279762) (lf 954848893111279762)) (lf 65425170161703) (lf 136903762043093) (lf 208915598770268)) (node (node (lf 102815008792731) (lf 109964048269376) (lf 102815008792731) (lf 102815008792731)) (lf 4228309039) (lf 8265136760400524181660) (lf 3244315)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 8486430125394151096454) (lf 1071984270166769830) (lf 3424597))) (node (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (lf 3154468903) (lf 8855378520966094717072) (lf 141303419117745)) (node (node (lf 87421443301523) (lf 14362673238) (lf 87421443301523) (lf 87421443301523)) (lf 106115288719529) (lf 136904298930329) (lf 141304224686273)) (node (node (lf 121506572230805) (lf 15033172035) (lf 121506572230805) (lf 121506572230805)) (lf 1441187619047604256) (lf 123710025162911) (lf 3309867)) (node (lf 123708011454621) (lf 128106595147913) (lf 136905372803241) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 8560262138234951729288) (lf 7449976939)) (node (node (lf 5436088337) (lf 1695751) (lf 5436088337) (lf 5436088337)) (lf 11879702699) (lf 6107619411) (lf 9445818464106941382832)) (node (node (lf 118209782161559) (lf 16912810108) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 9150562459341049888920) (lf 141303419248833)) (node (node (lf 121508719730837) (lf 16107724912) (lf 121508719730837) (lf 121508719730837)) (lf 175926222913568) (lf 53332690018385) (lf 3424565))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (lf 127005875298467) (lf 6241755205) (lf 139104396091627)) (node (node (lf 5570207763) (lf 85772107743256) (lf 5570207763) (lf 5570207763)) (lf 97318524526761) (lf 52232775720983) (lf 16913465556)) (node (node (lf 10330573015638421454868) (lf 12214362166) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 855787295844155546) (lf 68725718605909) (lf 3514795)) (node (node (lf 6375858207) (lf 14362001487) (lf 6375858207) (lf 6375858207)) (lf 9445602263833815416992) (lf 9445746397716005191840) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (lf 58827831894059) (lf 778319) (lf 7449927727)) (node (node (lf 46731190542357) (lf 16644243480) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827497320592) (lf 48934106603593) (lf 8389615723)) (node (node (lf 7969822186296669536392) (lf 12482895930) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738356244511) (lf 123709890977949) (lf 3211543)) (node (node (lf 35736342749209) (lf 16644735060) (lf 35736342749209) (lf 35736342749209)) (lf 954875284611965122) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 918828891648401540) (lf 10200743943) (lf 918828891648401540) (lf 918828891648401540)) (lf 846773498580123788) (lf 101553901283135817486237712) (lf 13577312605488510992432)) (node (node (lf 30238247673875) (lf 138548935098396) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503480342) (lf 136903762043081) (lf 7986733119)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 106115691372719) (lf 1826911) (lf 3490077)) (node (node (lf 88521357631641) (lf 16913465468) (lf 88521357631641) (lf 88521357631641)) (lf 57729796874309) (lf 7584161895) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 11476983971) (lf 12175328519692063703106) (lf 109412288176133265261609002)) (node (node (lf 11879456909) (lf 14362001415) (lf 11879456909) (lf 11879456909)) (lf 11745452199) (lf 51132995624981) (lf 974931)) (node (node (lf 118209782210711) (lf 1597612) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 6376104027) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115691389089) (lf 12986944728738600517664) (lf 3359031))) (node (node (node (lf 581639) (lf 3441009) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 14027432133) (lf 139104396091565)) (node (node (lf 82814444134824463330082835) (lf 102264782405656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030849705) (lf 103367511432038939215151126) (lf 7986798679)) (node (node (lf 84122774184073) (lf 13893025846) (lf 84122774184073) (lf 84122774184073)) (lf 106115557187741) (lf 68725987057749) (lf 3227913)) (node (node (lf 12819112095) (lf 15435874383) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 843875) (lf 3211591))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (lf 129204361732267) (lf 1827023) (lf 132507192058031)) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (lf 3959873587) (lf 48934106505241) (lf 1007707)) (node (node (lf 32437673631771) (lf 123157785346106) (lf 32437673631771) (lf 32437673631771)) (lf 4362592311) (lf 123709890928797) (lf 3375385)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 1630279) (lf 108203214755541699262988326) (lf 3178833))) (node (node (node (lf 1302673) (lf 1376263) (lf 1302673) (lf 1302673)) (lf 1062952877763674252) (lf 132505178579089) (lf 132507192107185)) (node (node (lf 47832447000599) (lf 12886278208) (lf 47832447000599) (lf 47832447000599)) (lf 105015642742935) (lf 136904298930389) (lf 1720442135784439870)) (node (node (lf 18143888236557) (lf 138551351017536) (lf 18143888236557) (lf 18143888236557)) (lf 864796144299327662) (lf 53332690001951) (lf 3211559)) (node (lf 123705863954585) (lf 99135754491495030974873608) (lf 136905372803303) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 1324087980348203014) (lf 1794255) (lf 130857723322538)) (node (node (lf 14026940553) (lf 15435874311) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 12544200349672429731908) (lf 1007667)) (node (node (lf 7896026205551422750854) (lf 14362706006) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11585104751532957909034) (lf 14967087323) (lf 3252619)) (node (node (lf 2214846491) (lf 117661166649416) (lf 2214846491) (lf 2214846491)) (lf 141300197728433) (lf 123710025212121) (lf 3506487))) (node (node (node (lf 1630343) (lf 3539313) (lf 1630343) (lf 1630343)) (lf 101716705222793) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 84672462880915) (lf 109961363914776) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 122609976533143) (lf 17249018073)) (node (node (lf 119307280507017) (lf 126456051843126) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021021) (lf 68725987057693) (lf 3162383)) (node (node (lf 14966579355) (lf 2031695) (lf 14966579355) (lf 14966579355)) (lf 46734412161093) (lf 811077) (lf 3375433))) (node (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167055019) (lf 62127843418185) (lf 1076488969238724782)) (node (node (lf 117108525703317) (lf 13087506460) (lf 117108525703317) (lf 117108525703317)) (lf 20669939732) (lf 53332287234073) (lf 208915598884972)) (node (node (lf 10404369013426501156891) (lf 138550948364346) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228341815) (lf 121510330736797) (lf 3490073)) (node (node (lf 53330676293661) (lf 131956428636256) (lf 53330676293661) (lf 53330676293661)) (lf 98531217821735768159698950) (lf 131407143297191) (lf 3342675))) (node (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 132506252353681) (lf 141303419347177)) (node (node (lf 84022336846697872777953286) (lf 1376335) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 136903762026649) (lf 141304224751857)) (node (node (lf 10478164982626875818004) (lf 14228676692) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 860289795624386718) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 123705863938201) (lf 110514274869385) (lf 136904835915945) (lf 3277151)))) (node (node (node (node (lf 10000375941) (lf 3359083) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 1925339) (lf 8389501035)) (node (node (lf 7674638256168252833928) (lf 2031623) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 12544200349672429617172) (lf 13651140118577370775602)) (node (node (lf 18143619768329) (lf 2031788) (lf 18143619768329) (lf 18143619768329)) (lf 105015911211163) (lf 1810525) (lf 3326211)) (node (node (lf 2080595991) (lf 16644636744) (lf 2080595991) (lf 2080595991)) (lf 9445602264933595545776) (lf 123709622460577) (lf 3440955))) (node (node (node (lf 1188989885118226438) (lf 3506547) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1044936279962468488) (lf 8707854109071898083468) (lf 7584211047)) (node (node (lf 1946329107) (lf 117657945423896) (lf 1946329107) (lf 1946329107)) (lf 106114751733905) (lf 118761685827734) (lf 16711884985)) (node (node (lf 119307817394313) (lf 105565599039546) (lf 119307817394313) (lf 119307817394313)) (lf 139100905906333) (lf 105180088500219139439820828) (lf 3293455)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 117111747322053) (lf 1603340847951921220) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 103915728511147) (lf 53331750363153) (lf 62129856913457)) (node (node (lf 954846693886673028) (lf 123155772080156) (lf 954846693886673028) (lf 954846693886673028)) (lf 11437260579116744491030) (lf 119311441764505) (lf 17249050861)) (node (node (lf 102814874558611) (lf 12885549120) (lf 102814874558611) (lf 102814874558611)) (lf 4228309023) (lf 9298167940976811344028) (lf 3277083)) (node (node (lf 53330676293649) (lf 16644882534) (lf 53330676293649) (lf 53330676293649)) (lf 8486466157489704943750) (lf 127558852591782) (lf 3473749))) (node (node (node (lf 2214731785) (lf 12885426183) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 8855446076609906966672) (lf 9445818464107210014928)) (node (node (lf 100615582834835) (lf 15033761888) (lf 100615582834835) (lf 100615582834835)) (lf 106115288719513) (lf 136903761928345) (lf 141304224555201)) (node (node (lf 121506572230797) (lf 15033983072) (lf 121506572230797) (lf 121506572230797)) (lf 175926223028272) (lf 1008928926708908190) (lf 3178801)) (node (lf 106113677861009) (lf 128107668971721) (lf 132506789159081) (lf 3408225))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 8264866511433774596240) (lf 8560262142083443769480) (lf 7315742763)) (node (node (lf 5436219409) (lf 1105999) (lf 5436219409) (lf 5436219409)) (lf 11879702695) (lf 5839151123) (lf 9445818463007429755056)) (node (node (lf 100615985488019) (lf 12215222326) (lf 100615985488019) (lf 100615985488019)) (lf 106115288604825) (lf 9150593986187843141784) (lf 1157563659344281824)) (node (node (lf 6936696433977169445004) (lf 2031683) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115691421873) (lf 53332690018337) (lf 3473717))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 7315497029) (lf 132507057873069)) (node (node (lf 1812127763) (lf 11275534360) (lf 1812127763) (lf 1812127763)) (lf 106114751783085) (lf 52232641470487) (lf 974951)) (node (node (lf 10330573011789929414664) (lf 13087719478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103366643761306) (lf 51133398294557) (lf 3547567)) (node (node (lf 86441664369572614550798358) (lf 14362992726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (lf 163831125229611) (lf 909391) (lf 110620845065368920025317422)) (node (node (lf 5704458261) (lf 138548666662936) (lf 5704458261) (lf 5704458261)) (lf 450611) (lf 48934106603545) (lf 8389615707)) (node (node (lf 7969822190145161576584) (lf 13893058618) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362592315) (lf 121510733455517) (lf 3227927)) (node (node (lf 53328528793625) (lf 138552693194836) (lf 53328528793625) (lf 53328528793625)) (lf 918844288368394372) (lf 61029808136231) (lf 3293515))) (node (node (node (lf 253969) (lf 10201653272) (lf 253969) (lf 253969)) (lf 1062952877965025450) (lf 101553901350691461298487312) (lf 13577312605488242360368)) (node (node (lf 47830433718291) (lf 1409192) (lf 47830433718291) (lf 47830433718291)) (lf 93696104730988573316399126) (lf 119311441666201) (lf 7449862207)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115691372703) (lf 53332690034775) (lf 3522845)) (node (lf 106113677910173) (lf 44535120437257) (lf 7047274569) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 11409866915) (lf 1695949) (lf 16040960235)) (node (node (lf 14026940557) (lf 14362402902) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 46734814781461) (lf 974899)) (node (node (lf 6715326495144419672198) (lf 13423181896) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 864792845495894168) (lf 6241869907) (lf 3187075)) (node (node (lf 8117414155484147122316) (lf 13422420040) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 141300197744825) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 1122439) (lf 3457393) (lf 1122439) (lf 1122439)) (lf 97318121824393) (lf 14832771277) (lf 132507057627309)) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 103367511405016791359471638) (lf 7986798647)) (node (node (lf 119307280507029) (lf 116560447045686) (lf 119307280507029) (lf 119307280507029)) (lf 139101174472891) (lf 53332555767837) (lf 3293449)) (node (node (lf 14966595743) (lf 15436734566) (lf 14966595743) (lf 14966595743)) (lf 1614019) (lf 876643) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 1958095) (lf 131407411994799)) (node (node (lf 117108257235091) (lf 102265050841116) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 53332287332425) (lf 1007675)) (node (node (lf 32437539397651) (lf 126456320278586) (lf 32437539397651) (lf 32437539397651)) (lf 4362592303) (lf 139103322218701) (lf 3408153)) (node (node (lf 53328528777241) (lf 16644751446) (lf 53328528777241) (lf 53328528777241)) (lf 56630687899719) (lf 108203214782563847118569510) (lf 3211601))) (node (node (node (lf 1433745) (lf 1376391) (lf 1433745) (lf 1433745)) (lf 1062952877965025420) (lf 132506252353737) (lf 141303419363537)) (node (node (lf 47830836371475) (lf 1376323) (lf 47830836371475) (lf 47830836371475)) (lf 855785096552431766) (lf 123709622493337) (lf 1720442135247568958)) (node (node (lf 51129505521691) (lf 13423370312) (lf 51129505521691) (lf 51129505521691)) (lf 864796144299327646) (lf 6510338079) (lf 3227943)) (node (lf 123708011454623) (lf 99135754527523827993837576) (lf 132506789404873) (lf 3178845)))) (node (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 1324114368627269638) (lf 1925327) (lf 1941613)) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 12544200349672429731860) (lf 811091)) (node (node (lf 1253401) (lf 15033794656) (lf 1253401) (lf 1253401)) (lf 11585104751532957909018) (lf 14832853147) (lf 3260675)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (lf 141300197695649) (lf 123710025212113) (lf 3522871))) (node (node (node (lf 1122313) (lf 3359091) (lf 1122313) (lf 1122313)) (lf 828759099802173576) (lf 13758931085) (lf 1957999)) (node (node (lf 1220629) (lf 10201194520) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 122060287959238) (lf 17249018041)) (node (node (lf 101715094446217) (lf 131953610063926) (lf 101715094446217) (lf 101715094446217)) (lf 106115557073053) (lf 68725718556749) (lf 3211535)) (node (node (lf 12819095703) (lf 2031823) (lf 12819095703) (lf 12819095703)) (lf 5167980613) (lf 893033) (lf 3408201))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (lf 129205167022243) (lf 62128917192781) (lf 1974385)) (node (node (lf 117108257235077) (lf 109961632350236) (lf 117108257235077) (lf 117108257235077)) (lf 1499191) (lf 123709622509781) (lf 208915598884956)) (node (node (lf 10404369013426501148690) (lf 12885450816) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341807) (lf 139103053652125) (lf 3522841)) (node (node (lf 35736342700049) (lf 16644833376) (lf 35736342700049) (lf 35736342700049)) (lf 127008023060679) (lf 130857454854342) (lf 3375445))) (node (node (node (lf 927837191354318982) (lf 12214919222) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 8855446076609906966728) (lf 132507057856721)) (node (node (lf 84023517438318590189256710) (lf 1695912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552431766) (lf 136904298930377) (lf 141304224751809)) (node (node (lf 10478164982626875768844) (lf 14362001475) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1581121) (lf 123710025195735) (lf 3195179)) (node (lf 106113677893777) (lf 128107668906183) (lf 128108608430249) (lf 3318163)))) (node (node (node (node (lf 13221601413) (lf 3539307) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 1053962173398220994) (lf 8389533805)) (node (node (lf 1204243) (lf 2031751) (lf 1204243) (lf 1204243)) (lf 62126769446929) (lf 990910679573102740) (lf 2072825)) (node (node (lf 18143619751945) (lf 16912842876) (lf 18143619751945) (lf 18143619751945)) (lf 855787295844155546) (lf 53332555817045) (lf 3350935)) (node (node (lf 6375596059) (lf 138551887888456) (lf 6375596059) (lf 6375596059)) (lf 9445602264933595545760) (lf 141302345375905) (lf 3522875))) (node (node (node (lf 84122371432581) (lf 3539315) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 1695823) (lf 62129856897071)) (node (node (lf 46731190509587) (lf 123155503644696) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607913) (lf 122060220711062) (lf 141303956185305)) (node (node (lf 6789122479188201341064) (lf 12482797626) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135011022429847708) (lf 105181121531399715726917660) (lf 3326223)) (node (node (lf 18144022470681) (lf 123159530176596) (lf 18144022470681) (lf 18144022470681)) (lf 112713432342661) (lf 1892455) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 3473791) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292621) (lf 62127843385361) (lf 62129856716849)) (node (node (lf 954848892909928580) (lf 126454307012636) (lf 954848892909928580) (lf 954848892909928580)) (lf 11437512784544503578662) (lf 123709622509769) (lf 16980484317)) (node (node (lf 120409073885339) (lf 13893107776) (lf 120409073885339) (lf 120409073885339)) (lf 106115691405495) (lf 9298167940976811278492) (lf 3326235)) (node (node (lf 87045020344130017658339344) (lf 138553901154406) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1646665) (lf 1071984270166769830) (lf 3490133))) (node (node (node (lf 3288473609) (lf 12886007872) (lf 3288473609) (lf 3288473609)) (lf 4228243495) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 118207768879251) (lf 15436415078) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184567) (lf 9150593986187843240136) (lf 141303956250849)) (node (node (lf 103914654638229) (lf 15435874371) (lf 103914654638229) (lf 103914654638229)) (lf 175926223028256) (lf 1004422578034032798) (lf 3309873)) (node (lf 123705863905425) (lf 128107132035209) (lf 136904835670185) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e9602f81f103211c36422870d00012e8e13a82de974309d43324b9f809e08fa5cec0e3095d1cb6420872c973713f42ff804f08112e66350896a8fbf1f7c40188530fcf1b0c36947238e461f9a549c2fb15252e5e158839c972b138425d4b93941221225c8c2d5171f28cc24b4b8d8bf61bd43604b8b8d9214d436b47c98f9210325c4c2d50f060482503ca0706fd2e1e18786c0970b04ac5c1c78305a92e0616382e296ff1534275849e96fb11741f84a9585ea0bcc1498a9496f72dc45bccae50dad2dde23f84c50772126454e85bc96eb13f42ff804f08092dce2d889f896e314b424b4b6f8bf213dc3604b6d8d26125a5b5c0e901ca280253ac3b914e92da634d849696cf159425f4b658db22d8e572849696c31b54528866894b3086c52c4b5f81da1ac4170431f82b60c7a5aec3cf0b992d6e15b82a700ed0a86150877d8efa01aa405c80b0b792aae0e7859295331b4c405caab10151d5654c87548eaf187c36a475190861d42393c7270ead1cde39b806a96b30f3c5abc5ad0b912d5615f8b5386820e8a5a8c0ff01692d3e11182f0969b116c2c94b4b82160bd23e1c7c3081928e60e6837e8fb328e43ec4a758b5a16f241bc5ad08fe1ab424c8a750fae216441b4b49820a12f25a3c4d103b60492593c0b3164d2d160648b438a5e2d062678b3c967f0ee45454b3d8772127259dc10505e52ce61a082f0966f041459ac30105e52cce063849896630afc3434b2f826208da596c5fd0d0d2cae10d82f08f8b1fc438cc40d0e321f12594c06304dd2c9e0d88168964b200c3aa4b238666094c1364a2f83da28ba590c10505e92b0636483550d562b0436a4b1f80de0adc1ba83a2963b00a401582e28fc721643f14b1b86be0c8a58cc51702cd2c5e0fe82bd060e0e8a3a1c09700ed032e00080cb0e1a21143a14b158c4a19f2589c6490bad2c462bb84b6961f040403b4b0d837a0dfa585c34d06f92c2657e8a35946a1e62583c2ad00ed17062e086ea960b0b0c15780768f7f025c14580768e1f1c3c3df840c960718f42b586ee9603211c3884aff87ba17dc1ec4afd8d861b5257dc843109d2be63078651052e0a441904af780fe01f41c141b5836a14642be4af588fe12b2579c3ef01020fa2578c0c709a60b5434d84988de308e411d8301002e022402946ef8de21a243774aef8d9e0c52576c68f0d2a1bb2575c05f15b52ba60f981f512c92b9e14a828b047d2b9642787db90861f6a104c1ab04112b8e158823695c31aac1aa82e095bf1a5436b4add8af601da56dc76500ee2b660ad836b06451d96125876495af18f43314ad587ae12fa569c15d01692b463e0840c8ecb0da419047258e4a1d92390c7210fb21262567c24f064d1d8e3b18172953f0d8454f4acd8ad61bb2565c1a9156f0c8c19381ad156d2b261528076958f087c1b482ee958b0c342ff8ab88ec727d43b14ac388de13e42d54ac18dda2afe527884894c314b42c9481194c2204255ec35f05e52aee10f8076957313f43604ab7851e01da3b0c84d0ec12ad615a862d0d0d2ace15a82409563088c11e47b190461ec2557c3d709792ab636486d68b3f1b0434f87088413167c1044aab90622142554c21b05e92a9e34f896c954b080427d814695470054550c3af0762101254fc36300ed2a7640588310fb92a4e10f8a929537086c1774a999006214a54bc289152b06b403b4a9386ca0bba3b3c7270ecd2a461558076905720ac403c84d100d2a3e2038405085a0f2a391c7230ffd2a3629a8176951711fc24c4a898a761b62543c3d70bb92a163a28759908e1d62541c59314a7294c3ec4a818612231253fca7f05620ad44b44a7f92160afc48d4a7d8616240a53dc9ef0f4929e6423877694ef15e428d497592ea005253ac47f0d3929ce237840694e313f427c89d694df0c34183896a94db13f427989c49013210c4044941928221ec00a4a6b91da2404380890294d30afc11f4a6789fa139c4e7477190461dc2532c6e914c7293c3fd4a6190b220a252fc3550dd91e36092878d10b21d3252ec06b081a1cdc42387c094b710742af4a5985e20bd40db811094af28441c248019006200252ac58d1097212c529c84d0ff92946507882a947b293c4144857947a215a40ac84310291e5e3938796949f216442b4a4d902a210c42e4a4b8aca1ba2524c85d0f23210c3c84a4784461772522c4ad14872174520c8430fcd28fe0d9851a947b21643d1478b8e4e1e2a51dc1270f071e0c51cc84d0e9d28de34e86d7106e28d642c8848946728643c44a318a761b5a517c1ff00ed28b641b869c94570afc0f583a2945301ac01e8735108a1ca2513c15b0645289602f826e8e7f1ecc38fc06b0e3e1cfa511c20d045928860f7820300ed287e2748994943b0b2436c82d5143727d44274a198e4a1f7a50bc2c905a9284e0ed8a12942b28441bf4a1386fe1b5c508c7a5141f21344254a0d88ea169a505c805141321644084a078f46281642c878c940702543434a01800201ac38888470e6d1c5600087138e2a1c4a4ffc831101527f616382d48f531c9c3d449fb909a1f624fcc001081a1c4c42087c293ef10742b049f58e461e124f9c6c90da927c623a82c10d0927be42687828efb1cd4422877c93db07e40f4807693d717c4111823e93d3250c4f3c9490772125220dc41b002918fe109863f0b95) (ReplayFast.packedGroup 6 0x30e60d981bb0a3530de19c862d0dc12b6e0048ada986b15a42b78a5c815b120c07280ac9867120c24b4c3180260044004881e985f0f5c2f985d6985b2fbc0954c2b94921baa614c9ef0f4a2c2a60fc0c705a9209603588250c8d2fbe3dd8752978f115c52e4bad8c122d46000877b04912a160a98a8501ed2116009884495ff144c1b74adb80260044417473f88861cfc1ea4ad1933a29de34f899e931b038c5d649898d560b7a4c2c8f511de28024c0c1b1016604524bec33100be099209bc23b026e08e230dc29d0c3629724bcc21105c6038c0a08231028525d61988a2492df093c10d820e92b30d7c19582fd07362d6c08082f2924f0ac4183839a921b0b1c42382d511e327bc3c748d586560c741c8826a916715dc28d488b819e2d42439c2cb0e2921ae0ad836b0649219e020809c82c7058c2a08a76863f0cac15382b7063d21662b489f8909b187c480416181f6058405a431f953e0c7c03b4847858e0b8220cc2c705bd05960b28418908b004441e48438e2a188c3e1484192be094c004895f049e094c008881e80eb0cc456d407180e201d241fc6b1183d005644d80149077224c41d4839914620e2418c867106120be44f882e904721dc411481f90fe207a41ec88b12e92076447881c902f225c40b480390d6200a3fbc86f0fed1fae43987ea8f43220c3d0441f88962bfa1d8c03507610a36019828c87bb112c1ee43d988960f621edc44b07b50f5622183d487a7110c1e943d188860f421eac3a907a90f4e1d483d287a30ea41e840138026107a004c009083d0046008841e802b261400a483b92fa005241cc98d002920c64598014905f262400a4823924e005240fc959002920764bc8014902f260400a480391aa00523fbc8f100291fae48680148f4325bc00a4419883200521d8c3b100290ebe1d780148e3b1e8438e47758f421dd23afc7a10ebd1d2e3d0874a8e631e84398440d8fee1032035c7f700d500063fb80008e5f1fdc397471790461c5a3b7c8410edd1d1e42087468f5f21043d747ab908e2b42388c8470e211cce42387328e6b211439a41a78f56069a3a0c8430e811ee642187b88e7b213439e479b909a1e6a215c80308551f5640187ea8f7b200c3de47cb906220ba3e3c831102d1eee41887ba8c1b216430640ad90b202b234ec83d0d391da641f869c8e8320ec34e473d90721a72306c81d0c191ce640f860c89131f54244442b8f9610aa206c7c70819069e3b481a6815b1d04056406b8e7a01aa39ac73500d51c6e39c806a80031c6c00047178e2e000238ec71d00012dce2648bee95770c0455d4b6b97822f1a58fc02916d52be60368b1e8f83111c3e04aeb875a2dca565c33115d52a862278af880eb01d45654a8f95422a3a514c0271451307e2638c1e8c7f1abc31f4a2b860e28aa5d5c5fd17552eb62728aae964718a45914aff87622bfa104c09904112b861668ae0954b0c2c55242158056085207ac02901e9085e015821689130eac244446588821192323c4470c8d15d62228574807b009c01e403b804e00ea1eac02d07a90f4e01683d287a300b41e844638882118a233c44108cd03e601480f881ef00a407b4b6f8be22eb2511c6ff16dd1efe22787be80ab00bc02a4051805e0142029c02f00a511ee224847a88f3112423c447d889211f223bc44908ed04460188110822b00c408a410f8062043a089c03102250a361468a22845700cc1154229806608a2116c033045915f6226857c878b0ebc1e243c7875e0f1a1e4c3af0791194622786508ca7113c329457f889a15fa1eec3b107b90f661d883d88cab113c32a43db87620f6a0dac44d0369309e31e8c258b5a172a611cb6d0dad30861eb85d6983f11fc07684ac8e771cec0354c1d81ee2c060008b010e891e1629d87849837088414c4c1981da252a388c7110001305e0208236982b1e6c426885a9827090c30b826684a309441334c118c6e0a62607c855181b0c5c3cfc7ab0f3d1e6642c8798952f025c54b4c0b82160bca516c85914590aa615d82a900ed302612783208e270944107436f82a60004389875a86db0dbc039836c904311c42d147c1881a191c3e088471041301e18e8264980b1ba4601c565096d1dde42387770491300608682f296d32da416a4b6396c61b5a5ffc07717fb00c401982ee97f7013c0a44bf986622fde129832097eb10bc21c868297e7059c1914bf18ae615c452e476b8ed601aa5f7c58b07c212aa0efc06b03be1dae39a88450ed52fb6037806d06e91e16064878497d71b0c36b473b90461cea5f4c94d0ad6252a5eac341174d2f1e5e38bd487970ebc1e54be7837a0e825f2c6270d052f8e18383a497c306dc05a4bdf81fe12ea5eec47f092d2f6e227844b0bbd2aee17982f102022aea5ecc10502852f5e10f82f097ab1a1434384390c1e107a5e9c6370dd52f460db8076979f145425b4bcd809e051a5e5c433085e1002525c63714952f261b3836500ed2f1e1d783b108012a4615e8a90978b04140a34bc3809202724fbc41313ed2f0622784490d092efe36b8bbd8d2612525ddc3cd177311fc2574bb7883a156257dc45b0cd1158e34486d68abb158c208855c8f0b0b543c28afb0dad2ed60718bb38aca12ea5d8c24f04c92ebe10e824f041d2eb6110864d0bb12eae1608ba9809a08fa2b3c4850ace12aa5d3c6c30dd9)) (q (ReplayFast.packedGroup 6 0xbd41a080e3148a1bba6c7c3dd09ca0f6a6c6ca53092936063658d809b1719043774d8988fe12aa6c3c3e90b9228243da4d85869e0a741c14ca18c3232826c1c0e3028d02a605480f49b031b3452e4d7f8ad630d439f83b707d135f607184b89af71b343744d79929e178c1e68b56978f11845e34d7781da132c5af869b095935d6343867d051619526b9c4ad0d262b326b8c3cd096135be53d82d49adb27ec24b481195ae20442e44d6b8b92206440a87d510ba12ac070c6931a59036e06d800501c135a60fb82bd0749359e2978d6588fe125c2558d6393f61f926b0ca190f292dde2f38b769abf031c4864b778b5a11fc2628b77077214742de8a9d09292dde26283cf0d5a11fc2d683b916ee16f4402880d0fc61ef425784ab07d20fbc2b284510236168427d88ac9abb1a4c5994d5b945a1e026acc47f0916250c26289e89aaf12b462f81249aab073c0924d538faa20626a8cc45129d0d2e1a58d4f83920dfa6a6c147028a352e0f880de9a9328cc16a4d478a5a213c42987db10022dc42c980b7037a05226a2c4db096d34de0ae83229a372d7c68d883e960f1aac0648d448a1f0b04583409f8bc6228c4dc898b1142031469b8d3b13c624142ff85f5133e277c1ed84d30b5a0ee469f89d109c218f43538d430aca15ec25e80e31a8e35244b6809f13f6201c24c849d0b7a143c3f7409f81c61a9c08b89b913162284409874f10b6172c1088d4b1276043c31f809f024a049c03e81bf1401352e178834106be1bcc36789549a93134c06281cd024a34f43a74d4786120c0c4b6893b1a8b0d344864d4389c212da6a0c2c7069a0b8269fc3b90b5a134c35683cf16ee2a2c3eb87dd14121eec2e4865907d1317662e85bc9a7b27bc4fd8af09a7717ec4824d3793b214bc0e784d1018a24142fd85ff13c634dc4cf4d39964a20040928bb50b1934de22d8a831681102623784089a6b1f1c3c94b0f85fa2f2417882f3044e2c3a699c485090e27e212bc257041d15b607580e7140103be52e87c30ada1c540778af494af295c36d4a3d8dd228f43314a5195fa29443324d318aca293c361834d0d561bb2697c2b9066e0e82696c6a90ad61ba2695c6d514a2198a636c6a90fc6293c2558c6d0dd134a617f82f29a4f326450d8aac9a2713446894d258bba175c14a82288fb312643ec81269a4716f434b84949a431bfc23784f70b55347e18b80a70ebf0c5418b860702a61d7c3e44d1d8902149468386d69a371f543ca4a6594ca162a545c4c71515342e268852d1a161b4a68cc7bb0fb9345e2638bdc9a2b134423081d914c1316e1eb85d70bba316c14a841d0ca1344e296847f0d5215ac5b884ad02321632688c355059a315c5248b5e9a1f14b422d86d307e61ee44274d0d89a22dc2509c52d1425342e42787db09393426147825a9a0f213c3ed849499e726a46794d05932e0f5c4e44a25856e2892681c483093134062b28ba6868b065c0d1858c832b0d140ca837e85a30b44241873c99ff1b245184195832a0c5a67ec6430b910d4e16680e906a533ee10882f099c7338c1cd4cf98c0a297267bc3550dd533d644c898314b933ce448897b14b933c60eb83848f8b18ec375453d8f8a14f2677c19d062d33b622084450b1533ae58e887499d31f342314ce78882111c3314ce5807204aa31cc6390b91338e5128bc899c3075c38d4cdf884a1f2266ec6090491336e031843c86a70d4c17047ef8c4218642dd87c90e3a120c05d84988a7f1fbc29f4cd99376004c00480111071335e0ed837e908b268c4224cd58c5a18c44d980130012004400a4cd381c60bca668c35d06b61cda667c8730f8532ee0e985928fe332ec24b84250fe1333665982cd1249332e21184210939332622084450b21115e22b852b0b15109624b842509311fc638c87f10a7d331e388876c998b32ec2ba4cc3890228b2660c3ab074e126265fc1c5068a0dfa65ec1c50346049265dc4810a1a125a65ccb0101f132de0cc819b0dd9078e3b581e2996b111c22286e899670eac1d68a2c990f1b3c2b78c8699631b3c1ab86410dd532be4828cad8d3e240a655c177093a015c1d98022993f23dc64f4ca990be1f1c2e44ca78e822172652c0c718f1328e30b8b76994318843e14c9f8012004c00887f6993b0d1c62a4c9b8d9e28b263fc33918fd20ce419866699330b2460f4c9781c612f264ac6a713b9324e31e86a70dd132460d8818c991f02c406e4c8d81c60492645c4810a3e125a644c63b0c321992643c3590dd9321635489ce990728f433248458012211251cc3471471320617f8c7f874a0e7c1b38b5a98fb12cc17a4c7b86823152618c95f186131e650b89ef0f4a31de1a3837e98eb00a4013812698e7134c263899498e30d1c50b81db18df29ec1bf4c5b98b612f2636c3cd18d718dc2eb4c69869e0d4438d4c678d9e0d1c5664c6585e20bd40db80af0221318e0ed81cd11b931864968013001200444114c5f8fc61d3262ec82b0cc9316e086857d096d20ce400883298b31344062852f092d315e3678acc98ab1b3c6224c538bae177414a865098a31ba4627ca430955313628f852b0f91312e367834706fa215c6224c4988ba114c61a4acd8d522b32623c4e50be6167a622c6a70c7a1baa621c71b0f5e0f4a416c7b9105931062d685cc987f18dc2ec4c3d8f72217261dc5f30bb1) (ReplayFast.packedGroup 6 0x2932301c6030b152dde3e387dc93d314b46ac40ef81de36823efc6371a59124639b871b0e2221cc05c82d488c707dc0f38bc91b2d03be07789510922130434f89550c3e118c4a184e509fa13dc4a588ad129a370429687de88c71a7c4aa80ef12a2187c24884c10772118c27484e1115a253406389e90d26342a231c0ef12a20f7c34f89550c3e1244260846310f6252c1ec847f13d225344758b7717b317d452349e9877217ac1ef861f091614b44f487dd0fb627fc42785bd0fcf1a4436940ef89221304245869f12aa21ec43c893f128a1f9c45684fd09d213ec4a1894b07b2253423f852d13d21f5c3ee87e314121eec4ff80ef129e17b46a840ef8772179c2d686ad079e29d42b38af30b921734311861d050203ba3f3c4910982118c34f89550fce2e3e0638b8f10aa213c3c587db16d12e3e0638adf0dae307c3498b8e8fcf1f9c063869f12aa21e449f89450a4a14dc5ec8943077235e43f087db0f16213c16a869510e61b5430e87c29b2b0ee44a14d7989821a7c4aa8a8b093a252c29684e112991246248830311d52f6634f89550a3a14b429d894d119e366c6cf449188c61b0424885f511d51246248894b08c61b042f1869f12aa253c6bc89510c3e31ac4028a7517b135e623187e70d8131ae5278a09129e1a9c34f89550d8618f43748d791805124623186c1092213145eccda51285124623186c10922253423186c10d3e25543f389510c3e23ac2ff85f512862dde5bb894e892312444a887e78bf623aa248c69f12aa14b430f87df09211f4642786da89231a7c4aa852d08fe122c6d289e888c71a7c4aa84910d421adc35a86b31292118c49e87010e0625444a6861f0a5a1f9c424884f10a228243ed87cb0fa22f6423f894a97b325344a88bd9093a2d041d9894318b6253c5ab85e515ae0f34228840097b302dc06480c7119e22b40f98bd88fa31a7c4aa86a11292118c49e8703129a14b438089510c3e1f9c42787db0d6a1adc248849513d20ecc3e888ea88c723ac34f89550d42252423189510dfe253429686c30dae213c3ed86b50d6e124463589431b2a252c23f849507661f426cac6c306ee365445681db1b753656027810505e60bd40a38293035a0dc2635c94d0a5a1b0c36b884f0fb621ec1ef8db11682031c45681051b2a2d22231c69f12aa0ddc35089490d661adc248861f08c6250c2f588eb18d6351e4278afc98d70ee43ed880914ea16f44a7869704462ccc6d788ac88c7195c1bb86b30d6a1adc1ef84630b02167a3e8c84f0fb61a7c4aa852d092e031c456804f173611446a344638d3e255435089490d661ad435b84910c3e2bf44248a0906ee21e449f894508c631ac45644638c3e2bf442887cb109e1f6c42a878b0f52212436180c7183e1a6434d82cb10e62ccc5b284250e3a1de43e885b90a4a118c3e4829d0c76091c3064b938bc61a7c4aa85f51726253a6e3c34f06a229723f3c69f0fce255230dc29d0c36297436286d49b8b190431d8a5c9b8711fc5bdc52d16f5370623f80c716e1295652a86d69b7f293c5d346118c22096a2efc5f50bbd36f630e8afc9b7714b406386d71a72214a68ccd1907e536e63de83f29adb35b43fe4db78c3e17ac5b04a618c3e116c53a8a61100220326dac61f1b3929366228a4d0b9d2e4e30f8b5917262bf26d9c0a101e936c64a5847f129a14b45f486c30d521b5c424884f10a61f8c3ed8dab90022dcc24a47238da6212c2c546038e4612aa248cdb112a21bfc4a6860306ee124445686b709821a844a484c3129604146d584bb05ea0a4c0dd83709b631a7c4aa860306ee124445686b709821acc30f8afd10922824635cc6b079a2d5c4a78daf044623aa6d7c5d905ea0bc414b810106e12d5e2f286a70c7a2d5a635c61f15fa21245278a090d862d244a586a918d60d0417882111aa2253c613c5e5184d354652388ea98d731143758c6b129d2d66354863d16b130162c087088c071a7c4aa893d0e022544602861f0c053016381894d1286133c6d046038d3e255449e86c30e0625343808951092222b42608da50d42252429684c30da6252c4248dab18b6293c1a08d508923180c4a8869f12aa187c30189510d3e255443c893f128a124436d884910aa213c4288a4f0f521e2c3ed87cb0d42252426880c709a62534381893d0d86307c347869b10e6126c3e885b90776118c14f829d1b5d118e1c2866903ae118a248c60309222542301c6ff1b5a2532248c69f12aa21e449f89450cae2bf44248855109e293c3c5880911d630143508949098e134c2488c1f0a4a14dc4a589430d320b2c2de87150bca1f0c4a7860307ae314a602c69f12aa1b0c260887b0bfe17d44a183db129e1334353863d180a252a6d7c71b18d232dc1bf4dad89a236826d5c305167536a629a8bea9b4f2bf41a68a149b4b17fc4754da387f607f40a34d9f8a3a13dc2378d210b4206bc2b28d9f119e14ec6d0c6a11291367e4a3887b13da367c342850f11d5367e31b864d129e1b0c35386e91b3b216c5078afc9b3721ec30b861f12a211bc2fc8d210cfa1a1c0f487be9b3328b43eb8849093616ec36c4d9796b60e726cac2f504460f6a3c6c78d108d364e25e84b7037202bc0874bd3949e2f4a6b7cd6f19ad364662286910b9135ce32f8bc70d961baa3cac7950f221f5442e8d7294a7294c2c64a4585e2))) (q (q (ReplayFast.packedGroup 6 0x7cc5f1411d810201f42c8411b957e1baa077c8eb104a03bc49085630d56047c184893d069a0b1c08d8d5f1b41046e08d811d18de0b5208fc11f0d66047c34f89551286186c4f4893c8c37250c08f869f12aa1b0c2b1882501de248443c893f128a0d3463587a310922c2c66b8af706fe1b5c4a68da1038a10a429286ff0c362542635c0ef12420d342b1803711d628146358211047931ae077892118531aac20c494391d6158c01b8943053609024a1c69f12aa047c36186d510aa1ea441280ef12422c2c49e8703129a250c6d6411f81de2484355869f12aa1b0c2b1803711d62094614893d069a047c5028a4f0dd637046358da70daa047442a82e50f520844585829b047d31ae475869f12aa1b0c0778921185224f41a686ab023e293c3758dc10c6e185c30f890912a2279e15a867e823f03bc4908c29127a0d342b188250f461f5c4248cd706fe279c4a68da1023e1b0427b8d951af1279e34f89550d8623ac4f386d4985323ac6cb80ef12420b1c3558563006e20944848c29074a0e8c19b8341119e030c16a8781140a10641088c6a985303bc49082c70d3e25543618c29119e1a843c2894898d708dc4754c2983f631aa4a5c78b0921158e41280ef1242158c4a5893d0d4225241638c29183d2e4e507852d17d5252e475894b13ce2e4c635cde512992e4e475882501de24846ec8dd692971a7c4aa86c311d61b544248de5129a377c4a88b93129613846eb85f518d52e4e6f2894d0e061a7c4aa86c30daa215439388eb06122094077892101da2e4c36084c109da049c06389489bbf1c0c4758309104a03bc49085fb0d82376627084ed1296377c4a44dad8d422524698c52d171d2fa62f28be8928736b441245639bc2252c6f2894d09c2368441280ef12420b1c60f89f5109e1e1c4ff8781140a23ac34f89551286375c49e8de71a6212ec0718dd9037a0de42d282e10a3a158a6f3c69f12aa1bfc6d78950928723ac2f185f513ce17fc4a78a75128537966d088250d3e25546f1c52d09a22e3a6f0cda1104a03bc4908ddf898e03b451dc2c7018e28ec60f4b9391d617ec2ff89511726250a6eec2c70d561b0c0768b5f121a1e3c3c880c3141e217457e86d7174e1bac28684290c0a14f26edc64314b9215e42b8cd69bb320940778921058e2e240638da09baf0c2438186c09bab06e408747d190121f426e9c0e31ba30f3425e4dcf88f21a1a6e6cd350b99372e27b86ff08de1004203801b00a202440498d210b52372628a8b6a9b771a6c2574a638dda298c2c64db58dd629241724db18d5e03b41e78bb89907320c3754c5d90b6201c2de4c2b8c3e3172416c82d07e52fa6622863d1905209641288ea928f1aac2ee85d7042218dc61584189283293c696482597d2251c4128943115a13f434f89550d861b4c42a87a9128222b44128943009e17fc18682411b2f0ac44844be9928e1a7c4aa86c317d21b5a67cc1b706e92fa64568825128613f418688550f522fa44a0c9411279251e4a3894d0d3e33e44aa4947904a250c4568ac509fa03bc490869f12aa21e449f89450e0624f4361834d12820b1c3d187a5140a293c4f78a0f05aa1b5c4a386d4904b22b44758d971049343e36d86971015279e34f89e712a921ee4c0818a904b0c34412869f12aa250449e887b0fb6213c5f48afc99f314b46d04be98d3e25545f486c113cf17ec4f34be98d3e25544f4c70113cf187c4a8494788521aac3618847174e1bac050850d0c0a27e24a0c30d01de2484355869f12aa1b0c43c893f128a0d341be837f128217ec6e089511b6a1baa4a0c1bd01060a6c16386ab0d86250436b8afd0852251c3c082d5016e08e44bc879110ba2e9c3758cb70a1a09e467c494788521aac3618a05149e10645d386eb196e0a042868cf8928321245028419042208e243dcda101de2484163830d104a1aac34f89550d861e1446781f310f61474296894d0e0616ac36085a508a2178c2fd8dc10aca254430f8a3c90f70c34412869f12aa1b0c43d84cf098a25344a0894a90f70c3441289e708fe252c34f89550d8621ec4a689418e061b0436b85f50bf62124635895090f71a7c4aa86c301de24841638785119e07cc186882513ce11fc4a583b9128e21ec5a080b70286052408180ff006e0124022807712820aac10c82390bc617ec4a8861f1a1d279e24589e6904b0f7c4f484e9129613d44a4847f0d3e255427d894d0a5a2fa426080ef12421aac3618879128a1f5c3ed87e3149e213c3ff8af509562e9c37486d31b620d141e7835b0cb2181422e88249b2f36ec6cb4dc18bea17ec4a7863d12a12fa627484fb17d136ee07786ab1241365e6cb88ac9b63253434f8955098213a427a8be9129214b42c54d9781de248416387a5141e201c4fd89ef11d60c341ef869f12aa365c16a80b713d21b042f185f50bf6253c4a885ad0c3e16f436d8a750766147424f894893d31a7c4aa84e909f613d44a5894d13d225226cbc7a50d3e25546cb893d0e0225445078daf8c3e2bf26cbc0ef12420b1c3d289ef05aa0d346cb4da58a42367e36386d69b2f1e8c50280ef12421a7c4aa8879127e251417080a10e3a365a6cdc6d70daa10a429087c29b2f1e9450787a3149e1b0c5d386eb15fa1b5c286860508521f226acc6c30f1e1e44507885d0dae160c5d34d51868206f41cd4a4d8c7a) (ReplayFast.packedGroup 6 0x2dcc566828315ea068422380290b1a162c042871b0f5e0f4c21087350f9a18f42324859888a21622ccc4df0b3129163548a448fe311143f840e18d5a03824a2ccc9128929862f48a6092a317c44a84e8f85f60bd2721c6a91c8539ce1d38e729a3317ac68c4c49888a31223e8c5e70fa1118e19b84629b8b111c6e24bc788822f1a6bbc6b11aed15b6014856c97e311145f84c518d52314261ac4451869394617d8e509507134c54141078016041a6e1c4c31b8535fe17d8d7e9a670eac6994d3f8bd234fa67ac9b119e926164368984952b398454a4a59801a296270fc2fb1d1d2d662f28b589b6313146d848258c5e20926e5c5f91b9534763638d1c815b0b3c0564c178566305a53ac5e714e938463558e109beb0c0c6fa4e0d861a3832512c33714491cfe016873e80e301b40384d8f9c72387a4a1c5ef128533563148cd4986f1bec61b4adb936e2b6a0b0c0cf02c11ece01a8d8e883f00d420f43dd806a0f721edc03507b50d0e1be83850686077438d46398902120c38e87b30f920f4431c4eb796be1e5c3b44eb586161b02759c24b06413ac605781469d5f16b423f83cf098a0ee42e68b7796ee1262756c5fb0d813aae12983268413013c0a4840704120512754c0ed09963552503ca0708313a9e2fd86ff0d813a9650d86da9d4701b40248115028d3a862a0854b00252e0e2668b830249338e19b8ce29d3f0af47044e9d81b220ba74dc35f05e13a6635189e487ef12fc1fb84ba9d2f088c2fb8a869aff39fc6b48bc88e4717ac22d84d50d86187c3698723109e2144429856f0f721f2c40086630b2618ec32081d91afd3a5630f86d29d271b0c30f85310a42371451e4e918d3e277a746c5e91d193a3e10f82ab04713a3631e86c31d17187c69543d9806a0f62744cbc9180201da743c21f06d20bc262dc4e518b53a1634f89049d071b3c0774e81909a2bf25cbc339172d39fe1ce839f0556186a6b5c5e90c7a35aa541c1cf0a5e2a0c73ec0c5168539ee10e85d89883179c6204a59801e296273cc45d03ba164a73bc45d0b2139d6198815d031d2d762f385ad16b9366e6de8d9a9ce70edc4fc4e7185ea06dc1784e6f837612fa63ecbd9044600d463e83d89cdb1b0c3744e6b93f62d0a5bccb79168139a633f86850862026423c4e678caa183c3434e658d0e1a7670c8684895f12bc3ea869c9a330ee422d8d191681212e26a845b1095348e36c884f0fb6202469147d18a5a1f4453a4bbf93f6283c5df4e638786008a730c03100660bd2425c1cf0a6a164c42586da9cbf0acc72ec0410481396e34f89d89cb31a7c4e34a518bca18f45284e578d3e24ea72ac22305e9394e1d98451006e100a088c0b3022139461af832d05e60bc410f8e3d057a01dc0d88b1a94970f5c6108a4b096d393e2d686a71412297438d86430ede08542e84e4d8d4e0d3c32286ea9c970f2c21a86869adb07542978d6c97d31b0c30f8be89c9317fc27b8dd69c8f0d5462b4a518c3e2942722c0c50a762d8a721c6cf18ce0b346534e41886a0f2a71dc47f0d5a15ac71d863d0422291271fc53b1c3538f6196861b073538ee31e86a91c1e038440a80e310ba0bcc1a08b028deb1bd438086f713c51bd64b486f512d938e637f870312d138de4b18701139938d61aa8c549c6700bc019823e9c631f6c4278bea9c5f0d7c1ce4e2d8d56334439b8e2b8ade1bb26b6cd6d0b1938a630b86869c4f212436b4e258d3e231a330c6c30ad61984696865f0cb61c8a330c85b10c2283c40086d30cc2162a70dc61f0d86386a711c6a7184d388635088ba928325043eb4e1f92ca1c044ea4e1d92c21c044e14e1b8da6385e3538e16820f2f2408380769c33183c32a4e178c7a38564248e139412383a070c56b0c7a383c40c88150faa217407084ac9c230b341aa82e69c1f16b42f285ca820f041c1794e0d8bfe382e02782409c130134120437983ba0de418a8273140104460d88110848b1f0c122871a9c0f1a9c7034c5387ae2abc62984b7020610742be4e0790a21f2c4248a4f0bca18f456b85850dd1381611282f49c0701540a34e01828600640a34dff80360f2a2ccc3d7155e308425b85dd18a600c422782950af616642098077080e100402183ca9bfb23e447e84c311f537ee3c489f51432213c6114df98a76345a6fbc57f0b4537d62fa822317b6291c2ec82f505e200d414b81b71be701dc6f8c239012608f21fcc03505ea12cc1fc823c9bdf032406188ba9bdb14d452a4deb844617d42ec43f987f20f626f4cd8d0b15320e36186a90c3e17ac641863b0c821b546db884908aa117c5278bf10dd9379e34986e89ad70f3c35484c90ad635ac348869718a11d0e0d487429bcb26dc315862515b537861478293041d377e058851a84a3189c1284dd996da1b4a6e0c4990d2e16f26d6c5bb0fde120424c4da18a4615a42c64d9f842208da6cbc45b0b1536562d789f89af30c1c15e82ab179201dc17bc10105ed31be08284dd097931ae2948d9e95ef148c2b4858a95630c0455849e9860204040a34953829206ac0a249518602088c11f8149028a06ac287494584ee164c2c68087034a1c6a05ec8730e2202f416a425b84de0994313825a8c3707dc30d49438c923082475c6490bb121e60778952904b0ad4594461b83ce01da032c1590316061c21d80648ac701fc0408668823f)) (q (ReplayFast.packedGroup 6 0x26ac48889a71c922644227840f0d42268c30f8b59141629d220ac40f089e23dc22584490d8618f420a89a71ad634b44c8885b0bfe201c22689a309e210041d9861f0b5a17942de444d8d86103c227863d082a269c696886110021f5442d89fb1ad6264447b844908fe130c2968d13092a22e41d98b9a882b112c22684b7089611346a289a30d86113c20784e51322187c20a444f91ee112c2278971135d2f6e0768d5e92e317d42eb492d80a608da2efc3cf095510fe21f8341069a24b42ef89af0d4e103c31e88f70c3e2bf442489b714120c0c67d8e0e8bbf177c4db488590b6283c3ab45df91ee088c2fa8bda887f10fc496840f0c3e1b0c20788f70896113c57e8849149e31144d782230bbe26da21fc6c3081e1d5c35586c3081e212442a8a05149e1ea43c584190dd62c2c4fe8281053e25c4442843f06fe211c050819714013c86030818e9e3b15ac57a4f178d26324a789c3b90c3e1254572cae50da5350e27484b693671c7431087c89223112c2268d42881f26dc20789b30892113c47b85fb0d020ad44884f1181c612c2773c01b00a135462a983350dc133660ae8d3705d202d266ac5750dd12f0600e826e95330b3477349bb89ba12da4c4c56b159a35442c644158a5a2a6453a440f9366105447b840f19aa336415a89b70bf62f0437f89ab089611344c489a70d6a12da4c4c3d30d42268a31ac69f1375105e163834d1311103e7888417081e18d2788c69f136d3bee181823894232c2c5088afc9de71e6c3c74ac98d3e2b225f4c917122a35ac4874acf865a35a454f8e7e959326ec172891e90d739c474380768ca713dc27083d8863f17d42cf42e59df609b61988f1104d906860d0812484db0cc4779824f04da21ac5648eef001a0cc4567426d866200341278ef3063e194c198800d049e3bcc5f48bb1152e0b94564826d02b63c4a172c00d17d20cc47798eef17622a5c14d834111da23a417282a902b6061c05b8f1685cb0cc41724f1786fa29ee53d89fc97d33bbc198800d049e3bcc192815b159223b4474834d159f099414d82a917d1194e198800d159e093c779801318120c9c0ad8f2104d6185415482890ca63c841278331064e056c78e8f169e432b3c009862706623bcc127832702b62b246048eef1df60b961a0824f04ca0a6c5f442dd85ca1a3c16e4f1f93f6201c6e04f1b93ea351a77dcf1b175e3c7477788ed11d23bec5d7884d12020b1c361834d0d56369c57e884910aa281452787a90f16350416f86eb196e0df44fe80a105020a7c4c24f1d849e08941074f1b849e3bcc198800d063f0c7c1324f1990b61baa3c1c78302493c5e1278ef3066209ac0068eeb18113c5617f8e9a9e0b28140718d409ddf0cc4567824f1de63c1477789051592056c1934f1388720632788c34118113c3e5048a4f16ae324c1e68c029e1b28145278d411e172ed43764f0985161942783c69f12d53c16198824f1de609b2394c30516411c3638687289b67031c4624b01960236ca674c70f19d13c0e35186a113c93bce1988ef318112b260068bb105662b22780c6a112053bfe4f0861f13c93bf65278ef697d324045f488fe9df7093c1988321064e06cc779800d0552099277cc9e31def1b0c5664ef5858e2d7a779c24f001a0cc402f8a9f064e06cc03a8de106e53bc64b2896912b635ac4b34eef8c6218a40094eeb85123baa776c9010bca23fa775c31f06e53ba627484fd07b13b9e1aa8988976f104c5db4adf93de283c56f82d494b7104c52d4acf8662057c5674dad818e36b205dc0bb1865196636685690dd219642c54ee586c20c92693c52d1a4d10c634284310cfd3b8e0af818c9dc314b424e4edf8c4a1b8276ec29106493b6e37682830dd13b661b0825506413b5e1e989309da30c247684ed5861613ec3604ed38d4224e26ecc9fb141e3762768c2bf07493b2e765893a9d9f092c1324ecd82be0c8a765c69f12712f4601783a5073e0a240498bd09d931cec3a480f89b7f335c6df87a28db7188c29886da9d8f1b0c6de8afd0dae188c2908a5c9d8b14ec23f84c516c534ee73882f1041e0a3c1b8476b85fa0bca0f0c76b03c127c669d89f09d7b1a844e349f18d42271c36089f101c6241418683090606231c4b6893b018e3af43c08a051a831aac6a04ebf8d56357a4f8c9f10d4217e44e386c1120a3b142378ebe9d8b27c435089c70bf21b0448284bb123e0ad43438cd90aee3afe76289d89abb1e2c4fe49f1897a267c1ed85ed0d8212ec2b28ebf0af61a844e383b90bda228c4dd8905061a0c241818b6f118e25b449d807709a6031c69e86ab069a27c475e885b0c6e1e243798a191ab930fe1088c3e9d7f17b435089c70d823afc48f4ec5861a0c2418188c712da24ec0638ec3858e0d346b74ebf933e276475f80c7118e0c344824cd98c5e189c66c4ebf8bda3af4482830d06120c0c15a88c712da3afc49d4ec184a6189c32486149d7f0b1c0ed84cf077226e44c587810f1228145928a19168e04ac24c803700721a3411d8b1f04220d2416f4ebd93fa24ec18189049d7714bc064847f09862e4275cc4fb061a3a9a71dc15f0a3535ce1838049027d216665988589a3311046b94cc1898638ea3f8ccc10fe133262678d18815b02ec05643d38a5a1b0c36b8849149e34b426187e308fe1aa42b584ab109e1f6c24a88531002) (ReplayFast.packedGroup 6 0xd04177495f89a6257a6eac8f30bce23fa567cdd5096d103e2078ace90d7103c43542e5881e0b92136c40f04d92f462078bd09523103c5484e3d881e3baa6bfc40f1d41338e2078ce29af3103c7774cd9881e38f23a1c40f0e8532362078d789903103c73f4c7f881e3942083c40f020d31c62078e8897ff103c6bf4463881e118a4a8c40f12a1186e207861a9793103c6404b0f881e2c3a287c40f0a1d2e2e2078c7e8013103c0044011881e00425adc40f16b5004e207801292b3103c4ac4b09881e2f2254bc40f152d2aee2078aba960b103c5ff42a9881e0aa254ac40f15292b762078b049597103c5654a2f881e28ba510c40f14412ade2078ab680eb103c03a4a9f881e2a7a03bc40f00ed27b620789ec93571a34344852d1e2506d60da84ba8d1f24ec35889d08a2303641e1849e8037103c35386ab1356240c4ee89390446006c73082f11ce214444b58e9b17922a4443c8add123a1a9c4ee86ab1272088c35489cf1696279417883410d1e08e45bd85f104863bfc5848aee96f7305c107882e8a23144435589ab1272006c35489cf0d4e277448182231d2e26743478add16f6307c16a89c5016e030c26b88e30a9a127c48e83b3191a27842f882b504712dee35389dd0d5624e411182f11ce21a944f289f5109e2bf41bb86a9139e1a9c4ee84d718e23bfc5b78370935f305c41745118d5626ac49c801b0d4e2774481822313ae26bc4b58e9b10f214445c588550f16285c0618b7a9717275c4f28b8b16f7238c72b891c935f26ac35589390d4e27744818223003614444f286a9139e3a5c4ce84d505e20d0444e8987136a1a3c0ed8d6f19ae26bc05c87a50a42283c4c8cafd0de336f442145119356240c35389dd0d52273c35589391d2e267426a822300360bd4071868d0d4627144af87e10e4e06245bd896a8313031c5a3401b93562b7400d848b0d49006e20789ab12061aac49c82fb15ba264435389dd0d52273c74b899d0446045c34789c509ae336428882d5016e030c48e88e30a9a127c1d98c8d13c217c45b782b5148e006c11d8035078e014c37889ed082201b40c48371164e0be2288c9ab12061aac49c82fb12d6271466c8879068e2b744f289910b02261c4da86890d1e1e044fa87990f4e213c18b8a3915fa2fac6de85110a7b188c29e4cd9881e26ac35489cf1322135c48186ab12722b7435389dd0d1e31c416a80b7018624744718baf0a9a0cc466c8765105e000c03089ed032131c64f286ab12721a9c4ee82230d52273c3c089f5149e213c57e8beb1dfe147448e85f1056a2ebc2ec8637003620bc0858f22803708ec00d8019093d2b764d589030d5624e435389dd0d52273c74b899d0d1a1a3c3518f25138926464d589030d5624e417d896b0d4e277435489cf1d2e2674111868d13ae076c26a8add13ca1a8c4e280c712be1f843938b4701c60be41a0899095bb103c4d589030d5624e417d896b0d4e277435489cf1d2e267426a81db113a261c4da868918e226bc56e88790a6a02dc05c891d11c61c545d783311b36336442a882f0f52000c66b807500f231a2791c4bb05f215941a086ee9caf103c1118e8f066e0ac401882391afe17c43834c71935622744c389b50d121a3c0ed8c71068e31dc05c87a30f4a1e645078315062e2fac57e86070a22210a686c5f11dfd32364f2868b0cae3bfc2f5880b15f92dee20780c70d5626ac49c86a713ba240c11186a9139e1a3473082f51ce23a5c0718a91133a0ee43ec8037046d2b764d589030d5624e417d896b03b61a9c4ee82230d1e35bc16a83410f120be45928c8c93571aac4d58e570d5626ac56e86a91262136c49780c709c224cc2608b7a971b27fc2de49ab95ba130435486a71356272c26d84e11382274c0638e9116f71a343448b7a95bb103c35486ab0d4e1a2434786a1171a21dc49a893111d224bc686869f12761e1460f88cd13ea213c5f58afd0a3a187c49b86ff16de27b42d585a508ea2b72686c6ab0d422e3449780c70d1a1a2449984d10d3e2dec49d4b8d8d421a9c4d588ff13820c0c5c68ea713b61a7c4ef861f0d1e2bf450d8c1e971b1a9c4d588ff06061a844e089d31a1a276c5c68df39bc6277a686c6a71356274c35089c1018e1a34344869f13be14b430f8ae595ca34324d5cdf51be6045c3548f230d421a3434788f9135623cc792c4d31a26257a6f9c40f1e4a0c0c6f585f5044639846f94f258d421a7c346868911f223f448280c709a22dea04dc095013608fa791c40f11f60c0c5ec85f5044600d41ec8c3b1be70bc473882971be535162fa85f311e50e5e1cb839305e5316e2f98c5a9a2728cc60f4cfb8bf21b02678c1bd0249023604681909977024402849ab99760bae2f984e1135633c436082eb155d33c62f986a10b3132ee1eb8dca98fb27944ec84e113a127c637f89f0973727c44f14a879cb6275a505c6a1138526de35089c08e171b8434f870a935f1a2452a86d70dca28524d5c5f3150d108e2c684230b21269e34f8ebc93471a8c4e249918f520dfa4b8c30318fa1b024afc3b9166520ae4ee85fb13b5103e20789b68f2b15ac3ca463594ea20ac331440f881e18d2488c3b5092923de3b78c689173032450b444f853e33c2226c29f0709112e36783168893118465d443f83e6249a207c40f136d105623f8f12881f23dc21f895f082a)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc361856b13a12f7629780c917b9023618082f51ede3984435812f01192ce61118b3915993e3e0e98e769f1b07040e8871a9a9f0d446a74f8b8ad63622621c44318853e26318870a9f0f00a40168bb911193dce1bc837c9dfb07242c64a458ad6315c5218af48cc313047478f73148a137427989cf07b226743308e93844617c42ee466193ae15ac4b5889d130e26d44f0845b0bd63a643618db70c3e0a7c3308afd1d2621241a88efc96431f6c3ff8b4c948b0c041118b211ee627144eb8f73139e11fc2b58301044613045228f858c6e3ce27b9cee917b13a3e7478f7312053e0e3618ec49f0307547a34f7f8d3e3df64e889c71ef223927bdc99511ae3de62b58f3e9eef23ec1e988f89ee73dcc47e4f759db61f043744dab88fe216c43089fb0faa36aa7b9c4f511f623e47b8c69f07a624127b7c1331a3d3dae06680d310713d9e06680d310393d2606680d310793d1e3618dec9e83271479fc47f14d53cee3d4837c9d1f13a44814dfd81921b0c3c2869b16c5155e0c880230aae0f1268fc1f1152933be6778d1e9b47042c56946e58dca29526b6c6a9137932563548994991b00dc09f4c5b87de2bcc01d4c53808a08da535c0c91ad91ade48f833711c91ace22883e88d170c0411182ee8ce3088c646404b85861a1a00dc04b00363252175c4330ab1006e02582eb0036231435589390d52273c082890304463a3a2e9c1fd03d601da025c2eb0036012c2e98f671e763cf47a584e9020a1b04730876b16922c246d183da8ba7006c35986a10ba6138427484e5117e19c445d88b50d3e231c34588c30bda25c445345d38d66006c7b386c10bea3cfc2e98f488d67006c7a286b70d663ba45ec8f408d67006c7b386c10bea3d021cbc6a91399012e175801b1ece1acc79d8f3d1e9613a408284bd006a0f6c3b583971612012c0a346b380360bac37b87010e060ddc3598a6b09d2136c4618c5b118d29ae35b8f691ed613f427a86a9137a38dc34589948d670bac00d870106ee37f435988c30d5624dc7a38a6a8d6737f400d8f670dee1c0438186a10d663dc462d8f7318a63dbc35589290d1624ba7b9cea10dee1c043818f47020a2c3c3b58397097601b41c88389028e15f40448411083a18cc13788e698b719c445f88bb18b61a2c45a4f718036231c355893b1e8e24127b7c6ab12653db60828abc9bfb0ddc6fe86a91c6d37f63818f6b0dee006c35b8f451ece1a843598e611bfa2c3a7b5c6a9139137f67b486a900361adc0fe868d137a14b43458beb132a213c02587db029202dc24b8e9f1bf93da635489d09ecf0c2c17f867093cf17c44f34f65923a18bc3138ada9ec73ccc4714f61877e2b6a7afc30d09d21b027aec1430292040c7adc04900ed0d261a4829d06f93d660f880769eaf07c47aac13f1ea7034c7a8c0cd105d27ae28789ea9e9f0c0417a4f4d856608da718c54b15b530be11285dc935714742d5468b899e26aa344c6890986133c4ca4689937a13244c9437983920de2337c04b00ed0bae175866f0d5624e2337cf4b1e8a006c33884e91e920c342fa86a10d821a7c3378eb90b321aac345892f127624a434489368cdf3d2c7a485f5003619c47a284e9061a1a7c350859f0cde1aac499892f127624a42968e311e9919be2fa84e9061a1b041eb804f185e19bc2034f4d8d1a0ee426784949e971a9c35589349e931aac4744f458d561aa449846718d5622aa175c01b05d619c446286a70d520c044ee89cf04462c8272ac3011ca9291e0228e01152e08da338c3030ce2291c27d8f45020a3d1c7308bcd8e522d2410f83db145e2f327a3c2230e513d166fa8f3c948f19c4181801b0d163cec35b84e10d421a7c75388bb118e3a5c46188b50d13187c34446718606006c523867109d2041425e80351a9a167c39482f30976088c0dd83db0a1e38326a6c5f50bfe0f6a338c01b148e3cec2fa867109ca1ad44b8467180360c0c79d85f51bd6088c360859f0ce208e2523cf3d0bea1adc5d58ee9148d2eae11185f506062f642cf8b6f006a0f647388bab00ed0bae175890287ef0d1c43c42eb87ee3d1479f84fb05d61b0427d86a70d5223fc47d85d38e52174c5a442eb8d4e0bac47f480b87b62d22175c3f70d3e1bfc35488fb0d420bac3458905120223e4479884d0d130ee42f5880b0d111ade35488bc87ef1adc7a28f3f1e8e1a8479e84e9020a1b0425e803507b61ca417983f707f60a4c11581bb001e001c6a680769e8f3d0427481050e521b042e984bc9e8b006c18288a68d6f006c35b8f451e763cf42748105097a00d41ed86a10e520bcc25d8293037608ac03b800f000e012c6a64f458d3e3cfc3508f4109d2041425e83d70d1a23f447c88f3120a14b426783b91e87341c5f54f418d5223ea79fc01b114d3cf635386a913953cee35388c09817302c4174f398bc2107c2ec4e9d81a23a7279bc62915b53cd66f188a29e6715242ab8ada9e6318c456d4c7f85f631fc0198e9a9e5f273c35689dc9e5b062c0c781ab0116082a795c33506453ca60088009002620ea793c82f0a2315542884f258a9e3c8e2a18ada9ddf18ac234867c95cb14b45724eeb86063a9a750c031006a12f22ccc5990e1108c61eb8aaf0bba12dc0dc810f0462001454746898d121d5a744c337122539fe2318bc8953b29d454e895e9caf28cc4af4e518422) (ReplayFast.packedGroup 6 0x4bc55483e512ce258c4ad89610ad6108c1e7873b11a10f9627a84e909820f944e089cb08fe15ac53588df01a6033440b43e589ea13f427484c107ca15ac2118e7711b23e047bf44238ad602dc7a480d3019a1e841e78d650d3e14b47b543e5816e13d427e84e909823e644468977132a3d9c46d8f7f07c314bc0ea86c31f022fac5b18849109e214c34b8a09149e1f6c4008e4d093a164c62483e507c233f202dc28509ea13f42748e8f06021984260860b01c600c4080813500b6259c4b1895b1de225842b583cf0bf6143c57a823f0fd208443e38c4080b7182c14284f509d23a3c33084c100b6394407184f509fa13a426086031cee264c4d0888912e6108c46c482d8bf63de42b5847f1ef629ac6b588e08c0704d4080803109fa13a418084c11f32265446d81d50a5e180c120829b0a1e27342f4845b0c7a20cc5a6460389d2236c0ea85fb1eb1016e14284f509d2198402d89c11396023634f8fa080b7182c09a81010062038c14284f509fa3a3c18084c100b615ac04689931ad60f3c4e184b10bf6143c3f4823f0f8e114e1088b5c811b15ac07184fd0602130457a87e90f8e0234178821107a62d7453b408d820200c418084c101c615ac57a8a4110ba319c43c8e8700ee01e43f687a908fe04d427e834105da2b3458186ef0d961b3432286b9047e0a6c2878ef913360cd41e7808d070214740e4860308a633d202dc135020203f401884fd09d20c0426086b917d22cac40e8995111a2694180811705e22aec108807900b60904011829b0a1e359c1d989cd18d217a422d863d0e5a199c01d882c9acf0a6c28789cd0bd2116c31e86671052282452785cb0d2231125f4c03105da08fc144850f00ee0acc3b6460b850a13d427e84e91d1e0c0433084c10c16259c4b1895b12c20f3c7c587e90f8e2a5e17a821118811cee0648d668c170a1427a84e91d1e0c0433084c10c160bcc1a0873b152e27044e58be911bd2a5e39d830105e60d0417a800b09ea13f427484c11ede03d409f81bd152d03d610f82d7022e012403b8e7706d6264c4d0888912e6236407a80ee9edf13a439d830105e60d0400588db03aa3e3c09f8a97952e3dba7c7c30105e60bd410f800b009201dc0d980b49edf13d427e8301098209042fd8f591ede3de64c98d6b13853dbe2b58cc11f4e23827acc4fd09d213047cc899511b62734590c52f16422d1273bc3d31efd1cee18082f5043e002c488815980ee056405a460b9d1e0c041428aa909ea13a4260860b1006011439d4e519382272c7bc88de9007207441e8f7910051cee7478301027e0a1473082f3152e1cea5f4c56b1f4d1cee35c82408c173a3c1808285155213d4274866109821cec07786cf068e2fa444a897f135a27044e582c908fe29142b58c671f4a218c42d852b0a3e1e7c39e8317062a182c05389f897d30a14747873b01de0c0455484f509fa13a42608be9008a207441e87a11b43319c1e788610faa3e2a5f4ce8f158f0c047b7813e8edb2fa44e6473b860224445638b3506d6398403b4285850a275a299c0d30a65079648881e48acf1c443b682148a47293c2914533819a20ea142c28512d5148e3f18a0909561a4c34b86ed1ca217320f2c1e500ed0a1633084c1050a26d44c3889d13ba271453684dd133a3e641e7856b0a46038c25887e50fc6290450787fb10ba3e6c4f286c315fa2fac5d38e6d1c9a10a429083511ced108e1e7856b0962290442e84228a47271426e8f990ad619844ee8a6d133a0f3c44f8987136a3a3c26089a313ca1b0c7c088e30a46218c42d88610f3e283c3ea8afd17d612c42b384ab08521a6c2998879068e33ba299c30101aa24445638b3506d601da291c56b1eb22e9a07ac1d50ad60f3c367834718ce0b24531886310c2217c29985230f521e7c3ea88010f8e0e0418b84b109563e3c0a680a70d2e03d43a287490f561cec32182750ba1108e0ea856b1ad60f3c25887ed0fc61fec6d08f8f08463ea41a88f969f531ea437686ef07021b2c322840d0eff1dfc1514f97869e29746c086431a5939de3218a5d03ba39da7acc3411669244602481f1027d0a16747866109820a144c3889d13ba2794361852d07a62fac4e78a671092213c429810507b6267452787db100239e47aa8ba71cde24447d44f5586822cda5b3c1e51eb10a162458e8f060219842608b67009e3d54071803102022774533856b1e822bd447187e314821fec42e8c6710f20cd47cb8077043e0da41908285046d3e5e2b5889d130e26d403c8fad13c22c0c64984571f2d3eb602785fd1f57143c1204f978d961b346e34f559d1e2d9c027848b0982299c2b58f4111c60c0417a8f6f04363d52737c6931f2d2d9e3308e8f1cde122c27f810507b60c0426082f30682238c5b38fa69f531bac726864318693e9e29781d514c61a4c5354e6f891613fc08283011cde033406982f5043620ba737c48b09fe0f6c7374fa5929e205c02286cf068e04fc0de8a629cdf04141808e6105e60bd47b78293027e012473780769f470f4c4f24f198b62190c39e8f189bfb14ec6fe4fa187a6277a7cfc69f13453e7647184f511b12da64f789fb16d13e6e35184fe9f33273c27a89bc9f2f2d9c3764f958d3e27720efcedb0b1a162c65b808503bd19be017866e9bdb15ac0ea8dec9e3b274478e89c69f273ddc4824f918dd6)) (q (ReplayFast.packedGroup 6 0x82407a896712ae21f43508961025e00dc02783db12b62d240d18962825f0824180828507ba04bc1048301169a05661b8890a81eb016c115817b04120b5c07a897b1122274c15689c902b200dc027899703461a844df41a3879e179c08b847f098a0ee41f787b50f6e1f8c4fd8bb9095612640d180a11601056602d822b02f6082407a86a104120ab41ee8301137e0564097899682b3082415689c90602274c262891706e2167c0ac8453103602dc3d4841f019223721b8c5fb15650ab65a48285009e0f6a104c3011cc21a2c5d5412f958a17fc2cf84070cf6383207ac17b0d42016c0bd822b0412013c1ed8b490092011409783011cc21a2407a80e301fa0404401807716563a1c156834101de167c2c2882d148a270207ac04f0d12012418082f5152a0bcc10f814300ee02dc1b5869f01de3df436783e11b8603d44e04209825e08ac0bd805b06e21a84180828507ba0824344437182f61a84097822b060205ec02d828507ba0dc4104cac50bfe2dd41048021151d0dc6115830102f6016c09782851cc20dc408084230b3e109c2c2c8db137a26544e681d51641108e2fd8faa86e308ac180817b00b604bc1428145028e0bd405b821106e2108a1f0c8db111a25dc4e589bd07c22652211c59f0846109e2b5882d13823cfc46f442391b6272c4de8995139a2d0c31e8e130fad0dc62fd824105822a52142c301020a2d240a38d4d152a025c120412f82f608ac02d8cf5025e00dc0228049009e1a84344805b045633d4180817b1cc20a14071810100ee3a1c0778347055a167c2f18585139626f44ca89cd0772116c64e8c3d07e50ab610f85fb055a3bea142c30115520a1454a8142850b03347b38423102d04be02d822b19ea05ec09786a10602398434485ff1a3e167a097c17b0d42016c1158cf5060205ec7308427050a17fc097859e850b016c115817b0602398467a84270202038c624876d00ee07c40a480d30b1e0a1440b89c116560f4c5648370850b0c04211821b050a1efc5d9476d843e3a1c07783470f7e1db42c2c56b18ce291443089c10faa16123b6c9cb0eda0a9411b47bf8bf635922c2caf50b09163e080830113963d9c10d8b2b050a2fa42fd876c884f0c0462483dd028a2aa40698f67102e0ebc5ba842282f705ec4eb441f91260c044a98149037a07c463b80771d0e25321facf17095905ee4b5817b04560c0402d889f13ca1b0c21382230d163d3c4e7810107a62ce44e2885b141e2bf45f58da90a3a238c06a849f1e72163c20f83d907ea08fc3df81488b1f34342ee442793ca1b0c4ee842707ba273c2b5883311c607546d485351f02212442984c9149e20044ce8c930b1e013c4f084510bfa101a419c9e50d86227c180883302022a84264899d1f5a3bfc4f08e0715f92a864f2883301c60f4c4e280d50ad6227c1808aa102920124027899d15760f3c1a084b114863bda550c9e510660404071856b113e0c040f880771d0e21e4633885b10c2283c3ea8afd09623bfc1e78fad133920ce1e983811389109e0828cf51eaa238c6d4883310910e0606a83010286244454a417b92d608ac180805b07023984345817b0d46109a0bdc05b04560e041808e610d16088c79c8e7105e20a5c03b8371009207c419a89eb02922a84328870b0c2605ec193468b84460c040828b4916961a2c5548a4707610e06115805b0d462fc44718427138a032429781d513ba16b41808e61020a2d2425d8f5505e60bd41e683db0aca06ec7d38211043e013c03b814700f2025c1c0824097e31a8c4e289dd0602398467a89cf198227845f8804f0bfa347e0978d1e97e30c044e28cc113c2130c7308bf11d0e0cd46a54d1f9a3e051a67ac3010cc2033467a4d658a1e08fa2c2c4b1079e264a299c0d7105d109e4e7856b138a130c2994381913a261c2f185fd0b9a278440d88131412205431e87a913f620a442e86eb0dde0e0434986cb0b0a0a7424d8c35084e2b5a6a5cad90a1e247403b862d12e933d618081050cc22d2455480d30761312607e80cd02892fc64ce89c51b4221e25d9ca6b123108ae11588fc8a471f8c788852296ef0f4c4b14b4d87b63bc45a489628457240c3508cad1f26016c4818305045632b40828b4907ae0bcc25d83410aca23e448288f30a5a2e9c1dc84cf177e216a394cadf10b508ae656890300b63e4c18281050cc22d2401a83db0e520bcc25d8293037619bc1158077028e003c0038d4a958f1f845a24a6b922a243c6b5891a9067293c5d98ba68e43218c3c58a168ccf27941e989ce8cc304140a2814301222a52305cbb3139d180e2c3837e8a673d0447143e58e821e72142c237054a0acc03b412f8202013c1808faa80b73a3c180828500b619844e9896507ca2aa427489c909ea26fc27e8997025e02dc299860311b904be14284f500b626fc747866113a625941f284e9139213f44cb812f11ba0324301cf831cb5115623f83b916ee2d62229c47f02b2204c1dc872087cb13a44e484fd132e0f3c27a89bf112622444bd83010982038c080813517721fa452087c70f9621740ac83e50536143c4ea85e90c7a172433386910b62117c22a8e4d17e2324a1f2c453047d05662fd8b5913a904be02d88931d1e0c04488812f05ea087c0ac412f9d1e0c04554805b10760114563405b850a13d427e84e91d1e0c0433084c100b6) (ReplayFast.packedGroup 6 0x11642678929158a013c384858786e2241a22cc05b178e116449d830d120e108c2c2cac5009e0dc4384442380b62f1c2968beb1092213c4298801120e1f6c5f48a4f1256249443a89291cf2108c2b28ba70e2a31a2211c877061a12ec25b81031a9a0f6c2cf8b6f1eb60dc20eac4c109d2108c0ea876d069a20b2211c4fd09d2130408b842308b216140e4c52d069a0b1c1e985570e2e26944bb8beb1092214c5028a4f100207222c2c34d09fa13a4260830d022e228c4e8899f06f2312448f80ef01c635e47b58585027e0dc40f289e3054a35ac12085f5154116167b5804515a620e222cced712750f8607b8bc700b625ac49c834d169a199c49c834d022e12844f288e30a5a24741fd8beb07c2215402280d305d61ea458643fb93ca1b0c29686d710f2029c42443e188a60f8207bc69f01ed0db616384a1069a0c3408b836d01de1b3c1fd4379869a0b1c2ab837887f7029c3c087a3142e31dc1be80b7037a0a6c0a48143005e08cc0718f5d108e1e3c3c8879b10ba0c54375824318210de61bc856b08fe31246338a7b1c8603c443183ad0f521e7c1c143798d9e0d341638557134a25dc05387810f461fec50b8c7706fa03041bc879d0f361e4442d81c980ce350207bc9c512d603dc2c2834d123a0cf40dac83311c503de2c2834d01ee2f1c02d82c7136a261c44e883311c606d44e7856b098611fc62480f101e6038c48e81c90f461f5c3fd84590a3a14ac28f83fb0e8221e222cc497092a163405b83b9037a2674027814083932f1c23f84c30ad622744c389b50b0a0d3402d8a050fc6293c20b8f8b0dda1bbc62b85c70d961b34140887908b22ef41fd899d0a3a0ee46f441b58b0a0d3441984a1036a2474267899d11c622744c389b5069a2f1c02d8117177a21e405387810f4627f41be837f0696030438881dd0b0e1cdc13a8ac8814f1b3c163834d140a1e645278d41062e321c37680a70a262a120dac585069a20cc471889d130e26d416380f7178e016c48e81c90a3a14ac28f81b50f021e8c1fd8879142e123406087418d9e36541f2838287f71b445de8d79084e20bc02280d300c2008c1e288251f1106d6368805b140a350407187c10d9e21e46bc8427105e06d43df43438d26347a0e4c91d09420d3441988e3113a261c4da82c703921e8c3eb87fb17d20fec3a0878f06861e6c5de838310f11d0650a8d4087f715bc77e43838d9e3dcc63b43438f2221743c7879b17d20b1c48e834d1066238c44e8987136a1b444ce83b9168239e424a80b70d26120437686eb0aca12ec07f8383037a0fec4178d790e221c5443c8e2d062a09cc1a143fb808a0fea1c1c3830b2609e43bf41c9923a12841a6883311c628145278d410e821ff44fd8be9142a15bc0e48c8714c621e41dc8bbd1339285644e8987022e30723a0ca051a82293c08b8741058e1c5a3a0c4a1113a261c4da80668e2f030450a434583ba0e0c043859281ef27143a0896a80d3030468140678e3a1c5c388874901ee01a403383451c5a1b2c6264741923a161416384c1178e016c1a6874109fe155c4da898714ce20cc62480f101e6238c5de88790d9e319c43187150f521e7c1a1837918ed2ef619e804f0da235e4213882f00c22c8c79987bf02be034c7b080228e83161408b84a109ce261c44e8bbd0e82105c3c78a0513de1e8c4fe834b018230723a0c99d077222744c389b5069a130408b874113fa1e043c489f5149e28643d38b4109320dfc2c186930dd91d061a682c70182000438e87170ee61d2407b80690ade0d2c0e4821714c61e9c2d6848d189a1b2c3a04bbd933a0ee41a6889d130e26d426088470f1e28143c889fb0f462174486834b06fa0dfc06081dd0e2a1c6c13c86ef177a1baa6bec447088a1bba5dec5831779161634f85849acf08742ee4d65854a3b3a5e3cbc711f9352e2b584c91b2d347e5028a4f1e16211a68cc0f1019534363e08e2697e3262c3618cb296730c8459c8326978f3c045f847c1869a3c3222ccbc70c8e1f0441384590e3d2ed65028a4f05c22ed45d34bab83aa2eaa67ac78f108e038c25d4bf197e223b2624c795108d2fc602d88f9195a241429686c311d20d3436b884910aa213c5028a4f0f521f6c20b8ba70dd60dfc6a7828103ba161c5f84c3d9b8a3604375498d931a3502619c47f090603da5f8c98517d303046194bb38d2612f437680e310c61e5c4234a6394c616343498d8c97570dfc3d28b8d941e36a25a6c1d510592ce60d9816696431a4c6f44b018d3e2392564c6cf153229243764ab3941e3a52550cfa11395109e19a80cd02ba34dc19382530496109c0c3818b00c615240084a7b8886111c4d28f8b14861bba2abc557111929160ae8eab002128562418b90932f0f346be477f810e01ac68c877e906707544e2882d8192200e53d837e8f7f034c7904453819a114a3b6c93b12621a2e3618dec884713044668f9d11ca236c46b834d084519ee06489fc8b1f28545f542dd805200ac16e458580b624e200fc01f078d155e01487951639114e07f8ad2884f06b41b944238ad614b46d58ef6883f1f743488b8c87f701842ab43e185ca20ba175c0610322061c011851705d50ab61dc890e850b0d341a3892084570fec1ed4209844e193461d417b816e2cfa097c4c3138903d6180850f0582040454a89e880b708ac02d82d702f6))) (q (q (ReplayFast.packedGroup 6 0x1c264f78adf05aa149466746298926171c1fc8341069a18a432b8de312762414181831f05e60bc44ef80e3042218f40c48e0f0f8e1d4a314c6570e12016c45f88c711560f4c29688bd114e195c181870b05e223041088e1a87f3171c249805b0c520eac02d8629018e276436188fd07f224cc4fe878113ea293c3d3884f0dd60df432d8afc87f31b0c32b831f13a6187c6ce8c44863f0c0c11185f517b20fe418f470b8606311c333c5f512e118a645b88b110ca22fc46386c30a5a2fac4248855140a293c3d4878b0dd61bb462286370ade23044538deb1156180e03389fc8b8f1a7c24945c58c52094c13343e18a923b8a1d5c1db09a2031c1bf8d6f0f461e943d38695058e0b2c52789fb0ea22b3437683ab07c22d1c2b78cb885471df415145c1877612722cfc5f504463bea249c9c50926016c4eb88c50aaf378c4f2449380b623144eb89c503b6031c65288790aae147429788e3120624742498ec31271124e4eb81db113e167c03a834109260dfc6b785650f46293c576459f913e0cd456c86d11af234dc5fc8f2b105e057c00486310e16161e1548b288b0b1c44395803c8aaf016c46289d7138a134406381db113a2da43d2874f0ffa353c66b8385168e16341a689450ad61d1c07c84a785961c5a249c05f05662c8c4ba8f330c6238ec56d44898d261b2c3f84459997a15d2211c6cd0ad21bb21d5c3ab074e25cc59988b087c300a4444818910c9055e3ad815680cf211c050806686db03046a48068869717d46b3406786fa0dfc20c808304ea280202dc05b00ce07c635089d682ff1b0c1a68a05149e07c442384a7174d029e60a8aee80b72f1c033805b126625940bf89d713b226fc361834d112225ec4d4834b06da0d0c4e985f5128e0f841ec83fb0f46029c58543fb869a281452784170dd608447c243e18d8622444bd89a909421f0468287d7109207941dc838395fa36f403483799a3a210a1b6c6c3069a22444bd89a908fe120424189c91a3e21244c8434b8d860d34448897b135213a477489c908fe0d0c4e985f5128d0d0e36182c7069a3c640f88781109227f457e8beb05d70304292884283e30b1c1a68a05149e28b420b85c50dd507963c0884913fa124c5f541df869a281452785c1082d07761be837f0692020c0eac1c10179072631e8a09149e36420dac21d047503de3678c9d1896218c14f829d0f521e2c3cf837f05aa065407b417f8d3e019c4eb40f781920782033c0f71732019a0acc71d091103de03386a101ee019c02d81590916045c49c834d130e22744f289cf175605fa0acc06700b603dc0ac8939069a0b1c4f28bb5113a261c4da834d0f4621245858d4f06fe07746ac841704ea3b1a0acc4dd0982122c08b8939069a0b1c2ab898713ca3e645d58ef71892218c078878b01960b5207bc6a300cd02f639b80bd0e35019e033896100b624bc1a680f7138e25cc4448117175605644de817f9dee218c3c5879713fa34646a0415980b6019c4978961058e03dc4e389c5069a26844b9888909d205643d1884906fa0dfc1a581dd1ab22e8c763415992c2271c36187c080cf03dc0ea81b500ce25b41e9896309d22f1c02d8923022e05fc562804f0e120c340ac417f92da0f4c4b1852d17d6214c400884f0fb621245278a050d8621f44ae895b099e2d1448588d103be0cc42b284bb096e24f40718d4d07b60d547088145987e1baa033c1b500ce03dc02d811703ca05141e989310b8e07220a2c0f703aa06d403381e5178e013c27e830d00b624ec4e8834d0b8e31247be80e3028a05fc0a341e589fa0f7c5e381f10d8614b45f588490f82016c5e38ac50e120c340278586814f0a6c706406781ee07540da81e5069a045c5a680670d120de40e48f7d01de0cc448f406783ca0b1c02d81170942171c05386c30a5a2fac38b884910a628145278bf1100235046758cb500cd029e2748bc7061a07942e384a1069a2d34163805b022e262c45089b9133e23941dc891f066203bc1b680a70b3e1e043d187d7056a27f463b8069016e06f41c182391de625e20f2c05b127624a41e984cf126213a421141b583aa03dc02d896b022e3e8c49c834d123a06d45a6833107f507560ea8bc707c20c3407b81e5099e0baa0f2c0f703aa25b45bb8bc701ee0f840ea896d061a07946d4884f12161f6c5a2858512b507960ea8bc701ee0f8418681e505d7256c562804f02b21c220f2c1d511a22f1c07b83e100b6248c0f2896d0a5a0ee448582eb08b224f41aa8aad1092213c3ed83430929116622982e5103d0bae4b6830d008a034c1758371037a25a418f8a6112cd07964b684e916ed07565e383e101ee016c0ea845903ca171e267834d178e07c42968beb078b212442a8a4f0f52180c5d341f1861a0f144cf41e581ee0f8402d8bc703aa11641a68117169a0794361852d1a1a07220f2c0f707c2016c5e381d508b20d34186811711ca07c41bc89d101de3124071891f114635e47b58145028601140f288390496057419341f181ee0f8402d8bc703aa116418681f1078b2b14027870906e2247a0f8c30d0942239445189b91142262c1638117133e0ee448f81f101de029c3c087a30fae0b541a58c7700d202dc0de81dd0e223d74138873683e3228c2298d791ed620e4022806105d6254c01181f100ee0f1415284351651116602d8bc7061a) (ReplayFast.packedGroup 6 0x1d3c42d81e50b7e0e0c59f8af113ea213c6de87191eea1fd422c43838fc21f6c3c5884f183e2bf46de81e98596210a0f2c8f3077234f442d87b70fca1e9416b84d3171e149429b851d1bfa232406388f511de21b436186570e82122c47f83db1baa393447381e511f6138458881e906fe0df40e2828b83ae0a8a0f4c6ff06820d1c077833117f2327c317846b00c610f42d583c903d2000c2c341e58772134c54583cf0bbe1f5c57985731c9d04ee3a0803f0dfe122c45381e5144617e42378305027623a401a834d0516181442a88c90f522afa0f2c8f30e82229c27d88f511de21b436183b9105a23a459185ed16520f643e087d7109207941c14b23869a1d0445384fb11ea23bc43688ff07b60d0c23f88fb096e15945d9482d91e60ee43a088a709f623bc43686c30dfe0b5c59183050bc617b447f83db169223ec262882d034602a4464803702f71f5c0fa817b02912a5e4f68a96851711bc2fc86ff15fa2fac30b851d0d0e19f4690828b145d04ee23784f70bf2288c2008407027637fc5e58d2095a7269423f8ad29657347c3c04b29869a251a591c4fb060a1b02569c443088e11146284ac98a8a2daa55fc37f157e06f42a28d20957f11bc27b85f90dfe0df41bf829b037a2dac6904aa1839a03143aa8a30952f147469046058d8614ec518860510aa2a1614d8f3a8b1f066c0f0403f807e2412227c1c519c100fe480803f089e23d4477886d0d86213457e884910aa293c3d4878b0dd60dfc32081c503ae1242227c351069e213457e88550f521e2c60f82cb089e2612112c3a7075a16f2033c9ed031900fe47a80670e82160443688a7007e089474082278d86212442a8a4f0f521bac5d3837d06fe19040cd829f03c1089636180c90a761e142c78adf059607440e087a506fa0a744c2403f89f623bc43686c306820d3447483051cc20bcc178810101fa089c11287f700ee28bc03c803f18d2052406988c910e61e12541c15d14c6062a53dc4970d2e172a531c5450aa22912033c90514c61b0c474886d11de23d448088ff069a311443187a90f161e5c423837f13fa065c03347558eaa049238bc1cd0e2d03de164834701ed29ce2a8819094c70b5c43688f5120a240447f86c3109a294457e829f053a21245048a4f184e311447bc8f7042929862fe850f1486087c11c4a438bfa143c7048076942b2cac60549eb8c3e0ee436a884f0fb620246e049d989c60f6474949d58446227c17a8e71025a27aa07ac0f5048103ee51781490286012407d80769393367437549a98bfa013c27c823d04820a1c2878a2f1323040c0a3482d88fe131441642c588e20b124bac04902912516022882e8ee3227c7a78147043e28ba3a4c4fb0bfe013c5ba8a8f1c1a08f401082870cdd1b8e27d8105179902a62d683cf05ae282452780a9188239343a487710429148e3488a090dc6148a495c5e713b9224e5048a96908b3d4447140a988fe0b5c3f18523145a2ee42b980a88cdf13e4517814302920404337483391c20ee4416c53b1a0e28c2371c6e30b911f4e2fe8a728f7f1b54427880914e9177e23f84c50bbd1e762f38eae8eff173c4cf477d918e1db634f88c48eb721dc110821d145e3ac44114753883a2fca2e7c4c5079e2ee46a985ce8ea32ff455d804903fe05223a3c1d70e6d05165028a4f028a2a6205ac15d1e5a02d23a0c37709160622398c0291d911cae13a82791b69181636186850d0e18dc30b86050dd51c2e5218aec8c53042c25d4605957e1b4a249c43b04dd11965dc8c5f024d0fe622d8a82876b09d4151403d874e37141da803c85230a4432a431f8a9238ea0c4c05b031222bc4b2896109a20c7c698896c87cf09fc2e5408189a212742c9812b0102332c1f38465007a1cc43e9431f9e0e062602d84930b8e062445d89bf138e076c1fc8341069a0d1c49780ef063e270c47c891306060bcc0718371006e181446c80c31b521d54090460597f20cc44128ecd1089047608e8128863f062424985c700b622ec4df89c707f20d3449783410cae23e418182f1063e084430f870b13810fe636189a112e6222466b83459b7e1e8c3d28569149e283c3758afd17d6181421487c3108621cc05c8d6e8313171c24983f9068a06244ec89d50c520d041a68347126603bc47e891706060bcc07180c706e200dc39588dd18c614ec0908adf0e9d1cae1988bf9104a3b3479446298d862754449889112f626a4063872b11fa1d0464c89fd01de24cc48b82b50b3e274c384837f06fa075c0e282a31c9a216c5078afd0c2e18a2384c6c30f461e945278adf0dd614dc32187088e831b0c3c089f5149e1e9c42786eb06fe0df457e8beb04f2075c0e284290c0a1494679472b91ba318c38bc53b0b1d18a603a82bb12e90eae29287aa8313124c2e383f9068a016c6f184d103b63cd44f18ca501de0eac1a0834d127624142fd83031d0e2cac17980e303121d343a887e30f4e3c741c28c0102160a6c03b8e5d10710f162418a2c868b016c45f88c711860d141a0834d1156229c2fd83031cc20f141a380ee878b2cac1e988bd1d0e0bcc600810b00ee143c72e8830868b14b45f58853100221543d48849149e1b0c43288b7174e1bac2b783c506fa0d1413c82a287f3171c24983f906820d34314865713b224cc47e8303063e0bc44e9861f04221c2e31e8e1515f9)) (q (ReplayFast.packedGroup 6 0x201442480690de103de01f874101ee278c361817b05d60eac49b8df504da276a1d5c0c7069a2f6c4fe8b2b139909b636189831362226401f826d089a1e044fa8a4f0f4e213c726837f15fa2fac6de87470c460eaa226c03f04da1c5c47083031cc2031c36189831362226464c8c1f01de0b2c384871512360df41bf8acb06620a6c227826f1c9a185c6ce42eb818e260c4d88899098213dc2708b8f133627342928383167d09b61818e610d86260c4d8889906820d1c1a7835105e60bc407780e3043e09b44fa884f14622bf45f58dbd11c2246c311852500ea01e46e3426d930626c444c891b092201e45828075180223844e684c7154105ee36189831362226401f8741118613ec0bd89db1bea24dc0d1c2850f0221244fe8afd17d636f4175417b807e230c186874109f61b0c4c18899091616fc47b89371cc21b8c4e683dd08fe1d244cd85e70346131401b80a902f620ca07bc03f0e821604245837701ee045c136844d1142262c4dc89df0bea37d449d834d0a7e1a4434986cb0d9a1d144cf84f708a627442cc82310d81114e163834d0912346a226c26d01ee00fc361861f15fa181442488550606293c3d4878b196a1134375837d06fe190414d81c50b3e1162226c341069e0d44178822308b10fee1a08637139109b607b87410c7a082406383fb04da24ec1a682c7105a12e43778d1b10c6217c4e887970f8e211c6e98b5684db03dc01f83030e82031c1fd89b9131622842f2858104da10f42298863150a1132229c0c70c7a311437786950d261b2c2b28c1f0f021e240e48a19079a1fc425b84c713a111364dc898b1142179442f87cf0f8e267c61385ff04223bea1fdc581098213dc63e8455133d09b61a0834f06a20bc41088c271036064e3d4878b089903de01f87410b0203dc13688a1131626e445188c713be13ec18685f51bea24ec0c9834d0bea0c3427d8a05149e211c20b80e3042217642ee86370dde15945ca83d9009e051c5738a2e83270d343c087a313fa2c2c1a481dd06fe02dc14d829f037a052411c81e1009208840c98076850b1f041fd426d81ee00fc3a085810d86187c57e8849149e32d43bf89b30bea265c27d830d083209b414244198d86187c57e8849149e32d4427880910aa1ea450286eb06fa18dc32e85d9044a084420c887503a909b630f8afd109e20243ed88550f160d341a7835110ea24944f888cd0eb60114027892904da24c44838453175e208a3adc1f50292034c3ad823c93e3187c29d80bd053e074452b426d88fe187c13649978d86187c57e8849149e32d442a88651162265c45549b38d86187c57e8849149e32d442a889512fe24d44cbc34d03ab0754113477f8d86187c57e8849149e32d442788090fb600fc3a083031cc237d4181861f0916230444a897f0dc6272c1ee847f0e922664136c3b90bd6131468e84950b7a01a429b8d9481ef00fc3a08581091616fc31e85e5041222844c589b91146231c07b84fb061a03bc48f826d11ca10f41a0834d12761b8c17982f107ba274407182110e921dfa4c6c38315e201a43c389f513fe213c378c6f114e923de3a088c309f61b0c4c189b111320d0c23f89cd0f8212363c0884913fa12345f54745858e0ee42f5895f0fae1f7450289ff05c216f407289b28a7f0b1c01f85f50e8214fc4cf874510c61e5c5af898d13a11d1616380c70e82160437586ed0c6e18ec61089d108fe131c0768b5f160e1e3c387c9fb0fe114fe16380c71372262c45083df09a60ee42f587cf0dd61bb431b85650a7e1d14387878f19ea2d7c4e8470f93f636b229fc5d70ca60f6478f8cf489731b343658693058e16b42f2863d0b7e031c4dc898b11421d042c08565091231f44e884b907be23dc3c087a30fae2014414899703ba18842dd870f0a7e126a4cbc5bd0cca198c1dd829f19d123de50281c9132e0b8225cc99f07b6257c25c8f050fad122616380c7098e03b45af8b070f1e27ec244482d858e17944dc898b11423114431885f0f9e1e5c3e3899f05c22d7c5ab84f701c637444e847cf8772134c063885b13f6201c6d68dc08e8f07143a347458ca6175a302c61f0d862bf44248855109e293c3d4878b101232d430286eb06fa0dfc320865d053e071411280c713fa21d42484605869a0d3c1a88875124a11322c3c2c7183d116644a897f089b307c4398491089e1132136c26d1ed607d41988149008a2a0c41c443d819207543f08863188a1a5434986cb0d9a0b544fa87a706fa0dfc14f829d038229741dd8539093507563d4878b06fa0dfc14f829d03a90f262628b3e8413179431e861f0d862bf45288d2b10920a7c14e84411412293c61386eb00560d3447b403f8d3e00fa0f2c7cf08cd04ee2a786310dc103e62a9833d0dc100fe01f890480ff160463e89f113a100fe3a0803f0d8604ec08b83c903ca372c01a807f04120f5c47d84c71bfa2e3c54b88c880ff1d0437f86c30792079408b8dcb08de17e406388f511de21b447f83dd094201fc38b88c90e122afa03fc2d70d860d041a3834f06a203bc03f885514622bf4464861711ce2fe46ba407f818e23d4477886d0f521e2c3938c1f059621cc3888985089e1d141c280f900fe04821e4c0c70e8223a41a68bdb13fa23ec3c084e10f81079647984d3171e149429b80c711ea23bc43686c30cae1d042c083b91a7a) (ReplayFast.packedGroup 6 0x24e444e8987136a2c1c4fe8f8d0e3e1e043c4876f0ff228145278a19082e072432e86ef0dd61b341d584a50ae907265278217140a18f40e48c4482db195c058816d085610f40b7c7a30f4a1e6452789ef058a00fc43c889d130e1b3c16486ed02de0c5a21ec657016210ac0b687410b0200fc1be829f053a06561bf8879113a26d40ca442b88a605b432b84a9007e1d0436888e30aa60cd42e5891c832b07842c786cf05921bb460a819482df067c57f416d8cae10f40b687a513de22e443c416d8cae10f4058837d06fe0704041803f10f222744c386cf0592032416a87810f121e6452783170dd605bc0a8816d0cb6197c6e283bb0855163e1bf837d0106163a31cc47f0c7124963558cf48e77006c39d468d89862f7231cc68d0c7124363ad8ddc91ef35f461e48a38036347a3e0c01b0f81224e00d8d988b330e9c2cc486b8d623ada423c4c91b5520de3538a4c8ea30c043a841df8036077a419c68d1cdd18d62f48634905b006c503482389f22762410c30113a903ee00580fa8b9f1ab42e7417f8d5205fa1d6c3ad1b291cee261873a8fe3000c52347cf9cc221aa3c6c01b0f191e7600d890c8eff0cc4541436d85960db23adc6b117b51d26356879c8e8b0cc453143e1866a0f822e2c3330b89177e35685de8e1f00b462146ff8d5a2d72378c33114891b8e17e8f6c8cdf1c04768465383fa35ca302c01b108d10de3818ed4803f10dc00f45cb913e35e403a8f53174910f60588453051600fc21e45b1809208da21ec987113a26d448e8459087a277222cc96f113e0c0411182f510d603f44d74453807e2312162c0c102cf0b2c16a410d8062043403b40b1869a0d1c1a084a9007e1d0446288791272240c05888e3066a2474229896f1ea502c601f890306820d1c43c834d12720c045a789dd0c7a2cdc1ee84a9113a261c44f834f0e820ddc0b580c902ce1e8c3d28a0913de11642f1892b133a13e402780b1047a101c120821f0589059e01f834710f20d3449c834106022d3c4ee8b37139e1d040b385b1053e07441c2416782d62cdc4e7889f098213144ce891d0163013c18083330eca0c8c517866f13d202c40b380771632146441045b1807e22744da8c69019211fc4c38351069e16c434a8d810a722e422d8c89d136a11fc4c385b10fc21e2c05e45b1819226d444e8987084a125c2938a5d0b6216643c08873145916be3c5859990e60b521d5c693075512a601f819313c90eae2128d8083ab0734062812483931bbc0e486950d9a0b842548574832700fc4f083ab03aa36bc01f86c31092215452787a9174e1bac1bf819b0c82064a25cc1f5113e0cc41728f5308a6062c0d9831d1c7a099a0eac03f07561d042c081d5097114fe152807683ab26d444e898703aa21521d5c351069e0a2c01f83ab118a064c25cceff15f9064e4da889d130e064c42a43ab807e0d3449c834106020eaa244c33108a5116616a86990596159c2e542318bee08c222acc450b5a3172229c2e5113e3b341908d370496094c41789ed15b6018453943ab969e08244ee428b807e240a0bdc19102cb018441740f78a6e188c369403f8d3e00fa03fc4c513fa28cc59f403f8e8200fc07b8eb90b020594463807f08fe131c063817b13be09b449d834d058e114c0768b5f1a363adc583878f0b5e1c3a0bdc741007e01fc23f8eb9118e16042d6817b12760d3416384531d6d05ee75c88c7018e01fc26383031446068c4cf4165807e03dc2fd87411d721bfc24586c302f6031c0b28455051613847538ea1091a24d41d5823109a624a21d5cdfd171e147449a88cd16de27b42d585a508ea15ec03b428b8e8200fc0bd8455018e1b0c32b828b075611641a689fd0e2e2f6c4fa88db0f4e2afa22cc877126a24c423f84c716de39145c78a9711990a2e269828a875724a4244899485171b0c56983b91a7a1e943c787e510b63e1c1d5834d161635041bf86eb04f203a414543ab971e14943618ad3018e24941d5893088ab031c181826d14463a9c4d6889512fe266426084e1077234744e583ab87062a2a0b2c17b018e1b0c01f85fb0e823ae437f83770b7e05941d584e108aa11bc22c848d869a2cac4fe4459920e0ad434386850c5e189c32a8c6100de01cc2bb85a90b42151410244558b7e0f6c25b84bd0aca038c22a8929069a357a22ac0c70d86134c1dc8b8f1a3a34f429b878f0e9e216c6a0812518ea32d472686e9124a07140eb8dda875705942df817b007e17ec3a086ff09160f7422a84f70756288a22acc730d862b4c22a8459125212261a68bda88b32e3c29280c70d860ee43ce8b3f106e00ac1c182c7124905962d6817b018e1b0c01f85fb0e823ae437f83031cc2288c75384c109c237f45c78a590a3a115423f81a311ae243c0b280ef0592356c64c41659d0e0cc4565807513da2b645068e5f031a05942bf41a388fe2cfc0d187d688ab2e3c29286c315a62654446897707722632226c34d0d862c2c1bf872b05150eae23784010fa60bae11a80471c95068e1e787e3173a224a0bdc6c3007e17ec3a08eb910ca22c445b817b118209b44558b290ca6068a136c5fb0dfe0c0c511897082f71d0401f8eb9116e22c443286c302f622ac1a6834308fe22f42708d1f091905ee3a0803f1d7222dc45888650d860c0c5118ea7116a130427085e7077222f468e80a90fae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ea0a0c00509de094c1258009145e058c58881150281074630b86750cee369c0de85aa838308441168c29105a09c43c781d1038227bc05e40fb89de0c044b782271d0e227c07d4349858a2474462801b06ee016c01d84ef06820d3449c896f0ea2089e067853283bb00ec35182270cae0b14462801b06ee016c2c089b5113a261c4f28903009e3bfc1458afd13ba07742fb8ab11271089e01d86a3058a2474481899d0bd6195c462801b06ee016c01d8581136a22744c389e51dfe0a2c57e89dd1092213c52787b903ba24e413a8459139e21e41a3834883bb21543c587a900360d340ee822686f3006c02d84ef01aa07d418083810ea2052407e82ed008a012441787cf1a7503ee51780fb128a052213acc6f020a39541ed419780361e943c7885b16160dfc614808304ea065a1a1c4f9009e1f4c1808ab113520f720efc2c910f103e637385c880770b144e2803d13c2006c1bb88c500b6227c01d89dd120617c40ef86f9068613e423780f90cfa1a146f2850f0a8607b45614343858a006c1bb88c500b6271401e89e103be1be401d89dd120617c444f899d03ca24e448e862d156a279c23a846b0c92193403b8adb145e150c2bc86e10b4a0cf427188e3139e032403f41e593ba17c444f88211046088c4a88f4f008a041407e83d9185e20ba0efc2c50d4903e637c889f0c9219345178f250b5503d637c8ec1066604ec054cf230dc100ee16289c5007a278400d8377118a016c1db81df13ca1be401d8939015217f42378ab5123902a616288c50036271401e89e10b7e03d41bb805b0df226741ed80a9139e247431681e50f0227f406480f911c507965028c971a8103d600d837700b6271427c84e3133a273c054c6f900fe032448e88e30c5a03e201dc2c5138a00f44f088c5076e227c18080a90076013c2fe80f4807702a416288c5076e0c042df89c5113a261c4ce83db12560ee45a489cf098a00ea054c2c5118a0edc18085bf138a006c1bb805b113a261c26084f909c626744e7892b077200ee1e780a90f6a1f5c1f78af300d21c3401d40a9879e006c29180a883bf0b141db89c5007a278400d8377118a016c4da889d130e1b0c0f28939069a0d0c23f89cf09c60de402785fd0fa60f341f081df109216dc57e43e18b5a006c48e82b5047608446e68c2886f30b1400d89b5130e22741a1848309021b0c4ce87bf0c3a210a0f2c2c5076e16fc4e2803d13c2006c1bb88c500b60c040f28379009e1f4c1ee81050ee10de616288c50d8616fc4da889d130e26741ed83b90f7e2d2430e89cf098a0db41bc41e5858a23141db83010d86271401e801b06ee016c2c089b5130e130427c84e3133a273c2f383b90f7e02a41e78d1d0c4618743da83e915e61eac0f243b792060b1635082c487571b0c1d58afd0c4636f416485ad003631ac4218d33029e30343b443ab859216b400d88491412293c51686ff1c9a121c2b340d781ae00521a4c6c300362e9c3758c830ae615c4320865f053e23dc38d83b70e5a00ec1f684a307e50b16162801b007e396400d803f075624bc1a6837700b616041a489c111f23ae42fa841913850d2600d803f06ee0d2402d43ab803600fc1d58df511f10eae00d803f06ee016c34f89c713820d2619a8eb90516270a19ac01b007e23e218fc4fb05f3006c02d42c5803600fc710428b8d4e08220f0c4290ebd0726016802b0b9905b62fc880a81630b345028799149e2a6457786eb0502182421586470eea209a03ac6230b7900f600d803f00ea00f40588879113a26d464c8ca50d9e0b243c08799149e2bbc65886eb0e8e18ec3bb4075807a0fda02cc22305f100f600d803d02da0ddc3a0803f11c60a2c48e8553066a227c1728059032a20bc030807505660a9403b89ed02b606320cac89f02ba34dc193828f04a627b41b9818d0efe06ec0318ddf15b501d619a889f00c21714132826f049618c44f683e115b501662a98335113e01d402c81f900be0acc0c68175863a25f202cc3351d9a34dc44f807505ca12245fb82b3105e3cc45e0403d832a02c4062801b007e22744c389b5007a1e8c3d28a4f13de27ec16a82c513fa1a5434d893900b22bb462286eb13ba18ec4af899d0e3a3a5c4e784c70ae2337a02cc0b1018a00f43d289ef05aa1a6434a82c50ec21ea400d803f136a261c44e81cd02da0d0448e833306420c8c121814b02ea14e4293871d0f9218ec30c8738807b02c40e6837f00360d441a080b1039a3614062816d0e8200fc2c0889d130e26d41c2829f18d21c7c48e87f906660c8c0a585af10c602f43c48b250e4a00f40ba84c70a72149c6c08dc519a900f614f8c69016203140e685af10c61f841a8871f0ff21cdc399872d0e8216041a683ab0256049402c8cc50e621ba4253836d0a4e00f202cc0c508fe2a2c212859900b21d8a0caccad02d905ee49f86cf199905be2bb831e82db195c00d84a88163006c32b80b1039205ec0b7817b039205b43a085810cae02c401f8194832f065c0f04195927221e463b837d0692020c0ca417b839205b432b84a9007e1d041bb88c511c607d42a9891d066a05ea0cbc197196e1a54170417b884e0b947a9817a8857085c54c41c983921e944f7816d007e19ec49c419d949e28140cf819d15da0b820e4c65701620df41bf81c1053a0a7c064816d0e82160432b80b1007e) (ReplayFast.packedGroup 6 0x13544f28117139e3214283868b0e82238c4e2891d02430e5c172855500c614441b84027816227944da889d130e00ec01380a7814e21e2085c3470d861e3c50287910f36283c3d1885d062e36f457e8beb14722e9c289853c814f0d1c361801b03c20b2463b8cbf06fa075c033861f053a2bf44a5885480cf0a8c13c8273014e1baa013c58101622794361899d136a22744c3803b004e24e41a686ab050a0b1c4e78067138a135c5da87810f4627f41bf837d023207140eb872b0921019e14286ab069a134c1dc8ebf018e34f41b68d1d01d2216c3888383174e1fcc6624027868602c44f2899d113e26d444e89870076009c0e888e300ce27142a6891d06620b94565876513da3a740c840678076261c44e89b513ca0744471801b0326247426983b9171e34f428e87a5161a03e2013c0b10686009c00d89e5133a0d0448e806713ba01645d780e3021620bc09088e306620e5c41284a9138a135c28841218076261c44e89b5069e0d440e680c302fe1e943a78385024200e40f282a303bb27d430f8d4680cf02c401d8987113a26d44f28343123a0d04013899d0b7e0f6c03389c509ae12f4071810b03ba238c1728f27072d077600d8209069e0d440e680c303b9019e00d820913c200ec4c3889d136a247436184d307722e3c0638dfd0f7e34f468e851d0a6e238c30e874f01f2371c0de8ce4804f00ec05889e5133a26d444e8987139e0f641a489c500ce0744471854d06d6277448e8379004e27821bcc223113e17c407c85db0c9a27b21b5c03b130e22744da89cf0692271403381d111c6153400d889f0412278448e833101f227b41b4837881f30b9419882b5113e0e041cb836b06d201dc23a805f10ce03e40c6439786622fe47668ada87030cc441240f982ba20ba033c03b130e22744da89cf06922714266889f022e0d0448e80f913ba016407181110702238c198854d17f23b341928adb0496018c0334381839a030c092817f0e9d03e601d8987113a26d448e8341003608244f080f911c60cc41bccbf91d9a209456d4371905e034473a40f9839a030c07c4349899a0ee423f8b331a3a0e0a1a1c0b1120506563a2819486371cd43e68466858b301c0c34285869a243213ac0c30eaa36a20f0c2750592006c36187a31966078213ac1cd018631e20f0c2c9068e006c36187a30f4a1e6452789ef141e0c5c5d38a1715fa2ab40cf8513017207820b0c0ed02c10516355814482c328143f1816084db006c0c4425781861e72112c1cd0186200a0f4c2111c4507961a8834f092107760bf87a50e9e0e1409080390545065e317868681f313342d683cf0bce065c01c80f883a30734061837f03831e940bfc9ef141e0b5457e8dbd18d607a2013c4cd0d86006c30f85eb02fe2bf44248855109e293c3d4878b0f7220246be86eb0dda0df411286410cbe15cc248802d004e0fc207cc01b02562e143a6869b0fc6282407c84aa832f0d3c2b68c6910e62e0a0bfc29f08be36da0a0c01b028105c606880d9107502c635080b082c7007c24f41619b762d7a0a0c56b1b7d02c601d83770036062401f8581111226844b989c70d8623e405889c1019624bc1a6890d137a138407d89fd01721c540a087c10f460dfc0e281190899050630f8a111b4e0a7422740fb80361e044f78a4f1a022492065c5f50d86006c01f837703120c0c136822313860bc42ec861f07f502c600d803f11f21b0c4c98973134222241bb81890b0200ec2df828b07b6270c058892f069a24344de84e10f821e8c25e837f01c6071422640b1803600fc48982b50bf6179c1bb818906063bec7538371042213042708037137a0f3c37f88131032283c3de8afd0b760fba052c46b0c5e336a041cd6d007a0e5a01dc03b0d46029416289e50d8607744f0801b06ee231402d889f136a22744c38903123a013c2fe82b504760d0c1088939069a105c416878f140a1e4450787a310ba2bf436b8dbd16162e9c3758cb70c46020c286827914b9029616289e50d860774462801b06ee016c01d84ef091616044da889d130e03ec43c8347028224e40528a05149e02c45708ba702fe038c30540a585920d1c361801b0f021e8c4248a1706fe2bf436b85b302e2065c06580a50e79050607d8879068e0b141db899d13ca07744f088c500360ddc02d803b136a22744c382d704ea0de40f289cf0756238a07dc2c503ba27841db891d0076006c1bb88c500b60d2407d814113ba3b040b085411c61058616288c500760edc0ee89e10be224e44f286c300360ddc02d84ef16520a141ec87a3109212341bf8afd0dae185c0b884b911c5050616288c500360ddc02d803b076e24740ee89e1056a03ec49c834913ca0504003824f02c2058c28e8d7f17d6095c4248211140a30a20b1c2c513ca1b0c462801b06ee016c01d84ef093e02dc4fe848d0f0205fc4e74161803e0f1c21a826882830b1400d8377118a016c4f283b7069200ec48e81dd13c216fc36181410a3a15042a58beb15b62124313825317a618520a0c2c5118a00ec11383db00360ddc02d83b7123a07744f082b501f60d24277889f093e007c0a0882f078e0584208846b086a09bc134831b0496222c5178df6828300ec16288c5044e006c1bb805b09de127c49c81dd13c2247415a89e5113e26d444e8987008a0f0c0a0826504d20cc40e888e30382)) (q (ReplayFast.packedGroup 6 0x3ee23682bb032d029622280a481f3131c2508f8718be31d207ac199034102f61e480b59ac6177a058c0c70b0e131c054c0ed0f05029e28785fb0d0d02962218d89134901ee287807a810732d436189b880f7013404e406785021baa02cc2c91ab6285a021c2e5102d00f62fe86848077002c0018830804f0b7c1708213163d008e01186a3007e271401e89e10046009c1bb801b0b8e1be42378903123a17f455a4023807600fc02c89d703b602944f289b5113a006c0bf8939123a008c021814106fe2eac6df89cf03c2238c2b2887905ca18a425d812106d220bc176810d12060ba460b4043804600fc01d8987113a26d44f2891d014a01644eb8341068e020c43c812111c5008e01f803b13ca2474052805913ae076c3618027022e0ddc26084d9139e15ac0a0868b0276295447188790a3a0b9419880a91d3a019c1de8063105e063c0c8815b0416010c0114067807e01644eb89e50d16238c2b5803b03b61b0c08b837714aa04ec28e80b510f101662c080a5091600fc4f289b5113a261c013803b06ee006c48e805912720d34163822502de238c033887903c2042c1bf837d197e105c0eb83b480cf227c17283311d3a2dfc1e08195075d016601f803b130e22744da89e5123a006c01380a509d61b0c02c81d111c601ec43c81e105920dfc1be8cbf03ae019c01d803f136a07841be837f113a0a743a38a79023101ee2a6889f02420b941b48e9d13da02c202cc03f0076261c44e89b513ca247401380a509d60d041a38351069e21e409088e3039a030c02c81c10709016601f89030076261c44e89b5123a238c07a89e1056a009c2fe846f0186073443c801b0d86045c1bb82a300f201ec053885510c62fac57e851d0c2e1a0431b86e90aca168c10281ab035201cc02c865504a60ca2053c78b0ece0b540bb8173059614a44398156814b00fc4e289e5014a275c0c9803f0e8200ec4eb852d09a2076c36186e4814b00fc4e289e5004e00ec06380a5139e137c0538939069a03ec4fe40a7807e02944e789b5113a00ec48180c7007a2784013846f0d863a5c4ee80a70e2e238c07c837f06fa02f40e281d710f21c840b240f98076031c00d803f136a22744c38708817b00fc48e890300761b0c4da889d06fe0df40de81c503ae03e40b2851d0e51029e01f8987136a227401d8903007a278448e82b5004e17f43618341068e0d441a78879014e238c054833117f2018c317826b0d02092c32a40a7818e0734518853b10aa1ea43c58767070a0cf405e40a5807e00ec063891d130e26d444e89030b0200f44f086c3098e11fc1428dfd171e029c49c88e30a3a0e0c59983b3014a02a40f28879194a078450b82c9038a075c1be878105461e641398aee83cb227c1cb80f906d227b2054c03f06820d1c1cb8878807f1a8401f4083869e0d440ed8274807f1a7c041802709ca0a7c00d803f138e1b0c01d80a905ae0d34112820902de270c55f88a30f4502a619980270076006c01f89c7125e0c0c0548a231385032e07684cb019505be163834d0d86187c3ab816f1b4e212442a81c5140a2fc43d4878b05ba180a041c6a10d3e020a065c56b0689020e0f2829f01063d1401f89bd12e62684497803b0b020a12041c6a10d3e079404183330d42032a041c6a101061a7c0f24083804e0ccc350829f06061a8479e803f1382288c1458082867b01ec0bb433592320b9437888168413236410488cc86671a8419a429f86ee09b213ac0c30a6a36a456f88550f4a1e2c3b38385017a01ec54641e5938e3da401f418980361a840c441d58bca115208cc2c90d86006c3ab88490f32293c08c416f8d86221465a411995de337437540f58d861d5c42a878b0f5207340e883851b0a0d4414f80bc81531b0c00d803f0eae187c4248855140a1e2c47c828b1382032c497834d0c0a369c08c89fc804f009c35181e504ea006c054899d004e00ec1bb89c5031200f426980c713c21be41dc80f510f20d1c36782c919321e043c4879914320c5c24e814b0a3a1b844598de481eb09d400d83770312009c4e2803d13c200ec4ce81e5077234f43a786f909a602a40b788e303aa038c48e862d0dc203d41ed84bd0b2a12fa0b7c6f91aa205bc6f241e5804e1a8c01d8275133a26d444e8027138a00f426980c703ca21e41a386cf059232643c089f50f321e9c18b8315123a0cf447181cd029a2e141bd803904e60a8a0f2c275004e0ccc48e413b868e0792054c275004e02a464283770d460622054c2750076273c4ce8027015221e44d1847f1cae3262054c2750686009c4d18275004e00f44f086f9123a0ad431683330276171405443458f2a2d7c3858d768687240c13ac69f004d0826355803e83cb215c6334083810600fc4e14165988a393415140b185ca0cc40c8877f02c9029e292848116c5009e05889e5113a00ec01389d7014e24e40bfc6ab069a076c36182c706fe369c6df8d6f0f46188c30e80b910b1029e05889e5136a22744c3803b02fe029a0c9c6c3142600ea0bfc03b0162009c4eb81db13ca1b0c4da889d130e05fc00d834506fd05fe1a1803b0162267401389d709aa076c4f2811706ee0d040bf801b031224740c988e305ca0cc41cb80630aaa3a746d1818f032220bc0ad820b0122398a0c9cf4704ea159407184bf00b20f6a0bfc341007602c44ce802713ae) (ReplayFast.packedGroup 6 0x1ce03988fe855f0cb417481f70c362a7c15742e9873e0e941618a9e84ff0c2c14542079382063e35089dc82773e544ef40b1860e0b2a039c34f00e624d401189670cae277441583090d8202c45628f5f05d2272c022869f04fd02c61a7802312ce277418482bf0b0201cc32b882b01620e8c1a086c11182063c27284f1027627020c7c9dd118201cc49a82c713321a7c4ef86a1138214b40638d13168102c618486c1098224d415f81bd040e063c1a188c1016239a414a82388163139427889cb016227021a1c3090d8204f4174418f837a225c30d85d300ee237c46081af0356030c054818f1395081e048824080e7008c4b383430cae20ac011896705f60afc03983a306ca081c1b4858106e21a74011896705f60afc03983a3112e2c241bcc09504810dc64b3836706ca225c58482fb057e1a1c33f809b0caa0bb420e857d13ba1a84360818f0a0101ce1b482070046259c15f86570b020dc403983791cd20dec32a84130c1e373a1bdc967057e39a432b837100e6026473343798cae20aa1b8c8970c3620ac70f42078046259c17d82bf06e20de41a7820686f3008c4b383430745081e1b4837906e2008c4b3858106f6081c0d58d2913b90dee011896705f6225c231891886f3008c4b382bf068605be239806f0bfa1a1470c816e86e3008c4b382fb112e2c242fe8e9e86d70cbc71743698cae20ac011896705f60afc120802312ce225c0248b09053a27721a8c05f00c22a7c69b8816869f008c1a18966869b0c2c27a86c086931b3c52f407380de01cc103434781d206fc09242af855e0e721a2c52f15550d0e38089dc867b0e941cf836715210cd61e989ca86670c5c51a86d4861f057c19a43058046259a175c33103ca0632174c2bf048109fe4ef801b04fe13d41e989c084ff0afc4608053019602445a94235941e201c00d85f507b2177401985d7052a1ad427d86a104fe264c11a861f0fce0b8211ac6a1061a270c02d82350ba62d5213fca0f13f617d41ec85dd00661ad427d84c1092a127423f80c904fe236a170c61f0bd616f213fc01b061a016c2078aad10f106260c4896a82cf17bc324867e80fb02e40b3406b81da031c163801b0fae1f8450287e30e4e3bd41718bb9024e049407a827f00fa28a403583cf0ee6085a16fc01b0592326a16ec0ff09790b2e1d2839d03fa2a7a11dc23b0de61a5c62742bb846a0a8e35088f8853f3804701429d86162ff438086c11a5204cc0808add07450a2e2fc8ab884eb201c03a873c84db3bdc5c6885a846b1a7c350823480eb121c2428d331ce601d211ac30b06ee38744e18ac5057e17ec75c823508621a1423c825d8092090211ac30b158a0afc2fd8eb91c6608d44df8f5f0c6e35b44e38f9110b6283c6d48e8911b108ee65486f2846b0e741d285d3052e39a2051c1db15de0c5c375860901462d42050c1db06aa2b8457786eb01422eb2118c0ed04ad08b635487e3149e0fd20f1c6cf19ed029e13a80a683470a3c30a40a783461af40d186bb014d068e4b488ed0bf61b040f1896911da17ec36084c112c608b44ad83d9003608d445782310d422f644b08967018e068a11ac96911da17ec18f86c08463248c116896911da17ec36081170d42258428080c7051508b64b488ed0bf61b0451184f104d9081653f824083c7138426d826c814f029c13a86c1061a23b20d0c32304ba0ca2053c189014e256c457827512d21a8434f896112da0a7c5c381a107b20f6c5b7829f12460ee426980c704ea21fc2c387891432127428e853b11a20a8c4f684b50b49068614f8923058e006c1dc88af09a6031c4b6858110fa257403f8d3d0b0e258c3c7874f0f1212f450c80e3093a3afc0d082e3024e14ec07a827f00fa078a053c6a104ea1b04053830311d9029e4b4818912c211bc45782750d8221fc187822d098e258c118823b0a1e029c342860f040a063c2bb8c310c5e242a102c46f04761b04187810f000a390414e8401009a12d42d485a115920812116c969031209d4360830f1246258445780c7003611bc43f82bb12c608c411a82eb045a143c11dc57b172a06ac2d4422d8d0a1a1c720800704760a54116423592d209d436080c712ce16b400d82bb12c61a7c4b6846f053a100401b8235079a3574342881b10c618dc2e88a3b01c60b640c785650d861bca15dc46f01da0aec1d9829d080200dc1e68464857711fc24c87d90fae00dc3f18bbb0fa5024e049806f08e63992151c96907720f7c13a887f09c212ec14f84bd0af6248c1ed89fd16de1e244f68077143211d44d5849c853b13dc14e429f92d23bac476429d8bf21022145c4f709c2256c03f896282db0c1427486c10bda05b2142c1cf1e8d09d671c818884e71a844b0422593f6283c611420b8ad612c2104c3611d65067e1ac8317033e1bb20ffc293071e08da0f2c3310c36092c77241e1818a3aa20edc357062a09f437541d7895a12ac079870e83a30b1c3c241cd8dd21bbc13b8d80838b0d7c011896c838307fc2e9805a835318c479b41a18f0627f20ccc0c313f9065e6f8853f047106565568a1b142d02a605489fc8327289c03b418f89761ecc25f413b8276272a0bfc0c51bf105be2398b2c82cb14ac2e04161858e0b2449041578d6205820a0c04d08050166364805882771d6c49a41218b5a21aa08cc0c705922e42085c7491335))) (q (q (ReplayFast.packedGroup 6 0x51400c449196260062247ce7b003112362cf8018836b06d400c434b86960062244ce05003111b6338801888cf16fc7974465969e006222fc9e7003111662df8f4a88ab30bc00c44539e720062227cd450031113661d80188897199c00c443d8b7e3bb221bce97003110d6760801888572b5400c4429975e0062213ca4b0031107e6fa80188833251c00c44179286006220ac8eb003110265ec801887f731b400c43f79a4a00621facb0f00310fb65b7801887c3306c00c43dd955e0062110c22100310f6e2ea8018843b087400c43d787ae00621e1c64d00310f063248018877b193c00c4223844600621dbc5f100310ed62fa8018876717dc00c43ab8be600621cbc5ef00310a362df828c871f178400c43838bb600621bec5d900310d462ee8018867f175c00c43358b7e0f72194c5bf0ca90b162df8600830b16fc1ed413b8bda006201dc3b9099e14b4789841f0929009644f802509c23a82012c86f0652226c4478185113e04ec4438025001a000c005883d058a130427b84fb110600ec063806b07910b16006800b000620f444f802f0062008c43f8aa51c92375c01d88830bea00640638d3e80870034001800b058a010a194c02310fe21bc162c89f0bf600cc017830914d10ade1d0839f05620c4208ec1d9023908ae194832b04b1081e006800b0006010a0c2c6a1113d04ee00680030016010c43b80330062227c17f82f48087008c40f40199f2a081c4ee89df0046259c162804313a610dc2f1801908a20d444a786c9030a04ec14d867913b6187c5b04185856e008c4b38cff11be0cdc48c413b8046259c02189d3058a0804185813b07460d041a8894f0d920b2422882b7086e178c245833512fe22544248799062e0c541218919066e237c0a78185154a052405780df003a09a430b867713b634ac5b082791759061615b802312ce0cd41a8894f10921b2448c833711be032452782c50086274c21b801b112e02541ff822b1612266449a8ec50692300c4e5401989160d441be813b0086274c162802312ce080419a85ab0b5214542b2851d13be0adc185801b129e2ab44248a4f0032050c0dc818517aa0e8a0c2c02312ce225c5ad891880330b140118967061604ec02189d3040200640c280df13ee158419f800f087210ec1c182b111fd0e0e1d18d0904d10df609d804313a60b14011896704020cd42d585a90a2a0adc1858897154a05240dc80af030a037c2b0801d08720d4419f8b5b07460274134828f00ed0d460118967056e0cac48c42b7858a008c4b3813b066a010c4e9889712320c2c100839f074a10dc1588b5b056e06ec0db85a9154a0ffc14f4335858a010c4e984fb13b90c3e183832f05960e7c15e8a9e858b0b144ee4305852e195217cc53b16d10b16460804313a6225c34f89df027623fc01189671c920c244cc830511be1a844e082f90a76253c16287e10fb61e2c4278c1f0b0e1a5449a86d906be3a1c510861f14fe0e8a182c8ff0046259c184813b112e103c4a789b705f31a7c4ef88ff1182008c4b383090086274c7248999018e32643c48787143227fc1dc895f07921a5c4e582e109c23a9c4ed42c589a6031c59e413b8086274c38183048147013c082818f1526174a021c04311fd023636780a08087010c4ee40738d9e028a021ce91011a147403989db0086253c364813b1182277416284c109ea13f427489c1133210544e542c580e6276c046851d0086253c556884f13ba0b2448c861f1012065405b86c90da204ec4608581112e0b144cc85eb05f216d410384cf1a450be603989db011a147400d8a3705c2123c4db42c5861a013c70686a102920a945b3855c8087246409d88c10b02006c02d86d10276230416282b106560c1c0468581112e09bc02182670876157c12585170ba62c6c493828d0b622a7a162c13b11821b4404680730b0210e40218a5b0c65010e158832b03e610fc021830f058904ee17c813a861f0b9444b8350811b3e544ef808d11820be64ee8de3136d02364ee808d136d0b4e2b587e3149e12b477b80e306821daa046c9dd1d2223fc1698935011a0be44ee830b06fa0cd2169c52d05f20c3c4ee808d07060e1446f8b9317d60f4c42489cb0f321e3c18581f309d2050c0718ae1129e0cb40c582d303210be62c082f8870b37ec4fe4383819237ec33d43818a5a2ab2187c381061e23021c0c9dd09a226da187c4c113ba023403989db0b021a7c35089df138214b430f84c3099e272c4cc82f90616198449a830f11be3a9433d430f91fe07cc183804f09ce0522169c14b05a6246447f806100c610fc18783410896253a099c5d302662a4a1bfc18b073606c4548437d912e04143298aa91526174c083813f008a205a046c08d13b90dc60278307048107366e281cd0cc9063e2738bc4811b3a440c789c1011a378c4604369874a0e7c15b8a9e869f0bfc73f408d91fe063c4e0834f158a2664267807313b6116c1ed80b7011a272c274869f096e277c1dc85650a5a2c841b8408d831e02344e0434f831e27041b4834f11fe013c2ff830d0b020be448c82b104810dee36181d0869f006c2c0834f13be02dc36183718a5a2664267807313b6116c11287fd0b1615941ed8dc31a86272a021c0cd01a6010a1b4c18f1382230401189670dee37ca1a7c6f700b50d0e1af832083270cdc54f82090325) (ReplayFast.packedGroup 6 0x168400045518b560002101c203000107b60f6800083df07bc000454f8aee00022a2c5450001150e2a180008a83150400042018402000226bc4d70001138e271800089bf137c000454d8b3600022a5c59d000111d623a800088e311c4000446f88de0002294c5970001148e2bd800089f715e4000446b88d6000227bc54b000113be2a8800089db153c00044eb8a9a00020fac1f5000107e60fc800089c3154c00044478e0a0002222c4ef0001110e27d800088831be400042eb8e060002170c4e100010b2e276800083f707ec00042b38dfa0002152c4eb00010a2e1e08b1483131be40c440a5857e0e82041c3d706a1006600c89b4805f0eac272802e80b713dc000401991ea0b2c00c83090565006614583b50036006445b805b0d82130435089a1018e111400084f709c2263c4d280a51ac60f2202dc2eb00021a844d084d105d60004368852d19da1fec527808280330a2c35089a1076a006c02d8ac50d823d7c4c784c109f60ee405280010fca14b400c405b8d422684368801b05d60004296805b0d86020c380885b156626c2145c2e1088e110c220801b0b5a0a2c4d8861f0bca2042145c9b50a4623d400d8eb903123ae400085fb061a1c041458f5f069a263c34482a51341148e17088b70a4600044da85c7088b111422384410036134429685288b8f1a844d045298d862992291c8b7136a006c35089a10046257447a8e49131e134c15243f7881e21e2175c9b50e060aca170c9b505971a7c4dc42b380462572152c447088611042d685e70772361a0c4c023031105161aa814481eb03d471541f186560b2a000c00111f900be1eb83f7001e00ba0f2c6750a51074615982a500ed05d629c821f165e2a4a0b8c3b909361a5c1704001800223745438171129a1b24164878503e226fa0b8c17502e106ce0d582f282eb275c0118965122e0cac17d82b106be0e742328f150b8e084470b8daf150d05c6543800111ba24cc4eb86c30d4207444df405386560822000c91700462594158816b066e00044a6805313ae0c241d281710735014e48b83370a1e07940bc8d648003245c0118965066e000402981750a45014e175802312ca245c19b800103660ac4132806100be275c18483a50a1e0a4c11c82370bfe014a175c02312ca245c19b800105620a3c28781750749000654380010f32212417589f280032a1c0d988bf12f6224417589f3109221545028a09149e1e2c03e8a1700021dcc4eb82c90036245c0118965056225ec44885c71962023410a89331c461232175ca870c3e0baa0d9c9170046259419b816b05622a1c574843f023e0d040b8894d0d920b240d980b7142e1e044fa8799109e0c5460989f283670b2454386c90682245c19b897b1122178402f84a51266028428e818b029606cc19980770c2e0a3c13340a185921b2400d8aad032a21245028799149e02822f0c2c90d9206440c3851d0296303c55645dd8bfa382a0b9c05702e5176e0fe89748bb30ecc21345d783fa0fd22eac4a508c9174e064853b172117461838b9e85d7171c4eb41758612275a0b8c8dd028207dc196805f02e205d40c3417185d623741728a8702821b440b88bb713ae1c0451284390c650bae46e814100be05d417545cb8cae171e0118d8e8b3f167c0f583048a4b0f5c16e436b85f60cbc1b5835f16360e7c15585248b830f0430a45bf876e1bec15f8625078219fa2dec049028d072e1ad8641174230a2093c12b024e072c58f421795322b8410b80e5198d043e08785b1836e06ac1d045af82820c8a2cfc2c3073a0d9429c4599865e02c22cac4a507450b0e17e839f074a0b0c2524319859203240608b5115fe0c622c7c30707220bdc2994571820201da1abca4f09ca3c3c1d58426850f0c24143423b8d9e0d5c322823a8adb00e45be4287804625a204bc35f1c5e0e7c14381ab012e01da2b3c6f516e2363a165c369059607ac25c455f857a2f0a2aec00f049e0b9459c42858ad60a1219ec53917860504493406780ce30a2038c14100ee01c41cd400380060cf2187c003061d028e00180a28267000c099437f80060dfa1b4c00306d10d3e001834e8327000c0c942af80060aba174c00305d102c600180b085d7000c17541c1800607020f2c00303c90b2e00182ca832f000c0cb407b800601ea29fc003148514f60018a6088db000c23645398006174a29bc0031eb9103e001840e8a67000c54845298006338a293c00319b1149600187428a47000c6404513800631c2288c00317fd118e00184628a1f000c30d450780062f221fac00307e913e6001850e89b7000c5c544b980062d6a1d7c003075d12a60018aa28837000c20d44a780062562252c0031611128e0018aba8553000c154430580062b72103c003156d05060018a9e80ef000c03b4043850e08a201dc61f138500d62b78cb70b1900ce0618d54806317f42398140805f2b3c25e40258aca1bca006c6950d362d92005c52d0bd60ee430f8d0f0075000e001889f0d7200ba001c00d0006002c182889f005e17fc3d084a50086009441d8035006235ac251402f801a002c0018207060a00cc017889f061208fc15887ea894b0c1444f803500660ed41a844a3897a2072182c00d0016000c3fb40438086226a148c5bf060905be2df816e846b16fc1484019846a0062049c5bf0125059e0b38018828b)) (q (ReplayFast.packedGroup 6 0x1a343eb84ab05be2af443c413589820fd418081850b9e04d41a084a506be0e440248879046e090410d82ed0d7e3d5c32988e3016e089c23686cf0a5e13fc10589e505f22d8c384c85b1065082e37d82c4826b173c1fa830116761c2c1088b3501c6040409a853304821afc4ce84c10a66090435f89cf079e1c2440c87d504151c2629982410d7e1bfc4e745cf87ea0c0422184e3088e1114159899d139e27844e289e5079e1b0c2f4863d0e121c2c1088cd30b9d1c2e180858f05de04d411b470987ea0c041a084a5072220dc0248d9e8e0f388c4e647059c46266a236c22713890fd6180822308da08dc02483f48e07088c22946fd888a271237ccdaf123d1bc600d868911c6267443c89c5139e1b3c2b5852f08b62992377c301046e05d402485948ddb087404140d78422038c34540cf819e035a374c2a50d2311bc2a840a5888e02922e1ca7117f503c624380f10959163641f852d118d0e0e155853883af0e0c23f849516e6075a1c1c6e90b190b6610882d91ae20e0a255ca4f0fc615ac34b84ab0d22170c69644f3809e13cc0a446e9810a162a373c44704020e8a372c2fb0566000c17181ef0a660e72366c2fb057e1b34223839c8d9b111c17146bd828614dc0818221032d1abe17d82231d351a7617586808d3305041d0468b80362e02341c4a517ae144a2a5c4470a95063e0c7810503822a52216c407085a10122d2c5f90b49148e0a0832088ab07bc291800085830b040b7402780f2009a189c5ff00b61b02171c4a50406000a154c2b516590a76137826701160a560d6868a84570f5c5e7419585521a0a0a2c1ef040601da04bc02312c100fe01f830911f1024e2378401080e024c773402581c60b6401284ba807f1c0432b819502761b040a2803f0cea0b8445d849106a20cfc1088295053a23646f782e31292025c497869d0d5d025e1bb835f157a025c22a811104550b8e46c8def00360c4c1648a170f022814171892f083e23e214ec701032a04ec36081450cea0cfc31b835104220b844de803f1176016c34f89c70d86006c444897302d60abc4a482c9053a24bc1aa8a9901da1e3c3c8879d0f36217405c83170de615cc57f429d889623e20a2c701032a1a7c4e3813b0d82195c35e88d9055e25240a282bb06820d5414e892e828b1c040ca813b0d821a7c4e386bd11b20abc4a486c3111225cc45d81450f02212403e87150ca9051636181450d311af6361813b1b52212442a8a4f0f161af46f788f9083e27f449746bd89d23ba44de87df067d06560ca88f90cae0aec1a0827f0e020afc2fd8b1714560e8c360803f00ee04f4573843108f21a120cac1950d3b1a7447c46b989ca1b0234ec3410e02195c1bb82bf0bf60e741d186c1037a1a744978d2903560bc410f80770122081234ec4c111760b1c1aa8949065a23646f78b850cef00dc120419591761c0447c82bf0bf61b0433b816f00b613944de80cb0e0217ec360805b057e24bc25282f10746065410f850f11b119de38088f911761a7446c869f138e19dc4978e890a2119de4c98701055e252436782c90bf61b0415f888905ae1ae44de82e112260cdc33b866f073a0a5c28746b98bce16b400d83cf1dea1e3c3c982750f8e33f234ecdef0e0223e42fd86c1057e22ec357892f1c3e1a7435ac6850d0e183c19446af8d3e271c3ce89fd01da27d44de884f1b520b8234ec7010bf61b0415f86571c3e1a74280854b88ea152c2ca469d86ee144c04a82048d33244c497834f866e0d3a34ac6c914391a2e1478076841317f42d2403f88861b04175803f12c1065634f89c70a6a37bc0ca88f9122625242ff83091d3e0ac4195820900e11a061958369073a080c0a0467785620c24342843108f2026457c832b0cdd19d602d82e107b1025e4b082ff1e2a387404b8abc8b47111c10181ef0b4519c63d887f4824f008c4b540198032049a333c019140101d600c807480d7006403546618032328213ac01904e9197e00c89f88637006418d40278032009a32ec0191b010eb600c83ac8c73006431c465b803236b2150c0190541091600c82448cab00646cd464f80321c8a326c01919dd192600c8d328c8f00643af464580321fba314c01919a1186e00c8a5c881b0064206461580321c62305c0190f55180e00c87c88c03006438f45f780321cda2fac0190f8517ce00c871a8be3006457545ef80322c7a2f6c0191451176e6d989c48b8f11ac2a845ab8c6e078a2cdc20309490b8e54c82e3183222b2161c59b0585118e23185a9873e0e941b384b88b4f008c48545a588de1a1a0d7c5530aa206bc10185a380ee0c141e186848b4329c41008550811b1aac04641cd99ce0732013c6af004d075e35881d68b3f17ac4f5423b8d5a08ea199c6c90665076e36781da833f1b3c0cf405980360162065c6b101950676355819c8b3b1aa43ca4175860e05d22cdc2fd0b3d15b626a856c84171aa4105407b80da01ea0d9c1ad0365165e18385da8a4b139c292455f83fa157a0f1c6ab03c50d26355834881470bf4051400385f6000a13fc70104fd070603781c083131bec0c445818b021c1a27fc58109fd14262c085088a071604281455b8b02156a2acc5810ab114062c0850088f3160423c447d8b0211f223bc58108ed15f62c0857c800316a4000457b8b4600022bcc5a7000115de2d280008aa7) (ReplayFast.packedGroup 6 0x87c17d80b309a214b40c483a3037a143c1e98beb044a238c06d89cf10aa213c3fe8a150ece1f6c1a28cab08a208cc35a41898a5a1b0c1a082ed094a0b040c283d316c6089438489ce81671b0c06382fb0d9a05141d184a506be0b0423a8879133a134c059853b01d706fc48e40b3933a0ee42f382c901d638a4691408b8116062448e82fb06722e5c316829d09b5022e10d821f05f6070443c835f06d60cbc293839b00e20d0c0d9808b0166096436e826e81670d7c19783230ea602cc55e41c193c223141088e23103605d63c58c98810b049c0b78091026623144818085138a176c0ba834106be21e40e0820f13c21b3c164801b113a261c2d685e5123a0ce437284d118aa216c42f89fb100e1cf43e381650cb629d431c420f85f6062448e84db067218b414e41c186be21e416482fb13ca083c4ce84d30472070428e80ea841f129417d804d046d082e2a7851a83830b1448e8c3713ca03ac296853b0d9a06fe19b88e281d71b244ce85e3113a261c2d683b91126348c070c4810137120c30e86230cbd021674c8903024e0bec0b780910266231444e891d02ea0d04252835f00f221e40e081bf04060794171833711c6026c2bc85510aca130426b82a5139e26741e7808501ce03ac11c85e3047617cc44e89870e29026e070809a83cb1b0c1af88790da2111c4f08c7b10b6283c77f86d4837f247436882fb037e14d4471833708c607dc2c081e5047106fe43c82c90d8606fc48e41c186be21e416486c305f6247425283410a3a07040dfcaad10921e64527831518ae090c0df89ce83831474361835f10f212941a0801b09ee150456d8aad1092293c63d86eb13c218dc223847517c906fe5a58b7a810b06b406186c900360f3c25887ed0fd2290439387bb10ba08e411b85e3006e08ec1f883ef0246021421081bf19260c6a0d6c4cb0509063e34286870c1e0a420bac2fb05e105be093890305622472048c091024d046e11183b308ca025617d8367094a14cc5d440918266240c09a891d05f6175432b816f0766267415882fb044623140378c1705ea0bc408d8b4b105e3d343898091011202541078651071e12d4259817504c22f4436e86330b0210e42bd41758cae289413788e306720e244f28eff1096000208dc6af10f20bec11182f10d9e0d04037865702de0ecc64284530c6e1944309860f02ea279477f811b13e505d615886a3067209ac372805f0de105be15882fb044608e209ac903044627841db891d056a008c4b582fb0471008601081488267240c0018126825f18dc38140e188e20382085c0230216000c097800302160c040828aa90266207c022801b028e2cdc3f881ad043e070403b41338216006c1808133009e063a099c00302160c045a58223030a2d24097c4e912d5042e001802312c50406022824081c311d416240cf91b60f4c472400387ea0c04099812f0422086c08080e1028e04fc05b80cf0006028c0858f67139e3e6446d84430e0e39ac409410b8602040409980e1028e033c0518003027e02dc260812f043608441fa86e30d0613a42718b3b10f21a9c23689e11eae0d0462a863d0bd2238c42d885f0a5e27ec3e38a7a8147299c50f899c8007033c09981010602038409f8147025e086c0518003057e0e8c2ee8241094a17ec05b846d133a3d5c47189cf09c62d0c3ed884f123a36a419c89e4819f04cc080830101c204fc05b8147025e08441fa80cf01fa110c08587491339042e0708301026604040a380cf08861bf207ec04f14e2051a067c3f5014604cc0018301019e03f4562810b07460afc4f0410b894a0e1c0b789e081fb033c2508101025e0844051813300060fd418080fd026a0d0425283870092194c0a38241016e13fc2fd810b057504d60808b3481fb03f40974101825e087c0518100825f028c099800306021bbc299838705ed03f605186a102660c0410f821b044e03f4022813f020304041768b1700ed03f6067813301460c044f0882f01fa0afc3298594819f028c1fa8301019e1a845628d6b1982264a067c13301460c0409783a3019e1292097c1330a66040418080a300060e1c177822f027e27a454d84a107ea089c31e812f09fd04ce1c18174825f013c180813314da0e8c299810107a62a6c09f89e51ea60c3c47188790d1a1b3c4a040cf87ea35ac4ce804f01460c040fe82bd162e08dc1768147198229b2051c0a3026a084410d821f04160fd4067844705d60acc2368f5313ca278471f88e2819f028c09a82110436087c105853905be0be41fa83010ad6033c37d86f7044e11b47a989e1025e238c6b5868d133a1f5c0278d830459033e05181350422086c10f820b0a720b7c17c83f506ee0c0406789e50dea330475e40cf87ea028c09a82110436087c105853905be0be435686c308ce033c1e9846c819f02dc1bb8701019e3874261847f0ace0b4c3eb4467814604d4108821b043e082c29c82df05f215ac1fa86571ad6324c2c0885f0f8e1c140278e0d13d214ca17cc3f506ee273c7b386f71c6e0bac46d89d10a6a386a16fc301020a16f4341420b8a720c042cb8571028504d6180858f046e038602484a50945028e1808135009e028c2c78236814704d45368a6707ea13f4051846714e2013c09984c10602084410f820b01c6040429f80e113c1082e10d847f07ea0c0409f8f5311c6)))) (q (q (q (ReplayFast.packedGroup 6 0x2240c3437985923aea1b5c98b11420dac0e6893a86d7330435741cd818e15ac23f86a909a2032c076883f00d60d746ab87e914821264212865b191607643e5885d0b7207321afc7270cee04aa1acc31b1c410ca6342843106f211e218dc31b065222941a1c33700f10c6e194831b11490ca600d852d09161b0c1848def07a61b5c45e8849109e1f6c5a088b509ca0b4c1ab88c286370c6c63f851101de1c0446183d300160b3c45e843711690c6e361801b0a5a0c24455831b1186187c00586d3116a21244298a4f100201e4158832906ae22f2194c4c313110c6e18488b110ca1c0415780a101dd0c3e2218147053e00041ff86c086030b341aa8aee85f314b436942f78c3e2bea176c2b900f1075e1958078837301b40f581b9053d026635881d68043101c54784050132008207dc0fb00f10b8e23785f90e020ae42d286850c1e014c19442df8e2218a2169c70119f50a261cf83a517da06dc1448076859f187c36483770b5a17943ab884910a2282452787cb0c7a1a9c3758cb103920d6404341c185d60702156c63d010d0a0614088e2850b0ce403c428185022c02141c5ad07720eec31c42818d92187c368801b13e60a0442488550bd617943c588d7083e1a8446688d90b0e229456282eb06ae033a140c61f13e621443e588550f1621245278799140a0b2400d88d310d20ddc16a819f1962023404388cd0c7a107a13ac7af0cc10986195833912a903ae3dd87c701d50916122859284b315a46bd42458a1a164211dc51f092908ce14183e681d703ac62d872f0ee508be34f89e2826b04d449c422d86820d7c0658938844b010449c421f9916197a10dc383061d085611085d0833b071c1ae819c834f195c53f85fd0cfd01d634b8074833b03a40ce856f034d083e15986e083d300e42f741e58d8a1b1c2fa40878cca021c33141d5859e0f120e0c1fb074906fe223839f037e0e7206ec39b00060dfc29980dd003a32420dfc1ef0609025611183b3012906ce22382088123136404841898cca198c13b8087810e0a820b7c46503d20bc2091c211184a088a075c5c90b9a0a0410a40b587661bb2048c3d707ba12dc042c1b90af901e603c891f016a02146f18091122502d648e80b50d3e247a05ac91d0b4e0bac07581230d8202d448785ff11cd02d605a891d01d6169c17581230d82239c30f83b5010a1a8448980c7153a29d469f8693100a3c3c48a4123923a0b8448a82cb122611fc02d890f098202d404288710c3e239c0918907026701ac4af4123923a0b8448a82cb122611fc02d890f0cea021454e840881d724742d3830911cd02d648e85a705d6246c05a891505c2239c06dc3091d5902d648d891d0b4e0bac042887111ce0c2415f85fb0d820c4c26082cb121e244c23f80b501b6112c48382ad00d62cca06dc91d0b4e0bac36082cb1226130404286ad079e2ee46d880e3120e34a42a5818e816b24742fd85a705d60c2436082cb122602143f687e50f1627ec0bf88cb081e326448440859152021447340918d422472042c091123a02142d685ff0bf6246c6a685e3061a008c31e890b016a080417586a112260ab434f891f0c3e1b0c61581d505362d4a05ac91b0c7a1a9c487845b14d613a434f891f0c3e1b0c6018a3c810b247434f891d061a0214048891f0046242c05a86a1122502d6186852d01b6246c13f8701121e0ab47af84cf122a11fc2b580b50929036e296800b1c36243c108804f0479024648e830d076a0214350891300f2247c048890f158a006c296891d00461b0c48587011236187c369884906ae2454059c47f098615ac1fd4091923a1a84489830d076a021403c891f0a5a002c48d802312161c0400186c11ebe3d147748915067e15ac31b88471cd9021648e84430d820bac2d340798d3e2472020c903026602440b78127010a01044628079031101ee17d868280f3271403d8e99138a087c10882fb036626740c28079024603aa03cc211113a261c223814507460d0417684a506be01e443c80db11c606fc05989ce837f0b242f386c30b5a006c37f881b10261e7c39e831715de12142438715029a0914205827483670bec0df81b3088e05141d141b381b606cc47141bf894a0e2416041b38bfa0bec74f82fb035a1a0c4e7407b8cae271410d821f04220bec1bb86cd0d4627940d981bf0bfa070447180c3035a073c6d489cf10aa1d9c546805700f62854023820480f712941c9847300f5070617d850f07360d9c29e41bf938a247409188e30a1e3a741cd8341094a0d7c02f85e110f1048e4ce84d5030a006c06181ad0a6a073c7a38da9139e1594424885510a612fc50487271002038c620812307c6164a0d9c6cd0d8616b400d82fb073a38bc288834105da129443c88e304da0b041648da90a6a273c0c28849146e293c4194189920604cc048816f024e021402089c504223a6404589e08167135c25e408b9c2e36ba020c21f0422231404589e5008227842ab8145016638fc07540b385f60e6c0f282e28083022c4f288c5018e0bec36180b3088e1344296804106820d9c17683d316c608944e7885b0a7a061441940418116279405984470a5a231410f82fb07a62fac4e78855109e28543b387db0082238c287839b01b70cdc48e40418a5a1344063848b05f605ac0e780db1956010434140b38116279446280c70916) (ReplayFast.packedGroup 6 0xd5c4de445192b61bdc4cf430f87c606ec18742b980b60b4a03cc2b900f10dae1b5807885df0bbc03c4223844601e2171c2e300f106560ca8078887f1a7403c44398d0201e2154c2a900f110de35e8078853b0a7403c41f183e201e221ac55d00f106860d0807883a3074403c433d867a01e2216c5a900f110a621480788327064c03c4425886a01e2210c45f00f10ade15b807886d30da403c405380a601e2207c71300f1102e6b28078835306a403c4197832e01e2204c5c500f10b96172807887ff302403c425184a201e21fdce5f00f10fde5cb807884b7096c03c43f58a0e01e21f8cd2f00f10fbe420807887cf249c03c43e3897201e21e2cc3700f10eb646a8078870b129c03c434f976201e219bcaf900f10cc6571807880bf017c03c405d80ba01e2126c24d00f1098e131807884bf097c03c42a7854e01e2129c25300f101860308078849f093c03c42b1856201e2134c26900f109ae135807880c7018c03c432b8c6201e2133c26700f109be1378078856b189c03c42878c5e01e2117c62d00f102f615a807880cb0cc403c40278682009c0a0401593c20bcc1bb83c500ca230c00a80bd11c101961178337078a045c032832b018e0a1c1a7817f168627344cd85ff0d710d3e03283370fb6213c6d44337866e21e41e2811700ca0cac14383131336134c06383b90d3e278c29d849d0fb6213c1d68078866f0f1408b806506560a1c189899b09a6031c4c18899077208bc070c6c90a7612743ed884f01c1019614388e100ca0ddc03c8a7f066e0702060c34f00f10196117806510f2349c1e24065878a13440638377050e103c37a852d18fe0e1449b40158686230c1bb8065002a1bd41f1406585d60f8a00ac3c500ca230c001893702d60ddc0608879050e103c1bb807914fe0b9421f80150282034c08086bf0b2d030629686c3058e230c00d898311320d541c08849109e1e6452787db062e067c21180c1168229fc706899a818303041b743e386ee29fc08f43dd888600042bb842f08f50f1635082f480cb001414383c51ad20f74461811f03e6033415880650a650f76143822f06ee378c53f81c0878b0ddc14386f505d60f4c4e681431bc6230a0a1c1f3019a13a407f81428657230c4f0802312d20bac2688dfd0de902f64b489e1065624dc05e837b0de902f605e89e106160f1434689cd168a13a44cd86c10bfe24021e2c7db109e36a411740e181c216cc544432b865625a205ec0bd0657000c48040bd93c20bac18584430d82178c10080c9078a2404562899b07720cac4e683c9017a13141e787dd0aca1eec359800086570bac18584430d82353410082dd097a040c29983a5074601e419583751bc20a4c6298014878b0ed448043ad850e0ac46d4869c81c31f6c42787d700361b241648a8901c228b2125c24b00f10376297856b01b9086e10d8598875708dc11c804f05890996132807887331b2c3e243939302045403685ae871f1204619874b0c0502be0a380af02910ce629c83a284eb09d41ea42b98c620ce415c8493186d0e26252839c870f0b3451643838a9e15da1bfc46f072e168a13cc66904f2198a1b5c2b906560e821a5c2c10a2a000217ac03f13850bce01180a685e3372400042ef86820d541ce832b10f10b0623785a0857b105456d42618a8613b456d4223865607ec2a2815f031a017c2d741e193ea213c3c08799140a0b1c3618355155a27cc57085310c990466009800900220ec206bc4e507ae0eac1ee80d706a1041e4cf810713c6116c25083d9069615ac264830901121a3c49d847f0bd60ee46f4851d0a5e239408c89fb141e0f2405b822304c207cc43d81e084c3031c4634223866e1be20f0c1f30992244409f8037008a0fcc41c87b5149e391c43c8141065a34da08cc52f11ca13243f287b715ea16341f980e303e63dac6464107933e041c2b584a107b20c24044868f0e020afc06d83ed0d420cfc4e385010c6e14e41d283a30682046442d86f30d9e098403c4119877211fc184808912760b1c26484a10d1e22844fd8b45092a08ec03488e50a560eb42078e830e79041e1da85fb1ad6278a073c48b0ad6039c4cf8309011224ec2508117107e14043f480db0d821f1c4f18b590769039e250830901121a3c49d85ff158a1b0446384c109e203b44e3856b15ea1fb4393879703c22b841fb88e48043128419a83770e020bac37a8d6b133e17fc35089c701ce13f40278021080e10b423e40e7811224ec463836b1a2203ba044c0e70006231c04488e5013e3af2073c089083e239400188c706ee030c07386f5045e1b0415f86a1138e16b4083856b00b6152c4cf86870bce328a083c003118e022420f86ad11ca030c1bb80e70dea08bc36084c10d42271c23f80bd133e0b0418984a5039e0bcc0718d5681cf02244728003118e030c20f80e70d42271c69f899f19820c4a073c2eb0996073c2b586a1138e14bc06eca530d19022600188c706ee228463f80ef01121ab406e851105d61bd426586cf0ad6324c42d88610d421f5440089c715ea115c23f80e713f60b24063873d191617c206ec16b0d6d0226044848d070e1192044c22318fe03bc00188c70942144404482eb07220e6415e82ab09960bbc08386a101ba271c28e847f023104462d68ca7192502262888003076a088c1788c65047e0bd41c984a50222)) (q (ReplayFast.packedGroup 6 0x123c1208bdf008a0ec20dfc6a10da2005c60282a3000624bc00d80231c3a1b0c01d8daf158221242b5845e81ab035404441b98686022206dc30901b500661a381cb0032158c2f6418f83b2158c095417f8a860e0a0b6c2e5011102d627380b482a714e4057413d89d6022209dc2a506fe1a42094c1fb01130224471411f83960a8433440df888e037c0df41158bda04a202ac71500a902d61d9804f016a149425440eb8786092c1f040e784020e12067c4470581022646480890612033a044c0cf002e238414088cf0112036e158843e81132c0400b88e10112235c00586a111b102262ff8b0101b61a8446c852d002e238430f801b0d86022436940db802e2c042ff88e10502233c35088d90a5a386c15881d700a608445d48070819f008c46840938bae0e12044c84906ae02cc46d405b8aa215e42a78504807f111c26b85410a9e15dc0a284b7030a0fb200bc657002e0bca012c1530eb217da00bc03f01120c2474280890612005c4538de30cae172c06d80e7092a0bb401285f900b611bc2d28617045e0ad414380cf01260cd44828c9f0d42153c17a82e30aa6031c0758878819f0094237805b0bf2125417685cb06fe0bc406740eb8a3a1a52012c49501120bfc07380db0b96195c35082f501d60b8447488f30772134c34f86bb120a1b0c07c88c903f60fc41a0801b1a7a3afc3c7885b01c630a401284bd042218dc0c2837c81f3031c29d849d1466161a077c35510f103ae06d8657092a1a8417a80c701120bfc00d80e711f603e4474813311e5033e32b8023014e0dfc06740e78112195c18482f28127172c00b809281b7195c00b8023014e022418488a68127016c04940cf8b96016c3484089802e195c01180a70e02033c073808905c2036c4534089819e005c32b8023014e02241ac88a681cf033c00b88a7002e033c45e80890cae008c053870101b60d6416582f508fe039c08a88a481cf195c01180a7019e022400b83590e02036c16582f5057e17ec361853b098203242e98b65058e185c07588aa819f022407380cf0d86195c01180a70d420bd4063852d16f1039e32b8023014e00fc06783b90cae008c053870101ce1b0417084d301120bb408a843f018e21e407783c902ea1f82077c88d12ee038446d40e78bf6033c26980890cae008c05383b9018e23bc43682ed022a10fc46480e110f1037e0a0820305d1033e04486570046029c06f82d309e20bd407384c108ca1b44380811f1a4e03bc6fe82af019d047e32b8023014e0b4c27882f501ce1194044801707a622f206fc08901be005c45a86570046029c6f1803e81bf195c01180a70e02037c17080db11e5037e06f81158cae008c05382ed0686070206fc995192a02243618881002e22d432b8023014e1c0446b86a105ea031c23f84c70a7605fc06f8b6500d604ec176861712521b04075c54b0d0d037e044817f0fae11fc2d68a2d0cae008c053870105da10e40ef408981be039c53b86570046029c380808901b63a12044c0df0cae008c053801705960b8417a80890d3e231c45089d1026624ea044c0df05c2195c01180a70d3e2744044890481cf195c01182b9014d037e32b8023014e00fc06f86570046029c380869f120a17ec15f80e713a211944cf80c701d60454765844b0d06047c407880d0f16286416a869b12bd047e32b8a750c2e280c10241158b0e1e2450c8e7d0d6d03ae06f86570046029c380869f120a17ec07389d1018e11944cf82bf09a219bc1ce81bd022a03ac1f6850f06be2b1c4724115818e13441af880e81d729d430b829c81bf005c71240558caa1b6c0f24017802e17ec18686570046029c380827f01b60afc1a682f51ebe110c02a80df067203ac34f810708cd03ae29c82bf0482063c024847908260a4421840df802e1c0406d8443057e09fc2fd830d01be0e8c09e8ae70651037e00b870101b6110c15f827f0bf60c3414b832880ab14b436186d107a61b5c4ca884f0fb62d14067801d8686047a00bc65708da195c24280eb002e125434f801d10f2037c482830b0cae0bb41d281f300a9037e00e88790d3e125400b80eb0cae24141a1805586aa0aec1c0884f0fb623cc5a288c8803b124c24a40178cae0bcc22180eb05ae0c2c10086c1027606e437383a50d42005c23a8bed00021544157832f0a2a27dc2b0829117e9005e18584430d8206e43738201074a0c1409d818501d60b5c03b829f051e05b408a84b70a9e0c2c0b686a1002e05241a180df003a09a200bc055002e09a613482b5050e327a0b6c00500aa02ba075c0eb0b96110c23e84950616036c36081b90dce116407584430b9611f424a830b0402036c36081b90dce0c1423a80010aa214542bf816d11d1116625288e8860b01b40db829e83730804182867903720002075c65705e603ac09d8701061600fc36084e908b2000c7b8870101d600fc185813b0d8213a422c800311f5116676b8eca81d7045c32b84950e0209fc24b8459125223a42d685e701b6130427a84e905ea24c41dc856b079e177c07587e8892f1c0400182c30d4205b47bb82851209125632b82f289270c2c0f844858e020bca01fc6a1007d11f632b846d84fe0bca233c9d109d22e6a099c4cd08fe04ca232c4e505a50ce618583388153030c054446380da14fa0c7c18f0745005600a8900817f120c05f849688bf) (ReplayFast.packedGroup 6 0x285a07bc24b028a0ada04cc315062e09240a8809881c3005c2238126803b005c245801d01c2176c0648089024e005c1a182ed0312240a070c7d70f02005c4ce83b901be279450b83c910f2273c07088c50046134c4b5849d044614ec04440e18a9e005c27184bb020a01fe4fe8938803b005c4ce83b901be279444e8987140a03e4462801d0a8a145404480c9024e01fc43c80e1098213144e784bb01c60414570893880ff005c0a181f0803b005c07c88c50fc6007443c812d040201fc044815f055e0cb42d7818b08ea04e42a8407f802e195c06480f70aca153c4e785df00fe04d207bc57908ea05041b5401d802e049c164801701f2231407b82d505da0324044801d120503de00b80f9118a037c4f286c90f3228141dc898713ea213c0208903127203dc15f89f5109e1e2450c820105921b24183818907460d0c1a08089062e181429d80c91512053424d861d071d03e63cc8a050772142c00d801701be279444e89870046134c4b5804112720b1c07c808903f6088c1f8887906821b241a9831706da0dba06fc0df0a860f140964197865e1a620a9c9bd01da24ba09bc4fb147d037e00b8127026e054c06f80888327192c0d1418984022f8a0a9c44109c20cec76f40df888204dc31286a3002e271406f8903057e06244ce84d30eda080418381a481bf04dc3518017138a03240a98879065e18942208ed9028a037c370851d0d46005c4e2898706ee010448189390b7e29bc0c480a5058e1db44ce83b9004e358424e4153826e18943518017138a054c3b68041050a0bb449c82671932090c3c087990601062615f820882a7005c1008441050a0bb41d28143860e240a09bc01715b613b41e2400d818e131c23f800d172104c60e88264825b005c093410b920603f600b80148183050419240b38042229a018c03100ed008600b802100290266206877a80431a7c010404584ee1992010c0450046006c06080210d86187c17c884910a2282452787cb013216b42f2863d0392324c6228ad70cca15bc1198461054102660608021008a002c227804501820084361800b0c3e0be442480fd0a5a1f8c527884f0fb6214c4008099016623ea04cc01b008a005c18683b501320c7c60286c081330ed418680030562040404c84fd0207013c2e881b50442054c25440998916265449486890ad63b6c04c40fd8182008430f80450d860be44248a4f0016006c00b84a109d203f4186810b076a1b0460285d9056224a40808241009208e4110821d0a7201dc3d08bdf0aca06ec56083e703ae21e207ec0c10042187c02286c305f22124527800b01fa13a4361801b084e23ca07ec00b089d0086011896d0616262c45080c1008a006c48280fd0bca18f408180210bfe267c267845b077218d430b86190c4204b401b83f30f6a1edc52789fb04b201a432f412d8562000c00d823704220a34707826710261adc4fd8b44820713f427481e48043008c4b6830b05620404360802113a209040278185097a0b74098812d020620e429b8219032d03f6011896d000624ec158830b076a040409b899f020e133c22d83b90bd6274427480fd006e01241f987b50f6e293c4fd8b450112050c0c9883910f216ac24740fd856204040da80fd047d04de18582b1076a040427e804f0ba206d407ec22102a620e2060c0c1120a011401180c112da0c2c17581f110f21b3c22186c10402262c450801b002e000c1588313076a24ec19b83a305de267c2d6863d07ba15940dd86f300ee218c42d82710f3e201c168830114ea181c5a840c1888609a407e82eb0d8207c443c81bf05d607c443c82c90c3e27cc42487990036293c0cf8cb110a21f2c42788090fb6110c3608201008a04dc04480c106860cdc0e0839f05120c3a09bc5e30c3e008c064853b02e2113c43682ac81fb09a4011887d1b5e212442887cb01fa248c4768a4f0c3e1b0c011841f0216179431e8c93188a15cc0c440fd804623b409b85ff009e36bc4248a050046383411e81d1042207b407e80e3036e06c470881a1127904de0118daf11da213c40487db1092281430f804512b604dc04480c90a7605c209bc443008a2024011895b14ea0ed400b81f504e60334069881f091e08742078f09026d09ce404895b14ea0b1c00d843707b225e41a8426980460c3418588ec84bb07d404441c38ad6130c31e868d01ba074c3eb87db0386293c3ff8d2d1606115c1ad865c840b01240578ea283cb267c6b589d0808b01144d341df8562069614283a4808b005c361804509fa13d42748ee90886264c4e18f991ada116c2b58d6b007617ac51e863711f20ed419f4045804601141394071834a021a022c6a1008a0bac18586c100e223e41da82cf01b621e2038c017141501163508045002e008c4e1896106161b04038887911f206fe16783b480e3008c2498960808b1b4400b8c050d42011443c82a300463874001892f0036222418580170d8600ec6d7884910a2282452787cb037e077c1da899308b617ac17b8663053618dc1be822103ae097403841df8616000c02785d9137a34b431b844d044214e4057814707260e5470641bf8c7a17942d68c930c7e15bc043404580461a8470e86d1002e301416780230d4238740df899308b61b4400b8c050546000c497830b0d860ed401d85eb1b6e2b04695829b0aca15ac31b89bd067e))) (q (q (ReplayFast.packedGroup 6 0x34c42242238e7e1ebc330827884370ee426787e104761c54330421580c220ba106c26f04ce017c030828d125908260af8ada840b0a0c24e420382de323c09d41f9913a273c49c806b138907ae1588186831b080c222818c832f052c0c5418d860e08120c3c12903720e820c1c4f70b8d05d630f89f311f205d442a408385fa020a0b1c46f02c608220c0c023008f011c4b5416785d60c241894163801a154a0a1c1b905fe020a08cc1f703ce014c03b411387ae08ac5e58558821f0ac417d839a814f056c0534013827a111406a8012812b0d0462a8094821b0cac148410982be05bc0c6814104c60c92082c15f020a07dc2d740078a860ac43728053028a0adc0cb8c39026211c4026800680d7031c035410580a6057c0b7808e80d701ac68b40e185da0944133826f049a06040c1817d00be018403b83a117c2106a051c289030d0276216859b00d9025e0f9813b027e02240828b2680c709f4031813a811f16bc0ad8076810710b40f381f707c60e2203cc1f700ed01b61ce839f054e0512028c9e10bd62672025c02113c9010e10a8538807b33c41cd40318446017c030814107fe20e40ae85ae803f04f426b8129003b058c09d4013812e007c09d400d846e038400b81270026000606f801713ca11bc22386170a3a195c11b85170a82028c4e285db05da07ac34a800d10f2273c21c81d709be000458d8455028a0e341888edd0079004e00b8541003a2712008c54115b5002602480ae800f098c04e4005850a08bc03c800507ae002437d80170d460e5c06f804b04361b8428b85af0021001600b8005028601e41cb833f0786001429c86fb002e0e9415f8902800b08bc03c839706a21a8c004833f0026001c1e186fb002e037c025821b0dc2145c28a80050b5e12fc00840078786104437d839701be005c1148311001e001c1e5803100961b840288515080a100c2818673021e10aa018c66d0cd60e9465d840280270f1400b86fb00f20e5c19f83c300121a8c06f81050a2e1b7c28a8b1b00960044086842a800b0afc00280130b6201da009c06d08c60c1c0894005857e10445e784e7021e001408483cb006100464e289cf06f221e2004c079072e1bec0098009000a010c248801108d218ac777804b0dc207e41e1843308060144161822906a1010e03c83970df6010c1ed8eef0232189417681668087004c0048079072e10541348010802701e437d83970086020c20a801308d2097a041c397041a0f6c1198eef0025010e03c8397067e01e437d80170782004c234862b03f2240a004c6a300f20e5c047808300861054004826980f211a41cb86fb04bf18ac176868680870e5c37d804308d200241e0862505da19fa021c39701be1bec00b828b001218ac1df81f90d0e19f402183db0586140c200408380f21bec00b8397082e0024234862b0cfa07e41e18083008208a2047c017105d01e603c8411002e1bec06f8903057e08bc0fc8479011e0a14137421b84fe04143704207860e07cc1d2407980f216fc00b890283f30edc5984079802e01e456d41d18a3a14bc0c3c27f0dc104c619385190af2023c0984135824e0104197821b01ee04d20b7c05f031904be2b280e30855029e0c6825f0649025e06a813d093d01c631e884910a2282452787cb0c7e324c0388c44810b293c3f1801b01da15ac2658085095a18dc6f340858fc62814076856b019609a43454047808e1a8404b4065810a12f2023c8ed040e011c4ad80a70d3e134c063896d0d86167a023caa7008e005c3688c05158a378c45740478036029c34f896d0c3e011c49186c300ca212457e406586062824527835702de0d043758c45025d011e16b869f12da029c4ab887d00ca011c49e83551b5e04de42488550f1601ca032c0a70d3e25b430f80c91e3627f2023c065008e0c8c193828f026e0fbc0318287030e063209bc281026e0dca023c06502b605740af81d1086a207c0238061081601dc0fc847101390a46031826e840f0084457403d89f200f20c3c1f9040d0066061801882d705ac2ad4089830e02220c6c18d0111062e0c5808883f307e4044428989c20222143c4ef01110a062a2808883cf079c044405f80be02220c0c1810111060e0c1808880c3018404440d381a6022206cc0d9011107de0fb808883e707cc044427f86760222066c0cd01110346068808880c7018c044427d8aaa02220afc15f011105f60be808882b7056c044417982f202220aec15d011109ce34b863882231a9c088422d845a049a134c2db05b1093e158833c81bb130c06e406b898e01aa11dc48104750926268834483ff0e440ff41b3857e06ca078c6b101e108f60eb8368846f005c7b242338c4a1702111c2850d6d086617a809683f709f45d641f5933a005c4cd41ed913a005c44c41eb918a005c46141c1930e005c4c141bf860e14e426e82270a6d01ce52787990592006c0398a1681470384538846f04020d2a015c4a107be013c0518a6f06e214cc0f58990805300a4015868b10e9017603681d100ba09ba032c065011106c605e83b70201069621784768347006c36482c91965062615f8447031100960ed8025062d0686132861104dd06461278326827706440444139953223c433d413583ae0c82000c4df0a9e0002025c473009504b6223813a820b152404440f98a8e0222046c2c7011a) (ReplayFast.packedGroup 6 0x9240198165008618ec10f4033839e1f843ed87270ffe00cc095844901ca1612021c6ab149e0964268852f018e31640b280bf16da191434b821f0e2a1bac306877906b6091a016c023008e001400a83b3008600b443c4043844a002446289c5113a261c0e689cf07ae1b3c1aa8418805b0ac4021400b938a002446284d113ca010444e89870016005431e802d0772116c31a80c700fe0db43c5821a80a3096430d402d93ca002c00a8023008e00244628225138a22744c382b1005a006606281cf0bca134400c402d918a13444f28285044a22744c380c7058e0434012802d10f10066297805118b2127464586450506206c50487270f2e20a400c40518bca16b43eb87e10fba1f6c50487270f961ffc31f8244804b18f42f285ad0d561b3c0f1802510b6217c295873d0f8e09ca021c285021a00b62048f630057041456d40258c7a17942d686ab0d9e078c42d885f13f61cf43e382048017008c02382850012231402089c5056208bc1e286fb03a207e400581850a122f3c137843b02d6038456d400b8046011c37d83c5045e0a1415881a7055211a4005816b04ce107411a400b8df60f14117828501c23d8a004c04300420024361801b0046011c119889d138a089429682c7005a00ac267800b077200540d883b707a62fac5df8d1d1e86273c424884f0f6e1ff442d84830f321f6c01a8b45168206e40f980b707ce0d045d386eb0aca18dc247882f01fe04fc32984bf006e05041e6887907d61174012402b805a089402382b10da208cc4ce802b0766195c0808581016a081c177826d139d00b611282c70a5a22744c386c3003616b4016802b099e0ee43e88a371a3a026a016c5ad0d86187c2f2807105f100ae4ce8047056208cc2ee8014801332bc13f802d0046011c158802b07be015c11983b900a203f411083b508b61a7c080822b020e27442748009019214bc5a28cc90fb600dc3ff80490b2620e40de80ae801313a415883b502021a7c00181b903e60e6c05983cd07d21ed4527805d10f210a40a08009107101760f183490c6e15942478bdf1071014601583b9005a0f7c02b8023008e08cc4c3822513ca001400a805108b601742978b450fba1f6c3dd87cb0ffe0fa42248d4b15ee164c2c583d50336088a02ec45b07be008c023800500a20a141dc82b103e60e6c1a0809710f201a436789cf09fe2b3402e8861006e36e204bc1f3085205041b080d300be093c0d2813a80d30ac414281f307360d0422d83df000a014444e89870772006c43c8097006e0fcc3da87b70f32293c4fd8c870692108c1cc8cb100d21b3c18c81650cbd025e0f982850092034c09f809701fe085202ec1f30292034c024c21d066100b613f802b07be06142f385ad0046011c02b801b04660ee402480fd08b618f431a8d870c42186401683a90d3e08ac0f284e905ba01742978b450fae1f6c50487ff0c7e112461a858a80bb18f422d86350c2e0ac40dc81f30736033443c814100be01741a78838819b16b41dc801b0bce18f422d8d87075200b431a86190c421b3c0f1885b13f60b4411d865e816713a416e8101107205b46f08cf90979012601583b90bce008c02382b107be015c119822513ca02cc00a82c508b60124064852f0cee3322024c285056207cc1cd8241006e01241f981410f6a21e45278e348167008c0238285056208bc37d83f703be07f414a8266805700ac021c021120500ae568827f0166008c02382b10502015c00d8233022e013c1d980210202174401581b5008608944f28211139e20bc16382850ad60e6c1a0810301c603cc09f80cd01ba1a3439d81d30fae1c3c5278d8a8207167417340b395a2008c02382b1050208cc02780b309fa299c4c3889d044a279423f856b03860b1c142811103e61b3c1cd8879048205041fe82788167008c02382b11c1a008c0238233020614bc06482b10502195c02b8987113a08941d582111c46204c40c881513f6200442e8b6d017e112416f8c4480af015c267827e80af09fc5688117098632bc02b83b3004200ac4e7405780462b4426080470466040c064852f0046011c11984c1020602cc14080030562195c70683ab13ca084414682851c46099c132881b1412185c02b876710522b5c2c481768207011c00182b1037207cc10383e7050e013c0a48147048206dc2ff80d303fe05b41ba40b3850208cc08b85e30bca02cc1588101020608844ce428788a22672140c233002a042c0fa82ed0bb909fe7cf89c684ab228417582810d821df40998c7c844317ac53b41558556088412a83bd053105362d6863d059a1b3c35587991412293c0aa831716ae1bcc240814d07a219c42ba412f87ae04bc124c4d1039e14bc062874d0fae1fec095849d1ca60922114c90304d223140f9822884fb09f413f40b38166240a015c77d004600ac02340cf888e04a409e86e88003033c00081b282ab1b3c1c3412f949e28141a4812f15c102b630a865f0eba0554056428185d6110c75a427f861223a20bcc1790649036606c882e84fb0bfc020427980be157a134c2331502229a122c12501ca17bc38a818f08c2091433040838372020a103c1b90562081a131c34117cd065e1a0838d032e0c5a12fc8f9000624ba128c04f076629b427989530a66010a119c30714f9087e29780c5017e087a115c021044908a606a84f281a7)) (q (ReplayFast.packedGroup 6 0x56c0a0807716b2055456d4011940a00a452787990036058443c817b05aa0234039822511560d0417580c3030d0036350804080030004085400b8372002a000c0fd0002049a005c25d0025000600a80bd005a03f4223800b088a0804183800303e20e8c0c18001038207b411281f5001a0064008802a801b111c103830703e221e41668001017a08041d183410006006c22281830d8616b42f38185001a273c0138805109200ac28e86d90c3a188c01886ff102601d439e4031859a084c04c864907c900ae222857703760dd41498c53078e127c6f08226804f0f3c2f385ad059a1b0c3cc8a09145a2bbc2e4848703f500360008447088a08040c18307017a0e8c0f88003007e08dc56d800d137606ec2948375052e065200cc2b5004d00362bb81bb03260dd2005c015088e02f401680fd044a010446282c7001611bc06782a50bfa06cc0b180c3001a08dc09686e90a9e06f44e7833501da101c01b8b8880170b1c46281ed0382111c05e86c303ea002c1db80190056273c2668033027a07ac0948341074a3bd43c789ef0f3600c443c8425028205bc07d82088063285c05b819680570edc22384d7005600fc11b8adb004f0f042104019876e075c00c803110f21e044e78355140a135c614802b042200fc15e400b858e23143558447017a1b0c24585ad030a00d44e7803d0016066406187810f1228143cc8a2d0e4a00e443c8027014a03dc0de832504ca052c0b9403986aa00e4570403d8b5a0b1c36181b903ae006406188790f0201641aa879904ae00e618b80e502a2056201ac5e70b5a0b1c35586c3099a03b41e784af006200cc0f583411dea055c3c988050f8e17243218074806702a41318230806306e40eb80ef0461002e26b800a805b005407e80df13c900ae22384f708d606ba00cc1990371002e6c9801e8013019425b400580120014361800b021623bc43688f9114e187c17c84d1018e006c424885510a2342c5728a4f0e4e1f2c2dc83bb0902120c07a818f0cbe26141cc82771911002e00280090046011c158800b01fa0064015892f006200b4246403180320c244c9811b0032264c30f86c30c7a00c44de8d9d1a5900c62ff83091d3e01ea015c00b01fa00240118047000a006445d897311120c2415886c3005617ac22d802d076a193c2908531006202e4745863b0cbd00c644489730c9e14c429084d50bd600cc25080310c8218ec301860b0f5a0f5401a86290c02071c074878c806b135401c81d9185a15b2018c4d508b617ac00d861f0d8628f43318583105220d452787270dd60494095835b03d100b622d8e8c80570b5c00580fd0012008c0238005003222ec18482b10d86264c2ff802b006200b40a989bd035a032c2b5808503720d041ae835b0e9a1fec1cd811d037a0452016c01b09ca00b2019c2d702a626f40d680cb010a06e41a0874d007900c600d86c30982132c4de802d81ae29242ec402b81fa222430f86c3004616b42f2802580e21d5a00cc01b0c3e1b0c18d82f909a2031c424885510a2342c5728a4f0e4e1f2c2dc83a7077612042418c7501ea063c6e28667008a1baa005c0050d8600244e28225118a14b435584d10032187c17c884910a6293c4008035138a231430f82f910a6200468a84d10a5a213c3ed80bb10a21f2c4248a05113a261c2ed800b0396199a00cc009118a08944e2889d130e00142ed8019000a27142968009118a134411282c7113a261c05086c30f0a176c3558d0b1dc2187431187d70fc206742d98cc30159006629684d10d561b0c2dd85b505f237644248855109e1e3c3a787fd10b607540ce87db01021c5438881d90be618a4033400b8b7216dc6854005995e002401180470562001407e830900160ed434f88a11316271c46384d10032267c11083b908b6009433b83f2804b031c02187b68033001407e80090046011c184800b0d3e231c4e3898b11420ed401281cd0032274443c83d709ca044c02980d7140a09240dc808f006207dc1fd8202804b0c2434f811b12750066367869f131622841da81cd06aa27441eb84188017001400d80fd0046011c18482b10012179431e869f1142262c4e388c709a2031c00581cf0a5e03741fc809f13a2267c00c84e5127634e403d8819009a048c11f400b918e031c268898b114218f42f2804706120ac40dc800b07be0ee422d863503ca188430c8025127600ac0168879038a3a1c08781f70a2500b6268801b00ae321c6588050805700e40ec805c804b116c31e86350c2e0f7c16b820c801706e4184800b1276009443c81c51d0e2af408781ab00f100964cf84d11316228431e85e50b5a006c36782c9004a216c42f80570e7a1f1c1dd85e504e5009636781b91a5a02544e8810f03ee01ea005c99f0bfe031c268898b11420c2415882d7058e08e474f8025051a148c43c40058046011c1588009130e22744e2822513ca2314268800b000a005401683b90bd60fe406380330a3a147c295805700d221e4142810d081200aa034c45b0d56321c0f183491b8a160c01c805d82562fbc1f94057818e216c021c9fb100e196c6e04033839a031c22d85eb077213443558b4119921f5c3f087dd0fb600e45028a4f033a1eec3e587ff023e0fa432c8274805b26741d98023008e001400a89c5001223142688225113a261c06381cd139e0f5c016852f025e) (q (ReplayFast.packedGroup 6 0xc040f183170c12009a003c1810562002c00081d703e210a42c0822704a22674003800f939e13244c4400783020fb40df4005830200144c3800b0d4225ca002c031000e010400086a10009001e0018f0300063b4c00080070006006c1bb8011003a03f400a81ed003e06e40b680190026079c0fb800f00ee050411b824b02be0c92009c2ed0372004c00b82b504a609ac02f817d018100762d685e5003a00a469a81c8803b179430f85ad0d860092008c0070006000400880fd002a07b4085801d003f21e41aa80a10a420784039807d1092015200ec2ed037210942148019005e005e009806301f22b6a008c0030d42187c000889d1206004443c8355014227cc290884903c201ca008c2b10002195c2c084290032046400381b90002004c1d08011045a273a008c89d0002147407c864f01222672007c1b903ce07dc1f1814100ee092c0bc826a800f00c400f80070372000404181f305fa0e14008802101aa1604176839b06ca12941b3805f0276022407c8169001e0682008c00705ae002c12f40078062000c00b80070006035401081f30372002c0008011004600ac36182c70452240c10383e70b020d040168879006614740c5801d029613747cc8317182a391a019c2c700021b0c35385ad155a28dc4248799149e0c5c643842301560dba016c0d5004207cc0dc8013028203e402f8237075a0222003c031005a001c00b81b90002020c0f982fd01aa024c010858105da0e6c1b284a500be04ec04480f9164e122412d40078016001c45d402d805a00c635186d1001609fa017c1e703ee01dc0a080ea805b006c00080050046005c1348011000200140f9802101aa08a448182070b0200b44e784dd07da14da016c0d5037207cc1f383410042267416380010d8612842b584c91dee0f64431885b10c21e7c50787d501e200b4108810301c603cc329814110f227cc6d286db0c8d00b61db8350805722740108864803f002c00f402392720084455401f9176005e35088c48023012c463400b8916000e00280018002000c4e289a70006000400589c50036008c02382eb0432005c444803b11f20ac40b380db132625242f582c913e6212442a88510f32293c3c587cb03b6067c043863d08960042005c0010006001e01089c48007001c0108002800f000c0118047000e039c49c82c703ae08041198903047a007c1f389e502821b0c3c2805f02da157c069854d0025001e43c889d130e000c0118047040208cc112890306aa007c4f280070372062477f813713e5001e064867b0a761e0434a87990c3a188c01640038046011c00181b90252001c01582eb0286002c01980310a3a005c36188e901fa2134453886d018e01ac36988fb109e1f6c404817111e600bc2d6843d00e100c6094823d037200c41c5814100be05bc18e8264806304a40188186806700040118047000606e4094802b05d6002c003887901fa05d445340318372029c1f1402b800e1b4400086a4802704ec0c5806102ba057c21a882e800f008c0238003000e089417581431d95001e0118047000604a40dc800705d63a14005c2b106120e92003c0010046011c16382d70efa000c09481b913ca037c159828901460adc0d4832b0682042461c887907c60dd436783a500de0a5c1498311000e002c4e7845308fe0482005c4df02fd001e23d805a8007008c023800303ae001c00980db001623a2009c225000f0dec003400b85d60bfc04e40078006008c023800b0026089401180470efa075c481889d13ca06a415882b30a8604d40038439071a05041b1899d026204cc18e820b139d002e01180470016004e06d8e848017008c02381d712062794158820f08120982001c879000614ec0648a170d2a1e0430f861d0c461e640d180fd005a0892001c6cf0046011c3be80c500360b2464c87810f121e1c5028799196628644ff80030056037c00a800b0a3a345c018813906022c7413d80130c421864016403185660a14112827d07ea007c474402d85921b3c1aa8139060209ec04c400b81be00540118047050a32643c389ff00360b24367878119661e64502820f005a185c1aa813906021d6c58e800b04f6085a015c0c5120a279418482eb013e059c360899f079231f2001c023008e32643c0879903de05141f18003050a00ac01886df04cd00c6011804705660a14121828f049a0c04036827d04c100ae01180470006037c00a828504e2083c30b802b005b1a7c112402b99321e1c4ff801b05921b3c3c08cb3140a0d543ad8b1d0027085c005c35514ea0532001c90513ca059c184809f133e095470f893a80033c04000800300160084093804f0042080418385c31e06089c02483310422022a005c18100060a940008167118a261c44e82251e06187c009813d0252002c43c89f306aa04da005c1d702da0064005401383ba0662005c13b093e062c030815d075d000e0098021024e000432b801300420804183800b0036007c77f8987113a08944f282c71b5e21243cc8a4f000621e41aa830119620ccc1cc8027829e2d42001c201060e007c01089e50d86000c0eb83e706820d840a08c45031a10a40df401f8566077a009c0231e06004c023401981a20362009c00d056200046d7884910aa28243c5801101b6075c11288c5133a27f40cc80b7027a04a409d8063003e062c02f89cf02be) (ReplayFast.packedGroup 3 0x1600044b986a1130d0006001800d00063b4c35086a312062274163800700360604002800113ca1b0c6d4884910aa214c3cc8a4f0f1620040cc8269118a00440c28013133a001400089e50a6a1b0c0c082b103ae003c0c081d70002137402984b7001206fc28c8190802300144f280011b5221543c58199118a06041348849149e1e64163801b0d86001c481889d0022004e43c835503b60c040f183170c86009a008c04f03020ac400081d7016216042fe8240800f3b4c00d8f03058e060400280010da21b0c29a8da9109221544298799149e1e2c400819904d200ac35088c51206001c43c835503b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h18 h26 h28 h30 h50 h60 h63 h64 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R u18 Z864 18)
  have u17 := (R u50 (R u26 (R u18 Z873 18) 26) 50)
  have u20 := (R u50 (R u26 (R u18 Z879 18) 26) 50)
  have u22 := (R u50 (R u26 (R u18 Z882 18) 26) 50)
  have u2 := (R u50 (R u26 (R u18 Z884 18) 26) 50)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),Z3762,(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,Z803,Z1865,(R Z2694 u114 114)⟩,⟨⟨(R u7 Z341 7),Z3915,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1148 7),(R u57 Z2070 57),Z2908⟩,⟨⟨Z525,(R Z3995 u20 20),Z525,Z525⟩,Z1428,Z2271,Z3308⟩,⟨⟨Z693,Z4094,Z693,Z693⟩,(R (R Z1630 u30 30) u64 64),Z2435,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,Z950,(R u37 Z1906 37),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z389 1),Z3935,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1203 u20 20) u22 22),Z2170,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R Z567 u28 28),Z4034,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1495 u89 89) u125 125),Z2332,Z3331⟩,⟨⟨(R u7 Z722 7),Z4114,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1656,Z2482,Z3613⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,(R Z1022 u82 82),(R u37 (R u7 Z1962 7) 37),(R u63 Z2815 63)⟩,⟨⟨(R u26 Z450 26),Z3955,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1227,Z2223,(R Z3103 u123 123)⟩,⟨⟨Z594,Z4052,Z594,Z594⟩,Z1553,Z2356,Z3401⟩,⟨⟨Z761,Z4135,Z761,Z761⟩,Z1753,Z2601,Z3663⟩⟩,⟨⟨⟨Z290,Z3885,Z290,Z290⟩,Z1111,Z2031,Z2875⟩,⟨⟨(R Z492 u90 90),Z3976,(R Z492 u90 90),(R Z492 u90 90)⟩,(R Z1364 u28 28),Z2255,(R Z3208 u125 125)⟩,⟨⟨Z637,Z4070,Z637,Z637⟩,Z1581,Z2380,Z3452⟩,⟨⟨Z780,(R Z4162 u60 60),Z780,Z780⟩,Z1819,(R (R Z2646 u113 113) u123 123),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,Z808,Z1870,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z361 71),Z3921,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1163 71),Z2086,(R u57 Z2919 57)⟩,⟨⟨Z532,(R Z4001 u22 22),Z532,Z532⟩,Z1438,Z2275,(R Z3314 u127 127)⟩,⟨⟨Z700,(R Z4098 u60 60),Z700,Z700⟩,Z1636,Z2453,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3826,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z964,(R u37 Z1913 37),Z2788⟩,⟨⟨(R u1 Z401 1),(R Z3941 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1212,Z2188,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4038,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1499 u89 89) u125 125),Z2339,Z3351⟩,⟨⟨(R u71 Z733 71),Z4118,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2486,Z3619⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,(R (R (R Z1046 u5 5) u17 17) u22 22),(R u101 (R u71 Z1988 71) 101),Z2833⟩,⟨⟨(R u26 Z459 26),(R Z3960 u20 20),(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 (R u26 Z1242 26) 57),Z2228,(R u57 Z3112 57)⟩,⟨⟨Z598,Z4056,Z598,Z598⟩,Z1558,Z2365,Z3427⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,(R Z1762 u114 114),Z2615,Z3670⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3897,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1125 u82 82),Z2049,(R Z2885 u64 64)⟩,⟨⟨Z499,(R Z3982 u20 20),Z499,Z499⟩,Z1373,Z2259,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4075,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,(R u63 Z2385 63),Z3467⟩,⟨Z788,Z1839,Z2653,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,Z917,(R u101 Z1891 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3925,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2128,(R u57 Z2923 57)⟩,⟨⟨Z541,(R Z4007 u22 22),Z541,Z541⟩,(R Z1444 u90 90),(R u37 Z2285 37),Z3319⟩,⟨⟨Z704,Z4104,Z704,Z704⟩,Z1641,(R Z2460 u64 64),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u101 Z1934 101),Z2799⟩,⟨⟨(R u65 Z418 65),Z3946,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1219,Z2195,(R u57 Z3015 57)⟩,⟨⟨Z577,Z4042,Z577,Z577⟩,Z1534,Z2343,Z3359⟩,⟨⟨(R u71 Z742 71),Z4124,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2499 57),Z3647⟩⟩,⟨⟨⟨Z188,Z3877,Z188,Z188⟩,Z1056,Z2011,(R Z2856 u127 127)⟩,⟨⟨Z473,Z3965,Z473,Z473⟩,(R u57 Z1254 57),Z2236,Z3158⟩,⟨⟨Z609,Z4061,Z609,Z609⟩,(R u63 Z1563 63),Z2370,Z3434⟩,⟨⟨Z772,Z4145,Z772,Z772⟩,Z1787,Z2620,Z3691⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3901 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1129,Z2055,Z2894⟩,⟨⟨Z509,(R Z3986 u20 20),Z509,Z509⟩,(R (R Z1389 u89 89) u123 123),Z2263,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z665,Z4082,Z665,Z665⟩,(R Z1603 u127 127),(R u63 Z2394 63),Z3503⟩,⟨Z795,Z1843,Z2680,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3791,(R u65 Z63 65),(R u65 Z63 65)⟩,Z944,(R u101 Z1898 101),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z369 71),Z3931,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1177,(R Z2141 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z547,(R Z4012 u22 22),Z547,Z547⟩,Z1473,(R u101 Z2317 101),Z3324⟩,⟨⟨(R u7 Z713 7),Z4109,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1652,Z2469,Z3589⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,(R Z1018 u82 82),(R u101 Z1939 101),Z2807⟩,⟨⟨(R u26 Z443 26),Z3950,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1223,(R Z2218 u105 105),(R u122 Z3092 122)⟩,⟨⟨Z588,(R Z4047 u60 60),Z588,Z588⟩,Z1541,Z2347,Z3385⟩,⟨⟨(R u71 Z749 71),Z4128,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u50 Z1726 50),(R u50 (R u18 Z2557 18) 50),Z3654⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u22 22),Z3881,(R (R (R Z270 u2 2) u5 5) u22 22),(R (R (R Z270 u2 2) u5 5) u22 22)⟩,(R Z1072 u69 69),Z2026,Z2862⟩,⟨⟨Z484,Z3971,Z484,Z484⟩,Z1358,Z2251,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z626,Z4066,Z626,Z626⟩,(R u63 Z1569 63),Z2376,Z3443⟩,⟨⟨Z776,Z4151,Z776,Z776⟩,Z1813,(R (R Z2642 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨Z334,Z3907,Z334,Z334⟩,(R u7 Z1139 7),Z2059,Z2904⟩,⟨⟨Z519,(R Z3990 u20 20),Z519,Z519⟩,(R (R Z1393 u89 89) u123 123),Z2267,Z3304⟩,⟨⟨Z680,Z4088,Z680,Z680⟩,Z1614,Z2412,Z3521⟩,⟨Z799,Z1853,Z2690,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1867,Z2700⟩,⟨⟨(R u7 Z342 7),Z3916,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2909⟩,⟨⟨Z526,(R (R Z3996 u20 20) u60 60),Z526,Z526⟩,Z1429,Z2272,Z3309⟩,⟨⟨Z696,Z4095,Z696,Z696⟩,(R (R Z1631 u28 28) u64 64),Z2439,Z3564⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,(R Z87 u82 82),(R Z87 u82 82)⟩,Z952,(R u37 Z1907 37),(R u50 Z2770 50)⟩,⟨⟨(R u1 Z392 1),Z3936,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1205 u20 20) u22 22),Z2175,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z568,Z4035,Z568,Z568⟩,(R (R Z1496 u89 89) u125 125),Z2333,Z3333⟩,⟨⟨(R u7 Z723 7),Z4115,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1657,Z2483,Z3614⟩⟩,⟨⟨⟨Z180,Z3861,Z180,Z180⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R u63 Z2817 63)⟩,⟨⟨(R u26 Z452 26),Z3956,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1228,Z2224,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z595,Z4053,Z595,Z595⟩,Z1555,Z2358,Z3412⟩,⟨⟨Z762,Z4136,Z762,Z762⟩,Z1756,Z2606,Z3665⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,Z1112,Z2033,(R Z2880 u64 64)⟩,⟨⟨Z493,(R Z3977 u60 60),Z493,Z493⟩,(R Z1365 u28 28),Z2256,(R u63 Z3225 63)⟩,⟨⟨Z641,Z4071,Z641,Z641⟩,Z1582,Z2381,Z3454⟩,⟨⟨Z782,Z4163,Z782,Z782⟩,Z1825,Z2647,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,(R u37 Z1876 37),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z362 71),Z3922,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1165 71),Z2117,(R u57 Z2920 57)⟩,⟨⟨Z535,(R Z4002 u22 22),Z535,Z535⟩,Z1439,Z2276,(R Z3315 u127 127)⟩,⟨⟨Z701,Z4099,Z701,Z701⟩,Z1637,(R Z2456 u64 64),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3827,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z966,Z1931,Z2793⟩,⟨⟨(R u1 Z405 1),Z3943,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1213,Z2191,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z572 u28 28),Z4039,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1528,Z2340,Z3352⟩,⟨⟨(R u71 Z736 71),Z4119,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2487,Z3620⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,Z1051,(R u101 (R u71 Z1997 71) 101),Z2836⟩,⟨⟨(R Z462 u2 2),(R Z3961 u22 22),(R Z462 u2 2),(R Z462 u2 2)⟩,(R u57 (R u26 Z1245 26) 57),Z2230,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,Z1559,Z2366,Z3430⟩,⟨⟨Z769,Z4142,Z769,Z769⟩,(R Z1763 u114 114),Z2616,Z3677⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3898,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,Z2051,Z2888⟩,⟨⟨Z500,(R Z3983 u20 20),Z500,Z500⟩,Z1375,Z2260,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨Z652,(R Z4076 u60 60),Z652,Z652⟩,Z1591,(R u63 Z2388 63),Z3469⟩,⟨Z790,Z1840,(R u50 Z2659 50),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,Z935,(R u101 Z1892 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z366 71),Z3926,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),Z2130,(R u57 Z2924 57)⟩,⟨⟨Z544,(R Z4008 u22 22),Z544,Z544⟩,Z1447,(R u37 Z2291 37),Z3321⟩,⟨⟨Z705,Z4105,Z705,Z705⟩,Z1642,(R Z2461 u64 64),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3831,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,(R u101 Z1936 101),(R Z2800 u114 114)⟩,⟨⟨(R u65 Z424 65),Z3947,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,Z2205,(R u122 Z3089 122)⟩,⟨⟨Z579,Z4043,Z579,Z579⟩,Z1535,Z2344,Z3373⟩,⟨⟨(R u71 Z745 71),Z4125,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1712,(R u50 (R u18 Z2548 18) 50),Z3651⟩⟩,⟨⟨⟨Z189,Z3878,Z189,Z189⟩,Z1058,Z2022,(R Z2857 u127 127)⟩,⟨⟨Z477,Z3966,Z477,Z477⟩,(R u26 (R u18 Z1296 18) 26),Z2238,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4062 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1565,Z2371,Z3436⟩,⟨⟨Z773,Z4148,Z773,Z773⟩,Z1788,Z2630,Z3696⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z3902 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),Z2056,Z2895⟩,⟨⟨Z512,(R Z3987 u20 20),Z512,Z512⟩,(R (R Z1390 u89 89) u123 123),Z2264,(R u63 Z3237 63)⟩,⟨⟨(R Z673 u30 30),Z4085,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1604 u127 127),(R u63 Z2401 63),Z3505⟩,⟨Z796,Z1844,Z2681,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R u101 Z1899 101),Z2755⟩,⟨⟨(R u71 Z370 71),Z3932,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,(R Z2142 u58 58),(R u57 Z2928 57)⟩,⟨⟨Z548,(R Z4013 u22 22),Z548,Z548⟩,Z1481,(R (R Z2325 u105 105) u125 125),Z3325⟩,⟨⟨(R u7 Z714 7),Z4110,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1653,Z2475,Z3591⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z3837,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R Z1019 u82 82),(R u101 Z1940 101),(R u63 Z2808 63)⟩,⟨⟨Z444,Z3951,Z444,Z444⟩,Z1224,(R (R Z2219 u105 105) u123 123),(R u122 Z3093 122)⟩,⟨⟨Z589,Z4048,Z589,Z589⟩,Z1542,Z2348,Z3386⟩,⟨⟨(R u71 Z751 71),Z4129,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u50 Z1729 50),(R u50 (R u18 Z2560 18) 50),Z3656⟩⟩,⟨⟨⟨Z284,Z3882,Z284,Z284⟩,(R Z1075 u69 69),Z2028,Z2863⟩,⟨⟨(R Z489 u90 90),Z3972,(R Z489 u90 90),(R Z489 u90 90)⟩,Z1359,Z2252,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z628,Z4067,Z628,Z628⟩,(R u63 Z1571 63),Z2377,Z3445⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,Z1814,(R Z2643 u113 113),Z3710⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3908,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1141 7),Z2060,Z2905⟩,⟨⟨Z520,(R Z3991 u20 20),Z520,Z520⟩,Z1425,Z2268,Z3305⟩,⟨⟨Z685,Z4089,Z685,Z685⟩,(R (R Z1627 u28 28) u30 30),Z2415,Z3524⟩,⟨Z800,Z1854,Z2691,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z805,Z1868,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),Z3918,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1158 71),(R u57 Z2076 57),Z2910⟩,⟨⟨Z529,(R Z3997 u20 20),Z529,Z529⟩,Z1430,Z2273,Z3310⟩,⟨⟨Z697,Z4096,Z697,Z697⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2440,Z3566⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,Z958,(R u37 Z1910 37),Z2781⟩,⟨⟨(R u1 Z396 1),Z3939,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1209,Z2177,(R u122 (R (R Z2998 u90 90) u114 114) 122)⟩,⟨⟨(R Z569 u28 28),Z4036,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1497 u125 125),Z2335,Z3337⟩,⟨⟨(R u7 Z725 7),Z4116,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1658,Z2484,Z3615⟩⟩,⟨⟨⟨Z181,Z3866,Z181,Z181⟩,Z1038,(R u37 (R u7 Z1973 7) 37),(R u63 Z2824 63)⟩,⟨⟨Z453,(R Z3957 u60 60),Z453,Z453⟩,Z1232,Z2225,(R u57 Z3110 57)⟩,⟨⟨Z596,Z4054,Z596,Z596⟩,Z1556,Z2359,Z3424⟩,⟨⟨Z764,(R Z4137 u60 60),Z764,Z764⟩,(R Z1759 u114 114),Z2607,Z3666⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3895,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1123 u82 82),Z2034,(R Z2881 u64 64)⟩,⟨⟨Z496,Z3978,Z496,Z496⟩,(R Z1366 u28 28),Z2257,(R u63 Z3230 63)⟩,⟨⟨Z644,Z4072,Z644,Z644⟩,Z1584,Z2382,Z3456⟩,⟨⟨Z785,(R Z4165 u60 60),Z785,Z785⟩,Z1830,(R u50 Z2648 50),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z849 65),(R u37 (R Z1888 u5 5) 37),Z2722⟩,⟨⟨(R u71 Z363 71),Z3923,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1167 71),Z2124,(R u57 Z2921 57)⟩,⟨⟨Z538,(R Z4004 u22 22),Z538,Z538⟩,Z1440,(R u37 Z2278 37),Z3317⟩,⟨⟨Z702,Z4100,Z702,Z702⟩,Z1638,(R Z2458 u64 64),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3828,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u101 Z1932 101),Z2794⟩,⟨⟨Z410,Z3944,Z410,Z410⟩,Z1215,Z2193,(R u57 Z3013 57)⟩,⟨⟨Z574,Z4040,Z574,Z574⟩,Z1529,Z2341,Z3353⟩,⟨⟨(R u71 Z739 71),Z4122,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),(R u57 (R u50 Z2490 50) 57),Z3644⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,Z1053,(R u101 (R u71 Z1999 71) 101),Z2839⟩,⟨⟨Z467,Z3963,Z467,Z467⟩,(R u57 Z1248 57),Z2232,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z602,Z4058,Z602,Z602⟩,(R u63 Z1560 63),Z2368,Z3432⟩,⟨⟨Z770,Z4143,Z770,Z770⟩,Z1765,Z2618,Z3689⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3899 u20 20),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1127 u82 82),Z2053,Z2889⟩,⟨⟨Z503,(R Z3984 u20 20),Z503,Z503⟩,Z1384,Z2261,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z654,Z4077,Z654,Z654⟩,(R Z1601 u127 127),Z2389,Z3500⟩,⟨Z791,Z1841,Z2678,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z938 u17 17) u20 20),(R u101 Z1895 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z367 71),Z3929,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R u57 Z2925 57)⟩,⟨⟨Z545,(R Z4009 u22 22),Z545,Z545⟩,(R Z1469 u30 30),(R u101 Z2304 101),Z3322⟩,⟨⟨(R u7 Z707 7),Z4106,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1647,Z2462,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3832,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1013,(R u101 Z1937 101),(R Z2804 u114 114)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3948,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1221,Z2214,(R u122 Z3090 122)⟩,⟨⟨Z581,Z4045,Z581,Z581⟩,Z1536,Z2345,Z3382⟩,⟨⟨(R u71 Z746 71),(R Z4126 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1723,(R u50 (R u18 Z2551 18) 50),Z3652⟩⟩,⟨⟨⟨Z190,Z3879,Z190,Z190⟩,Z1064,Z2023,(R Z2858 u127 127)⟩,⟨⟨Z479,Z3967,Z479,Z479⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2241,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z623 u5 5),Z4063,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u63 Z1566 63),Z2373,Z3437⟩,⟨⟨Z774,Z4149,Z774,Z774⟩,Z1791,Z2639,Z3706⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3905,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),Z2057,Z2896⟩,⟨⟨Z514,(R Z3988 u20 20),Z514,Z514⟩,(R (R Z1391 u89 89) u123 123),Z2265,Z3301⟩,⟨⟨(R Z675 u30 30),Z4086,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1605 u127 127),Z2404,Z3506⟩,⟨Z797,Z1848,Z2682,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3801,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R u101 Z1901 101),(R u50 Z2758 50)⟩,⟨⟨Z386,(R Z3933 u60 60),Z386,Z386⟩,Z1191,(R Z2143 u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z551,(R (R Z4014 u22 22) u60 60),Z551,Z551⟩,Z1487,Z2329,Z3327⟩,⟨⟨(R u7 Z716 7),(R Z4111 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1654,Z2479,Z3593⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3840,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R Z1020 u82 82),Z1957,(R u63 Z2811 63)⟩,⟨⟨(R u26 Z446 26),Z3952,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1225,(R (R Z2220 u105 105) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z590,Z4050,Z590,Z590⟩,Z1546,Z2351,Z3388⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,Z1749,(R (R u50 Z2562 50) u58 58),Z3658⟩⟩,⟨⟨⟨Z285,Z3883,Z285,Z285⟩,Z1104,Z2029,Z2866⟩,⟨⟨(R Z490 u90 90),Z3973,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1362 u28 28),Z2253,(R u122 Z3195 122)⟩,⟨⟨Z631,Z4068,Z631,Z631⟩,(R u63 Z1572 63),Z2378,Z3446⟩,⟨⟨Z778,(R Z4159 u60 60),Z778,Z778⟩,Z1817,(R (R Z2644 u113 113) u123 123),Z3712⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3909,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),Z2061,Z2906⟩,⟨⟨Z522,(R Z3992 u20 20),Z522,Z522⟩,Z1426,Z2269,Z3306⟩,⟨⟨Z687,Z4090,Z687,Z687⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2432 u127 127),Z3545⟩,⟨Z801,Z1861,Z2692,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z806,Z1869,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z344 7),Z3919,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1161 71),(R u57 Z2080 57),Z2911⟩,⟨⟨Z531,(R Z4000 u22 22),Z531,Z531⟩,Z1437,Z2274,(R Z3311 u127 127)⟩,⟨⟨Z699,(R Z4097 u60 60),Z699,Z699⟩,Z1634,Z2442,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z961,(R u37 Z1911 37),Z2783⟩,⟨⟨(R u1 Z398 1),(R Z3940 u20 20),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1210,Z2183,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z570 u28 28),Z4037,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1498 u89 89) u125 125),Z2336,Z3339⟩,⟨⟨Z728,Z4117,Z728,Z728⟩,(R u37 (R u1 Z1666 1) 37),Z2485,Z3616⟩⟩,⟨⟨⟨Z183,Z3868,Z183,Z183⟩,(R (R (R Z1044 u5 5) u17 17) u22 22),(R u37 (R u7 Z1974 7) 37),Z2829⟩,⟨⟨(R u26 Z456 26),Z3958,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 (R u26 Z1239 26) 57),Z2227,(R u57 Z3111 57)⟩,⟨⟨Z597,Z4055,Z597,Z597⟩,(R u63 Z1557 63),Z2362,Z3425⟩,⟨⟨Z765,Z4138,Z765,Z765⟩,(R Z1761 u114 114),Z2613,Z3668⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3896,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1124 u82 82),Z2035,(R Z2884 u64 64)⟩,⟨⟨Z497,(R (R Z3980 u20 20) u22 22),Z497,Z497⟩,Z1367,Z2258,(R u63 Z3231 63)⟩,⟨⟨(R Z647 u69 69),Z4074,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1585,Z2383,Z3458⟩,⟨Z787,Z1831,(R u50 Z2650 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1889 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z364 71),Z3924,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),Z2126,(R u57 Z2922 57)⟩,⟨⟨Z540,(R Z4005 u22 22),Z540,Z540⟩,(R Z1441 u90 90),(R u37 Z2281 37),Z3318⟩,⟨⟨Z703,Z4103,Z703,Z703⟩,Z1639,(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3829,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1002,(R u101 Z1933 101),Z2795⟩,⟨⟨(R u65 Z415 65),Z3945,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1217,Z2194,(R u57 Z3014 57)⟩,⟨⟨Z576,Z4041,Z576,Z576⟩,Z1530,Z2342,Z3357⟩,⟨⟨(R u71 Z740 71),Z4123,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 (R u65 Z1692 65) 101),(R u57 (R u50 Z2493 50) 57),Z3645⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z2845⟩,⟨⟨Z470,Z3964,Z470,Z470⟩,(R u57 Z1251 57),Z2234,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z605,Z4060,Z605,Z605⟩,(R u63 Z1562 63),Z2369,Z3433⟩,⟨⟨Z771,(R Z4144 u60 60),Z771,Z771⟩,Z1773,Z2619,Z3690⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3900 u20 20),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1128 u82 82),Z2054,Z2893⟩,⟨⟨Z506,(R Z3985 u20 20),Z506,Z506⟩,(R Z1388 u89 89),Z2262,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z656,Z4080,Z656,Z656⟩,(R Z1602 u127 127),(R u63 Z2392 63),Z3501⟩,⟨Z794,Z1842,Z2679,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z940 u17 17) u20 20),(R u101 Z1896 101),Z2753⟩,⟨⟨(R u71 Z368 71),Z3930,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),(R Z2140 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z546,(R Z4010 u22 22),Z546,Z546⟩,(R Z1470 u30 30),(R u101 Z2311 101),Z3323⟩,⟨⟨(R u7 Z710 7),Z4107,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1651,Z2463,Z3579⟩⟩,⟨⟨⟨Z141,Z3833,Z141,Z141⟩,(R Z1017 u82 82),(R u101 Z1938 101),Z2806⟩,⟨⟨Z440,Z3949,Z440,Z440⟩,Z1222,(R (R Z2217 u105 105) u123 123),(R u122 Z3091 122)⟩,⟨⟨Z586,Z4046,Z586,Z586⟩,Z1540,Z2346,Z3384⟩,⟨⟨(R u71 Z748 71),(R Z4127 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u50 Z1724 50),(R u50 (R u18 Z2554 18) 50),Z3653⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,Z1067,Z2025,Z2859⟩,⟨⟨Z481,Z3968,Z481,Z481⟩,Z1341,Z2250,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z625 u5 5),Z4065,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u63 Z1568 63),Z2375,Z3439⟩,⟨⟨Z775,(R Z4150 u60 60),Z775,Z775⟩,Z1799,(R (R Z2641 u113 113) u123 123),Z3707⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3906,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),Z2058,Z2897⟩,⟨⟨Z515,(R Z3989 u20 20),Z515,Z515⟩,(R Z1392 u123 123),Z2266,Z3303⟩,⟨⟨(R Z678 u30 30),Z4087,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1606,Z2409,Z3519⟩,⟨Z798,Z1852,Z2683,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3809,(R u65 Z68 65),(R u65 Z68 65)⟩,Z948,(R u101 (R Z1904 u69 69) 101),(R u50 Z2764 50)⟩,⟨⟨Z387,(R Z3934 u60 60),Z387,Z387⟩,Z1202,(R Z2165 u105 105),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z557,(R Z4015 u22 22),Z557,Z557⟩,(R Z1494 u89 89),Z2330,Z3328⟩,⟨⟨(R u7 Z720 7),Z4112,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1655,Z2481,Z3596⟩⟩,⟨⟨⟨Z178,Z3841,Z178,Z178⟩,Z1021,Z1958,Z2813⟩,⟨⟨Z447,Z3953,Z447,Z447⟩,Z1226,(R (R Z2222 u105 105) u123 123),Z3095⟩,⟨⟨Z593,Z4051,Z593,Z593⟩,(R Z1551 u90 90),Z2353,Z3390⟩,⟨⟨Z759,Z4133,Z759,Z759⟩,Z1751,Z2594,Z3661⟩⟩,⟨⟨⟨Z287,Z3884,Z287,Z287⟩,Z1105,Z2030,Z2869⟩,⟨⟨(R Z491 u90 90),Z3975,(R Z491 u90 90),(R Z491 u90 90)⟩,(R Z1363 u28 28),Z2254,(R u122 Z3201 122)⟩,⟨⟨Z635,Z4069,Z635,Z635⟩,Z1580,Z2379,Z3449⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1818,(R Z2645 u123 123),Z3713⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3910,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z2907⟩,⟨⟨Z523,(R Z3994 u20 20),Z523,Z523⟩,Z1427,Z2270,Z3307⟩,⟨⟨Z690,Z4093,Z690,Z690⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2434 u127 127),Z3550⟩,⟨Z802,Z1863,Z2693,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
