import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1753095) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 57727649128487) (lf 1712327) (lf 1080995317913600174)) (node (node (lf 927837191354318982) (lf 13087703092) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 14832803989) (lf 8255266875)) (node (node (lf 10330320810210796666888) (lf 15436791910) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1107986125593821334) (lf 9298167940976408625308) (lf 3522841)) (node (lf 123708011454617) (lf 1564735) (lf 136905372803303) (lf 3359067))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 58827026571307) (lf 1679437) (lf 141303419347121)) (node (node (lf 5570207763) (lf 123157516910646) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 1745049) (lf 141304224522429)) (node (node (lf 120407194820755) (lf 16913465468) (lf 120407194820755) (lf 120407194820755)) (lf 94905178124558541550665770) (lf 1859683) (lf 3391789)) (node (lf 29140078338083) (lf 105015911309487) (lf 109412288176133265261609002) (lf 3424615))) (node (node (node (lf 13745036271621) (lf 126454307012636) (lf 13745036271621) (lf 13745036271621)) (lf 59927477755949) (lf 778319) (lf 2056439)) (node (node (lf 29138736029701) (lf 126456722931776) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 14967070875) (lf 141303956250849)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 13134550210374361710628) (lf 3522875)) (node (lf 125905692598437) (lf 869299194305052832) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 16644374568) (lf 95117487743109) (lf 95117487743109)) (lf 4228243499) (lf 132506252353681) (lf 16712130775)) (node (node (lf 7822122132367603810436) (lf 16912449603) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094074917) (lf 123709890977949) (lf 3449251)) (node (lf 53328528793625) (lf 106115557187741) (lf 131407143526599) (lf 3195211)) (node (lf 100616656707747) (lf 55530505150469) (lf 139104127393965) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 15435874311) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 15637995657) (lf 62129856716849)) (node (node (lf 3288473609) (lf 123157382692916) (lf 3288473609) (lf 3288473609)) (lf 62125695672361) (lf 9076798001593970114710) (lf 16980598971)) (node (node (lf 10268876937) (lf 125359358771296) (lf 10268876937) (lf 10268876937)) (lf 3691421737) (lf 6376087583) (lf 3375389)) (node (lf 8265006124671490523280) (lf 4362592287) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 13221666949) (lf 123155503644696) (lf 13221666949) (lf 13221666949)) (lf 10994736874783114616866) (lf 5436448781) (lf 9445818463007429755056)) (node (node (lf 14161191059) (lf 16644489270) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 2039961) (lf 1139548160517701820)) (node (lf 1286173) (lf 138001528610971) (lf 7181492323) (lf 3178801)) (node (lf 55528894308389) (lf 860289795624386718) (lf 16846282987) (lf 3539307))) (node (node (node (lf 11342520453) (lf 94569274638376) (lf 11342520453) (lf 11342520453)) (lf 130304812884139) (lf 1827023) (lf 2056419)) (node (node (lf 99516071190675) (lf 1695939) (lf 99516071190675) (lf 99516071190675)) (lf 3959840803) (lf 68725987057755) (lf 1157563659344281824)) (node (lf 6375596059) (lf 35738221977629) (lf 130307766132901) (lf 3375425)) (node (lf 99517413499013) (lf 1153027620231053472) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 95118293049477) (lf 102266124582956) (lf 95118293049477) (lf 95118293049477)) (lf 11879702695) (lf 5704933395) (lf 16577650871)) (node (node (lf 1237015) (lf 1753295) (lf 1237015) (lf 1237015)) (lf 103366241173652) (lf 139103322218709) (lf 3178761)) (node (lf 53328528777233) (lf 139100906021045) (lf 9076843046387410583718) (lf 3178833)) (node (lf 127005875314855) (lf 13758931077) (lf 7584211051) (lf 11275395112)))) (node (node (node (node (lf 1597603) (lf 2031751) (lf 1597603) (lf 1597603)) (lf 128104447402121) (lf 12175328519692063703106) (lf 13577312605488510795824)) (node (node (lf 9731940489) (lf 16644472884) (lf 9731940489) (lf 9731940489)) (lf 62126769446953) (lf 1843415) (lf 2072701)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 3691323417) (lf 1843297) (lf 3522845)) (node (lf 11476967587) (lf 4228309039) (lf 16712016101) (lf 3375461))) (node (node (node (lf 188423) (lf 138548666662936) (lf 188423) (lf 188423)) (lf 129205167038635) (lf 15906480325) (lf 974899)) (node (node (lf 1220629) (lf 13893058618) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 6241869851) (lf 1720442135784570942)) (node (lf 121506840682651) (lf 9224227824150619963546) (lf 15369789603) (lf 3473717)) (node (lf 95119098552483) (lf 4362592289) (lf 68726792478821) (lf 3375473))) (node (node (node (lf 6198790635083801870468) (lf 105564391079976) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 130303739076749) (lf 53331750395921) (lf 1859763)) (node (node (lf 99516339658901) (lf 1753283) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 53332555767885) (lf 1157561459784024256)) (node (lf 12819112095) (lf 68723839311901) (lf 1062975421309026468) (lf 3522881)) (node (lf 8412490009117514285188) (lf 680003) (lf 139104396091621) (lf 3473789))) (node (node (node (lf 918828892453707908) (lf 123156845821996) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226795) (lf 14430134419) (lf 2056315)) (node (node (lf 118209782161559) (lf 2031823) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 139103053717709) (lf 3211535)) (node (lf 106113677910173) (lf 139101174472885) (lf 62129454243941) (lf 3342673)) (node (lf 127005875364007) (lf 125908377247941) (lf 7449960551) (lf 12214255623)))) (node (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957384) (lf 1794243) (lf 132507192107185)) (node (node (lf 11879587985) (lf 13087719478) (lf 11879587985) (lf 11879587985)) (lf 97318524526761) (lf 16711868569) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 131956831289446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362412057) (lf 1585320401323032608) (lf 3195179)) (node (lf 12013854883) (lf 106115691405487) (lf 136905372803241) (lf 3506533))) (node (node (node (lf 1237127) (lf 102265050841116) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 15906480269) (lf 811091)) (node (node (lf 46731190509587) (lf 13893107776) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497320592) (lf 14967087323) (lf 141304224751857)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 8634112179769926238370) (lf 3277113)) (node (lf 125905692565667) (lf 11806208975238779502624) (lf 62129722662989) (lf 3482023))) (node (node (node (lf 24740957888517) (lf 123156577386536) (lf 24740957888517) (lf 24740957888517)) (lf 8707709974640019669132) (lf 15101206733) (lf 974951)) (node (node (lf 117108525670533) (lf 16107044931) (lf 117108525670533) (lf 117108525670533)) (lf 12282388627) (lf 68725987057693) (lf 3252619)) (node (lf 14966579355) (lf 68723570745373) (lf 108203214782563847118798886) (lf 3227975)) (node (lf 56628003282983) (lf 1728707) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 1302663) (lf 138550008840236) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 1531274456545771588) (lf 8389615675)) (node (node (lf 118209782210711) (lf 16644735060) (lf 118209782210711) (lf 118209782210711)) (lf 135801968320663) (lf 9298167940976811344076) (lf 3227927)) (node (lf 106113677893785) (lf 103915996946589) (lf 132506789404901) (lf 3375445)) (node (lf 8486322024707295297670) (lf 1468216364241534982) (lf 132507192090855) (lf 1597575))))) (node (node (node (node (node (lf 1204357) (lf 1753223) (lf 1204357) (lf 1204357)) (lf 7046766601) (lf 15638077639) (lf 1080995317645164718)) (node (node (lf 1187857) (lf 13893009460) (lf 1187857) (lf 1187857)) (lf 62125695688749) (lf 990909030104334484) (lf 8255135803)) (node (node (lf 88520954929301) (lf 16107880560) (lf 88520954929301) (lf 88520954929301)) (lf 1107989974220062870) (lf 1826911) (lf 3195163)) (node (lf 123708011454609) (lf 4362592315) (lf 16175145191) (lf 3318163))) (node (node (node (lf 10000375941) (lf 13892780056) (lf 10000375941) (lf 10000375941)) (lf 32438613270563) (lf 5436448837) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 132504104607919) (lf 16711852185) (lf 139104127525053)) (node (lf 120409073868947) (lf 94905178124558541550665754) (lf 6913040483) (lf 3440941)) (node (lf 55528357404707) (lf 105015911309471) (lf 16040960235) (lf 3457383))) (node (node (node (lf 9740061023700435124228) (lf 131951865233436) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 90673421238059478307651620) (lf 909391) (lf 2023651)) (node (node (lf 46730922074117) (lf 131954281152576) (lf 46730922074117) (lf 46730922074117)) (lf 3557187619) (lf 9224371956933029675162) (lf 141303956250817)) (node (lf 4228128799) (lf 33539064438813) (lf 13134568224772871192612) (lf 3326269)) (node (lf 99517145063557) (lf 1153027620231151792) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 138549740404776) (lf 95118293082253) (lf 95118293082253)) (lf 7449468971) (lf 8855446076609906966672) (lf 16712130743)) (node (node (lf 7822230220957885309074) (lf 16913031292) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 11363464594523139899412) (lf 139103053766869) (lf 3514795)) (node (lf 53330676293663) (lf 139101174472891) (lf 9076870068535266394310) (lf 3244363)) (node (lf 127004935774371) (lf 55531042021381) (lf 8855504637150434525356) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 16107044871) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 1908945) (lf 62129722499121)) (node (node (lf 5435957257) (lf 125356405981236) (lf 5435957257) (lf 5435957257)) (lf 35737416605713) (lf 15101255893) (lf 16846250171)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 3691421721) (lf 123710025195679) (lf 3391773)) (node (lf 1335331) (lf 4228341815) (lf 15638257833) (lf 3490145))) (node (node (node (lf 13221798021) (lf 125354526933016) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318601250) (lf 5167947789) (lf 1007735)) (node (node (lf 10403111059) (lf 138550679928886) (lf 10403111059) (lf 10403111059)) (lf 132504104607917) (lf 1117015867253227672) (lf 1153060608667254972)) (node (lf 85837127663781805736280084) (lf 7010609527555859234970) (lf 6913024035) (lf 3309873)) (node (lf 55528088969221) (lf 1581121) (lf 9224444023324234498218) (lf 3211631))) (node (node (node (lf 10268844169) (lf 98967321215016) (lf 10268844169) (lf 10268844169)) (lf 97318390243469) (lf 1958095) (lf 2056403)) (node (node (lf 99516339626131) (lf 14227767363) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 68725718605909) (lf 1157563659344281792)) (node (lf 6375858207) (lf 68723839311925) (lf 1062977070778040516) (lf 3408193)) (node (lf 125906229502117) (lf 1153027620096835744) (lf 139104127639781) (lf 3391869))) (node (node (node (lf 112711552966797) (lf 13087637548) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 12470404363979179180050) (lf 17249018103)) (node (node (lf 10256632915856606773254) (lf 15302516836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 99517749035156) (lf 139103322218701) (lf 3178765)) (node (lf 53330676293661) (lf 103916399599773) (lf 9076870068535266164902) (lf 3211601)) (node (lf 100617059360931) (lf 15369674949) (lf 7584211047) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 16912449543) (lf 873787397950718084) (lf 873787397950718084)) (lf 792726454291169416) (lf 1679555) (lf 13577312604388730732592)) (node (node (lf 10805715085) (lf 138550545711156) (lf 10805715085) (lf 10805715085)) (lf 62125695639569) (lf 16711950551) (lf 1711436586065690716)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 4362510377) (lf 53332690051153) (lf 3359011)) (node (lf 12013838499) (lf 4228309023) (lf 136904835899561) (lf 3391845))) (node (node (node (lf 319495) (lf 92369446043676) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 13758931085) (lf 1007715)) (node (node (lf 15944596496403) (lf 14362820666) (lf 15944596496403) (lf 15944596496403)) (lf 132503030800529) (lf 6376087635) (lf 1720442135784439870)) (node (lf 121506572230805) (lf 9224218816401005428890) (lf 15772475619) (lf 3506485)) (node (lf 99517145063587) (lf 4362575921) (lf 59930565189677) (lf 3408241))) (node (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 6936768500368374268044) (lf 62128917192721) (lf 1728691)) (node (node (lf 117108525703317) (lf 15033983072) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 68725987057749) (lf 3187075)) (node (lf 14966595743) (lf 33538661785629) (lf 1062977070777794724) (lf 3547567)) (node (lf 8412526037914533249156) (lf 811075) (lf 132507057823917) (lf 3506557))) (node (node (node (lf 9961593105864873607174) (lf 125355869110316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 8043744303020015894674) (lf 1024123)) (node (node (lf 100615985488019) (lf 16913129596) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 121510330736797) (lf 3244303)) (node (lf 106113677910169) (lf 106115557073053) (lf 57731273498665) (lf 3227987)) (node (lf 6715398561535624495238) (lf 125908377182341) (lf 7449960495) (lf 12214919222)))) (node (node (node (node (lf 78582687194285503361908741) (lf 100065759117336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1044931881915941000) (lf 1925315) (lf 141303419363505)) (node (node (lf 14027071633) (lf 13893025846) (lf 14027071633) (lf 14027071633)) (lf 106114751783085) (lf 1843413) (lf 14020088513050138345532)) (node (node (lf 102815008792731) (lf 16644882534) (lf 102815008792731) (lf 102815008792731)) (lf 1405158271735988264) (lf 17248821469) (lf 3244331)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 16175145129) (lf 3539301))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 15944596496389) (lf 14362869824) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497287824) (lf 14832853203) (lf 141304224751809)) (node (lf 8117414157133615939732) (lf 68723839311931) (lf 1876069) (lf 3359035)) (node (lf 125906229436579) (lf 141300197744829) (lf 62129722662957) (lf 3506545))) (node (node (node (lf 42334217805837) (lf 125355600674856) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488437388) (lf 16174948557) (lf 974903)) (node (node (lf 117110136348821) (lf 16107724912) (lf 117110136348821) (lf 117110136348821)) (lf 12550824099) (lf 68725718556701) (lf 3260675)) (node (lf 12819095703) (lf 95507501207548606221221916) (lf 108203214755541699262988326) (lf 3260743)) (node (lf 56628540153895) (lf 1859779) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 1531274456545771540) (lf 1007723)) (node (node (lf 6715326495144419672198) (lf 138552693194836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 855784546461073558) (lf 8265136760400524181660) (lf 3408153)) (node (lf 106113677893777) (lf 139100905971885) (lf 136904835916005) (lf 3391829)) (node (lf 1384489) (lf 15503909063) (lf 132507192090799) (lf 1695879))))) (node (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 1908935) (lf 1076488969238724782)) (node (node (lf 3288473613) (lf 116560312827956) (lf 3288473613) (lf 3288473613)) (lf 62125695688745) (lf 14430036119) (lf 16980599019)) (node (node (lf 84122774184073) (lf 2031830) (lf 84122774184073) (lf 84122774184073)) (lf 9076653868811560468630) (lf 6510338139) (lf 3244315)) (node (lf 8264866511433774596240) (lf 4362592311) (lf 132506789404841) (lf 3375457))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (lf 58826892337187) (lf 6241787981) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 2040033) (lf 1153060609606910140)) (node (lf 981871590655615122) (lf 94905178124558541550600218) (lf 7181475939) (lf 3457325)) (node (lf 29140078370853) (lf 864796144299262110) (lf 15906726115) (lf 3359083))) (node (node (node (lf 92918464454789) (lf 16644276252) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307602444) (lf 1712335) (lf 2023635)) (node (node (lf 46732801155093) (lf 16644571200) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 1810525) (lf 141303956119745)) (node (lf 6375612447) (lf 68723570860077) (lf 13134568226422339960868) (lf 3309887)) (node (lf 125906229469349) (lf 1153027620231151776) (lf 59930162339885) (lf 3187075))) (node (node (node (lf 112710479126669) (lf 98967589650476) (lf 112710479126669) (lf 112710479126669)) (lf 7449600047) (lf 1728595) (lf 16577781975)) (node (node (lf 7822230218758660702340) (lf 14228774996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 103915996881045) (lf 121510733455517) (lf 3522821)) (node (lf 35736342732825) (lf 103916399665325) (lf 9076870068535266394278) (lf 3293515)) (node (lf 100617059377319) (lf 11953940561512599404548) (lf 9298240007368015970476) (lf 10200743943)))) (node (node (node (node (lf 1335443) (lf 16107233392) (lf 1335443) (lf 1335443)) (lf 97318121824393) (lf 1712265) (lf 13577312605488510992464)) (node (node (lf 5436088337) (lf 126455917625396) (lf 5436088337) (lf 5436088337)) (lf 62126769446957) (lf 1761493) (lf 16846119099)) (node (node (lf 1269787) (lf 131956428636256) (lf 1269787) (lf 1269787)) (lf 4362526761) (lf 1008928926708908190) (lf 3440925)) (node (lf 87650737709102135901454371) (lf 4228341807) (lf 16175145189) (lf 3514795))) (node (node (node (lf 7231862348606289805445) (lf 131951596797976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082665643) (lf 15906513101) (lf 974947)) (node (node (lf 14161207443) (lf 105565599039546) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 6376104027) (lf 7449862207)) (node (lf 85837127663781805736230924) (lf 9224227824150620029098) (lf 15504023779) (lf 3375413)) (node (lf 55528894341157) (lf 4362592317) (lf 1941613) (lf 3285391))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 130304007577765) (lf 1712209) (lf 2056371)) (node (node (lf 117108525670547) (lf 14228676692) (lf 117108525670547) (lf 117108525670547)) (lf 12282405043) (lf 51133398294557) (lf 1157563659344150720)) (node (lf 10805829787) (lf 35738221912093) (lf 1062977070778040484) (lf 3440961)) (node (lf 125906229436549) (lf 565315) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 918820095555379332) (lf 116559775957036) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 14430150867) (lf 17249018089)) (node (node (lf 100615582834835) (lf 16107823216) (lf 100615582834835) (lf 100615582834835)) (lf 846776247694688404) (lf 123709890863261) (lf 3326221)) (node (lf 53328528744465) (lf 106115557138605) (lf 9076870067985174806694) (lf 3244369)) (node (lf 127005338427555) (lf 14295801989) (lf 62129856897071) (lf 12080021511)))) (node (node (node (node (lf 1089541) (lf 16912539772) (lf 1089541) (lf 1089541)) (lf 1044931881915957412) (lf 1794253) (lf 141303419363565)) (node (node (lf 10805715081) (lf 102266795671606) (lf 10805715081) (lf 10805715081)) (lf 91880723694654925561987088) (lf 2040023) (lf 1711436586065690684)) (node (node (lf 50029859659795) (lf 131956697071716) (lf 50029859659795) (lf 50029859659795)) (lf 4362510361) (lf 1585320401457348688) (lf 3457315)) (node (lf 15235063971) (lf 96111964126363120197550110) (lf 15638241449) (lf 3424613))) (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 15906611405) (lf 1007699)) (node (node (lf 29138736029715) (lf 16644522042) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607889) (lf 6107586587) (lf 1720442135247568958)) (node (lf 121506840682645) (lf 9224227823600260169882) (lf 15504007331) (lf 3522869)) (node (lf 125905424130211) (lf 4362575905) (lf 68726792478765) (lf 3441009))) (node (node (node (lf 24740152582149) (lf 116559507521576) (lf 24740152582149) (lf 24740152582149)) (lf 8707709976289488486564) (lf 12396644407632502292496) (lf 1126035161941164210)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 12550856883) (lf 53332555767837) (lf 3195139)) (node (lf 10671579287) (lf 68723570810925) (lf 1892455) (lf 3227973)) (node (lf 8412526040113556504708) (lf 1614019) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 1744981) (lf 8389615723)) (node (node (lf 118208171532435) (lf 14363033684) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 139103053717661) (lf 3293455)) (node (lf 123708011454623) (lf 139101174472877) (lf 62129454243881) (lf 3277139)) (node (lf 8486285992611741450374) (lf 8412670172895966150788) (lf 7449927727) (lf 12483354682)))) (node (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 1400875) (lf 1925339) (lf 141303419347177)) (node (node (lf 7674638256168252833928) (lf 116560447045686) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 16711950549) (lf 1711436585126035516)) (node (node (lf 102814874558611) (lf 16644964464) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 15101304993) (lf 3309867)) (node (lf 1351717) (lf 106115691372719) (lf 16712016041) (lf 3359079))) (node (node (node (lf 1630343) (lf 14362574876) (lf 1630343) (lf 1630343)) (lf 26941055131685) (lf 663631) (lf 679987)) (node (node (lf 29139004497941) (lf 123158187999296) (lf 29139004497941) (lf 29139004497941)) (lf 1466419) (lf 16846135515) (lf 141304224686273)) (node (lf 8117414157133615939724) (lf 33539064504365) (lf 13134568226422340206660) (lf 3391803)) (node (lf 99517413531813) (lf 141300197744817) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 9887797112474236461060) (lf 126455112319016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 15101206673) (lf 7986798647)) (node (node (lf 117110136283269) (lf 2031683) (lf 117110136283269) (lf 117110136283269)) (lf 12550824083) (lf 68725718491165) (lf 3326211)) (node (lf 14966579351) (lf 106115557187765) (lf 108203214782563847118569510) (lf 3342663)) (node (lf 30239724199971) (lf 1613893) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 1433759) (lf 102266661453876) (lf 1433759) (lf 1433759)) (lf 1450033) (lf 12544200348022960848916) (lf 1007707)) (node (node (lf 7895918115861830975622) (lf 15034138720) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1107989974220161190) (lf 9298167940976811344028) (lf 3424537)) (node (lf 123708011454621) (lf 139100905971869) (lf 15638257893) (lf 3424597)) (node (lf 26940786663461) (lf 8486466157489704943750) (lf 132507192058031) (lf 14227767303))))) (node (node (node (node (node (lf 1597573) (lf 15301927012) (lf 1597573) (lf 1597573)) (lf 97318121824421) (lf 1630345) (lf 1974385)) (node (node (lf 5435957261) (lf 14362771508) (lf 5435957261) (lf 5435957261)) (lf 26941055115281) (lf 118211661586583) (lf 16980599003)) (node (node (lf 10268893333) (lf 16913186940) (lf 10268893333) (lf 10268893333)) (lf 4362526773) (lf 6510338079) (lf 3293467)) (node (lf 8265006124671624773784) (lf 4362592303) (lf 16712016103) (lf 3408225))) (node (node (node (lf 11074183301) (lf 14362542104) (lf 11074183301) (lf 11074183301)) (lf 58827831877675) (lf 7315529805) (lf 9445818464106941382832)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 97318390276241) (lf 1843353) (lf 1153060609606779068)) (node (lf 981886983952621714) (lf 94905178115550791936065562) (lf 6778806307) (lf 3522861)) (node (lf 55528357437477) (lf 864796144030826654) (lf 15906726059) (lf 3457387))) (node (node (node (lf 10268778629) (lf 138548935098396) (lf 10268778629) (lf 10268778629)) (lf 130303739125925) (lf 1695943) (lf 2023603)) (node (node (lf 46732801187861) (lf 138551351017536) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 53332555817045) (lf 141303419248833)) (node (lf 4228112411) (lf 68723570860061) (lf 130307497681061) (lf 3350935)) (node (lf 125905424130181) (lf 9445602264933595480224) (lf 139104396091627) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 100067101294636) (lf 112711552868493) (lf 112711552868493)) (lf 11879702699) (lf 6107603027) (lf 16577781943)) (node (node (lf 7822230220957885309060) (lf 1753167) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366241173668) (lf 139103053766813) (lf 3547567)) (node (lf 53328528777241) (lf 103916399665309) (lf 8781695141208057757862) (lf 3342667)) (node (lf 127005338443943) (lf 15369609413) (lf 1957999) (lf 10201653272)))) (node (node (node (node (lf 1597587) (lf 2031623) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 1044949476048404616) (lf 13577312605488510992432)) (node (node (lf 5436219409) (lf 131953475846196) (lf 5436219409) (lf 5436219409)) (lf 62125695672337) (lf 16711868629) (lf 1135045110511911098)) (node (node (lf 32437673631771) (lf 16644833376) (lf 32437673631771) (lf 32437673631771)) (lf 4362526745) (lf 1008928926440472734) (lf 3473693)) (node (lf 11208532131) (lf 4228341791) (lf 132506789388457) (lf 3539297))) (node (node (node (lf 73735) (lf 16644243480) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 14832738501) (lf 974931)) (node (node (lf 7748434236364146507923) (lf 13087752250) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751733905) (lf 6241869907) (lf 1720442135784570974)) (node (lf 88521223397525) (lf 9224227824150620029082) (lf 15772459235) (lf 3424565)) (node (lf 55528357404677) (lf 4362592305) (lf 62129722712165) (lf 3342703))) (node (node (node (lf 11342651529) (lf 102265856147496) (lf 11342651529) (lf 11342651529)) (lf 103915460010125) (lf 62128917192781) (lf 1859795)) (node (node (lf 117110136283283) (lf 1753155) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 68725718605853) (lf 1157563658807279808)) (node (lf 10805829783) (lf 68723839311917) (lf 1044961022799544484) (lf 3506497)) (node (lf 6641602578041397330052) (lf 581699) (lf 139104127639725) (lf 3441021))) (node (node (node (lf 918828891648401540) (lf 14362705964) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 14698602707) (lf 140754200477928)) (node (node (lf 100615985504407) (lf 2031695) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 139103322218653) (lf 3162383)) (node (lf 53330676293657) (lf 106115557138589) (lf 1908841) (lf 3293521)) (node (lf 127005875298467) (lf 15369543813) (lf 7584210991) (lf 12080701492)))) (node (node (node (node (lf 4630618117) (lf 92369177608216) (lf 4630618117) (lf 4630618117)) (lf 1044928033423917192) (lf 1925325) (lf 132507192107217)) (node (node (lf 11879456905) (lf 105565330604086) (lf 11879456905) (lf 11879456905)) (lf 91882494582086001678942224) (lf 1761433) (lf 1711436586065559612)) (node (node (lf 10404368998033204142098) (lf 16644866148) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3557105689) (lf 1585320401457348640) (lf 3522857)) (node (lf 11476983971) (lf 106115691405495) (lf 16712081641) (lf 3457381))) (node (node (node (lf 1122439) (lf 100066027552796) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 14832738445) (lf 1007667)) (node (node (lf 46730922074131) (lf 13087801408) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 104576584825608357357961242) (lf 1720439936224313406)) (node (lf 103914386137229) (lf 1548349) (lf 15772442787) (lf 3227961)) (node (lf 99517413499043) (lf 4362477601) (lf 68727060930661) (lf 3457393))) (node (node (node (lf 24740957921293) (lf 14362673192) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486540) (lf 12396716465226540220432) (lf 2023543)) (node (node (lf 99516339626117) (lf 15302418532) (lf 99516339626117) (lf 99516339626117)) (lf 12282388643) (lf 53332555702301) (lf 3227907)) (node (lf 12819095707) (lf 68723570810909) (lf 108203214782563847118798918) (lf 3211591)) (node (lf 1368103) (lf 1630403) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 1433745) (lf 16644407340) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 46734814781461) (lf 8389615707)) (node (node (lf 118209782145171) (lf 126458065109076) (lf 118209782145171) (lf 118209782145171)) (lf 135802505322663) (lf 139103053652125) (lf 3326223)) (node (lf 88521223381137) (lf 139101174472861) (lf 62129454227497) (lf 3342675)) (node (lf 8486322024707362447494) (lf 1630279) (lf 110620845065368920025317422) (lf 12886007872)))) (node (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 32438747504683) (lf 1053962173398220994) (lf 132507057856689)) (node (node (lf 1204243) (lf 14362787894) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 2040021) (lf 141304224768237)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 9445746397716005126304) (lf 3326251)) (node (lf 55528088969251) (lf 106115691372703) (lf 7449960491) (lf 3408231))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 26941055131661) (lf 647239) (lf 13651140118577370775602)) (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 14832853147) (lf 141304224555201)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 13134568226422340206628) (lf 3440955)) (node (lf 95119098552453) (lf 141300197744801) (lf 62129722466349) (lf 3424627))) (node (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 16174948497) (lf 16712130791)) (node (node (lf 6641530511650192507012) (lf 2031811) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1482805) (lf 139103322218715) (lf 3350935)) (node (lf 1318945) (lf 106115557187757) (lf 108203214782563297027211302) (lf 3162443)) (node (lf 56628540203047) (lf 55531042086981) (lf 130307497500845) (lf 3473791))) (node (node (node (lf 1695903) (lf 105565196386356) (lf 1695903) (lf 1695903)) (lf 26941189365801) (lf 1531274456545656852) (lf 1007675)) (node (node (lf 1253401) (lf 15302574180) (lf 1253401) (lf 1253401)) (lf 1107989974220161174) (lf 9298167940976811278492) (lf 3490073)) (node (lf 106113677861009) (lf 9298010295745849426076) (lf 128108608659625) (lf 3490133)) (node (lf 3288670247) (lf 1630405) (lf 1080995317913796814) (lf 14228185172))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe222ac43d08a903ae01880ea8a5f112c297450d8cc62572231c2d11371014601b8050888b111423140fd807203f207dc03901f507de01d81f683eb00ec0fa41f3807607ca0fcc03b03f11126224850c88e70f6423945ff889617fa300c44b0c01180e22586028a730f6c29c450f8892143a1fec3d707f918162258604826704cc4fc4a678bd6148c2ac4a6594461a5a531c66507f6158a36ac6d50001298602282128e831d4c3a0473b8fb21cea4cdc0991335297e298819a94bb03dc17f46e9854e0202156c7d90dd10a76156829d0101296e117832c94b31a2c19646d7822e000436b87048ec310442fb87610f8e1eaa52bc66901f20bfa21bc435086e095a52ac1bf042522c650f86968feb1fd404082d5007200ec17d47f591621fd2529c2d50d1608c41964a5183522452527c1990ca9293603b807507510cc6339869686570cc4326832a87eb0f541fa4a4b8896111c2b54a4983ca0bf2523c39f073a0202522c03b007a15aa521c2af132d1406316853e89fb140420a84fc93e701244f947f58fea0202297c52d0a5e1812520c1b1045e094a51fc22f033528f61598a3b809a086251cc2c106820b8a51bc7cf0d2528d633986b28eab1f043aa478d809e08623bfc77f0f1a1f4c339869294670a941e14a318cf2136434b47678ece10424ccc30105fe09d44cc4a2f880e1222516c68b13f526ce1a089b294570dbc1774a298c6e18ec34d8a278f2e14fa512c4d308f5288e31a847a94431a6c50fc9d908f5287634a89670c25286e0bd89a094330f04394c2a90536020214ac2950e5201ca4d4c1670a311e5e4d48796933b0db417346ff933a1bfa380c5b70d291bf63e186fc8dcf1b9c38046f18de201ca497c5230aad056649782e2824f0564093426788ae01cc3b487c50ddd08d61338234942f07a417e4a158c82284e35d866e92731934320800d014624e4180827505fd284605182e8941f07141734a0d8d7224d2505c0f706011d8e3b1841093ff02ac4ff4a098afe1532503c3e70a950196032813c940b0ac43144a038b3618a2500c1e105f909be1f88550847309bc0cb823893ff055409349fd87de153a4e5c52d0cca0fec2be8568938f19e41c5865b138e1a520c4c1890d4a10bc4e549fb85aa0e5c19749f9814a12fc09249f786ba26124fac59313e7071c10b49f1813202024f7c3710d4d25464a8873a8b5316a432a49ed854202023afc2b505460202369c6d30ebe10424f5c4530c2527a6339869493930b041a082e3128a1a52139c5a30c0209e4139832c83131aac35385c70baa27220c3c18700ea062235bc1d703d2246c29186590ab11ad635b862b0d69279e33f83208c6318c431b86b293cb22440d4891693c709dc136821893b31f3c3bec7c30ef9274615289d0845b08b4040811b07460cba116c22d13b127862f5860c93bf19a417f49dd87f612224edc761082127661d0832c93af0b3417449d58d121b224e9c73505c527460d88212939f08bc19949a1873226824dec14d065e0ccc0a889bc85330a6404049599022237c4ac82e8939b19a448249cb8d0a2726343841e938f1acc4e2c9610f91270e10c818f043527062698518937f0e5c17f49bd84e202024ddc1b705d926e60db89b68e171f343854307860e21324dbc37b05cd1d6e3d6875a936b19cc2e18694936719e434b49b18c6a1a5a4d7c6430a9926b617f89ab8c820cba392c2450e4a1a524d4c7b90fa1269e15281bd043526961e581510785268e24a882687d70fac2a749a187360202181c6470605267e0f082d705f526763c687d2933709ac4ccc15101011c4637387108e4b1f443dc8724932f0a7c04049958f661e4e3e68792932706cc173470f86b2170c26d870f0489264616882e68e1f04b439287b90e1d263e1fd85688e071f1c38147218f9a1c824c6c37105d1262e16980c905d125064a0879293130a940de8212930f1c3409647198f8e1c624c2c2cf05cd23364668012894f12a4253890e930712a425088f88f2b1f0c3ca48af915e1fd40094981838a0bba4bfc87f11261aec448497d895225ee24b890492f316540e2821692ef25843c2497585a60ba24b9c6510a9d25c603984110de21f1c3b0496f85fa0c040ad80fc92db1a2427a86a692d7197c2bd866e8f171e343c549698a2e1f2e3e587cd0f0d259e49e87b292cb25843d8495385a6033c17447d792a61f5a3d0c7c30f41258e26a816b0a2d25863ec87d692bf1e843e187dc92bb0b3417f495b8d1219524acc2d305a2004a4abc5eb0c1d255616681e905fa15a42b5853304f218024a9c7d90e911cd637387348f7b18fc34b87bd12a31f643e4494f89b61a5a374c7bd0c7d010e03980430dde1f14374494d81b60bb24a5c06304b51bde3ae86df80e61b7c37b494989b2145a4a3c5d3039615324a2c6e10f9d1b8e371877e9287096c12b8191047125063e6874a927f1d2c49ec7cd0f9524ee1b883c28f3b1f643ce4939802607d40518300926f000c00681d0926b16643374933825a04ac02c8111021e24c600080730daa1f1c37846d980021b5e36c86d6925f1cc4496c7b90f2d1d4637387508ef71f343bd492b8002104436b87c10ec51cbe1b886a48dc31b8439749298cf21a52394c6ef0f8a1ca2493c58503d2086220dc41b002524960ef85ed0ab1135e22784d70a31248e183830f1031) (ReplayFast.packedGroup 6 0xf9c2a845478b5e149429f450f88ce131c23d44638bd216bc3074067871e1aca032c82f08c620bc033850f0d0a23c434388210c8222a416686ab119a176c18c88c505d20b9c01381d100ca0034070450f8d4e118e1b883191189019e45482cd116a23c441788f9151a23141b886bd05d20b9c48e80270cfe019c23186490c821a14343869f10420194070800d0ec20744243c3e70afa152a032c2cd102223c44bc818f05fa0c0452389ff00c9118e16682e705d21aa44e68027059a118c070800d015207442a3865488c716b40ce82cd102225e406581950376063c4b78655122e0bf418085770702111c243856d1236276c2918a790fb5019e35f890f059a0dc417482e7004e1af448e881111e2118c4d581cb0f4e211448b80a302ce13542bb850f0c821a14343869f0ec20c0417f882103e20ef452380671285143e166837105d20b9c01384630f4e029405481cb122e067448788f10d5216b42e785e1049a20841e084c3073e140c28785170cd21e1c32a87930a4214fa546c319105d2a2e1fd8904951301f403a82ba950f259430745d3800e174a30fc9a3062e187a542c495120529de1e583c5073e1ca24dec38114d922e6331866e87130e1c1c486da8c3f201c53b861f11911fee33189bc8f83148c2b9853e8da7115c36987688c3f29c43fd8a870cc619bc16687c10d561a9c53582e9150a187c2e385d50d0e152401383cb03a222e40084a87892a0dc445d4a858cc619bc16686ab0d4e29ac17486850d0e152401385e303a210e4006818f01c20c044ff813c8ff721ec44b87c10ff52a0e2ed85cb0f07220c3c14a81834e14fa53fc2fd0602056c53ec0a301f929ee44d8011000e003c3d24a798f2614fa53bc6bb14e221aa4cac9950c1d29d606587a294e702fc26a847a94e30c644d14a6f8a5a15ec2a64a6d8cfe276a535c2cd05cd29a62b18569147b09dc30047d78fae276a4abc7930f66255a4fcc5e90ea5276e32c85eb0d61201e40383111061272633089bd8b2e19ba403c8071371235e47886ab0b8e175441086870d4d20860038820919b23c446b88cc93730c4441748238a0a141c4b84807900e0c4441149ad844614ac0c64287850e015c1224775801e1dd245bc46908f51e0e008800f000e1e0a3e0c37b0d561a9c32687c1079609344db47c18d4e1a1c35585e10b9e22e446b80110f81208e178881d0d76208c3fd83091031208e4118375116d26ae231837b12f20ba417781410c9a0944354497981ae032c3d3495585a224e60db82e692630b443d648b791ae22da471c2d301960ba246fc5870ac9236e227897091af1a9c35586850d0e178400348d38d7223462c0866e919b1a9c35586850d0e178441048b3892a22ca464c495110d22de35386ab0d0a1a1c2f08011001e1ea22e9c0110ba5226624a88569103125444f486b892a22ea429c495120d2086008800f0f4d205610f8930901b0a243094807861a0c3c40b48058cbe198448047ff8446279a3fdc3710d761aac3538a15078a0f2c30f826b075201d415b47f9892a23d23fbc36b00c6094a077c39706be1fbc1e0829b0e5203bc3f547ef854a0f023f5c2d505f60bfc3208667065a08bc0fa47e9845e296400847e788ba027216ec2dd05b61062161c2c3058a1b62219c7e7086e095c21984828fcf10d421884828747046c1d1832a8fb30d7c14d82a90f8d1f3632389aa8f8f2684040811b0655048e25f868d02461f1616d83328f87194c24141238d1a106409182dd0665159e2b386430ad5048e09184188ba7003c3c041d384ae094c2e485d30022001c0e947c1801e1e8a3dfc66712a91d860048760845b0dac11647b98cf2272203fc07900fd004e40680128f6f20143dc47ad902a1eda3d4c7e70f591e9e40887a88f4b1fcc3d347a38fee1e923c1c7ef0f451e063ff88cc8eef200c3c14775900e1e023a3c7e90eed18563f58774883f1fec20f43d7807a0f5a223c2790c290ff622383fc887f1fec3a343f9887e0f3c1fc441f8ff2107a008c011083d001e003841e801f003c20f401391b6004a3dcc8d300251ede47180128f5b208400947a991be004a3d3c89900251e9645b80128f472204009478391a2004a3c0c8d700251dde42980128eeb21ac00947479192004a20cc41900250f5e1eb801287b30f6400944138826004a1eac3d500250f6e1ed80128dbb1d1c36e47438e8e1d0a38fc7470e3d1bb63a386ec88231e0c20840738f0601ca383c7830e0d1dbe3c1876e80031eb4000446b8f8211aa39bc7c10e6d1be63e086f88eb31f043ac47538f8e276a36ac7c70da91b963e286e480371d4c00d47178ea61c5a393c7530e4d18fe3e1863e8e7b1f3439e47138f721c4a377c7b90ddd1dce3dc87b68ecb1ee43d145a18fb2168225bc7d9096d06363ec818c8c7f1efc31f45a18f4a168238ac7a90b411c4e3d385a0896f1e0425b446b8ee611aa37ac77708d51bce3ba846a88231d94208418d8e260632377c715031901ce37a80728dcb1bbc03946db8de601ca00dc6e50035000636d80008dbb1b7400046158b4618543004933868624ca3b0c00f127108b616a822c8897110c3b0418987aa0622139c44b04e501fe03f89bc808700bc021492585aa26b232ec65d124925762cd8a3c809f013c4bc446b87a211aa22bc43d08ad0f961e683e48bef110c2fb43f9806a)) (q (ReplayFast.packedGroup 6 0x1b042b082fd05f6194415e82d705aa15a41eb88b3080e12a424f84a5042e08644f180fd033a06fc30d807505721aec4fa883d0dd2221c19f87bf05c61b843e78a31120d1efe06380bd10491ba6414887112222424444890d017a16ec3dc45618b121b0457881e904f215842b4803d080e12a410b821912de186c3df456195e207a42c48561161e187c30d82188d8307a42c48565148a194459f40ed890a16240f48a4b0006002400682d906020bf40ad80ed16161594203852d042e08640ea834984d61ba2076c1e905b20bf418080ed02b603a40048495090a16245788a4b015a1b0436186b913da249c01f883d069220a42d4c8bd062a22221a4c887104e0d240b380bd02021bec49e85a886930d5c1a488c68b530c5458188c6815b0b6417e8279060202b458785a90c01282e16c8a0a8f7f0b5c16a83bd07ae2c240df80750571187e01b81e90b12292c58585690c92194429a830105fa2a8c0ad8279008a0202242c58903d2292c166830105fa00e40ad861f16861214585856904f2192429a87bf01022a8c4f68045124d2d0e0f482cd060200e459fc4a912dd187e0f482cd05fa0c040ad80390b122bc452580f701da187c59f8219080e2c2c584858903d20b34180803914962bc407680f70c3e0bf459f821902b60e840268080968319cc3ed893d11fe26d434b84d910e12cfe16681e905fa0c040ad89ed04d6028c1748af1074a0da4181c4a50d9d0bee18182fa967b23c42e585db104127c60a689f0967723c42ea85c7104115ae332858b07f615aa59cc6890d1a1dd259bc27104ea066a4c8c1bb13212cd61a183229667288c349494d86f22532598c6390a79289e05882e2928f289c4da45798af2251a595c17b165517e62fc853314c52cbe1588214965b22cc45a4b2b82e20202594c52d13962b3c5314b278ae22c72592c6c502fa0f2a591c5b713d126c649e877b09a626c45124b2189a6145a4bbc6b312ee145a543ca870d612c7e05b80c30da92c764ed85eb150d2c6e4b089da92bf17ac4af4aff82f605c45238afe9633164c3374b178a7a18cc3494b158f2a1f3c4f44ad1859a2b42589c5ef162317a44b8496992d21a5a587c5330c012c3600e8027042d25260b38948928325041dc4b0b8b1215aa584c27907492b0e56187868f971f2c34e495f93b6257c2ae492f8ae219642f5892e94cf15c45334b078a221b3a582c2cd15960ba40ce83370a7e1e5c34e4b0389b20cc2580c36d14d52bfe39483c295fb182446d867b0d611bae0de89b680bb1b94375805c95f319ec57c4afb8bd6276c35a867b10452be633e897095ef19f435748db88a6236a49ac66312692bd631c85428f8306a43e048d18cbe2342579c59d0cdd2bc632f85890cdd2bbe2dd860e95871dec23d40e78f2a1ed44f040e381c6000c073499795de2b0c5238171132e0f0a577c17b055e0f2a576c37113ad2bae2c8854a95d30dc450741898ba21a940c486490a952b9e29685688d331a644b3861095cb18fc3e74869867621a250fc0bf09b6287c4a7493f851a16f41dc893f0d292b8e3ab83f894b70b6c52d49ed856627b2570c1bd059e0d941734adf837a29aa56ec2cd05f926fe16a89be956f1b541c84aa98ab2155c0ec86f78dee0fe2553c14f01f522be2d98ab690730dbc41c487d93d2259c3074869866e0d2c1a7835110fa21a441c8aa7039206dc4578aa912e92b6e56985c315b324b43e8869495af1a544b3860c957b02fc26d8abd129d2b56155836d07952b4e2e18a8095a30dbc1744acf84ee07ca50ec5bd051228724b9c1cb12e6267241ac83511c618523d2c83701ae1e92566c4d3157a1a4a565c2cd05d52b261888319112d2b1e16982d10f4d05b6229816d13812b1626986930f9e1df43ca82cd14d60ba40ce80b10a7e18e45124ac3948e0f12266c2cd14d60ba40e481b709992b0649e8696957f044c0a24abd8f9e1df423f4abb87f623f24a3c52d128d2ae60b784d30a3211e42118456956f14945404ab58a0628d23d5c7ab0bed1e0606b80cb0f01253e33c8347129d2a6e3a98391153625c2559c7630eb20fe2558c6670a6a07bc2b24aa785ce0bbc16982d1154d26760e5899c91d723ac1e0432787161ac20a3c3270642051c08b45f38be61ac2557c5e90d612ab61e08a570e512aae41f80cb01ae1eda508c43d088214524eec2d30f49252e1e883cd08f1067e293819e91e714b42be854c91db19944ee48eb9296291a472c3cb14220f123bac8f30022001c00787ac8ba7140c359439391ca174a009c3930ba2176c4768011000e003c0094393922a23ac2ea8011000e1dd21c8c39307221bc20cfc19f0a7d2aa60658aa781ae22ba0b4c1690a3127e630989f908a61bc2263c4c70a2d1096212842308fd2a961bd837d10692a8e1ec83db0ca913360658012895b119c08984cd095a12da550c38113b512b623384ad08f5051623384c70a0a12da0a1c143028a1aca54fc3d107a60ab2033c67f0a0e019a4fcc6130c1e113c4fc4a9d8cfe0e3454dc5ef0d6101960328a9991322182016c12d08fe014c1ee802c952f035c54ac1c905dd2a4e33f82ac94f30dd453b406580ca214c49047fb8d861fea508c39f0ebd201e1c086b08c3f0b3417e830112de0eec5084065900e187c0328a7895230c5c4174a8f8bd619643574a79905e26ae18b88909287) (ReplayFast.packedGroup 6 0xe1c043842904cd02160fd8199033a268c042824105e2127c08c81b3038607140de8495094a02b447e8b0b120623d447f886f1002239c3bb83b3076e1ae4140828b013e241c33989b509a6170c4b487cf0fa6141c3be878b0db61b9437c876901d62ae4044863d0c5e18e423b443188620fd2056c119092a06640de8085015a2d641cac6bb120d02b613e82410232181c05684a5092a06640de81c50366127c0ce839511fe09f430380ad094a125424f890111ea1d1638384d309b620fc5558ad08e0f15c429185b70e8a12121cac3950e0e230414688748e0f1ef43ca87cf0e0e22ea3a2c0b116091c1e2db83b3051a1a7443884d310d90e5645f828d10e504661208085134606645a1840702320e52242c5b70f7a1e643ca86e30f9e2cca1cac6910c0e198c2ce8302823323245a18407062a127c3628485023203143fc42c58b6e2c543de411996b6127c0ce811914721b843e789b309a61fe208cc19d11ee09f45ad866305e2167401b88b305aa0bf40f2811904ba291449d425d892a20f208cc5eb0cb219cc0b384d906ae1a5c3e487d512c21cd438889db0d5e0b8c095825d029614141628119072a1c1c3a24b5b892a23f249dc36116560f0247bc67307020e5c4ed88b312761f8a242c27d0d8a181c47b8485015a242a47bc49f015a23da242c663033a0314269848511660b541cb82fd03d22d5e24a89008c3f18f45a2448594720d04242440796aa2d4a056c59d0cc607a410c84070ace02b430f4b558d76214a5a1cb4311912d1624282e296870c54433c495161502263ea87cf0dce1df4080847f01120f8c0214241934609045a5450f878209ec59544ad8fb624f4349424184820e4624f87f8848306640de80851346129424a824107220c3c25686b911550e4648386bb117509060de81c5038606cc1c88240895b0c3c4334391866e233c40088e7113e23f447f886f061e134c2e188bb0d3a1b0c1b7835d0f921f3c3e98903107a22cc4b0877d0f1619cc32d8283017e059c033838b095a2d52120c8cf1002239c44f88fd11fe1ddc437830f09a6170c04f82d311760ba436180b10196240c41e867304820a3c141816706b21a5c5668a730a1e25a45a087c907c60f7c31c8507072225c458986d5044a1682042c59d1346066424a808515e62d5c5ad8b430cde06cc0e1864716892d6e1b78b4296af19bc51888ba968b0ba40658776806f00dc01d821895e7167445c40858b3a22e4042493b8e6a28e21e8c3970785021624a889f127612544d181990616221c2ce8495094a127c0ce866f038a06f447e827d11ea134c579863507a218e423388e7100a20f447f886f048202fc0b385c306b21a4c23f87d50f9e1f443e983df0e221e543c5812d0f7a1464042823f1206113422b86270ed6179c389875295e720f453982418efa1f3c26986730d2e1a4c120886e94eb19cc510493b892a268c5ab830f11762d5c53a81991346127c252849504fa2bcc3238663120e19045ad81b3038606f449d8371131a2d1407086a5014a0e6419985a704652d6e18588c896af12545798663113d2d1649d8371149a0f2c0a8818494eb2bcc33188810332268c24a827d15e6191c33189070c820c3c1858a7506ee1a9c1e58135131a221a53ac8970366070c1be8a7505d11ef62db8b0e8723196c1c886f10a0e1aca23bc6930f9e1e542a184770f792c3e29185710a7d1986330882695872b0c28b4a6786c60f0c4d08399009a08644e181f8833306644d144b38b6e19cc58743af8cb2299a0ccc59d168a19bc13e821b094a12540cc849f009208542598b0b07560ebc1d983b7061e2d3448388cf1002239c47a88fd113e19cc26981e103d22b2c34b89690eee240405880cb0f921f543e785050a0e196441e89610e221df4358812d08fe097c2f88085085625c2259c6b9120506665a2859d04fa086c02482150c0e12cc1818b57092a06644db8b5991760a344374b5789662d4e24a8b4c86070c0c3374b4d91760c5444344b3968a127c2ce827d0436012410a8b53169a19bc24a89f70d8a22cc0cc82e705d60cdc1b6836f07760384051850d113e0e2c32d88cf1002239c47e88f510de20f426982830b7a253c0b38a1f138e1f243e984b30a0e25843c58b5595fa14620ccc19905a61dda5a9c59d16a3284c429492385b2248a5a6c59d04fa086c024821513ea2d445a684950eee0b645a14b5183c22d2a5a6c049169a2d3e24a8776969b292c5a5c8c906162202587c69311371964587488391060c2c44d4a4b807607944918a45892a23a2491ca471489225e4918a4b112d248e18a8922948b291404046ff8dfe04025a2ca3116892d26314862704ee2d1e2d18604968b198445d86610cbe198c323859d04fa086c024821513ea127c252866b167e2d0e44f830b110d2cfe17382eb06de038400681f900fa09d40c283c8961f17ac3e4879d16112c2e45d86c312052c2629185710ab1292e43f830b1039291607982fe9247248c43d486790ce0a344534a318cc6198444f830f104d27d62ce89e3809a086a493c8db0c121682488c36906e222d41c188c48dd3055407e46c18d82214418a88168d830c4c18b881c860f158418388508ac30c4c1848896890b1ccc37086e30f9e299215ec2d707ad0ae62b485670c362c3a04bc215012e085a076c1e90b122bc4242849501da))) (q (q (ReplayFast.packedGroup 6 0x20dc43d8311109520de18583171099202642d888b0612228a3f9c005003a2c34014821b0a9e09a429681f88fdb271453647d7906e0c3c41d47cb82ae0e923adc47101ee12223a2c48f104d1ce6180815b05f91cde33986ae8e1f228418788bc8d33008410941598b7606b40ac8b0e8c3f0d540d682e2887f00e401d8300880f059c26c87cb0a310ef62db8ad90f79022610a801f0431021616b8a0080ff01fc04488c880ff268c18583bd010a19fc45986730ce2268c044859d112e220c3f988ab14261aec1b186470cbe299c157829f00fd0ef64d180850ce61254044859d169a198c5098906810b268c0448b4b134602240428b52863701241f7840e834307a4180416d8c3e22c2042caf30cc61be44d18089010a16743618699072205b41de84070636068438781b10e6e00dc18088e901ee10fa39bc1c10d86198c0f484950e711c3e0d0859d0cc61c3a18dc4070636167433186c3077a068446482b9033a1c3e10a89f503c2292c5a743bd8b3a01241ca821b043206740df81e9080e134c18d86970f9e1e5415c888f111a1ef444542b985821c3a0b6c6c30b3a198c50983ab054a0a7c1de82b902da0c6c449833d10f10c6e1a0834510c90ae614f82af0b3a198c28881a105fa0bfc01d81e1041a0ae407b88e912450ae61eb841307aa111420741a185ae0b645a7416d90a6198c2ce886709a61a5c3e9878b14221f244b0879d00920bc40fd816d034219642f58067153a0ae416080c50e1e22c40ce8639042e075c2af80350ded0ae63f6831b0e6e1b6a0d0c049002a0684446888703d20fec15c41a189a61a5c3e9878b02da28443e7877d12961f244b082c1018a1c3c458819d0c5e11a410b8067153a07a440488750db6068436c46999166125433182d5072e0bfc07482fd03d200ec579859d14260eac24f86f91346022404283fd0e8a0cdc1b0835f11ea241c2698697110e2c2c480886f107a1f5406285eb0b7a059c3738acd0d3204041ee844d007e103a3a2c66305aa0e5c17f86e905fa07840f281e900760eac4d18089010a0cac5168233054a0f040a784070cc62c2c474890109ae020447f81c113e91ba605586e88e73240c47f84d712011c3e06284d3168900de01b82fd04321c1e0268a468df312945ad46b985aa0e5c1b082ff05fa07940f0893b054a0abc04087c702aa28b411944d78cb217ac2db8571015a183c1c087b105fa1e740eb8b08885316dc269860f12ce1a4a03fc9a100fe02021dbc659070e17d4358407f80fe0f121cac049038e086a044c4950112209a0ccc16b09aa2b0a056c6730b6e2c9a044c0ad092a22ec16f81fb015a10a4178831b0e721d6c2ce84a51172198c24f82cd01121254509819906de0eec07682fd03ae23f447a890706ba22cc33f836d06de0cdc269886f120220f41fc86970b7a19642f582670f9218e43ce855e833316742148663094a22e41668089092a29ac507819d03661ae4076839503320edc485874512110ede26983b7120110a624a889f092a066421480ad092a22ec24a8089010a129426b88fc88ef238c23b86210f6d135e32d867309a6233c40088e70d7220f405f816709ae22cc167835d15c227dc507886f033a06cc0e188ff0b7a0d64387877713d228844b48b4100b6015c02c809f0f9218e4233850716262a6c35885a1044a2ada26bc16709a6196c339838b129e287c4bb87c90fa6119c28389610f162a74358816d09ae2c4235cc36f11c611dc3bb862185a2264a23bc0d701d510a605684950b3a10a44838a13117510a604480ad0c0e191c320847710a621ac25286bb13de0dc44c68ae905ce1a9424f81b3037a10d43c084290bc511de24a8907015a022423a8607092a129433586410c8e22ec4f78371131a2ba417386a5004e06cc0de84350eee178c4718429883a13ea056c495015a06621d9c5b710f9066624f88f4815b022424a8085146202b416684a511fa05bc0cc83370766241c21481e901da0bf41b38379070222cc4378679127d10a624a84a511fa16740b781990766241c2698337059a200c1fe8901076e2b2c05889b10e961bec3c383b913820e0422682ff05fa03a405181e102021ddc01f8029081d0ede0ce81c50e0e23fa0ccc2cd05d20b9c013819d036607140de877711fe21bc05188e30b76143441e80ed07020d340cc890087670cdc1b4837d116603b433f838304822402133c0bf09b629d2120c7d7077106664a08b0e82331a241678369065d03ae0e182ee81131674044866f1462022424a8a85117616742528af111720ac407581b3033208644ae840d0c4e18a42d1860500fa09e408c4199969207e422f807d04ea04661e483c306de0612075c2b10b3a19bc32384a5093e2bc445c8b2f13ea086c0248b3e81170ec44b44089892a02142ce88271616240c05684a50d72127c16688fd120e23d40b7867309a6022447f81c505ce0bac19b80b10d2e26c43e7874b0df61df41dc847f07020f74286855301d21884080803f0435022624a89030d72241c25288fd09a619cc585816f059a239c0fd808905ce0bac19b80b10d2e25a44d887cf0a0e1d2c37d87870efa0ee428c847f07020e1c1f1850d01d204040458042815b0c3c4404089837a0674339849f092a23f458588f510de2004473816f069e134c2e189b512d21c943ea87d30a0e1d443c583b90a32) (ReplayFast.packedGroup 6 0x127c50d8aab922e24742db892094370dac4b68a9b0e520dac1e547f786d6002c00282dd045e09442e6849f05b625344cd87f704ae094c0e985ad033a286c54dc381124228fc51c891d123629ee33989db163a1f6c14887930f7a22fa53ac8c3061a229a533c85b10be02b442e45cd8372173412c45df85b608bc1b5832d0666055c128800b000a0b7414e87f703a509be0dc85df04dd292e117800b000a0b741b5813d0f8a13cc00845cd8b9a292a128c22f0016001416e836b05b601ac0318011134214dc3e2868b02ae08b41d38b3704f209442d547f7845e002c00282dd06d60b6c0d88a410fee01ac00885370f8a2cdc530c15701012966005800505ba0dac34484f50d5229562f085cf0021074e12b85d903a525360db894c9497177c0084a3f9096214442d886310be21741a582c4944f09ac5134a39947228fc4898575122928fe2b98577123128e642d885f0ae22172519c309115528b6117836b05b6002c59b8253144f1f641d349cf8f8a00423e3c5b70a8907b60c7819703da1fdc3e348b78d4a10d4353468d859e0ba216ec36b023e1a3416e89ce816f02dc45b428585260a144114a0b892a22a24eec88111511e9617782e705a21e9241bc07f106d2516269894493a7134c23f461f8582187a4e8c5c3034e1c924d6c06904b526ae16889dc84cb1acc13286ae93331dec49e8b32928b0d542e181ad12891f1634587c4931f13cc2728a7a928b19e451c89450d3525be2d38a58927f171c352492785a20ba2347caa308361064347492385b614d40d88a3e8eeb17642e48774866b1a2c2d38334887b10f457e48eb869e24fa439c3cf10e503b633380ec8a7310f429c40378cce00da46dc37315fd22f62218b12916b10f446d48238882208a439c441145900260048922904307ec03247c786c21f1a3f4c2db0fd11f9e21f89988fbb15f459444cd86f21332341c683157d1e8616489ac8ec3000c3b040ab854e02aa18dc59506350e562ca8394828b19f40a244878a5a121a3c0c66313991d6e3348a0a8e6f19a43ad4707935621822fcc5830bf11bde06d87808d7323c441043fd8d162ce201ec03d07f91ade03187e6846308c419946538b9e1a92305c7970d3514e63058926846f0e641998191046502461b988ea80c321cc45e89ab10c2263c18a88c500c2245c04888b5072e0b5411b8669010a0bfc47e80f70f4e071c2984237917a2412048c8bd01222412086c2d90f4d024611b867f117a263c43989ab10c2018448b8315118a144433485391236024454781e503c21f8c39a8741021a14c633488f110221654202892312821e9c32889fc880b0abc4f1410d8cd20b040ce81c703821e9c43b82d901ee11c419e82ff07020c8c0868a27015d08de4c782c1117a21cc4d5886100c2245c18a88c50a2227344828539123602440f08237033a071c0e087a710ee0b6407b833d05fe0e042468a6d11f21f8c06289d2846f22f44d5886110e614444c78315118a018448b89cd120a14e404881e50a0623c440882371282194432983ff080a153a11bc8bd13562184439898f062a23140308917055e01342ca821a8123246c160831d11e22044303823705ae02140da85310702291c0cd8a6d055e08743f182130e8202444f3833706820cf449088770bba096a11bca0b11e220443d381c70492291c17d80f905fa020432886b7046d09261578a60846f071c14f839d04f6084c01085510b4e08dc2ee82490d920f0a35bc1c70c0617fc14f85a3042600842a8453991e2204417040d981b21e9a289c39705aa0bf2055c1bf14c1018618a88c501fe0184289891b0cb217ac2b886f70f22220c43b89051236196429d88f1102219a438381e10d6e1e843ee86af0e6e1ad4338867f12420e0445a837505aa27ec4df8a530d72295c0558539024a11bc32a46f78f3a258435b86af0e6e1ad4338867f12420e0445a82fb06c60b544fd82fd0b5f19a4374451391e2204448282e18b16199c0f4851280c323c440888ef101e141c4e689050b5e0184383887705c2246c2c5851387f600dc2b482af053e25ba170c5eb0ae2220c07387910f2a114c3ce87b5125e280437b4061920a2734281853b11e220440eb81e903c2246c32c85eb0ae22c243cf879d0f2624f43d88b0f11061834307819d05c221dc289827d0d3a24841ba89d10f4e0124030821b0b9e178441085390d0e11bc51982f30ca928ce202848893a303dc238875b145e101410d45af920a273428385050a0623c440888ef11ba16b42db85bb0b7216bc4908877145a1d9c1528375006e246c49787a10e0e07940f080610fba1e9c32c89d080c3012403049d191e22044477880f01ee248c4df8083116a2a7436f406183ca0a940df821b04b601844a084050ca51c1e15288f11022282c38387a700922952383c0850e0e2742518c089042a06c43d3498f917a224201bc1e90b1600dc4c74a2d8a0a2aca4f9c59513e500de328864303d2162c01b4a018b760a0c30749f58afe2b9a4e2c6850b961a924c9c7a10fba29b2329c65305e612224b7c6511281039e2dd80e71105259e21f896e9283291c52b808091fb0b540f283a105f923de37482fe91d30e0458d48bd912e2324451c3171131225e07f807e910706b42dd8b0e90f30dd45194875855e011410d487381fe21b641b807f10cb224418588a8906f)) (q (ReplayFast.packedGroup 6 0x6dc51f4291870208bc129827d14cd09ce097800b000a0b7400885c90b5a0dac128822f0f8a046c14c87e9070214dc2e682db052204c451c827303362cdc0fb8a6b04da0a161428313015a222a142c91303522232136c3ab04d909ce1b58251045e002c00282dd00221f1408d82990b9a17240988a39025e0eac2d687e9070206740db826d94f60c4c446422d8aee06ac1f187c683a7094c0cd8269057504c61b5822f04a206540bb810503a6094c0db81311121074e0068129049a0c343d2887a832b05dc1b5800b000a0b7411782510b9a0b6c49c888a82ef041407783b3060d04fe32f8251045e0dac12c818f032904c60c780ef0cbe0c0a082c3b30a6a034c1b5800b000a0b7411782db001a0e8c0f78667020a0a74098826d10c104c6098836b045e002c00282dd04a21734077813f062622fa09fc36b045e0e8c0058105053a0b6c29a81ef033609343338195123a04bc1b5800b045e0b6c29a81ef0336199c082824d032a0e8c14e827d033a14042198a8b0ad904c61b5822f0016001416e82510b9a0b6c29a81ef033606dc33380ef0766222c4258303112104161b5800b000a0b7411782db0a6a07bc0cd81b7076609440e982570cce04141fd856d04e6180413c82fc820b041409882db045e14d40f7819b036e199c1b583a301a60944005800505ba0034239865503da0e841948081027e05dc0724131845e002c00282dd06d610dc09889ce820b08bc128836b04ae199c0f78535025e1a44069800b000a0b740828437060a004434585a3045a2ac42b684090d6d04161b5800b000a0b7411782db0a6a07bc0cd81b7076609440e982570cce0e8c069800d027a050407281ed07420ca40408273156215b41808105080602720f6c66703de0bf2077c0d304a208bc005800505ba0dac00687d904a606dc14281ed072e03bc3f480e5086e05020f6c22f06d6002c1d987d903da0d24117825106d6002c3ec8253036e25b4117836b00161f6459281ec86932c9443041ed850a002c002822f06d609443ec8253036e0b7409786910766074c12b81ed0a6a0f2c36483c1088e231a182c43709f10a161b5800b000a0b7411787d90766094412981b703a6173406981ed0a6a04bc0be817916560e6413d8a5b0fd2179c32086710842186c2ef82850692243a142c28500c2205a142c253033a095c2d688930fca20ac412881f0aee134c21486930f921f3c4b087950a8e0c14142862d0d5d224e18b86e9892a224230dc903092a24722efc8870ac3215c1d3c317104d0c0e128812f036e06c41b5800b000a0b741178195049a074c3488587060506561b5800b045e094409782570fb20e9c2b0822f033a06540db82570c3609f428084330bbd14062bb85b70d16294c2d583810bce183c33987b3150e1e4c280461b911e0c4c46145df8b0e2ac22c0c22f04a20dac12b800b000a0b7451387e88acb289c1964561845e002c128836b04ae1f640d883a7151206545138a5b0d1610cc46f43fd8ac221fc186887a874f06542c085650c3619ba097c251045e002c00282dd06d60e9c097825904ae06dc0d8829d0bbe0e8c34488ab11260c2443143a786d6002c00282dd045e09441d38a5512420ff4520825310c6063c0db88930dd228cc4a6c6630a25248e2bb89570f81231e32f88de8eeb126448346e986d60944005800505ba0e9c52a822f07fa094c0db8a410eea218a1fec00506d6002c16e822f04a20e9c52a82db0fb2093437488630532046c195833313360ff43fbc43502791ba6463836b0626224c16d82e6874f0e9c3744775918e0c4c44946e986d60944117825904ae002c0db88930362218c3ec8313118d09b62c385650ad209b41fd84730caa18063458600886709b430043a786d61a24354836b045e002c12882570fb21a2412c82db065a09ac1998157032a034c00282dd001a13bc35283a70da2198c32a849508e50d2655d85870ad109be062882e825f29543ba40d385b6253409783b301a60d2424f8891062623141cb86ca81a70b6c24f894d1122002c117812f07660d2424f826f093e0dac52d800b000a0b74117864b0fd204bc1d983490866034c54842518016001416e836b00d609443f443b383c6248a1a4c49f10c104be24f822f0016001416e836b06921fa4195806b023604bc14c8860854f17ac1d94299801629041538298860b095c12985ad033a14fa097c22f06d60d2452d800b000a0b743f4864b093e0b6c4a68891123604bc219826f8fb20c4c462412f893e0dac52d86490016001416e87e904de0b6c4a689e514b22484448891703f608bc195811b00d61904069812f0fee0c14462834b05fa0b140c7891d053a094a182c22f06d60cac08d800b000a0b743f4806b14b6190424f82db129a1ca41e3825303a627540c7830509161ba23fbc8a9061a2864462434984a229643fb836b0016001416e822f0b9a127c16d894d0692095c12981d30b5a067454d8397143721844b6c8910d970c2445443498692002c117825114b2127c16d894d13361f6452583290bbe1b2a3fbc25106d6002c52082a7133609ac5308a4a869309441b5800b12da1fdc525815714360d245204a1b85b62534128836b0016001416e822f0b9a127c50d89e510c1294642f8a51111d286e16d894d04a20dac4b687f714960ca42ef81570016001416e822f0b9a) (q (ReplayFast.packedGroup 6 0x7bc2b445818cb6227a01bc0370b0217364bd882e8b5f125425488268b0312a42c045ab892a166632c89008b0300dc4d14565821a29743d340d9819a0362201c377080513de27384f70d710af632881e90ad2022415e453783d227d415ec2d90579143e003800f00221dda280c007039d138e22b851487e30fcc1f8841f001e00441ea44cd8d4e22dc27186b888e707bc4b3410d85ae0432223c5d508b6188a09fc4d3027d0ff601c803b05f503be1fe83a2815b03bc056400581de0012170c0ef05c110de0778a42812303bc048443381de24ea214c0ef13e100260778008881303bc4a0440381de265a1fec0ef11b50ece0778b2a874703bc53b418981de06221d0c0ef13d90dae0778aac869703bc472434981de29e2003c0ef000d003e077800e865703bc394401181de0042194c0ef148d0c4e077899a861b03bc3fa430781de1f9a182c0ef0ebd0b7607789a0810303bc040403785ba241424880ef0cb60b74454865912360c5c4308905060a247418a88c5056200da182c2dd121e0b7c030430389c613c435c42dd85ba0bde32d888085bb19645ab84a5112e03bc16e83170c5e18ac32b885710b2218c2478855018a134c458833706960d5c1a0835510a220cc427884905aa25341cb843f03e22cac55642dd892a195c451858914260b7c5a6413f827e289215dc3bf05fd0a9e34286870d710a663168298853b15dc29f42998b7615dc5404291923624144e58916850b0b54180426d9236166448c4259859a2ba212bc6bb06c61a920b4c45302d1094650786eb0bc508de05a80c10db907de2b882a683a716f434a419b846e0cba0cac2fd0b5e0bea0bbc5eb0aea0a242de887c827f2764349413186d20ba2097c1bf1359046e0de82ee8213036c5684107803e00ac20741058d8622e2077ca4511e10396084801d00a1034e2dd88830ae22652056c73911fa0202025c6cf15e1002e2c38a62800b0b6c1b58005076605dc00589391095002e005800502ee03bc025813f015a04c443f40ad86d60b6c49c404b832a0012005c36b05b624e40028177112100161b5804b023604bc1b5822f0096002c1288105074607dc20b85ff0336095c00282dd0b9a0a64136800b045e0dac002825100960e8c14c810503ee095c06984170bfe066c056838114b6192416d800d033a09640e9843500ee02640a080e5020e1faa136c27d14721a4451f826d05220c4c142888a85230c0c1364285911a16dc139c957161d09b645f88c1118609cc43f425786d6002c1178251020a012c1d181f7015a0e0452d864105b6094c0c782fc83ef0a742ec8256815b0dac128822f00960e8c14c8105082e04bc005800505ba17342ff819b015a046e0db8a6a815b1a441b581f7147e046c2d6825704fa09b445f88c1015a230a136c3030b6e0c4c44541f786d60674528825304fa07dc1428348823728e43488a3f023609b448a8919111e1f041a58b1483370e5c0cd411b918229ec461404b820a105c069836b001600141178251001a046c3ec825704a610dc2ec842d036e17fc0cd89a102f602740a0804b01c9066e117836b04a2002c3ec8253031e143a08dc105025e0dac005800505ba08bc12885cd03360aec148899b05ee06c414c825902361fda17bc00b05760dac128800505ba08bc2e6812f020a066c17b85d904b206dc183884a85ef0dac148827d0702299a148c22f1482095c42885d905210aee0cd8105025e1a441b5800b000a0b7411782510b9a0cac08d829910a221341c281f704ae094c2ec82ba83ef09f414e8a66833708bc1b5800b03360bdc0fb832b02360a7453a42f786d608bc12882f704a507de005810506d608bc12881f704b20bde0db83fc83ef07ec2ec8a89144d066e0fd836b001608bc12882db0c0e0ff40db8253151207dc0cd86490ac907de13481f684e716dc491410586d6002c00282dd045e094400887e90a6e1f14345811b04e6095c2d5829d04d6180c139822f06d6002c00282dd00221f1408d81050b0109ce1b58251045e002c00282dd00221f1408d82990fd20e0409785cd04e60c1417b885b10a21f64077825310ba067418642f784a208bc1b5800b065206dc12987d905b608bc005800505ba004429b8329036e066c1b587e904a2094c13e87c5023609cc18285cd025e22fc51682db03de0bdc26b88c086530dac128822f0016001416e80110f8a046c14c85c904e60c141d085cd06920ca21d0c36b0016001416e822f04a2173451c857701de22fa1a4c36b033a094c3ec88bf035221fa194c30504e616b41b5800b000a0b743f48381025e08bc12885cd065221fc0bb8a7b11810ca6182800b000a0b74008836b04a208bc3e2811b05321fa41c0812f01a617343ec80ef072e20241948309112222144468b2503b6222426984b286532294186c7bd0ce62c6c3c8430584e6002c00282dd002217241b58251045e1f1408d82990fd2230c42f87d9072e094c45381b70612223a139c00b000a0b7400885c904e60dac128822f0f8a046c14c885f025e173448a85ad060a223c0bb834b12322c543e0430586d60944117800b000a0b7400887c502361fa429b81b7099a28b2181c313061a223c26688a684e7002c00282dd002217241b58251045e1f1408d82990fd214dc2e6812f04e60a440828177109606dc516429187561a4414882bb833a) (ReplayFast.packedGroup 6 0x9b4596428d87062cb40ce892104db0b3c3e34165870622cc167819d05ce0da41a7401987561b0400c889100320eac36088c8807700ec40c408b92f22112021c877051a211200cc6910756097c366801506a2134c045830f11521e041668507120a0c6443088ef101e23740b78673033a0bac19d80b1066226c43e7874b0df61e1c3ed877d0a3211fc22684250032010c35883b90c1209f4047891d02ca1f142c2826c80870c641c08383070e0bf417f8a5703ca03a418681010106010a1a8c5cd04bf25f412f85ae869f20c418c834d80fe218a00ac3ab08ea00544be89a3075611d400a897d04bd0cee19b834f06a21f9c3c7886884bf0c6411fc07f1131059633986270c52179c2d684ad0d6100ee18c807f1095005601d86c112fa22440b28381070a0e0c1d883ad105e0c6447788dd101e24844548b2d10c219cc2698969059a0cc448286ad0f021f243e78a5705fa021447e879d0efa0c340eb81e90aca02dc041891b002a0e2436c87590a560fe42af41658d9a097c2e6816f063223bc407892110c219cc269834f12ee23ac1988507123a1f243ea87d312c21d443c586b1077214642f3827d05020a2c2268165047e189a12fc5cd02de0c6447788dd101e248433984d312ee1414283833b04be2cb219dc87715c22182146c00512f1097e19d83310f921f543e989610ea21e2c358825f077108fe2c789168437035c3d641658dbe1dc426986730a32115c2e08427146d04663338669120100ee3af87f5043608fc1bd812902ca00ec38783190cc60b3442c8a0d0dd603b4486887112160a341a683b90e921d2c4b0872114da22cc1b48689059e1f9417387b7038a029448483330b760874121403b87020e141c188a111660b343448369023200ec196437b84361fd43af883f06fa11dc18c8858847f243c10dc7f50ebe25f40b7823f06fa0dec1b48187043622cc33f8383048202fc26a89770882141418c82e5006201fc1b48691076f0194338885f0d422722172c07f109109061b488b3070619fc1be833702de2a9418c87d71066198c50680ed10862104146824084371fd411f836906f60df419b875f02de25f442280bf09aa0c3c18c88a911de2444596887710c20b3433f89770a0614143c08031120a247419c82e50436007407080a3015228ba10dc811101e237447783cd03ae07a448d83b704360ee21dbc67f0e921d2c4b087a10e160edc499805702590f3639c83a104250ce616682eb038606cc367856501ee11c43ad80af04ea1f2a11fc75f12fa207c11f4031867219fc0b784d502c60a341dc87490e961d343a789610e161dec37e878b153a04b423f87af00b2015c1e6846b008600c4080481f80fe125433847e1912e213201dc9d7014a198c535803b004e0644551478f8fc21884570878f05cd1f864198849000a032c06b87468f1f009c41a41638a0e058c4bb87870ef6288a11fc7f50ebe08fc1c0838507060c644548b2d10c2046416687e5014a18aa23cc2cd0dd508fe3af816f0fea11e447788dd101e211405f84d5061e0c644548861059a1bac31582e710ee027c0e2834d122e24143ad81d703d2246c291878f0fc61f6c3f087df0ea21c443bd878b077204b423d816305020a2c02c823f0c7a1bc437786d48f1f0d3426a878f07721d2c3a7870b0ef61e2c096847f1446258c21580570f891e3e1a684d50516207c3c787870e221dec096847f144610ac3e28976903f0a2c146834d09aa131c0b185190be6016c213898688f31fd43af8479061e238c4548809859a18aa3b5c3d3079a150c46a44798fee2182213c423084e11e22f9c4570ed61da43a986e50cf617ca3fac6c111921fd23fbc3190ebd1fd636088908ebf25f42a9c9a3105d00a62e8858f0aa600a407083ff0e6d198640b866114191b064be875f0d81138e36f88230ee2138a3f5c5910a991b06360807f11891e9643588c488d71ac43d286b285870b0c23582ac8fd30f7c23f47af89a2113c28c47a58a0e22f23afc75f12fa01fc360475f92fa0c54417467d8cfa141435946b585a60324175457f8afe153a31ac7a511f111e63ca877d15ea11e214bc6351121086e13e828d0436166c48e41638a0e058a12fc51904be0a5a31ac6210e520bbc17482d30d9d17de22184410d69034e2f580d288a307243bb443d865a10f4199444b916a17dc22587af08a21b7a0ccc3ef0aa505ae26a816b12ee18d40cc472b917a2be4358443d82ae04921dac0d51529022e33983b5075a022a1dac673146a25dc3ed83b515810a5e0478073087a1cac14b407b835601ea098c2cf0d121d7c09841998cfe066445980b10fc9197e32f88d28fcf0cdc34688688fcb0b3c09845418ad2158c0c78ace850b0b3c4ad407b87c6150203cc1cd03761e9a01dc039007601e403d83fd050a0e923ecc5230ae62b4a0c5c18b04511f1e1b482e6898f141426347b78366070c3db45d388ca18d42e984888f8b1ac41db87c18be2208a3d2c49911e91d7e06480d51545058e0b185168e53032406a87a68dbb1a2435246cf8366070c3d3462b8c420ba431582e68bb314d42ec4473801a11ca35bc62d06fa238c17480d70eed19c645d831910ad18b601b88868a6f07a44f985368c57009c3d345bf8b7e016c1224603856a18a2300c17f02e602022ffc5c90d71177e27b8844836b071c0da87a68bb3))))) (q (q (q (ReplayFast.packedGroup 6 0xe3a302c8f3071d17f6537838e8bef15543b041f183e20e3a0f3c1e7071d078e0f1838e83df07bc1c743fb87f60e3a2f9c5fd071d14d629a838e83d307a41c7457b8af60e3a2f6c665071d16162c2838e8b1316241c7458b8b160e3a2c3c587071d15f62be838e8b07160c1c741f58aaa07d22b6c56d071d159e2b3838e8ad315a41c745638ac60e3a299c533071d14b6296838e807b155401e45d98aaa18122d8c96b071d103640184951021049e052812683a719e40e9427984f21812149c4530526184a15ac3750ca508661e583c505520b72076c67701d907e634483630d761a9a0b5c36102d605ec1d982dd0b6105ae1e283cb056a0b7204ac59b05620f0c1e58095138607e410c409582a20254206816a8ba7117c03b859b0c4e2d1c22543d186c60f42161c0370585132633b84c90d25171e2de880c83a70d140e945c5859e1f94136839b02660c540cd45b9859e283a2d8c2a3078516ae3c982988b5313544d4459987960f141cf843688f3069c23c438f96ae246a19dc38f067515fe19189510d2913062968a08833316540cc41278982049a271c03705822a4a15ec585057a00c2238c4d909c510ae21587d88607235c2388685060505fe1e583c302fe0b722aec67f0646279c0878111102910ae2e1860a8207040c0518aa6848b1714122842b0a8907662f681d90ab90c9e33f83268ad7136c34987d3017e1b8c23f45658cf20ab20c4c58d0311157e16889ba8ab70294197453787ba2b32295c897159221421b3c36710751436572869a89c716f41ac869c89a319d42d88692899b1d543b644cb8ef624f45324149871e0c8c0a486b2895b0d8c36e438d85ba25ba03ec2cd0cc601f453f4263871a0c8413186b0853b0b8c3ca863b0539129620a841d0bc511f634486a688f3059c26c83430b8619e434d87d50e221c9c143893304ff087c13f824281ef0b3407b43d9839a06ec1ec4477829e03f20c9c18f03260bf2239c2d914b911c649f84cc88d710d42f241f984ea07e2225c45f14050a064488861108a0b34140444389a21fa2220c2bf0582225220fc04d081d01f603e81f4815b22dc35285a3083e003c056442191ba203c47786b9084225c207bc0f713bd10fe16487fe862b1a2c18a42318d1608c2213c18f14fd005612f8015061f1234482401584be23e43af830f04be1fdc00a8860861f0c3c454407d8cc60b3453f807d04ea29f4286433b8cfe043c2838631166904de1f8843b026e120a01cc2cd0071037606e8776862b169c19942a181ba033c3d340ed8996119c458403992a618aa00ac04b123a07ec3af8315002a224432c8905059a246c07681e90b0a00e407b82a10076085204bc1ad067500e60fd80ed03d2161407b80390076025a1d2c2ef05ce0b4437b433b8b86251a19cc02b07a900d63ba8552806700d4019855a860f126448141a1815e1914183404b80961d7c1d5801500c20c5431685a909262242076c6670341012e02580ed11520c3c3af42f780760bba076c2f70029012e3fb804b0ebe03fc23a83ab01da218400a86570cb2241448d81e906761f9419c428186fa238c31540ed859a1fdc025875f01fe005424a88570b320eb435b80ec815b001c0088aa280970054025862d006e1ba2025c0150cb6109c00a86590cae0eac166804b120a246c3fb886103d21d6c17e87390d9e02b41d282790ad502b60f482810159012e30383ab0fee10fc0258898887f16ac00a442794161602025c4a500950a161ef85b905090a5e4308297105d0d3e105834e82c70a240b140ad85aa02b21d6c66707590ff650884e287a717dc395434f83d20d3a1e7c44308950f3632c895e84e715c413943b98c5e174a1b5c3fd06d50ede3348564815b10fc05643b1838e1fca073c57101cd0ae61a082b8875b0b5c23942bd8c8e0af21d0c52d0afd0e26323853683db0b5c0f643878cce17621c2c3710c41046e1b6811a84af1a2412b4383859a26aa01cc03901f202021bdc1c514d50d4624a88fe8437211c065821a82c715d40b1434f83ca081c1a6c6270c52171c302433b859a0bf4180873901461b3c315826d06fa0e94070826b06330074109430d80760b963ad8904851b166c1d0828b03ca0852145c59b0742278c04040298cd202142b24015805200542488904850b2cc423e40f181e22412140c58b012d09060e481b70f4d061e39482e882df0f3c1e9855682d7020413c862682cb0a1413687e50152009c1ec4163834e16ec139403b8d9e2182018c667142d00a62528014803300640de81b30386185200cc849039206dc3a34015802a243c00a801910b225f444b8828803300544be8319105100561d5897d0d82005401d8890802b006400a897d02ca05ac0c3824102de067423a8921061e0c3446e880f11de2184454867f059a11e417582e710ee02c419b837d108a13540b189770a0614144828031123a00a448b81af03460a041dc87490e961d3c4b0870b0f1604b428c805b010e17ca140c28105161bc449986d50e1a1df405b424182d625f454641878b9a05ae19d828d02ca006400a819d075625f42d7830f0fc229ac1a6837d030e0eac18787e114d609040b585051166110456580b1059a26dc172803100fe0eac23a83b68437086c423433b92fa29c2146c019002a06744be826d069d05964be801500320594146430d9242) (ReplayFast.packedGroup 6 0xb7616e832c8a5f0e7c07982fa84ef153431282770a5d12de15985d280bb27844b28a6c802f258439d83450ce616ec0d382890aee287456d89d1053222bc0cf82450a8a21f431d8639010e2a7400b8149117a01742a48111099e1ab425b454b8652060c20641118222044c27841cb8bc6107427d412b83961812049c25b04aa024c0a8812a8a03161c33743398ff223e210cc39706ca08641e186b3065509c60ba81830101097e31386290b461762117c07f062e2152095c271010102ce08880b30255073e1b788e283730b3408c8654826f0dc417740df8eaa073a009c6d901e100363488641026e004c12f800d038a164c36e80de801b04dc0dc81bb001906e609b850103720036009800d026e1a1c34286490b2208bc2a5800f0671140609b86870d0a1404117c013001a192411740138026157600a88c488f31b4423c45498da2157228fc6d10da513c6368892a852b1b4414a44a18da22bea02ec6d100b9121e3688aa888771b444fc44118da225c2205c6d108210fc6368875287271b443b343018da21b7a137c6d10de101ce3688072849f1b4437241cf8da21d8a078c6d10db5004e0e7801301e22a420c7c26f11f103c600981cf0d96093c0e781fb026e190432680f1031d004e0098890831f0c0417f839d031d093e0068487054d063e0c781f4839f0a9c4308595001a1924503404b83060ca2009c01306e204dc0e2807910c2262c2be882f062222a42fb89d6802704dc0dd800d0d0e1a14324854b06720f9c007400d8d0a1a1c29d8013026e15242ed800f000e0044006839300961e8c0e78a83142a01e20e7c1370c821a1c34285db000e00442ee869f05be073c58c8b3c826f1a1c3428649026e093c2ed800f0022001c1ea85910a9d093e09b86490fd504de3438649167a250c15340df92fe2c6444840cf86e229aa006c6850d0e0fc4324870f0e561a1434383f10c921544127872108ea192c2c685910936033c00681bb002213c424184a10816037c09b851e849f1a1c342864b004e001c2788482819f1a1c3258685093616442c6864907e215443908475054e13c420984830816033c21d81cf049e147e355851f0dfa1bda395c6870b222cf2390c5950d0a1a1c1f886490e1f152c24f870e8dfb1a1434383f105be1bf42c8830e8e1f1a1c59e470d8df6128c3a246fd8d0e1a14324854b0a9e176c2ee85018022140237dc4a1105d1bde34386850d220eac3c1888509e225fc355417382e60d2a0d9c1750101021616681b303c2021439c8329086e013410946b5838a1ad2368c8e7092a23ba366c8050b0e284a09bc4f3026d15fe33c857e84c719fc13141498cfe052204bc355012d10f632c843c83b315d40ec46c98b361b32359c1510d650c9e32d83268d831af436045118a221b22255c51109550616288818489ff144427f44fb8a2213ea27cc51109f1147e28886d0888b144422244498a22112227ec51109f910a628f84288307060c214417582ea10a2270c4e10851137e26f84288a3b14742144181830210a2245c48b08511246248842888c31184214445d88ba10a2285c50b085113b6276842889d713ac214445988b210a2277c4ef08511b1e36384288a37146c21444e989d210a2362c6c50851124e2498428893b1274214417d82fa10a235fc6bf0851126e24d84288dd317b41fd85688dbb284c36046cd85621e320bfc35f02fd1876166836d05d10e661af821902e20ecc19583990785024630e80908d6f0a941b683c28d67053c0a689248d43070412a46998232144a347c75b073a07d233ac1b303c6161459746718b2a27f22b2c2c70ac90af60f482b112ba0ca415e45fb868224a221ec6730aea16f414485eb150d10a65ad890e84a30dc435d86090b3a22e450a8a13012a1a9445b864704a105ce21e817306090f46344836307a20e5c4fd83c5053e10a22ccc3390d310f1e2fd808082b70f0435083c881f703ec0ad814f078d0cbe16e832e887b0d2c1e1839d0c0109a619f82e2845f0f9c5754099878a09a40a78099010105fe10c817f02e60caa002c00d045e001421e440d881a1662201c40d08050866206821881df1034077416b881a05aa04ac40d01290f6620683d8871b10341c64339881a0ce20bfc40d02fd0a2e206828a851b10341464165881a0592098c40d02611806206860085c310341704437881a10da336c40d0d1d02462068090886710342194429881a10a2204c40d08110ece20683b2874710341d1434b881a0d2a1a4c40d06910cae206832a87ab10341ea43db881a0f6a20cc40d0831106e206841a824710340914413881a104a194c40d06510c4e2068312860b103418242dd881a0b72040c40d010115761a1855c8ccf14b42bd854e8287141c0a185168c271b0c336861286d30da423e441f8b36117c20f466586e20f2a32fc4db018e0d5c32b82e30e661b8437187cf14461a6a32bc6370c7a28822aac4990eed09e62aa8278812b155404a45d38aaa174a1c7c8d1071d1306260838e80fb155403e42bd857a0e3a1a6c555069900c6018838e87430e841c745418a820e3a329c65f071d0eb61d6838e87130e241c74387870e0e3a005c00b071d07b60f6838e8c63231c1c742e185c20e3a316c8ed071d15e62bc838e8c2b298c1c7461394d20e3a305c7dd071d17e62fc838e8c132bc41c74487890e)) (q (ReplayFast.packedGroup 6 0x1bc48e809104e2026c482809d165a02ac1b988770b7a05643dc8917033a14c2055c921108a0dfc26d84b3122e0704298409d872e10cc0148845072a136c25989168137026c1e0854b07020e5c59682c101e602ac43b409b866e0d04038c3c1072e2cb2037c04d124220bc448806f0d8e01c41cf8397165a0ae40ce828c80e30134490889103ca01c419b835707820ecc4224071809a248403786c709a620bc44880c503c20794198816d120a1f543e7819d00521c443be8071108a0ecc21983c1165a0dcc43b8945011314c448b407189a6031423a812902ce038c024802c80df0134490882f1122031423a81e500de134c03883c307920cdc0af83b30662132c0b6884501c624143ea87cf0f0e067401487110efa16a4016844d0422097a037c27100e20f22026c475112220bc02686c10806038c06286c107a22cb403788770b36100c42281e501120d341e4809b0102053c0a9809d122e174413b81b505b2053204ec523035a09a4396890509c619a42328401091102263608071896e0ca2037c37510f2175c1a483290126026c1a7404d905e079448e804d165a0e5c037404d923a20bc0f2804d070201be030806e809b20bc0f2804c80df1afc05e81b30791013648e804d0652020403086bf09e1013644880c501de245c2ca83950cfe0b0448e8083009a10140ce81c110ee0cf403082e30b1a060c22e872d06ee027439d884500e20c8c4f38415082e044c087821f044e1082010c55d00120b844be882f10c201bc4488021031e02240668397165a02d406c80ef122e16542ad40ef923a22440ac887706ea01842c640d992ba0ca205ac397165a224449083410652020c2ad895d009a15bc2ca891d04262aac0ce8324811301bc010889112fa063c430800905c2043404482d5165a0a2c024859b122e084c48e81bf02b221da010c06f10c21574004897d105e008449080b505f6036407782d905ae043407e80f90b320c640ad84f5030a13a207ec10d05b20bec23b815b07da0c62077c5451209036641780b505f601d406682d9091a03f2066c9cd05f902f60c186bf079102d619480bd12ba0246030891c804301bc44888610aba0024170897d016a00841c08329072e048404880bd89162412055c673072e2cb41c0869107761b1c48e89bd0fc61f6c3a0893d06421a5410e85ad0d422aaa048c8770d2202ac26c884506e603bc0bd80630a22050406680d9146206c404840ab90ee02ac04180bc82430e5c43b83290156020c1c084c5017b2cb41a082c10ce604343488037101e26cc3e4873b12c2052419082630d62167c48280730f021d6c38e818b0cd9008605a8877112220bc17d80e901822cb41a089cd05fa04340df8213007e008418c81210d2202f4422837301de13cc272812f0bfe144205ec0bd0079048628d851d0791030616a835f0a2606543e640b5816a245c060890481e71fb40e940c184761a4444886690eb611b428981b5165a0854109858f123a16f42fd87c912c226f417d802905fa03e400e83f3049219440408551090611ac2d385a304f502d6448835508ea00dc417880f11ba148c2e189050cd2144c59682c10cf203cc3c8879b0f2a1cec15687350f9e187c34d80bd018202d425782c30dea1c1411b8223028d03ce44881ad0a4614ec11d853f0ade0854044855b03260752057c6c7058a2472037c30d00dd021649083710b1901be1668861001225f4109806f05d617644bc801d05ca0382037c55d10c22734042403d82ce1bfc58140098aba09f4170897d10c20ac41528437053e0abc48e887705e605740f0820d040e083c067889101a6245c145803d0f4e002407986430c8a26bc1f585db167a172c0378121015e038c27b837702e204f201ec39f0a620a2c00683ef0332071c01e840f0bb62cf4321864f088a142c17f84df02aa130a0aec86105c20bcc21b839f054a21dc158891d055e09f429782fb02ba055417c889101a6245c2ca828b001a06d439c82170c8a26bc0248b3d0b961e9c2618a5f0d460cbc11a42f98076033a179c437073e0a9443b82b1053e09f4179899f05f6081c17c89170a62241217cc921123a034c0fb8891066e29aa179c921056224742f582a510ee16f421b839f04fa03cc07c8155007a0f9c0f0820705e60be43d384d7122e0c6c0cc844d0c221ecc49e842d0bca0cd40e98b2c87cf03cc4908877123a17dc48b81b507cd17de06981f711220cdc40443e78b2a0a2c10b87390092190c4d787a70a9e297c1f385a70bc917661508aca85c315741708860863304343e1802706310b8617089048ab70e7c194843714750c9648b8891165a0b0401b8607101e2374490832513d2156c29387c9018202d439d89610db2098c0a480f083430d141a181a0864b245c3038921155614fc3cb85fa851719440e3810c83430a04490414d80ea05340d0402b883e00ac145431f863e18dc192416d8ce605b20acc2c102b11216269848484d30b041344549887e15222e9c6c71239164e26d84ca82b30cf40ac455b91222cb44908aab0f71145629a81e30dd10d9e28a835d06cd145641c88ac814f029c2ad41c7838e19c2046c517011a14522c6c6bf081a152c0ba843707850e3e361838e8a9b0274314843900e113c60ba83c880f713440cf86930c6614f403d83df09e10fae2ca83ea8a8b19a41948a490811) (q (ReplayFast.packedGroup 6 0x54435849f0ff203744ee86bb093e1b0c30d81c7051a0064254801504ca1be4166866304b6097c12581c9031e1eb405189bf057601920c7c0b106a2134c2db84950efe134c5118ac5031e215a06ec1cb03b2005406e41d983b2072c0e3828d1346262c2aa41d98396099406a89a28397082c0e581c9002a07645968867002a21ac15586f90722099410581cb01ae02c435d8495120e233c400883d09a616dc1a38abd1332271c076840707be1f6c2838453117a0c9a155c20b03960d4400a81c905560aa43d242ab83921944155420b8df20054169820b10ce181c15782a9037a125415ac31110ad0abe3488b06841700541788b550415072e07f8265093e03840e5828d169d099615681c70236099417782e903920b4c3a38383055e0c443d442af855a071c13282ef03920ba41698554855b00543d242ab8b2227f20ecc2cf03b20b9a154c1c705cd0a062c888fe84d71a14140420b8a5603720bac3cb149a09ac105404d82ea013200cc019009908ee11d84a481830304026421984320132049c09300990a961cc804c82ff05fc026429f8c3a013214dc3b500990016002804c852b1adc026428d92aa0132145c23b0b890a0615a804c84f715e40264277847624da132c55f0099097e56f804c846308c402642418482013208dc11b0099066e11d819a84b72c0402642578dd6013212ac3a30099094e56a804c849b25cc026424b933a0132124c36b0099091e3f7804c846f0cac0264235919a0132119c9a7009908be4c4804c80c7018c026421f8496013210bc29b0099084e126804c8423173c026420f8476178a034c06900990836152804c83a308ec0e8420b84760ada104c23b046501ae035804c840f095402641f984b601320f4c5c9009907862eb804c83b30d9402641b7836e01320e4c1c9009906f60de804c83ab0aa402641d386e601320e5c3790099071e1b6804c83872474249890283832b8402641bf93260eba0dac253009906ce33d8aae824716b42ee860f05120132022c985008a095c0fc81c90bc2091c09184fa8363109c03e41ab85122bba042c329078500c60428030834307342be89fc833315d42f5844f0f3a258407881990d5e18cc33d855707e22b8a0ccc5750bd6114c2278507090e14a4411887303b1063e2bb886683172cb41b3868c830f0054435417587020e2c1e1835f165905763288535030d056e342893e82b31244482415789be13ac35c41558bda2412095c12b0099054e29a83da826b076c3ce83ae8213070402640dd92fa207200cc23b06da255406e86c5026a128c4a9815303920064209841b08321ea427f81090622263a0a9c48105dd04d61b6895509fa073c54b815481bb054c06e813509fa147209ac36d12aa05f40e7813505de07240aa40dd86da255423a8953091e037422883a481bb0db4247895312aa03741b6895312aa0bbc0e48413083213fc24e415386da054c247895312aa120422882ee82a70db41e283cb0656055c4aa86f909fa073c0a980d702ab104c20c84f882a70bbc1258138829f0d641334031871200c20a6c8c91121051e163838b13cd0236132808d04dd04de1a4804c825f168c2b1412189a61a4a088c2ab009904361af804c81fb09bc0d586d480f7134c3bd8793127a02dc264807a81ef0dc40c086bf078903ce1ba804c81e3141457b40ef868619fc59a843f0221038e169841a81b30a3c4f540cd845e2092062c2df017b1c1c41740b585be02be432882e8157162436e409f87520f0204ec0091151026e0fd813705d20b4c00c409989b226a2038c60f00e21832044c6c7078a02241e1409181320f0a047c14f010102260ba8304810b07a42c5855a80e3023c14a406f83de14d42c186e880cf162c28a404d90ee1254437404583f2095c21a81ca802f0d1459187c90faa1f3c3938795002d00e602c8057058e1522016c86112a6188401d82a105dd00a60148323096212d428640298e7e1cec31f87c9095e1a6a010c5f1044e1c543a089e68013218417080090aba00840f2804d005209c4016819d037a082410581c50386245c0228039010901160268861005a06f443b855d00420794014827105be002419b81a100e100e605782c50792103448e832906de11842a6402d8aba218401081e5009a07840eb82e1120a026c59680cf1242024416689050a8a01d4044806f008900a6482804d05be218401081e503ae157400482e112fa20bc04d8b2d0cfe00a4490828104b2033c1b882f902ce245c105803901ee23e41c084d50cb225dc281873708020fdc016891d0ae20f32016c6bd069900a604d8b2d0cfe013416688610aba151404182e10cb20b7c01081e103ae25f4417880f11ba00a40ce81bd038a00ec43b8917013e03dc0d089b50a46170c1c087c90f9e25843d0879500ce28d435885430a0a17d42f880f108220f8436c4029859a151403a85d9012223e426983310f9225840168029137a0116146891c805b024426983310fa61e2c3e7877d0f9225843ce873b0cfe020c40788dd008a21d4016856f0162022c45889490b5218f431c842504c61f042ac409b809a0b34430855d072e0d7407b862a81230cdc1a3808b05dd00b63e7877d0faa1c445158845017e059c016404d90c225f417080090aba0084026830f11f101be44d8b22809b22440f081e503ae20bc062804d1242) (ReplayFast.packedGroup 6 0x159c2f98619001e0af436484ab0c5a03ec00180f507ea082a007c0070d0e1af408285830d4a159c30b85690a6a1a9c25c809504b6003c0b9855309561cdc20c8107019e1c1a007c0070d0e1af42c186a50ace1a9c25f85690ca2078420e85350be608241998619001e2694040401182a20f2a007c07507520f0a003c5830d7a00440038003008e056c007845b0baa111c13c86ab05e617cc217840f00a205cc0f986a50c9219042b440118d7a02b40ad88b7002102b629a86bd012a160c32086850022116c2ea827905860bcc0238387081e1504072829b1435011e04a825c800f025417c89050d7a02542c185ed0bf20fec003845b0baa0fa4311840f020e0bcc2f98047015a1ba40f980cf017902b6324865101590be604a87a6820b1af408242638d7a05341b88104844f0e2c39d896104c6051c21f8327044e1b543d54297829a0dc414b42f38b0a2812175c2c90d5501c62f587c90fa21e744b087730cba2a3c03889da8463047411841b1895201fa0c2c9d714d60b3433181b0825304a40c241b9825213ea070c12901c101b6094806c824b04a40924139827206e209ec13d037104ee09d81b885cb13bc0dc42e189da06e216dc4e1037105c60b881b880c7018c0dc406980d206e206bc0d7037105ee0bd81b882f305e40dc42d986c206e216bc37d03710b261bb81b8858b0dbc0dc40cb819606e2068c0d1037101ae03581b8823f047c0dc411d823a06e2161c6a50d5612f4342842f001e001c00883d4811b050c04642b38066121a015c2b30055066632c8198805319dc0144039868600e2010c68100410a2e1b1828a858319ac309420189aa0802152c0950549023e08c808e82d70dc40b541a586a60692097c57b025d06ae2bb81aa81830e5c06042bb812a235a0dac1bd0369001616d8004834314b40d040938626024a021c0190085088e26f822280fb0b7c03e42b986ba16e2120c01904810ade3348472856b025459d425f8032097a157c80f012a202a155c82f012a20b2154c8dd012a2362048c2cd15ba024417f42238d7e1a1c4f74201817e059c09640dd84c6037419141b5838e08340da418d834e149c11182c9033e0634100824285371934176425f8536005412f88c485371ca400a88c5038e0a6c4ac4141828206e2151c2a3078617cc13a8566854b135426981b912421af4152837702b50a9635e837709ee235a140c8a906221732044c6c70696012c044427988be180a132c14d04c307ec48284970189097e0e3828c84bb0fec4824239893e0c3a117c311115107261a28b2c8137139c0dc401d83920dc404d801d004608bc10682390369054e1b8865102a6263401382e683bb0d741e2411386420c8c114811303b907c604a890480fb0254062831700f9023e17e82ff03e2023a12dc09502b101f603e886484a714942d9853e842707b443040db81b606e2105c41f010107b604a861a83d3025418341dd88161c720edc23d0a0e14e20ecc89f0612215a0a5c095120501c60a5807083a70c2446441cf83a606e2093c1270851072e12488f6834b0a240d285be82fb05f40dcc25d108905ae296800d019e275c0dc80a907b104de1ad8743072504d607981370c020e7410b83c2825f201429685b10c2604bc2fe4117872e07b2082c095060503b60ee86ee81bb045c381826e812b125425480950b5e0c5c06ac07f10ad0256303801510d6127c3fc86f9092a165c06e86c30952232400c88b9071e160404a882701da20f204ac01510d61b0c2cb866f0c8e0e3c45c80190df20374339849f0ff2134c24a816b06de073c596809505d2035442b80d708560d444c8877681db19cc269816706b202fc58189691162164c0768801119e1f243ea87cf0a0e18e43c387db0e221df404c812d08fe108c04384570a3e1da42f885b50b42093c13086b081bb214c09a801510d61b0c329810511920dc406e89350129037606e8898820b0b7c00a886b0952165c0828836826b03742548661106103762d7801510d60c443fd89dc81ab0d041a280c98032232205cc499113d00ae03a844b083e00ac21840a181421bca03ec07f0011019623480b908f5011654f8779129500661328187038e0a3400c80d50192155200cc9a3008a006403e864700ca19ba03ec045030e125406e40458a76061c0e38019093e1be40ec813500fa19fc59682a5008901f609a801903b2186c0e58187092a03fc0e3828d04ca07a42c3859d0bd601f4105819d13ee2cb410987df0eca076c1d74213864e227a105cb0f04e61e4413e896115420f0a0f4c019030e071c5098a150c8e201435282a90a4615c40ce82130a7e0f0c4748790826b1be424f801903b2186c0e58339030e125407f81c7051a099405881e9117219bc32388050552148c2b8819d037a14fc2428791115604d443141e98b0e1674429807d09a612cc0edc89f03b6215a0ecc1870032125407f81c7051a1be41c7811104a6165c0ec83c30cde07a40a8864704f20aa431381c908be06140e78776839716b40e5861b03b3061c0e38019071e04441298597078618a4312815108be0f1c13c41cb8b5a16dc0e58853030e006424a80ff038e0a3413286a50c9a285412b858700fa227a0e5c5b70b5a061c00c8495038e241c352864d04ae0ad20c7ca87087617a41e787bb0f1616a206ec24b11fd019624a82808033)))) (q (q (ReplayFast.packedGroup 6 0x241403080108017002c37c89050016124200fc861058a1884014400b805a127c0168001003e00543d280e500ce07ec0b184a90016053424a88270166232c3fe8017165a062c4fb80d703a20eb404b40b3802a1e94162800101ca15dc33985bb158a025e18889dc8017000407285770512058c2dd8355012e21f418b85210bce002c4134067805a011e254823e805b000400f80e5002a1e9446e880f008e11d40168017165a0b6408580e1029900b602380150f4a1bec03382c50059019e0308000808f0004303801f0d22144440788dd0ce6039400a87a50b7623e426981210f921f3c3e887d312c21e543b9878b008e019c0d385770b8e005c14c8ad3033e0a4c0d58253089e2cb431c85ef104628d41c080b3105e04fc58f808c816705e40ee4067802a1e9402382c501ca00042dd801f0ce623e4090880f11ba218404e80a1120a019c01440ad864e2cb2050c65b0fa21dcc3e787950f9225843ce80010ce603942dd85eb0a4615c43de8a8f0cba183c30680f103b5011e0a6826101a1007e00f86f9002a1e9400f817d12420b2435f82e501ea011c050810706d20a9c22c8439024d02860fd81e70299011e00a87a5003e015409c403d8c2a03e451e86e88037039c2f585230ae2034c00d8882803f00543d28001007a007c0238a9901ca058c2c3880516a1011e00a87a5058a16743108047002a1e9435d8a1501c5007e0728001002a1e9401e80a10b76248402a81fb02c60a2400f882f062227740678aed023209dc0458153075a07bc0c983fb0d3215b41c08b2d0bce19fc0d58a870b561eca050c2c50aee15c454c862100aa182435d8047843603ac02382e880ab0b1454c86211242022c4c682d305ed014614b8920807b0004030875e807723ec05588548037114c227879105061e744b0892f006605bc07883f90eae1d741f883010cf6141c54740118bda25f441780ab10610006000825b0385003e1a182c70716051c07783268003186c4be82ab055e0aa400a87a5001e039404a80510ce6006c1ac84d9000210ac00888f90076058401e8b2d06ba1a6434681ef054100f60728359136a1f5439385c3034e0a1c3e787950e221f244b0873b09b2059c0c6833b016611e405d86d504fe09ba01dc97d05560c44000401189b203943398359085626d43e9878b0f9e1e5404a890502ce170c05f814f1642119431c850315a618b410180e900790006072805100360d644da87d50e221f244b0873b12fa0aac26c81670d22025415782a9002a1e94007809d0cb600ec47c802d06ba2cb41c580b30cfa00e421f812d0176004400085230142159201dc65b01ca014400d8359136a1f4c3c587cf0efa1f5438887c912c21f4426c897d0556059c33985c3055e0aa405f814f040216a426380b70286195c221863900b2015c22b851f0eda1da436c824f03460894076401b812a25f415580150f4a003c162801b007623e406d89d70622058201dc01b001e00543d282c500a219cc07285c3012a04843e787950fb2160c48283fb007605841c380418116275a01dc01b12fa0c4415540118cb60abc1548b2d00220b1c113401b801e00543d282c500a219cc07285c3012a25f415582af0552084c04e802d0cb623e415281210f921f543e787d30e7625843be878b028602dc00d86750053022c4ba82f680370254162802d11f202740728523003600a401d80cb0d1900a6167859b058a02540b882ef165e1014045819705b9006e32d867301ca170c3488b2d00220b1c1c5857f005210fc06e86d7035e0f8c061804100aa006a028c97d055600543d2800f05be07841b882630d7a05cc05681fb062201440b040ad83c200543d283710d7a05cc04a821300120ac433283c3015a05441d48077025105ce15d809502e61a142ef40ef8b3e03ba085c1fb13060312007c14d0216003c0a682610215079e25380c4801f07a400741398012009a085c1ed01a30024012c97d015d007600c8a99037a095c4fb801d158d007e162817901a20ba434682ef05a2074400f80250216050409c84bf13fd07864908095123d00fe0b384d9017e099c4e08b2108fe119422689050a060f741fd862d007e103a0b8c64d0c42022c174408182e202020e4c1ad0cbe214a071c371116e1cbc0b9820f06e20e140c4898d01d6038a0c4c0cb01ae106a0bdc009015d05ce35282bb01360ad201fc0e9007d05864548095114d049e1728141024e04f20adc4ad116e083a0aac1c7005904de00c825f105d041649e81050d39041e16b86a6820b24f43c98b170d2613441ef86770cf204da080c1cf010903ee0b0850712ed03e62d285a30c2903d617282ea815b1a241b4828b0959012e12a804b015903961a88916807f00fc08040e181b61a32042c25502e205ec11b8084810305ec04040ad87860f1410b827081131aec1b88019012a27bc35288b7047606e2028c2cd000d011e16989308057071c0444027894e02ba008c1c91241003e18b82aa8007000c1b8860703e2125c155807d0299001e173898d04ee009c0704003808e02540aa80070d0e1af435384bb0972000c0078011005607c431680f905ea0c141e1402b8d7a160c15181f2802314d4527400f80061af4082818903ce003c0158080801f0ac435e801105621af41e14003800e1af434386a7097212ec3528415020a06242c1825b012a) (ReplayFast.packedGroup 6 0x40e789d680370a04003c47500220016002849b0df223e2002c6f9002a1e9400084a7000a00e449080c5004202d2002c4a7002a1e940008673000a02744308009041a02bc0e38027023606f405880070076136c59683470d361f243ea873b0e22051c10e81b5040e014c21c8023025a01b40af807700ea027a003c005094e002400380ae800b19cc34884a7105e203c46e80e5002a1e9400081fb06221c1c45481c700560b34025891d155615dc00284db017e006c3498b2d120a1f243e786690e761e744b0877d0f2a00cc0cf8285005a0ca41df802f0c5e287a002c4a7105e0c4445481fb0e0e00543d28001000a010c59688dd0ce61a4400a87a502fa00040e780e505be00ac48e8aab009615dc34981050f9e1ecc3ca80470a3600fa024c24114d5010e2628b2d0d2200543d2817d0002073c015891d1556010c3c887b1007e011e07285770bd61ef4307827d03fa0f041c081be8087000400a87a5005624742628b2d02fa00fc4b0879d059a00040e780e514da0ebc1c081d70782065409e821f14d500fe166817d039e046424883ad0116050409d80630652072a002c17d039e0b3c021800505c20b6c35c823104820bba002c141027601ac034811d023e1ae400287a6803700543d2839705aa136c000810d01ca086400d80c103ae2414259802c80770004430803b0382053201dc30b105d00e60a68019038e248435f826b02ae08d2013c0150f4a000407285ad0b6e006c013403381ca0ebc0ff84d6805f00cc00081d507820e040d98a3501062a741a3867301ca00bc0898509059603f45144033868e1374267802f953a000404181d507820e040d983d30726043c38f8229063d00b61248183011d00a61cb83bf1041009e0de820d038e0a5404983ca804303cc2c6401d838e006414f828d0541006e36285d2800b1a2c0024017856e1cdc1c08ab480232a6400b80150f4a000410680130ce61a444be80e5101e23e404e8009120a006c30385b70022144409085ed0f920fec4b080b5029a071c08d80b10796013409f81030771006e30d80150f4a00042cd801b029a071c0de823300922b1c173401b8c3625f403e882e8027004c00bc1ed12fa000400c80610aa5004e4908001002a1e94079897d105e0274009830b029a007420b841d0d0a08440dc86a88027002402a80ae802303942918673000216dc2b880710241002e11082250025001e00a801f0f490006003849f000e002c07280010b76004433983590e021f243ea87cf0fa21f4c4b087270e2e1e543b9878b003600840d382890aee0a1c14c8ad3033e22bc0d582430ed6091429085e70bde18c40eb8205005e005c11586f90e321364411808c8043011c003401b8ce60004072800b06b21c043e887730f9e1e543e489610f3a001c2dd85eb0a4615c432c83bd03ee2a3c0198ad702de280429e828f047a108c38988230df1004600386f90672001c00a87a50002006c07281630b0e002c01080110299008600584d5000e00543d28001003603940b184a90aee0a240d385bb06a6031c01087890f6a1c8c30780d908c606942f786cd10262384418882302ce145a00dc0070df2001c00a87a50036161c0058027002300444294027800e006c4028001001603942dd814d0076226440280ab0391006e003800b002a1e9400d814d153212542ce8011120d006e32c80e500360002008ca150111001e18780070ce60004072800b06b21c043e887730f9e1e543ea87270f92203c46e85bb11f200440d382890aee005c50e8287045a067c0d58243048a094c2f7822b0e361c7436c876f00e6102c08a814508a900460ac809d10c223e400386730002039400583590e021f4c3c587cf0efa1f54373880f11ba16ec050858b007e1732003c30f002a1e94490802706e200440fd800b0002181c01486bf0446001c5968689059e11f4256815b071a0c5403a8133024a09dc1764007924200543d280290002181c0138011001607ec00388a9063a26e435f8371030205d407b400786e20b342538006805300543d28921004e0dc40008011051203940d381fb001616ec1398029165a0b3c01688a915da001c08b8728805b009c0148b2d1242039400881a7000216ec1448273001600543d28311105e24142f682cf0d120dc40ae898b04da04c432a819108de0cb4199839b024900a6008800b002a1e94490802706e207ec01488a9059a25f400340298cfe039400881a7000216ec144827311f2002c2bb880f11ba196c1c585cd150e17bc26a816712ee03ec282818e804f099400840218dc20a72008c30f1242002c00a87a511f2004416f805102b202fc04e865b10c2203c46e80150f4a000407284d502ce241401085ed004e2cb433f838b068603ec4bb850500521c243bc87850402110c0b48039117a1cf43ed83268053196c0b3867f09aa0e2c4bb850501f60d0c39d896100720c9c54e81b304020f3c38587870b51009e1c283710d121f9413682cf02ca1b3c29980a50335008626a8001002a1e941b8809d10c2203c46e80e50b76008459686890fca09b40ce86cf04e62c3c0538283051e1e443cc838112c21b8c22184a08043039400085710a46196c2dd867f07160b1c1a1802100ba06fc4bb8453089e077c41140118012009c430800101ca05340058353013a0afc0d688f9018e0b8c398892d1106)) (q (ReplayFast.packedGroup 6 0x1be40ac8001800212a400388530001001e0008007001e032424a849f11ea209c005823e801f00040078495074d003e11f8001920a125c4828921000e0014000848d105e0b3402a82f1013a23e4005c003017e0d6426c81771606164c3ea87cf0f0e1c443be8099040211fc2128059010e00ea000c00b091a001400380130002203c46e882f115223e45968347017e253c55e85930f921f541ee87870fb61cec388802d0b5208042118059001d002e41788a900130c444304007801612a40058095000e0b1424a861b002a00244834015800600d40c24009858a00c401c849500320eac00489dd1532000c21e838b0316035c3bb40078016214c003800b119212540018355029605dc06a40078016232424a8015000e158200ac01506120c5c40d4015847e002a004c2c50011002e4be8005105e00f44ee8311003d00260098015003a009c3288022800f073c009820d00be085420281e5065202041234005817a07ec0bd40038006061c00186cd0006061c00180050df2025430d8019000e125400b819d002a2a641448041120e135400184a900320094339847106b21c943ea87cf0fa6015c02c805b0e4e1df43c588cf104e20041218a7300ca25242b584670a0e006c00580de800b000c37c88c9000e08e42548495002e1efc0ce800509aa241c1ab816c800f002400382ad0006161c45c8047058a29ac4eb8031007200840c4803e800f000c0c38009000e232425484950ac101061c88002802f005c001400980120ab40018053100a011c1628501006200e420d803f87ae0b0201cc2d301960ba2004c0090952000a004c0031192002403f8002802f00e41ff8060801321b440d8309102d001600182390199000e0018009000a018c2ae400582b224842ae800900060b3402a803d06b2014c11c88f916061f243e78905000a25843be897d07f607bc41787a714e618bc00b403d858a29ac4eb80cb006500264be814d00062a44004403b88ae133400d40258b5a16f402640038006056200ec2c500cd000e2ae801d004a00ec001804f120900762ae804b00922484482823911f2134c454803d007e0d6419887c912c2011c020801d0c2a0d742f380ac807f0b1400ec0410ce608e447c8047120a00fc022801d124e16b401180b10a6d00f64828043007a0132025ca1b009308e447c892109a6011c0fd858b004a000400a8049003e008c596804b0b5a0f7433c8347105e1a6c05f87cf0efa274a033c027005600c4169802f07a9013e01e804480770dc42c58029070a00ac00a82d3005e0f5401d404b808e012c027801503c6008c02983d480930054024403d808e010401e40458bda011c02083fb0a820112000c2b90001018e0b5800080c304bc000405f8212000202ec12300010156125800080a706840004051938a0002006c00d0001013e35a8000809b04ac000404b809e0002024c4c10001011e2968000808b1814000404384f60002020c57d000100fe305800080770e8400040398cce000201bc259000100d61bd8000806701e40004005800a0a42018c991000100be1d88000805b0934000402b93020002014cae90001009e50780008047153c0004021839a000200ec1bb0001006e00283e4802b071400040138b2a0002008c5910001001e0188000800b14ec000c001000e004c47c80191192001400883170029004e24f85cd00260004156801d029a0c5c24f80088027001c0028001002623e4008889d0032074a009c01b000a0084009806102c1008600d814d06161c3200dc2ad0002006409b822f02a9005631a88248027009c454400780360254542800508ea001c0098001003600644648317003600543d280010046008435d81350aa5008e072800508ea001c00980010036006446481a90aee008c0638029165a09a4398892d0a8e00dc3968961153a110419f873b02921ccc3c586e30d0619fc26a8045088605a420883090fe100a623a80150f4a006c01086bb000200644648005000e004c0bf83091035008e0028475000e004c000801b0032232418b8001002a1e9400d802302021aec0104023800a11d400380130002006c00c88c9062e008c00d80278172206a011c001003600644648475000a001c18480128043006c00380348037006c2e68005120a03fc0008475002a1e94003892101e6004c0fd802b029a033c5768241036e02a4051875b056e09d40fa839f0c5a112425c80290469001e00080070042006446483170042268c2548021855a25f400284d30ce60394000882f004202fc01180270c0e00b434b85930faa1f3c3c387110efa16a4100847f010e115c3b886ed07c6017a016c00100360084482833706ae0d1c0a68b2d072e0adc024402792fa20bc0028021017e134c0728905003619a4011880f11ba001c3398691000224742888aab062e15dc09f807b029a18bc23387870fb6071c0a18169012222f440340218002073c01080850035008600081cf000a25f4417880f11ba001c0fd84d30ce61a4407285110222006c0168707120a0084058808b004606dc017808300c607e42d6807b0f3e1e1c3ed8026805f19a41668329081207ac56e402d8002073c4be800701ca15cc015814d008201bc1d6402b84c2001a013c9050c0e203c46e800501ca01bc291865902860acc2f885f507f9008e002867301ca17041ef8acc8043) (q (ReplayFast.packedGroup 2 0x1c1b8872f13de014445b84c50df2094454c861b0aea17ac02e87b10f761e2c40088cf03321464413850f02ce026a003c0051192000435d8495002222e40ec81b1000b241424b8005105e00041b88007006e033c018802100662414001868f076d001e454800900020dc40098029005600bc56340018002) (ReplayFast.packedGroup 0 0x55a000c000800d000a025435d84a9092a))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h43 h58 h60 h63 h64 h92 h100 h108 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3923 u43 43),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z977,(R u108 (R u100 Z1849 100) 108),(R Z2856 u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4021,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,(R u108 Z2156 108),(R u57 Z3123 57)⟩,⟨⟨(R Z568 u44 44),(R Z4142 u43 43),(R Z568 u44 44),(R Z568 u44 44)⟩,(R Z1391 u92 92),Z2381,Z3439⟩,⟨Z803,Z1553,Z2678,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3947,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1027,Z1905,Z2900⟩,⟨⟨(R u1 Z396 1),Z4043,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1215,(R u108 (R u100 Z2264 100) 108),Z3200⟩,⟨⟨Z638,(R Z4165 u60 60),Z638,Z638⟩,Z1469,Z2488,Z3528⟩,⟨Z869,Z1590,Z2722,Z3787⟩⟩,⟨⟨⟨Z152,Z3975,Z152,Z152⟩,Z1091,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121)⟩,⟨⟨Z454,Z4074,Z454,Z454⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3307⟩,⟨Z704,Z1507,(R Z2565 u58 58),Z3596⟩,⟨Z903,(R Z1653 u92 92),Z2770,Z3854⟩⟩,⟨⟨⟨Z285,(R Z3996 u60 60),Z285,Z285⟩,(R u7 Z1143 7),Z2057,(R u121 Z3028 121)⟩,⟨⟨Z488,Z4099,Z488,Z488⟩,(R u28 Z1299 28),Z2359,Z3333⟩,⟨Z765,Z1529,Z2632,Z3663⟩,⟨Z945,Z1731,Z2799,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,(R u100 Z1854 100),Z2869⟩,⟨⟨(R u7 Z340 7),Z4027,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1195,Z2222,(R u121 Z3138 121)⟩,⟨⟨(R u108 Z587 108),Z4147,(R u108 Z587 108),(R u108 Z587 108)⟩,(R u28 Z1396 28),(R u63 Z2398 63),Z3451⟩,⟨Z810,(R u63 Z1563 63),Z2682,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3953,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1046 u5 5),(R u37 Z1909 37),Z2911⟩,⟨⟨(R u65 Z422 65),(R Z4047 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1222,(R u108 (R u100 Z2269 100) 108),(R Z3209 u122 122)⟩,⟨Z652,Z1489,(R u57 Z2499 57),Z3545⟩,⟨Z879,(R Z1605 u127 127),(R u101 Z2740 101),Z3809⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3980,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1111,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121)⟩,⟨⟨Z469,Z4084,Z469,Z469⟩,(R u57 Z1253 57),Z2332,(R Z3311 u127 127)⟩,⟨(R u7 Z720 7),Z1512,Z2580,Z3614⟩,⟨Z907,(R Z1657 u92 92),Z2783,Z3873⟩⟩,⟨⟨⟨Z290,Z4001,Z290,Z290⟩,(R u71 Z1161 71),(R u57 Z2074 57),(R u121 Z3041 121)⟩,⟨⟨Z493,(R Z4117 u43 43),Z493,Z493⟩,(R (R Z1337 u92 92) u122 122),Z2367,Z3351⟩,⟨Z773,Z1533,Z2644,Z3689⟩,⟨Z952,(R u100 Z1751 100),(R u63 Z2808 63),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3934 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1006,(R u37 (R Z1888 u5 5) 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z361 71),(R Z4031 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1200,(R u108 (R u100 Z2254 100) 108),Z3158⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R u28 Z1402 28),Z2435,Z3458⟩,⟨(R u65 Z843 65),(R u63 Z1571 63),(R u100 Z2687 100),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1058,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,Z1226,(R u37 Z2285 37),(R (R u63 Z3233 63) u64 64)⟩,⟨Z682,Z1497,(R u121 Z2523 121),Z3568⟩,⟨Z891,(R u28 Z1612 28),Z2758,Z3826⟩⟩,⟨⟨⟨Z188,Z3984,Z188,Z188⟩,Z1121,Z2026,(R u121 Z2943 121)⟩,⟨⟨Z478,(R Z4088 u43 43),Z478,Z478⟩,(R u121 Z1270 121),Z2340,(R Z3315 u127 127)⟩,⟨(R u71 Z739 71),Z1516,(R Z2592 u122 122),Z3619⟩,⟨Z913,(R u37 (R u1 Z1677 1) 37),Z2790,Z3877⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4010,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z3105⟩,⟨⟨Z529,(R Z4127 u60 60),Z529,Z529⟩,Z1341,Z2372,Z3384⟩,⟨Z787,Z1539,Z2648,Z3696⟩,⟨Z961,Z1755,(R u63 Z2817 63),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3942,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1021 u92 92),(R u101 Z1898 101),Z2889⟩,⟨⟨(R u71 Z368 71),Z4037,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1209,(R u108 Z2259 108),(R Z3182 u64 64)⟩,⟨⟨(R Z625 u5 5),Z4158,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u28 Z1411 28),(R (R Z2461 u44 44) u64 64),Z3519⟩,⟨(R u65 Z851 65),Z1581,Z2691,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3964,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z447,Z4069,Z447,Z447⟩,Z1232,(R u101 Z2304 101),Z3301⟩,⟨Z699,Z1503,Z2537,Z3585⟩,⟨Z897,(R Z1630 u64 64),Z2765,Z3830⟩⟩,⟨⟨⟨Z264,Z3992,Z264,Z264⟩,Z1127,(R u100 Z2048 100),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z484,Z4095,Z484,Z484⟩,(R u121 Z1277 121),Z2345,Z3322⟩,⟨(R u71 Z746 71),Z1520,Z2616,Z3645⟩,⟨Z924,(R u101 (R u65 Z1703 65) 101),Z2795,Z3881⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4015,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R (R Z2138 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨Z538,(R Z4137 u60 60),Z538,Z538⟩,Z1387,Z2376,Z3425⟩,⟨Z796,Z1543,Z2674,Z3707⟩,⟨Z969,(R (R Z1787 u36 36) u43 43),Z2833,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3924 u43 43),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z990 28),(R u100 Z1850 100),(R Z2857 u127 127)⟩,⟨⟨Z334,Z4024,Z334,Z334⟩,Z1186,(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨⟨Z573,(R Z4143 u43 43),Z573,Z573⟩,(R Z1392 u92 92),Z2382,Z3443⟩,⟨Z804,(R u63 Z1557 63),(R u100 Z2679 100),Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3950,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1028,(R u37 Z1906 37),Z2906⟩,⟨⟨(R u65 Z415 65),Z4044,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1217,(R u108 Z2265 108),Z3204⟩,⟨Z644,Z1470,(R u57 Z2490 57),Z3530⟩,⟨Z871,Z1591,(R u101 Z2729 101),Z3789⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3976,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1098,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121)⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,(R u57 Z1244 57),Z2325,Z3308⟩,⟨(R u7 Z713 7),Z1508,(R Z2566 u58 58),Z3604⟩,⟨Z904,(R Z1654 u92 92),Z2771,Z3861⟩⟩,⟨⟨⟨Z287,Z3997,Z287,Z287⟩,(R u7 Z1145 7),Z2061,(R u121 Z3029 121)⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,(R Z1313 u58 58),Z2361,Z3337⟩,⟨Z768,Z1530,Z2641,Z3665⟩,⟨Z947,Z1732,Z2802,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3931,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1000,(R u108 (R u100 Z1861 100) 108),Z2875⟩,⟨⟨(R u7 Z341 7),Z4028,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1196,(R u108 Z2250 108),(R u121 Z3149 121)⟩,⟨⟨(R Z593 u92 92),Z4148,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u28 Z1397 28),Z2412,Z3452⟩,⟨Z811,(R u63 Z1566 63),(R u100 Z2683 100),Z3762⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3954,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1049 u5 5),(R u37 Z1912 37),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z424 65),Z4048,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1223,(R u108 Z2272 108),(R Z3210 u122 122)⟩,⟨Z675,Z1494,(R u57 Z2503 57),Z3550⟩,⟨Z880,Z1606,Z2748,Z3820⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3981,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1114,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121)⟩,⟨⟨Z472,Z4085,Z472,Z472⟩,(R u57 Z1254 57),Z2335,(R Z3312 u127 127)⟩,⟨(R u7 Z725 7),Z1513,(R Z2588 u122 122),Z3615⟩,⟨Z908,(R Z1658 u92 92),Z2784,Z3874⟩⟩,⟨⟨⟨Z293,Z4004,Z293,Z293⟩,(R u71 Z1163 71),(R Z2086 u43 43),(R u108 Z3084 108)⟩,⟨⟨(R Z519 u43 43),Z4121,(R Z519 u43 43),(R Z519 u43 43)⟩,(R (R Z1338 u92 92) u122 122),Z2369,Z3372⟩,⟨Z774,Z1534,Z2645,Z3690⟩,⟨Z954,(R u100 Z1752 100),(R u63 Z2811 63),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3935,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1017 u92 92),(R u101 Z1890 101),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4032,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1201,(R u108 Z2255 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R u28 Z1405 28),Z2437,Z3477⟩,⟨(R u65 Z845 65),(R u63 Z1572 63),Z2688,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3960,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1072 u69 69),(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨Z441,(R Z4057 u43 43),Z441,Z441⟩,Z1227,(R u37 Z2287 37),(R (R u63 Z3234 63) u64 64)⟩,⟨Z685,Z1498,(R u121 Z2525 121),Z3569⟩,⟨Z892,(R u28 Z1617 28),Z2760,Z3827⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,Z1123,Z2031,(R u121 Z2944 121)⟩,⟨⟨Z479,Z4090,Z479,Z479⟩,(R u121 Z1271 121),Z2341,Z3318⟩,⟨(R u71 Z740 71),Z1517,(R Z2593 u122 122),Z3620⟩,⟨Z914,(R u37 (R u1 Z1678 1) 37),Z2792,Z3878⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4011,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1171 71),Z2112,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z531,Z4129,Z531,Z531⟩,Z1381,Z2373,Z3385⟩,⟨Z790,Z1540,Z2651,Z3701⟩,⟨Z964,Z1758,(R u63 Z2821 63),Z3906⟩⟩⟩,⟨⟨⟨⟨Z61,Z3943,Z61,Z61⟩,(R Z1022 u92 92),(R u101 Z1899 101),Z2894⟩,⟨⟨(R u71 Z369 71),Z4040,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1210,(R u108 (R u100 Z2260 100) 108),(R Z3183 u58 58)⟩,⟨⟨Z628,(R Z4159 u60 60),Z628,Z628⟩,(R (R u28 Z1416 28) u60 60),(R u108 Z2473 108),Z3521⟩,⟨Z859,Z1582,(R u100 Z2692 100),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3965,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,Z1957,(R u57 Z2927 57)⟩,⟨⟨Z451,(R Z4071 u43 43),Z451,Z451⟩,Z1233,(R u101 Z2307 101),Z3303⟩,⟨Z701,Z1504,Z2541,Z3589⟩,⟨Z899,Z1636,Z2766,Z3831⟩⟩,⟨⟨⟨Z267,Z3993,Z267,Z267⟩,Z1128,(R u100 Z2049 100),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z485,Z4096,Z485,Z485⟩,(R u121 Z1279 121),Z2348,Z3323⟩,⟨(R u71 Z748 71),Z1521,Z2618,Z3647⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2796,Z3882⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4017,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1177,(R (R Z2140 u44 44) u58 58),(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z540,Z4138,Z540,Z540⟩,(R Z1388 u92 92),Z2377,Z3433⟩,⟨Z798,Z1544,Z2675,Z3708⟩,⟨Z970,(R u100 Z1799 100),Z2836,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3926,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,(R u108 (R u100 Z1852 100) 108),(R Z2858 u127 127)⟩,⟨⟨(R u7 Z337 7),Z4025,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1189,(R u108 Z2205 108),(R u121 Z3136 121)⟩,⟨⟨Z574,(R (R Z4144 u43 43) u60 60),Z574,Z574⟩,Z1393,(R u63 Z2385 63),Z3445⟩,⟨Z806,(R u63 Z1560 63),Z2680,Z3758⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1030,(R u37 Z1907 37),Z2907⟩,⟨⟨(R u65 Z418 65),Z4045,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1219,(R u108 (R u100 Z2266 100) 108),(R Z3206 u122 122)⟩,⟨(R Z647 u69 69),Z1471,(R u57 Z2493 57),Z3531⟩,⟨Z875,(R Z1603 u127 127),(R u101 Z2732 101),Z3801⟩⟩,⟨⟨⟨Z179,(R Z3977 u60 60),Z179,Z179⟩,Z1102,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z456,(R Z4076 u60 60),Z456,Z456⟩,(R u57 Z1245 57),Z2329,Z3309⟩,⟨(R u7 Z714 7),Z1509,(R Z2567 u58 58),Z3611⟩,⟨Z905,(R Z1655 u92 92),Z2772,Z3866⟩⟩,⟨⟨⟨Z288,Z3999,Z288,Z288⟩,(R u7 Z1149 7),Z2064,(R u121 Z3039 121)⟩,⟨⟨Z490,Z4115,Z490,Z490⟩,Z1331,Z2362,Z3338⟩,⟨Z770,Z1531,Z2642,Z3668⟩,⟨Z948,(R Z1735 u36 36),Z2803,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1002,(R u108 (R u100 Z1862 100) 108),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z343 7),Z4029,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1197,(R u108 (R u100 Z2251 100) 108),(R u121 Z3150 121)⟩,⟨⟨Z599,Z4149,Z599,Z599⟩,(R u28 Z1399 28),(R Z2432 u127 127),Z3454⟩,⟨Z833,(R u63 Z1568 63),(R u100 Z2685 100),Z3763⟩⟩,⟨⟨⟨Z87,Z3956,Z87,Z87⟩,Z1051,(R u101 Z1934 101),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z428 65),Z4050,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1224,(R u37 Z2278 37),(R u63 Z3231 63)⟩,⟨Z678,Z1495,(R u121 Z2516 121),Z3563⟩,⟨Z882,(R u28 Z1607 28),Z2753,Z3823⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3982,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1115,Z2011,(R u121 Z2941 121)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,(R u121 Z1265 121),Z2336,(R Z3313 u127 127)⟩,⟨(R u71 Z733 71),Z1514,(R Z2589 u122 122),Z3616⟩,⟨Z910,(R u37 (R u1 Z1666 1) 37),Z2786,Z3875⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4008,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u108 Z3095 108)⟩,⟨⟨Z522,Z4125,Z522,Z522⟩,(R Z1339 u122 122),Z2370,Z3380⟩,⟨Z776,Z1537,Z2646,Z3691⟩,⟨Z956,(R u100 Z1753 100),Z2813,Z3903⟩⟩⟩,⟨⟨⟨⟨Z35,Z3936,Z35,Z35⟩,(R Z1018 u92 92),(R u101 Z1891 101),Z2887⟩,⟨⟨(R u71 Z365 71),Z4034,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1203,(R u108 (R u100 Z2257 100) 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z612,Z4154,Z612,Z612⟩,(R u28 Z1406 28),(R (R Z2456 u44 44) u64 64),Z3483⟩,⟨(R u65 Z847 65),Z1574,(R u100 Z2689 100),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1073 u69 69),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨Z443,(R Z4062 u60 60),Z443,Z443⟩,Z1228,(R u37 Z2294 37),(R (R u63 Z3235 63) u64 64)⟩,⟨Z691,Z1499,(R u121 Z2529 121),Z3570⟩,⟨Z894,(R u28 Z1618 28),Z2762,Z3828⟩⟩,⟨⟨⟨Z259,Z3990,Z259,Z259⟩,Z1124,(R Z2033 u36 36),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z480,Z4091,Z480,Z480⟩,(R u121 Z1274 121),Z2342,Z3319⟩,⟨(R u71 Z742 71),Z1518,Z2594,Z3635⟩,⟨Z915,(R u101 (R u65 Z1692 65) 101),Z2793,Z3879⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4012,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),Z2117,(R u57 Z3110 57)⟩,⟨⟨Z532,(R Z4132 u43 43),Z532,Z532⟩,Z1384,Z2374,Z3388⟩,⟨Z794,Z1541,Z2654,Z3703⟩,⟨Z966,Z1763,(R u63 Z2824 63),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3945,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,(R u101 Z1901 101),Z2896⟩,⟨⟨Z386,Z4041,Z386,Z386⟩,Z1212,(R u108 Z2261 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z631,(R Z4162 u60 60),Z631,Z631⟩,Z1447,(R u108 Z2474 108),Z3524⟩,⟨Z864,Z1584,(R u100 Z2693 100),Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3972 u43 43),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1077,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z452,Z4072,Z452,Z452⟩,Z1235,(R u101 Z2310 101),Z3305⟩,⟨Z702,Z1505,(R Z2562 u58 58),Z3591⟩,⟨Z901,Z1641,Z2768,Z3833⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3994,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),(R u100 Z2055 100),(R u57 Z3014 57)⟩,⟨⟨Z486,(R Z4097 u60 60),Z486,Z486⟩,(R u121 Z1280 121),Z2349,Z3327⟩,⟨(R u71 Z749 71),Z1527,Z2619,Z3651⟩,⟨Z928,Z1712,Z2797,Z3883⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4018,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1182,(R Z2142 u58 58),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z541,(R Z4140 u43 43),Z541,Z541⟩,(R Z1389 u92 92),Z2378,Z3434⟩,⟨Z800,Z1545,(R u100 Z2676 100),Z3710⟩,⟨Z971,Z1817,Z2839,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3928,(R u65 Z23 65),(R u65 Z23 65)⟩,Z997,(R u108 (R u100 Z1853 100) 108),Z2859⟩,⟨⟨(R u7 Z338 7),(R Z4026 u43 43),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1194,Z2211,(R u121 Z3137 121)⟩,⟨⟨(R u108 Z576 108),(R Z4145 u43 43),(R u108 Z576 108),(R u108 Z576 108)⟩,(R u28 Z1395 28),(R u63 Z2392 63),Z3447⟩,⟨Z807,(R u63 Z1562 63),(R u100 Z2681 100),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3952 u43 43),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1032,(R u37 Z1908 37),Z2910⟩,⟨⟨(R u65 Z421 65),Z4046,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1220,(R u108 (R u100 Z2267 100) 108),(R Z3207 u122 122)⟩,⟨(R Z651 u69 69),Z1472,(R u57 Z2497 57),Z3534⟩,⟨Z877,(R Z1604 u127 127),(R u101 Z2736 101),Z3806⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3978,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1109,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z459,Z4077,Z459,Z459⟩,(R u57 Z1248 57),Z2330,Z3310⟩,⟨(R u7 Z719 7),Z1510,Z2574,Z3613⟩,⟨Z906,Z1656,Z2781,Z3868⟩⟩,⟨⟨⟨Z289,Z4000,Z289,Z289⟩,(R u71 Z1158 71),(R u57 Z2070 57),(R u121 Z3040 121)⟩,⟨⟨Z492,(R Z4116 u43 43),Z492,Z492⟩,(R (R Z1336 u92 92) u122 122),Z2365,Z3339⟩,⟨Z771,Z1532,Z2643,Z3670⟩,⟨Z950,(R u100 Z1750 100),Z2806,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3933 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,(R u100 Z1867 100),(R Z2881 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4030,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1198,(R u108 Z2252 108),(R Z3155 u127 127)⟩,⟨⟨Z602,(R Z4150 u60 60),Z602,Z602⟩,(R u28 Z1400 28),(R Z2433 u127 127),Z3455⟩,⟨(R u65 Z840 65),(R u63 Z1569 63),Z2686,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1054,(R u101 Z1936 101),(R u57 Z2921 57)⟩,⟨⟨Z436,Z4052,Z436,Z436⟩,Z1225,(R u37 Z2281 37),(R (R u63 Z3232 63) u64 64)⟩,⟨Z679,Z1496,(R u121 Z2519 121),Z3566⟩,⟨Z883,(R u28 Z1611 28),Z2754,Z3825⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3983,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1119,Z2025,(R u121 Z2942 121)⟩,⟨⟨Z476,(R Z4087 u43 43),Z476,Z476⟩,(R u121 Z1268 121),Z2339,(R Z3314 u127 127)⟩,⟨(R u71 Z736 71),Z1515,(R Z2591 u122 122),Z3618⟩,⟨Z911,(R u37 (R u1 Z1672 1) 37),Z2788,Z3876⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4009 u43 43),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R u121 Z2102 121),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z525,(R Z4126 u60 60),Z525,Z525⟩,(R (R Z1340 u92 92) u122 122),Z2371,Z3382⟩,⟨Z777,Z1538,Z2647,Z3694⟩,⟨Z958,(R u100 Z1754 100),(R u63 Z2815 63),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3940,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1020 u92 92),(R u101 Z1892 101),Z2888⟩,⟨⟨(R u71 Z366 71),Z4035,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1205,(R u108 (R u100 Z2258 100) 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4155 u60 60),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1408 28),(R (R Z2458 u44 44) u64 64),Z3515⟩,⟨(R u65 Z849 65),Z1580,(R u100 Z2690 100),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3963,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1074 u69 69),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨Z444,Z4066,Z444,Z444⟩,Z1231,Z2299,(R (R u63 Z3236 63) u64 64)⟩,⟨Z695,Z1500,(R u121 Z2532 121),Z3583⟩,⟨Z895,(R u28 Z1623 28),Z2764,Z3829⟩⟩,⟨⟨⟨Z261,(R Z3991 u43 43),Z261,Z261⟩,Z1126,(R Z2034 u36 36),Z2999⟩,⟨⟨Z483,Z4092,Z483,Z483⟩,(R u121 Z1276 121),Z2344,Z3321⟩,⟨(R u71 Z745 71),Z1519,Z2615,Z3644⟩,⟨Z917,(R u101 (R u65 Z1698 65) 101),Z2794,Z3880⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4014 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),Z2126,(R u57 Z3111 57)⟩,⟨⟨Z535,Z4135,Z535,Z535⟩,Z1385,Z2375,Z3390⟩,⟨Z795,Z1542,Z2660,Z3706⟩,⟨Z968,Z1765,Z2829,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3946,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1025,(R u101 (R Z1904 u69 69) 101),Z2898⟩,⟨⟨Z387,(R Z4042 u43 43),Z387,Z387⟩,Z1213,(R u108 (R u100 Z2263 100) 108),Z3186⟩,⟨⟨Z635,Z4163,Z635,Z635⟩,Z1468,Z2485,Z3525⟩,⟨Z868,Z1585,(R u37 Z2716 37),Z3786⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1079,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z453,Z4073,Z453,Z453⟩,(R u57 Z1239 57),(R u101 Z2311 101),Z3306⟩,⟨Z703,Z1506,(R Z2563 u58 58),Z3593⟩,⟨Z902,Z1642,Z2769,Z3837⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3995,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),(R u100 Z2056 100),(R u121 Z3027 121)⟩,⟨⟨Z487,(R Z4098 u60 60),Z487,Z487⟩,Z1288,Z2358,Z3328⟩,⟨Z758,Z1528,Z2620,Z3661⟩,⟨Z935,Z1729,Z2798,Z3884⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4019,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1183,(R (R Z2143 u44 44) u58 58),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z546,(R Z4141 u43 43),Z546,Z546⟩,(R Z1390 u92 92),Z2379,Z3437⟩,⟨Z801,Z1551,Z2677,Z3713⟩,⟨(R u28 Z975 28),(R u108 (R u100 Z1846 100) 108),(R Z2853 u127 127),Z3922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
