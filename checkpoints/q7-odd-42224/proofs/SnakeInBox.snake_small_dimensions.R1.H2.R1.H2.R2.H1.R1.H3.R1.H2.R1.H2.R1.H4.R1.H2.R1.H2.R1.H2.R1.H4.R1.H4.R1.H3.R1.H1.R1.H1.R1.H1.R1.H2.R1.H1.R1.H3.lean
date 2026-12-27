import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2294977 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15435874404) (lf 548883) (lf 548883)) (lf 16040452267) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 1433759) (lf 12752216234) (lf 136905372803303) (lf 819207)) (node (lf 972865490711134344) (lf 117111478853765) (lf 1024053) (lf 102266124582956)) (node (lf 55528894308389) (lf 62128917192721) (lf 3195163) (lf 126456722931776))) (node (node (lf 11074084997) (lf 91882494582086001678942224) (lf 139103053652125) (lf 3506535)) (node (lf 14027071633) (lf 33538661785629) (lf 68727060930661) (lf 109961363914776)) (node (lf 121506572230805) (lf 8560262142083443769540) (lf 16980476124) (lf 105565196386356)) (node (lf 88859811084653856798556166) (lf 118761551593620) (lf 3522857) (lf 15436636262))) (node (node (lf 22541666164741) (lf 1482805) (lf 1843297) (lf 3416479)) (node (lf 117108525670547) (lf 106115691405487) (lf 1135039063399170220) (lf 10469531676)) (node (lf 1318945) (lf 1794255) (lf 141303956119745) (lf 109963377180726)) (node (lf 1044931881915941000) (lf 53332287332377) (lf 3391803) (lf 14227767375))) (node (node (lf 24740957888517) (lf 1396149973036613654) (lf 1612349146718330950) (lf 12214255623)) (node (lf 47832446984211) (lf 11806208975238511067168) (lf 13577312605488510992432) (lf 105564391079976)) (node (lf 106113677861009) (lf 15906611405) (lf 3178765) (lf 117660227125306)) (node (lf 90673421238059478307651596) (lf 123709622395033) (lf 3490121) (lf 14227898452)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 139103053766869) (lf 3473761)) (node (lf 1140957193) (lf 35738222026805) (lf 132506789159081) (lf 16107233392)) (node (lf 32437539397651) (lf 98530627489893313900199942) (lf 2040039) (lf 109962706092076)) (node (lf 99517413531813) (lf 123709085524113) (lf 3391773) (lf 13422362691))) (node (node (lf 13221666949) (lf 132503030849705) (lf 9298167940976811278492) (lf 3309935)) (node (lf 10403094675) (lf 4362592315) (lf 59930162339885) (lf 123155503644696)) (node (lf 990878240020267148) (lf 8560262142083443769480) (lf 25636487230) (lf 116560312827956)) (node (lf 8486322024707295297670) (lf 1540282755513507862) (lf 3522861) (lf 2031811))) (node (node (lf 40134926016521) (lf 1482900) (lf 12986944727638820388896) (lf 3441023)) (node (lf 99516071190661) (lf 105015911309487) (lf 7584210991) (lf 116558702215196)) (node (lf 35736342732817) (lf 1925339) (lf 3227907) (lf 117659958689846)) (node (lf 58827831877675) (lf 119311441764553) (lf 3375425) (lf 15034081376))) (node (node (lf 112711552966797) (lf 35737953558569) (lf 1071984270166769830) (lf 12886007872)) (node (lf 7896026205551422750854) (lf 1153027620231053472) (lf 13577312604388730732592) (lf 11274936360)) (node (lf 8265006124671624741008) (lf 647239) (lf 3260687) (lf 131953878499386)) (node (lf 130303739076749) (lf 9150593986187843141784) (lf 3178833) (lf 138552693194836)))) (node (node (node (node (lf 1335431) (lf 138554572243056) (lf 1335431) (lf 1335431)) (lf 26941055115281) (lf 139103322218709) (lf 3375461)) (node (lf 5435957257) (lf 33539064504349) (lf 1117024664621220008) (lf 85772107743256)) (node (lf 120409073885339) (lf 1646665) (lf 1892535) (lf 123156845821996)) (node (lf 1368103) (lf 8855446076609906966672) (lf 3211559) (lf 14227767363))) (node (node (lf 188423) (lf 106114751766673) (lf 6510338139) (lf 3457393)) (node (lf 46730922074131) (lf 34638576148527) (lf 139104396091597) (lf 16644243480)) (node (lf 10805829787) (lf 745551) (lf 141304224751857) (lf 126455917625396)) (node (lf 89464347826474012186542088) (lf 1777753) (lf 3473717) (lf 116561655005256))) (node (node (lf 92919001325701) (lf 1499191) (lf 123709622460577) (lf 10201653272)) (node (lf 117110136348821) (lf 1581121) (lf 110620845065368920025317422) (lf 126454307012636)) (node (lf 53330676293649) (lf 5436448781) (lf 3449251) (lf 131953610063926)) (node (lf 102815948431523) (lf 136903762043033) (lf 3506497) (lf 16107044943))) (node (node (lf 647215) (lf 35737953542169) (lf 57731273498665) (lf 13422362631)) (node (lf 84628054252200188107210772) (lf 581699) (lf 141303419347121) (lf 123156577386536)) (node (lf 11476967587) (lf 1695943) (lf 3358995) (lf 13087801408)) (node (lf 1062944631225090188) (lf 14967070875) (lf 3391829) (lf 131955757547606)))) (node (node (node (lf 873787397950718084) (lf 35737416572945) (lf 139103322218653) (lf 3359079)) (node (lf 10805715081) (lf 68723839311925) (lf 15906726059) (lf 100065759117336)) (node (lf 85835946946058649289785356) (lf 99135754527527676485877768) (lf 2072701) (lf 16644407340)) (node (lf 56628540153895) (lf 121510599237781) (lf 3375401) (lf 15033983072))) (node (node (lf 1237127) (lf 132504104607913) (lf 6376054815) (lf 3252619)) (node (lf 46730922074117) (lf 4228341791) (lf 1135039063399416012) (lf 98966515908636)) (node (lf 14966579355) (lf 1695949) (lf 141304224686273) (lf 102266795671606)) (node (lf 1044931881915957412) (lf 53332287348809) (lf 3473719) (lf 126457259802696))) (node (node (lf 6198790635083801870468) (lf 1396149973103861798) (lf 9445746397715736690848) (lf 11275395112)) (node (lf 30238247673875) (lf 96716463925156082222497824) (lf 1974385) (lf 94569274638376)) (node (lf 106113677893785) (lf 15906513101) (lf 3383707) (lf 13087752250)) (node (lf 1417261) (lf 136903762026697) (lf 3342663) (lf 16912449615))) (node (node (lf 1433745) (lf 34638576050203) (lf 62129454227529) (lf 14227767303)) (node (lf 88520954912905) (lf 46734412161093) (lf 9445818464106941382832) (lf 16644374568)) (node (lf 55528357404707) (lf 53331750395977) (lf 3424537) (lf 116561118134336)) (node (lf 7449468967) (lf 53332555816989) (lf 3424599) (lf 126458870415456))))) (node (node (node (node (node (lf 548899) (lf 16107044964) (lf 548899) (lf 548899)) (lf 12819226791) (lf 123709890978005) (lf 3375457)) (node (lf 1695903) (lf 12752216218) (lf 136904835915977) (lf 1106020)) (node (lf 972865490711117960) (lf 918844288368394372) (lf 827477) (lf 105564659515436)) (node (lf 55528088969221) (lf 101553310987325458780586000) (lf 3244315) (lf 131954281152576))) (node (node (lf 13221568645) (lf 106114751783085) (lf 9298167940976811344076) (lf 3539303)) (node (lf 14027202705) (lf 95509714816837451367415836) (lf 62129722662957) (lf 13892780056)) (node (lf 121506840682645) (lf 7969930299079227113608) (lf 140754468831452) (lf 13087703092)) (node (lf 88859811120685952352403462) (lf 120960574849172) (lf 3309867) (lf 16107044931))) (node (node (lf 40134925950981) (lf 33538661720085) (lf 53332690051161) (lf 3359103)) (node (lf 117110136283283) (lf 106115691405471) (lf 1957999) (lf 13087506460)) (node (lf 53330676293663) (lf 1925327) (lf 141303419248833) (lf 12214460470)) (node (lf 1400875) (lf 48933972287513) (lf 3522875) (lf 14228774996))) (node (node (lf 42334217805837) (lf 35737953558581) (lf 1612349146718330918) (lf 12214919222)) (node (lf 84023517546408279781031942) (lf 11806208974138999439392) (lf 111225344864161882050265136) (lf 11274838056)) (node (lf 123708011454617) (lf 14832738445) (lf 3162383) (lf 123157785346106)) (node (lf 90673421238059478307602444) (lf 136904298930329) (lf 3195211) (lf 126458065109076)))) (node (node (node (node (lf 1335429) (lf 16644882534) (lf 1335429) (lf 1335429)) (lf 35737416622121) (lf 121510733455517) (lf 3490145)) (node (lf 5435957261) (lf 35738222026797) (lf 136904835670185) (lf 2031623)) (node (lf 10404368998033204142098) (lf 98531217785703672605851654) (lf 2040023) (lf 13892943916)) (node (lf 99517145063557) (lf 132506252353681) (lf 3440925) (lf 13423370312))) (node (node (lf 13221798021) (lf 132504104607919) (lf 9298167940976408625308) (lf 3375473)) (node (lf 84672462880915) (lf 4362592311) (lf 139104396091627) (lf 10201366552)) (node (lf 990879889489035404) (lf 8560262142083443753096) (lf 25636356158) (lf 117659824472116)) (node (lf 1384489) (lf 1540279456911376406) (lf 3178801) (lf 16913031292))) (node (node (lf 40134926082057) (lf 12148048020) (lf 123710025212065) (lf 3473791)) (node (lf 117108257235077) (lf 105015911309471) (lf 7449960551) (lf 117658213859356)) (node (lf 53330676293661) (lf 1053962173398220994) (lf 3252619) (lf 123157516910646)) (node (lf 58827831861283) (lf 136903762043093) (lf 3408193) (lf 819279))) (node (node (lf 918820095555379332) (lf 35737953558553) (lf 1908841) (lf 1597447)) (node (lf 1253401) (lf 140750441808032) (lf 132507192107217) (lf 13892911144)) (node (lf 2886000675) (lf 778319) (lf 3293455) (lf 16644522042)) (node (lf 792728653582860428) (lf 6376087579) (lf 3211601) (lf 123159664394326)))) (node (node (node (node (lf 1335443) (lf 16913465468) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 123709890928797) (lf 3391845)) (node (lf 5436219409) (lf 33539064438813) (lf 7449960491) (lf 92369177608216)) (node (lf 102815008776339) (lf 44535120437257) (lf 1761463) (lf 11543543852)) (node (lf 30239321546787) (lf 1744981) (lf 3227943) (lf 14228676692))) (node (node (lf 319495) (lf 132504104607917) (lf 6510338135) (lf 3482023)) (node (lf 15944596496389) (lf 34638576148511) (lf 139104396091565) (lf 138548666662936)) (node (lf 10805829783) (lf 876623) (lf 141304224751841) (lf 131953475846196)) (node (lf 89464347826477860678582280) (lf 53332287348821) (lf 3359031) (lf 117661166649416))) (node (node (lf 92919001391241) (lf 34638441930791) (lf 9445746397716005191888) (lf 10469212167)) (node (lf 117110136283269) (lf 35738356260921) (lf 132507192090855) (lf 131951865233436)) (node (lf 106113677910173) (lf 5167947789) (lf 3482023) (lf 16644489270)) (node (lf 129205167038635) (lf 123709622493385) (lf 3522881) (lf 16107823216))) (node (node (lf 9961593105864873607174) (lf 31339638497305) (lf 62129454243913) (lf 13422878792)) (node (lf 84628054252196339615170568) (lf 1614019) (lf 132506789224625) (lf 11275108392)) (node (lf 93469629776035) (lf 1827023) (lf 3211543) (lf 109964048269376)) (node (lf 3288719399) (lf 122060556427418) (lf 3424597) (lf 16644751446)))) (node (node (node (lf 4630585349) (lf 62126769446953) (lf 139103053717709) (lf 3408231)) (node (lf 11879456905) (lf 35738221912093) (lf 130857723322538) (lf 102264782405656)) (node (lf 85837127663781805736280084) (lf 128106595131529) (lf 140754468831452) (lf 138550008840236)) (node (lf 56628540137507) (lf 121510330671253) (lf 3408169) (lf 819267))) (node (node (lf 1368199) (lf 132503030800529) (lf 1008928926708908190) (lf 3449251)) (node (lf 99516071190675) (lf 4228309039) (lf 1135039063399415980) (lf 100066027552796)) (node (lf 12819095703) (lf 1679555) (lf 141304224555201) (lf 105565330604086)) (node (lf 8560081976655523119240) (lf 53332287348761) (lf 3506487) (lf 131954818023496))) (node (node (lf 7379382255801213173892) (lf 1396149973103861782) (lf 9445746396616225063072) (lf 11543085063)) (node (lf 30238650343447) (lf 11806208975238779568176) (lf 62129856946257) (lf 98967321215016)) (node (lf 123705863938201) (lf 14832738501) (lf 3178761) (lf 109963645616186)) (node (lf 90671650296583557193433100) (lf 119311307448473) (lf 3375433) (lf 16913129596))) (node (node (lf 1695889) (lf 1414164371881812010) (lf 62129454227497) (lf 14228185172)) (node (lf 119307817394313) (lf 55531042054213) (lf 9445818463007429755056) (lf 138549740404776)) (node (lf 29140078370853) (lf 62128917192781) (lf 3473689) (lf 117660629778496)) (node (lf 12819243183) (lf 53332555767885) (lf 3490135) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2031716) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 139103322218715) (lf 3408225)) (node (lf 1695919) (lf 104466155389082) (lf 136905372803273) (lf 15436144742)) (node (lf 1269787) (lf 954875284410613892) (lf 827445) (lf 11543273516)) (node (lf 99517145063587) (lf 101553901283135817486237712) (lf 3277083) (lf 16644571200))) (node (node (lf 13221601413) (lf 132503030849709) (lf 8265136760400524181660) (lf 3391851)) (node (lf 1812127763) (lf 1564735) (lf 68727060930605) (lf 116558433779736)) (node (lf 720662262378037388) (lf 8560226109437932765320) (lf 7449862207) (lf 109963242962996)) (node (lf 127005338443943) (lf 1761367) (lf 3391789) (lf 16107724912))) (node (node (lf 22541666230281) (lf 11363464596172608667668) (lf 12986944728738600517664) (lf 3383707)) (node (lf 99516339658901) (lf 106115691372719) (lf 7584211051) (lf 109961632350236)) (node (lf 35736342732825) (lf 1794243) (lf 1157561459784024256) (lf 13893025846)) (node (lf 32438747504683) (lf 53332287234073) (lf 3277117) (lf 14362001487))) (node (node (lf 9887797112474236461060) (lf 31339772813353) (lf 1612345848116068390) (lf 12483354682)) (node (lf 87421443301523) (lf 140750441922736) (lf 13577312605488510795824) (lf 13087604776)) (node (lf 123708011454609) (lf 15906480269) (lf 3211535) (lf 12483067962)) (node (lf 130303739125925) (lf 136903761928345) (lf 3260747) (lf 131955623329876)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 62126769446959) (lf 139103053766813) (lf 3514795)) (node (lf 2214731785) (lf 35738222026781) (lf 1080992019110232232) (lf 2031751)) (node (lf 102815008792731) (lf 7896134315035445444742) (lf 2039991) (lf 116559775957036)) (node (lf 99517413499013) (lf 8265082710607389065360) (lf 3522845) (lf 647235))) (node (node (lf 1105927) (lf 106114751766697) (lf 1826911) (lf 3408241)) (node (lf 1220629) (lf 4362592303) (lf 132507057873069) (lf 126454038577176)) (node (lf 1302559) (lf 647245) (lf 210014103650366) (lf 123157382692916)) (node (lf 89464347826477860678582308) (lf 12617996333166656798742) (lf 3309873) (lf 13422420040))) (node (node (lf 79791760533807327459983364) (lf 12148048020) (lf 123709890961569) (lf 3506559)) (node (lf 117110136316053) (lf 864796144030826654) (lf 7449960495) (lf 123155772080156)) (node (lf 53328528744465) (lf 5436448837) (lf 3285391) (lf 12214632502)) (node (lf 10994736874783114616866) (lf 119311441764505) (lf 3440961) (lf 1695844))) (node (node (lf 647185) (lf 31339772715033) (lf 62129454243941) (lf 1105987)) (node (lf 31337759301641) (lf 1597507) (lf 141303419347177) (lf 116559507521576)) (node (lf 1306066984232058915) (lf 909391) (lf 3326223) (lf 138550948364346)) (node (lf 1062946280693907620) (lf 14967087323) (lf 3342673) (lf 14362116182)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 139103322218701) (lf 3506533)) (node (lf 82209907429036952849055752) (lf 35738221977645) (lf 1630363545496281130) (lf 94568200896536)) (node (lf 981871590655615122) (lf 99135754527527676485877828) (lf 17249018073) (lf 126455380754476)) (node (lf 30239724216359) (lf 6241820693) (lf 3260711) (lf 14362001475))) (node (node (lf 581639) (lf 132503030833297) (lf 6510338079) (lf 3506545)) (node (lf 29139004497941) (lf 4228341815) (lf 132507057627309) (lf 92369446043676)) (node (lf 12819112095) (lf 876611) (lf 141304224751809) (lf 16644472884)) (node (lf 89464347826477860678565896) (lf 48934106603593) (lf 3408183) (lf 123158724870216))) (node (node (lf 110512261177481) (lf 34638441930775) (lf 9445746397716005191840) (lf 10470088732)) (node (lf 7822122132367603810436) (lf 35738356228145) (lf 1080995317913600174) (lf 16644276252)) (node (lf 106113677910169) (lf 14027432133) (lf 3522821) (lf 138550679928886)) (node (lf 129205167022243) (lf 136904298930389) (lf 3547567) (lf 2031695))) (node (node (lf 1187975) (lf 35737953443865) (lf 62129454243881) (lf 647175)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 9445818464107210014896) (lf 126455112319016)) (node (lf 1351717) (lf 1958095) (lf 3375385) (lf 12885549120)) (node (lf 7449485359) (lf 1810525) (lf 3539285) (lf 138552827412566)))) (node (node (node (lf 78582687194285503361908741) (lf 62125695639569) (lf 121510330736797) (lf 3424615)) (node (lf 14026940553) (lf 68723839311917) (lf 1941613) (lf 105563317338136)) (node (lf 85837127663781805736280076) (lf 119311039013001) (lf 17181941996) (lf 100067638165556)) (node (lf 56628540203047) (lf 120960776315076) (lf 3424553) (lf 1597540))) (node (node (lf 1630343) (lf 132504104607889) (lf 1008928926440472734) (lf 3187075)) (node (lf 117108257235091) (lf 4228309023) (lf 1080994218401956012) (lf 102265050841116)) (node (lf 14966579351) (lf 1794253) (lf 141303956250849) (lf 12214362166)) (node (lf 1044928033423917192) (lf 48934106505241) (lf 3522871) (lf 16644636744))) (node (node (lf 7379454313395251101828) (lf 1396146674501730326) (lf 13134568226422339960868) (lf 11543830572)) (node (lf 47830836387863) (lf 11806208975238779568160) (lf 62129856716849) (lf 100066832859176)) (node (lf 106113677893777) (lf 15906480325) (lf 3227913) (lf 13893058618)) (node (lf 90673421238059478307651620) (lf 136903762026649) (lf 3424585) (lf 117661971955796))) (node (node (lf 1302663) (lf 1414164371881811994) (lf 57731139051561) (lf 14362402902)) (node (lf 972865490711134356) (lf 55530236715013) (lf 1024101) (lf 98967589650476)) (node (lf 24741763391493) (lf 62128917192777) (lf 3490073) (lf 123158187999296)) (node (lf 16040468655) (lf 53332555767837) (lf 3539287) (lf 16644833376))))) (node (node (node (node (node (lf 1106053) (lf 16912449636) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 123709890977949) (lf 3440993)) (node (lf 927837191354318982) (lf 12550750362) (lf 136905372803241) (lf 16107044871)) (node (lf 32437673631771) (lf 56630687899719) (lf 696373) (lf 13087637548)) (node (lf 99517413499043) (lf 132506252353737) (lf 3326235) (lf 138551351017536))) (node (node (lf 11074183301) (lf 106114751783081) (lf 9298167940976811344028) (lf 3285391)) (node (lf 1234000593027235859) (lf 35738356244535) (lf 68726792429613) (lf 117657945423896)) (node (lf 990879889489084564) (lf 8560262138234951729288) (lf 25636487262) (lf 13893009460)) (node (lf 127005875314855) (lf 1540282755513507910) (lf 3440941) (lf 2031683))) (node (node (lf 40133852274697) (lf 1482916) (lf 12986944728738332016672) (lf 3408255)) (node (lf 117108525703317) (lf 106115691372703) (lf 7584211047) (lf 13892812828)) (node (lf 53328528777241) (lf 1925315) (lf 3195139) (lf 116560447045686)) (node (lf 32438613270563) (lf 123709622509781) (lf 3350935) (lf 14362992726))) (node (node (lf 95118293082253) (lf 31339772813337) (lf 13208364209916567142438) (lf 12885426183)) (node (lf 100615582834835) (lf 140750441922720) (lf 13577312605488242360368) (lf 109962437656616)) (node (lf 8264866511433774596240) (lf 663631) (lf 3244303) (lf 126456320278586)) (node (lf 97318390243469) (lf 8265118743802991411352) (lf 3342667) (lf 16644735060)))) (node (node (node (node (lf 1204359) (lf 16644964464) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 123709890928845) (lf 3539297)) (node (lf 3288473609) (lf 68723839311931) (lf 1117020816129196200) (lf 16912539772)) (node (lf 102814874558611) (lf 8486466157489704943750) (lf 1892567) (lf 117659287601196)) (node (lf 774711505958748292) (lf 8855378520966094717072) (lf 3391779) (lf 1695939))) (node (node (lf 73735) (lf 132503030833321) (lf 53332690034775) (lf 3441009)) (node (lf 15944596496403) (lf 4362592287) (lf 139104127639725) (lf 131951596797976)) (node (lf 6375858207) (lf 630851) (lf 210014103650366) (lf 12080414772)) (node (lf 89464347790445215167578120) (lf 999917878962077846) (lf 3391797) (lf 13893173320))) (node (node (lf 79791760605864921497911300) (lf 12148048020) (lf 123709890896033) (lf 3539327)) (node (lf 99516339626117) (lf 860289795624386718) (lf 7449927727) (lf 10469802012)) (node (lf 53330676293657) (lf 6241787981) (lf 3350935) (lf 126456051843126)) (node (lf 102816082665643) (lf 136903762043081) (lf 3473729) (lf 15436734566))) (node (node (lf 647199) (lf 35737953542185) (lf 57731273498697) (lf 1597575)) (node (lf 84628054144109948558278664) (lf 565315) (lf 132507057856689) (lf 117659019165736)) (node (lf 11208532131) (lf 1712335) (lf 3490065) (lf 12885450816)) (node (lf 1062946280693907596) (lf 14832853147) (lf 3375445) (lf 126458199326806)))) (node (node (node (lf 1597603) (lf 62125695672337) (lf 123709890863261) (lf 3539301)) (node (lf 10805715085) (lf 35738221977629) (lf 16040960235) (lf 98966247473176)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 140754200363224) (lf 131952938975276)) (node (lf 56628003282983) (lf 12544200349672429617172) (lf 3309863) (lf 14362894422))) (node (node (lf 1122439) (lf 106114751733905) (lf 6376087639) (lf 3539313)) (node (lf 46731190542357) (lf 4228341807) (lf 139104127393965) (lf 94568469331996)) (node (lf 12819095707) (lf 12175328519692063703106) (lf 141304224686305) (lf 138550545711156)) (node (lf 792726454291169416) (lf 48934106603545) (lf 3424567) (lf 13422592072))) (node (node (lf 110512261243017) (lf 31339772698647) (lf 9445746397716005126304) (lf 11274616839)) (node (lf 1237015) (lf 35737953509409) (lf 1076488969238724782) (lf 138548935098396)) (node (lf 123708011454623) (lf 14832771277) (lf 3547567) (lf 105565599039546)) (node (lf 1053937981860438178) (lf 123709622493337) (lf 3227975) (lf 2031823))) (node (node (lf 1302673) (lf 1531963) (lf 57731273269289) (lf 1695879)) (node (lf 84628054252200188107194376) (lf 1613893) (lf 8892402629997261095088) (lf 131952670539816)) (node (lf 24741763391523) (lf 1712209) (lf 3408153) (lf 13893107776)) (node (lf 7449468971) (lf 53332555817045) (lf 3359063) (lf 15033204832)))) (node (node (node (lf 10000343173) (lf 62126769446929) (lf 139103053717661) (lf 3457383)) (node (lf 11879587985) (lf 68723839311901) (lf 62129722712165) (lf 13087473688)) (node (lf 85837127663781805736230924) (lf 128107132035209) (lf 17181941980) (lf 102266661453876)) (node (lf 88858040197222780681601030) (lf 120960776315028) (lf 3457321) (lf 15435874371))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 1004422578034032798) (lf 3219847)) (node (lf 99516339626131) (lf 106115691405495) (lf 1135037413930401964) (lf 105563585773596)) (node (lf 14966841503) (lf 1925325) (lf 141303956250817) (lf 13087719478)) (node (lf 1044931881915957384) (lf 53332287332425) (lf 3359035) (lf 138551887888456))) (node (node (lf 24740957921293) (lf 11437260579666835849238) (lf 1892455) (lf 12080701492)) (node (lf 47832447000599) (lf 11806208975238779502624) (lf 62129722499121) (lf 102265856147496)) (node (lf 123708011454621) (lf 13758931085) (lf 3326217) (lf 116560715481146)) (node (lf 90673421184014633310388236) (lf 136904298930377) (lf 3457353) (lf 123159530176596))) (node (node (lf 1433735) (lf 1414164371814563866) (lf 62129453998121) (lf 15033491552)) (node (lf 972861642219094152) (lf 117111747322053) (lf 1024085) (lf 100067101294636)) (node (lf 55528357437477) (lf 53331750363153) (lf 3522841) (lf 12885721152)) (node (lf 12819226795) (lf 68725987057693) (lf 3277149) (lf 138553498501216))))))
set_option maxRecDepth 524288 in
private def p2294977 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdc02c405b806e016a1c7c36f071d0e361b7838c87230dbc1c840e9807203a20d4c03b03510c0e1798302887f0dcc21f443d86e610f2187c2f5061d0c3617a830c89af0dd426b4929806e24a207cc03701f123fe09088fe82730dcc09c493b81be0ea22b4c56900e5170e0cc81b08b7f17542e142358c8a16fa112c235044a021a49cc1d105010d8e1b0836303dd24de0e98280887310e421b8564926b01e403b82ce8c4f0dcc1b784588ad3189c2b4493383021c4a498c3ef050524be3b184330ec124ae495892e860b0bcc182492f89f213ec1b08497069524b60ac8163084d0b1616382c5010d24ae17982f50641229611b88a4894b0dd41b784f88857129c2528802884f10ac19e84268abb18e42ae45db874e17dc2ed45f981be051c1d484450aa315442fc451b8962146a07cc099003e03e402c49298132007c07c805a91130d8c03545e7890e222219bc5e7066d249e48382e2924b10241f9492386fe0c62490c60708910c9e1f2848b00ae0c9a48fc82d1231247624283df0a2d246e06d80d90009246606f825a8b570c1c23242238462088c043457f8b5601ca2bcc63b0af1155e2ab857e8b5f09142d780f690430c1c230459f81a209222acc55901be20822a9c5530b3d151e2a381b48b3b18ec2ce4909816e242248bc863089124560da82e10a8f151c2ce4913851a051416e4911843609d402581b501ee243e2cf86330af524361e0814f01e1242e1df82fb072d24260a3890887870f0c484c04b01ed05f60be81b48bcb0a2c16d454d866e15342f2457d8c1a15f2483c5470af124160cc8258920701e411882cf05d124062388199035917de32285f691ff02a447ec3ef022923ee0b0823705d123e604f80868a87150c0b1845a91ef0aac16d42298452021a47ac23d0456021a479c4c7086614b226ac21f070213a2100c49709aa081c10082808877131c23a881687e3023c04682e0827304e41f8843a91e30c5c048831491df1cd40c0880483fb08140fe81be8be718ec2f948ed856a096a475c53711410b26164810d010d0b260e782c891d30e1c22c48e78d4a239628186aa8bc7178c19b42c985920a022c0c5810d2d238e44882e291c3143434c47118ffe0a7438848df83a20a1a46ec0c711b7107c1cf410d821a0b2c14148ab858222aa46cc4330a55235e09888cb85060a1c09a88ca91ab122c44648af915e1df2439c4ff0d6505be0df816f03811866439861891a72014468c5050e69233e11481be917322e439a48cd916e1ca4281872e919707fc04348c9807a22ca44ac8950de5231e2638462918b1bec461c4fd0de523060c3824c917f061c12345898c82162245ec35d06b6146a45dc3e3110522e628387e6916f141428387e0916b140c40248b38a12142c18748b18a0e1c82457c8830f0d0d960b183e3020107b617982f5064d07ae0f581ed06ca01aa456c505100922ae161808691530dbc1b88328914f0f94440458d8aae1632452c227010d184e32086129147061412348a18966147244fc329064e0d5418245518aa2181a44ec6db1137141437948998736116a2c0c5050d5515ce2b9863f0b01225e2e585a58c82169244ac5030dd9224e05d8248906720cc3094891848a207c2e5488f90661622446c3e50a2d222e1ec848b111314c428b47938f260062443c387065122161ef888287c30f941f087fc910714cc28b48818a6a145a43fc67b0f86021a3acc7590cca006243ec80510f7142c3f64879847206fa43bc0cd07b603fa43ac7210e6e14d439a45958c4e1652417c199105d213e42a86028f731ee43d885030f6d209e21983a8903720ac2cc47b98a161ecc3dc88570d411ee63dc86730f5e1e2c286874101be092406886c510361b9c3db826d09fa1efc42785170a12147c28e848d0956209a427c0ad07620f543da814701e2213c2ba45bd8b7a0ea42ab85fc90e71914315487181e216ce2d986450ae9159603983370aca18fc2f1486f869210a2436c2f7074121ae209839e90d30f544324867883e147a432c411073d1ee63dc87bf09fa1eda417c82f05b5218e2e8860b8c1a182a430c4e10a4e217e42a862a9073030c12446439072190a422c4330ba7174c422852a8c3b18ec30e485d8aae16f242dc3fd0296111242cc0ab020a09f242bc0cd049121563228642907f09d417047b98f6e1ef429a87730a661ed429887bb0a061ec428287250f16215435085090a1614343dc87b30e82131c1dd843301be0aac41f852890ab0f74066839f0742106c181802b049d214e069824e9037091c12480c31035214630e863b0c91213e219884d8ab217dc1d4484b898e1382424c4330889211e0a282e2908b155c32748438866037c295825b108319242dbc63b0b6d20fe1d4883d8c9220ee31d85f8907319142e445af8b5e19042bb455b80e6013c2b1863d0ab51766068824c8adb17642a7c0730a9e15b241bc3ff088920d60568248906719042e548318c8a1862417c259105b1724415c6450b65152e0048013031d151e31d85cc800b001403985470c7e15922a4c0050a961522414c5570ba5209e204841b069517c632085f0904b0e2c11d84f89047044414348218b66096a40fc6410b5d16ae2b1863d0b5520760c48246903706140c58018903305c40eb8347868e006240bc19908c510be1fc842f08892056131826b0d2d) (ReplayFast.packedGroup 6 0x277e01483028167010405980f693bb05fc4a5c901129616624edc477033209a4232862310ba24124ecc0cd049926ae2bc860685330a6414e829f0e3e1c0435e8247030e26ac12449d78a7e27424eac4330a4d274e13689c693a308cc175445b8a7a0e1c1ef845a878709d405b8145078522ce459825c939f1adc4ab85e0937b1b4406789bc939b1aec0678638939702fc12648478436211a4e4c26d04ea1cea4e3c2b510852716420891893871c94241873093830ad44dfc9051082251a4dec6d1017e18324ddc0cf017e18923cdc4cd0a511a063e5879b0d0215924cac2eb132a0b9a0bec1770a9201040be49b9821609f20bbc177032606b2490c2591242096a4dbc7db002e003400a863e936b053c16e465d8f8619724d9c4b3096e26c63e98017001a005400c496190061f342588017001a25824d7c4b3100526b6109821b0e0526ae05f80cf0eb126a614689a782960b724d2c3f70889268e018802f01e926861a7834d072d0d9e1b3836b088d267e48284d0812b0534022821d0702025215cc43505710ade15b84c90a51266e375899a92f3192c2b58460921b23b42d9890c8b2b033c1f5c18d049d0a9e06f843312f1068615382dd0b9220ac11a885511da096413d827d133214ac29480d901b607e40b583eb021606842ca8584933b0a2c146824704921b6435a8027017e22fc2f1499b801a005c00a85e293330aa44a3499781da0eaa4cac2c711e925ce48887e88b2725cc27341a38b26068a4c9c4c70a4d127e262849f09c10ae615c852a90c311d426388609323131c4a3898f90be13820f0c1c303c1263628687468cbb003432e498b8552244a4c4c2eb05ce0b1c111495b8eee256a4a2c00d128924ce0bd8932930f172442a852c930b0ab415785549307172442a89808aef02dc1fe857706e9242e28186ce8aef15dc2f8890a93030aa446c495f8e4e257a384c7090d8a22fc05f85c692ff053c0a286cc92fb1d1400b800d002a18e24bdc503100525e61e0890d075225de2fb857492eb140c3b249738c1618d24b8c0bf0c6525be293896d907a0e9a4b5c3f707f60cda4b4c2a905b6190c4a3c4c70a510bc62aa85d705e1250626387708b4700344a3427f801a25020e6c0730ad2168c2c281cd021609fa4b3c8b50fcd259621884350ac90ace022814d01ed0ac6025847f036909e613680f701e2011448440a785660ac42aa81e303ba018413c81c70a92242405341b1808206c24b1c21100be078a4a9c70b0e2e12c4006895292c300542fd495f802e0054006863092bb23243bc495b802e0054006863292b306542648259108214a2314c18d048d1346294827f03ee124c039862909a1255e05f824892ab142c3f84953802a005c2f0495182ea091a4a7c5090e6125362818712929720ac48245e5841e17924a4c905103606b2337c2b504da19bc4764947802e00543ac4945802e00543004943920a1dc232ec0170cb924860ca89209283005c00a863a927f14d4299877c9257071400249218326242248dc5090f01244628188069193140c3bf48b38b76227e2c783aa8f5715e449047a9842613a2317c4e90b3a18ba3d2c5030e991e8628586ca8f3b142c38747998ed61e5e28587608f27142440647238e461adc14586bc8f1f140c379478b8a1e202a3b8c5090a161fba39fc5090da11c8e146829b0e011c1e0e3827a8cdf19bc484819304b11b9628486ac8d8701dc11f469f8a6a147a33fc5090fc519ee0bf81b48cdf065412c466d8dd21b8c0024113821e0a0a072c0e5022602aa335c6b503021b3a32ec0150c49073e0e781d10616021a32ac07d113d19161b888c880331a2400c46418cfe190231fc68f0c7d18f6328863c8c771a3431d46398cc618e2319c6690c6518c632f86308c4b19ec3c9461f8cfa1892306c6850c3d180632a860c8bf71a0c30045e38cb217ea2f0c65d0bc5171e33985e0869719dc1a5402d805a171a17ac03d05e90bb633682ec8bbf0dc4459430f86e20c3a186c37106190c2e33b85de85e30da4178430986d20c22178c2f106150c261788308869719bc1a54017802e0d2a006c00d0695005600a834a80331e9400c46418f32006231fc7ab003118f634f80188c771ea400c46398e7e0062319c771003118c639180188c4b1e5c00c461f8f420062306c6c3003118063ce80188bf71b9400c45e38e0e00622f0c78b0031177e3c780188b8f19ac00c4345868a006217ac2f500310bb6176801886770cec00c42f385e600622c3c5c70b0d157e2e3855e80e7180403945938c72164a2ebc6390bad175631f85e28ac718f42b1401d8baa00722d0c5d50b4116a62ea85a88bbb18ec2ee44958c8212520b6c64102d9170632085c0812b183404a458f8c1a17ea2b8c60d0bc115be31986308ad718cc30f45678c66177a053c645014d1256312849482db163c0b640a78ae2029a04ac56f012901ce2b580728ac7158c03945558ace01ca00ec55500391296252892a921300c448d490388fe244246bc07712050dd61df890884030dd4100489f8106235a0f6c1ed113d156e017855a927b0edc49d48c985ea23220d1c0330345067e019819e834300cc0d0438586ce0e12268c36d09a1013e017804e809b00bc026430b806a0c2a184c03506110e0e1b3838281c700c4071491d8a7a2472459c2f51165017601b805c80b3)) (q (ReplayFast.packedGroup 6 0x21f42458209038206e451f82d505ae09c41358a351472092c530875114ba145c18e8a5a94c3143410a881d0dfd2976286891d0a621d2c3aa843309fe213c3a383ff01a21aea51fc50d091608240e081b9147e2974530853f0ea2099c123873294c314242868517063a091c52d8a5f8ea2099c3994a5d8a12122c0e081b90f06296418e851514b713ec27c8205092e135a52cc5e71445295e27e877e947f142c286887d0412122c0dc8191147e1cec3bd80df14ae0f7c4418a2294af142c3bd85090f021df449d877e947f21f424582090372064451f83d9048e233251fc48b043a28fa527c3fd0bf129363aa8a4989fe1d1a51fc50b0a12143451f874f0e921d2c524874c947f22041338a3f149a295c5274a4d8a16293252bc50901be24ec528c4fd101924ee21984c708c624ec3104a3f848e1cba43ec209091606e40c883b1147e14242858a4b14a21dfc43e821d07761fda528c3b10a16294c510821d14a1295615a826094a70ec428b8881127e0eec3bd4a51949a0eec527c4fd0ffd293627e87f49497145c34e86a70d5a1aac10e853f0d521abc524c4c7148f2754428846388da118a522c3b1148608743bc869d076e1dea521ca43148a1f7c1dd87dc948b0f041db87ea94871a9435483b30d4d290639082670d3928fe470850d048e28e251ec75509fa1d3251dc4fd0d5528e640a871c946f1bfc10a8750946b1434285874904d61a9a470c27104c623824dcc585137103f60a78275143d017602e8100803f03f400f8100946728c437082630db928c613782650e7528be0118304945b1f7c515c5030fed28a63978a2789fa1cda512c6ab09fa1aca511c77f144313f43c3494589fa1b5a363c6c712891d6618383b908661d624f0c3c70822278247cc26b11ed04c609888f889631f5c25884ab04fd287e02583c501ed05ce0ff820302e528760418085059d0fe61fc84310889286e081813301fd286621084b10a41285e0ae8153010d0236048808d088d2856125801f00b5213606f884c941b053c17149e388da2642321c02100b515ee32189b4843b150428b4195860e0eb20a6c14d043a03d4274856f0af5064e0ca8193000922ce17b839c894b037c1de88b288b7278c23243ed833228344a3405987be14f41c383210652008c02c80990136116c22c83ed0949284e42e89189423053c46c80f5141f155c327484f8a56213c2224a0d9082097a505c0df060e0eaa435c0d110d5282642a894688cf131c23347ab8f5603da264c4c9098a1592503c8550a55241e16e890701e9281601f81be906f051c41b49ed82ea27b2233c94710a2119a501c551074d231e23688c69043131c41049ff81a20e7a4f9c52b107a0eb2276c51f09da14824f7c9fb075927a61be844690e321c412d48298c1e181c414886305c525d626e85289277163c1d448638b3a15e407b824303691586431844680cb158c2b0806489cb0b844f384e48b270e040a8821f0b26111a497c0d704b503160628248924f19244a348e990ba096a44cc409073d217e42789d4907f0eec4da884d0b9120be242888c8f33217c479479790c60b823b6c2e10c8623ca3aec37d0eb91dae25184e08ec7102428f475d877e11223adc14f107d1d6623086210b1e0e9a36fc15d046e0baa332c20f13b9177e134821b055620ba1e1c2750436051449383c28b4727fc4f985a313de030c06987588b471dac3b685df08d61d7436f89ef0b4614c429a87690eae086c4ba875f0cca1d6c24187650ece1414263871f01a2033445f86bd0e461a6c38082750946211c4f384e08ccb25d43af85a30a6a1d5c29987630a621da43ae86df13de02b43b285050e3e033434d8525878a09d429245a393fe27cc2d1876913de0334332869a8b471d94281875f0a3a12ac2d1851e8bbf27bc2ef869b13fe03344f945df8ed6177c33287688a4b053c10d804b06fa11fc07b857b0af215bc2e6860709ce0b8429284468ec30ea44bb80f08ccb1d7436f850d0a12142c39c87670ec209b406f860988ea0664263825d13c6118a2efc5df0eba1b7c304850d0a12142c39c87670ec209b406f8199127609743ad85bb07be163c49746098bbe27a428687390eba1b7c4f780ad0a12142c3b387610332037c12e893b0b761d6c2be858f01e20ea44978141085a14f447445df8eba27bc33283b10f321d6c3b587970ebe18243b4850b0bbe1d841dd87630a7a0e1c194832101f222624f4c75d0dbe09b44f446098c1227ce38f85050ec918263cb875f076227bc06886bd0c121db63b684fd0ec91826286873911021d5c0a2875d0dbe0aac3044797876e1e5a3ccc3bd0f311d764f787650a0a140c38f875f018627cc12345a38eba10242d14a01828e03c24ffc9750ebd276e18389da93fb241441682e093cb11d410d84c713c927ee2c7862093f309a415589be93ef20ac155891885b3173416c49f5882214cc28f498f931e27524f9c18b030a1d624f8c18b049d27be3b2850504921c7a304c21b04ea0b842e488550a12251c3b345678ace18224f6c27504360ac24f5c4ab0a3927a6286873892770664459c3071165151e2a382e28b47106c2d1492f8ec224bc49d4299851e0a6216fc2df09d2279e2b785ce845308ec11449e583320aac17084630ad6173a2b6c8310875065e2318461032e15b418449e38ad616e24f0c39d073e) (ReplayFast.packedGroup 6 0x9ac3be49bb8e8e09ac3bc40ed81da0eb216fc14f06fa0b7a4b8c30701be27bc230435b87420e7c1ad830291c31d54135878689431dcc1358740843b1cb4138877c8383186427040559376087402a88e10a1a29040e082670942142c3a444a184ce12842838a048943122c1ec85171102142429f87550e9e297c250874c838326ec10e850d148228e447080550916142c53081c10e520f6428b85090a7e21d43988a5f0e5e1286250898e838313fc43a84ff0a121cc439b871d086624f441d86490bee180c4ea84c7038208e452f48e18a1a26ec10e848b12e22384520498f88da131c4c749bb843a1602457c2ad099e14a210ec21d04921aac4518247031618f4061885f8a061a9228ac4a113c50876286821d0a2a091c0c5818514e51e6627e85fa8a2b13fc10e42d3819e27c210eca5905a6217c26c80550916145410e879911020f7c4dd4799843a2074245850b14a614243bd87790f021c0c06f83d9098e22bc3bf846d1276128c129879909c126ee24585350a3e220412482470a3a0f640c2818906c226ec441c88309790876284850b09161fd43f48787101a037c1ec84c70a2e08745248807077611b449d825311e6192c2b784e10946207438d45158a2a2442470c3df043917e615a88d88a2b122c169850b0726291452c885f0a2a145c47082468a2b0e4c28484d90a160f7c28a8a87145629a42fc4a878a3e0924123851d004e06140c483610c3e12f44ab8883869210922fcc0df08660ea441d86490bf209241238527030a131c4de485f8a16122c39d87490eaa14d44408a5d07b20f7c3a3874b028e217a169c26b05a614343a38247030a062c41c863885a7142c53d826b05a6220a542c4ff0ea9220e245850d0e960f7c4418a3c950713f43aa42d38a1a0b4a540c5fb017e1b3a2c6c2a5109d0b4e219814f076e09ac52e80b707fa1114307884f0b1a0a9416982a90236168c082828294bb1aec4ab8247049206144e6485f88660edc284874f14d2131c42f844494b3122c52c8a5d0a2e0f6428688e704d6292a534c3f50a3d29762458a590a2e0f644ae848b0a2e0f6452e897b0fc9297624585170a12143411c8247030a29740df831d09f213ec24b84d7040e0b9252ec1a904060b9252cca5d146a2a0429f84ff14d20f6452c4a8194ba28d453fc4fd1005297653f8a5d0d5e14c43594a5d94fe09ac2868a5d0ea129fe27e86ab04d629f6286874c80ab143402a4a7b8a061fb253cc5030fbd29de27f87e0946f1dfc10a8712946b28d429f8535102128d63c185310f0d205629e85410f05197e404853f0f010b5e3bd853f0fe1069e16a887480ab20540d380551472197c16b88748cbf20540d38055148214d4133875505af069c16ac50109fa1cba0d3c48b0412154440a81a7030a062c0c4865f14ee0b5416b826b146e1d1c48e83d90e9628d453783bb08660fd44274a778cbe069c0c5818500aa29cc53a88390c6614d431f4a758ef214d43f44a7381de13f441c85fa94e318cc29f801894df0e7c1ce80c305e529b627e87f68cbf069c0c48055102a122c1c98a6d0cbe13fc470c3930a1629144708441043a22ba32fc26b146e14c432f875494db069c0c48055102a0ec41ef83cf09fe23841358a3714bb14c43aa48e1872629244b985350ef614d439d843311c2293c35f4a49927e1ffa51bc26b146d28163a382670e5125c639682670e95197e1358a488aa300dc01d81be857f0afc172405580aa122c28b83d904c313fc077c4fd0fc10156245851707b22054536826b12ba29b42a881a7102a122c28b83d907be082428689730a1201540c2818b03120b94124897101aa147405482c1050e12640eb405584ce122c28b83cf07be0f641d8865f0e521cac52e872d0d72037c2198055016e051c1d485a30bfa0ad42ab885d04c203bc0c88a0494db122c28b83d90a1a292e3d28746947f141c38e497185ca24d4175813502cd15460d388150916145c1ec82090a1a25cc2a88971148206140c58249017e18e24b8c48b0a2e0f7c3a583cf0e9210cc1d8851f05ca0bac1fa82a50282213a2a8c1a7102a122c28b83d9079e0824286897304d6099c470851f05d6048c124872b01be122c28b851f05d6048c12483cf0e560f7c39683b108660ea42a881c091c329040c2818b12e209220e0c48b0a2e0ec40e04815834e23842868699144a14d4298869d0d5e205410a81890d292386245851707b2239a02ac2e511560b0402a887d837e09560b781a88383147c17583f5028211120d3c209091606e40c8887d147e070435781a70a2e0f7c1e786a90d4e143434c85090d5a131c35584631276187412a864911e51a4640a8698834f28fc34883d90d4a069c29a8872834f28fc34883df0d52122c104850b0d4e07040dc81910d3a0b5447086ad034e1a64123881491c31abc2638a4b11e51a4651f850b03821abc104848b03720644348869d042a238434a881d0d2d292e325856b08c61aaa348c2d10a12122c52541c1947e21f42458209038206e448e86a914da14fc298869d0d660b5416b8a35086613fc42786a507ea0ffc1ec869111c227fc34b4a6d8916145c18e850914b529ae3be853f0ff529a63bc853f0fc9299e1fe884e94cb037c15a8a5514c7210446c4a618e92099c3954a5d8e4e099c3a24a419472290439d4a3984e228e251fc5090a1a))) (q (q (ReplayFast.packedGroup 6 0xd0447084ac84cb099448244ad89fa12b2552c7d306822a944708a9d09592a9655286ea9153015c4544aa586860ce425f87d306820d0c4b08aa50a3e1f5c55085e7154f09241cc85030f852a6e47f824883af0d040428343153e23844b081d702e22a6a552c5310fad2a8e15589dc954314143934a9f8fb62a7627e87cc95371414123872695331c8454bc5050efd2a563938a938a0a1f32548c7c3151f140c3e64a8d8a662a2e20c851e94bf140c3864a418a061f8a36fca530a0a185a30ac8010c2a1fda18ac6df11560c52518c46d1097128c10a884a92e71dec021877280d301a427e8973117e1cba4b9c50100d107c6132875283a328c439082690e390446282873680d30444520806914be25ca034c1d100d207c40c38a411199068e0d1898480d301a449c4a899026140439a4a61900a13f44094a4194b629845204a87900214143984a838a022042539c5010e650cae195832309060c3a535c73304361b6a24dc9e505562a0a164c6f104361fea0f4c2b106fa18ba0b9c4d9143211e4379406983a20044088806900ce005c4558287026e0b241668173040e07a424d476d84361db2534c77d0f061dcc17d878094c3044420f852114bf12dc257801694b7061c2ec4a598fee294e282872c949f13f437d4a498a021cba522ca451492200423a8802949311c423d8808948b1bcc37b846d0de9290616a8a258e6e286e28288069433286423d847f0f6d2866401847d0f752856280878691c702d40a288e2924714741b0851e809301244914a0b856a0962437c33f10dd237e204841b12f9044608888de940b1e942cf874689eb13e41ac84f483ab07541434a0387c6145a500c23905d527f624c828093e7103428f49f18a3a286420684ab12f92796155874c93c7174c4da43ff87fe052c21983b9109d0b662ce82d8936f061c0c6863e8cf711f433d44b581ea16cc12f44ad896a12b44db44d383a612b4269849a93770f8c25243f382220fca0a6c0450299068613581a0898309a44f244bb89760cfc26040a78526029a0a6c381029905f6136817c924309b4490486384e6218a41fc433107d25c61de897093670f0452744c986da1322438c26710e1064e019819288730dac21c49af84d227f2486c26b121925961b58964854f09ac153466d8cae19b2410c46d1041265e1da8a0a80b3121402c49538a72147a021c26d008503b607580ec91e323844a9465580ee1952473c81514d5165e2cb86f891c312bc4d9427f935e1c4a072c7d704fd02f605e80e4861f00f418748a18a6222820f6c05703d921f606489f090db121c28b40e9943603a2423c0ad10d920960e982868cd312bc28e464381be0eec500453d831e0932252c4870a7a145a021c1990949001602180048c3703a408046178e4a0bec39546158f6e0bec3f645db8b9a0b822d3c275108d0b06160828702e2075a0bcc179115a169a2d5c5011025169e0bc87348b2f09cc39a45918a061de2186c03d061913ae2818728894f10cc4f444a188be12320e3c49d0a3905e6286817883730e4c466417981d606e4250805502f2071a250c73504ce1d4a21bc5050e990c5617282e7044e285a0dcc1b90e3a09b436d41b984ce09cc36e419f8de61cbc132874c82f31424285817905f62982076c02100aa128407685090c3608140cf89e305f606e20cfc4730a16281441086210ae2163c28189bb062a0f54459819e862b1044321419f860e0ef4239819e85f711cc26387588373142c50240ed8ea209ac3c14021804203b429881b90a1a238427e820484a7213c21987ec847720dc1838a02845f043c094422988de16aa0dec18b10a506e60768531144903b6010848700aa145c0dc8209047608bc28684eb0a16239c3348229025a20940c881bd02ea06140c580ed0c7a1aac43e883907cd03b6243850b0a12145c2508a050c36081412986ff0c7203b417d8839137503b6243873b0b22142430d820508de142c50283070a2e0ec421b8461099603b4254845d0c2e18542d4857103c60d4418a44378c4215c42c7819f932e0c5a076c4870e76164439e87430a12186c102846f0a16281418380330a2e0ec40d584cf086e067c076816b0b4e077424e84a70a3a1d522c8c29b14b903b62ee883b11e20c5c21c80ec886f16442cb85d500e610dc2ed88f084a70c1c1d880df04a6140c4dd83d513c610cc4f946698cd2198c135865091cf1ddc351826b0e89209624380210a1a142c284851700aa209435586a10d4e1ab434e869908de0c1c15584650c3a192446c86a910fb0f5442f482587621284502861b060e0814237850308ca26ec31083d50b1e278c348c433074d06f650a81bc8c8713f447041b98a1206e2275ca410d221a720dcc4870a2e06e41ea80210a1a239c4dd8503040b1dfc135874c8373121c02a850d0371008624380550a7e08e428b85090a1a00840dcc1b909ea13e41ac838d00f2190a0dcc4eb09f6209403c82050371209626b833f071a190e04e887c89d7125c27584d714b601e40dcc1fd0c8606e202dc4f509f20d64050838c804308e452281b9037e008402d8079104a0e2c26b849709f5291611c8a5b08a20e2c17482030352002c02d816e94731b3c0678a808c371e04135874e838f1d04133872482f31cc4133874e82db066c0e3817908ca05b430d4a058ef609ac3a449e38e96) (ReplayFast.packedGroup 6 0x39e05d80e701fd2a2628688d28267147c28e89fd0265295e28187e68e632a443984a138a0a1fda4f7ca5714690e9e18383b9074d216e1d9885a92d3242c36445ab8a0a16aa477c22907720c1c4f745ab8a02201a063c50d018d159628288028ac31b4436982fb0d8910be10d896884df10242b042458a22202a063c7fd018e1e120b4c34f085e1592063c967048a1be42d182a902d2033406387350daa144c13788a90fe505a612488cb07261cd41378169151109164b388ef019a031c37c87350daa09bc0a58297048a16aa477c24911a5207e219884e82d3168c154881f022e05a42e488551302229628987f2903f1f9c28c8373073d091639a80ad114a172c40f88ef0489229628c8a1311492a4e1b886c8934b10c44d24a13852a284a548c6170e65185630a88028dbf1fb436f87f0951f06140c5864094cf06140c58632948f06140c58624943b06140c5861e915f14a445784cb12c9232e28688ca941f052c53348cb919622d44e048cb941e232c39a4a178daa0f743644a0f8a1a22b20b4c14b13520b740b4871e8d6f283c35b86fd05361ae235bca17052e1ada50bc295041e0b6a509c20f05c5283e16d82dd041e052c35b49e78fea187c14e818d0e1d0bc61b482f0930b15544c2820b05c1277e28f8521096615120a1c1430889270642b87e6936702ec064863a932b13f4402498987fe1fa24c1c5030bf5240e46d88f581de1fa246dc4ff1221232e1ee88cc91570aa4454c9831351229638c881305ba0b8c152821b126e16f41b7488d8962148241ec185031618ea414c24b03160d6a3edc8a304921f6c123481981a2236a3e6c41b001a005c3e647db804e18ea3ebc16102aa021a3e9c3cd11b91f3600a863c8d7b003400a80170bf50efe20780e485130a241d983bf0f650a263ee83b90f6105a60b4829705121af2148c00f000e18320b4c75705221afa099c40d08420392094c41b0f99025e09381290266025c0b447cf801a005400b861e8f9b005400680170c811f2600a8017001a18323e3c51f1246102407247c38fbe106436447af8a3e12bc206865c8eef085450645618836256a18ac14f0ac20b7203dc07b062901a603d80688e8b01ec452413180f604c2393c07b142d1c2e03d89888dd701ec4ca400d80f6003200ac07b0029088e03d8222802f01ec00b42c580f60b12112c07b04491a8e03d88f48cef01ec465462780f622aa043c07b010d186628f89230a3a2a3420286c7095e1ada014c39d00520e7a2dec409083603922b9c39d073e22f44ef455b813a028c0df40e3890a145a052c0a5021615cc07144ad8a621b4a1b9c7e70daa107c409434f888a0d3c2234371883e102420d86c686df204c38c880f0966148203dc7d7153a1f6c1b7837300f61f242998a8f0f860f542564339932e284c2fe407b80f614243e74159886616f203dc7d306721ddc03d815906e20dbc17d87af0916156c3518055029e18641dd87c307b20ca4286803f0e8a037c15580f5141e23ca30cc15906721ddc3e982fb0f5e156c3518a1d08660aac49e883d11e5156e03d848b07ca22a2273c4e705c10ce654e87db08fe0ce454a447f8a6a14721a1c01b0ab50ce60ac84d900f60d0c19c881d097901ee03d86ea86830c1c1d3407b80f61f5a160c2c10505075e0cc88c6839f12740ef415b829e086c139847f009620a44f4407b80f62a52042c0c9049d020e2708619102d01ee0ad81590a12143428587cf0e8a1f1c263819900f61ddc2a087c913aa192c2b584630f9901ee28687450a121f3c0ac8677010a020c03d82d104d20b344e085a30492091c1418281004e02a40e7881882b705641a0808501060d0c19c8a930e4e291c0eb877702b61b1c2868745059a14243e785df13820a6c14f85a30e161f6c14182810a3e147447f845783ca09320adc50d02b61f2428587c702b2075c3bb821b148e2a4c393874505560c2c06286a28617247c3ad415b83ae1ddc549872706de0dcc28587c70616056c35184570f5e0f7c22981230491115e0ac83bd0282091c1248175015a240a185c36f06e6189c22b83d508321f0c27f87da83af2a440eb836f06e60f542298411153d075e0eb86a30a1a1d1454987270356056426c8085010601ec3e4850b0f8e22343e182471072167c1858167047e0baa446c1ab02b213641a0808500f60d0c19c843313661b1c123895709fe092418587db047e147c09182ea83af14343a28a930e4e291c0ac81d70f92279c3d7888d08d6120c3e787cd098e06642318623048e16844498175035a0c2c109870a948f291c351826d1439291e52387c903ae1ddc28682690e89291e0ac850d0e8a09b4351850b0f8e279c3d7888d09061f343e784c70332291a4f3c50b0f8e056428482fb0f9d139e4f384e683af0f8c0eb4a1d8a1a1d123e9c50b0f8d056654f87d702b21f4c298851c93bb05ec12249a7852e269a482c20f120112fe0cc825e832b10cc0ca430b830e0634185415982b21f5a256c41108a5075e0b1862682b31f3455281d70fa60d0c19c84ad097e2414277850d09021f3c4ee8aa10a621c2c0ac820f05ca1dda4eec083143a2a842768a9b050d05663a2870b02b21ddc1348aa282b31d14298870b0682020c17582e5054a277413686a31126056408a8287143924161a18339097e14c428b85050e4e2a9c28f44ad8fa6)) (q (ReplayFast.packedGroup 6 0x2460a783c105c217242e585cd0ba221542f885790c16050c224878b012220d407b478b878211244d2883506251cfe260885b0dbd0c4e1e089a3098203dc1cb89a105de0c4a36fc437124217fe36c88a10ded073e14085210386073a2b1c24901521f6a193c29b05c6223c08d431386260c9c2b145e98bfe223205ec1430179158e1c285eb0bd217543cd85628d6f10d4427454d803615322ffc40d07e516ae0c2818b0c7915fe4fc86ac8abf0144472401d808200722a6c3c1072e112407b809113420c4c1c2804f09cf157c2f643278a520c9c29541bb8b921734415857904b203dc0c8803f037512b62568986899b037c48144ad88ea139a051c5d10c16172442a834f01461112200c3f507fa12b428f42218afe08821bdc3fb06f61122193c4350991098e2108255896e148205ec78b0a51028e05184010bfe15342958529086a13342b440a3886214aa028c0bd00a20954051872c84ab014450940a3914621f4449864080a302f4131873f04c61c8450a826304aa02f402885ab0ef60c9c1ee85090bce19140518a688b57142c193c78504c7095442b8263145216ac131c255017a0144131832707ba14242f386450a16028c3988561819a20a2193c263017a1adc39a426384aa02f40288241115a0f7428485e70c8a142c05183270556098c3d28561134e172442a88d90556098c4d385c910aa179c3f789470fe115861ee85e70a12158436f47a587ba237236fc3dd0bce142436f87ee864f1d3c17fc7510e920bec3a040a387ba015e02b848b064e0ca417f80a284ab1e9405e80851199028e1c88079014609542ad47a59192259c05e87a50766141c42288a3112621f444448458a161caa3d2c7a50556259c05e88cd1146224c43e88450c02283c21988898a16187a422c89311460b4c4c14143886a050a3c5c2e1089207d4039415182a20b840498448810b228c4498625148e021239fc8a3112621f431946b7914626cc124452d943a093a260c36d06d614b2129c185031618e20a5c14b05360b7205ec253017a130442b872c898302f45094253817a28b2125c58f074d02f612980bd0982215c39040c7818e092a260c0bd152d0f362048114817b02f41e688c4817b0f3402880bd04d228f205ec3cd017a094c02886b70e7e28f4155878b0556211426088570d71211642b8736905b13f4367478b8b9220ac42a88d912851cfe1e686b70e7e031416a473f818a1cda35bc5ab079b0f34129889b10ae1b6a1e6c25300a20f3442b81d08877086c21bc8890dfd0f3641680bd04a60f34028843710ae1cac38e82ab11ba21143c54437905a02f412983cd086e0aac12088dd0e7e172435b89a708751cfe28282ab10aa23643f6443b91421b2c369843308761cfa08ac281022a0a1a21bc051086d22264508750905b142c05e478b8d72052c53582e0817b02f453044c182960a7c16e40bd8df22a7c15584c1115a094c1e6805115121fcc39a88dd0daa22a42d188dd0daa052c02882ab108a1b5454482db05c21c64104821b13be02f4259880e8983298437c8253079a22b402888dd0e6a03341cf878b08121b540a5875305562a240cc895509821c6447089af041220b405ec5bd019a27640e988c1031a0a040f780bd111201e41664955841e26ba129c25312b9240e0ac825a84a7094c44a485b899214a2129c967079a25a43d282531205174e28287e084a7174c129885b08661dc242dc43304d20aac4df8954905b168c41689a884a70aac13485310a2e142c242828904a5174e13482ab10b6174c552485b90b625ec13482ab0296086c2e982e090b709a4155850b140e172430182db10b6276a08ac1370229139e263821b086610d417084e70b920df41c08831032d03261248281048e02ec0648a9582e218e24c3c21b098e261c1704a4d81920faa4b4ca9512d1292e29880e2942f142c3ee49f18a3e248c28e840d095619724edc8a10e1d262640188a10e2510ee15584c70a5a192c2b5843a904b043c41280148f4b01443a380510f4925d629889f10a3d16b60cc8a0a80e7024c03989750b5a088242dc43310b52306460818d0c750ffe0c6860c87b7024422443cd93120f741e687fc8253102409443cd93120f741e687848453066411443cd93120f7437c8051153a26241c983cd07b60f7450b87530556276c3f987bd07fe204a4edc05113120f741e683db153a0e4c50b875315121ef415587f313b6202c1d8814b055610cc3cb8845101e14644d482db0b461c641b784d30b791e5e10d879713d126264c48a2c905b20b450542db841e0a6c16d4989931225724fdc9fb08c9262654e83b100a2262436e86ed0d6a0aac1fe814b0df20f4440f86ee93132a741d8805112ce0f441f28a4b153629341558aa10fba26243d84aa182960ff427f881f0fe92a6e50b84ff0dad292e54d83d107622a8412982ab1495094e12987dd108a2a92129c14b07fa140c1294aa582960b84551c20f04361c3445087e494d71adc4508a6a9543242c50b4a9f80a21d4a54eca950b3e2a541ee88d2804b00941814a9b84d2292a54ac0c511992a263c282690ea5232e28f89230a3a1034255899a8e73130c0c8846881cf0aac1548738818f0d6c01583a080a3143454480c71196039c4b3805700a203341ad40e79512031c46580e712ce033407f824b10fa00e40c282f30741) (q (ReplayFast.packedGroup 6 0x1802027c04f031206140c585e0809f1b640c681870bc5011e08780970155000600081b8806300c439a400192a20002018c0310d2d000616883930002236a020c29d053e09240478298806305e413a873300421b6a017c2ab0a1a1d2a000c001145500b61d5897701e500062af89670002007613582750a1a000e07686dc8003259c2af814f078223340018001054a0aac15485a30506041400e80b707fa0a6c193811b042a083c2c585890af217cc30280f70a9a0e5a00ec28105060924054850d139a05c41234001829e0f0400080b707fa052c01680308003053c1e0802f0b460a2c16e85c90b9a174411a88550af2182c15c88d9134a00041288249015a03c4052827c8003053c1e0828b05ba174430589a50b9a15e44d185c910aa14a446c82b9098208d44158001003623b4505827b04fa07e40e4804101b2042c2c285870ad200b400e896a8083053c14582dd0b9208d4000801b04f620ac505816b10aa09f41e085d10c1626942e685791346236415c80b90162042c2c18549003b142c3ca4001829e0f0414582dd0ba2182c4d285cd0af2268c2e488550a520ae42608235056e0dec00e80010126068452e86dc800313242b48001137100761e0814f05160b742e8860b06f608542e685791346172c2d280b9072a0074224806509b6078a017c3c1049202b402782a7005e01cc0238093008101ce4518247004e142c36580bf0c3d01061e0814f041e0b842e485cd006220ac42a857907ea130407b851f008214c43d18920805f0924056804f054e09440a783c1042a0b842e585cd0b9e16942bc856f01ee00fc017801d0702024c04483f5039e148424e84d509ca077c23584c703860a1c09b82cd040607ec0df8072805f053c1e080ad0b9a15e407880db0ba2182c1bd89a50b922154017885b066a033c45185030dc62564340404f809e143400d404f849202b40a783c1042a0b842e685d10af2182c07b804f003a0e0404683f50866148424e894109c9013e0a783c1015a17342bc80f10ba2182c1bd89a51346172442a804f0a1a2972027c4c1029e143439e86dd095a216c3a780dd0a1e1d22018c5d10c16053c1e086b70061011e37b86b50a62232a00dc75112ea1aea001c967119a014400182a505560aa42d182830036045c12480a90a1a035431486fe80370a0c12480a90a1a1bfc49c89cc8007259c2af83c1119a22dc00d8003009e011c12480ad012617fc45183f50a3e100429880bd817e050a049c14f05660864048c5790bb5011e1fe814f0782087c17085c90b9a21542bc88d9133214ac2168046809f0fd42d1851f0a62148402783f50a4212741fe814f0782087c1c082e109ca17342e884c70af2182c223842d0866011e1ca80f701e20acc02380d7017a01ce37a850f0ddd000e2af88cd12ce22dc00d83f507fa0fec1fb80730122000c290850304fd000e0a783c10006053c4da82e10436024a067c6c1017e033c176409381262672001c5c90b9a08d442a857909820ae429482b71346216c2628001000502461fa85a30a3e14c42908091009f100438b804f00d209344e58143819e0062048c5a307fa053c1e0850d01220b842e485cd10aa15e44d180f10492023c1fb83fb02860a9c06d89f910b61e7c2878794828713040a7873d10b612b406e87708123168c1fe82490436023e04886b50db201a405f80cf0bc501ce45b855f119a259c1ca801a809f100438b81e51046238200dc14f0782006c41a802d07e20a8c0a8402d8b9a17442bc860b07b603da00ec21f0702245c170401b803a168c0a780731316006c32d8653049222fc4ab80cf0059006e00e85a3029e01cc17083c1109e10d4218836b106a023c301860f0c0a20ac42a85570be214a407b839703ea006c17785550aba143402782210cde10ea027c2ef0036086c26482f9009d023e00e85a3029e01cc4c58093011d02f612488a30f420b4c4ab82f50e12187c1e783ae81270924048c8a3048e207401389ce811f0f040a78449003a20d42d1807305c2213c21a836b0a1a023c04886dd044207d40f985291082282a048c14f00e60f04427843506d6053c170820b0ad216144c584310782050c48680d90216024402080f70aea20ac11a8855133d023e0a782e10782213c1b5821b0dba02f4486864f0c8e03642ab85f1011e03dc00d8396812317fc049814f05c2050c4c5843508620dac10589850ad21614085809081271c1445087a28123175c219843506d61b7c0c985b50b7216dc2e0856b0c9213444578379061211942388988811f1124170884f086a10c41b5820d04360dec26e84df0a9e19b437180bd066e191c0e5849480e70f0442784350ba2182c41a80308007000c0e6401d829e0f0404888350d6e01cc00e8093011e1eaa151c9ab01ed01ce32d881d1142195c10d8686803b024441a82770a1a007440e86ff054e1e7200ec14f0782050c00e86030c1e181441588550aae17c426080f7072e0bbc151401d829e0f041b38449006226d400e86d911421bdc106875d00e6193c32385570be203dc1a183968547006c4278529086207d439f855505f21574490804e803b0f0428c820b0436153c2b485ed0b8a0a8c4c48577070a0cbc4d0834d06a217bc2fa801d10561b7a018c3c1089226942e485cb0b9a21542f88579062500be018802f006612d20a1c43b0db9) (ReplayFast.packedGroup 6 0x1efc07ac7f500861e4a048c09101e902f61078546809b20e4069863e808313f4397850b034602f402087ed011a068c05e86f3009a1fdc21982d1052a279410289e2852b1fb404681a3017a1bcc02687f70f6e0a6421983bd106e144430188010bee0d02026c7ed05a20f54252850910062004286874d13ca081402640bd852a0a7414f80bd0e250a563db808d00961fb41de82950533167c367429584ea0514286874d13ca037c483412782b22462014c02914dd01a62ec80d105a21c44034818d024e19020efc04b03bd0a46168870f0d9601a42ec80d1024e279a13fc59f0d7509a643586ca84af111c2b3831881830e7401480c105e50916395871d0e5a08be15580df107d088606980c30031087e21989e283f30f141de87ea83bf0aac06f81f88347000447a40b988060efa046c0b9011a234a015c02b05e505e615681a282a30c1c22d40b9845e0b4410f822100a2091412b88070172043c37940b984ae02e428488008173023410f822f0172095c1688051048a201c0a8845f02f2077a087c5330822043a12bc08d043e08bc28280b8848b023410f822f0a0202e616882210e5e014427e87370a66104405c810f832615ca05cc4fd0e6e253c16880510a66143405c86db0e3a0aac332810e845f08bc00085d2845f02340d0872884430f8c028421f811a160210cc47b02fe128c16d883308b9049e023841d08162092046c1a105a2049c04687e7019a01441eb821910ca204a10cc995011b049c42b808c841b177c10d85150e9902360d08127011a083404286ec841b0b443a38051055609a407787e90a121f8c4fc87e50fc21994475870c824f02340d086a50d62049c34982470492030c2d541278dca28ec359869904d20aac22f81270d5619944508694811b0684046850d1381078606980c30c7900d62868244806700d4019846483b709d413886da82930a9415485a30ac60a0a073c2a50556039c141824704920a0401380a9152904660a4805f023202b4126817512c6076c24e81c30a420a1c1fa81050239046608f811907ea04142908287093a07820adc3c502b507ce13881f284170ecc348416986ce05a20fcc3bb142107d6135830a82f314dc0bc41f3852e238a04bc537012d07b643389f083cb11c440b40039392000a0e7c03505e1073629f8a00825310440944173862205ca0dcc541140500961af80248343000445a4067853e019c36940db81b61d9a033c29d051e1c5c033876881271bbc4fc8748809b27144a34001809a0074000839311b6140c28488010342200c4dd850d0d56142c3a689e50fda0c3c06f80930f6e265c47485fc836b141c39741a18372140c00088db009a007428581930fda1edc0d086ab0a1a1d344f2833883430b44286874d13ca282440e80c50b921c4c51b86cf053623da049c4870a660f7c1c38093064222f45174193891622120a1ca7f1021042e4a38851104101363c7850711b60004299810b009a03ac02c83930326168c0a18509003a140c400842f1005064e2998a8b0a3e147449184050342043c00984af002a003408a80d508ad0136000810b123a236c000810b0a1200740e685070b4614cc0268143851a2a340a1404d8b46142418881b503be2a340e7804d032507361c981cd02a214140efc803100214342ef874c839f073c0ef842f0d5e091c45f8893031a00620efc6ad03a3091c45f889307fd073e38b842f0e2906d6399842f129d013610782a9088205fc026850d0ea214244a58808809b05fc10782a908f6128c2f285cb0b9a173c2d2859d0ade258c0f181b509d201841a8804d09ce0e0a0e6c5331516147c28e8923080a06840878013095e005408a81cb83ca091a009c4bd0932004a0d0c1d9097a12644668013850e04540048013015214f2085c5070215064e369842f0da1042e0c9810b0f721c92085c10b0002236c299850310060684545851f0a3a248c367840505361af42578712834300041e18a8d0d9d050e39181a10a3e050c28e41a1882a12dc291410b8216064e46d80010a0614cc0bcc51d0a3e248c25584050d7905462998297052a18620a1c4af080a1b1a093c6af0afe1a62085c00111b62394284810a821f1bf428e851f124612bc202895e8217123445d40f38f8a0da41b6836b12dd0166322805881bb010c3a640db8da2036c38a406780d2019a05ec247049206340c38a8080cf02f4126818d0032003c03340db80d20a444de824d031a1834033c10f01b608bc09380670ced036e20384171049033e37d8811101a27e43aa40c989fa2002044c4f909f612ac26b401d916a0b4400e8088816320ec49340978a3e1014258851c811322d428488b50112025c05880cf03720324000850b07c621f41c9830f0f72122c0f640c98a1629ec06480d98a062002064c0c9000226ec4bd40c988e60c1c1da89470192192c3a6856b1041033e058809701121a6435686b10042015435786a108e6142c35383b5060e03264a384670c9a095c44f40b1812e02c205cca3303a21b6a058c5030e9a09a437940a5831a061c31d40978a1a22d2049c489110d023e043820709f102261558089147e02241c9850d1171023628686b081130aac152808901ce032434c408985520a9412380890a1a168c12489b302e20a02044c69b04920a0c0138281015205c431e4073907a1be2032c6b50316))))) (q (q (q (ReplayFast.packedGroup 6 0x1fac48f874a8127042c04987ef045e1d3a049c8f3012501a6285808d00820a8c03381810a1a00043ee874705562a8c0fa40678082006c04680eb00b214244fa82a30a1a04e2020c50b0081011e00c81870e2d010602380411449011e16a80418a12068c033850d011a0adc0348047008101a63ff86fb0fea20343aa83bb03320aac06f815904bd011e04680eb051e0a7414f85a30522011c15580df00d20eec093406980d21b32023c0eb05a21d2c37f86bb029e0eec21980d10bb2296c0c68639008e0fd42c681128083023402080bd0ffd019e284808d00361434001891d03460f6406480cf011a0a3c14e829f04fe036c13482ab01be019c1f686590db21ad42098a5b0181032606788c314fe126c10680c88273000414b4133842a1bda085c751045e1fc205ec7f5045e1d52020c08d14da13f44f2821f0fd900c627e87ca804b13f4389401b8036234c00d8025025600c2012c03100362014012859f0da90096168808d0082006c01280310ffa053c00e86f90f7a012c1c9847d017a1c6408585a305520f14146898b120e17242e680d7046a15e450f80ad049e2164052410b93be10242de841f03a620e408a40bd8a320b4405e810b05160a6c15285a30daa0dcc1418133027217a42a2401d811a056c00e87e6804b006c012804103421f9c1e38411073a27841ae852082b709d405140f78552090a051c12b0df1009600d880511a2009400d81a102561f9a012c01b100a2344046801b004a1ff40a7804100620e4c3de86f9009609d440287f30a320b4405185a3055222ac07b83730153277c38c40a380361be401287fd008202340a787f30f7a0ef401884330146203c07583e9100a11f402582750a3202a4085871906de12cc2de84d3086620143de86f908fa012c1de868d1016123c02183070eb21d4c12b84c306ee13dc49b82cb0449042e107817f122902a600d87f305560abc15687530a22010400d86f9011a053c21983930f7a012c1de868b0f4e146440583070eb20a6412b84cb0c0e0dfc0b486d506e627fa051c08d029e006c37c87bd0a4a056c4f480ad0e6a183c12785a113d90096020801b012e028c2d182a9003600c440287bd0df211f4046804b04ea0c343f9880f0922086c085850510161cd4054802505c102a62e485cd10aa167429487390365028e020801b0062104440287bd0df211f4046804b04ea0c343f980970a4208044078491093a086c051880b08d206440d980350b3227dc3a940a39042131c0e0403192ce006e28582d901460b6c020808d003607e41c9821d0a6214340f6824500620b340ef80df099a02a4366424580621ae4122829b11421bf210ec5090c2a294c2828730806303ac16882710062087200dc0a300360be402042d98a16010400d80a305b2179c298830b84920e6428f42d98036028c16c83099146088412442d98082006c05182db011a0be40fc81ab05a22074451859f048e143441c818b01da2a3c50e80650bc2171c219837d05360c52051c0a305b102a60a280b510e1028e054850b014503f6169895711461892051c01b0082023407580fd07ce179c28480a303421f743f182fb0fbd02a600d82db00820234299850b00021f7405485a3131a09ac2ac85c9151a244c36440a9848e092428f89230a3a291c20280a9002a0b7e24c828685b300040f942978fc61f944fc874681ef0a2c07b401b8a160b6c020801b0119090e2bd898083e722dc39441df8fda1414395418180021f7a07ec0010f6103de10782d90cf5028e00087e4808b02d42d7401b8612006c02285310146226c298851d0a3e22842558933052e0dc2051c9230a3a147c255840912bd0116184801b13ea07e40ed83930a3203dc37387250f5a1e2433887b70f661eec3da8a1904360604219814f0eb607cc48a8045014503de048889d02e6076c07b841f0a42127407e81df029e284a0efc04b04360b8448a85cd0302218c16f87f681fb1cac3968433029e1e5a07bc04b043605cc0ed897f05c224542e685d10af2182c07b81df048603f20efc72b094e1cb2048c5650e65006e184839313ea07e428680030036077c26c853103da248c28e851f12fe12ac2048015001a266c00b87cf11e2171c02580df041e02420efc30913ea143400d81df0dce1ecc3dd87b5043607d20efc30913ea143400d800303f2077c37882c90fd6012c06f80910b3e25fa0efc30b0dee077c3f8430b82e60c2c26686ee8617053c025821b0a4a245405681750499006e00181f90e9a1b743a087490e9611f4025814f08661e5c00d8437053602f2184c50d00021bb43ee87470f62010c33f42f987aa043a16dc2ab05f20b6a07ec1730436012c4bf82e30a8e17340c0866b0af21fdc05a80fc85f3143407342f58a1a1d02178c50513ea1fda177c4110a3d0bb6286871c85b71434166c74d0573141438e42b78a1a000a020c04114c104ae41c87da804b05040a286d508260344012812a817b05fc05e4025804a0e8a159c2ab099907e60fc87b503f20eec3d942a78f6a1fac3a580430ff1000e168826b00050a8e00086ec808301041538a1a852f0a5c15140c181820e7a153c50100810a8e1388145016a224416e40418a16010214cc3c5009615e42ee80fd108e0c5a102c9b70e35010602087370346081437d829584920136451804c840b0104046850d0eaa) (ReplayFast.packedGroup 6 0x140c06f877901a21afc32185750bee14240ca878080b31dfc02c80c901cd01664ae878307aa0162076c0ed13921b82030c24900c2091a02cc4a500b103263bf810d1441008e01180c8821b23243bc80cd10d20142085c4090f99041631389fc81ff080c0db40f7816e190a030c77f00c2039e282872080c3009c0ba80cd0186034407b869d0c661afc37081870efe03fc4d68061144610443c285090a1a039c3c0873b13921684480406181ee009c0618633030e05c407f84d90efe0344030875709fa1e1c2908115014f0cf41a484bc80c305d405680cd01ee034435f8027018618cc0c3870301fe1b844d6877f09461a7433387750ede1e14286873b13920184480891a80c30a4c2cc859b105616944b181e3014e0184490410387960e7207fc77f01a2033407f810509fa1e1c081851e820b041427e826f0f0d04163c1886f0956146428e8103946a1e1207fc7830f0a0166370869d0a12143428580590f0225cc39d40f78186299a020c213008103a649f851c81cf1df4028869d028e183c1fa80cf0a161dea06dc0030e3214d438140c981d203fa05ec20f026502e606683d7020502ae204899a8153098c3d7851c814b27ac3e34093840606a2046c8e111e212ac38b407381be21c2031c9610956200a020c47b02fe06b200ec01501a9006e00780070c79000e00088050002029400187190a0a010439a4003814a000404680030ea609ac1558093003610443fe88430726107c4bf851906e60fd414d814b0b92172c2e6882b0b12167400e880b00c61be4039811f023a02b408280a9016a1cd2054c24d107a24bc0554073800202941c980030ea6023413582ab012610443fe88430a320dcc0a585c91056007440587d50f4e017c030825904b606740cd890880c705fc482401b8002234404980a50002006c04680030ea609ac15580630ffa210c3f983c90a42147c168854509e213b425889df0e320e7c056814f1032030c36a829b0296007440586650df201cc2e585890b92215429581bb085a110c49281050235018e00088d10126029400d800107a6018c40c86d50536025e020871880c7029400d800107a61a340318719117e00a2031c0930002025c40780030ea60aac046826b042a23e42e485cf0ade28c44058559003b143c3f94003812602941c9851900020b44001837300c602a4000880511a2000400186d500c61ff40498519014a0e4c1b9801b011a0b4400e80b90b460a2c07b87f30792206205cc0d110ce04342908545096222641f983c90879018e000880511a2006c00080a507a6000c43586d480070004402800311a200043fe808d028a024c05282d100c61c6400e89df07ea16f405c85a3051a03dc45240b98e321ff449b82a50a261fcc1dd881e80c7018c00087fd011a051404980a5053602f405c812b0df2083c0bf82e30b961744309860b01920fd445280cf87762122064c12b0df2148424e839d0a220bdc405847108b902f614d84d9011a051404980a500021f543d3801b06220ec41e487f3086602e445585a302561be4107817f05c617242e585d110aa16242d2860b0232111c1fc834f088a0e141fa85eb0a42175424e81dd0926149a05cc0010039018e04980a500020b442a280630e32147c33485bc80c700043fe880f0172094405287d50d161e9c046829b0946007409587770df217242e585cd0b9e05fc23d88550b4a16742b78963017a078c0d6849f09c2212c0fb816b00c625940bc852a800700040498003012e203a001c001100a2344052808d000202e40ad80028173086c10a86f9103a1c62001c001100a000c04980a5082202340a282e10b9e15bc05c8719103a148437c849d08f6138426380348173000440280030036024c05283d30822201409586f911660862001c0a50002023415282a9000605242d187190df20a6c10a84a302fe169c14085cb038616940ee40a58002259a049c00114c1010641c80a5048d000e00d83d300020a9415485a3126e02e449c868d0051000628580410556000400d808d01d6000c02a88430126077a020c50d01260b32000c093000201044fa82f10e59024e00d8001008227d41ec850d011a03ac00180550356228c41c8819048e2a3c129804f143a019414d822e80cf29cc40840418002010403380699492201a033c04109fa0442020c003114620e4123818b0bf600be27e863e80031434000801b011a03ac00180550e8e1f7415580df034600bc0c08a43024d00be00d81930007142c284801b008201a41ec808d00061434525806703b6024c01782ab05722792017ca59005e0242060c5050e6500be046821b0eb6172442a88d9128e1fba001c067011a143400180930a1200ba05eca0d112e0772049c6f10dde1b741dd82b2805f01a40208093005e1364298851f0a3a10242558371053623c2017c01b00d20f640208819011a1434001806712fe00bc07380bd01821fc440483bb01be056425f40c1843627e43ad891f0fdd02f63a487510eda1d3a017c0030fd600bc164874b123e0b82049c08d003601a41ec850d00ce010405e8819012502f6046800300d20104298851d0a3e248c25584090252237c11787ce812725fc0018a4501260aac15782ad13ca00bc3a486610e7a1d443a786bb077610cc10d84c70b4e164c2e785d10ade182c24f816881270b742e488550126)) (q (ReplayFast.packedGroup 6 0x4c61a48114823b1e0c070800b80ce002c110824d031a12ea08dc80f000a1aba08cc7830932050c070c0e10d3e203a070c41b081226c2003c00701c1036600380d88173001c05c4099800e0262049c0070125023e003808e820b001c082402b800e00aa024c007009100a60038028821f001c3eb407b800e01ea083c0070e89021e003813080ff001c385407d800e1baa03ac007044500f600383448077001c1a34039800e0cea01bc007058900be00386a28037001c3134017800e021a008c293002d003e15089dc800f0044003800f00721a3400d848b0b8e01f40a4802f0c820bec444401b8022001c007802f0c8200e40a480370d1a01f400d807500760e4401e850b0c3e0bec2e38329064a0f64182407d824e1a3201cc68d024e00440078007005e19040a2861f0866041c2f18199007201f426385270c9617ec2b588c68073001c008800f0bc6041c0cc81330d1a01fc2e383d9028a187c0178641006e00e408e863110ee145c31e848501be0eec2fd893b003101fe008800f000e04cc03f863d10ae17ec282863080ff00440078007028a187c0a8868c80fb1a340088007001e000c538402f8d1a00bc03a807f00fa0f5408c887e805f046c3468011000e003c2fd8133021e00ba08dc011000e003c08d81450c3d046e0088007001e046c346814b003224742e38039006e0d9431e81518bc6041c0a7c043024d015e02b851682971a3408d80070022003c2f185fb024e041c0cc8011001e001c3468039006e0d9431e826d03ae188c42e850b0c3e037c12e414980761a22065c45f0195023e22f808e8273117c153408988be0222096c45f148902460d280908253143c04841278a120242081c45f035103ae2408090803704e4094835906ba1a34083803d006e0044003800f0c82049c00d867306460c941d883cf09161214241867d0cb21a24048868301be066449d401b8022001c007864102520d741b0868d00fe01f403a811910fe040c33e81490d1a049c075803b0cb2006c09641278022001c0078651024e04a41ae83610d1a0f741ce41498d121a3417d812c828b142c34641398d1a142c0088007001e04cc084868d07aa103c19e807d0a8210fc1ce835508a504ce008800f000e049a094c011000e003c0948108825b142434241298d061a3423f84fd0d1d049e08c862480770044003800f0076042208fc30713f6082a00dc68d020e004400d850b008619f201dc68d090e00ec01b88788097012c2e14107820e198a08ec5050d05046e008800f000e042208cc5030d0504260018632820f143434640d980920b9c11b86268197081c26b4051914e014205cc2eb05ce08c431340998126057439386270211024e17382eb047a189a047c48904720b94175808f02de024c0df408f826a026418e808e81230244543409f87ba145a022c3c500960112048c0b91002290404887f9020e2942048c80b0122027c15280cb0e9e036437a826d0a16210c3f740d98236290204dc249048e0b0c47f82df05810246356880b013614d442b809081371a14065809f0d5a224c0e881191016026c06c80c510ae1f8c27f880d0a3e1474491888281b3027c356880b054a136406c80048137058c2a0850b03720f8c17581fb0136021c11f813f09e6116204dc0770136186a08cc8a310fa183204fc801013e2902084c22b05c9027e124811b1072046406980d1019a183445f880102120b94528809f020e147c28e892302ce102404087c9095608fa08dc839114606f4306411985ce2004084ca510a6a202a048c0911019041e29d82ee81c30bac17382c70e89032e286880a8173000c3c0409189fe1f8a02ec1850bb1016e02c878480930bac17281610c4d005e13e827b020e04244954005802e02e401187e10dda14243f180050a7e14243f1882f0f62142c28687dd0e8e0c1c11486210b1e032c0b187df05121a42002c23d045621fc0aa812d00fa08cc38682090dda14fc41787b10dd60b9c3a3862702761d7c002801f803e0172002c19902fe11f433c87910f820ec41f183d10fbe1f7402d8433060e08a452a809102da188c31080e1099e16842b881af00920012065c53f05d5008e29f83dd0a16143428b8485004603341668509150e14fc1ee850b0a12145c242850d0046032c1ce846b0232141439587250db60c1c11486210b1e289c208872d07721a4208cc6f30f6e1fb4397819902a20992065c0cb06060e6c45e83550a862a1c03485050e5a1cac39286db0452214446c402386b60e84004802281731f94284850b10ae1ccc37b880901720994089c50d0ea102e63f8811314c60f743fd81630372159439980cd01720c6c1d0411387ba050c02b888080b710cc12585ba80af1424246401785a2005c47a850900b6197c29f881511ce015c28582d680af14241d2843311b20c3c326858f00ae0e9c3dd40578a120f74286805680b70f7446a8517090e158403340178a6a235400b87e50472121c4dd855100b504464b6852e812325e4297405b85ca0bac3eb820700b5005e29a88d507ba179c2b08090802b0d2c00b800d002a0bcc1ce410d8952078c1a9845c81db05ec0d640e7816a190a02cca99049227bc3c180590ee6121428b877f00b21dcc1ec859080b3039c02c850d00a203b434e40e78efe143402c877d015a1cec282872101921a741e2850b0ef6) (q (ReplayFast.packedGroup 6 0x234a0c0c0030ef5043617d8802802b00ec01e803903860052083c227021d03f628f851d1262018a055c4ab015502a6255810a806f030c0698038800f0514003803702ae041c17240a18e3a281435d409185020a1c16188fc811f060c0d8408b8122233a03ec07d03da0afa042c7e70142023c3f380030ef209843f48085011603f412382490a96009c28680a9126a0bac0fd823e81fb09843f480030ef2023c04282e7048e09242a580270153147c28e8923024612f406a83490376058a045c0030ef209843f487e7011e11fc0ca892313fa12f2042c0030ef20984042875f032a0602042c0030ef202143f387e50fc2254413b80fd0116082417282eb026a02a4045820905ca0a94047870d042e03f4364812708da128c33c87910a1600dc3ee8747021a184422e819b0f620bf441080110b7e188a086c6a5105620c448c882100aa1ec2045c127098e023c38680fd0d920a4c23684a30cf21e4404584e30c5618dc31688550b52184c0ee81e3021a07240e2805f036d022e09384c708da023c38684a3011618dc270419b8916050c28b408b824e131c047870d01fa1b2414984a30cf21e442d481dd03c607240e283510116066c42a81b7836e25944c941b78cf21e4428581590fba0a9421c852e8337131c23684a30c5613820cac08f0fd2147404d851e83030b941738655020d00de01b8165000d056617282e702ae041a047c08f04c214743f440cd826a07da054c1670a1a24d2047c2610fd212dc257865d01521b2428f81a507ea023c3af87e7019a1a9445f8158819b051c28687470a161f740668603019d056652688930c49028600d8092811f09843f4808f0a3a147c1f781cb050d02660ab8165002d024e0018778811f1fa428e8923095e197200dc5d30003000424287b1090e1bb429f812709b2006c17282a5000a1a9428687470086285a025c19904da012c40d82588037006c3af80010fc2121c376846b0a7e049c26c8209046600bc386817f011e0b9c03e82a50e8e001409986a4811f08240aa86a50a1a04cc3a3401b800212143d884870dda1ca429f8127048e0264049824902ea009c056801b046600bc2a5815501a9006e0a082e500920afc00d86a50e8e05941368a1f121e012a000c53f03020564000875f0036024c11e80a109f1000629f850b0a1a13640ac82a5000a060428b812700021bb411c84f9039a023c0db819a82b3060429f850b0fba145c1d8850d0e8e1364100875f056a001435280df00021bb411c802105d213e447681590335000629f850b0fba14343a384d9056a00143528517024e06645328000830314fc28587dd0a1a1d1c28b812709b206040ca86ed04021d7c15a800503f21a92100c09305ca07b632a802e800300040a181ed0d49065629f823905c90606261853f0a161f7428687470a2e049c26c82a50196001424b86a501be07e43768239004213ec0c087b1036e0c1c3f0819508de006c230875f0c462174476418189b2001401082390d4a14fc28587dd0a1a1d1c421818083f3037c1d8804304da12fc3d885bb0286163c41341f783fe005a0c0c489030100060af851702b600043bc40f3834a05ac07941a382da068c4be41ed80861ec2018c0030f0900460188010832f00c40cb4193806215520bcc03104f101be0a2806e82670ad40cc826d1291047604086c281e7000c4ad40cd90aa17e2063c0030e0501c60c98165018101b606683dd018d00c603680310fb101be0b5852280db1f5428587c503da01bc09987d50c3a19243c68333065a01b433a836d0a1a04743a1406f8f8a05e403787c1076603ca037c1ed06660cc4196807100de01b40fb87d108da1a020fbc7d503da1f2c23784710f5a222c374417980061dd40a2851f02c21f2c28187c08263147c0d28179026210fa0c0c18109f507d6104814105d507b609387d483bf058428f401185260042022c2730089012e23b804a81cf099c07341db84ce24620e9c53f105d07460b087c282cf11040b341c3888210a20ddc441084906e62208422836f11041f341b388820e320d7c441084d030622c80c083531154060416582ca03020abc1570181069620280c08347100c06041a1889a03020b1c1630181067622780c0833711440604195871603020c9c389018106061c380c082f3112c060416d881e03020b5c415018105a620c80c082c31044060415f87c603020aec5370181056e2a080c082a30f54060414b82be03020a4c5330181051629d80c082730eec09c414387be030209cc0df075901ee03d85a280a3122c45d805082670da41b68460823b14a429382bb0871045606983ea81db09b42d640c194da0304001877c818303043fb8a130e5a215c53c40c1822a03b4509872d0ffa1ffc29a86a9023a1434093850b0a3a248c09986f10bce228c40e80c1110504ce3a587eb01be1ff43ff826d0272292c30487fa823b04745164131827e0b9a08ec11514261cb408cc399049104563fe869f0ffd03b63fe87ff0a6a147c3ff841f145903860aa802e818320e43208a8f10a5021e113808680231c1c00840678a72146a023c21301d9002e05c804902aa01d2004c769001600244088a73048e20e402381d90975002e3b4878301c20d2424c806700c6002c060406789320d24033800b9072167c08a40098f06046408e800b001204c44338535101d) (ReplayFast.packedGroup 6 0x92407c81250a1602b404c819b0286049c07185170a1a11ac3a687ed0de6200c123819902ea009c2fd80c30176021435583b704da037c2b685750b3203c40fa81ac8133049428580990fda1bcc3db80f30a1a1aac0a7874c81e7057c0b1816500ad0266073815902aa0bac04c892901fd03a628f80f302ae03a2092c15b0172000c0ad81491441005628e80a70249004e00a8012814f0764053402b83b200aa0b9c255002504760ec811c8017002c0094115822a004a04dc1d9013505be334801282db07642a5416593ae004a03ac0750025058646b801282af12bc0094155845a004a0a9c1d9031d052e25b8012827b12cc009411b830e004a089c18d0025039e0c4801280bb051402e4019901e0294401850300320334184873305a2002423f8a828033044c00c86d3019a0ad408d8a7f0a161fc41688811146a0c2439981db0b66039c0b08151033615ca00cc0cd05a200643998501102228d4433413b82be03040d48357071d00664ab88a305a6006206cc0d9009104de042872881eb1dfc07a87648257043c17441258a3e248c0dd40a98a3e02a428e410984261daa081c4a30f51020603c808102cd040635881490a3e1aac0b0885e81fb050c07140f9917e004a07bc43301be1d82038c3e100e103d640388030a7203f206bc1a50d79033600d87e48173000c3bf40a58006016204ec2a505c901fe29c80a512cd01ee285818080d711ec09540558a1a1bec001878700821d5428580f480830104286875480831efc1ec86fb024e201c02080e3102101060cc856d0b320102027c50d0eaa122c46a85170d6601541d883d901be1fa421983a90bfa155c42e80f711da01ec36b404b8f721404002403d898600ee27c84f5007306cc2ad8079013a00de0b78102804b20e40844015917e00540ad80251072091c0c68799136d009645f81af12ae165401c4015804a0054042892d006e06bc286850b02ae02640ce81a100ea0b9409382a503fe091c124836302ea06240c680f9060a0cac439878f150a012c3dc4037917e052c4ab8123049e063401c40158b3e009401e82e5054a20e442b88bf03b2092406981e1073200dc00a803b0a2e14340b281a3024e033403581eb03de05d402784b9009612142e3403d907222fc03a815702a6035a012c8bf03b2274403f82eb01720b9c46b820900ea168c09f81370202215c41c803d024a05b40a880c10a2e049c1c7846b048e09240128175009e07840998638824b20e445f80d7849200560698399002900f606880d6807300e401e81b88203236c04240d7849e079c092401f82be040400f80c1063e145a04fc735000b049c422800501ae04f43998697013e121c36d804305d90016397800507ba13aa04fc72f027a1ccc09d81550d2e027c2754155827a1ccc09d850d0e3a035c39781550a161cac02186db10da05442754155908a04f4399813b00061c84286871d0e5e035c23783110866010c06f89710db623bc2618239032213e427a855b036504f60aa872f05aa04f20aac0d70622142c30b812681af1cbc06b872507b213aa033c41b00cd04f60b9873703be13aa002c50d000a0b540b9407780ee055409e801e827714fc09d40058e3a05e400187210a2e0b5439b8005056a168c28e84ef009105e639780d70a16049c0bc8a26800b1cbc06b80030e42142c093817909b2140c00241798e5e0c4454881c909d505ce001887481af035c09dc0030e4104ae0e081e481af1c9407180d6811b17f442e808c820b037c04640d781ae0b440d340d78a1a1c7439987250a2e270c285851709161b6c397872b09fa1cdc0eb861d0c92188c42e84c703322754082871f056a03b452a852f0d2e035c216816302020c7c06041058a3a1a7c4918131034a257c038810481c714fc07140a385ce0bac49a813b03f6005a032c6cf0146251436a86cf035614d445180650233140c04240a38d9e141435c4065907201944298600805700ac456802b023206dc54b402b823200ac09580a3023104ae28c812b103221d4433412b87b206dc3b9402b805604663f38519020f29d404281f2805700ac0bc80c7020e06dc095811910ce14e43e9880f0df21fcc0d881f0823309042cb86b0820f06dc051c59f0e6900ae0bc81c3036e00ac42b8734805705e40e1810700260464015817306fa1cd405186b1100a084c0bf84a30c5e0ac2015c41f00561cd208cc1c5101d00ae0158118838b107c4a941c382f222b40dbc53510cd043608687ec82f3167c54c4107818e041c433411981a20e8a083c1490f09036608380d881b702cc0bc405d82d2147a015c0d100ba093c4ab802a818f05140ef40138026070a046c19904b9004e38981b70dfa004c36c88a30492297c41c80d30bc1009606983010741004e0d580c7036e1bf438c851901b600940e5808d0a161c3c28e851f124607141ec84090a1a292c00986ff13a61c02046c1ab018e06dc37e87190a32036c012808d09b2015c28e851f124612f41a4811903750236389851901b6147428f808d0812297a063c1b70dfa1c4c06380d114bd031e0db82490df900963898a5f004a1c6c38c80c702b6077a0e5c1c50d2a215c0db86fc81b7036c38d41c982c215ca0e2c94d0e19070e012871a836f141438941b185f600d2088c307098e04420cac4f909f6125c06541838df204ae4028a570256)))) (q (q (ReplayFast.packedGroup 6 0x14d428586ef0016005c000800d03be263c09340178002003425186f2802b203c002c0050a060082002c00502be00041e883e50049001605c802300420004002815b033613fc403850b002a058c17382eb026207ec08e8071002d00560b7801f01ae147a002c021005200140058393000213fc4038535018a0052014c5070041008e01084ff0002008c2858025805a049a011c0210006008c06488b08047201c0a480210002058c286850b024e008c00c80d90b461edc3a687ed056a0ed4088842d027624d447d4023824e00a44404021805e008401780250046141405c880707ba000429a88810a1a049c23582410356200c3a6819f098e00dc0b7851f1246102435e40378332011c2cc8831102d00be011802b8006041a012c0230006041c000800d0046000c01587870dc2049c028802507ba05240e4402b804200ac44d83dd024e14d4285800100a20724282802d821a1eda015c02314360082014c00109410096001877305f601ea011c0ef0a02008642b8004803f05ac0b9401b8daa0004369802100061afc09384c7003620b436b801f0d6a142c365850d0d761b3c0cc8463038e18740358649041202744794021803620b436b890b03a2147a00dc82d0dae14d400d401f80ca006e00186be8027131c23a80828003008c0098a3b0001004e00084fd024e21ec00984d900060164000801b0866007c36782d50b3e00ba00fc3c50475006e00984d90006016429f8023003e006c2858151024e143428b8021006e0172010c4fd0001007e27f80008027000426c800300b2004c07183d9005d004e02580018002008426c800300b214fc011802510da145c075801f0df6142c009401f89b2000c02c853f004a007c00080210392033a012c00109b2000c02c8151019a140c00fc4d9000601640938001004214fc0118807007a1edc367801f0a1a142c01b402189b2000c07e8058803f13640018059024e008c355853f0de60174010886d047214340cd850b076205443a687b70fda033406f8997060e02dc2fe802d0aae00fc07881bf0052050410182e88003136400180590a7e008c0008039019a00ec35583c1007a1b3c0a380b7003e1bcc010850d0a161d3407b87ec803f000401c803b09b2000c02c853f007a1b3c01186ab019a049c01287b7005604f400f809b0a1a1d3413680ed0b660dd201ec9f300c61472012c0230d5613640018059024e009428687ed0e9a10cc06f826d011a24f201dc001100d00e6000880709b2000c02c853f0a3e000426c800300b21024031802b8a7e147200fc17b0075000600085030056136400180590036007c033853f0a3e02ac28e401f89b2000c02c81270a7e008c243886d047214341ec886700ce00e400f8081011100ae26c800300b2049c29f850b0056000437d87f5090e08e4286804f08661d543df846f007a25c2015c4d90006016401186b30a06008c29f802a8003136400180590a7e008c00086b30a0600ae05486a48003142c051804309b2000c02c853f0046002c093802b022e000402484850ce21e243d980450b460bd4238817f033209b408282b5026616d42dc82110b82154c04780108093145c1ec830b0f7d000626c800300b20904000402b89b2000c02c824100860004005824103561364001805907261434050826d00aa00ac36283d901c5004e28680128087142c02140018a060002021c50d09b2000c02c8127062214fc01180130a06006c491851d0a3e12ac20488df00861f3a022c1ab00fa091c124801302da009c28f815302e2024201dc14705420112017c4ff0199008e26c806d04a2008c243800300b214fc0e9886d047200bc093815f0256043c11c8029003e014c0d9833f019613d2017c0230a7e21b40af823903a6121c0368251005e0ba407d808b03fa00ea017c0230a7e21b40af823903a6121c0368251040e00ec093402389b201d426c8099017601b40178023054a0ad402485a2805f01b405d81270a1600bc26c80cd00ee1edc37987ed08ee066408f409b800a002c28c82d10b4603d428f809b08fd01de26c80cf017500be26c80a502be058c28b82eb02c600bc27980770181033e28180cc81771364052404985ce038402440998a7e0292036c0990a1a1d34281874700da028e28280048133136403ac1d30149017624386f2806f1fb406e86aa805300dc0df4025879e038a00fc19505d1003600c86f68017003401280850a06002c07c8249048e044c35580bb0bf5002e0148a7d0052009428580f9001a021412480ad0016091c00f8a390fda09b41fe801c8053003408c8025801a009404982d104c229d2012c50309fe02e429a8806803f039c379400d801a03e408a8024801b007c42b8393001614d40b780f91072142c01483f5083e102420d8a93021600343e7814708660eec06786030a1a213431c40298d3e007e1238113023620e43cc8204803b051c06789ab0c85004e3aa86b30fea010c3df400b824a03a40798251048e039c009801d02c6002c17380a305d6058403a813f003d004e07f80e901f2031c0098028803b03a40928249048e009c04c8085003a13f4488401d82de147c491805d034a007207fc1250132054408c40f3824a03a407c80ff0a32004c0798119013103fe092850d0eaa147c491816f034a25f2079c151005103a60928003013203a451040998172) (ReplayFast.packedGroup 5 0x8c4bd8a3508fe04dc285849d00121fc41dd80110a1a0072008c293001a094413682b5002616d42dd85a50b8215f44b180b30021012e02280010006001c27e880f0482008c4bd8a35009604da00ac0150003001c00084fd00450006000800300fe016a024c503000d011e27e8006808b027c016c505000d00a635887bd04da07a2011c8130002204200ec75300021d42009c75112321fc2007c1010d65001e007800700d1003e05c800f0a6a2012007c80514fa201428587ed003a00b435580070e5e099c00789c70ec9003e00e802d0d56003c40280130fc2142c3f683bb0a3a000401180a705a2001c397805900960d8405a81470d7a01cc24c82a505ce0b940438284801f201453e8023100a00b40078001025a049a007c6f30d56004c3f0804b0002200c003872f04e6003c2d885530052049a00ec1df003900a60cc804680471474003816f02961af43b188cc803b1f84009c1b5000f001c402400b8b42155c0bb817d015e036a003c01d0de6001c4038001001610ac40182130002200c286812700261d3200ec007100e228c00e80610bf6093c0698260803b001c403883914ed001e00e88a3000e20e403088530bf5001e031877f0046001c29a800b0002147c28e8923014e015200ec0630efe1bcc29a851f04920fd428587ed005a1aac0118007015a14343a6826d0039008e031877f0a6a00040058249048e012451c806100ca00a40228051009e1af417382eb03aa04740fd802280cb018c34f877e800f018c3bf8535000e006e00d851e800f018c3bf850b0fda14d400581df010a00143558001100601941528027024e066c00387b70e9a02c44cb4065801614d40ef800502b2009a031c2d1017101860c581850bf5014e407880508f21ef2025c04b0a3d009e123824902da009c029405d8f0600843c340598d3e015a00fc01f0491015e54c88c900c2024a02ac1170375014e08b80d4803705a400d40518242006a027c1230035012e20f801a809302fc00d40458842006a019c033032d010e0008056807f11ec081403d88f60422007c273001d00ee00580968073000c53a40378d16000434340318d620004357402f8f4e00043d1402d800a2012007c0b5001d00a6206801a804b030c069861e804300840ae81a50a3d0086000803102ba27ac00084b100de039200fc0d10035005e37c8895002e1bcc001801f0dc1005e00b88390492167c12380d30bc605c446186fb079a147a00bc8570002002c00b8209017a1b84379802105ca0bac12480d1149e04d4012816703bd009603c80238a1a0b3a010c0010016005c05e86e10de6007e29a8a4e802f231437980030dc2)) (q (ReplayFast.packedGroup 4 0x340058007001e0df401f862b1062075c093400f801600b404f80050f71003600384fd008a005c001805700160014007815b001a054441481c90099003e0058127000a01140058017001a0004285800f05f6228c41c80250a59003e4518839037a171a006c04500160124008400b808e259c00180571026031c00080050f7a002c3a981b11149002e016809f000e001400084d900a6060c0bf84a30426259c42b8028800b011c00580150006015c002800d062200640d5801d0036003c28680c70eaa09b4020401d824e002a00dc001000e11ec10984a3098e00f43158635131e21844c88831025e00cc02f850b012a1a9a00cc00300ae005400583d9008a005c24588810529005600384fd0016004e00385030055004601c80848017001c27e8011001600d43a9400b802200040018057102601144b380c7000e060c23d82130d161e9c0068311094604a442b87f30d6210cc1dd80df04da051c421814d05760af40c981cf001617f409c40118002000c02b881312ce031c0c18213000e128c263806b0ea6263c452400d808e011400f8009919a09044b38049007204da000c0470002000c02e8045004600840a2880f003200140ef80270002051400d4001800e13f400a80310096051c0038001001a05fc001805b008a203c01b802f0482) (q (ReplayFast.packedGroup 1 0x114000803a8007001c27e80088003011c0018057001600040ad800d0356001402181510025000600780010016001426c850b024e143417f400f8002) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294977 : (runProg 6 (evenMask 217) (s2294977,get4 s2294977 0) p2294977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h58 h60 h63 h64 h92 h94 h114 h122 h123
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2294977 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4153 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1171 71),Z2354,Z3756⟩,⟨(R u71 Z330 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2678,(R Z3927 u114 114)⟩,⟨(R Z597 u92 92),Z1753,(R u58 (R u57 Z2953 57) 58),Z4001⟩,⟨Z879,Z2031,Z3443,Z4074⟩⟩,⟨⟨(R u65 Z64 65),Z1205,Z2375,Z3791⟩,⟨(R u71 Z369 71),Z1517,Z2764,Z3948⟩,⟨Z685,Z1865,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4019⟩,⟨Z940,(R (R Z2167 u105 105) u122 122),Z3515,Z4094⟩⟩,⟨⟨Z155,Z1288,Z2435,Z3875⟩,⟨Z473,Z1581,(R Z2805 u114 114),Z3966⟩,⟨Z758,(R u101 Z1895 101),Z3309,Z4038⟩,⟨(R Z1022 u92 92),Z2236,Z3591,Z4114⟩⟩,⟨⟨Z264,(R (R Z1367 u25 25) u59 59),(R (R Z2615 u49 49) u59 59),Z3905⟩,⟨Z509,(R Z1631 u64 64),(R Z2881 u64 64),Z3984⟩,⟨Z801,(R u101 Z1939 101),Z3372,Z4057⟩,⟨Z1100,Z2267,Z3658,(R Z4134 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,Z2361,Z3761⟩,⟨(R u7 Z335 7),Z1501,Z2692,Z3932⟩,⟨Z605,Z1787,(R u123 (R u121 Z3027 121) 123),Z4005⟩,⟨Z901,Z2055,Z3452,Z4079⟩⟩,⟨⟨(R u65 Z70 65),Z1215,Z2379,Z3824⟩,⟨(R u65 Z418 65),(R u63 Z1557 63),Z2772,Z3953⟩,⟨(R Z703 u94 94),Z1869,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4025⟩,⟨Z969,(R (R Z2193 u41 41) u59 59),Z3534,(R Z4098 u60 60)⟩⟩,⟨⟨Z160,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R Z2461 u64 64),Z3883⟩,⟨Z480,Z1590,(R u63 Z2815 63),Z3971⟩,⟨Z772,(R u101 Z1901 101),Z3321,Z4042⟩,⟨Z1032,Z2251,Z3614,Z4119⟩⟩,⟨⟨Z293,Z1399,(R Z2643 u113 113),Z3910⟩,⟨Z545,(R Z1657 u92 92),(R Z2885 u64 64),Z3988⟩,⟨Z809,(R u37 (R u7 Z1971 7) 37),Z3386,Z4061⟩,⟨Z1121,Z2274,Z3689,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1194,Z2367,Z3775⟩,⟨(R u7 Z341 7),Z1506,(R Z2699 u114 114),Z3939⟩,⟨Z635,Z1818,(R u123 (R u121 Z3040 121) 123),Z4010⟩,⟨Z917,Z2061,Z3500,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1222,(R u63 Z2385 63),Z3829⟩,⟨Z444,Z1564,Z2793,(R Z3957 u60 60)⟩,⟨(R u71 Z733 71),(R u37 Z1879 37),Z3301,Z4029⟩,⟨Z994,Z2223,Z3568,Z4105⟩⟩,⟨⟨Z181,Z1341,Z2479,Z3896⟩,⟨Z485,Z1606,Z2829,Z3975⟩,⟨Z778,(R u37 Z1909 37),Z3333,Z4046⟩,⟨Z1054,Z2259,Z3618,Z4124⟩⟩,⟨⟨(R u7 Z316 7),Z1406,Z2651,Z3915⟩,⟨Z569,(R u37 (R u1 Z1672 1) 37),Z2900,Z3992⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),Z3401,Z4066⟩,⟨(R Z1127 u94 94),(R u101 Z2317 101),Z3708,Z4143⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1199,Z2371,Z3784⟩,⟨(R u71 Z365 71),Z1513,(R u101 Z2736 101),Z3943⟩,⟨Z673,Z1843,Z3158,(R Z4014 u60 60)⟩,⟨Z926,Z2156,Z3508,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1226,(R u63 Z2401 63),Z3854⟩,⟨Z455,(R u63 Z1569 63),(R Z2800 u114 114),Z3962⟩,⟨(R u71 Z746 71),(R u101 Z1889 101),Z3305,Z4034⟩,⟨(R Z1018 u92 92),Z2228,Z3577,Z4109⟩⟩,⟨⟨Z188,(R (R Z1363 u25 25) u59 59),Z2486,Z3900⟩,⟨Z496,Z1627,Z2859,Z3980⟩,⟨Z796,(R u101 Z1934 101),Z3341,Z4052⟩,⟨Z1076,Z2263,Z3651,Z4128⟩⟩,⟨⟨(R u71 Z321 71),Z1461,Z2659,Z3921⟩,⟨Z583,Z1723,Z2910,(R Z3996 u60 60)⟩,⟨Z871,Z2022,Z3434,Z4070⟩,⟨(R u7 Z1148 7),Z2333,Z3719,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4154 u114 114),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1172 71),Z2356,Z3758⟩,⟨(R u71 Z331 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2681,(R Z3928 u114 114)⟩,⟨(R Z598 u92 92),(R Z1761 u114 114),(R u58 (R u57 Z2954 57) 58),Z4002⟩,⟨Z880,Z2033,Z3445,Z4075⟩⟩,⟨⟨(R u65 Z65 65),Z1210,Z2376,Z3792⟩,⟨(R u71 Z370 71),Z1525,Z2766,Z3950⟩,⟨Z691,Z1866,(R (R Z3210 u94 94) u122 122),Z4021⟩,⟨Z943,(R (R Z2168 u105 105) u122 122),Z3524,Z4095⟩⟩,⟨⟨Z157,Z1305,Z2436,Z3880⟩,⟨Z476,Z1582,Z2806,Z3967⟩,⟨Z768,(R u101 Z1896 101),Z3310,Z4039⟩,⟨Z1023,Z2238,Z3596,Z4115⟩⟩,⟨⟨Z267,Z1395,(R (R Z2616 u49 49) u59 59),Z3906⟩,⟨Z519,(R Z1632 u64 64),Z2882,Z3985⟩,⟨Z803,(R u101 Z1940 101),Z3382,Z4058⟩,⟨Z1102,Z2268,Z3663,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4159 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1187,Z2362,Z3762⟩,⟨(R u7 Z338 7),Z1502,Z2693,(R Z3933 u60 60)⟩,⟨(R Z621 u5 5),Z1788,(R u123 (R u121 Z3028 121) 123),Z4007⟩,⟨Z904,Z2057,Z3454,Z4080⟩⟩,⟨⟨(R u65 Z71 65),Z1217,Z2381,Z3826⟩,⟨(R (R Z436 u89 89) u105 105),(R u63 Z1560 63),Z2781,(R Z3954 u114 114)⟩,⟨(R Z704 u94 94),Z1870,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4026⟩,⟨Z970,(R (R Z2194 u41 41) u59 59),Z3545,Z4100⟩⟩,⟨⟨Z161,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2465,Z3884⟩,⟨Z481,Z1591,(R u63 Z2817 63),Z3972⟩,⟨Z774,(R u101 (R Z1904 u69 69) 101),Z3322,Z4043⟩,⟨Z1041,Z2252,Z3615,(R Z4120 u114 114)⟩⟩,⟨⟨(R Z295 u69 69),Z1400,Z2647,Z3912⟩,⟨Z546,(R (R Z1658 u92 92) u94 94),Z2888,Z3989⟩,⟨(R u1 Z823 1),(R u37 (R u7 Z1973 7) 37),Z3388,(R Z4062 u60 60)⟩,⟨(R Z1123 u94 94),(R u37 Z2291 37),Z3690,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4165 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1195,Z2368,Z3776⟩,⟨(R u7 Z344 7),Z1508,(R u37 Z2716 37),Z3940⟩,⟨Z637,Z1831,(R u123 (R u121 Z3041 121) 123),(R Z4011 u114 114)⟩,⟨Z919,Z2117,Z3501,Z4086⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1223,(R u63 Z2388 63),Z3830⟩,⟨Z451,Z1565,Z2794,Z3958⟩,⟨(R u71 Z736 71),(R u37 Z1880 37),Z3302,Z4030⟩,⟨Z995,Z2224,Z3572,Z4106⟩⟩,⟨⟨Z184,Z1346,Z2482,Z3897⟩,⟨Z486,Z1607,Z2833,Z3976⟩,⟨Z787,(R u37 Z1912 37),Z3335,(R Z4047 u60 60)⟩,⟨Z1058,Z2260,Z3619,Z4125⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1408,Z2653,Z3916⟩,⟨Z570,(R u101 (R u65 Z1692 65) 101),Z2904,(R Z3993 u114 114)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1999 71) 101),Z3424,Z4067⟩,⟨(R u7 Z1135 7),(R (R Z2325 u105 105) u125 125),Z3710,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1200,Z2372,Z3786⟩,⟨(R u71 Z366 71),Z1514,(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨Z675,Z1860,(R (R Z3205 u122 122) u125 125),Z4015⟩,⟨Z932,Z2161,Z3509,(R Z4091 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1227,(R Z2432 u127 127),Z3861⟩,⟨Z469,(R u63 Z1571 63),(R Z2801 u114 114),Z3963⟩,⟨(R u71 Z748 71),(R u101 Z1890 101),Z3306,Z4035⟩,⟨Z1019,Z2230,Z3578,Z4110⟩⟩,⟨⟨Z189,(R (R Z1364 u25 25) u59 59),Z2487,Z3901⟩,⟨Z499,(R Z1628 u64 64),Z2862,Z3981⟩,⟨Z797,(R u101 Z1936 101),Z3351,Z4053⟩,⟨Z1097,Z2264,Z3652,Z4129⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1469 u25 25) u61 61),Z2660,Z3922⟩,⟨Z590,Z1726,Z2911,Z3997⟩,⟨Z875,Z2025,Z3436,Z4071⟩,⟨(R u71 Z1163 71),Z2340,Z3722,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4155 u60 60) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),Z2358,Z3759⟩,⟨(R u71 Z332 71),(R (R Z1497 u94 94) u125 125),Z2690,Z3930⟩,⟨Z599,(R Z1763 u114 114),(R u58 (R u57 Z2955 57) 58),Z4003⟩,⟨Z892,Z2034,Z3446,(R Z4076 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1212,Z2377,Z3803⟩,⟨(R u1 Z398 1),Z1553,Z2768,Z3951⟩,⟨(R Z699 u94 94),Z1867,(R u63 Z3231 63),Z4022⟩,⟨Z950,Z2170,Z3528,Z4096⟩⟩,⟨⟨Z158,(R Z1309 u25 25),(R Z2458 u64 64),Z3881⟩,⟨Z478,Z1584,(R u63 Z2808 63),Z3968⟩,⟨Z770,(R u101 Z1898 101),(R Z3315 u127 127),Z4040⟩,⟨Z1025,Z2241,Z3602,Z4116⟩⟩,⟨⟨(R Z269 u5 5),Z1396,(R (R Z2618 u49 49) u59 59),Z3908⟩,⟨Z520,(R (R Z1654 u92 92) u94 94),(R Z2883 u64 64),Z3986⟩,⟨Z804,(R u101 Z1941 101),Z3384,(R Z4059 u114 114)⟩,⟨Z1109,Z2269,Z3666,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1191,Z2365,Z3763⟩,⟨(R u7 Z339 7),Z1503,(R Z2696 u114 114),(R Z3934 u60 60)⟩,⟨Z628,Z1813,(R u123 (R u121 Z3029 121) 123),Z4008⟩,⟨Z907,Z2059,Z3458,Z4081⟩⟩,⟨⟨Z88,Z1219,Z2382,Z3827⟩,⟨Z440,(R u63 Z1562 63),Z2783,Z3955⟩,⟨Z705,(R u37 Z1873 37),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4027⟩,⟨Z992,(R Z2195 u59 59),Z3550,Z4103⟩⟩,⟨⟨Z163,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2474,Z3885⟩,⟨Z482,(R Z1604 u127 127),(R u63 Z2821 63),Z3973⟩,⟨Z776,(R u37 Z1906 37),Z3324,(R Z4044 u114 114)⟩,⟨(R Z1046 u5 5),Z2253,Z3616,(R Z4121 u114 114)⟩⟩,⟨⟨(R u7 Z306 7),Z1402,Z2648,Z3913⟩,⟨Z554,Z1659,Z2896,Z3990⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 (R u7 Z1974 7) 37),Z3390,Z4063⟩,⟨(R Z1124 u94 94),(R u101 Z2304 101),Z3696,(R Z4141 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1197,Z2369,Z3782⟩,⟨Z360,Z1511,(R (R Z2722 u49 49) u61 61),Z3941⟩,⟨(R Z647 u69 69),Z1839,(R u123 Z3084 123),Z4012⟩,⟨Z922,(R u58 Z2136 58),Z3503,Z4087⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1224,(R u63 Z2392 63),Z3831⟩,⟨Z452,(R u63 Z1566 63),Z2795,Z3960⟩,⟨(R u71 Z739 71),(R u37 Z1883 37),Z3303,(R Z4031 u60 60)⟩,⟨Z996,Z2225,Z3574,Z4107⟩⟩,⟨⟨Z186,Z1347,Z2484,Z3898⟩,⟨Z488,Z1611,(R Z2856 u127 127),(R Z3977 u60 60)⟩,⟨Z790,(R u101 Z1932 101),Z3338,Z4048⟩,⟨Z1067,Z2261,Z3620,(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 Z319 71),Z1411,Z2654,Z3917⟩,⟨Z571,(R u101 (R u65 Z1698 65) 101),Z2907,Z3994⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3432,Z4068⟩,⟨(R u7 Z1139 7),Z2329,Z3715,Z4145⟩⟩⟩,⟨⟨⟨Z61,Z1201,Z2373,Z3787⟩,⟨(R u71 Z367 71),Z1515,Z2753,Z3945⟩,⟨Z676,Z1862,(R (R (R Z3206 u94 94) u122 122) u125 125),Z4017⟩,⟨Z935,(R (R Z2164 u105 105) u122 122),Z3510,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1228,(R Z2433 u127 127),Z3866⟩,⟨Z470,(R u63 Z1572 63),(R Z2802 u114 114),Z3964⟩,⟨(R u71 Z749 71),(R u101 Z1891 101),Z3307,Z4036⟩,⟨(R Z1020 u92 92),Z2232,Z3579,(R Z4111 u60 60)⟩⟩,⟨⟨Z190,(R (R Z1365 u25 25) u59 59),(R Z2564 u49 49),Z3902⟩,⟨Z500,(R Z1629 u64 64),Z2869,Z3982⟩,⟨Z798,(R u101 Z1937 101),Z3353,Z4055⟩,⟨Z1098,Z2265,Z3654,Z4132⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1470 u25 25) u61 61),Z2663,Z3924⟩,⟨(R Z595 u92 92),Z1728,(R u58 (R u57 Z2951 57) 58),Z3999⟩,⟨Z876,Z2028,Z3437,Z4072⟩,⟨(R u71 Z1165 71),Z2342,Z3724,(R Z4150 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4156 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1175 71),Z2359,Z3760⟩,⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2691,Z3931⟩,⟨Z602,Z1773,(R u58 (R u57 Z2956 57) 58),Z4004⟩,⟨Z895,Z2054,Z3449,Z4077⟩⟩,⟨⟨(R u65 Z69 65),Z1213,Z2378,Z3823⟩,⟨(R (R Z410 u25 25) u41 41),Z1554,Z2771,Z3952⟩,⟨(R Z701 u94 94),Z1868,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4024⟩,⟨Z952,(R (R Z2191 u41 41) u59 59),Z3530,(R Z4097 u60 60)⟩⟩,⟨⟨Z159,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z2460 u64 64),Z3882⟩,⟨Z479,Z1585,(R u63 Z2811 63),Z3970⟩,⟨Z771,(R u101 Z1899 101),Z3319,Z4041⟩,⟨Z1028,Z2250,Z3613,Z4117⟩⟩,⟨⟨Z287,Z1397,(R Z2619 u59 59),Z3909⟩,⟨Z522,(R (R Z1655 u92 92) u94 94),(R Z2884 u64 64),Z3987⟩,⟨Z806,(R u37 (R u7 Z1962 7) 37),Z3385,Z4060⟩,⟨Z1114,Z2271,Z3670,(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1193,Z2366,Z3764⟩,⟨(R u7 Z340 7),Z1504,(R Z2697 u114 114),Z3936⟩,⟨Z631,Z1817,(R u123 (R u121 Z3039 121) 123),Z4009⟩,⟨(R Z913 u114 114),Z2060,Z3479,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1221,Z2383,Z3828⟩,⟨Z441,(R u63 Z1563 63),Z2788,Z3956⟩,⟨(R u7 Z725 7),(R u37 Z1874 37),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z4028 u114 114)⟩,⟨Z993,(R Z2218 u105 105),Z3564,Z4104⟩⟩,⟨⟨Z164,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2476,Z3886⟩,⟨Z483,(R Z1605 u127 127),(R u63 Z2824 63),(R Z3974 u114 114)⟩,⟨Z777,(R u37 Z1907 37),Z3328,Z4045⟩,⟨Z1051,Z2257,Z3617,Z4123⟩⟩,⟨⟨(R u7 Z315 7),Z1405,Z2650,Z3914⟩,⟨Z568,(R u37 (R u1 Z1666 1) 37),Z2898,Z3991⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1988 71) 101),Z3397,Z4065⟩,⟨(R Z1126 u94 94),(R u101 Z2311 101),Z3707,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1198,Z2370,Z3783⟩,⟨(R u71 Z362 71),Z1512,(R u101 Z2729 101),Z3942⟩,⟨Z652,Z1842,(R (R Z3104 u92 92) u122 122),Z4013⟩,⟨Z924,(R Z2139 u41 41),Z3505,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1225,(R u63 Z2394 63),Z3832⟩,⟨Z453,(R u63 Z1568 63),Z2799,Z3961⟩,⟨(R u71 Z745 71),(R u37 (R Z1888 u5 5) 37),Z3304,Z4032⟩,⟨(R Z1017 u92 92),Z2227,Z3575,(R Z4108 u114 114)⟩⟩,⟨⟨Z187,Z1349,Z2485,Z3899⟩,⟨Z493,Z1623,(R Z2858 u127 127),Z3978⟩,⟨Z794,(R u101 Z1933 101),Z3339,Z4050⟩,⟨(R Z1072 u69 69),Z2262,Z3645,(R Z4127 u60 60)⟩⟩,⟨⟨(R u71 Z320 71),Z1447,Z2657,Z3920⟩,⟨Z572,Z1712,Z2908,Z3995⟩,⟨Z865,Z2011,Z3433,Z4069⟩,⟨(R u7 Z1145 7),Z2330,Z3716,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1202,Z2374,Z3789⟩,⟨(R u71 Z368 71),Z1516,Z2754,Z3947⟩,⟨Z678,Z1863,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4018⟩,⟨Z938,(R (R Z2166 u105 105) u122 122),Z3512,Z4093⟩⟩,⟨⟨Z141,Z1231,(R Z2434 u127 127),Z3868⟩,⟨Z472,Z1580,(R Z2804 u114 114),Z3965⟩,⟨(R u71 Z751 71),(R u101 Z1892 101),Z3308,Z4037⟩,⟨(R Z1021 u92 92),Z2234,Z3589,Z4112⟩⟩,⟨⟨Z261,(R Z1366 u59 59),Z2594,Z3904⟩,⟨Z503,(R Z1630 u64 64),Z2875,Z3983⟩,⟨Z800,(R u101 Z1938 101),Z3359,Z4056⟩,⟨Z1099,Z2266,Z3656,Z4133⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z1473 u25 25) u61 61),Z2666,Z3926⟩,⟨(R Z596 u92 92),Z1749,(R u58 (R u57 Z2952 57) 58),Z4000⟩,⟨Z877,Z2029,Z3439,(R Z4073 u114 114)⟩,⟨(R u71 Z1169 71),Z2345,Z3746,Z4151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294977 ok2294977)
