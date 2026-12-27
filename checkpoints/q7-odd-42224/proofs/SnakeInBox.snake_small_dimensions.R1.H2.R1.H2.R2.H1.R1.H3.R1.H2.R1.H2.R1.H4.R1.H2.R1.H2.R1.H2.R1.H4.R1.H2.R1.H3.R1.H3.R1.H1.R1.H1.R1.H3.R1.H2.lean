import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2453167 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040583343) (lf 1013431976446263456) (lf 2064579)) (node (lf 7674638256168252833928) (lf 33539064504349) (lf 59930162339885) (lf 7674638256168252833928)) (node (lf 32437673631771) (lf 1646665) (lf 3522845) (lf 32437673631771)) (node (lf 125906229436549) (lf 103367511432038939215151126) (lf 12483354682) (lf 125906229436549))) (node (node (lf 10000375941) (lf 11363464596172608782372) (lf 127558718357668) (lf 16913186902)) (node (lf 117108257235091) (lf 34638576148511) (lf 974931) (lf 117108257235091)) (node (lf 4228128799) (lf 1794253) (lf 3408183) (lf 4228128799)) (node (lf 6715398561535624495238) (lf 48933972287513) (lf 109961363914776) (lf 6715398561535624495238))) (node (node (lf 79791760533807327459983364) (lf 105015642742935) (lf 57731273498697) (lf 79791760533807327459983364)) (node (lf 1237015) (lf 7121298999747529801888) (lf 2072763) (lf 1237015)) (node (lf 106113677861009) (lf 1712335) (lf 3490133) (lf 106113677861009)) (node (lf 128105521160357) (lf 1810525) (lf 116559507521576) (lf 128105521160357))) (node (node (lf 112711552966797) (lf 3825639449) (lf 128108608659657) (lf 112711552966797)) (node (lf 7896026205551422750854) (lf 117111747322053) (lf 3514795) (lf 7896026205551422750854)) (node (lf 55528894341157) (lf 46734814781461) (lf 3457383) (lf 55528894341157)) (node (lf 130304812884133) (lf 9298154428528259072156) (lf 16912924726) (lf 130304812884133)))) (node (node (node (lf 1597573) (lf 106114751783085) (lf 6778806307) (lf 117661166649416)) (node (lf 10403111059) (lf 106115557187757) (lf 130307497500845) (lf 10403111059)) (node (lf 981886983818403986) (lf 110514274869385) (lf 3375401) (lf 981886983818403986)) (node (lf 8412526040113757855876) (lf 122060287959190) (lf 1695879) (lf 8412526040113757855876))) (node (node (lf 13221666949) (lf 101716973625493) (lf 108203214782563847118798918) (lf 2080992)) (node (lf 86321931657349) (lf 140200686117051) (lf 679987) (lf 86321931657349)) (node (lf 14966595743) (lf 1679437) (lf 3350935) (lf 14966595743)) (node (lf 22542605918217) (lf 119311441764553) (lf 126454038577176) (lf 22542605918217))) (node (node (lf 110511187370117) (lf 101167352037526) (lf 7047274569) (lf 110511187370117)) (node (lf 47832447000599) (lf 869299194036617376) (lf 1925307) (lf 47832447000599)) (node (lf 8264866511433774596240) (lf 1712209) (lf 3473751) (lf 8264866511433774596240)) (node (lf 8560118009301034123400) (lf 139103322218715) (lf 16912842796) (lf 8560118009301034123400))) (node (node (lf 1433745) (lf 101717107974297) (lf 128108541542600) (lf 1433745)) (node (lf 88520954929301) (lf 125908377247941) (lf 3211529) (lf 88520954929301)) (node (lf 99517413499043) (lf 12544200349672429617172) (lf 3482023) (lf 99517413499043)) (node (lf 8707709974640019669132) (lf 140202833862871) (lf 17047175226) (lf 8707709974640019669132)))) (node (node (node (lf 1597603) (lf 106114751733905) (lf 57731139264581) (lf 2064463)) (node (lf 29139004497941) (lf 139101174472885) (lf 140203773485287) (lf 29139004497941)) (node (lf 85837127663781805736280084) (lf 8560262142083443769540) (lf 3522857) (lf 85837127663781805736280084)) (node (lf 56628540153895) (lf 1777753) (lf 2064391) (lf 56628540153895))) (node (node (lf 1122439) (lf 101167217803412) (lf 131407277777063) (lf 17047535718)) (node (lf 117108257235077) (lf 140200686117039) (lf 974903) (lf 117108257235077)) (node (lf 8191210140627843104918) (lf 15906513101) (lf 3408201) (lf 8191210140627843104918)) (node (lf 89464347826477860678565896) (lf 123709622493385) (lf 13892812828) (lf 89464347826477860678565896))) (node (node (lf 110512261177481) (lf 31339772813353) (lf 7047258153) (lf 110512261177481)) (node (lf 118208171548823) (lf 811075) (lf 17114587327) (lf 118208171548823)) (node (lf 11476983971) (lf 123709085556881) (lf 3514795) (lf 11476983971)) (node (lf 58827831877675) (lf 123709890928845) (lf 117659824472116) (lf 58827831877675))) (node (node (lf 3288473609) (lf 106115288703145) (lf 16040960235) (lf 3288473609)) (node (lf 119307817394325) (lf 8412634141899923931268) (lf 3244303) (lf 119307817394325)) (node (lf 95119098552453) (lf 120960776315076) (lf 3219847) (lf 95119098552453)) (node (lf 11879702699) (lf 9371950412022486253726) (lf 1835200) (lf 11879702699)))) (node (node (node (lf 4630585349) (lf 3959873587) (lf 13134568226422339960868) (lf 16913170516)) (node (lf 46732801187861) (lf 139100905971869) (lf 909393) (lf 46732801187861)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 3473717) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 5973401673) (lf 92369177608216) (lf 100617059377319))) (node (node (lf 1122313) (lf 93696104730989123407855654) (lf 127558852591782) (lf 1122313)) (node (lf 117110136283269) (lf 106115691421881) (lf 64878166081592) (lf 117110136283269)) (node (lf 123705863954585) (lf 13758931085) (lf 3342667) (lf 123705863954585)) (node (lf 97318121824393) (lf 1008925627771322520) (lf 100066832859176) (lf 97318121824393))) (node (node (lf 7379454313395251101828) (lf 3825655849) (lf 860233) (lf 7379454313395251101828)) (node (lf 118209782210711) (lf 55531042054213) (lf 3252619) (lf 118209782210711)) (node (lf 29140078370853) (lf 6107603027) (lf 3506533) (lf 29140078370853)) (node (lf 1417261) (lf 123709890863261) (lf 12886392886) (lf 1417261))) (node (node (lf 14026940553) (lf 11584834534455804051498) (lf 16040943787) (lf 14026940553)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 3375385) (lf 7969822190145161576596)) (node (lf 125905424130181) (lf 990910679573102740) (lf 11275395112) (lf 125905424130181)) (node (lf 11745452199) (lf 1013431976714764496) (lf 14228676692) (lf 11745452199))))) (node (node (node (node (lf 1106053) (lf 1450033) (lf 1013430876934635680) (lf 2080835)) (node (lf 82814444134824463330082835) (lf 33539064438813) (lf 139104127639781) (lf 82814444134824463330082835)) (node (lf 32437539397651) (lf 99135754527527676485877828) (lf 3277089) (lf 32437539397651)) (node (lf 6641602578041397330052) (lf 103367511405016791359471638) (lf 1572999) (lf 6641602578041397330052))) (node (node (lf 11074117765) (lf 11363464596172608782356) (lf 129757741613220) (lf 17047404630)) (node (lf 99516339626131) (lf 106115691405495) (lf 974899) (lf 99516339626131)) (node (lf 4228112407) (lf 1925315) (lf 3506487) (lf 4228112407)) (node (lf 8486285992611741450374) (lf 5973385241) (lf 116558433779736) (lf 8486285992611741450374))) (node (node (lf 79791760605864921497911300) (lf 855785096552431766) (lf 57731273498665) (lf 79791760605864921497911300)) (node (lf 30238247673875) (lf 869299194305118384) (lf 2089195) (lf 30238247673875)) (node (lf 123705863905425) (lf 1695943) (lf 3539285) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 51133398294557) (lf 16912810024) (lf 6789194545579406164104))) (node (node (lf 918828892453707908) (lf 3825541145) (lf 128108608659625) (lf 918828892453707908)) (node (lf 1253401) (lf 125907840344261) (lf 3547567) (lf 1253401)) (node (lf 95119098552483) (lf 12544200349672429731908) (lf 3539303) (lf 95119098552483)) (node (lf 6936768500368374268044) (lf 1826911) (lf 17047142454) (lf 6936768500368374268044)))) (node (node (node (lf 1204359) (lf 106114751783081) (lf 7181492323) (lf 16913072200)) (node (lf 1220629) (lf 106115557187741) (lf 139104127393965) (lf 1220629)) (node (lf 981886983952621714) (lf 119311039013063) (lf 3408169) (lf 981886983952621714)) (node (lf 1368103) (lf 118761685827734) (lf 14228185172) (lf 1368103))) (node (node (lf 13221798021) (lf 103915996881045) (lf 108203214782563847118798886) (lf 16913301604)) (node (lf 99516339658901) (lf 106115691372719) (lf 1666396739890462770) (lf 99516339658901)) (node (lf 10671579287) (lf 6241755205) (lf 3547567) (lf 10671579287)) (node (lf 89464347826477860678582308) (lf 123709622509769) (lf 16912678936) (lf 89464347826477860678582308))) (node (node (lf 110512261111941) (lf 855785096552431766) (lf 7047274537) (lf 110512261111941)) (node (lf 100615582834835) (lf 869298094524989600) (lf 1794235) (lf 100615582834835)) (node (lf 2617548835) (lf 5436448841) (lf 3490135) (lf 2617548835)) (node (lf 8560118009301034107016) (lf 123709890977949) (lf 17047060524) (lf 8560118009301034107016))) (node (node (lf 1433759) (lf 106115288719529) (lf 128108541542568) (lf 1433759)) (node (lf 101715094462613) (lf 117111747289221) (lf 3227913) (lf 101715094462613)) (node (lf 125905692565667) (lf 121510599237829) (lf 3359091) (lf 125905692565667)) (node (lf 8707709976289488437388) (lf 123710025162911) (lf 1597632) (lf 8707709976289488437388)))) (node (node (node (lf 873787397950718084) (lf 797232803100295312) (lf 13134568226422340206660) (lf 2064591)) (node (lf 46731190542357) (lf 106115557073053) (lf 140203773452463) (lf 46731190542357)) (node (lf 85837127663781805736230924) (lf 7969930299079227113608) (lf 3522861) (lf 85837127663781805736230924)) (node (lf 88859811084653856798556166) (lf 48934106603593) (lf 2064519) (lf 88859811084653856798556166))) (node (node (lf 1237127) (lf 103366241058964) (lf 130857454854342) (lf 2081020)) (node (lf 117110136316053) (lf 140200686117023) (lf 7986798679) (lf 117110136316053)) (node (lf 1297054836638023696) (lf 14027432077) (lf 3490121) (lf 1297054836638023696)) (node (lf 97318121824421) (lf 123709622493337) (lf 16912711708) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 31339772813337) (lf 7047258185) (lf 110512261243017)) (node (lf 118209782161559) (lf 1614019) (lf 140203706269886) (lf 118209782161559)) (node (lf 93469629776035) (lf 123709085524113) (lf 3375461) (lf 93469629776035)) (node (lf 102815948431523) (lf 139103322218709) (lf 16912908340) (lf 102815948431523))) (node (node (lf 10805715085) (lf 106115288703129) (lf 1941739) (lf 10805715085)) (node (lf 119309428007061) (lf 8412670172895966150788) (lf 3260687) (lf 119309428007061)) (node (lf 125905692598437) (lf 120960776315028) (lf 3416479) (lf 125905692598437)) (node (lf 11879702695) (lf 123710025212065) (lf 2064576) (lf 11879702695)))) (node (node (node (lf 2483200005) (lf 3691405331) (lf 128108474179749) (lf 17047388244)) (node (lf 46732801122309) (lf 9298010295745849426076) (lf 893009) (lf 46732801122309)) (node (lf 8117414157133615939724) (lf 8560262142083443753096) (lf 3506485) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 48934106505241) (lf 98966247473176) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 93696104730989123407855638) (lf 130857387475110) (lf 22541666164741)) (node (lf 6641530511650192507012) (lf 106115691421873) (lf 2089213) (lf 6641530511650192507012)) (node (lf 123708011454623) (lf 15906611405) (lf 3375445) (lf 123708011454623)) (node (lf 128104984289447) (lf 1794139) (lf 12886278184) (lf 128104984289447))) (node (node (lf 24740957888517) (lf 3825655833) (lf 860201) (lf 24740957888517)) (node (lf 6715326495144419672198) (lf 46734143692805) (lf 3326211) (lf 6715326495144419672198)) (node (lf 55528357437477) (lf 5704933395) (lf 3539301) (lf 55528357437477)) (node (lf 90673421238057828838834188) (lf 139103322218653) (lf 13087719478) (lf 90673421238057828838834188))) (node (node (lf 11879587985) (lf 11584834534455804051482) (lf 1941613) (lf 11879587985)) (node (lf 7969822186296669536392) (lf 7896134315035445444742) (lf 3473689) (lf 7969822186296669536392)) (node (lf 99517413499013) (lf 1761367) (lf 11543830572) (lf 99517413499013)) (node (lf 12819226795) (lf 8302034753247350751392) (lf 14362894422) (lf 12819226795))))) (node (node (node (node (lf 1204357) (lf 3288703017) (lf 6913040483) (lf 2080963)) (node (lf 10134659219) (lf 33538661785629) (lf 130307900350637) (lf 10134659219)) (node (lf 50031738724379) (lf 99135754527523827993837576) (lf 3162407) (lf 50031738724379)) (node (lf 8412526040113757855906) (lf 119311441649815) (lf 1597575) (lf 8412526040113757855906))) (node (node (lf 13221601413) (lf 11363446580124630417428) (lf 1062977070777794724) (lf 15436873830)) (node (lf 117108525670547) (lf 106115691405487) (lf 811091) (lf 117108525670547)) (node (lf 10805829783) (lf 1925339) (lf 3522871) (lf 10805829783)) (node (lf 8486322024707295297670) (lf 5973286937) (lf 117657945423896) (lf 8486322024707295297670))) (node (node (lf 92918464454789) (lf 104465954168998) (lf 860263) (lf 92918464454789)) (node (lf 47830433718291) (lf 869299194305118368) (lf 2089179) (lf 47830433718291)) (node (lf 123708011454617) (lf 1827023) (lf 3359063) (lf 123708011454617)) (node (lf 8560118009301034123428) (lf 51132995575837) (lf 17047027752) (lf 8560118009301034123428))) (node (node (lf 9961593105864873607174) (lf 106115288719541) (lf 128108608430249) (lf 9961593105864873607174)) (node (lf 84628054252200188107210772) (lf 125908377215173) (lf 3383707) (lf 84628054252200188107210772)) (node (lf 99517145063587) (lf 12544200349672429731860) (lf 3285391) (lf 99517145063587)) (node (lf 8707709976289488486564) (lf 123710025195735) (lf 13087752250) (lf 8707709976289488486564)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 6913024035) (lf 17047289928)) (node (lf 15944596496403) (lf 106115557138605) (lf 1135037413930401964) (lf 15944596496403)) (node (lf 1286173) (lf 128107132035269) (lf 3457321) (lf 1286173)) (node (lf 30239321546787) (lf 999917878962077846) (lf 14362402902) (lf 30239321546787))) (node (node (lf 73735) (lf 103366442524836) (lf 108203214755541699262988326) (lf 17047519332)) (node (lf 117108525703317) (lf 106115691372703) (lf 974951) (lf 117108525703317)) (node (lf 14966579355) (lf 14027432133) (lf 3178821) (lf 14966579355)) (node (lf 89464347826474012186542088) (lf 123709622509721) (lf 17046896664) (lf 89464347826474012186542088))) (node (node (lf 92919001391241) (lf 104465886920854) (lf 860261) (lf 92919001391241)) (node (lf 118207768879251) (lf 565315) (lf 16980484317) (lf 118207768879251)) (node (lf 11208532131) (lf 5436416017) (lf 3539287) (lf 11208532131)) (node (lf 32438747504683) (lf 139103053766869) (lf 100067638165556) (lf 32438747504683))) (node (node (lf 927837191354318982) (lf 106115288719513) (lf 128108541313192) (lf 927837191354318982)) (node (lf 88520954929289) (lf 125908377182341) (lf 3162383) (lf 88520954929289)) (node (lf 125906229436579) (lf 119311307415701) (lf 3252619) (lf 125906229436579)) (node (lf 4228259887) (lf 140202833862815) (lf 13423345736) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 13134568226422340206628) (lf 2080847)) (node (lf 46732801155093) (lf 139101174472877) (lf 1076488969238724782) (lf 46732801155093)) (node (lf 103914654638229) (lf 8560226109437932765320) (lf 3375413) (lf 103914654638229)) (node (lf 100616656707747) (lf 5973401685) (lf 2080775) (lf 100616656707747))) (node (node (lf 1368199) (lf 846777897163456660) (lf 130857454854310) (lf 1368199)) (node (lf 117108525670533) (lf 140200551833775) (lf 7986798647) (lf 117108525670533)) (node (lf 123705863954589) (lf 14832738501) (lf 3195211) (lf 123705863954589)) (node (lf 92919941079177) (lf 119311307448473) (lf 17046929436) (lf 92919941079177))) (node (node (lf 6198790635083801870468) (lf 3825655861) (lf 7047258153) (lf 6198790635083801870468)) (node (lf 100615985488019) (lf 1630403) (lf 3195139) (lf 100615985488019)) (node (lf 1351717) (lf 941365585509941392) (lf 3391845) (lf 1351717)) (node (lf 1053944579064430763) (lf 123709890928797) (lf 17047126068) (lf 1053944579064430763))) (node (node (lf 10805715081) (lf 101716973658265) (lf 15906726059) (lf 10805715081)) (node (lf 6789122479188201341064) (lf 1630279) (lf 3293455) (lf 6789122479188201341064)) (node (lf 99517145063557) (lf 118761551593620) (lf 3383707) (lf 99517145063557)) (node (lf 12819243183) (lf 123710025179297) (lf 2080960) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 3959840787) (lf 129757943210180) (lf 15034138710)) (node (lf 86321931657363) (lf 1564735) (lf 13577299093589848621104) (lf 86321931657363)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 3522869) (lf 8117414157133615890572)) (node (lf 127005875298467) (lf 5973401625) (lf 100065759117336) (lf 127005875298467))) (node (node (lf 22541666230281) (lf 93696104703966975552176150) (lf 1908841) (lf 22541666230281)) (node (lf 7822122132367603810436) (lf 106115691421857) (lf 2072811) (lf 7822122132367603810436)) (node (lf 106113677893785) (lf 14832738445) (lf 3391829) (lf 106113677893785)) (node (lf 97318121808009) (lf 14967087323) (lf 13087604776) (lf 97318121808009))) (node (node (lf 95118293082253) (lf 31339638497305) (lf 7047028777) (lf 95118293082253)) (node (lf 7895918115861830975622) (lf 55531042086981) (lf 3416479) (lf 7895918115861830975622)) (node (lf 55528894308389) (lf 5839151123) (lf 3359079) (lf 55528894308389)) (node (lf 130304007577765) (lf 139103053717709) (lf 15033876534) (lf 130304007577765))) (node (node (lf 14027071633) (lf 1548349) (lf 59930565189677) (lf 14027071633)) (node (lf 7969822190145161576584) (lf 8486430125394151096454) (lf 3490073) (lf 7969822190145161576584)) (node (lf 125906229502117) (lf 48934106488855) (lf 12080701492) (lf 125906229502117)) (node (lf 12819226791) (lf 1013431976714764448) (lf 15302418532) (lf 12819226791))))) (node (node (node (node (lf 1335429) (lf 3288670225) (lf 7181475939) (lf 116561655005256)) (node (lf 10403094675) (lf 106115557187765) (lf 139104127590605) (lf 10403094675)) (node (lf 120409073885339) (lf 114912455614661) (lf 3309863) (lf 120409073885339)) (node (lf 8412490009117514285188) (lf 122060287959238) (lf 13422878792) (lf 8412490009117514285188))) (node (node (lf 11074183301) (lf 11363464594523139899412) (lf 1892455) (lf 2064608)) (node (lf 117110136283283) (lf 106115691405471) (lf 811059) (lf 117110136283283)) (node (lf 12819112095) (lf 1053962173398220994) (lf 3359035) (lf 12819112095)) (node (lf 1384489) (lf 123709622509781) (lf 15033630744) (lf 1384489))) (node (node (lf 92919001325701) (lf 104465954168982) (lf 7047274569) (lf 92919001325701)) (node (lf 30238650343447) (lf 869299194305052832) (lf 2089147) (lf 30238650343447)) (node (lf 123708011454609) (lf 1958095) (lf 3408215) (lf 123708011454609)) (node (lf 8560118005452542083208) (lf 123709890978005) (lf 13087637548) (lf 8560118005452542083208))) (node (node (lf 1302673) (lf 101717107974313) (lf 128108474212521) (lf 1302673)) (node (lf 84628054252196339615170568) (lf 125907571875973) (lf 3178761) (lf 84628054252196339615170568)) (node (lf 125905424130211) (lf 12544182333624451366932) (lf 3408241) (lf 125905424130211)) (node (lf 8707709976289488486540) (lf 140202833862875) (lf 16912957498) (lf 8707709976289488486540)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 1876069) (lf 14228774996)) (node (lf 46731190509587) (lf 106115557138589) (lf 1957999) (lf 46731190509587)) (node (lf 51129237020685) (lf 128107668971721) (lf 3506473) (lf 51129237020685)) (node (lf 30239724216359) (lf 122060220711062) (lf 15301927012) (lf 30239724216359))) (node (node (lf 319495) (lf 103366442524820) (lf 108203214782563847118569510) (lf 16913317990)) (node (lf 99516071190661) (lf 140200686117047) (lf 974935) (lf 99516071190661)) (node (lf 12819095703) (lf 14832771277) (lf 3195205) (lf 12819095703)) (node (lf 89464347826477860678582280) (lf 119311441666201) (lf 13087506460) (lf 89464347826477860678582280))) (node (node (lf 110511187435657) (lf 1515577) (lf 7047258185) (lf 110511187435657)) (node (lf 100615985504407) (lf 680003) (lf 139104060407996) (lf 100615985504407)) (node (lf 11476967587) (lf 123709085556937) (lf 3318163) (lf 11476967587)) (node (lf 32438613270563) (lf 139103053766813) (lf 13087703092) (lf 32438613270563))) (node (node (lf 2214731785) (lf 101717107875993) (lf 128108407095464) (lf 2214731785)) (node (lf 119307817394327) (lf 7822338331541218279556) (lf 3211535) (lf 119307817394327)) (node (lf 99517413531813) (lf 121510330671253) (lf 3187075) (lf 99517413531813)) (node (lf 4228243495) (lf 9371954918371161129118) (lf 14362869846) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 13134550210374361710628) (lf 2080975)) (node (lf 46731190509573) (lf 139101174472861) (lf 1144045712696787118) (lf 46731190509573)) (node (lf 121508719730837) (lf 8560262138234951729288) (lf 3391797) (lf 121508719730837)) (node (lf 127004935774371) (lf 48934106603545) (lf 2080903) (lf 127004935774371))) (node (node (lf 1630343) (lf 1499191) (lf 1071984270166769830) (lf 1630343)) (node (lf 117110136348821) (lf 140200551833759) (lf 7986667575) (lf 117110136348821)) (node (lf 106113677910169) (lf 15906480325) (lf 3244363) (lf 106113677910169)) (node (lf 128104447402149) (lf 123709622395033) (lf 98967321215016) (lf 128104447402149))) (node (node (lf 7379382255801213173892) (lf 31339772715033) (lf 57731139051561) (lf 7379382255801213173892)) (node (lf 118209782145171) (lf 1613893) (lf 3227907) (lf 118209782145171)) (node (lf 55528357404707) (lf 5839167571) (lf 3457381) (lf 55528357404707)) (node (lf 1053944579064422562) (lf 139103322218701) (lf 102266795671606) (lf 1053944579064422562))) (node (node (lf 11879456905) (lf 106115288604825) (lf 1958123) (lf 11879456905)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 3522835) (lf 7969714099905612644488)) (node (lf 125906229469349) (lf 120960574849172) (lf 10470088732) (lf 125906229469349)) (node (lf 16040468655) (lf 123709890961617) (lf 13423370312) (lf 16040468655)))) (node (node (node (lf 13221568645) (lf 1482805) (lf 129757943210148) (lf 126458199326806)) (node (lf 99516071190675) (lf 34638576148527) (lf 974947) (lf 99516071190675)) (node (lf 1302559) (lf 1679555) (lf 3359031) (lf 1302559)) (node (lf 127005875364007) (lf 5973385289) (lf 12886147096) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 93696104730988573316399126) (lf 7047274597) (lf 40134926082057)) (node (lf 7822230220957683957892) (lf 106115691389105) (lf 2072795) (lf 7822230220957683957892)) (node (lf 123708011454621) (lf 15906480269) (lf 3473749) (lf 123708011454621)) (node (lf 128104984289445) (lf 14967070875) (lf 109962437656616) (lf 128104984289445))) (node (node (lf 95118293049477) (lf 3825639465) (lf 7047028777) (lf 95118293049477)) (node (lf 7896026205551489900678) (lf 97926681079912863791333380) (lf 3482023) (lf 7896026205551489900678)) (node (lf 55528088969221) (lf 1744981) (lf 3408231) (lf 55528088969221)) (node (lf 130304812916909) (lf 139103053652125) (lf 126456051843126) (lf 130304812916909))) (node (node (lf 14027202705) (lf 33539064504365) (lf 7315693613) (lf 14027202705)) (node (lf 7969822190145161560200) (lf 8486466157489704943750) (lf 3522841) (lf 7969822190145161560200)) (node (lf 125905692565637) (lf 103367511432038939215151174) (lf 12214919222) (lf 125905692565637)) (node (lf 16040452263) (lf 1013431976714698912) (lf 2064451) (lf 16040452263))))))
set_option maxRecDepth 524288 in
private def p2453167 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x155429e8411082e025c04784a5080e1024000836309ae0f0c26c82298a6e0c720e0c229081e0dfc1178233038211ba359c2650be908a625d843d06fe165c30286b30d7a08a411583df036e18d404285ad0492178c12d86bf896212e235ec43d0d111aee25d86a88d6f09c42fa46b3881e11ba344c37f09761a24354c2910be91a2625d822d049e12e425885f504ca178a208c53d0aaa1042329c6570a1512ae2028412889f034c1c5412b85b2113c20c4089811204aa208c417094a0d9a1e7c2d90ca50a5e1e78297099d0fbe069824686ff12ec2ea86050c2e12f41f783cf095617d414b84bb0c0a185c1bf8623082213042f482170d0212f435884cf08f6121c245862d0b9611340b082210a32137c2ab8683882a127c25c83a3079318a41e485ac8ce712b431844ab897618341cf83ef0baa0dfc3118411095615ae22c84b88a83118c20f44ab897612ac2fa44e1812a0d9a255c4bb093e183430284bd0c2e0f3c1bf862308220a5c22c84cf098212ec2f482170c0a185c34084bd08f6121c24586b10c5a172c16c81610d12104a1f7c4bb0baa0dfc3118411098217a410b86050c2e1a042da82810132088c28b851b09ba138428585410ad618c41f7860d073e116425c84a109620d9c2f182d705b218b424386a9084610740aa84630b8a17d414a85cb040a06ac0d8818b007e16b4069826d04910fbe25d837f0c46181430b8681097e12f417c86830b5a0ebc339838701a212ac1f74683898212ec2f482810132085c1bf86230822088c28d84e10a82146426f855707461a0c21e846108ca12e431685c5093e12840ae83650bea10541e0847b08fe133c14a85ca8d070be425d8617097a10e421981ff092d15ae25d85d506fe188c20884ad0ad616b41d1864c8ad712ec2ea837f0c4610442a2860d099b181430b8681097a13343144545895a0e7c272c44909711336302861709570f242fa44118976185c2cb8605097e093c12f825504c217142f185ad0bea034c3338249048e066c156806d0282013407e83ad075e0fbc17e838e86ff12ec30286170d0212f41bf808b013202542da85ad079e17d414b813d099e0cfc08e437f897612f426085e90c0a185c34086b1072a12bc10b837f08f61334243848b0c5a172c2268161044e146426f85570972106413082d90bea18a42d686830c190dfe25d837f095618b21bfc4bb098217a410b84bd0c0a185c34086b1082217d413085ad04aa178c12f85c5049e0d5c1ca84af0b2e1acc16b82e3065a0cd41b3860d0a76150427284e10a8a146c1138155083e118c31882f70c520dfc0a283e307fd12ae25d84c10bd2085c25e86050c2e1a0435884110bea09842d682550bc6097c2e2824f06ae0e5425786b706ce14ec2a084e509c215ac28d84ab044e10140aa81610c62172c0cd8295041a092416586b981da070a35bc4bb098217a410b84bd0c0a185c34086b1082217d413085ad05b2183435ac62907930f24341c1450d051ace211841d02ce06dc0bc82490196004a341c3b70d0510461ab8395095e088c28a851b09ca13842b58541095612e42f28411087a0b5c20e862c8d63185c302827d050209fc2da85cb079e122c26742e18976181430b8681097a0b820fcc1950489075e174842282a307e40a881d6825704ac08544fd8aa213f2357c2e7084107d61ef81c7038a07d403b806c803f1a4c0bc81c7083e108419b801f05dd1ab6127825904c6178c2d686ab81a60922354c4870d4f185c30286a58d4618a2241c2910d4612fc24146a3899e12f41e446a185f2118421c4239896a064411c469f888606440d541898aea15120c2c185000e062234ec141042209dc164469b82f2071a34cc2e906e11a5e172846108411a561b884bd097e0ba4193469382f20bb42104691819e01b2170c3cd05c20dc2347c5b5097616ca346c40508291a2e17f846505f50e061ab83808d131904110468785ca1072342c44d09710a6614c8684854f05dc11842a5854a0a9a342c22f045a028c1ef4683869e100a340c4bd097e0c9a33fc2b1056601b233ec1c9029a072a33dc2a3048d19e60cc806c8cef13b41b346758336071a339c2f9071519c617284208cdf0654124466d80260b4c16a83168cd708943208416854f0a9c03646698aae15a429f466783321982332c1f50cc7049c03646618556090a32fc20b0332072232ec4df0a31140627185008ae714f42b985668cb70a4431a4659841601b232bc5730aa918d613a86348cab133c25e83cc8ca70d5c1b34651813e08ba327c20d02de09c40e145f98bf2004a2f2c357072a0d9a2c0c5e50b02004a326c44509711926233827502ee071a241c4830c9114d608885088a3f147c2ba84f889df019418e84ef0ae214d2292c4e30a49192e116822f014e0f7a324c487064d18261ce86088a3b138c28e44ed83ce146a273c065008613b42b784e68c8f056411046458276051c03641e789c215020a7c1eb03ce053c0eb455d84e20b0a089c5750ab904462ba851e80b7044c088805b0206040426ac00100ca13542b884ee8c87000426c84d68c83146431fc5690aad0f7610a8222879b0f341ee83268c7b15cc29e43c987920f5c193463b80020c7426b856d0a6d18e62b9851687bf05940ba801286470c8c00943cf879e0f7c193463785ca0dc231ac22d045e027c05781650025) (ReplayFast.packedGroup 6 0x4a2b0c5fb002515462d780128a9f17f4009454b8c0a004a299c5bd002514be2e380128a5317dc00942d585aa004a18fc31f00250b4e1698012800314a400040658a9e0192295c5710a5d14162b78504810714ac04145118a561442289c52b0a2513de2a8854a89eb154429944f18ad21582041c4f70105019627a806489b713c4032400189b6000202dc28300b5145e1378516803f002400f43cd85a20f32273c39509b100b601684e6825b0f440964647887e1a3224bc2d50d151256135865e86ab014c3244193805e064a16fc2cd05bd010e0168042808300b402042ef85a60bba02cc03100b10156018805480af00c402b434186820d5206ec03301b9038601980e081b700cc06d40df8066037a0d1c03503450d1e1a38494834300d40d041a5806a0692178c2d305e10fc61a38496868b0d141f842ff85aa0bfa17dc2d505f50bf616a82fc88571014215457585f210ca205c2f9081513ce27980648a4f15d4293463580f6199206bc0d7048d180e22f84b88bc703040c5823c8b2b0364123456d833209122b2c26104be16622afc05301fd155e22984b8871b0be41c644f38aca13ca11cc21504710bce16982f28aab04341f0453d84aa12c422a84b88a730be41c34537844a0b840d54361894a0d8420b4535819a0e2228bc247048a033c33c450d819603d2285c25f0c8d13fe01380be877b0ef41c342ab855a0aac03644eb84aa097c2dc44e3842a191a26fc2110cb1137615a82b700d9133606980fc897f013404044bd86ae0e0a025c04b0d3512ae02881c8893715b4275448b84d6199a243c22309da0d9218ec5390639120e20284430d3e194c20a446b842a08f2208c281044507f6124824703fa198a206c243036a08c2205c053062d0f36205840d0c750f260ae8385842a0892175c2d909550b8632e850c83e3032425b823a8383083c104806c830f0a341164129897602f41e4861a822b12ec30b84bd0c0a02f430d83cd0d02061c2d68629022a18b424382e90d2a1074211865506ee0e441d3843d0456188c1c285d4822b12ec31481870b5a185c25e8605017a186c1e681c10baa04540f88372822b12ec05e861b011611ac17086170c0a061c20886550d0212f41e68629025a04540e0837105d602ec04284bf065a0fe409483f107160bd416b860d0baa13042f486b1042e16b413083a508b2088c28b851909ba137c2988557060612e424f849b082511ae25d81c10baa18a40c385ad017a186c0f8c39107620e9c306862304c207c2208c4bb097a181430b86810382175431481870b5a02f430d83cd066e0dc41c883a70c4611341c2c26109b1070625d8629030e16b430b84bd0c0a02f430d83cd0d02165c35d8655066e0dc42fa83850b8a098c0e043df89c613fa1e4c391074a0b84306438584e2192a0c3c4bb0c2e12f430280bd0c360f3434085f5030e18a21bfc4050851061e0a28186852f12ec26641f1895e15aa0e0c39107620e9c306862308be13620c3c3b3025b100c1968370817b12ec05e85f4821704b4085414f89be14320a4c1f103a903c60cd8244817b12ec1bf80bd0b8a0a4407883b90c5a18142cb86350b5a0e8c2f1825b09621a12078c37f052212ec05e85c504e208bc3028597045a0f7c04286170cce092412381b3055a01b416581470c5102f605e84bb0382183430286170d0212f413183c8817b0dfc25d84110c5a115414880bd070a08b205ec37f097610443168455070a12ec0e0860d06fe0a44208862d08aa03c41178203034e0d7c30286170d02130425e82c30596049c0a486b50179052630b8605052e122c10285ca817b009c05e800d030e122c26786a3067a0524034814e81e312ec1bf80f1070b099413985e30b5a0c562588201874612e2078c4bb0c0a185c340837f052211ac0aa84110c5a120c0d5818b036200e40e0860d0b2e12f411782010a6a0cdc18a831b070a142c17f80f1086a0b2c0fb8496870b0be41c2863104921a7c2f145358976181430b837f05221a92235c331065e133a100c4bb02aa104431684830356070430686050c2e1a0425e86b506fe0a4425d818b0822069c0e0860d0c2e142c25e84bb08d60be421d849703ee0804161450b897616b41d1862309b312bc25c44838a1613742aa837f052212ec0e0860d0c0a185c34084bd090611ec341448389761a9a208c37f0976181430b84830c510ee60bb8271045908ce0be823286530ce421141c189760dfc35484bb0c0a185c34081c10c5a121c35241f58a6a06ba0e0c45303820b64180837f0976185c2cb8605073e07d42e28329049e096413185e30b5a17d4148822d045e05540458027013e104400984dd029a151c35682490c460bec06084af06ae10e41c182f70c610ca625d83290bc60e7c16c837f0772055423786a901160dfc25d86b3045d11be25c849f0942105c334836687730e7c3444329873e1afa14cc0d7049107d61bf84bb0d6e0a641cf81c106fe12ec30286170b2e12e42a284b1095e18c42f186230336092412280d701b207d214cc4bb0c0a165c1bf824f053216d41cf82d906020d7c30b86810652180c2ca86150bea0a4432d822f045a16b40aa83df04b611bc04285e309ba0924333855f0316066c0d9863105fa12b4202842d05ee188c165838b0c8a0ee20e0c30106fe12ec1cf86a90381135e25885e288df)) (q (ReplayFast.packedGroup 6 0x36613080d9049a19ac25684b1099e04b412e85df07d20abc13584d309860f4a096c66b099e12c409680d8880b04542f0412d825a12ec2f043d38cb20d1a150c3a30b9d00de21d80370869093612684ad0c49097625684af0c3d09362f8862901b212c42ee812d83360abc135824481b303642e284bb0b85036633c866b01b2093425684af096212ec2f0862f0c42164c15783e9098a134c26184930b7a1914096853904b904b61d3812c849b19ac33c80d90942127c25186330c5a12bc0ae84550c46093430d80950746089428d851903ce18fc2658405082a0f0423d85ca849b0f4c1d3845081b3128425184ad095e12c4267867f012a0e8c25d84c7098613142f0862f0c42164c2f385bd055e0fa426984930c8a036415083c107b2121c14085b281b30d44198832d00da107406c8431049919fe25784bb0986131430c86210b7a19d41d383d106e1133e08a863288f711ec14a84ce8cf318a425d86268cef00240c1467585da0ba4193800f00220b4a335c5f5097617ca29cc3ab0a71199e00884968ccb12bc2f7425d8b86182c315825d0c31198e0b984208c2712cc31044df8c26137a298c6130a6107a630981e88c87184c321400b8c26002a2f5c6130bd517e630985f88b1b184c2c640098c260022007c613001d070630981c08023184c008457f8c2615fa155c613055518d6309863489bb184c26e465f8c2619fa28bc6130a2d012e309804a8c8b184c32242a58c260a92036c61300d9007e231801e80530dc40148372803f105c00f805688a3127c251837106e6022c16b866a87530ea431b41b182b209fc10281b0880b127c23f84510b1506c625184050361197617283788c2f0a141ee402f805e08f2309c6130976185a329c26d027a0b0226dc0af0469126e06582488083010424d84da8c030e7c25c44e382ba09440d6423984a208e210dc25109c5030e10d80c3047916e609180e481d7067430080eb048907a60b5853103d1075e0b5848903ad14c624285308aa708540f8453189120042265c09506c9132616c839f0ca5110613185b8885309b4123441184ee013407a436784b6026a175c261082107f612b8530831b111c17540d589660d9a017c02f0319026e25b85f68033026c00c400b80160352025c03303f9007e025801e882f118c265418f88c2063a1e4c2510791104610b841087030e541c0434384c610a219fc4c9067d00de01b834285ff00dc17f42fd806e0bf2202c2e104410d9e1c982f706ae101422082d9082e154c2ac818909ea079c1c1830506ce030401c808b01f501e605781750461015603c80548cb70b941ba464780ce013407080fc8933066c24c4051842201422a7c2a30489012e233804a8933118c21c442984c216da17dc03705f5015e2a78057038d0c0e0b0847f0c8d0bc6130825b0b99077e0ef847109190bbe01482ee85d70b6420282eb0aa60c0c0898499085100d61ba8373066a0bc2019c033006a092232cc199056a091232ac08506ed176e2ed83828b63174c13f85c888af05e40e543a186e60dc405382d281ab0aac03680d5048d014602881ca80b3016407e401d81f2007407e425d8742115c12e454f838a01dc0e344cb82f2059c16a8438898316c42a7433f8982132c2de4329867e0ca2116c16d04591946139865084f70a0c13d45318a6208f2329c367094a104a325c4b104aa12e2324c18b038508a620382288c8709dc108820b055601b4125c0cf0495183e08a85e688df0b641cf846e8c1309bc33a460784de033c07e44d585b217920c7c6a1034215d20c6c18f031a1352298c1a901cd0c0e20985310605097616c825c8c0b007401381c68c03067412645fd81fe021407045fb84220b2a28fc23d0a3e039a254c3650c7a151a253c4130cd20d8a12ec09504b9006600b80190bf5097612e815d0952129c25285fb8cee0892254c15d0951036e09280da8823024420845f984da0aac1228247033e1a42241c15b040a11fc24145f7873a12e20d0c1ff034117ae14682c50596083c33f423b880e104a063c219018e08ea2edc4a5085908a611484090c85061e0ce843482fb05f40c345cf874a181a167c2af048d0b3616782cd06c5171e230841e85430fa41ff423b854208ea2dec6130022002400780128aef183c2bb4381895e0e022d7c4b10b991696132822c8b1f08140d7432b86ca0cac1b3417b82f608d22c6c2950b1915de00485768953105c2ad85590a3a079c11284a909c1163616582c5055a07022a7c0090a9d14c632b85308b17056c20a412f848a09240978589810a037227cc18909f107de0fb834688bb00fc22e81b0807700ec0d6458788fe04aa0b4c1690459153e008800f0a9d15de008857689ef148c27b83828b0b108420f833705dd160e03382128aff0a8c144826d058207040678246844708542bc82230afb18e4290457b8af618242d0457b87320e942d24045808a02022bcc215047515de00785608027164c00945718afe15c22b7c5830add15a62be85688ac3162c2fc45518b1a15822a7c5770aa1152e2c7854e8a67165c2a5452f8af214ca294c57b0a5d125e2c3852886870d0c24b43278b120c9a16ac03705a90bfe1a182fe85f70d0c17d42fd86860bf2193c585064d0046008832680130024193400f801e0c9a009c601002515c62ed80128adf17ac00945698b9e) (q (ReplayFast.packedGroup 6 0xf9433c43cb879619e21e3c3c70cf105160a2867887eb0fd433c43a7874e19e21d6c3ad0cf10eae1d58678876f0edc33c43f787ee19e21a8c3510cf10d4e1a9867887e70fcc33c43eb87d619e21f6c3ed0cf10f9e1f3867887d30fa433c43d187a219e21ebc3d70cf10d3e1a7867887ab0f5433c43db87b619e21d9c3b30cf104fe09f867887630ec433c45db85f210e22ecc0d90a17098410042e18a160b84063430b8c2212ec30a430786160c1c1ba417b84e605ea182c2f50609175e09b81990d72122a2aec20d051a15722e8c2650461104623386ae881b09a42458411026e0aac20680f48453119402982288b530b94029851902ce05e42e380a106e90076067801c8b0f00ac1ba436d86da08c2298c5a9014e196a28bc15b0b0d138e131820080b30be402c425184d2145a11cc4610d0d07b609b80fc83130aac16440c7840a031a091c26f01e101ee0c481130bb501c616281f3024a01ec03640418322094410a80d9047a08e4091869f09c607b40388040897f084425f41fd8a6207f222bc53108ad03be29880ee877f14c41df402b8a6200aa014c531005111462988450826f14c409b441d8a62107223dc53108f508a6298822889bf14c426f45cf8a6217aa2e2c5310b891636298858c838314c40e042d38a620b4a2e3c5310cd90c8e2988322863f14c418f457f8a6215fa155c531055513962988634884f14c432f42a58a620a92036c53100d9102e1cc84e4844b096420541f7884e07da0c2c185044915062a08224819b033411245a98b52089220bc417044912d625a822481e303c4112449989320892126c24d044906860d0822488a31144112447b88f6089227ac4f504490b461688224845308a4112412d825a089201bc037044903ae0758224871b0e34112401f803e08922bac5750449063e0c782248b8b17e411245b38b8e08920c3c1870449164e34b82248aa71a84112419f833e08920cbc197044906760ce822485f30be4112443188620892249c4930449124624882248337066c112446388c60892232c4650449118623082248347109c0d14347884e0d1a0d2c427034910ee21d8224886f10dc112443988720892219c43304490bfe21382fe88d3109c23442fd884e0bf2236c42708d914c608a85928a1b112c25c4087810e0192283c39f0c05133612f83950673036419c445780a6034c1ef848b026d0dae1b5836f01fd03be09b80ef0915108e029827703950f7e1d784cc877f0b2c162820f05490e8614582a30ca50e2e023845686e316cc2c3433988b612e2193c45509cd089631784bb0c6107f616582c5055a137a090c09f0a19042e2988422819b014c23281c680cb0efc0854025804a0ce4179402d8192025410a80d90a76150c08881890a3a0f7c2a9823d097a089407380e5024207bc0fe801700de00b403282f70a0e052a02cc0cd0715007600e805881b703a404280da85e30bc406483a08607036425785d0830b06140a6803684430c0c3208160840f113422141af84b612e20d4c3270022002400782d306e1052e0d4814a8357081c0d740c782b206aa017c219018e00ba0b0c21702c209fc11042a784ce0a9a2abc3a50aad16e61ce86848b6719a426a45ad88a609841d284428043001401080e1082116a634b816d03020b522d3c12501b911260a68244885b12bc17b84490859167e13282448b2f12b425c433b867612322bcc215042e175a0c6c2f703190f662d983d90c4d14e625d84c70bcd048609085b88a5709a41f7451b843207c21d0c091044500a601483a08a33119c338402b80560b4a1e7c099079d145e0578181046113e631080d30b5512d613380f0882f066c13786ab006d102e229860085db12d420b42d188ca102a114c26b05d903ee16882288007000c07d422381b2088a221c0d90971105e221841688170ebc205407984ea01e227ac4630cc510460a0841089db03642bc40f7818203da26ec0af013e004a1e7c39307ba13b41e744d7801e0024333430589ea0c1216ec3c505ba0d8a12ec17704b9128e1ab839506c9121e25e84f901cd10ae29582de86ff027c1184193887e0dfa0a5c14b032505ee057817a882f064421543d381320f720d0c439086605340d0425d830205b42974035806a00ac1ba424d8336118c20b860883630b942338316806300c412640d981b212b425881b104ba19cc2d485df07a6189220ac2af0d3a00ca0d8c1b1095e036424384d7094613742d5826d082a188226ec4a30962178220ac0d3075a105226bc4b10bba12bc30e80d90b4e121c0d882af01a610a2265c5c9052616ca251c4bb0361121e06c84870cca17c41d6859e890f06c425884af090e17c42f785d907d2034c1c4448781b2167a0d8c4af01b2135c2d685970c46034c0d885f508f709b409b819f0cc106c606c85ad095e188c0d883ad0c5106c626b80d90b5a17d413684af0c46034c2cb80fd0362171423d804d055506c62fa80d90b5a135c13684af0c46034c07e80390cf617a42cb81b10b96163431941b188b6097c0d8447b84de066c12144518336190a176c19b0c8607220bfc2ed02fe108a09bc141026e01b221ac2e30841107607c80ff01a201340364415848e13441c4403384de00ca1e9c0d3075a0fa41c440338066137428b424d809e01b2096c26f0336092207dc047003a03ec31a80270385) (ReplayFast.packedGroup 6 0xe1a0abc48108fa18f422982d9059a055a0c2c35907860d8a0bcc25f01b2141a0b8c1670a310596238843682c7096404d415f873e15aa0a6c25b062904de1db814501fd049e13980b3009e057a091c2a507fa100c1f6841082330e9c1b9410587620c2a080c0b304ea0c7a025c27500a6012a077c3b10c6d006e12c80ee802b005400d81ac81eb119c02981750bc6071a077c4b10a1903b601883de81ab091c038c0710585034e06b8586817b02f42e540458336119402240bd89761722044c4650719012e23381ca808f011c2ee82c8808f051c164404584d60ab415584df095500ce17d843a8057041408083cc804b01340a180fc800700941d68023004a09bc069866f005615bc02380fd07de09bc00181270332050c036402b804a034c137802b00a60f7c0a1804a80570094137829903360bf41d6844e804b17bc011c0bd004606f4137812301da104a011c02301a60eb40b14023806609bc0dc84df039202f4044802b02ce11a413780bd0046051407f8163019600941af802b02ca13fc137814501fe04640fe82ab022e0faa015c0bd004609bc0a280ff004e058c065808905fe00cc0dc84df004a05540158551008a152c06a849706260d4c0c44045804a0e5405e802701960304019826f0372137c0e4835f011212b40bb817308ce15a427f8529092e0e8417b8581097a085c13f854d0a3a089a011c03304de011424d8022808b02f40b3803304de06e426f81c901120edc234402381de00cc13781b909be072404480bd008a06240bc8023061e11a2022c03304de06e426f8242806702f41378199036604dc01982410591008e01180448067066409b81fd01ea00cc15182af032a053418b80bd0456045414d414d833204dc137858d0c6500ce13780bd033204dc0d982c8804b09bc012814d02e200cc0c285608067009424a80bd04de009c07a80cf0065053605e826f029a19f426f81b9855a092a0b8c3b3092a04dc13781630c0e00ce26f806d0392090434e402582e20094019808908ae0bfc1da8313028a0d4c155811882c709bc0b14033876a0c34137814506d6100a012c26f017a05c422b8467037205140ba83b7037e033c186802505e612fc190833500660d141fd41bf811205c422b82ff076e0c4c1a980330c3506e6013814506c105c605e808902e206fc0dc80bd011208a42b041bf84de061606582cf0c3505c605e81bf030a07b40b882438a660abc264422982ce11a20f6c089017a06e60bc846882e302f40b38170830b032c05080f482e311a40444163891607b207ac26f091604dc07a4123817a09bc0da804d0556090a05ec17104de048c20a816301fa0ecc30d8415017a18ca0b8c171024609bc02681b9031105d602983b701f9058e0b8819902c505c609181fd04de11ac26f82bb0495058e06782410d3a01b2091c35b0bad046613782c90c0e137a058c6190162004a044c19b08a211ac044804d0b8902260cd826f0abe01a404484b5063205940ba86ab055e0c8a044c55f00d204b40cd826f02461aac157808902c6061423b83f08113066c13786ab02460abc12480cb0abe0504034812d02aa114411d82290646009c0118171008a03fc20b83f1064a02241d983f7023218b42da85d50c1a188c30d85cb01320dc2191c32307e200da2afc2ab0abd089e0aa808b004e089c2b4455f88a213261378145059111ae13781c30bae104e026818883d70e9c0f54139828604e4036441186a601b2206c14306a610021f5c35308050f1622f8442871b065c2ed43698bb60e340c580c103550d861db855e86b7082c09b432d82f2104218fc053076a03fa18ec0a701720c7a11dc26b0336153a0afc13701fd00ee0af803a83570364235403d807a06aa0d2c1f3034900061cf845305b2104c264841904761294204801b011e0d8c00083c3078a0c720abc63d0cae0d8c1b4835906b6025c1b0815709dd03ee2098097011e03ea18cc09f0196103212bc27504ad0c5e054809d0a65093618c832d062d04b609680cb049904ee09d83eb08010f861fe82bd865e100211fc29d057a0aec07e80ff018208ac324823e80b708c4045805a83f70cd41f041eb87d20e1a0f2c1eb03ca01cc0fd45f9822a18620fdc12703f50efe17c83bc854b04ec0a3806c83f707ec036428985120efc161814705490076033801c8beb034c136814501fa013c15583ee89e702cc13980f8806b02cc139803504610c2e1e3863680830c2c020402d861600b2017c30b005d13be185863a81f70c2c07d43cd861613ba18ec30b0639068e18584f283070c2c1e6405b8616016a006c14d03450016002800d030517c624c819b05320bea2dfc4590b7d17ae12d84e68b0701ac2c140bb821a02ea2f4c0110ced177e16282cb055a07022eec13b00d903461d58053028a03f416480d109bd14c61a9814708010c462318177077212d40cd82bb0389095e0bb837e80ab11841d8853105ca164c32d8317062205dc0c080b300a901f61fe807d07f1094e1db8145080500be12b802e805b094c01642f1843e0bc22ebc2770bad16a61da85a8881712cc2054059875e016225fc141097d115e136845683fb09ac0fe4401880219e21fdc3fb0cf10ffe1ff867887fb0ff433c43f987f219e2201c4030cf1050e0a18678828f051c33c4135826a19e209cc1390cf104ee09d867887cb)))) (q (q (ReplayFast.packedGroup 6 0x170c31582250c1500261e383b301660024008800f008d0c2e2e180150bc10bce059823085e304fc14782ca85db0acc158806c84ab178412a85d285d70bac220859c85d7096412d859885cf13ac2db82590b990b561d380410711068e02e811a826b02b414c83788093012405480fe80fb0ff403e813500d9043608681a2817f043405f4063821a018a084c10d0211046e08d868e826b04d4347405d80ba1a3a02fc05f0d1d02a6054868e816b02d43474117822e1a3a09ec13d0d1d0a2e145868e851f0a3c347409d813a1a3a052c0a50d1d028e051868e815702ac347406180c21a3a083c1070d1d0b4e26984ce85a30fb426742cf8922133a159c2b3099d0ac615884ce856b0ad426742b7856e133a166c493099d0aa615484ce855f0abc26742b989a2133a141c4c5099d09ee26184ce847f131c267402b850600aa11bc2b9047d031611b82f080f712cc03d4083818a020a0dfc4b7037d06e606c81b8803f000c00f40d184ee0342112c4b1044900b61cb802c8043008c010427984be110a111c26308b901ae0b1806a808b09ac022407184ca01c2025c1770095084e1db85f483e30edc20641e589ca07920f5c26b0621079e14383b882f703e40bd410f874a043a0edc46703e100ce02a80328007000c24c837b05f507461f384ce81ab099406a859e839f0cdc10741cd8182022c1114143852208d2035c0f903ea01aa027c3b7009d047608e868e809f013c0a180fe836706cc3474151842607d40a8806a821f17b408784ce83530f4434c410f874a0e4408783e903520a840f582fd098607341e383d109ad073603e83fd084e0a9424984d28353043c1f483a30722131425d84c3070e04640de812587a2186208cc3f9069e06a42bb410f873a12ec31040df889a116431580ef0c15025e13982870589023e1ab82d9073e10642ad85590a26079c2f282dd06c6025c047810f03b6073c0e884ee81b7049406d811901bd00061cf863d0cae000209cc139075a1072015c27904f6073401542bf887e165a0d9c10d03650ab60af860a855703642d740b7816e1a3a03dc2f700f5042e17281050215055e2dd82910b8500060ab80008547013400d8646815b02b4347410382061a3a14dc2e705a101661d7805885330f54347429784be0ce209fc13f0d1d0a562d586210a36179a149c1c1058d049e17283b5025102f60348126811307d405e405988ca014c04480590b8d04861348120851b0d3c2014289895a138a085c16b021509fe053822882e70db421040bd82e602f20ecc1d90b6109d614480bc82ff05fc05e41e583ca02f2137c1d90b0505ee0bd80bc8497177c05e42498aba02f2121c1d90bd100160ec8004848313d405e416982d202f2119c1d9067508a611980bc83af075c05e41e983d202f20bec17d017907060e080bc843b15fc05e414983b20522109c64f0179017602e80bc8413082405e406383b2018a107c1d9091907760ee80bc841b121405e405f80be02f20e9c1d3017907d610680bc83c7076410941d583b20752030c0610179078624480bc8347076414d416f83c202f20b1c16f0179048e10780bc82070a4c05e40f9851a02f2038c2a30a9e19ec1438070811b18f432b8365094a162a041c21d020602341ae80830a9a0e0a04fc401010b0ff419783408103119c2d4406b83c602f2023c2d306e900be3288012802b0054017866b075a051408a863307d20ff420084c5065e130c2de404187d2133a00ac115002900e61ca84b8803703f404280fe802b048c0178191089609640d384b1046e18842f98633028a005405e801b0ba609cc020804700d6030407084c7013e179c07f8219007207d411e406b84b200bc31080470be6005405e801b0ba609cc0a280f90166020430c404787660edc30c85450c15010603582b30b06011a00dc1910896096425880c70a12010400d4015805e17cc0a286330c42112c12c82ff03b2068c2058163045200541634229828a08a410481c1057e0fb4269822b88ee0d1a114c2cb058a083c213412384b2048c08a81fb881618820d1c2730b9d048e01781230bda0a5c2f94123840a02f410182ff005e112c12c814502c60b1c1658273022a0052040c395003500560a280e30b22182c31985d3076e109c158801506a6068c0278081024618ac1f3831300ba0b940fd4163817a00bc071844b04b209f414a828d0b22188430584cb0ba60edc00a862b04520f4c0b186188453064422582590962145402084b882c70b941ee808b06e90106088811303560df4217401583220bb40ae85630a3a149428883c9002a0102085c10b017904a605983748187188430583a90c3100be0fe802f0896058a017c11503fa006c1d183a5005e18843058619020a0ea404dc3d1007b16f4261863280770f442de402f83fa064422582590962089c176801b0ac6026c1c885250a22030c01d803d025217fc310863307d214e41c480c1005d089e08a862a83fb04542d54045808a03c20f8c177086907b60c084610d5d068e1db8530832712b40c9417388ce05cc21141338346140c0994035875a00d20d9c3cb036507261d58400837f0d5c06481f1072e13da0b5c16b017906f60088009001e0b520dcc0c9012a0e5c24341b383660f5c1ec41b38b7a0f6c260401f8be2066c00f41ad852209cc0a282c4832b0bac3074189874e) (q (ReplayFast.packedGroup 6 0x16f415782d3091e170c1318455057e0b3415283e1016603fe26c86208167089c23f820508aa02cc1d583a70ace182c30c86570a2d02562de83a3024a03fa046c5c308aa1784258808d05a6123c185827b059a0a9404a82830c1616f41f083b10756089430c407f801e170c11380410c4212bc22a82630bed01de00785c304c6089c22a866b00fe06142e980d900ee0a0c13d85bd040218641e884b901ff0e4408c810e80ef19ac03f81850ba6036400785c304c6089c22a807680ff003c2e18263044e115433585e1096201fc04682d3091e0c2c13d82cd054a00ec25c40b3893a0d2420083ff07560e9c1e082a080770e441d1803b0c310236258826308aa0bb4036c06d097101fe2f084b10b86098c03bc04100df17dc310406d872214c4087400f8cd6089c007814b03fa1784157826d028a0b242e1847f04de01bc2e9859f0a5610a40f98621018201b403f8077016610041f1808c81670e441d983b70c3200b4305408d88aa100c07f83c1011602cc30c8395070202342a3406f84da170c10f825f01c201bc0d782210bcd052e007866b03fa17840a282af04da0b240e080cf085103ce09f8103058d003e0fe866b028a089c2e1845504f6003c1d9803b0c96005600485d2801f19ac2e18259044e0054241827b03fa03cc0a28619001e0c9c1db80650c420efc2aa8041057903ce33585c3028a0964258827b03660194007860b0c32180c1d9803a80cb05141db825307fa0d3c0e885bc802b19ac11385c303fa051408685d3002a019430c83b30a7a026613d803b813200ec1fe40998082074431083990c1616f41e8828c80cb057422a8259013214f42378391072a182c310804108020d3c01ec283007900562e1866b028a040c03282c70296070416882d3091e005416781b305060ff41ff85bd01e60ccc08e406583720192086c0f9028a09cc0d24065820604fc15482b305da0ac40e082cb00ba04740d1809d01e6019403e40d3874e034a070c14504da0abc16280bd847e043201ac145076613cc03380bd006a0382004c0b3076609ec0048372830b03e406a413185a204c206dc04105aa036c1fe40978552025a07dc39305b20d5c31e865709aa061416e80fa82eb014c1db85fd02e9066615b8594831b0e7c0c6412d833204b206ec65501b900261e88008837309ec0d941b5855e09ac2b682a4836309ec0fb80f0835f04fc154828b0589069616582c5056607020b2c04106d102f61da80bc82b70104169414d85a609ec0ff834681ab0abc06a414b85860b1410482a4826f051c2fd412d856a0912090c269093604840cf803081fb0b2426f820b05a208ac16940eb89ce1882072c4b101bf006425c403b878e00ea066c137083d02c616b845f007e0e940d381550836088c0d083050a1d02a625882630722180a04ac2630aad0246157826d0b8a050409182c880df0abc01185c30ba6097c2e2814104da038c02c8077040e0e4400d80ff01fa03ac27c83950161017e09e826d0206092a02cc2af0591013e02f80a9023900b601185c3005a05e42e9402d8046170c0168039834e0d7c00c85ff0b2212e42f9824f04c609642d585e1028a0abc038859f01aa091c16485e703e609f407c828f018213e406581e300fe013c305803900b218ac1288013033a1124236858480b311fc0ad82d9030a023a01cc53b0a7e00e431f82510a2e18aa027c357076e013c0f8840301160f8c1e084a9070100e6157852b0b3e10a4310818b0182032c03d819d002500b625782af0a561882003c0070c0a06941c540178b86182c3158467002e00e4029812d06aa00b201cc5c30c16119c2ed8621095e00642d5839d0be601140d785e0802f18ac2e1860b08ce00640c5819b0bc201643108095007216ac04886190b260b940378177036a0c6c2e983070116005a01cc19b0bc212c40cb8019010208ec30c8255007102561db819b0bc2006404883b10c3102460a685aa80b318ac00c83ab0336178402c85ab04b60be4258806f0087080430c4019887a1134222845b08b2170c30580cd0b5600640c5819b0bc2052c2e98043002e18841d582f900820e1a037c593036a06c200bc25b09620e7400b40438296174c06685ab0122025430c829901bd005e06481ab0a4613f4290863d0c720854305862b0a3e0e140728155002e01bc33880430c3213a41ab84e1065610aa0a5c45b0b861164305844d0c5610f40bb81db083e17cc138817d026f11cc10740cd88b2182c22d85c3089a18ac22280cd06aa065c11d40cd88b2182c226862b08b6170c2228053025a10f4016c5d304aa00b42f9405985360162016c053025a17841db82770112051409b81750036022c060802d0316065c0d580130a4202a431c8616805b0334302816700250066222844d0c5610f422c860b0bb6188422d85c30b2216ac0b285d30be6011410b85e10032186411c82e501be09042398232803309841ce84af06ae0254016832b0bca006417a8438803302541ab80c9037e12f40dc854d0032147429282df070a08f429681ef0a0a052a0b2c17703b6108420f85f304e207140e381f506120594107423b84ae07b40094217842e08542f3823b0bc10bbe1b782ee8327123c0c9430d89720e5431042a18c1618ac30c8453073e0b6425c849f0942129a0c4c041031108962f58620808f0a841cf85a0801f) (ReplayFast.packedGroup 6 0x1740d982cf0aea0c3202ec27b00c9013e09f83fd020604fc168805d03820bb4079402b8056170a026c04d0206013c062811d013a004c0e98112802f000c155861904aa057c00b4005816202942ba800500da0b3c0e78076807300e42e140618ca202ac0428055846a01cc009402b82f2182a008c0b1014a15d404b8105059e062c0d580c10056009c008805500c1005e0d3801680d709cc03980af028500760ab80850ca214bc04784da800f015c05a400581620be40d080b2800704542f98007000a09b415783b30506051413d82c9011a04d4001812901c1000e002826d00060074002826d076a03b405481dd02de0b0407d80e908f5001e2f98007000a05141d985e100320264325402780d601f42de401f814203ea001c0050102000a002c1150b5617cc06e8007043e032c014828304f6034c002810f04c2036400f400581520ec400282430466027c1988027017604fc20140d3819600a406940dd8be6032c014828304f6037403585bc81bb001c069c26101b203b4087801e81970454065401f803e12e2065c0070b56032c08785e104b60392065c5ab060202c40548017034e068417c8621073a0a5a062c28b020e046a00fc45b0b7d001e00385f2802b099c00f4007802a174c13282af0b3e091c0ce80070192032c009400784ca0404157859f033a067c062824704f60a0c15285bd011a016418e83d104de174406980dc8003001c000405b8b0a000200bc05b002d03360668000824b06a400040038006000208fc1e70001046609380008217042c00040898112000208bc17f0001044e0f48000820b05ac00040c381860002077c0ef000104060be800081f7196c000401f803e000207cc1ed000103de0b8800081eb03d4000404b80960002076c2390001038e082800081b7095c00040d1865a0002040c081000103261288000818b07ac00040bd88c6000205ac541000102ce2d980008163118400040a98b260002052c18f0001027e32e8000812f154c0004095854e0002047c25d0001023633a8000810f0ca40004085845a000203fc3b9000101f6106800080ef1084000407582ce0002039c181000101b60b6800080d707840004063883e0002030c4250001015e0bb800080ab0b8c000403d85ca0002019c4670001007600e81c080530004022826b003d005601480150b5500a62f980010ba6038c01e80290b86081402a860b006606040b680b100260a0c13d80a700c216f2019c0010bc208fc2f3821901c600a42e180550c1600fc087825b09620a0c02b808b0172029c009827b0b7a023431080c90a3e062c019405780020a0c02a860b01c600a42e1827b0b7a19d41e880a906f100a600084630d2605dc13884210b26015c174823102e6065c1778028807b00042e980f904fe018c05c801303ae00f2031c229000100ce0198153059a0752030c3d106ed016e2078000809b018419f403b814a02d4009402f82f609cc07c8169005d00de0b181f504e203e412482cb05520bb40f2807300ea01ac23a8150806b0abc0fc4031853a0acc15884ed006203da015c3e505f20e3a010c3ef03320ad40764001822a0002007c2d107e60a4a000c66b001e0004157826b036a016426f82d103620b4a000c2270cd6003c2f084b101660004010802b0b56096c01a862100820a0c13d80950d0900d6258825b0b7100ae01a85e1028a1a7416482c50406137c08f82d100fe113423f82d30c42123c05e80970bce00ac08083b706c218641fe840101160f041a484a30ae61272015c21905a6123c23f844d01c617fc2c8860b013e0e641d9861906ae03ec16c8567093a0d241a6834b07fe0f041b184a70a76150c29f84070812149c280863f005604ac14f81550266016a01ac13f05920b1410884df051e0b4412a80db00760e440fe8085013d008600080b3044e19ac00785e1096207d412480f304ea0b2422682550ba605142d581950bb2145430c81130aae12e4305839d022d000605982270cd6003c2f084b105520bb42f381370432113403b807d0042010400085ab04b601b2000c0f9028e178425885ff0b22089c02683ad0a6a07c411b83fd006a182c29083c100021862010c2ed026e03e403b827d0566137c22685e10552179c0a384b10c420d9c0fe804d02ea021c30582fb0c320ae401083510c4217fc2c8847f031a00dc16785bd0776023c0aa81c30862072a010c147097e0ffc010833d00c500de01b843300f2065c0db837f002501f6113866b001e02cc03b82ed026e09f4159844d05620a742f084b104aa174c03e8041004a01b42d54025875a04e40e6802480fb051c2f08621018a07f40ba80870c160f3c30c407785da04dc15984df089a051c15882a9053a1784178810304aa174c32580d1072201dc020807c8167089c335800f0bc2093c13882770b5602cc01d85d3096208fc0ca85150226155c305844d097208041ce8619022f18840c4804105ea0be40c982d2807704fc06d827b0075036e10385d281a3179c2d581610b5a1454305811106a60a5402081c8816719ac176800f04ee16ac1278227096211341b38621008201b203ec3ad0272045c03e4087828e0ecc03b405d80ba068c043811c811b0e9c1e880da810b0d841db811707f901fe0a2869d075a04ec068808480ef09dc151400f8cd6003c03f822700ee0234141827b012a))) (q (ReplayFast.packedGroup 5 0x6e00184450b56005c30c83a30b2d005e071809b01dd005600b85c28023000c2d584ad0ba609842228043000611142d585d304c212b4008806e800b051413682af01c20a0c02c821d0412048c0e0800b000900060018145076e003c01982770001001e0a283b7001e01041fe83e105061552000c05306c20004003401187620494071818904f606f2007c0110056004400a813f0ba61864007801b0b8600bc10984cd0c4100be00185c3040a056412f8445095a0edc2f0830b0322085424780c7097214dc284839501160444310803102b5006e00180110ba6003c25683b7027e008c019827700a60d8411f82550bc2012400d808b0bce15e42e381d900ea0f742be80f4801f000c00883b70112017c185848f001e06e4027400f820604fc007804c802b0edc0568299013d003e154800f05a5004600a802f002216ac30c80178006112c1444011802e0a3c13285a50022023a00bc003095a00bc22280170b320bac10085c0805f0ec414c80b7013d005600184ad0b56174c13080150b86112c1008003060216ac00a85c30896186414c80c3073a09e200ac0030b560984256844500860a6400a80f7007500b62258278803303440094015807a0dda008c0a3045d001608480cf0261000e08a8005002200542f98003005a00dc14385c50282019c0348269020203240588121002601b40ce818702a611e40ea4003800617e200ac02f000a004400180150c3217cc2d585c304ca040415783a30126098c12282470316030400c860b08be00fc07384fb029e163a00cc2af04ca09140ce80f90026035c00c80fe805f001400885f300430a3c06a40158336005404a8267012e04ba008c5f30022001401080e10121008600280110006008430c802d8c1600a61cf802c8043004409e800504da008c00180210606188430c85d30b860e5412f80de802317cc00282af002216ac2e9802f0052170c00186190c160e8c1e2402f800618642d583a3008a170c00c82788023001412780f1068615942cd4005822a0012003c01b017d0016008802f0bc2001c2e18259000612c430c82ad0bc2001c2e182590006186400c800501d500de1398651010a137402a402f8be6178400880070b860964258800300321864017820103f9001e2f98007017a015c03b8337019a00da015c273051e018200bc28f00fd004600182ab0056174c00b82e70c3217842e18011050a086c14b851507220e7c1ca81110c1618840588164802300642e185e10006186402e83d30a2a044425c839502f21884008860a80bb0a0411f85e6805717cc2e9801705ce000c155805d0056186202ec0030162186400c850b0b56) (q (ReplayFast.packedGroup 4 0x194404284968017000408a860a800b001c002827300220454001801504b2001c0028009028a000417e802b0016003a004c009000d004600885e0802b001c0028273003a036c08f805700020514086801505e60a4413d828300f216f4009805b010e005c16482ed06a212fa00bc1490376054a002c405000611140fe825b000200142cb401580fe001a008c29100d619440428570801701041d683fd07c20ef42aa4007801600440118007022a170c12f800300020bf400a81fb0c150046001800b00020bf400882e7002a000408a800f8c16003c310401580820eb41c340118016001c008811504a9004600882ed05620a740018277026e09f400081150c16178401281fa8023000c13b814501f9003e20580028017000c2568001000a07f400382610c99001e08a85d2800b000c17e857b0312043c02385a28003045400184ad0016000408c8619000e18841ca80390006002c0008119000e0bfc01b8273028a0edc011803300ae014c0258175049a0aec168806303be0b4a000c0030016003c2e9800504aa17840088619000e000431085c3072a00b2008c003042a02042e1844b0322004414282e08023038c1db810b004e045c00f80128003008c000400b8b56005c30c8015002216ac019805704e2014400d825b0bc200d4096800b0031) (ReplayFast.packedGroup 3 0x66b000e00140008009001e0abc0d680290bf100060018007000a09940fe82af0022091c122811500e2002c060818b001a164430986210bce111c17b839b00f6020c29d80010bf2024c1ab84bd0bca128c195854905b60f0c0c184f1085900060028115000e09940008015012a00d40538012802b001400a8006801b000c020814c8003000c00082fd031200140038265055e091c080800d014e16242d3826f00b100360018007000a099415782450ba200340f981ff00b20b4c1f983f506e5005603980b90ba100460028021000d003e002800701920994000860b0522)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453167 : (runProg 5 (evenMask 217) (s2453167,get4 s2453167 0) p2453167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h56 h58 h60 h64 h122 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2453167 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1175 71),(R Z2486 u128 128),(R Z4100 u62 62)⟩,⟨Z386,Z1506,Z2772,Z386⟩,⟨Z602,Z1818,Z3458,Z602⟩,⟨Z910,Z2193,Z3908,Z910⟩⟩,⟨⟨(R u65 Z66 65),(R Z1310 u58 58),(R (R Z2591 u113 113) u122 122),(R Z4145 u62 62)⟩,⟨Z470,Z1565,(R u57 Z2921 57),Z470⟩,⟨(R u7 Z713 7),(R u101 Z1891 101),Z3574,(R u7 Z713 7)⟩,⟨Z964,Z2238,Z3948,Z964⟩⟩,⟨⟨Z163,Z1384,Z2650,Z163⟩,⟨Z493,Z1653,(R u125 (R u121 Z3138 121) 125),Z493⟩,⟨Z801,(R u101 (R u71 Z1988 71) 101),Z3713,Z801⟩,⟨Z1011,Z2329,Z3990,Z1011⟩⟩,⟨⟨Z293,(R u60 Z1410 60),Z2676,Z293⟩,⟨Z545,Z1749,Z3337,Z545⟩,⟨Z882,Z2126,Z3789,Z882⟩,⟨Z1120,Z2380,(R Z4048 u62 62),Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1210,(R u57 Z2497 57),Z4106⟩,⟨(R u65 Z424 65),Z1528,Z2798,(R u65 Z424 65)⟩,⟨(R Z650 u69 69),Z1848,Z3508,(R Z650 u69 69)⟩,⟨Z916,(R (R Z2219 u105 105) u123 123),Z3920,Z916⟩⟩,⟨⟨(R u65 Z70 65),Z1328,Z2615,(R (R Z4152 u48 48) u63 63)⟩,⟨Z477,Z1583,(R u57 Z2928 57),Z477⟩,⟨(R u71 Z740 71),Z1905,Z3613,(R u71 Z740 71)⟩,⟨Z973,Z2251,Z3955,Z973⟩⟩,⟨⟨Z182,(R (R Z1391 u89 89) u123 123),(R u60 Z2655 60),Z182⟩,⟨Z503,(R Z1657 u128 128),(R u125 (R u121 Z3149 121) 125),Z503⟩,⟨Z806,Z2011,Z3721,Z806⟩,⟨Z1021,Z2358,(R Z4015 u62 62),Z1021⟩⟩,⟨⟨(R u71 Z321 71),Z1423,(R (R Z2694 u120 120) u124 124),(R u71 Z321 71)⟩,⟨Z573,Z1755,Z3352,Z573⟩,⟨Z895,(R Z2143 u58 58),Z3830,Z895⟩,⟨Z1127,Z2414,(R Z4064 u63 63),Z1127⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1225,Z2544,(R Z4128 u62 62)⟩,⟨Z452,Z1539,Z2843,Z452⟩,⟨Z675,Z1865,Z3515,Z675⟩,⟨Z926,Z2223,(R Z3935 u62 62),Z926⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1338 u89 89) u122 122),Z2627,(R Z4161 u63 63)⟩,⟨Z481,Z1588,(R u60 (R u57 Z3003 57) 60),Z481⟩,⟨Z754,(R u101 Z1934 101),Z3653,Z754⟩,⟨Z996,Z2260,Z3970,Z996⟩⟩,⟨⟨Z186,Z1396,(R u56 Z2660 56),Z186⟩,⟨Z526,(R u37 (R u1 Z1678 1) 37),(R u125 Z3253 125),Z526⟩,⟨(R u65 Z849 65),Z2052,Z3763,(R u65 Z849 65)⟩,⟨Z1032,Z2366,Z4026,Z1032⟩⟩,⟨⟨(R u7 Z340 7),Z1431,(R u101 Z2729 101),(R u7 Z340 7)⟩,⟨Z585,Z1761,Z3385,Z585⟩,⟨Z902,(R (R Z2164 u105 105) u122 122),Z3868,Z902⟩,⟨(R u71 Z1158 71),Z2434,(R (R Z4072 u32 32) u48 48),(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1248 57),(R Z2567 u58 58),(R Z4138 u62 62)⟩,⟨Z459,Z1545,(R u64 (R u56 Z2867 56) 64),Z459⟩,⟨Z700,Z1869,Z3568,Z700⟩,⟨Z948,(R u60 Z2231 60),Z3940,Z948⟩⟩,⟨⟨Z141,Z1363,(R (R Z2644 u113 113) u123 123),Z141⟩,⟨Z486,Z1633,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z486⟩,⟨Z791,(R u101 Z1938 101),Z3670,Z791⟩,⟨Z1002,(R Z2275 u124 124),Z3982,Z1002⟩⟩,⟨⟨Z190,(R u60 Z1403 60),(R u60 (R u56 Z2664 56) 60),Z190⟩,⟨Z538,Z1726,Z3322,Z538⟩,⟨Z875,(R u57 Z2070 57),Z3782,Z875⟩,⟨Z1076,Z2370,(R Z4035 u32 32),Z1076⟩⟩,⟨⟨(R u71 Z367 71),(R Z1469 u61 61),(R u101 Z2742 101),(R u71 Z367 71)⟩,⟨Z595,Z1799,Z3432,Z595⟩,⟨Z906,(R Z2169 u122 122),Z3900,Z906⟩,⟨(R u71 Z1167 71),(R Z2482 u128 128),Z4086,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1182,(R Z2487 u128 128),(R Z4101 u63 63)⟩,⟨Z410,Z1508,Z2784,Z410⟩,⟨Z605,Z1839,Z3472,Z605⟩,⟨Z911,Z2194,(R Z3910 u32 32),Z911⟩⟩,⟨⟨(R u65 Z67 65),(R Z1311 u58 58),(R (R Z2592 u113 113) u122 122),(R Z4146 u63 63)⟩,⟨Z472,Z1580,(R u57 Z2922 57),Z472⟩,⟨(R u7 Z722 7),(R u101 Z1899 101),Z3578,(R u7 Z722 7)⟩,⟨Z966,(R u60 Z2239 60),Z3951,Z966⟩⟩,⟨⟨Z164,(R Z1388 u89 89),Z2651,Z164⟩,⟨Z496,(R Z1654 u128 128),(R u125 (R u121 Z3142 121) 125),Z496⟩,⟨Z802,(R u101 (R u71 Z1997 71) 101),Z3715,Z802⟩,⟨Z1017,Z2336,(R Z3997 u62 62),Z1017⟩⟩,⟨⟨(R Z298 u69 69),(R u60 Z1414 60),Z2677,(R Z298 u69 69)⟩,⟨Z546,Z1750,Z3339,Z546⟩,⟨Z891,(R Z2138 u58 58),Z3792,Z891⟩,⟨Z1123,Z2382,(R Z4049 u63 63),Z1123⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1213,(R u57 Z2499 57),(R Z4112 u62 62)⟩,⟨Z440,Z1529,Z2799,Z440⟩,⟨(R Z651 u69 69),Z1849,Z3509,(R Z651 u69 69)⟩,⟨Z917,(R (R Z2220 u105 105) u123 123),Z3922,Z917⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2616,(R Z4156 u62 62)⟩,⟨Z478,Z1584,(R (R (R u57 Z2929 57) u58 58) u61 61),Z478⟩,⟨(R u71 Z742 71),(R u37 Z1910 37),Z3620,(R u71 Z742 71)⟩,⟨Z992,Z2254,(R Z3958 u62 62),Z992⟩⟩,⟨⟨Z183,(R Z1392 u123 123),(R u60 Z2656 60),Z183⟩,⟨Z522,(R Z1658 u128 128),(R u125 (R u121 Z3150 121) 125),Z522⟩,⟨(R u1 Z814 1),(R u56 Z2023 56),Z3722,(R u1 Z814 1)⟩,⟨Z1022,Z2359,(R Z4016 u63 63),Z1022⟩⟩,⟨⟨(R u71 Z330 71),Z1425,(R (R Z2695 u120 120) u124 124),(R u71 Z330 71)⟩,⟨Z575,Z1756,Z3353,Z575⟩,⟨Z897,Z2154,Z3833,Z897⟩,⟨Z1128,Z2415,(R Z4066 u32 32),Z1128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1231 u120 120),(R Z2562 u58 58),(R Z4129 u62 62)⟩,⟨Z453,Z1540,Z2850,Z453⟩,⟨Z678,Z1866,Z3534,Z678⟩,⟨Z940,Z2225,(R Z3936 u62 62),Z940⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1339 u89 89) u122 122),(R (R Z2641 u113 113) u123 123),(R (R Z4167 u62 62) u63 63)⟩,⟨Z482,Z1589,(R u57 Z3013 57),Z482⟩,⟨(R (R Z783 u32 32) u48 48),(R u101 Z1935 101),Z3658,(R (R Z783 u32 32) u48 48)⟩,⟨Z997,Z2262,(R Z3978 u62 62),Z997⟩⟩,⟨⟨Z187,Z1397,(R u60 Z2661 60),Z187⟩,⟨Z529,(R u101 (R u65 Z1692 65) 101),(R (R Z3262 u123 123) u128 128),Z529⟩,⟨(R (R Z859 u89 89) u113 113),Z2055,Z3775,(R (R Z859 u89 89) u113 113)⟩,⟨Z1054,Z2367,(R Z4032 u62 62),Z1054⟩⟩,⟨⟨(R u71 Z362 71),Z1432,(R u125 (R u101 Z2734 101) 125),(R u71 Z362 71)⟩,⟨Z588,Z1763,Z3386,Z588⟩,⟨Z903,(R (R Z2166 u105 105) u122 122),Z3875,Z903⟩,⟨(R u71 Z1161 71),Z2465,(R (R Z4077 u32 32) u62 62),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1251 57),Z2583,(R Z4139 u63 63)⟩,⟨Z460,Z1551,(R u64 (R u56 Z2873 56) 64),Z460⟩,⟨Z702,Z1870,Z3569,Z702⟩,⟨Z952,Z2232,Z3942,Z952⟩⟩,⟨⟨Z155,Z1364,(R (R Z2646 u113 113) u123 123),Z155⟩,⟨Z487,Z1634,(R u125 (R u121 Z3132 121) 125),Z487⟩,⟨Z794,(R u101 Z1939 101),Z3707,Z794⟩,⟨Z1003,Z2276,(R Z3984 u32 32),Z1003⟩⟩,⟨⟨Z264,(R u60 Z1404 60),(R u60 (R u56 Z2665 56) 60),Z264⟩,⟨Z540,Z1727,Z3327,Z540⟩,⟨Z877,(R u57 Z2074 57),Z3783,Z877⟩,⟨Z1101,Z2371,Z4037,Z1101⟩⟩,⟨⟨(R u71 Z368 71),(R Z1470 u61 61),Z2753,(R u71 Z368 71)⟩,⟨Z596,Z1813,Z3436,Z596⟩,⟨Z907,Z2170,Z3902,Z907⟩,⟨(R u71 Z1169 71),Z2483,Z4088,(R u71 Z1169 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),(R u57 Z2490 57),(R Z4102 u63 63)⟩,⟨(R u65 Z415 65),Z1517,Z2786,(R u65 Z415 65)⟩,⟨Z609,Z1842,Z3498,Z609⟩,⟨Z912,Z2205,Z3914,Z912⟩⟩,⟨⟨(R u65 Z68 65),(R Z1312 u58 58),(R Z2593 u122 122),(R Z4148 u48 48)⟩,⟨Z473,Z1581,(R u57 Z2926 57),Z473⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z3579,(R u71 Z736 71)⟩,⟨Z969,(R u60 Z2243 60),Z3952,Z969⟩⟩,⟨⟨Z179,(R (R Z1389 u89 89) u123 123),(R u60 (R u56 Z2652 56) 60),Z179⟩,⟨Z497,(R Z1655 u128 128),(R u125 (R u121 Z3143 121) 125),Z497⟩,⟨Z803,(R u101 (R u71 Z1999 71) 101),Z3716,Z803⟩,⟨Z1018,Z2347,(R Z3998 u63 63),Z1018⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1421,Z2683,(R u7 (R Z317 u5 5) 7)⟩,⟨Z569,Z1752,Z3341,Z569⟩,⟨Z892,(R Z2140 u58 58),Z3823,Z892⟩,⟨Z1124,Z2409,Z4052,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,(R u57 Z2503 57),(R Z4113 u63 63)⟩,⟨Z441,Z1537,(R Z2803 u120 120),Z441⟩,⟨Z652,Z1856,Z3512,Z652⟩,⟨Z919,(R Z2221 u123 123),Z3924,Z919⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1336 u89 89) u122 122),Z2618,(R Z4157 u63 63)⟩,⟨Z479,Z1585,(R u60 (R u57 Z3001 57) 60),Z479⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z3632,(R u71 Z746 71)⟩,⟨Z994,Z2256,(R Z3959 u63 63),Z994⟩⟩,⟨⟨Z184,(R (R Z1393 u89 89) u123 123),(R u60 (R u56 Z2658 56) 60),Z184⟩,⟨Z523,(R u37 (R u1 Z1666 1) 37),(R u125 Z3192 125),Z523⟩,⟨(R u65 Z840 65),(R u56 Z2030 56),Z3724,(R u65 Z840 65)⟩,⟨Z1025,Z2361,Z4017,Z1025⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1426,(R (R Z2698 u120 120) u124 124),(R u71 (R Z333 u69 69) 71)⟩,⟨Z577,Z1758,Z3382,Z577⟩,⟨Z899,Z2158,Z3854,Z899⟩,⟨(R u7 Z1137 7),Z2418,(R Z4067 u32 32),(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),(R Z2563 u58 58),(R Z4130 u63 63)⟩,⟨Z456,Z1541,(R Z2855 u120 120),Z456⟩,⟨Z690,Z1867,Z3563,Z690⟩,⟨Z945,(R u60 Z2226 60),(R Z3937 u63 63),Z945⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1340 u122 122),(R (R Z2642 u113 113) u123 123),(R u71 (R u65 Z126 65) 71)⟩,⟨Z484,Z1597,(R u57 Z3014 57),Z484⟩,⟨Z788,(R u101 Z1936 101),Z3663,Z788⟩,⟨Z999,Z2264,(R Z3979 u63 63),Z999⟩⟩,⟨⟨Z188,(R u60 Z1398 60),(R u60 Z2662 60),Z188⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),Z3319,Z531⟩,⟨Z864,(R Z2060 u120 120),Z3776,Z864⟩,⟨(R Z1073 u69 69),Z2368,(R Z4033 u63 63),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),Z1434,(R u101 Z2736 101),(R u71 Z365 71)⟩,⟨Z593,Z1765,Z3388,Z593⟩,⟨Z904,(R (R Z2167 u105 105) u122 122),Z3881,Z904⟩,⟨(R u71 Z1163 71),Z2468,(R (R Z4078 u32 32) u63 63),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1254 57),(R (R Z2588 u113 113) u122 122),(R Z4140 u48 48)⟩,⟨Z467,Z1553,(R u56 Z2882 56),Z467⟩,⟨Z704,(R u37 (R Z1888 u5 5) 37),Z3570,Z704⟩,⟨Z958,(R u60 Z2233 60),Z3943,Z958⟩⟩,⟨⟨Z158,Z1365,Z2647,Z158⟩,⟨Z488,Z1635,(R u125 (R u121 Z3136 121) 125),Z488⟩,⟨Z796,(R u101 Z1940 101),Z3708,Z796⟩,⟨Z1008,(R u101 Z2304 101),Z3986,Z1008⟩⟩,⟨⟨Z287,Z1408,(R u56 Z2666 56),Z287⟩,⟨Z541,Z1729,Z3331,Z541⟩,⟨Z879,(R u57 Z2080 57),Z3784,Z879⟩,⟨Z1115,Z2372,(R Z4043 u48 48),Z1115⟩⟩,⟨⟨(R u71 Z369 71),Z1500,Z2760,(R u71 Z369 71)⟩,⟨Z597,Z1814,Z3437,Z597⟩,⟨Z908,Z2179,Z3904,Z908⟩,⟨(R u71 Z1172 71),(R Z2484 u128 128),Z4092,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u56 Z1201 56),(R u57 Z2493 57),Z4105⟩,⟨(R u65 Z418 65),Z1527,Z2796,(R u65 Z418 65)⟩,⟨Z635,Z1845,Z3505,Z635⟩,⟨Z913,(R (R Z2217 u105 105) u123 123),Z3916,Z913⟩⟩,⟨⟨(R u65 Z69 65),(R Z1313 u58 58),Z2594,(R (R Z4151 u48 48) u62 62)⟩,⟨Z476,Z1582,(R u57 Z2927 57),Z476⟩,⟨(R u71 Z739 71),(R u101 (R Z1904 u69 69) 101),Z3589,(R u71 Z739 71)⟩,⟨Z970,Z2250,(R Z3953 u48 48),Z970⟩⟩,⟨⟨Z181,(R (R Z1390 u89 89) u123 123),(R u56 Z2653 56),Z181⟩,⟨Z499,(R Z1656 u128 128),(R u125 (R u121 Z3144 121) 125),Z499⟩,⟨Z804,(R u101 (R u71 Z2000 71) 101),Z3718,Z804⟩,⟨Z1020,Z2356,Z4004,Z1020⟩⟩,⟨⟨(R u71 Z320 71),Z1422,Z2689,(R u71 Z320 71)⟩,⟨Z570,Z1754,Z3351,Z570⟩,⟨Z894,(R Z2141 u58 58),Z3827,Z894⟩,⟨Z1126,Z2411,(R Z4063 u62 62),Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2541,Z4115⟩,⟨Z447,Z1538,Z2806,Z447⟩,⟨Z670,Z1861,Z3514,Z670⟩,⟨Z922,(R (R Z2222 u105 105) u123 123),Z3928,Z922⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1337 u89 89) u122 122),Z2619,(R Z4160 u62 62)⟩,⟨Z480,Z1586,(R u60 (R u57 Z3002 57) 60),Z480⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z3633,(R u71 Z748 71)⟩,⟨Z995,Z2258,Z3967,Z995⟩⟩,⟨⟨Z185,Z1394,(R u56 Z2659 56),Z185⟩,⟨Z525,(R u37 (R u1 Z1677 1) 37),(R (R Z3210 u122 122) u128 128),Z525⟩,⟨(R u65 Z843 65),Z2048,Z3756,(R u65 Z843 65)⟩,⟨Z1028,Z2365,Z4021,Z1028⟩⟩,⟨⟨(R u7 Z339 7),Z1428,(R (R Z2699 u120 120) u124 124),(R u7 Z339 7)⟩,⟨Z579,Z1760,Z3384,Z579⟩,⟨Z901,Z2161,Z3866,Z901⟩,⟨(R u7 Z1146 7),Z2432,(R Z4071 u32 32),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R Z2565 u58 58),(R Z4131 u63 63)⟩,⟨Z458,Z1542,(R Z2856 u120 120),Z458⟩,⟨Z697,Z1868,Z3564,Z697⟩,⟨Z947,Z2227,(R Z3938 u63 63),Z947⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1341,(R Z2643 u113 113),(R u71 (R u65 Z127 65) 71)⟩,⟨Z485,Z1598,(R u57 Z3015 57),Z485⟩,⟨Z790,(R u101 Z1937 101),Z3665,Z790⟩,⟨Z1000,Z2267,Z3981,Z1000⟩⟩,⟨⟨Z189,Z1402,Z2663,Z189⟩,⟨Z535,Z1712,Z3321,Z535⟩,⟨Z871,(R u57 Z2067 57),Z3780,Z871⟩,⟨(R Z1075 u69 69),Z2369,Z4034,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z366 71),Z1437,(R u125 (R u101 Z2740 101) 125),(R u71 Z366 71)⟩,⟨Z594,Z1773,Z3410,Z594⟩,⟨Z905,(R (R Z2168 u105 105) u122 122),Z3898,Z905⟩,⟨(R u71 Z1165 71),Z2472,Z4080,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1288,(R (R Z2589 u113 113) u122 122),Z4142⟩,⟨Z469,Z1564,(R u57 Z2920 57),Z469⟩,⟨Z705,(R u101 Z1890 101),Z3572,Z705⟩,⟨Z961,(R u60 Z2237 60),(R Z3945 u32 32),Z961⟩⟩,⟨⟨Z161,Z1367,(R u60 Z2649 60),Z161⟩,⟨Z491,Z1637,(R u125 (R u121 Z3137 121) 125),Z491⟩,⟨Z800,(R u101 Z1941 101),Z3712,Z800⟩,⟨Z1009,(R u101 Z2317 101),Z3987,Z1009⟩⟩,⟨⟨Z290,(R u60 Z1409 60),(R u60 Z2667 60),Z290⟩,⟨Z544,Z1735,Z3335,Z544⟩,⟨Z880,Z2117,Z3786,Z880⟩,⟨Z1117,Z2375,Z4045,Z1117⟩⟩,⟨⟨(R u71 Z370 71),Z1505,(R u56 Z2766 56),(R u71 Z370 71)⟩,⟨Z598,Z1817,Z3439,Z598⟩,⟨Z909,Z2191,Z3906,Z909⟩,⟨(R u71 Z1174 71),(R Z2485 u128 128),(R Z4099 u62 62),(R u71 Z1174 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2453167 ok2453167)
