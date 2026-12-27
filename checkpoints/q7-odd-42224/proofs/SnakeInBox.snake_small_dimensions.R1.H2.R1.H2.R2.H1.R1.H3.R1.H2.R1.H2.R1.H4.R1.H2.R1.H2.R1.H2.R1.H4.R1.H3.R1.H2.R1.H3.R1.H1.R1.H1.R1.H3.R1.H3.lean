import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2373542 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 69825364451415) (lf 13422755912) (lf 1161964990027153414)) (node (lf 1318945) (lf 9445818464107210014928) (lf 1318945) (lf 1318945)) (node (lf 66524816023593) (lf 3547567) (lf 66524816023593) (lf 66524816023593)) (node (lf 128657491869900) (lf 10201530392) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 647199) (lf 62129454243941) (lf 123159530176596) (lf 647199)) (node (lf 1351717) (lf 140754468700348) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 3375457) (lf 12685107373) (lf 12685107373)) (node (lf 53331750395977) (lf 10470015004) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 14295441557) (lf 128108474212521) (lf 15301656676) (lf 14295441557)) (node (lf 58827831877675) (lf 3350935) (lf 58827831877675) (lf 58827831877675)) (node (lf 12819325087) (lf 3375481) (lf 12819325087) (lf 12819325087)) (node (lf 123709622493385) (lf 13892943916) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 32437539397651) (lf 139104396091565) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737416605713) (lf 3244315) (lf 35737416605713) (lf 35737416605713)) (node (lf 15369674949) (lf 1695751) (lf 15369674949) (lf 15369674949)) (node (lf 123709890978005) (lf 109964048269376) (lf 123709890978005) (lf 123709890978005)))) (node (node (node (lf 1613973) (lf 1585320401457250336) (lf 14228774996) (lf 1613973)) (node (lf 35736342732825) (lf 991333) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881812010) (lf 3490121) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 5167947789) (lf 94568469331996) (lf 5167947789) (lf 5167947789))) (node (node (lf 1695889) (lf 62129454243881) (lf 14228062292) (lf 1695889)) (node (lf 15369314469) (lf 210015244632158) (lf 15369314469) (lf 15369314469)) (node (lf 139100906021021) (lf 3490145) (lf 139100906021021) (lf 139100906021021)) (node (lf 62128917192721) (lf 13892911144) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 1745045) (lf 7449960491) (lf 15301853284) (lf 1745045)) (node (lf 1417261) (lf 3178761) (lf 1417261) (lf 1417261)) (node (lf 11806208975238779568160) (lf 3506553) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1794139) (lf 125355869110316) (lf 1794139) (lf 1794139))) (node (node (lf 119857371906203) (lf 1957999) (lf 119857371906203) (lf 119857371906203)) (node (lf 132503030849709) (lf 3424553) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535120437257) (lf 983047) (lf 44535120437257) (lf 44535120437257)) (node (lf 139103053766813) (lf 125357211287616) (lf 139103053766813) (lf 139103053766813)))) (node (node (node (lf 319495) (lf 1876069) (lf 1695846) (lf 319495)) (node (lf 35736342700049) (lf 827477) (lf 35736342700049) (lf 35736342700049)) (node (lf 103366643761306) (lf 3178833) (lf 103366643761306) (lf 103366643761306)) (node (lf 647239) (lf 116558702215196) (lf 647239) (lf 647239))) (node (node (lf 113261375897744) (lf 66527500738601) (lf 835670) (lf 113261375897744)) (node (lf 10847144907794593103878) (lf 141304224686305) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16980091037) (lf 3424615) (lf 16980091037) (lf 16980091037)) (node (lf 1531274456545656852) (lf 125355600674856) (lf 1531274456545656852) (lf 1531274456545656852))) (node (node (lf 1253401) (lf 68727060930605) (lf 16107159664) (lf 1253401)) (node (lf 90673421238059478307602444) (lf 3244303) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1153027620231151792) (lf 3391869) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 53332555817045) (lf 109963645616186) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 85837127663781805736280084) (lf 69826438324327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12684927125) (lf 3359035) (lf 12684927125) (lf 12684927125)) (node (lf 8560262142083443769540) (lf 105563317338136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 139103053717709) (lf 704579) (lf 139103053717709) (lf 139103053717709)))) (node (node (node (lf 24740957921293) (lf 129757741613220) (lf 16913129596) (lf 24740957921293)) (node (lf 8264866511433774596240) (lf 141304224653501) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723839311931) (lf 3359063) (lf 68723839311931) (lf 68723839311931)) (node (lf 1695943) (lf 10469818396) (lf 1695943) (lf 1695943))) (node (node (lf 1220629) (lf 62129453998121) (lf 15033221216) (lf 1220629)) (node (lf 89464347826477860678565896) (lf 3227907) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 69823350956079) (lf 3457393) (lf 69823350956079) (lf 69823350956079)) (node (lf 118761551593620) (lf 138549740404776) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 10330428900450345598984) (lf 139104127639725) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737416622121) (lf 3424537) (lf 35737416622121) (lf 35737416622121)) (node (lf 11953940565911115702338) (lf 3441023) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 53332555702301) (lf 125356808634426) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 8117414155484147122316) (lf 13577312605488510992432) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1343636) (lf 3408193) (lf 1343636) (lf 1343636)) (node (lf 12175328519692063703106) (lf 116558433779736) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 53332690034775) (lf 123158724870216) (lf 53332690034775) (lf 53332690034775))))) (node (node (node (node (lf 1220749) (lf 69825364418591) (lf 138551887888456) (lf 1220749)) (node (lf 35736342749213) (lf 8892402629997261095088) (lf 35736342749213) (lf 35736342749213)) (node (lf 66524816023577) (lf 3227973) (lf 66524816023577) (lf 66524816023577)) (node (lf 5436448837) (lf 138548666662936) (lf 5436448837) (lf 5436448837))) (node (node (lf 647215) (lf 66527500755045) (lf 125358553464916) (lf 647215)) (node (lf 55528357437477) (lf 139104060407996) (lf 55528357437477) (lf 55528357437477)) (node (lf 12685107357) (lf 3408225) (lf 12685107357) (lf 12685107357)) (node (lf 62128917192781) (lf 102265856147496) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 14295441557) (lf 128108407095464) (lf 131956697071716) (lf 14295441557)) (node (lf 10994736874783114616866) (lf 3449251) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1581121) (lf 3424633) (lf 1581121) (lf 1581121)) (node (lf 123709622493337) (lf 116559775957036) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 50031738724379) (lf 139104127590605) (lf 50031738724379) (lf 50031738724379)) (node (lf 62126769446957) (lf 3391773) (lf 62126769446957) (lf 62126769446957)) (node (lf 56630687899719) (lf 14227767303) (lf 56630687899719) (lf 56630687899719)) (node (lf 139103322218715) (lf 13893107776) (lf 139103322218715) (lf 139103322218715)))) (node (node (node (lf 1613989) (lf 1585320401323032608) (lf 704591) (lf 1613989)) (node (lf 53328528777241) (lf 991317) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371881811994) (lf 3195211) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 15906611405) (lf 102265050841116) (lf 15906611405) (lf 15906611405))) (node (node (lf 1433759) (lf 66527500755017) (lf 138552693194836) (lf 1433759)) (node (lf 1417381) (lf 210015244632126) (lf 1417381) (lf 1417381)) (node (lf 16980123837) (lf 3514795) (lf 16980123837) (lf 16980123837)) (node (lf 101553901283135817486237712) (lf 116559507521576) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 17044108140563) (lf 15906726059) (lf 983142) (lf 17044108140563)) (node (lf 90671650296583557193433100) (lf 3195149) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 11806208975238779502624) (lf 3539321) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14832853147) (lf 11543707692) (lf 14832853147) (lf 14832853147))) (node (node (lf 1286173) (lf 69826572574827) (lf 1286173) (lf 1286173)) (node (lf 132503030833297) (lf 3522857) (lf 132503030833297) (lf 132503030833297)) (node (lf 12101532526851584983048) (lf 85772107743256) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 139103322218709) (lf 12885884992) (lf 139103322218709) (lf 139103322218709)))) (node (node (node (lf 22541666230281) (lf 129757943210180) (lf 16107823216) (lf 22541666230281)) (node (lf 53328528744465) (lf 206716307046456) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548349) (lf 3211601) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 10469687324) (lf 778319) (lf 778319))) (node (node (lf 5435957257) (lf 57731139051561) (lf 983126) (lf 5435957257)) (node (lf 1384489) (lf 141304224686273) (lf 1384489) (lf 1384489)) (node (lf 139100905906333) (lf 3506535) (lf 139100905906333) (lf 139100905906333)) (node (lf 121510330671253) (lf 11275124776) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 10330320810210796666888) (lf 68726792233005) (lf 16912449656) (lf 10330320810210796666888)) (node (lf 130303739125925) (lf 3326223) (lf 130303739125925) (lf 130303739125925)) (node (lf 1153027620231151776) (lf 3416479) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 53332555816989) (lf 13893058618) (lf 53332555816989) (lf 53332555816989))) (node (node (lf 85837127663781805736280076) (lf 69826438324271) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12617810068) (lf 3522875) (lf 12617810068) (lf 12617810068)) (node (lf 647245) (lf 10201096216) (lf 647245) (lf 647245)) (node (lf 139103053717661) (lf 983107) (lf 139103053717661) (lf 139103053717661)))) (node (node (node (lf 42334217805837) (lf 1062977070777794724) (lf 1032271) (lf 42334217805837)) (node (lf 2617548835) (lf 139104127525053) (lf 2617548835) (lf 2617548835)) (node (lf 35738221912093) (lf 3424599) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827023) (lf 131951865233436) (lf 1827023) (lf 1827023))) (node (node (lf 46731190542357) (lf 66527500509225) (lf 15033368672) (lf 46731190542357)) (node (lf 1400875) (lf 3252619) (lf 1400875) (lf 1400875)) (node (lf 69823350956063) (lf 3482023) (lf 69823350956063) (lf 69823350956063)) (node (lf 120960574849172) (lf 11275321384) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 10330428900450345582600) (lf 139104396091621) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737416605737) (lf 3473689) (lf 35737416605737) (lf 35737416605737)) (node (lf 125908377215173) (lf 3473791) (lf 125908377215173) (lf 125908377215173)) (node (lf 68725987057693) (lf 12483231802) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 8117414157133615890572) (lf 13577312605488242360368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12617810068) (lf 3440961) (lf 12617810068) (lf 12617810068)) (node (lf 1695949) (lf 123155503644696) (lf 1695949) (lf 1695949)) (node (lf 69825498701915) (lf 125357748158536) (lf 69825498701915) (lf 69825498701915))))) (node (node (node (node (lf 1351821) (lf 1843297) (lf 13422805064) (lf 1351821)) (node (lf 35736342749209) (lf 9445818464107209818288) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279021593) (lf 3424585) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241787981) (lf 10201579544) (lf 6241787981) (lf 6241787981))) (node (node (lf 9961593105864873607174) (lf 57731273498665) (lf 14227914836) (lf 9961593105864873607174)) (node (lf 11611218085) (lf 1153060608667254972) (lf 11611218085) (lf 11611218085)) (node (lf 16980091067) (lf 3440993) (lf 16980091067) (lf 16980091067)) (node (lf 62128917192777) (lf 105564391079976) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 1286293) (lf 1925227) (lf 15301804132) (lf 1286293)) (node (lf 129205167038635) (lf 3547567) (lf 129205167038635) (lf 129205167038635)) (node (lf 96716463925156082222497824) (lf 3449251) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 119311307448473) (lf 11543429164) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 10404368998033204142098) (lf 139104127590573) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737416572945) (lf 3227943) (lf 35737416572945) (lf 35737416572945)) (node (lf 1687751) (lf 704519) (lf 1687751) (lf 1687751)) (node (lf 139103053766869) (lf 116561118134336) (lf 139103053766869) (lf 139103053766869)))) (node (node (node (lf 73735) (lf 9445746397716005191888) (lf 15034081376) (lf 73735)) (node (lf 35736342732817) (lf 1024101) (lf 35736342732817) (lf 35736342732817)) (node (lf 104466222637226) (lf 3244363) (lf 104466222637226) (lf 104466222637226)) (node (lf 1695823) (lf 109961632350236) (lf 1695823) (lf 1695823))) (node (node (lf 1695903) (lf 66527500754985) (lf 14228111444) (lf 1695903)) (node (lf 15369347237) (lf 210015244501054) (lf 15369347237) (lf 15369347237)) (node (lf 12684992669) (lf 3539297) (lf 12684992669) (lf 12684992669)) (node (lf 132506252353737) (lf 11274993704) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 47830433718291) (lf 1941613) (lf 1032294) (lf 47830433718291)) (node (lf 90673421238059478307651620) (lf 3162383) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11806208975238511067168) (lf 3187075) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 122060556427418) (lf 138550008840236) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 51129237020685) (lf 69826572574823) (lf 51129237020685) (lf 51129237020685)) (node (lf 7084346957107568115856) (lf 3309867) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12101532530700077023240) (lf 92369177608216) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 139103322218701) (lf 12885934144) (lf 139103322218701) (lf 139103322218701)))) (node (node (node (lf 40134926082057) (lf 129757943210148) (lf 983119) (lf 40134926082057)) (node (lf 53330676293657) (lf 2072701) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026797) (lf 3342673) (lf 35738222026797) (lf 35738222026797)) (node (lf 909391) (lf 123155772080156) (lf 909391) (lf 909391))) (node (node (lf 11879587985) (lf 66528037642313) (lf 16912449622) (lf 11879587985)) (node (lf 89464347826474012186542088) (lf 141304224555201) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1564735) (lf 3375473) (lf 1564735) (lf 1564735)) (node (lf 120960776315076) (lf 131952670539816) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 10330428900450345598996) (lf 139104396091627) (lf 1032312) (lf 10330428900450345598996)) (node (lf 8707709976289488437388) (lf 3326231) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 565315) (lf 3359103) (lf 565315) (lf 565315)) (node (lf 53332555767885) (lf 116560715481146) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 85837127663781805736230924) (lf 69826438291503) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1540260) (lf 3350935) (lf 1540260) (lf 1540260)) (node (lf 745551) (lf 109961363914776) (lf 745551) (lf 745551)) (node (lf 139103053652125) (lf 13893173320) (lf 139103053652125) (lf 139103053652125)))) (node (node (node (lf 1207006484530069517) (lf 1612349146718330950) (lf 1695870) (lf 1207006484530069517)) (node (lf 2885984291) (lf 140754468831452) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 3490135) (lf 68723839311917) (lf 68723839311917)) (node (lf 1958095) (lf 10469965852) (lf 1958095) (lf 1958095))) (node (node (lf 10537345173) (lf 132506789388489) (lf 138553498501216) (lf 10537345173)) (node (lf 32438747504683) (lf 3293443) (lf 32438747504683) (lf 32438747504683)) (node (lf 69823216705583) (lf 3539313) (lf 69823216705583) (lf 69823216705583)) (node (lf 990910679573102740) (lf 102266124582956) (lf 990910679573102740) (lf 990910679573102740))) (node (node (lf 1269787) (lf 132507057823917) (lf 1269787) (lf 1269787)) (node (lf 26941055115281) (lf 3522841) (lf 26941055115281) (lf 26941055115281)) (node (lf 14295834821) (lf 3539327) (lf 14295834821) (lf 14295834821)) (node (lf 68725718556701) (lf 138550948364346) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 4228112411) (lf 13577312604388730732592) (lf 4228112411) (lf 4228112411)) (node (lf 12617810068) (lf 3506497) (lf 12617810068) (lf 12617810068)) (node (lf 1794255) (lf 125354526933016) (lf 1794255) (lf 1794255)) (node (lf 69825498701911) (lf 13422608456) (lf 69825498701911) (lf 69825498701911))))) (node (node (node (node (lf 1351829) (lf 1585320401457348640) (lf 14227767375) (lf 1351829)) (node (lf 53330676293663) (lf 1024121) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 3457353) (lf 1531963) (lf 1531963)) (node (lf 7315529805) (lf 92369446043676) (lf 7315529805) (lf 7315529805))) (node (node (lf 1302673) (lf 66528037642343) (lf 131955623329876) (lf 1302673)) (node (lf 1384613) (lf 69826438225983) (lf 1384613) (lf 1384613)) (node (lf 139100906021037) (lf 3473761) (lf 139100906021037) (lf 139100906021037)) (node (lf 53331750363153) (lf 109962437656616) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 14295474325) (lf 7449976939) (lf 138553766936676) (lf 14295474325)) (node (lf 128654538801323) (lf 3383707) (lf 128654538801323) (lf 128654538801323)) (node (lf 11806208975238779568176) (lf 3473785) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123159866572952) (lf 123156845821996) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 120409073885339) (lf 8855504637150434525356) (lf 120409073885339) (lf 120409073885339)) (node (lf 62126769446953) (lf 3309863) (lf 62126769446953) (lf 62126769446953)) (node (lf 1646665) (lf 15301640199) (lf 1646665) (lf 1646665)) (node (lf 121510733455517) (lf 123158187999296) (lf 121510733455517) (lf 121510733455517)))) (node (node (node (lf 188423) (lf 8302034753247350751392) (lf 15302516836) (lf 188423)) (node (lf 53330676293661) (lf 1024085) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222637210) (lf 3342667) (lf 104466222637210) (lf 104466222637210)) (node (lf 663631) (lf 13892812828) (lf 663631) (lf 663631))) (node (node (lf 1695919) (lf 57731273269289) (lf 15301640278) (lf 1695919)) (node (lf 1876133) (lf 1720444884026638398) (lf 1876133) (lf 1876133)) (node (lf 16980091053) (lf 3359079) (lf 16980091053) (lf 16980091053)) (node (lf 1744981) (lf 123156577386536) (lf 1744981) (lf 1744981))) (node (node (lf 10256777031044682629126) (lf 68726792478765) (lf 16107110512) (lf 10256777031044682629126)) (node (lf 90673421238059478307651596) (lf 3211535) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 11806208974138999439392) (lf 3219847) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1810525) (lf 11543756844) (lf 1810525) (lf 1810525))) (node (node (lf 85835946946058649289785356) (lf 69826572574767) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8855234388183685070992) (lf 3391789) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 12101532530700077006856) (lf 102264782405656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 139103322218653) (lf 14227767363) (lf 139103322218653) (lf 139103322218653)))) (node (node (node (lf 9740205152083120300038) (lf 127558718357668) (lf 1695864) (lf 9740205152083120300038)) (node (lf 53330676293649) (lf 1711436585126035516) (lf 53330676293649) (lf 53330676293649)) (node (lf 35738222026781) (lf 3391829) (lf 35738222026781) (lf 35738222026781)) (node (lf 1712335) (lf 125354795368476) (lf 1712335) (lf 1712335))) (node (node (lf 1812111379) (lf 66528037642281) (lf 125359358771296) (lf 1812111379)) (node (lf 89464347826477860678582280) (lf 141303352131776) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 69823350956091) (lf 3441009) (lf 69823350956091) (lf 69823350956091)) (node (lf 120960776315028) (lf 11275272232) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 10330428896601853558792) (lf 139104127639781) (lf 16912466044) (lf 10330428896601853558792)) (node (lf 7449468971) (lf 3408153) (lf 7449468971) (lf 7449468971)) (node (lf 1613893) (lf 3383707) (lf 1613893) (lf 1613893)) (node (lf 53332555767837) (lf 123157785346106) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 121506572230805) (lf 1974385) (lf 121506572230805) (lf 121506572230805)) (node (lf 1540244) (lf 3375425) (lf 1540244) (lf 1540244)) (node (lf 876623) (lf 13892780056) (lf 876623) (lf 876623)) (node (lf 1826911) (lf 116561655005256) (lf 1826911) (lf 1826911)))) (node (node (node (lf 647185) (lf 1908841) (lf 14227783764) (lf 647185)) (node (lf 2886000675) (lf 140754468831420) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311901) (lf 3318163) (lf 68723839311901) (lf 68723839311901)) (node (lf 1712209) (lf 138548935098396) (lf 1712209) (lf 1712209))) (node (node (lf 1253525) (lf 132506789388457) (lf 15033417824) (lf 1253525)) (node (lf 32438613270563) (lf 3326211) (lf 32438613270563) (lf 32438613270563)) (node (lf 69823216705567) (lf 3252619) (lf 69823216705567) (lf 69823216705567)) (node (lf 188022797295686) (lf 109962706092076) (lf 188022797295686) (lf 188022797295686))) (node (node (lf 32437673631771) (lf 139104396091597) (lf 32437673631771) (lf 32437673631771)) (node (lf 62125695672361) (lf 3195163) (lf 62125695672361) (lf 62125695672361)) (node (lf 15369576645) (lf 10200743943) (lf 15369576645) (lf 15369576645)) (node (lf 68725718491165) (lf 12483280954) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 12819095707) (lf 141303419314353) (lf 12819095707) (lf 12819095707)) (node (lf 35737953443865) (lf 3522881) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925327) (lf 131951596797976) (lf 1925327) (lf 1925327)) (node (lf 69825498701855) (lf 131954818023496) (lf 69825498701855) (lf 69825498701855))))))
set_option maxRecDepth 524288 in
private def p2373542 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12e02581c9845a1092025c3d5009610b4082812b025e0f9424c83c2812702540a4404b87aa0a8c2168105080e0fbc1b1824d0512108c26b826504b6098c1e18427091a037c0e4849907ca0ad4210829306820d1c23e82d100f6012c049449988e2060a246c40903010ce612d829c8613036c044845e85ab0b5412d82630826060216ac443081e1262159c09508bd06a6009809100b5024e13e809303520b3a0e8c117011e05220c7c28b0035060e09b8308827f0744103400d801e003402c413d830a060c0d840f3846e1232068c18f0326082205fc3ed05661142025c1ff0095024e13e827903460ce203dc13d04de0aaa00dc01b076d018605580f280bf04dc1564055826e0caa00dc01b08a5013e13682a8809704fc156401b87b60e04214804f00be113c1508113025604bc09883eb07960e7407f80db0112053c17c82fb05de0b6401d82a10226105c20a836907e60a74126825b04aa097c22281810146072406880cd01ba006c05f80bd018205e415f82c10096015202fc04f07b60e04150812b07d6039c150811301fe1342027c04f000e0faa027c3db070210a4261844f056210ec22a84dd0796133c17b82f905f60bf423e82e305b20ca41c4804f073a04c402280fb000a01ea027c115012a03fc01d81d7095212ac049807100ea082c02f8061003606ac02782d50629137609784db84c20a8a261c42909861366148844489a709b4195835586aa09e2261c38107b6130c26983ca89af095c15142178012085a26ac0bb019d134e07f80e7022a134622a83450895133e07f8309026e1152261c12f094b09941514469826e12b21cdc13105410e2609b833486af0254044839482bf057c10d434f85520d3623481be868b04dc1a1c147067f119c195433b800e0dc219cc26b06010cae13682aa863f02ac249431d84c20a92049c0130126016a185c015047202e2176c04501f5037606e801901a1030e00082ed01850c2606d84a485eb0bd41c4811507150bd608b811b077903be251805a804f009c0774199814602e20b2c19902c90afe17a82be85ab0bd416a4001863e0002172c33f05c90c061a7830a85970d3c1654025869a0092175c30105d50c161a28304860f0cac18e42f386560c22168c33b06710b3619d8306804b0b3401242bd85a20092000c2bd00010afe15f800085e308d41a140b18236130a00bc00d002d004600880b08357063c0d5415982aa0562027c00f009d01de03b839a85c308c411b844281d70c0417940e986ae0bc2018c0eb01d200c215cc06500020ae417044cd88fa0d021fec0c50219097612e821a8497092c086431b863608ec11583b286370e9c11683fc86070cfc18142c385860c6a187c25f053905e618781788997048407d44c980b2128c0a741cd83ca0732263c28708ad123e145842c86870694149848f068505be0d2816e85b30d1416c42dd85121152162c2c505b91316071810308bd0b3e16780248987040c07184b68983058c10e44bf8512112225ec0430977029c07c44b98262011407b44b7811e117e22f8292800f04ac07a812b000d0ba61a282e8896b02a407a44b385161152254c03b09510aee05c814d05760ba2258c1a5041512b608b84ac895f029c164430d861a05e2256c089029112ae04a80548953022c253c01500b5129608a814689470aec16c44a183ca06ea18cc35706310e6e0e5806887330a241cb80af05120e5c145839102c20a241cb821907320a241cb8287073e096c1cd82270525127e12d845a893b04ac150449b84aa126612f8180892f065c0ce8282892b109c15884208427056c109430b861605e21a9c0a901f10cd60fe82ac865f0cd419742e386a60b8a10ac25b0429124e09780f488bf117c0a7449182b6085a247c20b05870b0c19242df869e0b7a177c35305dd1226132829e88c7118c1714487838a10a2242c467029511fe23e832087ef010c07b433586ae0cd20dcc02502f20b3c1a7830a82af055c0dc43bf83e60a8207ec0fd08060a341fd80af077d0f8617e832986560ca21dfc0fd08060a3c1fb838d809203e21aac47d066903f623f80fd07c20a66095848081fb101423f840105160fdc07e848705320b1e0b0821a81fb12141ba8401020611fc244821f01fa0ffc158823f07f20e9c04a829306860b0c17d814d0292036c08983bf015a03d207ec40105160fdc2428375058e02241c68131008e121c07e42c7890a0dd4200810308fe122424780a907fa09b41558355058e0bdc0a4811301e9123e200821f090a0dd4081847f09120e9c246c0e7029a11c623882fa891709b40a584670555122609b83d108db0494240446788ce0d5217fc2ff08da0ab2243c0af08fd121623f840105160fdc0218483815e03e2240c0af01e911fe1fd8289080111f61ab835486b303fc0a6433186620d141ac447b81ea001e00380f688f30d141a1447783fa081a23ac0db08e702240a7447185860d0c149446f809203ea236c2c506b911ae0f982a285330a6407a446986b20d1418d446786ae0bda164c03f01f1005e0128017059a0d3416442d3808e03ea160c02505820b4a232c1db040d118e1a982f886a30d4c1a8446186ae0cba22fc34305770d1417d42b985760ae222ec2c505fd0c5e1a9831688b704ac14f4459814e03d20ecc1a303b2082a0fcc1d303f2081a0dac15b0369) (ReplayFast.packedGroup 6 0x36c09783c487c70f8c201c28b04310fd6143843487c701dc145839d011e10cc13384fa87bb044c27d43d385460a8412d82b683930a4c14581c886c300fc1a9c34b08ba0d8407b812f024a0d4c1e343c182020a4c1c782870476071420143b98202036c0a743a9851610821c7c287080d0e2e14383b886ef049427d4361850e10f21a9c18307ad0b56143828901f202bc2234127824e129215ec39307120e2a14cc0db096d09be13782a0850b10d41c483dc85030f141c483bc84df0a8c13082b6810f021c103426782260f6c0978125079606ec06d8485071108661478452841f03e40f8c28d015e11120d9c3c3033b0c7c215419b826e07440cbc4670711061611d84de830304dc0dd417f84ae08620bdc1f1002104ce0f881e509c904a611d823107f503b609984a481a710840f78390802300440c04031802200c203ec1e503e2139a017c429073a07cc229402d840e0614104402988a60f2c26d844e8023105c0948417002200a41bb828901da103a014c4170052034c20c80110512103c0cb829302060c9c1f14029853200b40698419005209dc008817f02f6029401783d3024a0a8c07a80a904cd00be1a0847d020e00ba03bc131095100b614c834108fa00b4017c41d07a60f8c0148055082100b601683c100fa0042016c0c901a61064092802f005a05fc07b80c700ee04420cbc029044e10420bec0a90719043e02284f4802300441d440d3851a103c00883a9015203e402484f08023105c143801109e60f8a008c41902fa00bc0bf817b002204d420e813709d2034c08680c7026a05fc0be817b083a04dc27480d3021e00b40c78068831b01ac03440d382fe05f40bd8137024a13a2008c417020200a407382370022044c05bc471028d004620c80d3082e040401480e702fa05fc0cb819b02f610740ce837701e60204042809101120e3c0f7820f002206cc2044011882e00a411b8293068e0b441a582eb06c206340e082a307ea093400a8279016e026c136826f057a00420d9c28b082d067620b80d3005203cc0ce81c3025106760408417032e066c10781eb02530a2c20440d3882e040401480e7046e05f40bf817b081a0a4c1a5845d033a034c0a68147011e044c254838e81a710340a1802904ee05f40bf817b026a107415b813709d2034c20b81010052039c11b817d02fe05ec0898129096e0e3a0cec4170052039c0808237081a0ddc04a845f02260a4c1a5845d061604d40a1827702fa05fc0bd841d056e04dc27480d3821e043401682a1053e13dc03b80d3099500a620b828b05121024207829907c600a4081810106ee0ea4076c04306a500a614c84170512103c143841905aa104c0178029032e06740d9812f08de0a04142823f01d911be16a84170512103c20981b308de10440bd817d02fe0a1c20c8131071e04941e9829907c60a2c20482b1083a103409b81d105f611e427e823f0436056c1fa822b052513f620b81b308220a1c20c812f078205ec0be817f02620e3c089829907c60ea424bc0db045a12da237c417051213f20d9c29907c6105c144840f050e1064145840905aa104c0be802f005205fc0bd829f05460ac40f9840d071e06cc1d4846f015a0f0407680db0236125c10f84b6836708fc05480fb0366086a14cc4170512103c1438299083113f6057840e89f700fc07b44f7805e05fc27b44f9824a03da27bc0c7021913d605684ca89e7001c20c44f1851e102216ac41702fa05fc143828905aa1062277c103028d13b6092845883170a7c0c582a0825b02b4096406780ce043a275c255053d0bfe17f809289bf0404149403d807a137a0a2c2e902890666119819880f3019c03c44a9807a03da17ac0c900d60bd2135c19504d503ce08080f2803702cc00d4221844212a2025c0ff009506a607f81a889d30f4c0c044e7882e0602272c41d0301055e01c815684b3096414f442381fe108a271c1610431138612b829e812f069c04b820a865f0cbc13c4275827209d415544df824603da26ec125021d13461f280e30785133e0fe81d708fd0f6e092812b07b604dc1f544c3812a03fc253438f871e0602183c16303fa0c1a24dc41709350b960e981fb040d0af617282bc894707d412f82a288ff0ab423f820686ab0d54155412d825a0b4a0aec15d037909ae137826b037101660a484a300b1130602484ba896b028414d42c3858606fa255c043015a03e2254c26d0981124e02381b688eb04740a343ef834a0822052c0a509250d661f0814c8667069411c827a861702541ac4307843a0ccc18381be83770f6c18581ba85b703fc16d42f585ea0fba16dc09501ce00540d2823900b60b6c16c82d105f60c9413d814d054e0822185c28b06150c9e09584b4861701241ea42cd8012086a0ddc1bb07aa0a4424183d8828b0bec0a241bb83760f6a165c2cd064d0a6e07f80e7061506ee14483d9050e0f741398161015e06ec14d8218842b08fc10a407d814a048407a401d80e201d403e801d05960b3a12ec0ad04b911ce07f803b0112129a211c0e708e509ce05780fa81b3036409c814681cb09cc155404b81ca02440a7401b8036012c203c28b0855026e05c809b016d0bb600880b6831f02ac176404b8036063c1bc804b03920de408282a105260d2c22e8113025604bc09883e5078611d41c843ef811213121b1c2890845)) (q (ReplayFast.packedGroup 6 0xf2039c38101a210a4021820e80e308ac11183fa80df0a2c00dc40309720e7401981690806006c1db803b014a0f2c0718089029a0bdc23e80678656112a01dc13709da06ea00dc28b007600340b480ff01ce100c14a8051035e112c03381bb00aa0d141ae811708ba0e740a681ef0102006a033c403024a112c114803b001a039c033839d03de0a8c12684d280cf05a407f80e701120cfc0a6403b826e06ec09a8403024a137402e800d00de0a2c201816901fe039c225826d0452019c1ce808900e600ec15181cf03da078c03884e707fa0f2a039c0e7049a099413c83cb067a046c22e842280cf07bc033800f09ae139a037c28b09b10066092808d003201bc01c80fb01420374065824d01760a8c08881cf00ba01ca037c07500de073c02e82a30222093426a40d1827e0c82027c0d1009d06061588180816702cc11741f5823a04640eec11f01230f2c0dd805309e90216042809083af0cac198822083ab097c00841b181360bb200ec08903ba007423941a38246120207ac0e7068500ce0b4810301fe0edc01981af01ea113c0c481f881eb040c07f83b7014a0f2c071829500a2112c14884450152039407a8131073a022409b8117091500ce0198168831302a410a41818542078c24d829e82d30c84145813f87661362070c11b011a03840a5409181220b3a09ec3b7014a0f2a072c0e5073206ea072c3830206114a029c045073900360a181af001900ce0818218804b005411d80b8801b00341c78218801f07d4135400d872611ec092812f02620d3404a80170076075c006810301fe10541ed81bb07960edc23f81fb001e113c25d80f1059a07e2006c131024a005c097804b0302075c01d80950019005e145839c801f045c04a81d7004a038c18d814b05ee0be417d82fd08fa0b8c18b82d9065201ec03a81b1034600640aa81d5002e003c029400d80fe00cc17e8329012a0094006403385f60bf416c83290066016a012c1ff08fd0036105813f05ee0be417d847d062e0b6400682af00b606c409e81550049036622c83b680e3046c0a7846300e100960b481d503560c4c188830101ca0092025c28b0795007601d80ff05ae0b64171831705f601d40d8814f02920364025818901b60072166c25b047e0b321a6c03d0641072e09284dd053e0a840c581cb04960042190c28b070109ae13182a283ab0aac13582ac834707540d1820a84d707fc135408783fe021a18dc0e309620f840a542af832a064c157407f811e046c0a44069821a044403f806883cb02ac26540338066082a0bdc1e502f50b56073835907dd0af606d811b028d08be18d844b045e1002142c0db08e907e626c8428807b07e425e81f9007a0fb41dd8455008603dc21f828507420af4116844c857b040408984b701b60f3c09784ab08110a1603b84c683f300f4216803d096507c61458362807b12bc01e41c98512110201ec03d08760ea402180f905120d8201ec03d07c60faa01ec03d089600fc14281c907160eb40fe84f900ee0e8c07c8387026e023c23f81cf03ae0eac0dec00b0379072601e81c905aa04041458407037604dc0e882f708fa0e2421841c989f20b5201ec03d07ce10ec01f83af020208b4149810106a500f601e83eb0392010c14583e4839300f41e083ea809f00b40fc81b8807b072401e83b7008610cc07b80f9009e07c4229404f80ee099c047839c807b0724021803d009e0e2c116810107ea10440dd404f807a0724142807701ee0f74097804f07460eb41c38137071207f4047847f069a073c1d381bd02b6048614483b0809f08b408082bd011e013c208845f01b60ef2027c101045a0a641e2403d8392010c0e48121086613e422980f7007a044c1ce808f009d05c60ad823d02e1013e0ed81fd08ca0c84191828d063211f41a881bf088a013c14b8163089e09341098400824313e41c580f7007a044c0908101045a0a4c1a5834908ba0ca41fa81fd073e023c23283b90799072601f81c88733049407a41c983920e3c140c2190851072627c81c9076e01dc07b839d0866023c13341c980ee03dc089812f03920eac1cc8390839307241d18387075a04dc04784ce839308b408081c905020af2109c23d042510461c484cd0525103608d83b8827f07ec09f4409850e0a242234285895e0a121a6c16306990a16142844d07760fb421f8455045a1024216804301ee131c089810100ee04bc1d08299079d10262598285850a0fac14283e385160f9402183c181f20a2405783e8876700fc2414361815e10da142c285075e10e421d8101045a0d841494393851610ea142c285076e0a141d9828b0756071402183ad074e03dc0fe8163069a0e24161c3a3024a0e2a142c3e3072610240fe82850896114c24384290802010c0b180f707820e7404782c308c90f060fe812303760d341c4428583fa0f041a0834b069211f422e8329081a103c02180f708220e7c04783b908ca0f340908284873f0a1c1cf44118712048c0dd440f850e10aa206c11307ee044c215811f09520e42204c43307c60fd41c9c07707261024214839d0086023c13380f688130f740808407007e03dc09781250732071418d8293050312dc1a080db08fa0a02203c07707220af402184f887330404212849707850af61cc84cd05790e4e21983dd00ee0404218841f072608b402184b701ee) (ReplayFast.packedGroup 6 0x2de0f5800c81470ac4006409d856a003204dc1c1001902462688426801b10ec143800d087500f609883be801b003404d83e6801b00341e3831f0879003604e83af020210fc00683d703060bec23c80910525003621f800d084202740a1803d06f60a2421b83af020210f409283d303e605ec051825705f60a7c23c82b704260fe405ac23b0525029601f827281470e541ab840c813f046c262409d81360f9c02d84c10841026e003843c81230ebc046c22d0101019609282a0800b00140324081889602041458424810b04ac27d40818092112c07c80af039101f626b81610942004203dc24102bd01e6024848280eb01b405380e480e700dc1bc406f817e0efa036c067074a04141b84067820604041b6406583ce01e2030c289072d01760738237016d016e01b84b280b304bc244405788160fc41b281b880a3049414f404f800200dc1b1404d8512000201bc28b000100c6143800080530a1c1c140198812000623d8001006200a400c8037022604c41ce804d04b6084a01bc1eb038206d200cc019073a11ec0988030803701740fb81cc8033111401b8031005200641e5804900c10066027843b023609dc0398089006210541f9800102ce10cc0fe801b033606ec0928459076e036c051814f05ee0be417e847d05c60bbc194801904120b9401682070356073c18980330602093406682490551013e018802902860adc02783cb025e0a8412c807c809f046c23d804d8876113c018804d00e60224219803107b604940a581970375013607380e3027900de0008031005207040f5804902b900ce09282a280530004214806f089e07e411e803104b600a2018c2810176114c0fa8073006210ec04a843303fa00cc17f847f01fe076c1db839d0152011c07c4033850202ec09b81bb01ba0f2c03680310876000421981fd0176114c0fa8073012a076c232832306a20a5c1268251089e08f4014403188a602ec0fa8001050201cc0198031076e03fc01b844f01ea112a01bc1c1009900c609b81bb08a602ec0fa800105020704039803101a20f2c1ce808900660edc07f80db029e0be41a88037089e01360d6816502e100de1288297039e06d2019c24101521242018c137037600be02481e4805302bc0af401d808a09ca00dc07301fe032c1db4001806600c40dd80290866007414a8143000210ec006819b073a00bc09883d28003007401480370302113c00d842903d6000425283ca8003007401b8181089e006c2148033006206ec09b840100e60454071814705f60ba4000839d008e11641db84b501f5000601b80310376045400080d8806f01cc00e8131073a022409783cb022600cc01881bb026e00a40a482f708fa00041db818900ce113a000c031037604dc03980890066052417b847d05f60ba416c801d00521004219836907e6005406d847300ea0164214804d03d6000417380370102113a01bc32b00f608e40d84033805201cc07f8033076e05f42144031803a11b4014c029098207e2014c073006e10ec04a801d03f206bc20083b7002a03fc2228433052a050c1338029037604dc0cd805b005e09bc1e54029876e00dc21d801d00e602542198267080207e40fe8057089e01440e384450466005407f8295009e01941e5802904c201f40fe844508020edc11980150896090c0b18307011a09a40cf828307fa0504018406581b6028c15d404f886604ec09c801d076e01cc04a81fd035e100400a836907e60a542258163060e02940468271064a069c027839d005e124a02bc073012a0edc07f8401003a0b6c1f782d500720cb41ed80fb05d612d201bc01d03f2100403983b7088a07ac03281bb026e021415881810226005407f805702620f2c1ce8089006d021603281bb026e11142008433089e075c2254065803a07e40f5844508020edc1198433024a0604151844f049a039c225822104da0cba02dc115006d015e097831c806f036c0a28198803b086421480bb02fa0a04229801d0376100403983b7002a02ec20a836907e610cc01b83cb00ae04b41ce4057879601cc08c8137002a03fc1b483f3011212b402c82f705f60134074847d05d20aac08480d70492030c04e809f053602d40b0844f043e097201bc119026e03fc06d818305ee0be417d80e908fa0bbc1a882d905d20ab41558203040201d402d810b021202f4048808505be0194026803700ad024602c804d057100761db801d0502041c05d8453012204740ee4091880201cc083801501fe02ec04d83cb012213d4044803901de052204dc40100e610cc00a80ff0176114c20a836907e6036c14282f705f20bec23e82ef06a20b6417482ad0556080403a805b00db03441ce405b81b603fc04484c900b6013415f809b052e077c03681790492033a04dc253049e05e203ac0b30135014e1478428803b0edc00e80bb01ba0f2c229805301a201d41ce40dd809213d2068c123015e0b4a03ac0db00e610cc07f8089029e0bdc18c84610802112c059816300e9007620080730852114c1db80bb082a0da4029801d03460e72065c033098210a2029c11d023e0f2c02981e481771114146845280eb01d40df40a5802a0b6418284c302ae05aa046c209059605b2020c04102b90206158833880eb0a9c10e4061825e0182039c0d1028601cc1c0842908a6010c07c8075007a07ac0de40758386))) (q (q (ReplayFast.packedGroup 6 0x6c0228471007d01161ea8117002e0454089804c807f040c277809301ce125200fc1f103f1006e046801b003e07e201ac0630355008e0038452803f11ec10f848301e2085a00dc08d08960234059821f044a111405784908023008c0518005007e015c00f80a30022034415080ff002e019419c8113000a00fc01a83e907b2040c09b846905ee03a423e810b0036017a00fc01101a2007c035801101460344002833900a1004600880a3008a001419c80b7007e015e145802680a3014401ac005051200fa008c045006a00440518021061d00d6002803f0146095401a828900a3013c1f44047844608b41d840458146011412a845a808b07540958057002100fe00083ea807b011c00b4015876e00541d2812b071500561618015075600fc1c580b7008a01bc01e8227010100f600a83ab007a041c01f838b019601441d3806f05ea01041b6405180de08d417a836d0086026407c404581460ce4090403f800a003c01e819b075900f600b81310715005614583b6801f050c036803f09060482002c455098e0014022800f015a0fb2007c085000b1154145845500b201141dd8385000a114411b8105007a0274149834705a20d2419482f302560184108842d00a2003c06f80170116076403e8405002a0bc40d2833302de074c13e8247016101f6030815b00fa04cc057817e80fb018401e812b0546098c03e403d88aa01141dd8385000a114411b806107da016c216803d00a1016622a804507760e140028451046e018402c80bf07da016c216803d807a005c044809e817f1154030812b093a1384099848e80cf00e402380d90112005a030c2dd089100f6098800e802f0e74030801700f20e42002c45505161154216828708aa001422b8051097d001622a84c705ba112422a8067008a0eec0828277000a00f41d0811b0185019e22a84c7017e11540518067097d02fe259842c80df01bc1da40bd800e111a04dc07301f5012e04d804a8157043c025405980b2012a028c051009502a606480dc812f049c0254091818a012a043c0c9018d020e06a804a80eb098402540738156012a037c4c1084e0a2c227406784b600d2031c0ef062901360c7804a803f0e1400f833a806702741c2801f06e100be0188383003e02441be808700cd00a6017804a803f00040148073016e01341be809706fe000400f824d04ae0994131804b0022038c0378375046a020414a800104da134c13c8137066e11e403a8292803f01cc05b804d06fa025c1bf800106be0dcc05f8033022604bc098836f00960dac09b80e301520d741ad845d01d60b44040814b01c2042c084826d044e020c03180c1017a09ec1aa8187003d025e051833880eb00040a18074812301341c2408782fa01ca033c3850286021c0488113025e04c4025806706d50246150809101ad021e1b68385000201cc0a1835f06e6073c0f9817b06d6091412b808f019a0a7c06b821306ea06141a0834908fa0ca404b820b010e0b9404081a104ea007a066c07303e60dac0898067019704bc02540a9855601cc054803501460dfc1368080815301cc03380a901020cac1bf823f058d019e000836d00ce030e06d808d096d02fe05b82a28163055407281588137030c076400f801e07cc03e406f813601ba025c04b016102ee05b809b02b900360fb81fd016e026c05180cd001902c61e1838d079602bc14483c8815b0eec22a8101096610b402183f701f2044c046828708ae01dc09783a1079e036c25b8099817602dc0de405d8202017203ec04900f9024612d82a280d7010c05d81b680a302b413284e2800b09dc02283bb000a01dc1c24045814e011402d838d08590116028804508ad014600383ec808b0a3c260842c806b02dc14e4027804e03d42154027804e0f9421480bf084e020411380cf02220f0c08e8379006a049402884f90542095c02280cb01620e4201ac429004e0f9408e8379020602fc21381110122020411383c307aa0454159806b072202fc088802707ca109c0408429044e0bd41e14027819e03d4215812b09f612740c5829f04ae123407f80bf01960444069815102a600d404c8327004d034e06780f5085604ac14f8429017e109c1268081044e04441e18135085a0c9c26980df075501ae03580d3073503fe0f4839a817f10b405f8429019e127c20740bf819e0f9407f842b017e0eac01b8214817f0f9408f83d5019e000405f81110786023424c411f823e014407f842a817f040c05f411f819e0f9412d8031085504761d980ce823313b41ea40cb81a2032c246411181ea067207fc03107c903d61438428819f0d8c21440bf87660de2037c0cf036900f61f68451017e127a002c455051610b408284510262011c01e806f014603ec04a84a308d6098412d8255079e112427280db0462001422f811507bd039618180e4806f02a401b83aa803f007c0dc40ef803e0b02072c01f0619015e04e8056804f00ac01340dd87ca0e441bc8309078502d608280b481b3041425340218196008202bc0cb0549008e04e812b09d6008a020c0b70081008e150818b00430344008401f883605dc0ba81730046008400f8193032a06441a780568083071402040d3816e034a04cc2050131035e10282b6801b083400640d183c60032067c1e1001903360d6800c819707b400640c383de003205dc1c30019) (ReplayFast.packedGroup 4 0xa8c03a80db061604ec00440258002050c13b80f301ae04d409b81cb07b1008602780490175007e0008293008e020200ac01b005e000408981250196004c00a808901b6103417b847d05120f64012801105c2117a00dc0010036007c010812500260054047840d05ee11f414483d9004b04dc19a842e80430fdc027401f8082013a00ec28907b1006e0278043019603da004c09508be044c00440178982013a001c28b0005003e080800e80070f940018004802704c400b40038062000c1d5842b00660462001c003003d00260808009014203ec01c84c3035200d2004c0250172004c01a4003885600cc1ea8125003a050c215803307aa009c000800301ae002400b811b024a006c08080a501510026092809701560084068809100d1000e01983d508560494013801104b6006c0008101015e007407d801700060024047829304360d2c13f845d081a020a019c033022a06ca019c0010286041c0138137085600cc06b8045020600fc04983ab05f611e4149801f04b600dc040822b00f603f2022c02f009e011401b82c8808b00bc000842b0066040400d807703660a6400b4033885601140278027076600ca022c42b009e00040818027092a04dc022835d08ba11a4277801701c6012a022c027092a0154040403f820610ac1ea8137004e)) (q (ReplayFast.packedGroup 3 0x1c4040401d8002032c14484590761003600c800d009e012400e401f823601fc0a3801101c601ba00ec001024a03ec14480a7076100360058009000204a4006801b88e20af2006c029009d002e0048019001a013c0248013026a006c1bb802f024a043426e804f01f601cc00584a1031a00ac043824b053e03f4000801d06960a2405a83b0803b0224000845d081a048200dc137003a000200ac0010086019c0174013809e004c01e80f6801b00ec00c4009802e00640008289085e0ec400f834108fa000400d802f06960b141a48329004202040238275012a009422182eb08ba0d9c00a804f001a11dc104802d039e) (q (ReplayFast.packedGroup 2 0xa002c38f000301e40058009051a0014000802307d5002e144800980120fa405e82870889002600280090002005c00740098032004c00580090032013c000800d003a04a400d80cb05260d2c22e82c50022005404d401187a2074408b801100ba0ffa00dc0010252006a00ec01d003e0bec23c80010526) (ReplayFast.packedGroup 1 0x2000c2148005000e0022002c003000a114a004c05b07d50016001800100a5000e0028001000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2373542 : (runProg 5 (evenMask 217) (s2373542,get4 s2373542 0) p2373542).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h66 h90 h91 h92 h123
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2373542 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2394,(R Z4111 u124 124),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z758,Z2906,Z758,Z758⟩,⟨Z1412,Z3620,Z1412,Z1412⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3957 u124 124),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R u7 Z315 7),Z2648,Z4133,(R u7 Z315 7)⟩,⟨Z864,(R (R Z3207 u122 122) u125 125),Z864,Z864⟩,⟨(R u90 Z1531 90),Z3758,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2022,(R Z3979 u127 127),Z2022,Z2022⟩⟩,⟨⟨(R u66 Z481 66),Z2689,(R Z4153 u115 115),(R u66 Z481 66)⟩,⟨Z1032,Z3328,Z1032,Z1032⟩,⟨(R u91 Z1591 91),Z3858,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2260,Z4007,Z2260,Z2260⟩⟩,⟨⟨Z605,Z2794,Z605,Z605⟩,⟨Z1196,Z3445,Z1196,Z1196⟩,⟨(R u66 Z1758 66),Z3918,(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨Z2356,Z4067,Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R (R Z2460 u44 44) u64 64),Z4115,(R u66 (R u65 Z70 65) 66)⟩,⟨Z770,(R u58 (R u57 Z2948 57) 58),Z770,Z770⟩,⟨(R (R Z1469 u25 25) u61 61),Z3658,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨(R u37 Z1912 37),Z3961,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u71 Z322 71),Z2654,(R Z4137 u124 124),(R u71 Z322 71)⟩,⟨(R u90 Z905 90),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1536,Z3762,Z1536,Z1536⟩,⟨Z2031,Z3989,Z2031,Z2031⟩⟩,⟨⟨(R u90 (R u66 Z486 66) 90),(R u37 Z2716 37),(R Z4157 u127 127),(R u90 (R u66 Z486 66) 90)⟩,⟨Z1076,Z3351,Z1076,Z1076⟩,⟨(R Z1629 u64 64),Z3863,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2276,Z4011,Z2276,Z2276⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z2806,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1212,Z3510,Z1212,Z1212⟩,⟨Z1831,(R Z3933 u124 124),Z1831,Z1831⟩,⟨Z2365,Z4073,Z2365,Z2365⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2541,(R Z4123 u115 115),(R u7 (R u1 Z100 1) 7)⟩,⟨Z775,(R u58 (R u57 Z2954 57) 58),Z775,Z775⟩,⟨(R (R Z1498 u89 89) u125 125),Z3689,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3971,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2662,(R (R Z4142 u107 107) u115 115),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z943 u27 27),Z3304,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u90 Z1545 90),Z3787,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2139 u41 41) u44 44),Z3993,(R (R Z2139 u41 41) u44 44),(R (R Z2139 u41 41) u44 44)⟩⟩,⟨⟨Z546,Z2768,(R Z4164 u127 127),Z546⟩,⟨Z1102,Z3385,Z1102,Z1102⟩,⟨(R Z1654 u92 92),Z3874,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2330,Z4053,Z2330,Z2330⟩⟩,⟨⟨Z675,Z2817,Z675,Z675⟩,⟨(R u90 Z1331 90),Z3589,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z1865,Z3945,Z1865,Z1865⟩,⟨Z2372,(R Z4087 u107 107),Z2372,Z2372⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2592 u113 113) u122 122),Z4129,Z261⟩,⟨Z806,Z3199,Z806,Z806⟩,⟨Z1504,Z3716,Z1504,Z1504⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3975 u115 115),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩,⟨⟨Z440,Z2666,(R Z4148 u115 115),Z440⟩,⟨Z996,Z3321,Z996,Z996⟩,⟨Z1562,Z3829,Z1562,Z1562⟩,⟨(R (R Z2167 u105 105) u122 122),Z3997,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨(R Z571 u44 44),Z2788,(R Z571 u44 44),(R Z571 u44 44)⟩,⟨Z1187,Z3434,Z1187,Z1187⟩,⟨(R Z1737 u2 2),Z3883,(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨Z2344,Z4059,Z2344,Z2344⟩⟩,⟨⟨Z703,(R Z2881 u64 64),Z703,Z703⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z3615,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3951,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2383,Z4107,Z2383,Z2383⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z2401,Z4112,(R u66 (R u65 Z66 65) 66)⟩,⟨Z761,Z2908,Z761,Z761⟩,⟨Z1413,Z3635,Z1413,Z1413⟩,⟨(R u37 Z1906 37),Z3958,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u7 Z316 7),Z2649,Z4134,(R u7 Z316 7)⟩,⟨Z877,(R (R Z3209 u122 122) u125 125),Z877,Z877⟩,⟨(R u90 Z1532 90),Z3759,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2025,Z3983,Z2025,Z2025⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z2697 u115 115) u124 124),Z4154,(R u90 Z482 90)⟩,⟨(R Z1046 u5 5),Z3333,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1606,Z3860,Z1606,Z1606⟩,⟨Z2262,Z4008,Z2262,Z2262⟩⟩,⟨⟨Z609,Z2796,Z609,Z609⟩,⟨Z1197,Z3452,Z1197,Z1197⟩,⟨Z1773,Z3921,Z1773,Z1773⟩,⟨Z2358,Z4069,Z2358,Z2358⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R (R Z2461 u44 44) u64 64),(R Z4116 u107 107),(R u66 (R u65 Z71 65) 66)⟩,⟨Z771,(R u58 (R u57 Z2949 57) 58),Z771,Z771⟩,⟨(R (R Z1470 u25 25) u61 61),Z3663,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨(R u101 Z1939 101),Z3964,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u71 Z330 71),Z2655,Z4138,(R u71 Z330 71)⟩,⟨(R u90 (R u66 Z907 66) 90),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u90 (R u66 Z907 66) 90),(R u90 (R u66 Z907 66) 90)⟩,⟨(R u90 Z1539 90),Z3763,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2034,Z3990,Z2034,Z2034⟩⟩,⟨⟨Z494,(R u101 Z2736 101),(R (R Z4159 u115 115) u124 124),Z494⟩,⟨Z1097,Z3373,Z1097,Z1097⟩,⟨(R Z1630 u64 64),Z3864,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u101 Z2311 101),(R Z4014 u124 124),(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩,⟨⟨Z652,Z2808,Z652,Z652⟩,⟨Z1224,Z3515,Z1224,Z1224⟩,⟨(R Z1842 u44 44),Z3939,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2367,(R Z4076 u124 124),Z2367,Z2367⟩⟩⟩,⟨⟨⟨Z158,(R (R Z2588 u113 113) u122 122),Z4125,Z158⟩,⟨Z776,(R (R (R Z3077 u44 44) u59 59) u64 64),Z776,Z776⟩,⟨Z1500,Z3690,Z1500,Z1500⟩,⟨(R u37 (R u7 Z1973 7) 37),(R Z3972 u107 107),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R u7 Z341 7),Z2663,(R (R Z4144 u107 107) u124 124),(R u7 Z341 7)⟩,⟨Z970,Z3305,Z970,Z970⟩,⟨Z1546,Z3791,Z1546,Z1546⟩,⟨Z2161,(R Z3994 u115 115),Z2161,Z2161⟩⟩,⟨⟨(R Z568 u44 44),Z2773,(R Z4165 u124 124),(R Z568 u44 44)⟩,⟨Z1109,Z3390,Z1109,Z1109⟩,⟨(R Z1655 u92 92),Z3875,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2333,Z4055,Z2333,Z2333⟩⟩,⟨⟨Z676,Z2821,Z676,Z676⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),Z3596,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨(R u37 Z1873 37),Z3946,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2374,(R Z4097 u124 124),Z2374,Z2374⟩⟩⟩,⟨⟨⟨Z267,(R Z2593 u122 122),(R Z4130 u127 127),Z267⟩,⟨(R u1 Z814 1),Z3204,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1514,Z3719,Z1514,Z1514⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3976,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩,⟨⟨Z453,Z2667,(R Z4150 u124 124),Z453⟩,⟨Z1023,Z3322,Z1023,Z1023⟩,⟨Z1563,Z3830,Z1563,Z1563⟩,⟨(R (R Z2168 u105 105) u122 122),(R Z3998 u127 127),(R (R Z2168 u105 105) u122 122),(R (R Z2168 u105 105) u122 122)⟩⟩,⟨⟨(R Z572 u44 44),Z2790,(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1193,Z3436,Z1193,Z1193⟩,⟨Z1752,Z3884,Z1752,Z1752⟩,⟨Z2345,(R Z4062 u124 124),Z2345,Z2345⟩⟩,⟨⟨Z704,(R Z2884 u64 64),Z704,Z704⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z3616,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u101 Z1889 101),Z3953,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2385,Z4108,Z2385,Z2385⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z2435,(R Z4113 u127 127),(R u66 (R u65 Z67 65) 66)⟩,⟨Z764,Z2909,Z764,Z764⟩,⟨Z1414,Z3654,Z1414,Z1414⟩,⟨(R u37 Z1907 37),(R Z3959 u127 127),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2651,(R Z4135 u115 115),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u90 Z901 90),(R Z3210 u122 122),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u90 Z1533 90),Z3760,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2028,Z3984,Z2028,Z2028⟩⟩,⟨⟨(R u90 (R u66 Z483 66) 90),Z2700,(R Z4155 u124 124),(R u90 (R u66 Z483 66) 90)⟩,⟨Z1058,Z3339,Z1058,Z1058⟩,⟨Z1627,Z3861,Z1627,Z1627⟩,⟨Z2264,(R Z4009 u107 107),Z2264,Z2264⟩⟩,⟨⟨(R Z621 u5 5),Z2797,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1199,Z3501,Z1199,Z1199⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R Z3923 u107 107),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u107 107) u115 115)⟩,⟨Z2361,Z4070,Z2361,Z2361⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2482,Z4119,(R u7 (R u1 Z89 1) 7)⟩,⟨Z772,(R u58 (R u57 Z2951 57) 58),Z772,Z772⟩,⟨(R (R Z1495 u89 89) u125 125),Z3665,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z1958,Z3968,Z1958,Z1958⟩⟩,⟨⟨(R u71 Z331 71),Z2656,(R Z4139 u127 127),(R u71 Z331 71)⟩,⟨(R u90 Z908 90),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u90 Z1543 90),Z3764,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2054,(R Z3991 u107 107),Z2054,Z2054⟩⟩,⟨⟨Z497,Z2753,(R (R Z4161 u115 115) u127 127),Z497⟩,⟨Z1098,Z3382,Z1098,Z1098⟩,⟨(R Z1631 u64 64),Z3866,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R (R Z2325 u105 105) u125 125),Z4015,(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨Z670,Z2811,Z670,Z670⟩,⟨Z1229,Z3524,Z1229,Z1229⟩,⟨(R Z1843 u44 44),Z3940,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2369,(R Z4078 u127 127),Z2369,Z2369⟩⟩⟩,⟨⟨⟨Z161,(R (R Z2589 u113 113) u122 122),(R Z4126 u124 124),Z161⟩,⟨Z777,Z3158,Z777,Z777⟩,⟨Z1502,Z3696,Z1502,Z1502⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3973,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨(R u71 Z368 71),Z2664,(R Z4145 u107 107),(R u71 Z368 71)⟩,⟨Z994,Z3306,Z994,Z994⟩,⟨Z1553,Z3826,Z1553,Z1553⟩,⟨(R (R Z2164 u105 105) u122 122),Z3995,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨(R Z569 u44 44),Z2781,(R (R Z4166 u124 124) u127 127),(R Z569 u44 44)⟩,⟨Z1128,Z3430,Z1128,Z1128⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3880,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2340,Z4056,Z2340,Z2340⟩⟩,⟨⟨Z678,Z2824,Z678,Z678⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z3613,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 Z1879 37),Z3948,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2375,Z4104,Z2375,Z2375⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z2615 u49 49) u59 59),(R Z4131 u127 127),(R (R Z270 u2 2) u5 5)⟩,⟨(R u1 Z817 1),(R (R Z3205 u122 122) u125 125),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1515,Z3722,Z1515,Z1515⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z3977 u124 124),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩,⟨⟨(R u90 Z478 90),Z2685,Z4151,(R u90 Z478 90)⟩,⟨Z1025,Z3325,Z1025,Z1025⟩,⟨Z1568,Z3832,Z1568,Z1568⟩,⟨(R Z2169 u122 122),Z4001,(R Z2169 u122 122),(R Z2169 u122 122)⟩⟩,⟨⟨Z599,Z2792,Z599,Z599⟩,⟨Z1194,Z3439,Z1194,Z1194⟩,⟨(R u66 Z1753 66),Z3886,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨Z2348,Z4063,Z2348,Z2348⟩⟩,⟨⟨(R u7 Z719 7),(R Z2885 u64 64),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),Z3618,(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u101 Z1895 101),Z3954,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2388,(R Z4109 u115 115),Z2388,Z2388⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z2458 u44 44) u64 64),Z4114,(R u66 (R u65 Z69 65) 66)⟩,⟨Z768,(R u58 (R u57 Z2947 57) 58),Z768,Z768⟩,⟨Z1447,Z3656,Z1447,Z1447⟩,⟨(R u37 Z1908 37),Z3960,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u71 Z320 71),Z2652,Z4136,(R u71 Z320 71)⟩,⟨(R u90 (R u66 Z904 66) 90),Z3231,(R u90 (R u66 Z904 66) 90),(R u90 (R u66 Z904 66) 90)⟩,⟨Z1535,Z3761,Z1535,Z1535⟩,⟨Z2029,Z3987,Z2029,Z2029⟩⟩,⟨⟨(R u90 Z485 90),(R u37 Z2703 37),Z4156,(R u90 Z485 90)⟩,⟨(R (R Z1072 u69 69) u81 81),Z3341,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨(R Z1628 u64 64),Z3862,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2274 u107 107) u124 124),Z4010,(R (R Z2274 u107 107) u124 124),(R (R Z2274 u107 107) u124 124)⟩⟩,⟨⟨Z635,Z2802,Z635,Z635⟩,⟨Z1200,Z3505,Z1200,Z1200⟩,⟨Z1818,Z3927,Z1818,Z1818⟩,⟨Z2362,Z4072,Z2362,Z2362⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2483,Z4121,(R u7 (R u1 Z99 1) 7)⟩,⟨Z774,(R u58 (R u57 Z2952 57) 58),Z774,Z774⟩,⟨(R (R Z1496 u89 89) u125 125),Z3670,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3970,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R u71 Z332 71),Z2657,(R Z4141 u107 107),(R u71 Z332 71)⟩,⟨(R u90 (R u66 Z910 66) 90),(R (R Z3236 u59 59) u64 64),(R u90 (R u66 Z910 66) 90),(R u90 (R u66 Z910 66) 90)⟩,⟨(R u90 Z1544 90),Z3784,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2117,Z3992,Z2117,Z2117⟩⟩,⟨⟨(R Z519 u27 27),Z2762,(R Z4162 u124 124),(R Z519 u27 27)⟩,⟨Z1100,Z3384,Z1100,Z1100⟩,⟨(R Z1632 u64 64),Z3868,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2329,(R Z4016 u127 127),Z2329,Z2329⟩⟩,⟨⟨Z673,Z2815,Z673,Z673⟩,⟨Z1231,Z3528,Z1231,Z1231⟩,⟨(R Z1844 u44 44),Z3944,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2371,Z4085,Z2371,Z2371⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z2591 u113 113) u122 122),(R Z4127 u124 124),(R Z164 u2 2)⟩,⟨Z778,(R (R Z3182 u61 61) u64 64),Z778,Z778⟩,⟨Z1503,Z3708,Z1503,Z1503⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3974,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩,⟨⟨(R u1 Z392 1),Z2665,Z4147,(R u1 Z392 1)⟩,⟨Z995,(R (R Z3315 u124 124) u127 127),Z995,Z995⟩,⟨Z1557,Z3828,Z1557,Z1557⟩,⟨(R (R Z2166 u105 105) u122 122),(R Z3996 u124 124),(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨(R Z570 u44 44),Z2784,(R Z4167 u127 127),(R Z570 u44 44)⟩,⟨(R u7 Z1145 7),Z3433,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1712,Z3881,Z1712,Z1712⟩,⟨Z2342,Z4058,Z2342,Z2342⟩⟩,⟨⟨Z685,Z2859,Z685,Z685⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z3614,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u37 Z1880 37),Z3950,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2382,Z4105,Z2382,Z2382⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z2647,(R Z4132 u107 107),(R u7 Z306 7)⟩,⟨(R u1 Z823 1),(R (R Z3206 u122 122) u125 125),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1516,Z3756,Z1516,Z1516⟩,⟨Z2011,Z3978,Z2011,Z2011⟩⟩,⟨⟨(R u90 (R u66 Z480 66) 90),Z2686,(R Z4152 u127 127),(R u90 (R u66 Z480 66) 90)⟩,⟨Z1028,Z3327,Z1028,Z1028⟩,⟨Z1569,Z3854,Z1569,Z1569⟩,⟨(R (R (R Z2191 u41 41) u44 44) u59 59),Z4005,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59)⟩⟩,⟨⟨Z602,Z2793,Z602,Z602⟩,⟨Z1195,Z3443,Z1195,Z1195⟩,⟨(R u66 Z1754 66),Z3895,(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨Z2349,(R Z4064 u127 127),Z2349,Z2349⟩⟩,⟨⟨(R u71 Z745 71),Z2903,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1411,Z3619,Z1411,Z1411⟩,⟨(R u101 Z1896 101),Z3956,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2392,Z4110,Z2392,Z2392⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2373542 ok2373542)
