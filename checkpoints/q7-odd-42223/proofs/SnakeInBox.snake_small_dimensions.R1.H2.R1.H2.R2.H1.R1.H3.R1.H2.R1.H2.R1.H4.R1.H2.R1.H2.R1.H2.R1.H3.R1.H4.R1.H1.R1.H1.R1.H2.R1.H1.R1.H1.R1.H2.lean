import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2313457 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (lf 1053937981860438178) (lf 121510330671253) (lf 111225344864161882050265136)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 123709890928797) (lf 1711436586065690716)) (node (node (lf 48930482233365) (lf 125356808634426) (lf 48930482233365) (lf 48930482233365)) (lf 175926223028256) (lf 1603338648727339076) (lf 3293455)) (node (node (lf 18143888220177) (lf 138554572243056) (lf 18143888220177) (lf 18143888220177)) (lf 7315496973) (lf 9224444023324234498218) (lf 3408201))) (node (node (node (lf 1089541) (lf 1105944) (lf 1089541) (lf 1089541)) (lf 130304812884133) (lf 6510288981) (lf 974947)) (node (node (lf 11879456909) (lf 426024) (lf 11879456909) (lf 11879456909)) (lf 1466519) (lf 15101321435) (lf 69826975096895)) (node (node (lf 102814874558611) (lf 1695811) (lf 102814874558611) (lf 102814874558611)) (lf 6778560517) (lf 61029808365607) (lf 3244315)) (node (lf 123156108116112) (lf 1712335) (lf 68726792233005) (lf 3391829))) (node (node (node (lf 73735) (lf 14227767303) (lf 73735) (lf 73735)) (lf 7449600047) (lf 14832853203) (lf 137454121795762)) (node (node (lf 10403094675) (lf 11543248940) (lf 10403094675) (lf 10403094675)) (lf 7010609527555859234970) (lf 53332555735073) (lf 141304359002353)) (node (node (lf 103914386137229) (lf 14227767375) (lf 103914386137229) (lf 103914386137229)) (lf 5973352517) (lf 1071983720075411622) (lf 3522857)) (node (lf 125355869642914) (lf 132506252353681) (lf 139104127590573) (lf 3440993))) (node (node (node (lf 9887797112474236461060) (lf 11543085080) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605737) (lf 68725987057741) (lf 8255266875)) (node (node (lf 29139004465157) (lf 647220) (lf 29139004465157) (lf 29139004465157)) (lf 69823350956079) (lf 6913040483) (lf 3318163)) (node (node (lf 6375596055) (lf 126458065109076) (lf 6375596055) (lf 6375596055)) (lf 1925325) (lf 131957033582820) (lf 3359035)) (node (lf 1333122667527872520) (lf 46734814781461) (lf 140203907735783) (lf 3309933)))) (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (lf 1351139265060642858) (lf 990909030104334484) (lf 132507192107241)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 1532083) (lf 139103053717709) (lf 141304224768189)) (node (node (lf 10330573015638421454868) (lf 139650460008506) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 581699) (lf 128108474425541) (lf 3227925)) (node (lf 53330676293661) (lf 15906513101) (lf 62129722712109) (lf 3539273))) (node (node (node (lf 1409392645) (lf 1105960) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488486540) (lf 15101272277) (lf 1007699)) (node (node (lf 14027071633) (lf 1597480) (lf 14027071633) (lf 14027071633)) (lf 104465551376534) (lf 140202833862815) (lf 14093884496544902398014)) (node (node (lf 981886983952621714) (lf 15033172035) (lf 981886983952621714) (lf 981886983952621714)) (lf 117111747289221) (lf 108203214782563847118798886) (lf 3440925)) (node (lf 11208532131) (lf 1712209) (lf 139104396091627) (lf 3539285))) (node (node (node (lf 1237127) (lf 15301640199) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 16846151899) (lf 2105577)) (node (node (lf 14161240211) (lf 13892943916) (lf 14161240211) (lf 14161240211)) (lf 9224218816401005428890) (lf 12986944728738600452128) (lf 141304358904033)) (node (node (lf 8117414157133615939732) (lf 15301640271) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12101532535098593296452) (lf 57731273498665) (lf 3391789)) (node (lf 56628003282983) (lf 6107603027) (lf 9298226494919463764140) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 548888) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446957) (lf 68725718556701) (lf 16980599003)) (node (node (lf 117108525670547) (lf 15301640244) (lf 117108525670547) (lf 117108525670547)) (lf 11732696719070832476190) (lf 106993846205060452603936802) (lf 3449251)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 1925315) (lf 7315742763) (lf 3309887)) (node (lf 58827831877675) (lf 12544200349672429731860) (lf 140203773452463) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 103915460059301) (lf 14967054487) (lf 132507057856721)) (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 12550824083) (lf 8265136760400524181660) (lf 139104127525053)) (node (node (lf 1269787) (lf 1695808) (lf 1269787) (lf 1269787)) (lf 1630403) (lf 130307766132933) (lf 3293463)) (node (lf 53330676293649) (lf 15906611405) (lf 62129722662989) (lf 3260747))) (node (node (node (lf 11074084997) (lf 1105972) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 1794139) (lf 679987)) (node (node (lf 1543675923) (lf 15033172008) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957843482) (lf 1843297) (lf 140204578824415)) (node (node (lf 10478164982626875818004) (lf 15435874371) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 954875284410613892) (lf 131407277777095) (lf 3211559)) (node (lf 11476983971) (lf 7584096337) (lf 139104127639725) (lf 3342685))) (node (node (node (lf 13745036271621) (lf 16107044871) (lf 13745036271621) (lf 13745036271621)) (lf 16040452263) (lf 53332555817045) (lf 2056315)) (node (node (lf 46730922074131) (lf 126455380754476) (lf 46730922074131) (lf 46730922074131)) (lf 139100906021021) (lf 141302345490653) (lf 17248952545)) (node (node (lf 1302559) (lf 16107044943) (lf 1302559) (lf 1302559)) (lf 12101532535098593296392) (lf 7584161893) (lf 3178801)) (node (lf 15503581351) (lf 14698586323) (lf 69826572574823) (lf 3424613))) (node (node (node (lf 112711552966797) (lf 14227767320) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446929) (lf 123709890978005) (lf 17114816699)) (node (node (lf 116558232961156) (lf 17046683700) (lf 116558232961156) (lf 116558232961156)) (lf 140200551866543) (lf 15772475619) (lf 3178765)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 5436448837) (lf 15906726115) (lf 3440961)) (node (lf 96218878664867) (lf 119311307530437) (lf 9372026984762097385646) (lf 3482023)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 103915728511141) (lf 118761350283414) (lf 9445818464107209818288)) (node (node (lf 5436088337) (lf 131951865233436) (lf 5436088337) (lf 5436088337)) (lf 169328347856916) (lf 53332690034719) (lf 1139548160517701820)) (node (node (lf 10404224882845128286226) (lf 15435874368) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 5704884293) (lf 1044961022799544484) (lf 3473689)) (node (lf 123705863938193) (lf 663631) (lf 62129722466349) (lf 3490125))) (node (node (node (lf 11074183301) (lf 1105984) (lf 11074183301) (lf 11074183301)) (lf 4228243499) (lf 6376087579) (lf 2056371)) (node (node (lf 3422773267) (lf 16912449576) (lf 3422773267) (lf 3422773267)) (lf 138001394393259) (lf 53332690018385) (lf 1153061709118423230)) (node (node (lf 121506572230805) (lf 16912449603) (lf 121506572230805) (lf 121506572230805)) (lf 12027736546106338197510) (lf 1071984270166999238) (lf 3408169)) (node (lf 8338730055520019054755) (lf 101553901350691461298487312) (lf 139104396091597) (lf 3318163))) (node (node (node (lf 1677860873) (lf 17046683655) (lf 1677860873) (lf 1677860873)) (lf 62125695688749) (lf 68725718605853) (lf 8389615675)) (node (node (lf 46731190542357) (lf 12482723892) (lf 46731190542357) (lf 46731190542357)) (lf 1564735) (lf 9445746397716005126304) (lf 3227907)) (node (node (lf 2080595991) (lf 17046683727) (lf 2080595991) (lf 2080595991)) (lf 12175328519692063703106) (lf 132506789404901) (lf 3424565)) (node (lf 1333091880732508168) (lf 14698569875) (lf 69826438291503) (lf 3359079))) (node (node (node (lf 1302673) (lf 16107044888) (lf 1302673) (lf 1302673)) (lf 132503030833297) (lf 121510733455517) (lf 2072701)) (node (node (lf 1252017190627065862) (lf 12482895930) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 1144019321196232862) (lf 1876069) (lf 3162383)) (node (node (lf 35736342749213) (lf 139653278580836) (lf 35736342749213) (lf 35736342749213)) (lf 7315497029) (lf 16846282987) (lf 3547567)) (node (lf 129205167038635) (lf 117112149942421) (lf 62129856946225) (lf 3539315))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (lf 1053944579064422562) (lf 990910679573217476) (lf 13577312605488510795824)) (node (node (lf 1695903) (lf 10469408796) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 139103322218701) (lf 208915598770268)) (node (node (lf 48929945329673) (lf 126456320278586) (lf 48929945329673) (lf 48929945329673)) (lf 1441187619047604256) (lf 1603340847750594628) (lf 3326223)) (node (node (lf 35736342732825) (lf 139654083887216) (lf 35736342732825) (lf 35736342732825)) (lf 100344827939109294114897932) (lf 1941613) (lf 3424585))) (node (node (node (lf 872488965) (lf 10469212167) (lf 872488965) (lf 872488965)) (lf 6936768500368374268044) (lf 53332287332377) (lf 974931)) (node (node (lf 10805715081) (lf 12482723880) (lf 10805715081) (lf 10805715081)) (lf 1564839) (lf 140202833862875) (lf 69826438225983)) (node (node (lf 120407060603027) (lf 1695939) (lf 120407060603027) (lf 120407060603027)) (lf 55531042086981) (lf 61029808136231) (lf 3277083)) (node (lf 1335331) (lf 1695943) (lf 110016382146554406048989228) (lf 3424597))) (node (node (node (lf 188423) (lf 14228185172) (lf 188423) (lf 188423)) (lf 11879702699) (lf 16846135515) (lf 8523800679)) (node (node (lf 12013707411) (lf 11543273516) (lf 12013707411) (lf 12013707411)) (lf 9224227824150620029098) (lf 12986944728738600517712) (lf 141304359002337)) (node (node (lf 121508719730837) (lf 14228774996) (lf 121508719730837) (lf 121508719730837)) (lf 5436383241) (lf 1908841) (lf 3195179)) (node (lf 125355399856260) (lf 1008921229322190992) (lf 130307497500845) (lf 3473761))) (node (node (node (lf 9887797121270329483268) (lf 426008) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 26941055115281) (lf 53332555702301) (lf 8255135803)) (node (node (lf 46732801187861) (lf 1695796) (lf 46732801187861) (lf 46732801187861)) (lf 69823350956063) (lf 7181475939) (lf 3326211)) (node (node (lf 6375858207) (lf 131955623329876) (lf 6375858207) (lf 6375858207)) (lf 1794255) (lf 1925227) (lf 3522875)) (node (lf 1400875) (lf 51133264076821) (lf 140203907735727) (lf 3342701)))) (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351139264859291660) (lf 990910679573102740) (lf 141303419363565)) (node (node (lf 1140957193) (lf 13087506460) (lf 1140957193) (lf 1140957193)) (lf 1466531) (lf 121510330736797) (lf 139105067180221)) (node (node (lf 10330573011789929414664) (lf 548928) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 680003) (lf 130307497681093) (lf 3211543)) (node (lf 35736342700049) (lf 14832738501) (lf 68726792478821) (lf 3162443))) (node (node (node (lf 4630618117) (lf 11543085063) (lf 4630618117) (lf 4630618117)) (lf 8707709974640019669132) (lf 1777877) (lf 1007667)) (node (node (lf 14027202705) (lf 647208) (lf 14027202705) (lf 14027202705)) (lf 1531963) (lf 17114587355) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 15033983072) (lf 1286173) (lf 1286173)) (lf 125907840311429) (lf 108203214755541699262988326) (lf 3490077)) (node (lf 11476967587) (lf 6510223437) (lf 132507057873069) (lf 3359067))) (node (node (node (lf 1368199) (lf 15301927012) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 14967070875) (lf 2105561)) (node (node (lf 7748434236364146507923) (lf 116559775957036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9224227823600260169882) (lf 12986944728738332016672) (lf 17249050865)) (node (node (lf 8117414157133615939724) (lf 15302516836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12101460473105837752328) (lf 7584161895) (lf 3440941)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 1957999) (lf 3228003))) (node (node (node (lf 112710479126669) (lf 1597464) (lf 112710479126669) (lf 112710479126669)) (lf 35737416572945) (lf 68725718491165) (lf 16980598971)) (node (node (lf 117108525670533) (lf 15435874356) (lf 117108525670533) (lf 117108525670533)) (lf 12819325103) (lf 15504023779) (lf 3482023)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 1925339) (lf 7449960491) (lf 3350935)) (node (lf 10994520702001000833058) (lf 12544182333624451366932) (lf 9372026984762366017742) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 95119232770189) (lf 14967005383) (lf 9445818464107210014928)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 169328347856916) (lf 9298167940976811278492) (lf 1153060609606910172)) (node (node (lf 32437673631771) (lf 14227767360) (lf 32437673631771) (lf 32437673631771)) (lf 1728707) (lf 128108474179749) (lf 3375385)) (node (lf 87046200935750735069642768) (lf 14832738445) (lf 62129722662957) (lf 3293515))) (node (node (node (lf 10000375941) (lf 12482723847) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 6376104027) (lf 13651140118577370775602)) (node (node (lf 3422724115) (lf 15301640232) (lf 3422724115) (lf 3422724115)) (lf 11585104749883086422042) (lf 53332690051161) (lf 140203773386943)) (node (node (lf 10478164980977407000588) (lf 15436636262) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1026932878448541828) (lf 128108608413863) (lf 3227943)) (node (lf 12013854883) (lf 6510223377) (lf 139104396091621) (lf 3211615))) (node (node (node (lf 22541666164741) (lf 16107233392) (lf 22541666164741) (lf 22541666164741)) (lf 16040583343) (lf 68725987057755) (lf 8523849851)) (node (node (lf 29139004465171) (lf 131952938975276) (lf 29139004465171) (lf 29139004465171)) (lf 139100905906333) (lf 9445746397716005191888) (lf 1157564759124345056)) (node (node (lf 2214846491) (lf 16107823216) (lf 2214846491) (lf 2214846491)) (lf 12101532535098593280008) (lf 62129454227497) (lf 3309873)) (node (lf 1035923583015338118) (lf 14295916691) (lf 62129856897071) (lf 3457381))) (node (node (node (lf 253969) (lf 15033171992) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 139103322218715) (lf 16846250171)) (node (node (lf 116558702747780) (lf 12482773050) (lf 116558702747780) (lf 116558702747780)) (lf 140200551866527) (lf 15504007331) (lf 3195149)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 6241787981) (lf 16846266603) (lf 3473729)) (node (lf 102816082665643) (lf 119311307530389) (lf 9372022478413690945710) (lf 3506545)))) (node (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (lf 97318390243469) (lf 122060287819926) (lf 9445818464106941382832)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 169328347856916) (lf 69825498701855) (lf 1153060608667254972)) (node (node (lf 10404368998033204142098) (lf 16107044928) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6778626117) (lf 1062975421309026468) (lf 3490073)) (node (lf 88521290514576) (lf 647239) (lf 68726792429645) (lf 3178833))) (node (node (node (lf 13221666949) (lf 1597575) (lf 13221666949) (lf 13221666949)) (lf 7449468971) (lf 6107586587) (lf 1859795)) (node (node (lf 5570256915) (lf 17046683688) (lf 5570256915) (lf 5570256915)) (lf 105015911211163) (lf 53332690018337) (lf 1153061708313116862)) (node (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (lf 1035941177349128326) (lf 1071984270166999206) (lf 3424553)) (node (lf 125905692565667) (lf 132506252353741) (lf 139104396091565) (lf 3342687))) (node (node (node (lf 2751602697) (lf 17046757502) (lf 2751602697) (lf 2751602697)) (lf 35737416622121) (lf 53332555767885) (lf 8523833451)) (node (node (lf 29138736029701) (lf 524340) (lf 29138736029701) (lf 29138736029701)) (lf 35738356244527) (lf 9445746397715736690848) (lf 3252619)) (node (node (lf 4228112411) (lf 17047347326) (lf 4228112411) (lf 4228112411)) (lf 1695949) (lf 15638257893) (lf 3473717)) (node (lf 1333122667527872550) (lf 1744981) (lf 110620845065368920025317422) (lf 3408231))) (node (node (node (lf 1433745) (lf 16912449560) (lf 1433745) (lf 1433745)) (lf 97318457409680) (lf 139103053766813) (lf 1711436586065690716)) (node (node (lf 1237139) (lf 13893058618) (lf 1237139) (lf 1237139)) (lf 35738356162593) (lf 59930162520133) (lf 3211535)) (node (node (lf 35736342749209) (lf 131956831289446) (lf 35736342749209) (lf 35736342749209)) (lf 5167947789) (lf 16040943787) (lf 3227975)) (node (lf 102816082649251) (lf 121510599237829) (lf 62129722499121) (lf 3228023))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (lf 1417261) (lf 990910679573217428) (lf 13577312605488242360368)) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 123709890863261) (lf 141304224768237)) (node (node (lf 48930482233353) (lf 131953878499386) (lf 48930482233353) (lf 48930482233353)) (lf 175926222913568) (lf 1603340847951945796) (lf 3457297)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 14027432133) (lf 62129722712165) (lf 3457353))) (node (node (node (lf 1409359877) (lf 10470088732) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488486564) (lf 5973385241) (lf 974899)) (node (node (lf 14026940553) (lf 524328) (lf 14026940553) (lf 14026940553)) (lf 1564823) (lf 17114603743) (lf 14093884496544902529118)) (node (node (lf 120409073885339) (lf 14227767363) (lf 120409073885339) (lf 120409073885339)) (lf 55531042021381) (lf 65427854647335) (lf 3326235)) (node (lf 2886000675) (lf 1827023) (lf 110016824881924623630434348) (lf 3473749))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (lf 12819243183) (lf 14832853147) (lf 205617131085926)) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (lf 9224227824150620029082) (lf 106389051217826615441096736) (lf 17249067249)) (node (node (lf 6936696433977169445004) (lf 15033172047) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5973254153) (lf 62129454243941) (lf 3244331)) (node (lf 125355869642884) (lf 1080978823360118928) (lf 139104127393965) (lf 3490145))) (node (node (node (lf 9887797121271134789636) (lf 12482723864) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 62125695672361) (lf 68725987057693) (lf 17114833147)) (node (node (lf 46732801122309) (lf 14227767348) (lf 46732801122309) (lf 46732801122309)) (lf 69823216705583) (lf 6778806307) (lf 3350935)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 1925327) (lf 7449976939) (lf 3244351)) (node (lf 32438747504683) (lf 51132995510293) (lf 140203773485287) (lf 3211631)))) (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 1351139265060642828) (lf 14967054547) (lf 132507192107217)) (node (node (lf 2214731789) (lf 10469629980) (lf 2214731789) (lf 2214731789)) (lf 1466515) (lf 139103053717661) (lf 139105067049149)) (node (node (lf 10330573015638421454856) (lf 1597504) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 811075) (lf 130307497681061) (lf 3227927)) (node (lf 53328528744465) (lf 15906480325) (lf 68726792478765) (lf 3195211))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 4630683653) (lf 4630683653)) (lf 8707709976289488437388) (lf 1843417) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 1695784) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11585104751532957909034) (lf 17114587295) (lf 14093884494345342271550)) (node (node (lf 51129237069845) (lf 15301640259) (lf 51129237069845) (lf 51129237069845)) (lf 125908377182341) (lf 108203214782563847118569510) (lf 3522845)) (node (lf 12013838499) (lf 7583965261) (lf 139104127639781) (lf 3244381))) (node (node (node (lf 1630343) (lf 15435874311) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 9224371956933029675162) (lf 1908953)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (lf 103916399599773) (lf 12986944727638820388896) (lf 17249050849)) (node (node (lf 8117414155484147122316) (lf 15435874383) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12101532530699875680264) (lf 62129454243881) (lf 3457325)) (node (lf 11745419427) (lf 12470404363979179180050) (lf 62129856929895) (lf 3375461))) (node (node (node (lf 112711552868493) (lf 647192) (lf 112711552868493) (lf 112711552868493)) (lf 62126769446953) (lf 105180088500219139439820828) (lf 17114816747)) (node (node (lf 85771907383428) (lf 16107044916) (lf 85771907383428) (lf 85771907383428)) (lf 12819325087) (lf 15772459235) (lf 3514795)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 1053962173398220994) (lf 109412288176133265261609002) (lf 3375425)) (node (lf 10994736874783114616866) (lf 12544200348022960848916) (lf 8855513644349823500462) (lf 3441009)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 130303739125925) (lf 122060287918278) (lf 9445818464107210014896)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 20669964338) (lf 1826911) (lf 1153060609606910140)) (node (node (lf 50031738724379) (lf 15033172032) (lf 50031738724379) (lf 50031738724379)) (lf 1859779) (lf 1062977070778040516) (lf 3408153)) (node (lf 87046201075363972919820304) (lf 8707854109071898083468) (lf 68727060930637) (lf 3342667))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 6241869907) (lf 2056419)) (node (node (lf 1812127763) (lf 15435874344) (lf 1812127763) (lf 1812127763)) (lf 105016045559979) (lf 53332690051153) (lf 1153061709118554334)) (node (node (lf 10478164982626875768844) (lf 16107044931) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1026937276495052932) (lf 127008828350631) (lf 3309863)) (node (lf 12013887651) (lf 7583965201) (lf 132507057823949) (lf 3244383))) (node (node (node (lf 1677795333) (lf 16912449543) (lf 1677795333) (lf 1677795333)) (lf 8781505959783715651750) (lf 68725718605909) (lf 8389615723)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (lf 103916332482716) (lf 8302034753247350751392) (lf 3187075)) (node (node (lf 2214846487) (lf 16912449615) (lf 2214846487) (lf 2214846487)) (lf 630851) (lf 7047258153) (lf 3375413)) (node (lf 26940786663433) (lf 1794259) (lf 69826572574767) (lf 3506533))) (node (node (node (lf 385055) (lf 15301640216) (lf 385055) (lf 385055)) (lf 91882494649641645491191824) (lf 123709890977949) (lf 16846119099)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 17114325167) (lf 15772442787) (lf 3244301)) (node (node (lf 1318945) (lf 131956697071716) (lf 1318945) (lf 1318945)) (lf 7315529805) (lf 15906726059) (lf 3506497)) (node (lf 102815948431523) (lf 121510330785989) (lf 1974385) (lf 3539313)))) (node (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (lf 130304007577765) (lf 122059885166742) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 20669964308) (lf 12913153249393756454942) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 16912449600) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 6778691653) (lf 1062977070777794724) (lf 3522841)) (node (lf 123156108132508) (lf 778319) (lf 68726792429613) (lf 3211601))) (node (node (node (lf 13221798021) (lf 1695751) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 104576584825608357357961242) (lf 1859763)) (node (node (lf 82814444134824463330082835) (lf 11543150636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 138001528610971) (lf 53332689952801) (lf 1148555359906676926)) (node (node (lf 121506840682637) (lf 17046683715) (lf 121506840682637) (lf 121506840682637)) (lf 5973352519) (lf 1044962122311188646) (lf 3457321)) (node (lf 125905692565637) (lf 123709085556881) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 2751668233) (lf 10469212184) (lf 2751668233) (lf 2751668233)) (lf 62125695688745) (lf 68725987057749) (lf 8523833435)) (node (node (lf 46730922074117) (lf 548916) (lf 46730922074117) (lf 46730922074117)) (lf 35738356244511) (lf 9445746396616225063072) (lf 3285391)) (node (node (lf 6375596059) (lf 123159530176596) (lf 6375596059) (lf 6375596059)) (lf 1679555) (lf 16175145191) (lf 3506485)) (node (lf 1333122667058085896) (lf 48933972369477) (lf 132507192090855) (lf 3359083))) (node (node (node (lf 1695889) (lf 17046683672) (lf 1695889) (lf 1695889)) (lf 131953275027600) (lf 123709890928845) (lf 208915598884972)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3244303)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 7315628109) (lf 15772442795) (lf 3342663)) (node (lf 129205167022243) (lf 121510599237781) (lf 13577312605488510992464) (lf 3252619))))) (node (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (lf 1351106279510458380) (lf 972894631594852500) (lf 13577312604388730732592)) (node (node (lf 927837191354318982) (lf 10469507100) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 139103322218653) (lf 141304224768221)) (node (node (lf 10330320810210796666888) (lf 138550948364346) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 565315) (lf 130307766132963) (lf 3490067)) (node (lf 35736342732817) (lf 14832771277) (lf 68727060930667) (lf 3490121))) (node (node (node (lf 4630585349) (lf 327687) (lf 4630585349) (lf 4630585349)) (lf 8707655931444491223180) (lf 6510288921) (lf 1007715)) (node (node (lf 11879587985) (lf 548904) (lf 11879587985) (lf 11879587985)) (lf 1368215) (lf 15101321375) (lf 14093884496544902529086)) (node (node (lf 981871590655615122) (lf 14228676692) (lf 981871590655615122) (lf 981871590655615122)) (lf 125908377247941) (lf 108203214782563847118798918) (lf 3391773)) (node (lf 6644129827) (lf 1958095) (lf 132507057873125) (lf 3490133))) (node (node (node (lf 581639) (lf 15033491552) (lf 581639) (lf 581639)) (lf 16040468655) (lf 14967070931) (lf 17248887001)) (node (node (lf 10403111059) (lf 11543371820) (lf 10403111059) (lf 10403111059)) (lf 9224227824150619963546) (lf 12986944728738600517664) (lf 17249067233)) (node (node (lf 8117288054694580748428) (lf 15034081376) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 5973352457) (lf 7047274597) (lf 3309867)) (node (lf 1368103) (lf 1728595) (lf 8855504637150434525356) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 524312) (lf 95117487743109) (lf 95117487743109)) (lf 35737416605713) (lf 68725718556749) (lf 16980599019)) (node (node (lf 83418980840616371454885892) (lf 15033172020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 69823216705567) (lf 7181492323) (lf 3416479)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 1794243) (lf 7315742819) (lf 3277119)) (node (lf 32438613270563) (lf 12544200349672429731908) (lf 140203773485231) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 97318390292645) (lf 14967054535) (lf 132507192074449)) (node (node (lf 3288473613) (lf 13892812828) (lf 3288473613) (lf 3288473613)) (lf 12550824099) (lf 139103053652125) (lf 141304224653533)) (node (node (lf 10330573015638421438472) (lf 647232) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1614019) (lf 125909316706469) (lf 3277079)) (node (lf 53330676293657) (lf 13758931085) (lf 68727060930661) (lf 3244363))) (node (node (node (lf 10000343173) (lf 425991) (lf 10000343173) (lf 10000343173)) (lf 1433647) (lf 15101272277) (lf 811059)) (node (node (lf 1204243) (lf 14227767336) (lf 1204243) (lf 1204243)) (lf 11585104751532957909018) (lf 9371954918371161129118) (lf 141304358887615)) (node (node (lf 18143888187405) (lf 15302418532) (lf 18143888187405) (lf 18143888187405)) (lf 1026937276964839618) (lf 128108608643271) (lf 3178785)) (node (lf 15235063971) (lf 62128917192781) (lf 130307900350637) (lf 3277149))) (node (node (node (lf 1122313) (lf 15436144742) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 1810525) (lf 17181769944)) (node (node (lf 29138736029715) (lf 125355869110316) (lf 29138736029715) (lf 29138736029715)) (lf 139100906021037) (lf 123710025212113) (lf 141304224686305)) (node (node (lf 8117414157133615890572) (lf 15436734566) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12101532535097922191368) (lf 7047274537) (lf 3522861)) (node (lf 15503515811) (lf 1745107) (lf 69826572574827) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 1695768) (lf 95118293049477) (lf 95118293049477)) (lf 62125695639569) (lf 105181121531399715726917660) (lf 17114816731)) (node (node (lf 116558702747794) (lf 16912449588) (lf 116558702747794) (lf 116558702747794)) (lf 17114325179) (lf 15369789603) (lf 3547567)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 1679437) (lf 16040960235) (lf 3408193)) (node (lf 10994736881380318601250) (lf 12544200349672429617172) (lf 9372026984762365821102) (lf 3457393)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 130303739125901) (lf 122060287918230) (lf 8892402629997261095088)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 169328347856916) (lf 69825498701915) (lf 1153060609606779068)) (node (node (lf 50031738740763) (lf 15301640256) (lf 50031738740763) (lf 50031738740763)) (lf 1613893) (lf 1062977070778040484) (lf 3424537)) (node (lf 123705863954589) (lf 1695823) (lf 68727060930605) (lf 3457357))) (node (node (node (lf 13221601413) (lf 524295) (lf 13221601413) (lf 13221601413)) (lf 3154468903) (lf 6241869851) (lf 2056403)) (node (node (lf 5570224147) (lf 16107044904) (lf 5570224147) (lf 5570224147)) (lf 103916399648939) (lf 53332690051105) (lf 1153061709118554302)) (node (node (lf 121506840682651) (lf 16107724912) (lf 121506840682651) (lf 121506840682651)) (lf 1630279) (lf 131407143297191) (lf 3375401)) (node (lf 15235113123) (lf 62128917192721) (lf 132507057823917) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 16912539772) (lf 22541666230281) (lf 22541666230281)) (lf 1450033) (lf 51133398294557) (lf 8389615707)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 138551150198940) (lf 9445746397716005191840) (lf 3195139)) (node (node (lf 4228128799) (lf 16913129596) (lf 4228128799) (lf 4228128799)) (lf 745549) (lf 7584161833) (lf 3391797)) (node (lf 57727649128457) (lf 1728659) (lf 69826438324327) (lf 3539301))) (node (node (node (lf 9961593105864873607174) (lf 15435874328) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 139103053766869) (lf 9372081034554964132026)) (node (node (lf 17044108140563) (lf 13087752250) (lf 17044108140563) (lf 17044108140563)) (lf 17114325151) (lf 8634112179769926238370) (lf 3326221)) (node (node (lf 18144022470681) (lf 138553766936676) (lf 18144022470681) (lf 18144022470681)) (lf 6241755205) (lf 16040943843) (lf 3522881)) (node (lf 129204227498147) (lf 121510330785941) (lf 62129856946281) (lf 3359091)))) (node (node (node (node (lf 873787397950718084) (lf 196615) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915460010125) (lf 1777753) (lf 1007735)) (node (node (lf 10805715085) (lf 11543085096) (lf 10805715085) (lf 10805715085)) (lf 1466535) (lf 12913288357382577569822) (lf 69826975227967)) (node (node (lf 102815008792731) (lf 17046683712) (lf 102815008792731) (lf 102815008792731)) (lf 5704818693) (lf 1892455) (lf 3195163)) (node (lf 123156108132496) (lf 909391) (lf 59930162339885) (lf 3227987))) (node (node (node (lf 7231862348606289805445) (lf 1695879) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 14967087323) (lf 1728691)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 138001260044443) (lf 53332555800609) (lf 17249067261)) (node (node (lf 121508719763613) (lf 17047249022) (lf 121508719763613) (lf 121508719763613)) (lf 5436399625) (lf 1071984270166769830) (lf 3506473)) (node (lf 94569074278532) (lf 132505178579089) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 24740957921293) (lf 327704) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 53332555767837) (lf 8523833403)) (node (node (lf 46732801155093) (lf 1597492) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956091) (lf 1859683) (lf 3293443)) (node (node (lf 4228112407) (lf 125358553464916) (lf 4228112407) (lf 4228112407)) (lf 1794253) (lf 16175145189) (lf 3522869)) (node (lf 10920940892388331929608) (lf 51132995625029) (lf 140203907735787) (lf 3391851))) (node (node (node (lf 1302663) (lf 10469310492) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 139103322218709) (lf 208915598884956)) (node (node (lf 18143619751945) (lf 123157785346106) (lf 18143619751945) (lf 18143619751945)) (lf 175926223028272) (lf 1603340847951945826) (lf 3260687)) (node (node (lf 53330676293663) (lf 139653412798566) (lf 53330676293663) (lf 53330676293663)) (lf 6241755149) (lf 16846250155) (lf 3375433)) (node (lf 837765199746654370) (lf 119311307415701) (lf 13577312605488510992432) (lf 3277175))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a4c3c26905fd 0x65c043436986d2 0xaec11449898332 0x200c3a8498b859a) (w 0x202c3ab47518df2 0x263e32c867c931b 0x1a4a4c8c6e90eb1 0x1ff43c7499388fe)) (q (w 0x265600583590db2 0x265e239848306d9 0xb524ccc80b0f41 0x12241b6499b85de) (w 0x1bbc3bb499d88ee 0x267e1ea841c8eef 0x1d6c4d0c7f10fa5 0x1b624d2c4ff1347))) (q (q (w 0x1bea36cc00b0db6 0x2c03b86d7100a 0x269e40087708db7 0x1f624d4c1af09ed) (w 0x202c40447d9902e 0x19fc4d6c76f1357 0xc024d8c301135f 0x63c4d849b3935a)) (q (w 0x8a40d582029363 0xa0414b41ab845a 0x26de37687a6936b 0xa5c4dcc9911019) (w 0x26f614086811377 0x145a4dfc42d09a5 0x131a4e0c55f0b6e 0x1a404349c388ca)))) (q (q (q (w 0x1dc3728702938b 0x8b2381c77d0dcb 0x1fdc319477d80d2 0x271e234867e8fef) (w 0x19f24e4c9b70eb9 0x202c38a49cb8b06 0x42c4e7c757139b 0x274e1e7841493a3)) (q (w 0xa5c3afc6ef0ebd 0x275e40b876c93ab 0x14524ecc3d10c81 0x276e342836d064e) (w 0x14ea4eec48d0d31 0x19a44ed49df89d6 0x19024edc6350cce 0x60c18249e1879e))) (q (q (w 0x27961e9864093c7 0x20524f3c66b0c81 0x62426349e9902e 0x275c40a49eb88be) (w 0x1fa24ebc6a7102b 0x17fc35289ed93d2 0x27c64d587ea93df 0x1efa4f9c3cf0831)) (q (w 0x202640489f59016 0x1f1c3e249f7898e 0x131c4fcc7750f8b 0x27f6215840693f7) (w 0x10124ffc9ad0609 0x10ac2024a0188fe 0x281624686969407 0x193a500c42f1401))))) (q (q (q (q (w 0x12042024a078abe 0x282e18b84069413 0x20143c64a0d879e 0x283e03b83590df6) (w 0x193a508c171024d 0x275c17f4a138ab6 0x25743638966942b 0x23dc41a801e942f)) (q (w 0x1f4640087d091ef 0x21a50cc3d30195 0x100a50dc8431286 0x249c00f4a1d8c76) (w 0x1d0e4028742924f 0xa4c50fc98d0edd 0x1a52511c2fd1443 0x27d43d04a258b82))) (q (q (w 0x20043a549f5899a 0x202c3a44a278eb2 0x1c7e402871e8e93 0x199c4ce4a298e16) (w 0x1c42515c6950d36 0xf4420246e18dc2 0x28b62dd86948e23 0x1fac3e7c80b0f9d)) (q (w 0x1d363f8874c945f 0x1bbc3964a31901e 0x28ce375875a8e5b 0x28d61228169010d) (w 0x28de3e987f10f49 0xa6451cc9a30a01 0x28f63f8880e9477 0x28c61068a310cf9)))) (q (q (q (w 0x28fe1f686290cfd 0x19f2520c6590cfd 0xb2a521c6530b3a 0x178435b4a458ce2) (w 0x19942e08692948f 0x1a4a524c9811306 0xe2c3494a4b8cca 0x5ac0cd4a4d871a)) (q (w 0x1a4a527c4d309ba 0xa72528c583089e 0x29561828a53943e 0x1452393c80b0e4d) (w 0x287c1824a5789d6 0x296e125808694b3 0xfaa52ec6bf0c9d 0x19a41b64a5f9392))) (q (q (w 0x1012531c66714c3 0x15a40f74a658c76 0x1a5a533c207041a 0x5a452d4a6985a2) (w 0x59452dc2c50592 0x12341e7840494d7 0x29be0fa82c894db 0x1b0c538c4a50d71)) (q (w 0x245c2d9891a94e7 0xbc4179808694eb 0x29de35f869685e7 0xb0a395c6ed0e55) (w 0x1e341ac4a7985d6 0x29f62c1820c94f7 0x29e253fc5d10bf9 0xbb41624a7983e6)))))) (q (q (q (q (q (w 0x29e40438a81823e 0x2a16315867e9507 0x28fa543c6cf1459 0x1ba4376880d0f4e) (w 0x1e8a51fc7590eba 0x2a2640687a39002 0x18ac318867f07da 0xa5251fca3f0536)) (q (w 0x2a362808a8b9346 0x1aa2547c6270c56 0xab2548c6250c56 0x187c3554a938cbe) (w 0x18c41f546ab8d5a 0x1ab606f8425052e 0x2a560b8844b095d 0x6760ce80790341))) (q (q (w 0x1a5c2d485b914c1 0x200440641a18d36 0xa6c4dc867c94c3 0x194c33e4a978502) (w 0x2a6e40286d69533 0xa5254ec4e109fd 0x1e2c1ac4a9f8502 0x1994523478b8daa)) (q (w 0x2a8631a86b6948f 0x169c551c4ed0a29 0x2a9e1e88402954b 0x2aa625083d50829) (w 0x2aae2ef85a90c25 0x199c334832706d9 0xc9c2014aad8806 0x2ab631b8aac955f)))) (q (q (q (w 0x1d9a558c0a7010d 0x1dc17486ff0fce 0x1cbc02e81928ecf 0x8f403b86f90daa) (w 0x1b5604c81db03c2 0x304559c445024d 0x70400881c4956b 0x71606f829c8383)) (q (w 0x2ade23f842f0815 0x2ae60c789ff0cf9 0x68434a838b14c5 0x18ac3128a148343) (w 0x13fc313867c942b 0x2af64d682fe9577 0xd4255fc5430a09 0x8aa560c5570762))) (q (q (w 0x13fa561c2cf03f2 0x20343e986810c4e 0x1d643ad86e90dd6 0x2b164d387168dd3) (w 0x18d427689970d25 0x1c6e3e3871a932f 0x8b20b6c16d0251 0x1b743c84ac780e2)) (q (w 0x1e463d786dd86b2 0x1a6a564c3270a35 0x14544bc4acb8b8a 0x2b3e06f83ea959b) (w 0x18d418b831d1599 0x14e412885ee959b 0x2b341a483370a7a 0x19944ad86670c6a))))) (q (q (q (q (w 0x199454f8908959b 0x37c43e4ad18cd6 0x2b5602e810e95a7 0x10b43274ad7884a) (w 0x78402e887c95b3 0x157c4c188bb04da 0x1b9c39c8ad90a86 0x9b445d4adb8eae)) (q (w 0x2b7e0c28ad495bb 0xa543668adb123d 0x23c433589090502 0x63c56a4adb8cca) (w 0x1b9c38a842110fa 0x247c56ac8bb0eae 0x19ac4848281052a 0x199456d897111e2))) (q (q (w 0x2b6e33288f115a6 0x1084570c31d07dd 0xfac212887c95c7 0xc742a185010c5a) (w 0x1e9c3ad86eb0fa6 0xa0414b875d0dda 0x140431683ea8ddb 0x10b456a89708f4f)) (q (w 0x193a56ac281052e 0x2b6c4bc8ad50dda 0x247c335890911e2 0x19944788ad30cca) (w 0x1404270897e8ddb 0x1bac3c087d3159a 0xa543ab875b0dce 0x25e42a8831d0502)))) (q (q (q (w 0x19ac48488f115b6 0x108436589830762 0x199437686cd12e2 0x2b4e22f8ae2959b) (w 0x31c0b64ad581c6 0x1bb43248acc82db 0x108c0c781088ddb 0x2b6e0e381da959b)) (q (w 0x2b9618e85510a09 0x25e43ad86eb0fa6 0x16e42df8ad11306 0x256c53186ed0b06) (w 0x1bb633288f1127e 0x1ce2568c4e109f9 0x27343d04ae78f9e 0x1cf43f88718939b))) (q (q (w 0x784575c10f15d3 0xbe2576c26d00ba 0x60c18042f980f6 0x1e3e3c7835895df) (w 0x782578c3b10999 0x269c3c14af380ba 0x63c1a9830315eb 0x269c39d4af78762)) (q (w 0x78457cc303134f 0x2bf6366897095f7 0x145a57fc0d915bd 0x9840f04b018ab2) (w 0x1cee400873a9607 0x1cf2582c9a703c1 0x1c411546eb8dd6 0x2c260b88128960f))))))) (q (q (q (q (q (q (w 0x18dc26e83850805 0x63c4b8842f1617 0x26740ba887d123e 0x298c37689670cce) (w 0x2c36332893f12b6 0x2c3e14087570529 0x149a588c18f12e1 0xe1430e4b1389c2)) (q (w 0x2c5e215864e962b 0x150c33286ed12ce 0xa4c4e7810e9633 0x23c458dc2810527) (w 0x26343c04b1d80ba 0x2c862158402963f 0x1ce448f8b0311ad 0x2c3c44e86e705a6))) (q (q (w 0x21f4335890901ae 0x256c37689671456 0x2c744788665127e 0x19ac484842700ba) (w 0x2c64332887d161a 0x2c0c1c68b209607 0x259c4ce8a630c6e 0x256c333893f0dda)) (q (w 0x1bec03b4b038cca 0x199458188ba8df7 0x1bbe377871c9607 0x18dc1c6842f0805) (w 0x25c43768967133a 0x24fc4ad8a631606 0x259a38ec6650cce 0x2c0c4b886ed085e)))) (q (q (q (w 0xbe41544b0d8cca 0xcec3278533149e 0x134c05f816b0832 0xca41c2813b01da) (w 0x18dc58684031616 0x298c42d866b0c72 0x2c0c4b88667133a 0x1bb44b3871d1456)) (q (w 0x2804332893f12b6 0x25c437689670c6e 0x2ab238ec6651606 0x259c4ce89db0c8e) (w 0x256c333893f0dda 0xc124cec71d0cca 0x1dbc43e818f15ba 0x33414b87570dce))) (q (q (w 0x247c33589090502 0x1b2c4c186cd12e2 0x235a373c6650e3a 0x1b9c4784757845a) (w 0x200438b46e78cca 0x276e2c7867c8e2f 0x2bc2515c42715bd 0x28f43e94a63884e)) (q (w 0x133251ec67b0fa7 0x1d4403b4aad830a 0x2b764f886068ea3 0x71c0ef4adf8cfa) (w 0x2a2654483e89607 0xfa239eca330e79 0x2b42519c2990c62 0x202c3c04ad1863a))))) (q (q (q (q (w 0xfa23d0c7a1069e 0x11741f44b0d8c52 0x2c663e984fe961f 0x2c76315862f0d02) (w 0x1d5a591c7c10999 0x1a623abc5830b3a 0x2b141824b258b06 0x71c1544b27821a)) (q (w 0x2cae2a981e09653 0x2cb621180df0525 0xa5c4e7c9cf020d 0x2cc61e78406965f) (w 0xa4a3cac79506b1 0x119433f4b3381ae 0x2cde4e483e8966b 0x1f6439b4b39852e))) (q (q (w 0x2cf621684169677 0x14e259fc4f30c81 0x194c3544b418bc2 0x2d162bd82009687) (w 0x3d45a3c495082d 0x1d64530867e9693 0x29862758b408eb3 0x2ce25a5c759052d)) (q (w 0x14e25a6c6250c46 0xec43034b4f89d6 0x19fc31483e696a3 0xe9c1d0861a96a7) (w 0xbd417b80868c37 0x110421f841496ab 0x2d5e2e586a68883 0x14023acc6530eb1)))) (q (q (q (w 0x5121f0c62d07c2 0x11141624b5980d2 0x18e416044458886 0x2a845a042c1858e) (w 0x1f9c37f42c78bc2 0x1f9e329867e8dff 0x2d2a550c5cb0c09 0x179435b4b5b81c6)) (q (w 0x1be4401872e96bb 0x15bc35b472f80ee 0x16dc28e4b5f8ce6 0x2d8e2ef86b696c3) (w 0x2d9633981f90585 0xb345b24b678512 0x19fa5b5c28916d3 0x12c1544a899512))) (q (q (w 0x26e414e4b6d8092 0x8a25b8c67f16df 0x1ae21c9c3910726 0x10525b9c443087e) (w 0x203433f4b75892a 0x1e3440287e496ef 0xb0a2edc3590bb6 0x7d4161478d8ce6)) (q (w 0x2de608d82b28fcb 0x2dee13c8277010d 0xa623fbc8170fed 0x18bc27f4b7d8c5e) (w 0x2e0627781b896ff 0x2e0e0a580c1029d 0x1d8251ac0a71469 0xabc3aa8761902e)))))) (q (q (q (q (q (w 0x1d8e3bc8762970b 0x1af25c3c9a10a09 0x7dc1124b89892a 0x2e3607a84189717) (w 0x1af236bc6d70015 0x11a45ad4b8f8ce2 0x2c54d870a96b7 0x1bfe37f80768e17)) (q (w 0x19fa54dc4a509ad 0xe9454a4b91961a 0x2ad609c8ab4952b 0xcea126c24d1689) (w 0xe9c2f9433b8622 0x13de18a84f68be7 0x17c24d4c3151351 0xe9c2f745f1874e))) (q (q (w 0x17ae1d385ea8bdf 0xcca19ac30f0669 0xc3c1974333861e 0x12be1d284ae865f) (w 0x74a2f6c3a70bd9 0xe841e141d38096 0xf161d083c48787 0x2e3a198c30f0661)) (q (w 0x10c07c4b4585de 0xee61cc83b881f3 0x127219cc0470671 0xe7424f449d873a) (w 0x13a618684e8893f 0x72a1e6c30b0799 0xa2453c41cb808a 0x2aae3608aaa94f3)))) (q (q (q (w 0x265a561c5b11585 0x11f45854997862a 0x29ae0418a6a9617 0x2bfa0d0c30f0341) (w 0xe7c2ed4aff8842 0x2a0e1448a828bb7 0x1b52576c55715d9 0x1b8c00546d58732)) (q (w 0x2e36f800a8dc7 0x1da36fc6fd00ed 0x1c0403b46f98df2 0x276382809c80ef) (w 0xd6205ec7070179 0x1e641c143598f26 0xe0e3cb83828dfb 0x10f21e6c79f0799))) (q (q (w 0x1f2c274443d8f56 0x1c063ef856c89d3 0x18ca2b6c7dd0ad9 0x1ffc32246338ff2) (w 0x19163fd86448e0b 0x15b221ec8170879 0x1fc43c2456d902e 0x1e163f887ee8e0f)) (q (w 0xe0a04ec7f10139 0x1f1c3c343838fe2 0x2f63e380bc8f0f 0x1c0237ec7c70df9) (w 0x20043c147019016 0x1d3e3bc874e8f07 0x1be23a0c7790e81 0x201437946f99006))))) (q (q (q (q (w 0x1b5e40286d68de7 0x1dea3bcc80514f5 0x1ff4384477b8ffa 0x1c363fe870c8e13) (w 0xf32399c7fd0e65 0x1ff427443cd8ffa 0x19163fe864489d3 0x1da005c7b90015)) (q (w 0x1ee41ac40778f72 0x1bde3b586f686b3 0x1b8a392c76b0e49 0xc5400f46e38ed6) (w 0xc3e187801e862b 0x7a1aec35d003d 0xc4400f43138626 0xd9e1b3801e8623))) (q (q (w 0x7a3b5c923003d 0x22a400f4793918a 0x1e6649f801e8f2f 0x7a3cfc92f003d) (w 0x24cc00f47ab9116 0x1f1e46f801e8f73 0x7a3e5c90d003d 0x24ec00f47dd90d6)) (q (w 0x1fbe495801e8fbf 0xdb200fc937003d 0x4c1b6401b8036 0x7600e836c8027) (w 0xce21b6c83b06d9 0x1daa19cc39b0612 0xe8c19d476b907e 0xc4602683108677)))) (q (q (q (w 0x1e4a1b6c83f06d9 0x20a43cb4793905a 0x1e6642d87988f2f 0x1eaa3cfc84b0f3d) (w 0x213c3dc47ab904a 0x1fc642189268f73 0x1f2a3e3c8310f8d 0x20843ee47cb9072)) (q (w 0x1f7e42b87de8fbb 0x7a3f7c8470fdd 0x1fc535401f90a6 0x1fe632c8a9680ff) (w 0x1b523fdc2cd1505 0x6c3e546d582ae 0x24440fa81f90ffb 0x1ffe48881f90026))) (q (q (w 0x16dc00e80130385 0x200611482230b56 0x7cc0fa876b010d 0x201618784089007) (w 0x4c405c01b0fe1 0x205e4a181f503f2 0x101a412c63f0811 0xa3c164482d8c6e)) (q (w 0x22cc2c788b69077 0x212e1488a189087 0xa2417786710585 0x47c17682c090a7) (w 0xa0c14286d890d7 0x85c10a803e9117 0xa441478366842f 0xa241778a449153)))))))) (q (q (q (q (q (q (q (w 0x237e2768640918b 0x6a486c6750899 0x72491c29116ca 0x1602493c1f50f1a) (w 0x1df2495c5e509e2 0x161c507477d859a 0x211436d492f84be 0x1012499c929128a)) (q (w 0x62409849378c6e 0x179429c493b88ca 0x29162ae864e927f 0x160c27f4a6b8d96) (w 0x2a0e134860694f7 0x1c0e1cd87030671 0x2c8a54bc2650c0d 0x28ac591c3b10e2e))) (q (q (w 0x245448d845f030a 0x2d9606c86cd0d96 0x1ae25c7c6cd1229 0x2e5616c8b93892a) (w 0x1714405c01d1015 0x1a5c34d86670cd2 0x1742138ac0972f 0x7400d87aa9733)) (q (w 0x2e7602e8ac09737 0x2e7e00e801b11ed 0x1a6c33386690b8a 0x6c3ee4ba18d2e) (w 0x2c8c57f4ba3803a 0x2c8e0c2845f0846 0x13325d2c26105fd 0xec456b835307ca)))) (q (q (q (w 0x2e9e211805d0aae 0x1e4e00d801d0f25 0x260a5d4c18f174d 0xea43088607094a) (w 0x150c2c184dd09ae 0x1e0c3e28ba69757 0x19a42e28012974f 0x2eb634b869b0cce)) (q (w 0x2e825d7c3af141d 0x2bd41a94ba1975a 0x2ec631a86b495eb 0x174136855715ed) (w 0x2ece2c98ae495ef 0xa525dac0df052d 0x2ee63b78bb7931a 0x2e825ddc861174a))) (q (q (w 0x116c2664ba191f6 0x2eb400e87fc977b 0x1a6c2e285b11222 0x1e223fec6970cd2) (w 0x4c3e54bbf8e82 0x1f1a5e0c01d0036 0x2f0e00e801b0026 0x1a5c2d485b90cd2)) (q (w 0x247a5e2c8e30d36 0x2c7c1a94bc78d7e 0xf2c1f44bc98532 0x1e7e00d879e9797) (w 0x16e43c9c0130f25 0x2e5a5e6c8c911a6 0x2eac3274b97975a 0x25b4535896a9757))))) (q (q (q (q (w 0x98c02f820c979f 0x1742ab81e080bf 0x15c0c6810e84c7 0x125c24d8a0e97a3) (w 0x2f562dd869a97a7 0x19025cfc013173d 0xc743d34bd7835e 0x1fb25edc55517b3)) (q (w 0x17443534bdd8f06 0xcdc1a44bdf8c86 0x145429c8be1862e 0x181c30285830b96) (w 0x2f8e27587070f0a 0x1b7a5f2c5cf0ef1 0xeac5e94be78baa 0x2fa61d484d88757))) (q (q (w 0x1dbc5f5c98d153d 0x2fbe13682ff17db 0x21f443c8bf185be 0x2fce35f86cb10ce) (w 0xec45f1875b153d 0x107c21688730aae 0x2fd61368a130ab6 0x205617f881517bd)) (q (w 0x17fa5fbc65f05be 0x1adc3fa8bf98b96 0x2eec54f82d90ebe 0x1bb434985830b82) (w 0x21dc2a68bf710fa 0x2fd6136828117ea 0x1a4c35b858317f1 0xb6416f887d0dda)))) (q (q (q (w 0x26343c2876f05fe 0x21d42a98a9f0eb6 0x2fd65f9826d17ea 0x2eec19882191629) (w 0x145c28a82df007a 0x1a6c34986350e3a 0x2eee14085b30abe 0x2fe6228845b0f29)) (q (w 0x35407283e70dc6 0x1e9c31684e309ca 0x21cc18e85550a02 0x207c434841f085a) (w 0xc7428046e390da 0x21dc2a184e117f7 0x26843718a6b0c9e 0x2a7c3ae875b136e))) (q (q (w 0x2fd443c8bbb10ea 0x2194431886717e6 0x2eee18b85008dc7 0x14e429e82510bdd) (w 0xc0c0c788e684a3 0x1c5c5d44bf38d9a 0x1dd43e287710f06 0x2fcc16f88f09753)) (q (w 0x1b344738ba90d7e 0x197c5ef4bf384da 0x13ac2ad851697eb 0x2fce5f986e297fb) (w 0x108c06c845f07d1 0x3f4257841497ff 0x28be51785fe9803 0x2e9a5f9cbf311b5)))))) (q (q (q (q (q (w 0x1fd43f687f30dde 0x23623f9c3b10c0a 0x2e9e36588ed17e6 0x9b40c78ba90605) (w 0x300e21684dc97e7 0x30160c781831125 0x239c47886ed14e1 0xbfc0c782d905be)) (q (w 0xc741a94c07860a 0x137450983a911d2 0x155c5f988e7085a 0x2fdc475805d084a) (w 0x2eaa604c26d05be 0x2ea44738bab885a 0x1e1460486ed0d26 0x301c3b887730f06))) (q (q (w 0x15bc2f64c0984da 0x303607a810a9817 0x16b45e1c8e31785 0x30243714c0f8b7e) (w 0x30265d388db11b2 0x304638a899915c5 0x283a609c9a10a01 0x125c04481e503d2)) (q (w 0x22f413d82ad0936 0x1d844f48a150d56 0x172c12b8219048e 0xc04309861d0eda) (w 0x2f0c16f836f070a 0x19a438e85150a2e 0x1a4c31a86510cce 0x238446e882f0b66)))) (q (q (q (w 0x304457f4c15978a 0x301a608c0d908be 0x22f4603c261160a 0x1554608888305a6) (w 0x63c02e8c1511d2 0x2f14327842d11ce 0x239c1dd8c02982b 0x199c3348c111786)) (q (w 0x16ec16986931106 0x23a402e8c07117a 0x2f1460a85430abe 0x13842a484fe9807) (w 0x236c60188ec980f 0x1b8c5d38c0911b2 0xc1416f8b10974f 0x26d44c6876f05fe))) (q (q (w 0x2bae5758b2a9623 0x300e17082e30dbd 0x3026136818f14a9 0x9b458888ff01be) (w 0x2c4635f86cd01be 0x1f2c00d80711705 0x145428b803d0376 0x1a6431a86670cd2)) (q (w 0x1a925c1c9110b82 0x17443218605097a 0x1e143aa89e90a9a 0xec45f144bd8eb6) (w 0x1d6c25e89190aae 0x2f1c32f8b8f052e 0x2d9444344bd8502 0x2e3c2118b83182b))))) (q (q (q (q (w 0x2e0c1698c149707 0x2cb25c1cb8f0846 0x108c06f84bd00ba 0x2caa25ec281171e) (w 0xa643ad86eb00ba 0xa0406f84bd122e 0x26845ec44bd8c92 0x1d743ad8bd9936e)) (q (w 0x245c2a98c158532 0x2e3c21180df1706 0x12f413288c10502 0x300660084189707) (w 0xb4c34c86370cd2 0x17045b2833b110e 0x20e435f86cd0ab6 0x2d963238b8f0846))) (q (q (w 0x150c5b28c15122d 0x12f413288c11706 0x2e3c47984230502 0xc0225ec0df1622) (w 0x26d40c78b11943e 0x246c4b68b6585be 0x1b2c25e8983120a 0x12f606f86cd0d7e)) (q (w 0x1825c1ca591369 0x3056567802b06f6 0x305e3ad86eb04c5 0x7825d0c2d31741) (w 0x155c0e28c198e7a 0x30761368c1b80ba 0x307e02180410215 0x16cc4b68a711305)))) (q (q (q (w 0xb6416f86ed0d26 0x26d44c6876f05fe 0x2b6447f4c2181be 0x37c52a818f1842) (w 0x6c1dd861c9843 0x1eac6028899111e 0x6f40dd830115de 0x19a438e851705be)) (q (w 0x1a4c16986350cce 0x1e4a3d5c5c10d36 0x199c3348515070a 0x16cc30e86930c6a) (w 0x2e7a611c8d31192 0x1eac47d8905162a 0x14540e2898d0ede 0x1a4c31a86670cd2))) (q (q (w 0x95c1308c230b82 0x16ec44c47ab9842 0x15540f04b1585a6 0x2eac4b4805d1843) (w 0xbfc16f86ed0d26 0x263437587850ede 0x2eae06f89b50eb6 0x1554611c6eb03c1)) (q (w 0x714612c75b00ba 0x29540c78bab1202 0x2eae25e87ab01be 0x2eb400d801d003d) (w 0x171434b89530cd2 0x2eb658a85bb0b62 0xeec5cdc0131735 0x301444c888f0c3a))))))) (q (q (q (q (q (q (w 0x1a4c16986670cd2 0x309e0c18bad0d36 0x30a63ae871b15ad 0x712615c0df136a) (w 0x37c6138c299852 0x268420f8bda984f 0x1d743ad864f136e 0x309c45f88cf136a)) (q (w 0x1eac5d5825704c2 0x22623d5c4bd01be 0x287c17f4bab8306 0xb4c5d58292984f) (w 0x1a6c140805d084a 0x37c2af85c1120a 0x1d6c2128bd89757 0xb4c44a81c50eba))) (q (q (w 0x37c0c18bad0d36 0xb7c5884bad8a86 0x2eb46144b11936a 0x30625d5c0df1756) (w 0x234c4da826100ba 0x2eb62a1855f120a 0x1d6c375854315e5 0x10945ed4bd9838a)) (q (w 0x2f6413088cf185b 0x1d743ad89b71342 0x1eac5d58bad038a 0x1eae25e80df183a) (w 0xfbc22f842d1229 0x107c5da875d136e 0x14543278281062e 0xb4c31a88f3110e)))) (q (q (q (w 0x37c2e0869b0d26 0x26dc4d08bda9757 0x2ed420f875d0eb6 0x23cc48b82810c9e) (w 0x10625d5c0df1756 0x1c6c08580f5085a 0x2c8c5da89150eba 0xcec140805d084a)) (q (w 0x18dc41c88f3110e 0x170434d869305a6 0x30b25d6c0df0ab6 0x1d743ad89b71342) (w 0x23cc48b8281176a 0x37c5d58bad17b3 0x24445e04bad897a 0xaa25edc6691783))) (q (q (w 0x306a617c1c701ea 0x1eac5d688c104ca 0x157c48d4bad8dc6 0x2eac5eccbd91837) (w 0x4a40a34bab81be 0x91c13d80f100f2 0x6fc309861d0032 0x2f6c01e838f070a)) (q (w 0x199c33485170a2a 0x1a6c34982d50c6a 0x1bc2618c91b0b66 0x82403081e90f16) (w 0x30b448b4c33841a 0x26843ae89b701be 0x30c461ac1c50eb6 0x37c5ec4bab9756))))) (q (q (q (q (w 0xa643188ace97b3 0x1f5c3ea875f136e 0x2f645d54c318a02 0x2e9c25e87ab175a) (w 0x9b413144bd8dc6 0x1cec4b189130dc7 0x9b40c783050ee2 0x1b2c489895d12c6)) (q (w 0x60c5c147ab8d9a 0x2e5c169889101ae 0x10b44ae4ba79286 0x1dcc182818f1757) (w 0x2eb613682630dd6 0x2f6616c85cb0d6d 0x1fb42c182ff0bfe 0x1bac39d86930ee6))) (q (q (w 0x2fdc131871d12ce 0x193c509854312c2 0x1b525d6c26d175a 0xc1417f818f0306) (w 0x1bac3c2876f0c0e 0x164c14a875b131a 0x232c5d6895f0aa6 0xa04420826d174e)) (q (w 0xb7c57746d591ca 0x1a4c448871d15df 0x250c5cb85bb05a6 0x202e009880a972f) (w 0x1ae42d485b90946 0x1c744b3895d0d26 0xc1416c82df031e 0x2e5c4658261174a)))) (q (q (q (w 0x1b544b18bb91286 0x23f4472828110e2 0x12f443887ab1226 0x199c2d68698897b) (w 0x1eae4f685fe8dab 0x27be2a685d113dd 0x1aa25cbc7c50e7d 0x11441f44ba785ce)) (q (w 0x138c27f4bad8792 0x190c35245858b0a 0x1ccc0e54c378ba2 0x26d416f8c269873) (w 0x241c48e8c2784da 0x21ec4b288ef01be 0x9b40c78b829877 0x1b1c48e896f187b))) (q (q (w 0x37c4838c3b130a 0x30ee43d896511de 0x3d4154863914e1 0x155c0ef810b038e) (w 0xb7c4c2805d084a 0x1dbc4b782ff05b2 0x26340c7871b0dd6 0x26d45c1875d0eb6)) (q (w 0x37c61d891d04da 0x241c43d896511de 0x30fe216896e9877 0x9b40c78ba90609) (w 0x26145b2896e9753 0x30b2620c6c50da2 0x157c56c4c4381be 0x63c4bb896f188b)))))) (q (q (q (q (q (w 0x26846208ad71886 0x1d743ad871b136e 0x260406f891d136a 0x21ec4838c3b11de) (w 0x22c225ec4bd12ca 0x2d9445d4c3b885a 0x310636686bf1162 0x132c45d86ed1729)) (q (w 0x63c1d88b110602 0x26343b7875d0f8a 0x2fd25cac0df136a 0xc643bc4bf585be) (w 0x173c21b86fb07d6 0x62c12f8623169a 0x1aa435582af02f6 0x197c16f8b1105fe))) (q (q (w 0x1d544f487610502 0x26343b7875d136e 0x310e21280df136a 0x125462184a51175) (w 0x2e54458842d09ae 0x229c41388ab084a 0x2e5606f88a51882 0x4c00e801b0f2d)) (q (w 0x16a42dc84ab1887 0x1bb416c86930d72 0x63c58883011176 0x26d44c6876f115a) (w 0x30ec42f88af01be 0x22bc42f80df1882 0x125416f86a8988f 0x160c34984150e3a)))) (q (q (q (w 0x13f41e386230c52 0x22cc18e84e1159e 0x22d419d85430abe 0x10946238a6b0c9e) (w 0x26846208b95116e 0x1d743ad89e9136e 0x37c45289b50eaa 0x2284457885f1052)) (q (w 0x37c5884b959146 0x311e2e5853a9883 0x22e2621c8ad1885 0x1a9a25ec4bd172a) (w 0x2e5632f82e50baa 0x181c2ff83af17c9 0x13941f087f697cb 0x197c24d8ba69893))) (q (q (w 0x31261438c48974f 0x312e185830d0fed 0x31361cf839d0d49 0x3e20cac72f0329) (w 0x125c21e470b8e16 0xfa2627c3c908a2 0x422628c3c90866 0x1a62629c17b02c2)) (q (w 0x1b0448d4c558b82 0xb6c17f4c57923e 0x3e40854c5984b6 0x5ec16e830098b7) (w 0xc2c18383ea98bb 0x115c628843c98bf 0x11ba22bc3c9022a 0xfaa630c6dd0f5e))))) (q (q (q (q (w 0x782631c3e906ee 0xe742654c6580a6 0x8f40ed4c678732 0xc543204c6984ba) (w 0x17044ba4c6b8626 0xe641cf860498db 0x10c020810c98df 0x31ce22884c698e3)) (q (w 0x318263ac2df1749 0x31441f48c6198c6 0x31e60c4830098ef 0x181c5f283b70df5) (w 0x199c3348ba297cb 0x62c0874ba390de 0xb645944c7b80ae 0x31f6445878e9653))) (q (q (w 0x31fe132826d1181 0x2302640c2811769 0x19a45e147fd8ffa 0x16cc4674c838cce) (w 0x16ec6364c8591a6 0x23b42d988e898db 0x74009879e990f 0x1e7e4ba894b0b72)) (q (w 0x74009801b003d 0x16cc2df8c8992a6 0x16ec2e28c889917 0x15c0c0810e9913) (w 0x2f042dc891a8303 0x1e7e645879e991b 0x1a4a5edc66717b5 0x4c5d14c8f8b66)))) (q (q (q (w 0x2e8e334866710de 0x202a648c2d310b9 0xea426a480b9286 0x325613682fe9927) (w 0x63c1804c9785be 0x326e24a86a89933 0x74009801b0fbd 0x30bc0ef4c9d92ae)) (q (w 0x327e0388394985f 0x146a650cadb0a75 0x62c36f4ca389de 0x19a42df8c42994b) (w 0x230c5074ca78daa 0x283a654c8c71056 0x13fa655cc1f18be 0xc1c1f34cad89ca))) (q (q (w 0x165433d4caf8616 0x1e442364cb188ce 0x32ce0c583048f23 0x24a45074cb584d6) (w 0x24d45074cb7908a 0x24f45074cb990a2 0xd643f04cbb90b2 0x9d265ec5a30fc3)) (q (w 0x43213ac0770ea6 0x9ac507475381f2 0x266419287a6997f 0x9045074cc18f9e) (w 0x195432b846702f6 0x19f4341830505fe 0x73c29d4cc3996a 0xb8417f4cc589e6))))))))) (q (q (q (q (q (q (q (q (w 0xb8c1804cc784b6 0x33266638a0f02f6 0x2de631883cb16f1 0x332e4118889141d) (w 0x13963c784e50db1 0x33362ef866d0d69 0x772667c4e309f9 0x54c1574cd18396)) (q (w 0x8fc11a81da99a7 0x335e118827499ab 0x334e16e8cd30601 0x33660aa8161098d) (w 0xfaa664ccb51991 0x330c2ff4cdb8796 0x98455c4cc384da 0x32de4a28cb699bb))) (q (q (w 0x337e40687a307cd 0x2ae2670c5cb0c25 0x26c2671c65904da 0x108c58749b188ba) (w 0x44c0bb813099cb 0x5de13689e28227 0xc1c46e87a1159d 0x1e8621283090616)) (q (w 0x278e2cb826515bd 0x339e363842d1535 0xf2422a8cdf0cfd 0x3640c18ad699bf) (w 0x46c392879499d3 0x1c9615682af0ad2 0x42a675c40f0d75 0x13fa676c3eb139a)))) (q (q (q (w 0xf841f34cef8b3a 0x1e8c18e855515c6 0x117433f880d0fa2 0xc6450743e18842) (w 0x33c621083ef175a 0xa52671c58f19c5 0x33d633e8cf39372 0x27c42fe4cf78b1e)) (q (w 0x17846754cf98cfa 0x203c33e4ceb94c2 0x33bc2ce8cfb9342 0x33fe38b87c099fb) (w 0x1e143b7880d1985 0x7143ad898d1322 0x27c42ff4cc38b1e 0x1ada680ca9913e3))) (q (q (w 0x27fc3414d038bce 0x341631d840693ff 0xc3a683c4a513a5 0x1862684c28b051a) (w 0x24da685c5790ae6 0x1372416c82d0716 0xcca686c47d0776 0x100c2028d0f8076)) (q (w 0x4245a484c69a23 0x1d74689c71b0f8a 0x30c44774d158532 0x138418e842501b2) (w 0x15742af897d12ee 0x1bcc37d4d178a86 0x4d40ad86f380c6 0x147c2b04d198262))))) (q (q (q (q (w 0x347652f82989a37 0x30c6618862f0c5a 0x26043ba81771239 0x33a448e4d179a2e) (w 0x5da68bcd170e36 0x347e67487170ee2 0x34864c689990d59 0x149c087833f0c09)) (q (w 0x1dcc3ec87170f0a 0x22e219fc76d0ee2 0x157419d4d179a2e 0x802691c6d10c9e) (w 0x48416242018362 0xa3c3f24d258522 0x349e69287df0fcb 0x36c14980271a39))) (q (q (w 0x80612482009a3b 0x1412694c0db14a9 0xc742aa8ae3146e 0x2b8e21589d2946f) (w 0x34ae1808a1f1901 0x1dca696c9ad0cf9 0x63c5964d2f8f0a 0x34c64e48296965b)) (q (w 0x2e7a699c17f0601 0x1c746474d358912 0x34e658283049a6f 0x23ec2d685bf173d) (w 0x6ec0de83689a77 0x34fe38387c29a7b 0x1a5a57bc42715ed 0x1ada6a0c47f0d9a)))) (q (q (q (w 0x35162e58d438d7e 0x1a540d086350a29 0x199432041a18b66 0x23ec23b8d349a8f) (w 0x352621588fc9a6b 0x199c69d8ac9173d 0x240a6a5c8fb0cd2 0x35362e585d1198a)) (q (w 0x181418186a30995 0x1c5c3c287710f82 0xec42ab810f0e32 0x353e0c7826d00ba) (w 0x1a5434d86671a69 0x354e33486969aa3 0x2b8a6aacd2f0bfd 0xe428e4d57892a))) (q (q (w 0x199c5cf4d59865a 0x12f26aec6691ab7 0x37c5768d5f82ea 0x347c442848711b2) (w 0x23cc1ed8679084a 0x31144824aed90ca 0x193a576c6cd15da 0x18dc6a584030a26)) (q (w 0x265c217847f0d26 0x228a622c6cd11f6 0x2bb662288fd15da 0x19a43338483173d) (w 0x311647d86950d36 0x2b626a5c7f70ea9 0x37c6184d618d9a 0x21946b1c4251863)))))) (q (q (q (q (q (w 0x358446c8543063a 0x89a6b2caed1202 0x29c00c82030386 0x293c07682d500f6) (w 0xe1458582038276 0x100c5cf8329071e 0x18dc3348667126e 0x23f4217847f0d26)) (q (w 0x23ec5768c451aca 0x8840e04aed8d9a 0x2adc09d84dc988b 0x11fc366838d0712) (w 0x35963bb83048713 0x2adc18b85050fae 0x160c47981750276 0x1d041314d6795da))) (q (q (w 0x35ae28287d71ad3 0x2b6a6b6c543062e 0x23dc3ad81b90dd6 0x3a4075863f053a) (w 0x35b455b8403019a 0x24142e385750ae2 0xe246b384dd0c22 0x1b3445f82d504c2)) (q (w 0x150c576858311e6 0x240446c847f0c9a 0xc5c5c3875a8713 0xf4406b8403053a) (w 0x16c41698b9f110a 0x23ec62283890b8a 0x19342a18aed0b06 0x228c48088d908fe)))) (q (q (q (w 0x100c1c68b9e8713 0x23ec31b86690cce 0x15c41c486968ae3 0x1b3423f8aed0c9a) (w 0xc7455f438990ca 0x23640e288648ae3 0x160c2b887d70ebe 0xe2447e890115da)) (q (w 0x156c19d8aa88713 0x20d432683891a76 0x26345da438995da 0x155418e8d628ae3) (w 0x1b341c48ad88c23 0x3bc00780f28713 0x11ec2478d5a81df 0x3ce47d869b0d2a))) (q (q (w 0x16e469a8d53173d 0x2bb647d8d510b52 0x1fd25c3c18f0605 0xec43038c459aca) (w 0xe2447f818f04da 0x221269dc86511e6 0x354407988fd1646 0xe2447f8d3b0b06)) (q (w 0x354606b829c9647 0x22fc16988d9110a 0x148c5604d538b26 0x109c02e860503be) (w 0x356e2ad89030762 0x77c56085231205 0xec402e860517c6 0x356c327841f1ac7))))) (q (q (q (q (w 0x1cec3c18d531202 0x1dbc3b88773131a 0x34ec1368b23060a 0x23cc1c488ff031e) (w 0xe2447f818f188a 0xfa2591c8f304da 0x2c8c4324d3b9332 0x164c2ff4b238aae)) (q (w 0xec42ab86049aa7 0x132c4fc83029acf 0x1ad435b849505b2 0x2c8e59188a29adb) (w 0x22126b7c03d0661 0x2bb407988fd1822 0x2c8c482838911fe 0x160c60340f390ca))) (q (q (w 0x2bb664786931202 0x35c47e848d1109 0x28aa6b8c29d038a 0x35c45764d7381ae) (w 0x24143b7898d0f9e 0x236445188651646 0x35c638d8a2a95db 0x35d606b829d0eba)) (q (w 0x16ec34a82d3110a 0x2bb41828261117e 0x21940c78b23120a 0xe2447f88d91146) (w 0x157c0d04aed91e6 0x16e434680f31202 0x23ec3348667173e 0x17ca079cb23120a)))) (q (q (q (w 0xe1430e8613048e 0x12f2123c55f0a2a 0x22fc5d0819d0856 0x193c02e8d3904c2) (w 0x228c432818f0cf2 0x17ce479838911fe 0x17cc326833b1801 0x3cc12389010a92)) (q (w 0x19a43338b9f0b72 0x147c57686350c6e 0x2c8c48288fb106a 0x3ce1c4869d1146) (w 0x29ac43286111a91 0x30a22f9cb23120a 0x35743204aed81be 0x2bb447e832707e2))) (q (q (w 0x2ff428a803d1a12 0x17cc48085b309d6 0x3cc481855d14d6 0x2c8c48288fb106a) (w 0xe2447f8865031e 0x3ce46c88a311e6 0x1ad4151840f0a7d 0x29ac2f9c5e10d6e)) (q (w 0x2bb447e4ba18aba 0x21940c7864f0856 0x30a6479838911fe 0x15dc3048d350d25) (w 0xa941508d470d6e 0x193419d89f3079e 0x2e846148aed11fa 0x3cc484871d106a))))))) (q (q (q (q (q (q (w 0x228c46c8b23120a 0x23cc1c488ff031e 0x8e43b340f390ca 0x2e861db8bae9647) (w 0x10125d7c8350675 0x13c43204c2988ee 0x352607a841a9a6b 0x2f4c381831b0691)) (q (w 0x357606689d48693 0x19745074d778f12 0x35ee1e784029af3 0xc844454d7d889e) (w 0x35e632d8d789aff 0x360601d835f0665 0x360e37c86f100c1 0x2ff46b7cd6f0a29))) (q (q (w 0x13ac1b085ad1b0b 0x2b8c24a84ca9b0f 0x27e42654d898f8a 0x35966b287c89b17) (w 0x35c47e8a6d1109 0x109c6a780cd01be 0x23fc45188d910ca 0x1b2c482864b1212)) (q (w 0xe2447980f30d7e 0xe265108c9881e7 0x132a6c6c9e916ad 0x73c1544d8f8762) (w 0x6f447b4d918516 0x150c6ad4d938376 0x1e0c39d88a304da 0x356e3b987850ee2)))) (q (q (q (w 0xc026cac44f0cfd 0x4044458d979806 0x32d414e829501b6 0x366640987770ebe) (w 0x23fc36886e31209 0x29543ad86eb097e 0x20cc6cc867f053a 0x241c32988f911ea)) (q (w 0x155c69c4d9b81e6 0x9b46cd81030202 0x109c47f86d1120a 0x23cc43288d91146) (w 0x1b1c21388fe8203 0x40643281011212 0x151432185d11625 0x19ec40484c28207))) (q (q (w 0x2c4e22784029013 0x1f442a98b7f19ed 0x2a6446c880d1146 0x163c36389090ca6) (w 0x2eda6cdc0f3120e 0x2ae45dbc76f0c56 0x2364451826d060a 0x63c07989070b1e)) (q (w 0x366e4328d9b11fe 0x358e3c285571ac5 0x1dc43b9873b0f06 0x63c451826d060a) (w 0x240432488650202 0x1cec3714d9d9b36 0x228c4328d9f8ee2 0x145c6c988be9b43))))) (q (q (q (q (w 0x13bc68085830b2e 0x3a447b85571a9a 0x9b41e78a0901d6 0x161c22a8cc891ef) (w 0x353654c867f1962 0x1d7c14e4d938ca6 0x37c5b78d929b47 0x5dc44288f711fa)) (q (w 0x242446c88a31b42 0x367447f86c7085a 0x23e43248d9b1202 0x3cc483883311ea) (w 0x154456f48f790ca 0x23dc4794d938b1e 0x34ee69d87be91ef 0xd8427986770c81))) (q (q (w 0xf1c5874d9b86be 0x203440887a31a26 0x367622e80df0cfe 0x131a6d0cd131021) (w 0xd2c6638cb50756 0x158c3bb87830f8a 0x204c4068811066e 0xc5c33f8c01173e)) (q (w 0x2214227838b08f2 0x33406b8405080e 0x23ec41988f511f2 0x367447e83cf00ba) (w 0x23fc0c789090ca6 0xeae4c6829c8697 0xd2c419c10f0e2a 0x228c46c805d0697)))) (q (q (q (w 0x241c36281010c96 0x1b4447f818f01e6 0x23dc48288f310ca 0x23d60c289c28203) (w 0x23de1808ac50219 0x19fa47cc9e91685 0x173c50749c393ee 0x195433e49f78baa)) (q (w 0x97c4978a0f1b3b 0x36762c38d9c9b4b 0xb846d3c2e3141d 0x297e52f829c9b53) (w 0x33ea6d5c55303b5 0x2dd267dc505151e 0x194c2e886a5175e 0x240c32180f3120e))) (q (q (w 0x30744824baf93d2 0x228c30889010abe 0x330a6d6c86511e6 0x36b43274cc38aa6) (w 0x10b447f4dad8202 0x162c3c74daf88ba 0x2ed43148b369b63 0x2cde06f8a850cfe)) (q (w 0x20343af87a31465 0x37c59b8db39026 0x3cc4838daf166f 0x36b64328dad083e) (w 0x181a56ecadd0d05 0x356c3c289010b1e 0x3cc48383050ee6 0x24026adc18f0a86)))))) (q (q (q (q (q (w 0xec45958d5b1ac6 0x1cec3b9805d084e 0x63c18287710f06 0x163c54e4d5b84da) (w 0x228c6ad8864953b 0x2dfc14a4d5b91e6 0x26346d7c7cf1ac7 0x36d62c78b2b0e72)) (q (w 0x222c6dbc0cf052d 0x36e637d86df0dae 0xa546ddc0db1115 0x2c5c47e4dbd853a) (w 0x10126dfc1011b5a 0x131c6e0c0cd089e 0x1c5c4c687c1053a 0x3d424a810d0e2a))) (q (q (w 0x10ac1e789f313a6 0x1746df855d0676 0x109c479818f106a 0x36fe6d688fd120a) (w 0x370e06b81831065 0x274c2528dbf11fd 0xcec2ad89009b7f 0x129402e8ae31b6a)) (q (w 0x20d46ad826d11fe 0x23cc43280f3120e 0x10ac32785431146 0x37166d688fd0202) (w 0x24142ae833b1b7d 0x228c215864f1b8a 0x36b447e8865106a 0x3ac1994dbf8202)))) (q (q (q (w 0x22142408a090806 0x37160ba81831a1a 0x22124e7c9cf0539 0x273c06680d71412) (w 0xf3c4f980f51b8a 0x23cc217864f0abe 0x20d419d886500ba 0x20d60808dad11fa)) (q (w 0x3cc4838dbf0695 0x109c479818f00ba 0x10ac432883511fe 0x2c5a1a5cdad11fa) (w 0x36b447e834b0aba 0x1cdc0f0434b8202 0x240450983cf175e 0x10bc2ab805d1b6a))) (q (q (w 0x24146ad826d11fe 0x36b447e88650696 0x23cc6df89090202 0x3ce45180f3120e) (w 0x2362080c26515b9 0x64418240f381e6 0x2a3c1f0434b84d6 0xf9a1f0c555063a)) (q (w 0x114c3c748359332 0x240633f867d06fa 0x114c482c6570cfd 0x2ebe4d58738951f) (w 0x1eae5ef85d10f55 0xd4a6adc0cd020d 0x283a5eec60717ba 0x37436b4dad88aa))))) (q (q (q (q (w 0x1b4456c4dbf81a2 0x108c22e84c69b8b 0x370433f4dc7831e 0x33fc0864dc1852e) (w 0x181c3c287189b93 0x372e0c6826f021a 0x373622984610ef1 0x24be1388595125d)) (q (w 0x10cc1be85650f21 0x373e33f8b430d4e 0x1eaa6e8c7d31531 0x1edc24f4dd38a8a) (w 0x375e363864e9bab 0x19f26ecc18f0609 0x280a6edc6550b1a 0x15645304a03879e))) (q (q (w 0x1774278853a94c3 0x123c2dc86989bbb 0x37862ac8a569bbf 0x378e14a862f0a01) (w 0x14a2523c6c1148d 0x10526f2c2350462 0x58c36f4de7894a 0x8cc26684c70136)) (q (w 0xc5c51c829c9bd3 0x28e62028403019a 0xc5c0668b7d0a01 0x19f25bec403080a) (w 0x37ae2ce82950c56 0x19f422c846b1b61 0x18ac1418a850db2 0xa7414a80d301c2)))) (q (q (q (w 0x241622c89049b63 0x13f2272c4e309c9 0x19f26f6c3eb0c5a 0x36da6f7c6550b16) (w 0x4c0764db7850a 0x93c0dc4df18036 0x19d464e424f8496 0x109c0874df38cd6)) (q (w 0x5945584df580ba 0x10a423f8d109563 0x113c59c4df7879e 0x2e6a6fdcc8f1bf3) (w 0x18ac340488f911e 0x2e6e4c689ab052a 0x1fac4cc87cf0f4d 0x37f618e85510c0a))) (q (q (w 0x270a6ffc6531669 0x35c4384e0188ca 0x3ec1884e0381c6 0x3c00c81c29c0b) (w 0x382630889689c0f 0x21cc4ae8e0b9162 0x383e14583109c1b 0x26444db880d1721)) (q (w 0x117433f4b918eba 0x128c33786b89c23 0x38560c78df49c27 0x385e185830707d9) (w 0x38661d383a50d69 0x13fa69dcd3b098d 0x163c70dc4e10a8a 0x387e2f186b69c3b)))))))) (q (q (q (q (q (q (q (w 0x246a710c6d11235 0x2472711c91f0d8a 0x1f2a712c91b0d96 0x3872713c28b051a) (w 0x232a714c58f1ba2 0x235a715c91304d2 0x258a716c8d50d7e 0x260a717c9650d96)) (q (w 0x270a718c9810d7e 0x1b2c4b64e33889e 0x163c6804e3592de 0x194c2c78dd29c6f) (w 0x38e60c4885c9ba7 0x34ee0c4845f1a75 0x190c17085d90d4d 0x38ee2cb8a988bb3))) (q (q (w 0x2b3a71ec5830a29 0xb2a71fc3171332 0x15dc3204e418af6 0x10141c583329c87) (w 0x1f4c3414e45880e 0xc5c22784fd1c8f 0x4a724c407080a 0x212a725c48b08f2)) (q (w 0x26ac5a9484b8242 0x391c5684b539332 0x113c6734e4788ba 0x178420786b49c9b) (w 0xa6c46d4b419682 0x19c417786b69c9f 0xc6c19089949ca3 0x39566f789009ca7)))) (q (q (q (w 0x53272bc42b10e1 0x133272cc2cd0242 0x10721d9c3b30322 0x2b4a72dc3d701f6) (w 0x61422f89f501b2 0xd7c21f8d1093eb 0x386a72ecae31802 0x2fc18a4e5f8b26)) (q (w 0x398620184050076 0x9441b0856f1b09 0x38026c2c4eb0a72 0x36042014e63830a) (w 0x10ac1e78a031802 0x36045f084029b03 0xd225f0c42b079e 0x13342e785d5031a))) (q (q (w 0x1e0c3c287c50bfa 0x203440788110936 0x194c2c7867b1012 0xd262a883b1084e) (w 0x202633385ad0d29 0x329e34d8ca70d2d 0x49a6c0c43f1801 0xb140568395026e)) (q (w 0xc4108820f042a 0xc6033800f007a 0x19e270854709fd 0x100c26a83850789) (w 0x83e2c78cfa826f 0x108c10ac45d166d 0x7400d8798878b 0xc8428044d592b6))))) (q (q (q (q (w 0x11c423e801c9ccb 0x39a65e386969ccf 0x282a735c1f90591 0x1fdc3e64a0b819a) (w 0x39b639e82948f9b 0x76a516c6cb1459 0x74a737c54d04da 0x4c26a4e718362)) (q (w 0x4843cc44d592b6 0xb340a7814900de 0x2e2e0dd8b8a9ce7 0x37ca19dc04d0675) (w 0x23ec5cf4df38ce6 0x1e4e4648792973f 0x24aa49fc4f1127d 0x31b4642492b8cda))) (q (q (w 0x32162d68c8a98db 0x3782644c5b11911 0x388448a4c8b8b66 0x1fe03c807e9bc3) (w 0x1c0a5e6cc891799 0x19746274703808e 0x2c062758b00989f 0x2e2a568c54715a1)) (q (w 0x195c66f4b8b8b5e 0x348e0268d2299bf 0x332a493c28f124d 0x254465c4ccb911a) (w 0x32ee4ac8cba9973 0x33aa693c2cd1a4d 0x153454e4ceb8ab2 0x27d621289f4953b)))) (q (q (q (w 0x2f4a730c63b1cc1 0x198c22b4bd3873a 0x27be32189ee88af 0x27da5d0c3991741) (w 0x151c723439f873e 0x391e1838e5293ef 0x2de2634c55318d1 0x319c6f44b798c52)) (q (w 0x1fce2ab87f29bd3 0x372a63bc39d18ed 0x385c67843b7876e 0xcfe2a5833e99e3) (w 0x2e7a6d2c2711b49 0x372e338866d0cde 0x353a500c3cf1401 0xf245bc4d4f884e))) (q (q (w 0x91e2da824696f3 0x31da6dac5531b69 0x15c1db4c7798be 0x1c7423b8692876f) (w 0x394e68285149c2f 0x243273ac63b0a29 0x184443d490d824a 0x16ac2ee85809cef)) (q (w 0x4940a64e7983f2 0x16f42d58c9c9cf7 0x39fe522833a9cfb 0x25dc45c8e7711dd) (w 0x27cc4b2864f0abe 0x178c30a4e7f9cfe 0x3a0e30889769d03 0x1d6c14e4e8592ca)))))) (q (q (q (q (q (w 0x30042bb86b69d0f 0xe2c21f8481193a 0x35c6828a651136 0x29964e983cf019a) (w 0x3274008848b01d9 0x100c2bb843f09ee 0x160c18b8619080e 0x784603850104ae)) (q (w 0x299474386eb1342 0x1744be84e10c82 0x18444b289d3079e 0x12ba2bbc97710f6) (w 0x100c3588c9d08fa 0x160c18b86191a16 0x784603850104ae 0x112427086eb1342))) (q (q (w 0x3cc4168df28d63 0x1d6c7438a9f019a 0xf3c4e985770d62 0x3ec15282a112ca) (w 0x21ec308805d01fa 0x25f419d85431cfe 0x22e42af89770aba 0x63c26245778c9e)) (q (w 0x113c267896f084e 0x1f0c74380cd080a 0x1ac61d48495079e 0x300464e866d0d6d) (w 0x100c267843f070e 0x1ac44d08501062e 0x15dc152891d0c1e 0x18444b283cf13a6)))) (q (q (q (w 0xcec2a18e7f10f6 0x15744be84e11172 0x23bc327855f12ee 0x10147258e44899f) (w 0x183e5738ae48aef 0xe52358c5cf18ed 0x64a3e1c5c3077a 0x169c64e41938e5e)) (q (w 0x36ec72a472f8b6a 0x26344d5829d052a 0x342e02e810c94cb 0x114c5074dbb884e) (w 0x19fc73fc59b1c97 0x3a1e3298def1532 0x2b1c018c3bf0061 0x7d440b87f10b7a))) (q (q (w 0x1fec69282c3024a 0x5445b682cd058a 0x1d9c13f88910ce2 0x2a7c14a8e0311fa) (w 0x250c4a08841053a 0x1fc2744c96705b2 0x1df40fa88170062 0x1fec69282c3024a)) (q (w 0x19c41668b6d058a 0x54416e88fd0512 0x11942298891141e 0x19f433f85830b36) (w 0x3a244c8880d1bde 0x9b413089631196 0x376465a825704b6 0x25044208a650ede))))) (q (q (q (q (w 0x259c16c89251286 0x7e4018880a902f 0x4c2018c1f31436 0x1fc2744c4651c06) (w 0xc60fa8e070062 0x202c01885bd158d 0x2dac16182c5024a 0xa247448891059a)) (q (w 0xc616c815102b6 0x166c0a8c4610d05 0x232c0188a0f1d13 0x96c136826112c6) (w 0x20346ec8cb504ae 0x1d744c8872b0ee2 0x195432b829511fa 0x210431586510cb2))) (q (q (w 0x13e40c789251282 0x23f63af8dbc8063 0x32d436f8e871026 0x205c3b782e105c6) (w 0x2504420803114ca 0x6dc7304031924a 0x19d44ec843f0596 0x2b8c6008049152a)) (q (w 0x205e14483cf13e6 0x23e664c88f90ed9 0x1c3e37f870f01f1 0x1e32745c5a90d29) (w 0x49416245758aea 0x26f2746c6750f1b 0x169c28b49bd8cb2 0x20ee339883a9d1f)))) (q (q (q (w 0x782519c9991465 0x19b45b14e918e82 0x3a4e31a86b896c7 0x3a560c680570219) (w 0x3a5e35482410d49 0x52a74cc1e70db1 0x7f441d4e9b824a 0x3a7e19d841c9d3b)) (q (w 0xfa2750c0cd1405 0x1bb434b4ea3878e 0x17445174ea5890e 0x1cc639881ca9d4f) (w 0x3aa6137825d17a5 0x33025e5c0d11795 0x37c1f44cc181ba 0x19d44548a6e9d57))) (q (q (w 0x222a537c2cd024a 0x2a1414b4ead81c2 0xb52757c98d1356 0x3ac634b86930b82) (w 0x3ace4bc86c512e9 0x3ad648f86c71229 0x235a75bc61f0cf9 0xe4434b4eb98d8e)) (q (w 0x1afc3328ebb8d2a 0x35c0c18a549d7b 0x15542c78d6a9d7f 0x219c48e8917114a) (w 0x163c2824d6b9236 0x3b0414e88e89d83 0x1b8a761c98d0f9e 0xa72761cec30e72))))))) (q (q (q (q (q (q (w 0x3b0c476805d1832 0x21d410788789d87 0x25d2761cec310c6 0x3b0c762c5570aaa) (w 0x3b1e4d1829c9d87 0x22cc45b85511d82 0x2df2761cec31142 0x1b8c39c898d0f9e)) (q (w 0x23bc4bb89811d8a 0x35ac76188b910f6 0xc9c114825716f6 0x3342018317071a) (w 0x20b42458071023e 0x1f9449382c10cd6 0x5c0088a6f059a 0xaf43204ec383ea))) (q (q (w 0x8a40d78a350296 0xe341c5838f160e 0xa3c00b80110666 0x7215ec1f5059a) (w 0x100c24581391076 0x29bc1668e45057a 0x3b0c0fa80170022 0x122c2d7801c857b)) (q (w 0x13bc0dd84030a36 0x8ac0b789c4946b 0xc9c00e85af1076 0x6ec277824f146a) (w 0xb341478ec3057a 0x7d400b801114de 0x22dc2a288b4849f 0x154c4bd42bd9166)))) (q (q (q (w 0x15344ba49c58a92 0xaf615e89c512e6 0x20024e2c5c30039 0x72400c2290b7a) (w 0x1fea51ac5c50b62 0x1c4034801d0ce6 0x3b0e00b801114de 0x22ca4e2c5af1389)) (q (w 0x3b262fa8ec50aa2 0x3b2e1e7842b049d 0x3b3645d8e1510f9 0x218c47682631141) (w 0x22c4136896c9d9f 0x364e1d88d929da3 0x2b260dd85c31591 0x445378b7b1001))) (q (q (w 0xb240b78ec3002e 0xa3c0fa82cd0586 0xbfc5cd876e9da7 0x23b413688a09737) (w 0x3b5e13689809dab 0x2a744bc865317bd 0x1db43b789e90f9e 0x27141154a9d992a)) (q (w 0x38a445a4ed98376 0x22cc45c88b71176 0x1f3c70e89169db7 0x2f7c3d5881904da) (w 0x19ac50247ab8ca6 0x1eac54e891e9c3b 0x3b7624583948f57 0x38da76fca7b0451))))) (q (q (q (q (w 0x2dec45b8ee18ba2 0x26bc17f4ee384ae 0x2aea4d7c9830ca6 0x32543b787cf1356) (w 0x30e46014ee58aa6 0x25d43358ed29dcf 0x7d47618ed912ee 0xb3400b801114de)) (q (w 0x3ba651a8e7c9da7 0x3bae4ae861110e5 0x12e475589251329 0x181424b80410b22) (w 0x7846328c6f0bfe 0x1cec3c286ab1b6e 0x1dcc4f4898d1332 0x2e1c3b6876f0ee2))) (q (q (w 0x20d43f544b98aa6 0x21c42108d67063a 0x2bda25cceeb0972 0x218c47288e7063a) (w 0x37c6fe44b98972 0x22bc45884210762 0x12e625c885f1142 0x257c4b48bf31165)) (q (w 0x184443e483590ea 0x12e447888bb12ce 0x1abc32083c7106a 0x158c2c085cb0d2a) (w 0x113c243848f003a 0x445378ed90346 0xb6412b81af1d96 0x19ac115828f0586)))) (q (q (q (w 0x7d400b8ec30452 0xb343358699059a 0x1abe30888788973 0x3b4c4b188ed116e) (w 0x184443348359d96 0x245c5c3c91315ef 0x20d425c88db114a 0x3b2c0088a6f1db2)) (q (w 0x7d400b8ec3059a 0x3b2c73b89648973 0x29bc41aced912ee 0x22e447780170022) (w 0x12e41668ec303ea 0x17c642985f08973 0x40c61b833716e9 0x6e2081c7d913d2))) (q (q (w 0x3a9c6034b75839e 0x20d445c4c658aa6 0x7d41668ec311de 0x4453784b9146a) (w 0x36343aa44b9802e 0x36364358b7a906b 0xb3425c8ee90452 0x7d400b801114de)) (q (w 0xb346c644b99d86 0x28f26c6c1f5002e 0x1abc4764dfd889e 0xc746b54e7792c6) (w 0x1f4427f4d6b9226 0x33dc769c80d0c5e 0xb643f286510cfa 0x95c33c8d6b1dca)))))) (q (q (q (q (q (w 0x8a473b85530b1e 0x3b3a6b5c1f51db2 0x35ac47282570c1e 0x8a46c68e770b1e) (w 0x29bc0fa8ec30972 0x3b2c16680170022 0x1d0437188629ad7 0x236c4728ae50fae)) (q (w 0x18bc3e88ede9b1b 0x194433e8cf7101a 0x7d477282d90fca 0x36345c38e778aa6) (w 0x8745c3c583059a 0x3b0c76584b91ad6 0x108c6d9867a9b1b 0x53a6d9c0df08ba))) (q (q (w 0x3b0c765801901e2 0x28fa76fc2cd0022 0x28fe45988af063a 0x363448b826d1735) (w 0x445378ec31db2 0x6e416684b9002e 0xa3c0fa84f3039e 0x25d435789629737)) (q (w 0x160c51f8b9b9736 0x12e449382d9089e 0x3b7c1c988011d96 0x7d47618ed90452) (w 0xb3400b801114de 0x23b45c388a0947f 0x7d4166822911d2 0x113c2c18b9a9dd3)))) (q (q (q (w 0xe4c49382d90452 0x3b2c25c88011dd2 0x4453781f51db2 0x2e6e76182cd002e) (w 0x2e6c45780df10bd 0x12e476f8ee9147e 0x3b0c76c88011d96 0x5c0088a6f03ea)) (q (w 0x37445724a3f859a 0x22cc45788b71176 0x2e6e576887495cb 0x2b945cd8b870d5d) (w 0x214c11485831dd2 0x257a357c2cd03ea 0x1abc48989631cee 0x160c4298ee915ca))) (q (q (w 0x5d40fa82cd0452 0x3b0c76c8801147e 0x3b2c00b801114de 0x1abe0fa82cd0972) (w 0x325251fc84315c9 0x21d24ebc65313ae 0x25d44af8917183a 0x214c25c8a3f1ad6)) (q (w 0x445378ec31db2 0x73c0dc821d1d96 0x1abc5bd828f09e6 0xb340fa886b002e) (w 0x23b46c688a0843b 0x3b0c76c821d11d2 0x73c0dc801114de 0x1abc5bd828f09e6))))) (q (q (q (q (w 0xb340fa886b002e 0x26844068aba843b 0x25ca357c75b1322 0x214c51fc7ab1dca) (w 0xb6476c821d057a 0xb3476181f5124e 0x29bc00e85ab0b06 0x2aee25c80170022)) (q (w 0x19e40fa88531db5 0x3b6425c8abb043a 0x16ac1668ec303ea 0x5c0088a6f003a) (w 0x260c4068a989577 0x25ec60388530fa2 0x3b644ba8583043a 0x3b0c0fa88b70972))) (q (q (w 0x742d58abb059a 0x2aee00b801114de 0x29bc00e85ab1235 0x2b9655d80170022) (w 0x87448c88530f55 0x12e40fa8ec31db2 0x44537892705b2 0x2aec2c182cd002e)) (q (w 0x154c48b4b8795ca 0x29bc0fa8ec31db2 0x2e1c16680170022 0x2aec4528abb15ca) (w 0x91410e85f09577 0x2aec114858116f6 0x13d441d8673023e 0x7d4761801d124e)))) (w 0xb3400b801114de 0x28fc2c78972848b 0x16062fa82bd153a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1080952980809744496),(24,35227077439593934576872123788106735641),(47,11068532857727250309137),(51,195720318345317),(59,14942214005766452543494),(63,9224218816401005355167),(78,128451320029296518781566984),(94,129660319644891343849947155),(119,14228357269),(121,1523770),(124,152834129715218),(128,309519165960714326864380141609),(129,1022603762192187832230591914085),(137,85837127659277656353087508),(155,4868335444997579851770027908006032),(168,1711436585126076493),(182,119859250946199),(187,11806425149668885504025),(192,84628054184644544429195281),(201,1947304454500553425822304321011718),(202,1947304459941199242945950717706246),(206,15033704604),(208,77380587593332633129042108),(213,584378427639960483573290868876),(224,15302230181),(226,169330495365145),(229,1324114368627269666),(233,126455515504802),(256,128654404575399),(257,191583502366884301248551732599959229192817736848343172),(263,4612194982366663966773),(266,4612122915975459151897),(267,71636086715060426458071173),(270,8523323606392999534749),(290,7600977395508267212957),(291,633902075796044842000960995533),(294,131403183644834),(295,534854480019739113057173135517),(296,76775645036654204836135110),(305,1333127615330197529),(314,2271823013599736708748040867020806),(329,26598323611591230288461832),(350,131956832239721),(352,855787295844155546),(355,77380661380308928101400766),(377,9408767324131020636294),(380,1144019321196101777),(391,887298196832829572),(392,109412279795844),(393,950348591616016516),(394,1022406185653944452),(407,125358554316997),(408,116561924366468),(409,125358017388676),(410,125358554259588),(412,21878325319),(413,1884359),(415,436942167531607477750835681921352677400596),(420,172884213875435734259517426036511363768326),(421,1441205211434917905),(428,14942340130748496445506),(430,923326993851793540),(435,986377388634980484),(436,1058434982672908420),(438,128657491853447),(449,128452353245149422426816524),(452,29318849481636657039089684),(457,8154384221869138354346),(463,2576145827663652890332513010057222),(469,27984830484),(473,12986944727638820266001),(475,2292179711696774774715384676401169),(476,12396716473473078755344),(481,123159329734800),(482,563003285439946777),(486,1787978535727161362),(496,4612140935321770958889),(542,124826092304153396034289690),(544,121510733480134),(546,8154447273364238590130),(555,1022641234502095135462077472788),(590,1576312652513886238),(591,1576329145188302878),(599,1144037465621479582),(604,7600900826617349382268),(606,990908478737612924),(615,1153060059246952572),(618,1144042962843959422),(626,2048768509300306193827614299308036),(628,14647192232167689969698),(635,1053968771944571042),(694,124826092376219787239112746),(696,1878047777414856729),(698,8744815141316982169778),(699,579424855127228824541451231380),(704,628943061603879330518047113257),(706,1603343596932366437),(748,14093884496543895527471),(749,277332120402588647808542720046),(757,1144046262788374758),(758,1080995317913796782),(759,1144046262788374702),(761,77380661420846272617439449),(775,1337631218984591445),(776,454910295165706265),(781,1153054011328946352),(793,15938536383717355175986),(802,218261514805350),(853,1720444884026638398),(854,12545173125541533229081),(855,1391681011582828645),(856,3791299567797927892603626615720621902578024468),(874,1139539913710731452),(875,14499438098204019703812),(876,14647012050793696116740),(877,1582191371073917402547305542893572),(878,14794766178158820032578),(879,14610172612439680614406),(880,3318039),(881,1333127616471048217),(882,15089787958356128956422),(883,139105066459262),(884,11400650846886532259932),(885,3481897),(886,139105066270805),(887,3547417),(889,1582216129875072045033178003456004),(891,3350797),(892,14351918195407746891782),(893,14462598659850004201478),(894,129661279064764051601522700),(895,14794640053176776130566),(896,126035018195834416413818922),(897,459406197741830160),(898,219910782247014),(899,3481929),(900,3252501),(901,19948530537359028045004804),(902,3252503),(903,23575750718060684598444038),(904,990912329042010260),(907,3449113),(909,3514649),(910,140754468954238),(911,3219739),(914,28683330126454147512456834814838538996538088325138),(915,3416349),(917,3514653),(918,3547421),(919,9298244510967307911292),(920,1765467132109578274),(921,3252519),(925,3449129),(926,2531625),(928,3547433),(929,3219755),(932,3416365),(934,3481901),(935,3547437),(936,11252865191024542220294),(937,693330445591047259326460870664),(939,5152197557981082816339049771278437),(940,169883070341212),(943,3547445),(944,3383611),(945,3547451),(947,311984466277949301900057903110),(949,113810326306948),(955,3547457),(956,14499618272979467206722),(957,3252551),(958,71333523232275341860118673),(961,3449161),(962,3481969),(963,3514697),(965,14352044320389790793794),(966,75565944255605904046964893),(967,14610298737421724516418),(968,2150173130585465956269840052797468),(969,1053962173263740972),(970,15053020595190753755202),(971,89070240825384),(972,1144003375592931454),(975,9335119983066211024996),(976,468421094987210760),(977,3449173),(979,881516070503235678486194061332),(981,5152296577768539734651717168906281),(988,1035916984536039526),(993,567044548187548226914440323212),(994,3514721),(995,89070240825396),(997,89070240825408),(998,13171524772660922433586),(999,3416421),(1000,3449189),(1001,3121509),(1004,3383655),(1006,89070240825368),(1007,1134996176338190460),(1008,13466600604851732316226),(1010,9224227824150619988131),(1011,208915733127260),(1015,1008895386771816544),(1016,954852191243370580),(1017,279807697917586527088516792345),(1019,15237560108916392214578),(1020,563009331009069076),(1021,75565464626740940365758598),(1022,9445872497403911209004),(1023,8043699253277296517184),(1024,596752992993627621658314752140),(1025,463041867043928677747883294852),(1026,544758000333823975430472908932),(1028,1153060608600219836),(1029,1053962173800874068),(1034,38387896287281848531796016),(1035,76775054659768605262463163),(1042,990909029164671124),(1046,1130522268021661844),(1049,3246865665346995650568),(1050,11401164267690621059134),(1057,1080989263283986472),(1061,7859155234852317593747),(1065,140200350539946),(1077,846779545692659869),(1093,14647012061241271173124),(1095,1053962173263609884),(1108,986391134744920196),(1122,140200283291802),(1135,1126029114828538034),(1146,106390084249006641569308697),(1147,26598766387492194846162952),(1148,314474553264218049226805329945),(1150,15976668333171978477574),(1152,980563363679120083354257047618),(1154,208915598630941),(1158,8191345281055680061597),(1169,539804124335263322627856769171),(1173,1148547663124029610),(1175,20771479616322655426023469252228661254),(1177,554626153516774707917492453380),(1179,1130524467246309524),(1181,85838345315541998721253396),(1183,1148547113166889158),(1219,1441214007528112173),(1220,8301962670360853979270),(1221,584365431650461100515561529484),(1222,3416373),(1223,208915598770235),(1224,3449141),(1225,9445872513899808170197),(1226,2150158270771006118228631549427716),(1227,77380587570812985590685902),(1228,3416405),(1229,1148522921024913564),(1230,139105067114622),(1231,122060489146518),(1232,3481957),(1233,2924853),(1234,1391671665465532514),(1235,2629929),(1236,1053968771944571045),(1237,3416445),(1238,3121473),(1239,628946080118340529566788337712),(1240,37783433305407044301864985),(1241,209461327675424),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,209460522270740),(1246,4612172457768638652436),(1247,1153045214564942032),(1248,1085493419445690532),(1249,37783433305411993916342304),(1250,8744788135113588580515),(1251,1711436586065502237),(1252,2793781),(1253,208923115102330),(1254,2793753),(1255,1955499000746660233224),(1256,11400484168065083408392),(1257,122060287942854),(1258,238047824592916),(1259,314474553264290115616936280105),(1260,1126024166355148978),(1261,1711436586065731685),(1262,9335178530960543547549),(1263,1071984270167023782),(1264,137454121820338),(1265,37783433377475084706750505),(1266,1126024165952209043),(1267,1139534964633067698),(1268,3383679),(1269,106389051217824416216391709),(1270,3137905),(1271,314473646385435442063478226985),(1272,14056927951404959334448),(1273,118761551610006),(1274,3726679198787797491737),(1275,4612172463818771538005),(1276,2892097),(1277,11843246596168608317472),(1278,117112082825364),(1279,4612172457769041264672),(1280,139103322153108),(1281,14765695124),(1282,9445872513898264363165),(1283,140753663467736),(1284,8302007727800892760212),(1285,972894631593811989),(1286,118761551200325),(1287,2150158270771006118235229424582662),(1288,1004422574141300882),(1289,140752992379096),(1290,4685968426419525935152),(1291,1157541660923265108),(1292,7859114700806403817619),(1293,954858789118541908),(1294,1022438076189417668),(1295,2629941),(1296,176475173437460),(1297,19647332203721135336194068),(1298,9445872513899338105005),(1299,2531629),(1300,2318615),(1301,10330613552983138574356),(1302,1139548160852983981),(1303,13171484235866900856880),(1304,4612235516958776598540),(1305,126041880303554046481309716),(1306,9335119974269313196195),(1307,32644723808797624140898324),(1308,544758907139085299434449027125),(1309,31435797993673398306619412),(1310,1607853794636169308),(1311,42207654384918359864340351144488845353),(1312,208915598639163),(1313,1711437685778587693),(1314,140753663484120),(1315,1148557009375518910),(1316,633897844112891251292042657904),(1317,1153061709319864540),(1318,1153060609606656197),(1319,77379554481080115716653200),(1320,1153060609605869661),(1321,21542379540),(1322,292763116058705940),(1323,1062977070912282820),(1324,169878908960800),(1325,5071112489035516588560464538108038),(1326,140204712984792),(1327,3247009808025748152340),(1328,1148550411634647238),(1329,12987016787981905428505),(1330,69288544883577094875511660243599958022),(1331,742854090684827965437199532044),(1332,9445872513898734117021),(1333,139104396042456),(1334,1139529467276009620),(1335,66195588485396870957416580),(1336,1153061709118447806),(1337,1148557009979449534),(1338,1139541005369638976),(1339,1148557009979408572),(1340,1126003273486426285),(1341,1603411766451937378),(1342,1351210183560634380),(1343,111225861386506744800010320),(1344,9224218816401005338781),(1345,111225344855152482161532973),(1346,208915598639155),(1347,9335178533710127923373),(1348,37783433282890696774795284),(1349,23958298674),(1350,3837377684774584754226),(1351,208915598680155),(1352,1720444882952634419),(1353,11585127269531094761514),(1354,139653010940059),(1355,111225344855152482161369129),(1356,208915733127276),(1357,9445881507354093748384),(1359,20670013493),(1360,13577880060690558484528),(1361,1062978720246833348),(1362,1085496718383685828),(1363,990912329042010308),(1364,123709756735686),(1365,9408979020804519690448),(1366,106389051208817216625811481),(1367,8449599696438547857613),(1368,7600855791170697257094),(1369,995382389537726610),(1370,121506639339669),(1371,1139534415078654100),(1372,37783433354953237272592409),(1374,209461327675440),(1375,1603409567697117252),(1376,99136086609457797749088264),(1377,9335110950025413558412),(1378,2629913),(1379,71334187369106840803901597),(1380,8449626716386507464867),(1381,9445872497405053075629),(1382,84628386424216046014742548),(1383,102761941677051505598177305),(1384,1603340847884836949),(1385,12544240887016877957140),(1386,12544240887016878153757),(1387,10330559509787811454996),(1388,17181769953),(1389,1333157305902301225),(1390,37783101313563760603562032),(1391,37783433377477285340905520),(1392,12544240884268300673044),(1393,14899912902),(1395,2924841),(1396,2433305),(1397,2292162375698713508339665565024264),(1398,382835108136353817),(1399,11806488200064876650521),(1400,12987016787981905887264),(1401,1333122667527872537),(1402,11843278118066659557384),(1403,454910295904002089),(1404,1337604827618082848),(1405,31434469665959508711833608),(1406,1157564759190519904),(1407,10330613577173199724569),(1408,1085497268072390820),(1409,10921224649951651635208),(1410,1445712658212134920),(1411,71334187369105191335133341),(1412,1004422576154566802),(1413,77380513734289947086135456),(1414,12544339963460102823956),(1415,102763306790159455309414420),(1416,4685765761137155244052),(1417,972894631594852445),(1418,9335119958324179501084),(1419,17181769941),(1420,1715930838636208226),(1421,26598544986030913685192712),(1422,4612172464368527310899),(1423,2695477),(1424,120960574963908),(1425,311984466277949300250790461446),(1426,1139548159443697773),(1427,26598766324441800062976008),(1428,97866601717799),(1429,10920981453922506186760),(1430,29319587364910404303265800),(1431,16020111928430140967780360),(1432,118761551593620),(1433,26598323611591230556938248),(1434,1711436586065600541),(1435,4612100397977322299417),(1436,27808540860944495759736852),(1437,2941225),(1438,123709958013078),(1439,1126026914529951907),(1440,633902378359572665282064040153),(1441,14093884498194169839678),(1442,140203706269883),(1443,118761349890143),(1444,118761349439511),(1445,4612235508163019161620),(1446,4390739469092807680020),(1447,1071984270167023814),(1448,13577312604388730871856),(1449,15385147558010628513860),(1450,1148531167496110214),(1451,14094388902452215595070),(1452,56825896815999337094086801),(1453,4612235504314728464413),(1454,9445881521098995851454),(1455,9445881513952169935035),(1456,8892375604548789969060),(1457,1153061708514549950),(1458,38386973733881190879010836),(1459,1058450378654703789),(1460,8670825501388973645981),(1461,1058450378587480221),(1462,12752142471),(1463,25568911380),(1464,563017029805056020),(1465,1153061707172241598),(1466,8523413673437543301283),(1467,230905831440476),(1468,777511577077821967731574161436),(1469,8892258482369632387206),(1470,7221300456463084496801182784462901),(1471,1603340847951945779),(1472,8449410519962276364451),(1473,2398342471100536193044),(1474,11400637310795862392858),(1476,1148555359906414687),(1477,8671001142324062691491),(1478,118761350283287),(1479,141304223498304),(1480,11400650838089365364756),(1481,1153061709118160991),(1482,14093884494345543311407),(1483,2892073),(1484,12101573072442370629657),(1486,99136086609457797749088281),(1487,1053962173263855674),(1488,2292174757820739162940200003551238),(1489,139105066909720),(1490,1441187619047579689),(1491,14093884494344469569567),(1492,4169401056555820195865),(1493,119311239479380),(1494,12544222869320035377172),(1495,3121449),(1496,1153061708313157854),(1497,1603343596529557549),(1498,1387155418031472665),(1499,21542953013),(1500,21542379570),(1501,1603389776219381858),(1502,106389051190801168849281056),(1503,2695465),(1504,128657491853376),(1505,128657491853364),(1506,9445872508950931800116),(1507,141304223744064),(1508,257518127491175944729464569864),(1509,12544200349672429264915),(1510,9335119983066211024940),(1511,9335061426368336937056),(1512,84628386437713650757304337),(1513,2576128492272046993798200480104454),(1514,9445872508950931800237),(1515,1126015367510270115),(1516,1153061709117513791),(1517,139105066909760),(1518,279807093712944665198743388168),(1519,14093884496544566927422),(1520,6653259292454741722522255004205136),(1521,8620598555554103547119667207864368),(1522,33615953909756450349072306871418365109981552033798),(1523,980486898678258045296366977030),(1524,9445746397716004733009),(1525,27984879669),(1526,21542428725),(1527,4169256928722958065705),(1528,4685981937218206736425),(1529,34155733455305280453943321),(1530,14093884491596093202491),(1531,4685981958109330366512),(1532,123314344747336099095494722),(1533,1603338648727339093),(1534,129757876101284),(1535,12544222866021097381913),(1536,9371954915622247874758),(1537,119688341966159519812812806),(1538,1008892082800304153),(1539,1603340847884836905),(1540,34155733365226689427349524),(1541,1080995318115123374),(1542,10330856773201271357448),(1543,1139541013222342708),(1544,3726679198785180246041),(1545,1914087023015903300),(1546,56497625724535842859483891440925409293),(1547,1391674410486013977),(1548,1391669462683688968),(1549,128108473483328),(1550,4169347002364370165785),(1551,1261056275853246471),(1552,1333121018260430856),(1553,1914087019458666504),(1554,1391667813416247321),(1555,38387564029691549584793620),(1556,9335038908376978964628),(1557,3136212234048448495641),(1558,107606942186582413404217364),(1559,732917933800886108618957709320),(1560,31435797948646748888408089),(1561,3345258796717500485362797743522003450299809796),(1562,8412098138767811223577),(1563,14093884496544566927454),(1564,1787985130246430754),(1565,14563409960),(1566,279803767727964067984755073044),(1567,138553028739168),(1568,38386531012023421849829401),(1569,128657491853352),(1570,202864257794080),(1571,1044962122310926447),(1572,68628616122308218668019060971625799701),(1573,1860053724232704050),(1574,1720444884832141391),(1575,15237582615369187237914),(1576,12544213862120780636180),(1577,84628312650750550461325332),(1578,9335178527112722612397),(1579,1157564200911765568),(1580,1441187618846269481),(1581,693330445591038249378091515912),(1582,1441187618846138393),(1583,1531272257522393108),(1584,31058292583779672107377354354880662830898529665044),(1585,12544182333624451440660),(1586,38387564223370526038818857),(1587,1585320401054588960),(1588,10920981453923512868905),(1589,9224173766658688598148),(1590,1139541005369638956),(1591,1657386792259280944),(1592,1261056276323049479),(1593,106389051217826065685323808),(1594,11806488200064876781609),(1595,56494705102122083458993476406652141588),(1596,1441205211435089949),(1597,84628054292737532555853841),(1598,2150158270771006118239079124484100),(1599,94565583691817),(1600,1387155418434150425),(1601,139105066909748),(1602,1139541013222342768),(1603,1139541005369638964),(1604,1139541012483776624),(1605,1139543212379906244),(1606,9335119983066211024960),(1607,9445872513900143747292),(1608,1139514621183623192),(1609,8302034753247350358097),(1610,1441214007528112169),(1611,11806488226453558616105),(1612,1441205211435089945),(1613,14094316844858177667134),(1614,1135035763589218428),(1615,71334740861516989100040349),(1616,732932442903541899143124746281),(1617,1062975419295498403),(1618,980472087565787576298069237766),(1619,9445872502353862033448),(1620,425883413369146834369548369936),(1621,31060032041904160473561125012703293039438213578768),(1622,1603340847951945763),(1623,1531274456747122755),(1624,14020088513050473832525),(1625,1441187618107891729),(1626,1441187617638129681),(1627,554629177676250378731163729936),(1628,594245072691046850945888796688),(1629,628911625031406149845175746576),(1630,2271899778577775274351287710793772),(1631,144294678971646624732516993322805027389446),(1632,126034354072504369630355461),(1633,170159960854643537020378042922129953071110),(1634,130857454854307),(1635,1441221704109383721),(1636,435582533303392589543607963695420784451590),(1637,386269332112014665571836854288),(1638,1153061708514549982),(1639,13134568228071808999492),(1640,732949363142068957769720152072),(1641,96725650673923516201844767),(1642,1333126519576715305),(1643,2271823013599736699738092833210374),(1644,12986944727638819987479),(1645,12544182333623511449619),(1646,309521886043776919736875819033),(1647,562999987106652228),(1648,9445818463007429754991),(1649,309519165702428369790238531609),(1650,102763306790157805840179220),(1651,140202833838240),(1652,10330559522982555000857),(1653,77380661380308378211524798),(1654,217903139613466025860607934472),(1655,13134644787616005505069),(1656,462801633251041998659497548712663824072710),(1657,25568911410),(1658,563017030878797874),(1659,4612235519711112503346),(1660,37783433377478385121165392),(1661,4612172464368527114293),(1662,4612235514763310546989),(1663,2892057),(1664,38388006967750141965828144),(1665,9445881521098995515567),(1666,1022435876964696212),(1667,1148541614534860998),(1668,108313908920452),(1669,10330573020586693566486),(1670,77380144799408472895103136),(1671,125358017388693),(1672,8412706208291128754380),(1673,8701688573535722508650004925849620),(1674,35893415432397671581272404594857811988),(1675,9298208420038216753177),(1676,25942680003083386629978382538154258800297690316804),(1677,131957033566311),(1678,217903139613398485610763853829),(1679,4169347002363564761113),(1680,1878047778421514265),(1681,132506252411079),(1682,9224227824150619857043),(1683,623997344674162589130818617468),(1684,2398315446752919101445),(1685,25692072022796068251238425),(1686,176480005865580),(1687,3023169),(1688,187470289715220),(1689,1441205211435089951),(1690,1126029114962755762),(1691,9445872508951536042110),(1692,3837215527698396610568),(1693,240188780625134525141582323732),(1694,8671001134076987064454),(1695,2892105),(1696,1139548159779446972),(1697,1148557009979556030),(1698,1148557009979162735),(1699,1148557008368713906),(1700,122060287819799),(1701,11400637341584805478450),(1702,34714232178724923265044811028777711838697284116486),(1703,38387564173810035390095380),(1704,169328347684889),(1705,111225344864159682825420845),(1706,11843318662559813140528),(1707,14295810143),(1708,8707908163812835106949),(1709,10330847735215691055112),(1710,238054267068466),(1711,990908478737317921),(1712,16980443361),(1713,13135468948547038912565),(1714,194068164771872),(1715,13577312605487772336169),(1716,1950120764279955481),(1718,42540468498608193416901851415195287584),(1719,71335183677961896250146981),(1720,15827743286948584955924),(1721,10330613559581013680153),(1722,436878303664775193),(1723,180879662424114),(1724,2576170576490284032236265043787782),(1725,120960776315076),(1726,118761551593565),(1727,119989614149839496648482822),(1728,76775054691298201908691142),(1729,1582216129874555527191914881269764),(1730,76775645027646455691247814),(1731,9335110974768318030036),(1732,129665153358410437695766560),(1733,11843246596168339816480),(1735,12987016787982040104992),(1736,127006345027734),(1737,4612235519711112863792),(1738,208922041360506),(1739,980545229865414659283519406086),(1740,63307059385653185690730807592965316614),(1741,628949710806950531974747799715),(1742,208915598811243),(1743,1445717607155310617),(1744,7728132912560442328300536864120852),(1745,29058572308),(1746,517249969199395741771411336494911381028870),(1747,172881056492390895521514969161321307832326),(1748,21103644591356310488466182758950109190),(1749,10920981453922506186790),(1750,170158797617887948390144828080598986915846),(1751,15385971725539604209717),(1752,7708078258234493011926402763825158),(1753,37783433354953238614810649),(1754,37783101282010522712350728),(1755,169328347652115),(1756,419240837358325359305714266051415610802180),(1757,10330613552983339900950),(1758,14648101939498054787078),(1759,118780098020886115820675078),(1760,7708078285741688073339318464585778),(1761,3246919720087664664584),(1762,16175136993),(1763,106390084249006641368277017),(1764,13023797650400015990792),(1765,140204578537530),(1766,118781573940590636859768898),(1767,34897588905747242048526904359027362016118834708508),(1768,196271349407852),(1769,38388006967746293205024816),(1770,1801509126556827678),(1771,140203303641304),(1772,1441205211434975257),(1773,208915598762029),(1774,1085496718383702182),(1775,9335178533708785746077),(1776,141294761148480),(1777,13135468946347814060085),(1778,108203214755541699262816303),(1779,1148541614534836422),(1780,8032705742153564118512365650313222),(1781,14020912673430744506413),(1782,7221379650771543236786418746949652),(1783,208915598762085),(1784,8634058124478226071701),(1785,138002401026172),(1786,10330613552983339900948),(1787,1139536065151541452),(1788,66796398543516286644011028),(1789,348491185633606841777079522933271207231508),(1790,1607906571395743852),(1791,1711437685778554909),(1792,37783433305411993647448093),(1793,116551789551637),(1794,109412279836804),(1795,15302172819),(1796,68917036291771181866229785),(1797,8412724156710349348889),(1798,1026943874570649653),(1799,109413420646532),(1800,1711436586065600597),(1801,1153061707440677054),(1802,10330613566178083414036),(1803,9445872506202085826686),(1804,140754603163855),(1805,1603343596999467109),(1806,9445872493555621519517),(1807,9445881521099398168751),(1808,141302344581184),(1809,141295700803648),(1810,141295566585920),(1811,12013568064),(1812,572025879736934501),(1813,954857686586523697),(1814,1157519670690938924),(1815,1157541660789178452),(1816,1157557054086283376),(1817,66797763769219176452522016),(1818,1157548257858945120),(1819,38388006967750141697368112),(1820,702614872546091032),(1821,1711437685778685997),(1822,1044961022799544429),(1823,126037785108353634982600729),(1824,75566682328031935172329626),(1825,1126031314254446770),(1826,8412688192243149996164),(1827,262473817026211139639362863110),(1828,4381527900319562712592897033412706),(1829,170158797699037393845380075860786378047494),(1830,140202833346653),(1831,169329086054420),(1832,140754603065531),(1833,71335183677956398759051412),(1834,980563363679120080605477978178),(1835,14563311640),(1836,66497819940297229112336524),(1837,14899789971),(1838,76775202269751642232078534),(1839,1603343596663906349),(1840,68614657803417266240544902),(1841,37783433305411993647423513),(1842,1603338648727339013),(1843,8634089657922559262883),(1844,9335178522162772295744),(1845,75566534542408513138040986),(1846,19931766834),(1847,10920981455023158665254),(1848,126455515537575),(1849,5152276789468475225108085965226110),(1850,1062977070777917636),(1851,17174729597901706076285983847365585704884638228521),(1852,75566756115030772616224941),(1853,66499000599488434212601996),(1854,9298244510966569345148),(1855,1393944955634461183224634582716776889777782790),(1856,77380661380311127191584943),(1857,76170738909512336157253657),(1858,76170739305850543842598937),(1859,517250301749810843667535316035428029693958),(1860,1711436584656314445),(1861,9445872513900143796412),(1862,8080529691580627828893),(1863,8892389116999154548900),(1864,1950115816477630472),(1865,1153061707574919358),(1866,84628386437713650757320721),(1867,14093884496544902397999),(1868,982944340645534065972954054660),(1869,66499000599488434414002316),(1870,1058449279075770522),(1871,126458737082518),(1872,14765694997),(1873,12544736280227311427604),(1874,77380587521250845002809429),(1875,107901315382566514569568304),(1876,21103786607843360405955800021114101766),(1877,102762089264516544363667481),(1878,119988322805688494993874950),(1879,1878069770264682516),(1880,77380587633863379903791260),(1881,1157550457016418404),(1882,141295700672576),(1883,208915598860396),(1884,1157548810836099116),(1885,1153060609606656188),(1886,140204712763580),(1887,292763116058681369),(1888,13134644792564009181252),(1889,7600900826617349382285),(1890,131956697014313),(1891,23958298644),(1892,15301746793),(1893,7859240819739455676573),(1894,10331320664858443653140),(1895,162743827464240),(1896,1080987062314213425),(1897,1715930838636208179),(1898,131945757835313),(1899,9298239945234266333225),(1900,567042432050778493411266945164),(1901,9372081028507381825576),(1902,71334482607099957166186636),(1904,38388006967746843095375920),(1905,280422083021508126145362829856662822363176),(1907,21103563432003405450316180622955118598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2313457,get4 s2313457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2313457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246a2f8c58f18c9 0x301a3d5c9190f56 0x25ec4c1883b9ba2 0x3b6c3d58a3f12ea) (w 0x222a3d5c2bd0cf2 0x249e14a829d01ca 0x1e3c17f876f131a 0x23b44d7858b08aa)) (q (w 0x214449a897512c6 0x246a2c0c58112a2 0x245c48c891f1ba6 0x160c11482570b02) (w 0x19e41668edb0f56 0x5c0088a6f1db2 0x9141b784b91d96 0xb3476181f510a6))) (q (q (w 0x2dec2de82288b03 0x4400c80f08f57 0x21e41e2896c935f 0x239a51fc96311da) (w 0x8a42c189691cee 0x39dc4724a9d83ea 0x27fc54e845d12be 0x8a42c18a3f04da)) (q (w 0x36cc48a4a9d83ea 0x2a7448988db10ce 0x26240fa82290b06 0x9544d7814f02ea) (w 0x88c1c981a91db6 0x3b2c0088a6f1db2 0x214c2f584b90cf2 0xb643f2865106c2)))) (q (q (q (w 0x91443587ab0b02 0xb3400b81f51d86 0x247c2f8891a8353 0x21d212ac9171232) (w 0x258a1c9c95f01be 0xe4c2c7850107ca 0xa5433e867f0c5e 0x1dbc4c687cf1356)) (q (w 0x386a1f2ca55060a 0x3b8447845eb9d4e 0x23a447685f191d6 0x53a12ac25507ca) (w 0x64078825502ea 0x17c447443e58022 0x19e41f28eda8be3 0x22d21f2c257057a))) (q (q (w 0x26be45d88b31dc6 0x8f43b38e2910ed 0x3fc1c980410122 0xa740f081db18de) (w 0x203c3af87410f0a 0x17c40ab867f1026 0x113c2428a3f04aa 0x3b2c15589af07ca)) (q (w 0x445378ed9057a 0x160416c87e50ca2 0x21ac3d581a904ae 0x214c00b8ec3048a) (w 0x3fe25c82cd03ea 0x3fa0d4c15f0211 0x26b452140ff843a 0x1514517421d85fe))))) (q (q (q (q (w 0x10bc32742459cbe 0x9a42c9824484ab 0x1b342438696848b 0x123c23d801c87cb) (w 0x17c65458c068b03 0x301c429c9a3153d 0x26be31d841c90d7 0x20343e8855509fd)) (q (w 0x256c32988ad0cfa 0x29be4d68a98945f 0x21403e827b0c35 0x2a7613082089517) (w 0x2aee1d183a7169d 0x194c5cf8b4512b5 0xe941ad83a70cb2 0x250a572c36306ca))) (q (q (w 0x157429c4b4f95c6 0x386431a83a3074e 0x238a5c3c95b0d8a 0x372c5c3894f10d6) (w 0xd6c4ad86c51c32 0x117451e8ad0970f 0x19ec22789be947b 0x1f444a3880d0da2)) (q (w 0xe841d28ad1147a 0x194c1d183a5169e 0x28ba4dfc583170e 0x253c2ae853909be) (w 0x39f45c3869d137e 0xe8c1b183a71912 0x26fe456858312a6 0xd6c2e486cb1515)))) (q (q (q (w 0xaa22e4c4f906ca 0x49c063801903a6 0x20c16182cb05a2 0xa243358363010a) (w 0x78402e886e818f 0x1f5c3a0891104c2 0x150c2ae894f180e 0x254c4df88c90b92)) (q (w 0x1b6a2e4c8ad0b06 0x64414182850052 0xc1414a829d05c6 0x1ddc3af85d905fe) (w 0x28c4403881313d2 0x20f41cb88e31532 0x251c4ad82611242 0x9ec30d86d10d8a))) (q (q (w 0x21403e8ae51222 0x157c55d894f1192 0x252c3cf85b70e5e 0x254c1b183650b92) (w 0x19f22e4c8ad0b06 0x9846ec461b9356 0x349415280ca8db7 0x1bc40149bf8242)) (q (w 0x1daa517c225045a 0x1a6a3b5c1bd0376 0x107251ec48705a2 0xf145a74a8b8c6e) (w 0x251c1d183a510de 0x184c36589570da2 0x254c1d083a70abe 0x238a2e4c8e30b92)))))) (q (q (q (q (q (w 0xe9457189430c22 0x22b42e4894b0746 0x156c55d45c990de 0x1b5c2ea873092a7) (w 0xa0c1428a15004a 0xa5414e8b2b1b56 0x1dbc3b8898d0e76 0x9b4490883d05fe)) (q (w 0x254c4a587318b92 0xcbc10b4abb929e 0x9b41ad8b2b009e 0x13e4a9894b0b92) (w 0x1cec62787ed17c9 0x171c401804f0e6e 0x251c0888ab50b06 0xb0c34a86971286))) (q (q (w 0x28141f28d25058a 0x1f41b2835b05a2 0x20fc41e83970106 0x154c13685f51242) (w 0xa242e489531296 0xf9675f886e809f 0x3cc6f9804f111e 0xb6416f82e105c6)) (q (w 0xd941ad89571576 0x253c2e4826d06c6 0x222c04a8c02809f 0x33dc56f8731004e) (w 0x194c107858f1b6a 0x254c4a58553009e 0x248441e8397129e 0x1812027c5c904da)))) (q (q (q (w 0x24404a83051a5e 0x1a94219867e8e63 0x1fa43f589e91356 0x337c4a148038ca6) (w 0xe941a1834715c6 0x283c40186050746 0x248441e83970e62 0x165417182e10c86)) (q (w 0x17242e88d010b0e 0x9b4748881c868f 0x4f411647318b92 0x134c3b5819b027e) (w 0x251c2168e5b09b6 0x283c39886a5092e 0xe5c04183a1074a 0x9f4490883d0746))) (q (q (w 0x190c03e85f5010a 0x160c32982e305c2 0x38dc4a585870b2a 0x174468085971192) (w 0x9b4027854d068e 0x4f62e483b50b92 0x200c3bb8cc910dd 0x161c09e86050fea)) (q (w 0x20f41cb8d010b2a 0x17442a6826d1242 0x4f602786430b92 0x172409fc26d03c1) (w 0xe862cc8a9c868f 0x160c2e08c071295 0x360a26dc2cf0d2a 0x232410383a11d7e))))) (q (q (q (q (w 0xd1c02d805309b6 0x1fac3a787410f9e 0x9b441e83970fea 0xb8c17085c90a9a) (w 0x21bc0f1835b1be6 0x147c09e8957018e 0xb6416f80f3009e 0xb4475f888e818f)) (q (w 0x31c2ff85830d2a 0x4f44ab8df310de 0xd941ad82df01e6 0x17442a6826d06c6) (w 0xbfa063c5c9009e 0x9b42e88a151772 0x13e02780c70b92 0x2d1416c8bef11f5))) (q (q (w 0xe9c027895b0d76 0x238c48885c9074a 0x244413683e4809f 0xd9444788e30b92) (w 0x1f9a063c35b06c6 0x32b40e5413d889e 0x35946c743479b56 0x251a1adc18f04da)) (q (w 0x1afc3638957078a 0x37c6a785c886c7 0x13c471836312b6 0xe8c1d28ae31286) (w 0x28ba1b2c91110de 0x165c464876b059a 0x2fdc68080f30b06 0x254c4a7854d0ba2)))) (q (q (q (w 0x9f41368cc31296 0x251c36689571222 0x21bc1b1895b06ca 0xe945718e5b1286) (w 0xe5c042808300fa 0x248441f883d0746 0x238c02785c90bea 0x3ab414e404f818e)) (q (w 0x20e2cb867c80fb 0x1a0a042c373141d 0x1a0a063c59508d6 0x16540a843638b2a) (w 0x13e02788ac82a3 0xd9613485971a01 0xe5e0c882710609 0xc021d1c31d159d))) (q (q (w 0x280c4b243a585be 0x11dc244888e874f 0x11e464e43e5891a 0x136e4b2889b0916) (w 0x3e22ccc42b14d9 0x19ac34c45c98e1a 0x17406787528e63 0xb8c601870d1bea)) (q (w 0x1dc46388c671932 0x1d744c8871b0f8a 0x9ac0c78625052a 0x131c1b984ca8ea7) (w 0x187c3128cf686e7 0x200e5dc83048ed7 0x1b2c44c483d8c4a 0x232c6448694907f))))))) (q (q (q (q (q (q (w 0x10ac535486f9c5e 0x63c3a9883c915b 0x19fc35089b28ea7 0xe4a464c61f1386) (w 0x25821c9c0cd1406 0x16dc4c048e39406 0x19fa47dcc6d11aa 0x189414a491199e6)) (q (w 0x3ac18888169243 0x136a40bca0301d2 0x1d4a4a1c36b08ee 0x28840bb4753884e) (w 0x34224a3c62501ae 0x109459c494b807a 0x12344ae894f81be 0x25bc5e789471126))) (q (q (w 0x1d4c32186230c4a 0x39b40f04953889e 0x193c2a189578c4a 0x37c2128b4c92b7) (w 0x18444b14a2192c2 0x256c1368a2f92ea 0x1745108a6b1426 0x113c23f86430d9a)) (q (w 0x2886267898092b7 0x259255ac6d1099d 0x251c44d8481129e 0x254c4ad8ab51302) (w 0x253e22786230c4a 0x10ac4ae80df1671 0x1d4c3118625085a 0x253e4a7841f089e)))) (q (q (q (w 0x19ac07482f9149d 0xaa43208a01070a 0x14cc29783350666 0x1b342538ad91426) (w 0x106420b828d001e 0x224a17cc3d701f6 0x2574501894701d2 0x190c34e82f9179e)) (q (w 0x309c47f45338ea6 0xa2c27986410cd6 0x280c066803b0fde 0x190c5e7895d079e) (w 0x3b409d869a92a7 0xec1c68a4d1616 0x14024adca011bee 0x9b402e8b2b15ce))) (q (q (w 0x150c4ad896312be 0x254c3668ad91426 0xc5c3a986210a66 0x3104079453394d6) (w 0x293426e866b02ea 0x1b34509832f070a 0xcdc1a7432f87b6 0x361c3d282510e0e)) (q (w 0x25a456784eb0ab6 0x17430884250aae 0xcbc5e783db0c46 0x1d4c321869d0a66) (w 0x2ed2197ca6b062e 0x2b3c299c7a90ebe 0x10b4215895d12a7 0x189418b832f083e))))) (q (q (q (q (w 0x25b2197c7530c46 0x18444b48c8b183a 0x293e216842b12ba 0x18444b1826d12ad) (w 0x1cf43714abb80ba 0x2b9e312829915cb 0x150c55d839312ea 0x29ac3668ad91426)) (q (w 0xcbc3a98a4f1af6 0x2aee06f8ae68727 0x35ec1c9895d179e 0x1d4c321832f149e) (w 0x33406f88e2865f 0x35ec30889608727 0x1d6c4d08501062e 0x10b431086250532))) (q (q (w 0x25ac3668ad90a86 0x190c19783930ea6 0x157c573897a968b 0x2b641c98b4512e6) (w 0x190c197896b0d9a 0xe9a197c94f0ea6 0x2b9c1d3c0cd01be 0x25bc61f8ab51302)) (q (w 0xcbe3a9894f065e 0x1b444a7c55d15b1 0x1dc44068d4c968b 0x187c3128bb51322) (w 0x157c6e24b4f865e 0x2d3c4b9897b170f 0x21344b589610c22 0x1d4c321894d1262)))) (q (q (q (w 0x2a6418b8e3c9737 0x26444db880d07d6 0x37c5da84250eba 0x255a5dcc6230c4a) (w 0x309e1368bcf8aae 0x156c3688bb912c6 0x1741978a1309d6 0x2d144ba4c659736)) (q (w 0x2124496895f169e 0x10b46328b9b1292 0x17741dd880a968b 0x332430a861d0862) (w 0x1b442ae82570ee2 0x26442c1858b0b36 0x2104492896312ae 0x155414a86af1282))) (q (q (w 0xcbc312876b0c22 0x2ee25a7cb9b00ba 0x2d12632c4eb0ab6 0x31944b44b45969e) (w 0x2e6c5a2895d0c22 0x725a2c32f0ea6 0x3a418781cf1bba 0x24146008893009a)) (q (w 0x2d3e02783cf0862 0x6c3208449082d 0x6ec3f7828d01f6 0x33242b1858d119a) (w 0x280c01c8327169e 0x113c1be8bfd0a2a 0x203454c87e70b06 0x251449488450ee2)))))) (q (q (q (q (q (w 0x10ac32786d3079e 0xcbc33c8b450ea6 0x2d3e02784eb0d3a 0x18945a789910529) (w 0x26442278b76969f 0x155414a8a391737 0xf3c2158b4f12d2 0x1d4c310861f0c4a)) (q (w 0x28e25a7cb45065e 0x25d2632c621079e 0x1d6c3758c65027e 0x20343f3844f1242) (w 0x3b145a2805d065e 0x4fc4c88920827f 0x244209fcb45085e 0x31b630f8625089e))) (q (q (w 0x35363128ea1052d 0x24146f885631991 0x3a420b88990942 0x214449a895101f6) (w 0x33226b5c04f079e 0x234c00e8ddb0862 0x33140dd86410af2 0x280c6b5801f0516)) (q (w 0x254449a8851079e 0x145401e83270dc6 0x1f9c2c1837d17fa 0x1bac3b8880d1532) (w 0x31b46a6875b1322 0x193c368813f09d6 0x2d141978b4f085e 0x1dac4b64b4f809e)))) (q (q (q (w 0x157409f8c6d92d2 0xcbc3a98b4f0ab6 0x28e4406813c827f 0x25cc14a85551322) (w 0x190c1e786210c4a 0x2cce0c18b32827b 0x120433f88971b32 0xcbc30f8625089e)) (q (w 0x24c44a68b4500ba 0x1d4c09f896b109a 0x1f8c2d14b4f8c86 0x1b941be8c9718ea) (w 0x331c54c87e701e6 0x203432085630ce6 0x3424277801d0ee2 0xc3c4c8818b02f6))) (q (q (w 0xa5c597803b064e 0x2d3c1c988e31af6 0x12407d813d09f2 0xf3c55489f301ea) (w 0x21344b5833b085a 0x2d141ed813f129a 0x1d4c321862500ba 0x3e209ec04f065e)) (q (w 0x4fe05a811b1452 0x2d32197c55309fd 0x3784211839388ba 0x247430889171426) (w 0x168e06f891b14d6 0x254a1c9c0df0725 0x24746458753862e 0x245430889170726))))) (q (q (q (q (w 0x246c2d1841f085a 0x188c31289191226 0x1e221c9c13d0c86 0x17419b8ac113aa) (w 0x17d431284231b0a 0x168e2ad891301be 0xa5a3f1c3d51219 0x97413149538c4a)) (q (w 0xd440aa83b5032a 0x1e1c3758ad70216 0x254c3ae875b0e36 0x10942ab833716b6) (w 0x2e3c6c2891d00ba 0x156c2d1891515b2 0x243c2fa861f0c4a 0x30d448980df106e))) (q (q (w 0x190c34e89191226 0xa621c9c393027a 0x18942a9858f134a 0xa9c29e45a38c42) (w 0x1a1c49b495393e6 0xa840858641019a 0x113c6a649d581ea 0x275420b84950986)) (q (w 0x1e0c3af86ef0f82 0xec42138b9d0f12 0xf3c34e89150da6 0x10ac4a983371426) (w 0x190c48c84eb0ab6 0x4f448d805d0726 0x1d6c37581dc93ab 0x23cc29d89b5038e)))) (q (q (q (w 0x2f0432086730af2 0x33401d83271a12 0x12842688a030806 0x156c4a9804d079e) (w 0x28a62158a1309d6 0x4dc0668175165d 0x3d421586251406 0x2f0209bc3cf167a)) (q (w 0x1ec09b847d08e2 0x14ec32085790bde 0x28a459e82a70542 0x1a7448d855713aa) (w 0xe4c2ad83cf09d6 0x4f402e86431232 0xa5406689d0826f 0xc9c5e084431406))) (q (q (w 0x14ec6ee860b0a2a 0x13ac31280f5054e 0x15e62158a130ab6 0x19dc5e0848b102d) (w 0x3a40a245ef8856 0x9ec10c821b0f96 0x2ff428a8617007a 0x17bc1b085a70786)) (q (w 0x5ac1548d910a6e 0x221c040807902e6 0x2a542248e63095e 0x18e42bc8417092a) (w 0x1741e7869d0c3e 0x284c2fa8e2514d6 0x254c6918915084e 0x190c48c84eb0ab6)))))))) (q (q (q (q (q (q (q (w 0x4f41c9842b026e 0xcb430585148103 0xa7c3e581738a76 0x204320828b051a) (w 0x156c1e784eb026e 0x24641c9842b1426 0xa52040c13d0c86 0x145418b8353163e)) (q (w 0x35dc50141378c4a 0x345210cc62517c2 0x221c10dc0d7030a 0x10ac10c844f091a) (w 0x3b24312891d079e 0xec421384b10102 0x86634e813d0726 0x100c13dc2f912b5))) (q (q (w 0xf3c21586cd08fe 0x190c48c891d122a 0xe4c04082190d3a 0x22b448d4219827a) (w 0x190c48c8219123a 0x280a10cc393027a 0x163c06684ff1bfa 0x187c48b85530b46)) (q (w 0xc5c51d42f98c42 0x18945018403019a 0x10ac63243c38c42 0x13c43398e788a6f) (w 0x168e3ac82948af3 0x14dc22785ef8c4a 0x4f410c89170aaa 0x335a040c0810726)))) (q (q (q (w 0x7840ee8cef02aa 0x26845e8810b021e 0x1d743ad871b0dd6 0x17431086250532) (w 0x25c13a413d8aaa 0x25e085810f02aa 0x1344518d0913cd 0x13ac0c789531622)) (q (w 0x1b4c45988a51162 0xec066869d0c9e 0x20450183cf0806 0x9d62ad88b28433) (w 0x1cc210cc0810432 0x154429b4393859e 0x20445a85f50432 0x19cc45142198c86))) (q (q (w 0x21fc2508aef1886 0xc4407d80e9167a 0x165c5fe889f0376 0x20343208a990b06) (w 0x1344c88d090ee2 0xc9c2758953052e 0x1b3445988a51172 0x33431282750c9e)) (q (w 0x280c1e784030076 0x2a62250c2190102 0x22e42c782971372 0x100c366827a8c2f) (w 0x189430b427b879e 0x128427c827b0c2f 0x1a740408a03019a 0x190c04088b50432))))) (q (q (q (q (w 0x1904026894a8433 0x13ac6008bfd14ae 0x22cc23b86870d1e 0xf3c13a864f0da6) (w 0x123410d887e84f7 0x22c421383491172 0x189445588a7104e 0x113c1e780810c86)) (q (w 0x20410c85f504f6 0x35c5a5421b8d3a 0x11fc24088b910fe 0x20430f86250436) (w 0x20445a8219089e 0x376c44f42198c86 0x26441278a0f101a 0x228c02c82e105c6))) (q (q (w 0xa4c1c482970f2e 0x33401d80e91622 0x114c501840310fe 0x2324227846508c2) (w 0x22e4452818f084e 0x15746e28a6b1162 0x22ac4538827116e 0x20410c83cf0c4a)) (q (w 0x20432188b5009e 0x16fc3a98e7480b3 0x188c3128d871886 0x2c9427e4219915e) (w 0x1e9443f89a105a2 0x3b241d1831d13ea 0x108c31186211166 0x86210dc3b10cd6)))) (q (q (q (w 0x86c275864107aa 0x2c4445182890cd6 0x193c45286d3031e 0x108c06f85f50d3a) (w 0x2044588059115e 0x22945b288a28433 0x13f442188b90436 0xe8c18e87a51342)) (q (w 0x8642a1855b04ea 0x37c2fa86230c42 0x22c402c88af0846 0x63c57842198102) (w 0x188c75587a30f82 0x113c452824f8846 0x16445788b10432 0x14cc1d142198102))) (q (q (w 0x1b34509827b9166 0xe2621286230c4a 0x9d445984eb1771 0x22bc06f86171172) (w 0x22bc1c4808100b2 0x866040821900b2 0xe2631184251d55 0x22c453583c51171)) (q (w 0x20402c88b7115e 0x109413d43d58432 0x22bc3688a130943 0x1643118625116e) (w 0x22d41ea82190102 0x2ed202cc0810c86 0xf56134821994b2 0x21fc33582d118a9)))))) (q (q (q (q (q (w 0x117c451889f0436 0x93c62083d5089e 0x22940408625031e 0x20402c842b115e) (w 0x19ac6fd827a8437 0x22940c78c411146 0x37c10d88b70d96 0x1894458842b115e)) (q (w 0x16420f80810c46 0x37c22e8a888437 0x22c445c842b115e 0x107c04086230c3e) (w 0x164216821b00b2 0x10145268d0e80b3 0xec20240818806 0x2d246c7421b8806))) (q (q (w 0xb4470e424f8212 0x11742118a888a67 0x37c566461781be 0x248c0098c6a8ea7) (w 0x31aa3acc04f16ce 0x111400d801306da 0xcac28e4445809e 0xca4205432b837a)) (q (w 0x170c19548a381d6 0x248e54a8416915b 0x20f24a5c5b109a9 0x27560c7895b84da) (w 0x1b3436589711306 0x269414a49f580b2 0x25e44c18553134b 0x1a5451285830b76)))) (q (q (q (w 0xa4a514c6210c4a 0x189406b841f00ba 0x29ac573898294b3 0x227406b818314b2) (w 0x1644fa8a2905a6 0x35c02c8ecc94b3 0x113c1c4896695cf 0x1642e08eb11326)) (q (w 0x264c6748966963f 0x2c7c4bc85f10b06 0x1c6c4db8ae712e2 0x227406b82970eba) (w 0x27d451482cf05a6 0x22ec3128a5912fe 0x13524fac059123e 0x394c73c89d9064e))) (q (q (w 0x1d9a514c4eb0b6e 0x96c180810d02be 0x299441e876f0e2a 0x3345148a5992f2) (w 0xf14213829312ce 0x18944b886d3031e 0x256449e88590c3e 0xaac02c8985123e)) (q (w 0x309c4c14a2980ba 0x22402e8a290da2 0x22ec42d82890ff6 0x192c02c89f5123e) (w 0x39fa514c04f0c92 0x334c33e867f1bde 0x96c1358761101a 0x20f43aa89910ede))))) (q (q (q (q (w 0x187c3128a9f14ca 0x1644ac893d10b2 0x34244f24ae7831e 0x2ff419681bb0f32) (w 0x25e427585b70a2a 0x1b4c1e2896715ce 0x261448f885b12e2 0x2f3a4f2c64900b2)) (q (w 0x260c58fc26d00ba 0x28a407989e50da2 0x1644fa891f1176 0xa2407489be93cb) (w 0x11e419d8c00937f 0x31aa514c3cf0436 0x13c14480ff137e 0x26260278988937f))) (q (q (w 0x1fea043c04f010d 0x13c52d47fb809e 0x265e027899694b7 0xbca592c04f16f5) (w 0x13c5aa42f3809e 0x76027801c968b 0x4a00dc04f0035 0x13c0d04013809e)) (q (w 0x2d2e0278df08343 0x3b2a558c04f1561 0x13c25c4b4d809e 0x2d3e0278e668973) (w 0x2712400c04f1001 0x13c51a49c5809e 0x15de0278576946b 0x3fa3d5c04f0f55)))) (q (q (q (w 0x13c2c040ff809e 0xa4c21f8ea0809f 0x17421389d31802 0xf144b383cf0676) (w 0x247c3128971031e 0x160602c864b130a 0x2d56136805d12ad 0x160436889830a9a)) (q (w 0x279402c897f123e 0x160602c89f51176 0x1b444068b3512e1 0x251c14b89831322) (w 0x18942c0889d01ae 0x261448f88bb0c3e 0x284a2c0c05913ea 0x22452c89e58856))) (q (q (w 0x216430f82ab0ff6 0x63c42d8959127a 0xf144b3842700ba 0x25e252cc05912e2) (w 0x29640798ae713ca 0x1644b883c512ce 0x26fe16689be93cb 0x109c4e9849506b5)) (q (w 0x25e42af833b1306 0x28a44df80f315ce 0x27941e7842b0c9e 0x216c4b883c512ce) (w 0x1dac4c149bf80b2 0x193c509855d12f2 0x25e24f2c059085a 0x342432085090a6e))))))) (q (q (q (q (q (q (w 0x12041e78d7b0436 0x28a62a1842d10b6 0x11540ef81c91955 0x9b46ce8cb102f6) (w 0x109456b8389196a 0x187c2af898300ba 0x150c02c891f12b2 0x1d744db871b01be)) (q (w 0x20343b8875b0dd6 0x29663128bb51322 0x259c52c861112f1 0x25fc56c8a2914b3) (w 0x16448f89bf13ca 0x28a630f8b34937f 0x16448f89471305 0x3d44f98966966b))) (q (q (w 0x25e402e8b2f0c22 0x10b459a855f1a46 0x2034514897115b2 0x35c0c182971322) (w 0x26142c089bf113a 0x247c45d862513ea 0x24dc4b3458180b2 0x26fe37686e70d0e)) (q (w 0x3a44068d95126d 0x6f414a87991322 0x18942db85170376 0x1d5a4fac6350c3e) (w 0x1c424588a30386 0x19d440684d50cfa 0x95c07f82cd0ce6 0xa5441e80f31322)))) (q (q (q (w 0x18944fa897915ce 0x259c0c788bb0c3e 0x28a23abc059078a 0x1d5c44e80d71376) (w 0x247c31289710da6 0x1d5e02c89bf130a 0x6ec40689cb0a2d 0x3a414b87991322)) (q (w 0x1204504821b019a 0x18dc31a861f0c4a 0x8f473786449397 0x5ec22a8a0f0f1e) (w 0x325433f8d9d1962 0x1dc44068cb5060a 0x2ed43ad89910dd6 0x22744bc89cb12ce))) (q (q (w 0x260c59a826d0ed6 0x26fc4c287570da2 0x187c312864b0c92 0x22ec4ac893d10b2) (w 0x1d5e2c08059123e 0x1742138b8d164d 0x157c19d898304da 0x18dc58b864d0ab6)) (q (w 0x25c41e28967031e 0x272e02c871d130a 0xc043b3815f1b75 0x1dbc38a825b04d6) (w 0x25e45738a65107a 0x187c4b8818f1396 0x26144ac893d10b2 0x6e24e5c0590e3a))))) (q (q (q (q (w 0x2d544c141b98afe 0x2b642a1891f0abe 0x3d4597457f80b2 0x35c0c1841900ba) (w 0x12044c1889d1a46 0x25e42f885370b1e 0x18dc48f86250afe 0x150c216871d130a)) (q (w 0x296402c897f15b2 0x272c4f2897f15b2 0x16043ab871d130a 0x15fe02c88bb123e) (w 0x86c20185c50665 0x1606169848d0d32 0x1b444c280831305 0x20f40c789710d9a))) (q (q (w 0x247c4c88261101a 0x187c31288bb052a 0x20e02c857f11ae 0x22ec130818f1079) (w 0x235c02c891f00b2 0x2b623abc0590afe 0x247c1308af30a86 0x22ec14a875b0dd6)) (q (w 0x235c041875712e2 0x20e02c86250afe 0xcb45b6801d0625 0x18fc1e883d3064e) (w 0x37d406684050816 0x11842298cbd0ac6 0x24d433e867f089e 0x9b416c8e3112a2)))) (q (q (q (w 0x2034182830104c2 0x1d744c8871b0ee2 0xa5427c818f0c3e 0x1b1432580590c4a) (w 0x256c4c0457f8106 0x1c142a48c648eaf 0x24d47598def0dba 0x113c230845312a2)) (q (w 0x2034182867f04da 0x16430f89910ee2 0x1b140c787570c96 0x283a382c0830d7e) (w 0x1c1449047579bde 0x1bac371457f8afe 0x25b457282948e0b 0x1b1c36286250afe))) (q (q (w 0x109c6c7457f8106 0x16542298da502c6 0xc14180867d0cfe 0x26443e28771101a) (w 0x229c455861f0eba 0x189414a818f104e 0x1afc45c86c5116e 0x20c363857f1162)) (q (w 0x4dc18b8a1c8aff 0x109c1d8855706a6 0x19fc2c1844f00ba 0x26443c3880d0cfa) (w 0x3ad4324864b0eba 0x1647118cf7122e 0x1afc48e861f0c4a 0x15fc45282950106)))))) (q (q (q (q (q (w 0x9b410c41378c4a 0x28fa10cc98112ca 0x18940c7821912b6 0x49419580128433) (w 0x2db469282c518d6 0x19c407f8b6b059a 0x233462c80f30512 0x160c2cb8455141e)) (q (w 0x367465882d902ae 0x3254182867d0cfe 0x224c3b8880d196a 0x3b445da8b5b1322) (w 0x25144ae896f12da 0x189410c88451252 0xf14457457f8c3e 0x15fc458895b9172))) (q (q (w 0x247430b89128aff 0x164311861f1d6a 0x86610c895a8c2f 0x15fc10c8c6d12dd) (w 0x1afc09b86170aff 0x20c36386c50c92 0x185e2278a02826f 0x102c4adc5110d25)) (q (w 0x19945c98d8e9397 0x27d620f89e59172 0x1a4c50ec44f0991 0x17f2514c5830bf6) (w 0x172c24a8a290762 0x22e43328d430d72 0xb644fa864f0a86 0x1dc4182830104da)))) (q (q (q (w 0x1d6c4c887c50f0a 0x63c09b80830eba 0x19941698a0493eb 0x18944fa82949453) (w 0x29662408ce693eb 0x2b9e21786e31161 0x384c2d885c51885 0x9a416c8993113e)) (q (w 0xc141808ed104da 0x301259ac6650bea 0x2d963498993091a 0xbfc2ff82d91a89) (w 0x28a443f4b6d8cca 0x2db41368269113e 0x2cd40c18b650b06 0x1b8c45c4b358cca))) (q (q (w 0x2b9c3278543166a 0x264437587850ee2 0x27d409b80830eb6 0x29224fac625052a) (w 0x109c46984c7089e 0x63c2af88b704c2 0x346401581349493 0x226434980d7089e)) (q (w 0x1404514858306f2 0x21444ba88d309fe 0x2b9e332862112a2 0x741b683131c89) (w 0x123400d8b4b0026 0x18243498e170912 0x2cd632786650bbe 0x22dc1308cb515cd))))) (q (q (q (q (w 0x1ae424a8a49166a 0xc0416c82331a86 0x1f144d08771060a 0x1d743ad89910e56) (w 0x20c332818f13ea 0x4dc02c864f0a86 0x29262158625052a 0xb1c2f082a30a7d)) (q (w 0x260421584ce858f 0x264c2888d7a95cf 0x2d962af896d08fe 0x25b44ba8a7b1325) (w 0xa944f94a7b8c42 0xcec5bdcd4316db 0x29ec5358b8d966a 0x2d942a1875b1342))) (q (q (w 0x189414a86650c9e 0x10ac041813700b2 0x27d409b8ae71492 0x63c6c5830093eb) (w 0x29ee1e88c429493 0x31aa59acb3516f5 0x13b400d836d0026 0x147428a81af0c7a)) (q (w 0x151c45a4b6587f6 0x2f6417f4b7b8aaa 0x26443c287710c0a 0x26ac6e04b938eb6) (w 0x187c312898d1773 0x109c0c78d8e979f 0x2f3c3df8b551162 0xf3c20a8495094a)))) (q (q (q (w 0x27d40418a130676 0x2f6609b864f0a86 0x3adc7248d5d1025 0x188431282751086) (w 0x29644b442758a86 0x22541828dd902ea 0x9d43b5826d128e 0x20c1e78bcf0ede)) (q (w 0x4dc32789f50bea 0x193c5ec856117b2 0x251e21585f5026e 0x109c0868bcf0e29) (w 0x3d4252896d031e 0x1741e789f3082a 0x157c50988b70676 0x193c4a389f50106))) (q (q (w 0x113c6324a59826e 0xa544c8880d0cfe 0x187c312855d12ea 0x193c2a1894713ea) (w 0x14da4a3ca59026e 0x187c31282951736 0x109c0c7810c9737 0x1c545cd805d12d2)) (q (w 0x10545e780f5094a 0x27d404183cf13e6 0xcec52c864f0a86 0x33430b4a59826e) (w 0x109c08484c717b3 0x1c543df88b1031e 0x2f3c07a8495094a 0x29641e789f3082a))))))))) (q (q (q (q (q (q (q (q (w 0x27d404189470676 0x58438149478856 0x1f140868b9d1b1e 0x9bc12e871b0f0e) (w 0x189414a89570eba 0x2e720b0c05d084e 0x1d7412e87870e06 0x6340be829512ae)) (q (w 0x109c312805d02c2 0x19942c1899282c3 0x245448b891d09fe 0x11fc04049f58c42) (w 0x26840b089f494b3 0x20c31282950eb6 0x156c28f8543128e 0x34520b0c1370c9e))) (q (q (w 0x22c406b8185084e 0x123423f844f10fe 0x58445c86650102 0x193c2ad80830c4a) (w 0x9d20b0c3cf026e 0x251c1e7816105f2 0x4dc327855d0ab6 0x193c4a3855d1236)) (q (w 0x12245e04161826e 0x13b42778e6104eb 0x124150891d1a8e 0xf3c20a84ab13e6) (w 0x42c5ec84c285f3 0x109c5e787150f7e 0xf3c4a389150762 0x3d424a84a505f2)))) (q (q (q (w 0xcec4f9841500ba 0x15844a383cf0106 0x4dc32785f502c2 0xbe619d82f88ac3) (w 0x2b9c48d86651719 0x4dc02c808305f2 0x26845dd42f9928e 0xa54066875b080e)) (q (w 0x20dc48b8427027a 0x10542528915121e 0xbe448d855f0676 0x20c31086250ac2) (w 0xf3c09b864f0a86 0x251c452894702c2 0x2d54517413d8856 0x4f42ad855d02c3))) (q (q (w 0xa9420d42f98a86 0x251e3128b328ac3 0x19944fac2d31449 0x28964b288cb1122) (w 0x4dc327854316a9 0x5d4673896c95cf 0x174149844f165a 0x258c06f84251672)) (q (w 0x188c312855f15ce 0x4dc327813d0106 0x17d425882189667 0x4d408986f28433) (w 0x3cc1bc80d70306 0xb3c73285011122 0x2684465844f05a6 0x96c52586950e56))))) (q (q (q (q (w 0x1d743ad826b04c2 0x17c414a89570b06 0x257c4b0866500ba 0x18944b289411082) (w 0x150c09e80830c42 0x32e2379c1370c9e 0x158c135825b022a 0x60c51181310226)) (q (w 0xbd444c80f30bda 0x121c35a82d905de 0x108c4b684a514e2 0xc8c525844f1d56) (w 0x17c433285010b06 0x18844bd898112ea 0x26dc39580df0c46 0x2ed43ad89a10eba))) (q (q (w 0x13fc3cf41158c4a 0x18242d486b50956 0x150c3108a4b0b06 0x113c1c4472b8cca) (w 0x268408a84cf0e56 0x2ed43ae875b136e 0x18945998ae70de6 0x193c17c85430106)) (q (w 0xa945384115826e 0x129420a841b0c6e 0x77a395c95d0de7 0x32ac11e8a2380ba) (w 0x55c22a842501be 0xc1433f8d9d1962 0x20346378cb505fe 0x26dc37587850ee2)))) (q (q (q (w 0x1d743ad89910e36 0x9b410c872b176a 0xcec33c861f0c4a 0x106c38d8c0c8433) (w 0x129402e84250eba 0x28fc4b180df176a 0x18942af833b0432 0x1dc418042198a86)) (q (w 0x8f64c8818f0062 0x257c19d82950e56 0x1bcc704472b8c4a 0x86439583c50676) (w 0x4f404182f9022a 0x279208ac1370c9e 0x63c1e2830105b2 0xcec21286f31162))) (q (q (w 0x1f142af8a13116e 0x2ed44c887710eba 0x10941d142198c4a 0x26dc10c82f99166) (w 0x4544578bb50eba 0x4f404186230c4a 0x29a208ac1370c9e 0x12f4443891d0ce2)) (q (w 0x5d40c2844f08ba 0x1bcc56b8389122a 0x4dc0418a130676 0x1d744db871b01be) (w 0x189409e8913176a 0x45448988a5186a 0x178429d4115827a 0x7644b181c70433)))))) (q (q (q (q (q (w 0x1d6c4ab86eb0aae 0x251c512829504c2 0x4dc041862500ba 0x13ac326841f027a) (w 0xe8e216857e8713 0xe2433c864d0bea 0x4f404181151226 0x14ec1518cea8713)) (q (w 0x20c1c489630bc2 0x454326813d026e 0x19946fd438989d6 0x69461c86f48aff) (w 0x33a40ec8061046e 0x824106802b00ba 0x31ec55d88fb04c2 0x1bac38d851f09f2))) (q (q (w 0x37c631875b0e9a 0x2b3c18b85150b06 0x18945da875d136e 0x13ac3268623083e) (w 0x1cae63f8262846f 0x8dc48e85c114ea 0x14543ad86eb09f2 0x1d744db8acf062e)) (q (w 0x188c20f8625176a 0x3ada11bc4eb0c9a 0x2ed44c8880d0b06 0xc5c28a82370c4a) (w 0x2ed43ae89b7159e 0x107c31186250712 0x8de27581150c9a 0x227c1348dd91875)))) (q (q (q (w 0x22e21c4c8a50b82 0xe262c183891d6e 0x10b445c8b0f1161 0x14541c488b71916) (w 0x1dc44068acf062e 0x2ed43ae8991136e 0x13ac11b88af01be 0x107c09e86230c4a)) (q (w 0x2eaa11bc1150c9a 0xe2609e8abb13aa 0x17042928c7f03bd 0x1bac5258b9900ba) (w 0x1d6c22789150f0e 0x2ce456c854d0eba 0x247448c80df176a 0x188c31283891226))) (q (q (w 0x107c09e81370106 0xe8c04143898c9a 0x19e42fa864d027a 0xe8e08a82370712) (w 0x2ce456c845d1229 0xe241d1891301be 0x4f409b86230c4a 0x8dc08a864d083e)) (q (w 0xe8e13089568713 0x1744eac18f1a71 0x14940ee49e58a9e 0x1d6c3c386eb06a2) (w 0x153c31282950eba 0x149612b861d0752 0xe8c46585b713ca 0x2b644ae805d0a9e))))) (q (q (q (q (w 0x4f409b896112c6 0x25b24f2c64d083e 0x2b6470a8c3f0afe 0x107c32681370106) (w 0x1d7438d862301be 0x15fe31289e5176a 0x23342db852512ad 0x25ac2a7805d0746)) (q (w 0x15fc22e842d147e 0x18944f280df1672 0x107c09e81370c46 0x2c3c48e45258c9a) (w 0x113c48a89b71a6e 0x2ed459c8ad90eba 0x1494489891b01be 0x16431186250712))) (q (q (w 0x193420f813d026e 0x376211bc237022a 0x22dc44f838984d2 0x21fc6538d3705a6) (w 0x1dc41e28bff1172 0x264422788b1136e 0x2ed459c8ad90eba 0x8dc45288af01be)) (q (w 0x4dc02c86230c4a 0x454326841f027a 0x17d42a9816080b3 0x16409e895f1226) (w 0x5842f9896282c3 0x4dc04189650cca 0x58609e81150c9a 0x25740c780310601)))) (q (q (q (w 0x26443b88161085a 0x1894489895f052a 0x58602c8115027a 0x234c07981d71865) (w 0x160c16982d109fe 0x22643328a4b0d2e 0x18844ba898112a2 0x103c33286b483af)) (q (w 0x75c16385e11d06 0x2cb45ff8bad1a3a 0x1d3459c844f031e 0x318c62f875b1342) (w 0x107c63d8623136e 0x18945da875d0e36 0x293c4b741d781be 0x193409b808303ae))) (q (q (w 0x26dc567831700b2 0x107c5da8b1f0eba 0x188c3128161022a 0x14ea0ebc115085a) (w 0x1ad435d86350546 0x11742168e0c846f 0x2ce402c813d03ae 0x107c31180df0c4a)) (q (w 0x58461a8161022a 0x1284457416180b2 0x4f4311862502c2 0xb4c465416180b2) (w 0x1744a383a31122 0x17c433285830d2a 0x257c4b089650a92 0x4f409b80830c4a))))))) (q (q (q (q (q (q (w 0x37c70a4083883e 0x75e5da875d0e36 0x20c70480830c4a 0x58402c8115085a) (w 0xa5411e895c8107 0x4dc312895f15b2 0x2b647044161827a 0x4dc0418161078a)) (q (w 0x20e02c81150c9a 0x4f40418c351225 0x9ec457408380b2 0x188c31280590106) (w 0x16608a841f027a 0x2592041c4ab133d 0x25ba08ac9670d7e 0x261209bc6bf0d8e))) (q (q (w 0x342209bc13715fa 0x57c086413d865a 0x8f616c86b882c3 0x1a5c2d8847b1015) (w 0x2574243889084f7 0x128638e8a048747 0x22ec4bc861112cd 0x15fe2f180868a4b)) (q (w 0x2d1435c86b7095a 0x12402684188be7 0x267e2168de6928f 0x32324f2c6c1191d) (w 0x1902512c91b0b52 0x3ac2044a4f8512 0x293e3388a4e9577 0x3b2573c0f50219)))) (q (q (q (w 0x1cd40e54afd817e 0x1b0c36489808397 0x2fc09d80ec961f 0x105c10d869709ae) (w 0xf3c214847f1402 0xa5258fc665094a 0x37e469b4b338d5e 0x2c7a5aac6230c4a)) (q (w 0x122c4514b1f8d86 0x12242df8a4a9147 0x2e7600987b8971b 0xc3a5d5c01b003a) (w 0xc9c1b6801b003a 0x4c0df4327865a 0x2f8600e81be9777 0x6c009801d0fdd))) (q (q (w 0xf3c21483c297ff 0xc5c52b43c388fe 0x10a41938d7a984f 0x6c18889d29873) (w 0x11f42148b4f0026 0x2d3e1468e0e8623 0x67a61dc2d10589 0x5240a68167013e)) (q (w 0xf6c1f284da98bf 0xbbc14482a898cb 0x32362448bfe98db 0x237a653c6c10d2d) (w 0x16b428d4cb98cda 0x4fe0ac813e9993 0x150266bc3c510ad 0xc422a0c5e509e2))))) (q (q (q (q (w 0x1b0c35a431188e2 0x12ac35c4ceb8cca 0xcb43478a569a1f 0xc9c52b4d158436) (w 0x199c33486851a3b 0x254c68a8b4f0c82 0x38e268ac3cf09d6 0x21d429b883d091a)) (q (w 0x192432585571a2a 0x21f4321887710e6 0x217c365887904da 0x1d6c14a453780b2) (w 0x10845f14d158c4a 0x9b443985570762 0x2fea6a2c86710f2 0x26846a288750aa6))) (q (q (w 0x21e429b88711a2a 0x217c32486210d96 0x21f4321887710ce 0x5cc5a7453780b2) (w 0x6fa0b9c4eb053e 0x14642db860b198a 0x2a6214fc4eb14ae 0x3456312858319e6)) (q (w 0xc9c63a867510c9 0x73c0dd8ddd10c2 0x356442f829f0fba 0x1194501885d01d2) (w 0x345458085ef089e 0x13ac4a981730c82 0x1dbc32188770c92 0x192c02c83cf179e)))) (q (q (q (w 0x21d42aa8b9a82e7 0x21f4439885f02e6 0x11742f7417380b2 0x21ec369817310e2) (w 0x21f443388730a6e 0xf3c2c0417380b2 0x21f43218876853f 0x359c34f8c948a6f)) (q (w 0xc742aa8a8c8b03 0x1e143b8858092a7 0x9b414a875b1322 0x21cc42f862510f2) (w 0x160602c887d10ce 0x3cc25e81750749 0x29341c587710cd6 0xf414a83311322))) (q (q (w 0x18942d98c8b1602 0x3456535842b0cf2 0x21c468a895310e9 0x14dc2c08a6b0856) (w 0x189442f887d10ce 0x254e0b980590c42 0x17bc22e8b1710e1 0x14dc43d85810aba)) (q (w 0x5cc02c887310fa 0xc74609417392a6 0xa542c0c8710eb6 0x150c2ad88750786) (w 0x188431285371ac2 0x34721e1c17300b2 0x19042c186750ce6 0x219434f82891a02)))))) (q (q (q (q (q (w 0x2f3c3b78c97192a 0x21d4275826d079e 0x369a4a9c0590ed6 0x203464a8cc71b3a) (w 0x119c4c880910ee2 0xa5441e895708aa 0x21c413686250bde 0x192443c855712a6)) (q (w 0x207c434886d0da2 0x16022f7c059085a 0x21d42aa82951736 0x21ec21685ef1426) (w 0x217c43e88670a6e 0x5cc02c86210c4a 0x15545fd41738786 0x14de0c48b108787))) (q (q (w 0x7621e1c6210785 0x20f22c0c2ff1652 0x10841f345ef8312 0x21d241ec623063a) (w 0x16443d88790ed6 0x254e1368d668ed7 0x309a4abc9f10cf9 0x2e4a4f8c3e70b06)) (q (w 0x21e414a826d0762 0x164312885f10e6 0x18945464b298cca 0x55c7254a8d8c42) (w 0xe5c182867f0482 0x1dc44068953192a 0x187c3ad89910f0a 0x155c5c94bcf84da)))) (q (q (q (w 0x21e25c9c26d0762 0x21cc4908b931682 0x1afc332864f10be 0xa525a0c4eb00b2) (w 0x2b7c2c38595179e 0x21e413683b10aae 0x21a4436861f0c4a 0x304e02c8873103e)) (q (w 0x2984327840f046d 0x21ea530c6c50bc2 0x298402c885f1826 0xf0a530c1731682) (w 0x21d443882951346 0x1afc327842b10be 0x39524d1c0590c4a 0x21ec43a82951372))) (q (q (w 0x1894436886910e6 0x29844d180590c3e 0x5cc34e851f0c8a 0x1dac35f8b288c8b) (w 0x19142a1855b0aba 0x191602c886702e6 0xc9a4d1c45d16ed 0x2e4c14a4a6191be)) (q (w 0x193c2af88791653 0x16435f86650c4a 0x19943128b289683 0x13b42778bba9653) (w 0xf9c18b85150a3a 0xb4c14a875d136e 0x16cc31186250342 0x217423d848f0abe))))) (q (q (q (q (w 0x34dc5aa844f1c06 0x10ac4388b2910f2 0x217c4398b41083e 0x2ca635f869d00b2) (w 0x164c2f78c9110c1 0x2cd22f7c05904da 0x10ac33286bf0d3a 0x21e419d831d10e2)) (q (w 0x2a342c186950bde 0x2ca443a85f10a92 0x199442f887310ee 0x17be02c86250d7e) (w 0x16542c38bcf1241 0x21b430f83b115be 0x1534136881f10d2 0x2442490c05910ee))) (q (q (w 0x193c215887108ba 0x248443c86c50abe 0x189442f887310f6 0x24462f780590c3e) (w 0x2e6c4c889a310e1 0x21ec43a8549052a 0x189442f887310ee 0x17bc48880590c3e)) (q (w 0x5cc02c864510ce 0x33ac29886f280b3 0x10b425286c71ac2 0x17842ae82368bdf) (w 0x1b1c50985ef0ed6 0x1bca11bc42d094a 0x17be21686c70676 0x1660b98059046e)))) (q (q (q (w 0xc9a0b9c1cf0a79 0x2ac30a42378cde 0x19946a140ab8c26 0x191630f8e108c27) (w 0x1bce46685b117fd 0xc9a3b5c2cf0d29 0x1b1c4b6491188f2 0x27c433d49218d8a)) (q (w 0x188c30f880f0f4a 0x27c600d87dc9347 0x2a364c2864312f9 0x2ca619681bd0a35) (w 0x19f259ac6711a49 0x19b45ae4b419632 0x2d763378d0e96ab 0x1d625bbc0cd1511))) (q (q (w 0x19bc00e475986da 0x744f84b938cda 0x1ac0a749f18026 0x2e6e24489f080d7) (w 0x32a5ddc0e31a75 0x1a7c3f94bcf8242 0x22844768ed517e6 0x5ca3f9c18f00b2)) (q (w 0x199c69a417389e6 0x11e42458bc29827 0x3ec49180ca984f 0x270a491c28d07ae) (w 0x108c22e89b10d42 0xa72350c18f0c3e 0x287c63a49c99392 0x126c5a14c75953e)))))))) (q (q (q (q (q (w 0x1b5c36c86fb1806 0xa74059828301ca 0x1d7c40389e9052a 0x194c22e867f1026) (w 0x2d6c3188a888167 0x29525adc0e30ca6 0x18bc5994c9184c2 0x34562aa8cfd0b3a)) (q (w 0x3612486c3d11219 0x1f3c6f14d358ab6 0x207440c875f1a77 0x3a5c2ed86a49a87) (w 0x331c4d38cd49a8b 0xc7452f45db8bb6 0xcc401e8b0094bf 0x283a580cc8b0b66))) (q (q (w 0xe2c5804cd59d2e 0x1f603e82949603 0x1de26a6c2e31a65 0xdce263837308a2) (w 0x1b7a6acc2cf18a9 0x300a6aec179030e 0xb4c2504d6b84d6 0x361613083049aef)) (q (w 0x74a6c3c1891c01 0x362e15482c30492 0xb0a6c6c47b0291 0x2f0a6c8c2a90362) (w 0x2d640434d958b72 0x362a5acc0150242 0x123c26a4d8b9b22 0x366604881929b23)))) (q (q (q (w 0x28ca124c2491ce1 0x2c440794a33931a 0x1dae335876a9b4f 0x19a434d848f17fd) (w 0x1b2c51685bb0cce 0x352c54f4db385a6 0x2d6e2348b5a9b6b 0xf1c3148c9b0839)) (q (w 0x20161898804883b 0xe926c3c6531b0d 0x37cc52d4dbb97da 0x31ce24b8c729b97) (w 0x362a25dc4bb0601 0x9ac36f4d8b8512 0xf961f288909ba3 0x32f450781911b09))) (q (q (w 0x1f9c33e846108a6 0x35366a68cc70ca6 0x33ba6e9c9b511e5 0x3aba6f8c4e10a92) (w 0x35ac1824df988ca 0x37ee6638d5d0602 0xf942024dfd80fa 0x37f21f2c3db1826)) (q (w 0x1ddc4a08841124a 0x204c6ff4e018ebe 0x2e92704c9651c02 0x1d7c6fe4e0d94a6) (w 0x38464098e0f8eee 0x11dc13a4e199bfe 0x386e066829c84eb 0x2fda70ec75f080e))))) (q (q (q (w 0x9b46c94e3784da 0x38e64458e549b27 0x27a44c68a910529 0x38f6180876d0ede) (w 0x14b2724c2cf1179 0x189c4d2452d9676 0xa046da49a58c56 0x383c40987e69677)) (q (w 0x4c1984db588d2 0x272e49b89ca8663 0x23ba122c5d10489 0x30da6c3c8831b0e) (w 0x1f644f485290c4e 0x2ce41e4849e9c97 0x396e32c8b3a9ca7 0x2f3a6e6cdcd0df5))) (q (q (w 0xc744674bcf87ae 0x15ae2b58bd29cc7 0x64a5e9c5c10ed5 0x4946c64e678132) (w 0x39b62478c829b1b 0x1a525e7c291179d 0xdc1994e6f8d96 0x47e08f8148806f)) (w 0x682738c9b30fcd 0x25b471a8e758abe 0xe778cf2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(24,35227077439593934576872123788106735641),(27,125358017388685),(39,1139539363417579677),(44,974901),(47,11068532857727250309137),(51,195720318345317),(53,66498484090639526938181777),(59,14942214005766452543494),(62,14648101939498054819846),(63,9224218816401005355167),(64,633901773896604304574244364498),(65,140202431004822),(66,17614157431096965618529854730591666182),(67,95668115996806),(75,3122256788917757960300927649347426896278781958),(78,128451320029296518781566984),(85,9445818464107210014865),(89,1416267480898235580751696302239276709588369414),(94,129660319644891343849947155),(99,1711436585461456925),(119,14228357269),(121,1523770),(124,152834129715218),(127,102815948365981),(128,309519165960714326864380141609),(129,1022603762192187832230591914085),(137,85837127659277656353087508),(138,1157541660923494484),(143,66497856896837421320347796),(155,141295700901984),(158,1031441425878114438),(159,49479902519319),(168,1711436585461620813),(176,84628054283725385901481992),(182,119859250946199),(185,127558852591779),(187,11806425149668885504025),(192,84628054184644544429195281),(201,1947304454500553425822304321011718),(202,1947304459941199242945950717706246),(206,15033704604),(208,9445872508951737442492),(212,84628054283725385901482004),(213,584378427639960483573290868876),(220,75868766168444007664091299),(224,15302230181),(226,169330495365145),(229,1819510327638024226),(233,126455515504802),(235,29319587364910404303396889),(256,128654404575399),(257,191583502366884301248551732599959229192817736848343172),(263,4612194982366663966773),(266,4612122915975459151897),(267,71636086715060426458071173),(268,9408924972660920434854),(269,990910679573217413),(270,38388006913682204338290733),(283,9408970009756571443397),(286,1153061709118423103),(290,4685981958111746334765),(291,633902075796044842000960995533),(292,15436439719),(294,131403183644834),(295,58491711424078890621701320873661898772),(296,76775645036654204836135110),(298,140753059455189),(305,1333127615330197529),(314,1139539363417989184),(317,42540427933788688125379713754247438420),(329,26598323611591230288461832),(335,76473782489601626667851933),(350,131956832239721),(352,855787295844155546),(355,9445881516150992199878),(377,1148522920890466438),(380,102767106765392143265890329),(391,887298196832829572),(392,1053966022762799317),(393,950348591616016516),(394,1022406185653944452),(403,1053968221517553861),(405,8707908163812298432645),(407,13134590746619500314665),(408,1053962173800874181),(409,125358017388676),(410,125358554259588),(412,21878325319),(413,1884359),(415,436942167531607477750835681921352677400596),(419,484611277894568644426446994211697240424489),(420,172884213875435734259517426036511363768326),(421,1441205211434917905),(428,14942340130748496445506),(429,34155733495850321685323801),(430,923326993851793540),(433,1711436585461579853),(434,38388006967750141697073197),(435,986377388634980484),(436,1058434982672908420),(438,128657491853447),(441,65305464963587085892399273663909085216),(449,128452353245149422426816524),(452,11806425167262682292249),(457,1139540462862295213),(459,1441214009675620369),(463,2576145827663652890332513010057222),(464,90673605782070754917302313),(465,9335047913369357680668),(466,1441221704109482016),(467,9298149873240913420309),(469,27984830484),(473,12986944727638820266001),(475,2292179711696774774715384676401169),(476,12396716473473078755344),(481,1603346895064440873),(482,563003285439946777),(486,1787978535727161362),(490,279800140950478200850467782681),(496,4612140935321770958889),(498,5132021623311875980964822426746908),(526,115459721359460046180343870),(542,124826092304153396034289690),(544,121510733480134),(546,5071181823651981825033096855437474),(555,1022641234502095135462077472788),(590,1576312652513886238),(591,1576329145188302878),(592,9445872493555621273726),(599,1144037465621479582),(604,842268249014116476),(605,11806353108570743513150),(606,990908478737612924),(615,1153060059246952572),(618,1144042962843959422),(621,9298212976966775767068),(626,2048768509300306193827614299308036),(628,14647192232167689969698),(635,1053968771944571042),(658,9371972926716181389337),(662,89767096033440752204300326),(665,1153060607123480733),(667,38386973733881190879043604),(672,1148547113099509926),(688,122060287819967),(693,21103746020740627231546978071084138502),(694,124826092376219787239112746),(696,1878047777414856729),(698,8744815141316982169778),(699,70730573135648049870381204),(700,1085496718316232877),(703,9408924976504311513222),(704,792371092221011324416423174152),(706,1603343596932366437),(716,139102516387988),(721,572025878327238706),(740,218255071567890),(748,14093884496543895527471),(749,172882053839387668991113722687753309134889),(757,38387564223371075929284656),(758,1080995317913796782),(759,17114644705),(760,3984960646211776692265),(761,9445881521099397791878),(775,1337631218984591445),(776,454910295165706265),(777,140204713033918),(779,14295400541),(781,229256563998828),(793,15938536383717355175986),(802,1711436585864274005),(848,38388006994764591360647193),(853,1720444884026638398),(854,12545173125541533229081),(855,1391681011582828645),(856,3791299567797927892603626615720621902578024468),(874,1139539913710731452),(875,14499438098204019703812),(876,14647012050793696116740),(877,11806353092075116109849),(878,14794766178158820032578),(879,14610172612439680614406),(880,3318039),(881,1333127616471048217),(882,15089787958356128956422),(883,139105066459262),(884,11400650846886532259932),(885,3481897),(886,139105066270805),(887,3547417),(889,76473302856242410617045036),(891,3350797),(892,14351918195407746891782),(893,14462598659850004201478),(894,129661279064764051601522700),(895,14794640053176776130566),(896,126035018195834416413818922),(897,459406197741830160),(898,1914091968401842201),(899,3481929),(900,3252501),(901,19948530537359028045004804),(902,3252503),(903,23575750718060684598444038),(904,990912329042010260),(907,3449113),(909,3514649),(910,140754468954238),(911,3219739),(914,28683330126454147512456834814838538996538088325138),(915,3416349),(917,1333160055285293081),(918,3547421),(919,9298244510967307911292),(920,1139540462862303419),(921,3252519),(925,3449129),(926,2531625),(928,3547433),(929,3219755),(932,3416365),(934,3481901),(935,3547437),(936,11252865191024542220294),(937,84628386424216047893815318),(939,517249968956006826527591291397097729949702),(940,41543121491929394874958847790349131938),(943,3547445),(944,3383611),(945,3547451),(947,311984466277949301900057903110),(949,1153060608666984621),(955,3547457),(956,14499618272979467206722),(957,3252551),(958,71333523232275341860118673),(961,3449161),(962,3481969),(963,3514697),(965,14352044320389790793794),(966,75565944255605904046964893),(967,14610298737421724516418),(968,2150173130585465956269840052797468),(969,1053962173263740972),(970,15053020595190753755202),(971,89070240825384),(972,1144003375592931454),(975,9335119983066211024996),(976,468421094987210760),(977,3449173),(979,881516070503235678486194061332),(981,596749063320563530166000779398),(988,1035916984536039526),(993,567044548187548226914440323212),(994,3514721),(995,89070240825396),(997,89070240825408),(998,13171524772660922433586),(999,3416421),(1000,3449189),(1001,3121509),(1004,3383655),(1006,89070240825368),(1007,1134996176338190460),(1008,13466600604851732316226),(1009,999920078253678749),(1010,9224227824150619988131),(1011,208915733127260),(1015,1008895386771816544),(1016,954852191243370580),(1017,72540235185854160384303129),(1019,15237560108916392214578),(1020,563009331009069076),(1021,9224214305103387164806),(1022,9445872497403911209004),(1023,8043699253277296517184),(1024,72845824258971043720675468),(1025,292763116193054752),(1026,66498779121444518171295876),(1028,1153060608600219836),(1029,1053962173800874068),(1034,38387896287281848531796016),(1035,5152286702964014169661390554677405),(1042,990909029164671124),(1046,1130522268021661844),(1049,3246865665346995650568),(1050,11401164267690621059134),(1053,4686036004056188362793),(1054,12544321954009999704149),(1055,1157564202925031452),(1057,1080989263283986472),(1061,7859155234852317593747),(1065,23958347829),(1077,3984960646212179370025),(1079,5132068665637794742625554192302124),(1093,14647012061241271173124),(1095,1053962173263609884),(1105,972894631258988677),(1108,986391134744920196),(1110,1044961021390069893),(1122,140200283291802),(1124,314474553301111536276256333856),(1135,1126029114828538034),(1137,1035948870507216980),(1146,106390084249006641569308697),(1147,26598766387492194846162952),(1148,314474553264218049226805329945),(1149,8744788083430233243692),(1150,15976668333171978477574),(1152,980563363679120083354257047618),(1154,208915598630941),(1158,8191345281055881388189),(1160,8634107672321068671133),(1168,141304357847136),(1169,1144037465151144083),(1171,14648101949944287895558),(1173,1148547663124029610),(1175,20771479616322655426023469252228661254),(1177,554626153516774707917492453380),(1179,1130524467246309524),(1181,85838345315541998721253396),(1183,1148547113166889158),(1185,8154447286004326498332),(1187,14497235079),(1189,76776124665503221772820606),(1191,140753663484129),(1193,13577312605487772475433),(1195,37783433377478385121165360),(1197,77380587633865579531305157),(1219,1441214007528112173),(1220,1013405584475791494),(1221,584365431650461100515561529484),(1222,3416373),(1223,208915598770235),(1224,3449141),(1225,9445872513899808170197),(1226,2150158270771006118228631549427716),(1227,9445872506202757030113),(1228,3416405),(1229,1148522921024913564),(1230,139105067114622),(1231,140202833756358),(1232,3481957),(1233,8600316145950451930747162090733653),(1234,554002134774620213),(1235,2629929),(1236,1053968771944571045),(1237,3416445),(1238,3121473),(1239,124809469542550),(1240,37783433305407044301864985),(1241,209461327675424),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,209460522270740),(1246,4612172457768638652436),(1247,9482770507297128644734),(1248,1085493419445690532),(1249,37783433305411993916342304),(1250,1067479020399337635),(1251,1711436586065502237),(1252,22884556820),(1253,633901773269419509667746979988),(1254,2793753),(1255,1955499000746660233224),(1256,11400484168065083408392),(1257,122060287942854),(1258,31435650271091025005191176),(1259,314474553264290115616936280105),(1260,1126024166355148978),(1261,1711436586065731685),(1262,9335178530960543547549),(1263,1071984270167023782),(1264,137454121820338),(1265,37783433377475084706750505),(1266,9408979025752724644060),(1267,1139534964633067698),(1268,3383679),(1269,106389051217824416216391709),(1270,3137905),(1271,314473646385435442063478226985),(1272,128657491853336),(1273,118761551610006),(1274,9445872513899337982109),(1275,4612172463818771538005),(1276,2892097),(1277,11843246596168608317472),(1278,117112082825364),(1279,4612172457769041264672),(1280,139103322153108),(1281,14765695124),(1282,9445872513898264363165),(1283,140753663467736),(1284,8302007727800892760212),(1285,972894631593811989),(1286,118761551200325),(1287,2150158270771006118235229424582662),(1288,1004422574141300882),(1289,140752992379096),(1290,4685968426419525935152),(1291,1157541660923265108),(1292,7859114700806403817619),(1293,954858789118541908),(1294,12987503176741796053024),(1295,2629941),(1296,1153060057568477296),(1297,10920940892388331929625),(1298,1139541012483276864),(1299,2531629),(1300,9445881522746786422941),(1301,10330613552983138574356),(1302,1139548160852983981),(1303,72543961847000059248713753),(1304,4612235516958776598540),(1305,15384998937023700443156),(1306,1139541012483776675),(1307,32644723808797624140898324),(1308,544758907139085299434449027125),(1309,31435797993673398306619412),(1310,9445872506202488266909),(1311,1080987070099333232),(1312,208915598639163),(1313,1711437685778587693),(1314,140753663484120),(1315,1148557009375518910),(1316,29319919509901366918627353),(1317,1153061709319864540),(1318,1153060609606656197),(1319,140202900865211),(1320,1153060609605869661),(1321,21542379540),(1322,292763116058705940),(1323,1062977070912282820),(1324,633901773896604307323023433938),(1325,619026846056096037842839535750),(1326,140204712984792),(1327,3726638666391285571604),(1328,75566313316601913243377842),(1329,12987016787981905428505),(1330,69288544883577094875511660243599958022),(1331,742854090684827965437199532044),(1332,9445872513898734117021),(1333,139104396042456),(1334,1139529467276009620),(1335,176480140107884),(1336,1153061709118447806),(1337,1148557009979449534),(1338,1139541005369638976),(1339,1148557009979408572),(1340,1126003273486426285),(1341,1053959424954695720),(1342,1351210183560634380),(1343,111225861386506744800010320),(1344,9224218816401005338781),(1345,111225344855152482161532973),(1346,208915598639155),(1347,9335178533710127923373),(1348,37783433282890696774795284),(1349,138003609075862),(1350,1144052859253260407),(1351,208915598680155),(1352,1720444882952634419),(1353,11585127269531094761514),(1354,139653010940059),(1355,111225344855152482161369129),(1356,208915733127276),(1357,9445881507354093748384),(1358,11068532868722635128873),(1359,20670013493),(1360,13577880060690558484528),(1361,1062978720246833348),(1362,1085496718383685828),(1363,990912329042010308),(1364,123709756735686),(1365,9408979020804519690448),(1366,106389051208817216625811481),(1367,8449599696438547857613),(1368,797232802361991302),(1369,995382389537726610),(1370,1135039612349775996),(1371,1139534415078654100),(1372,37783433354953237272592409),(1373,8117526774614708166789),(1374,209461327675440),(1375,1603409567697117252),(1376,99136086609457797749088264),(1377,9335110950025413558412),(1378,2629913),(1379,71334187369106840803901597),(1380,8449626716386507464867),(1381,9445872497405053075629),(1382,84628386424216046014742548),(1383,102761941677051505598177305),(1384,1603340847884836949),(1385,12544240887016877957140),(1386,12544240887016878153757),(1387,10330559509787811454996),(1388,17181769953),(1389,1333157305902301225),(1390,37783101313563760603562032),(1391,37783433377477285340905520),(1392,12544240884268300673044),(1393,14899912902),(1394,1391674411626864665),(1395,10330856773201741160456),(1396,2433305),(1397,2292162375698713508339665565024264),(1398,382835108136353817),(1399,11806488200064876650521),(1400,12987016787981905887264),(1401,1333122667527872537),(1402,11843278118066659557384),(1403,454910295904002089),(1404,1337604827618082848),(1405,31434469665959508711833608),(1406,85772041625732),(1407,10330613577173199724569),(1408,76473450461726246140805317),(1409,10921224649951651635208),(1410,1445712658212134920),(1411,71334187369105191335133341),(1412,1004422576154566802),(1413,77380513734289947086135456),(1414,12544339963460102823956),(1415,1157565307067269232),(1416,4685765761137155244052),(1417,972894631594852445),(1418,9335119958324179501084),(1419,17181769941),(1420,1715930838636208226),(1421,26598544986030913685192712),(1422,4612172464368527310899),(1423,140204712927445),(1424,120960574963908),(1425,311984466277949300250790461446),(1426,1085464828586475654),(1427,26598766324441800062976008),(1428,8707894651364685750405),(1429,10920981453922506186760),(1430,29319587364910404303265800),(1431,16020111928430140967780360),(1432,118761551593620),(1433,4612172464368526991410),(1434,9408695264887715373203),(1435,4612100397977322299417),(1436,27808540860944495759736852),(1437,4501537032622733484085),(1438,123709958013078),(1439,1126026914529951907),(1440,4612235516962535153762),(1441,14093884498194169839678),(1442,140200551514246),(1443,118761349890143),(1444,118761349439511),(1445,1053962173263610005),(1446,959369536578281629),(1447,13356130436),(1448,13577312604388730871856),(1449,15385147558010628513860),(1450,1153061708111863998),(1451,14094388902452215595070),(1452,3813556047655863219273580453986451),(1453,4686035993059863732253),(1454,140754602909886),(1455,9445881513952169935035),(1456,8892375604548789969060),(1457,1153061708514549950),(1458,5071186778737607447326195296411852),(1459,1058450378654703789),(1460,8670825501388973645981),(1461,1058450378587480221),(1462,118761551610047),(1463,25568911380),(1464,563017029805056020),(1465,1153061707172241598),(1466,8523413673437543301283),(1467,45037099016153102126063698),(1468,777511577077821967731574161436),(1469,15435898981),(1470,7221300456463084496801182784462901),(1471,1603340847951945779),(1472,8449410519962276364451),(1473,2398342471100536193044),(1474,11400637310795862392858),(1475,16175112417),(1476,1148555359906414687),(1477,8671001142324062691491),(1478,9445881522747860492493),(1479,141304223498304),(1480,11400650838089365364756),(1481,140204578537635),(1482,14093884494345543311407),(1483,2892073),(1484,12101573072442370629657),(1485,9335106465120504160280),(1486,70730646931626592939688038),(1487,1053962173263855674),(1488,2292174757820739162940200003551238),(1489,139105066909720),(1490,1441187619047579689),(1491,14093884494344469569567),(1492,4169401056555820195865),(1493,1053968771273293926),(1494,12544222869320035377172),(1495,3121449),(1496,1153061708313157854),(1497,1603343596529557549),(1498,1387155418031472665),(1499,21542953013),(1500,8458527441076799879025366762168370),(1501,240188780625134525141582520349),(1502,106389051190801168849281056),(1503,2695465),(1504,128657491853376),(1505,128657491853364),(1506,9445872508950931800116),(1507,141304223744064),(1508,257518127491175944729464569864),(1509,12544200349672429264915),(1510,9335119983066211024940),(1511,842259452048605331),(1512,84628386437713650757304337),(1513,1153060608197222573),(1514,9445872508950931800237),(1515,1126015367510270115),(1516,14294949909),(1517,139105066909760),(1518,279807093712944665198743388168),(1519,14093884496544566927422),(1520,8634058123376567033988),(1521,8620598555554103547119667207864368),(1522,33615953909756450349072306871418365109981552033798),(1523,980486898678258045296366977030),(1524,9445746397716004733009),(1525,27984879669),(1526,21542428725),(1527,4169256928722958065705),(1528,4685981937218206736425),(1529,34155733455305280453943321),(1530,14093884491596093202491),(1531,4685981958109330366512),(1532,123314344747336099095494722),(1533,1603338648727339093),(1534,129757876101284),(1535,1053965472738410592),(1536,9371954915622247874758),(1537,119688341966159519812812806),(1538,1008892082800304153),(1539,1603340847884836905),(1540,34155733365226689427349524),(1541,1080995318115123374),(1542,10330856773201271357448),(1543,1139541013222342708),(1544,3726679198785180246041),(1545,1139539913844867250),(1546,56497625724535842859483891440925409293),(1547,1391674410486013977),(1548,1391669462683688968),(1549,128108473483328),(1550,4169347002364370165785),(1551,1261056275853246471),(1552,1333121018260430856),(1553,1914087019458666504),(1554,1391667813416247321),(1555,1053963823135039540),(1556,9335038908376978964628),(1557,3136212234048448495641),(1558,107606942186582413404217364),(1559,732917933800886108618957709320),(1560,31435797948646748888408089),(1561,3345258796717500485362797743522003450299809796),(1562,8412098138767811223577),(1563,14093884496544566927454),(1564,8634107674520561860821),(1565,76473782318448895560229018),(1566,279803767727964067984755073044),(1567,138553028739168),(1568,38386531012023421849829401),(1569,128657491853352),(1570,202864257794080),(1571,1044962122310926447),(1572,68628616122308218668019060971625799701),(1573,1860053724232704050),(1574,1720444884832141391),(1575,15237582615369187237914),(1576,12544213862120780636180),(1577,84628312650750550461325332),(1578,9335178527112722612397),(1579,1157564200911765568),(1580,1441187618846269481),(1581,693330445591038249378091515912),(1582,1441187618846138393),(1583,67707963312574717930692756),(1584,31058292583779672107377354354880662830898529665044),(1585,12544182333624451440660),(1586,1053963823134769180),(1587,1585320401054588960),(1588,10920981453923512868905),(1589,9224173766658688598148),(1590,140200283259030),(1591,1657386792259280944),(1592,1261056276323049479),(1593,106390158035981287140532256),(1594,4685765761137155350569),(1595,56494705102122083458993476406652141588),(1596,1441205211435089949),(1597,84628054292737532555853841),(1598,2150158270771006118239079124484100),(1599,94565583691817),(1600,1387155418434150425),(1601,139105066909748),(1602,1139541013222342768),(1603,1139541005369638964),(1604,1139541012483776624),(1605,1139543212379906244),(1606,76473192175779618567659616),(1607,9445872513900143747292),(1608,2398315445104255696916),(1609,8302034753247350358097),(1610,1441214007528112169),(1611,11806488226453558616105),(1612,1441205211435089945),(1613,14094316844858177667134),(1614,1135035763589218428),(1615,71334740861516989100040349),(1616,732932442903541899143124746281),(1617,1062975419295498403),(1618,980472087565787576298069237766),(1619,9408979025752724570300),(1620,425883413369146834369548369936),(1621,31060032041904160473561125012703293039438213578768),(1622,1603340847951945763),(1623,1531274456747122755),(1624,14020088513050473832525),(1625,1441187618107891729),(1626,1441187617638129681),(1627,554629177676250378731163729936),(1628,1148547112965390514),(1629,628911625031406149845175746576),(1630,2271899778577775274351287710793772),(1631,144294678971646624732516993322805027389446),(1632,126034354072504369630355461),(1633,170159960854643537020378042922129953071110),(1634,130857454854307),(1635,1441221704109383721),(1636,9335110973118714773668),(1637,386269332112014665571836854288),(1638,1153061708514549982),(1639,13134568228071808999492),(1640,732949363142068957769720152072),(1641,96725650673923516201844767),(1642,34894767854672817187206438496635401990685411377158),(1643,9297767052431327666201),(1644,12986944727638819987479),(1645,12544182333623511449619),(1646,309521886043776919736875819033),(1647,562999987106652228),(1648,9445818463007429754991),(1649,309519165702428369790238531609),(1650,102763306790157805840179220),(1651,140202833838240),(1652,10330559522982555000857),(1653,1148557009174143198),(1654,217903139613466025860607934472),(1655,13134644787616005505069),(1656,462801633251041998659497548712663824072710),(1657,25568911410),(1658,563017030878797874),(1659,4612235519711112503346),(1660,37783433377478385121165392),(1661,4612172464368527114293),(1662,4612235514763310546989),(1663,2892057),(1664,38388006967750141965828144),(1665,9445881521098995515567),(1666,1022435876964696212),(1667,1148541614534860998),(1668,108313908920452),(1669,10330573020586693566486),(1670,77380144799408472895103136),(1671,1153061709118398654),(1672,8412706208291128754380),(1673,8701688573535722508650004925849620),(1674,4612235513110821445673),(1675,9298208420038216753177),(1676,25942680003083386629978382538154258800297690316804),(1677,131957033566311),(1678,71335257478451739890499797),(1679,4169347002363564761113),(1680,1878047778421514265),(1681,132506252411079),(1682,9224227824150619857043),(1683,623997344674162589130818617468),(1684,2398315446752919101445),(1685,25692072022796068251238425),(1686,176480005865580),(1687,3023169),(1688,187470289715220),(1689,1441205211435089951),(1690,9372026980363983814854),(1691,9445872508951536042110),(1692,3837215527698396610568),(1693,15385971723340379357237),(1694,8671001134076987064454),(1695,2892105),(1696,1139548159779446972),(1697,1724935838666096693),(1698,519972560624373217060128007931353023217730),(1699,1148557008368713906),(1700,122060287819799),(1701,11400637341584805478450),(1702,34714232178724923062203388365883866148783446630406),(1703,38387564173810035390095380),(1704,169328347684889),(1705,111225344864159682825420845),(1706,11843318662559813140528),(1707,14295810143),(1708,9335178527112722604205),(1709,10330847735215691055112),(1710,119686534126683053747314694),(1711,990908478737317921),(1712,16980443361),(1713,13135468948547038912565),(1714,194068164771872),(1715,13577312605487772336169),(1716,1950120764279955481),(1717,980486897386778786308777385990),(1718,42540468498608193416901851415195287584),(1719,71335183677961896250146981),(1720,15827743286948584955924),(1721,10330613559581013680153),(1722,436878303664775193),(1723,9445872493554614640766),(1724,2576170576490284032236265043787782),(1725,120960776315076),(1726,118761551593565),(1727,119989614149839496648482822),(1728,76775054691298201908691142),(1729,1582216129874555527191914881269764),(1730,1441187617906696224),(1731,623968932592706524656005816372),(1732,129665153358410437695766560),(1733,9224407969235293659286),(1734,76472638611309125105328276),(1735,12987016787982040104992),(1736,76776124651994073097543806),(1737,37783433377473436580323369),(1738,9335137999115062558772),(1739,980545229865414659283519406086),(1740,1947304454500553425822304320954374),(1741,628949710806950531974747799715),(1742,208915598811243),(1743,1445717607155310617),(1744,7728132912560442328300536864120852),(1745,29058572308),(1746,517249969199395741771411336494911381028870),(1747,6862760788310314188820),(1748,21103644591356310488466182758950109190),(1749,10920981453922506186790),(1750,170158797617887948390144828080598986915846),(1751,15385971725539604209717),(1752,7708078258234493011926402763825158),(1753,9335137991964142837856),(1754,21104029944759379108411043335368843270),(1755,169328347652115),(1756,419240837358325359305714266051415610802180),(1757,571992890763812896),(1758,14648101939498054787078),(1759,118780098020886115820675078),(1760,7708078285741688073339318464585778),(1761,3246919720087664664584),(1762,16175136993),(1763,106390084249006641368277017),(1764,13023797650400015990792),(1765,4138077081123561902506967917707388),(1766,20771337609745775615846075549136060422),(1767,34897588905747242048526904359027362016118834708508),(1768,980472087565801094244515168262),(1769,1387210944106897428),(1770,1801509126556827678),(1771,140203303641304),(1772,1441205211434975257),(1773,208915598762029),(1774,1085496718383702182),(1775,9335178533708785746077),(1776,141294761148480),(1777,13135468946347814060085),(1778,108203214755541699262816303),(1779,1148541614534836422),(1780,8032705742153564118512365650313222),(1781,14020912673430744506413),(1782,7221379650771543236786418746949652),(1783,208915598762085),(1784,13134644787066249257001),(1785,138002401026172),(1786,10330613552983339900948),(1787,1139536065151541452),(1788,15385147560757058314260),(1789,980545229865414659284123492358),(1790,53175367128014906097874914103143931910),(1791,1711437685778554909),(1792,1072120151775430226237511245853),(1793,116551789551637),(1794,109412279836804),(1795,15302172819),(1796,5111692145083851767524146886811677),(1797,8412724156710349348889),(1798,2398355981899217051668),(1799,8782597818727640525625098340900870),(1800,7727912519337753663579841274028038),(1801,1153061707440677054),(1802,10330613566178083414036),(1803,9445872506202085826686),(1804,21104029974469940051260169932947824646),(1805,20670750773),(1806,15975853262464066551861),(1807,9445881521099398168751),(1808,141302344581184),(1809,141295700803648),(1810,141295566585920),(1811,12013568064),(1812,572025879736934501),(1813,954857686586523697),(1814,1157519670690938924),(1815,1157541660789178452),(1816,1157557054086283376),(1817,66797763769219176452522016),(1818,1157548257858945120),(1819,4685981958109330366505),(1820,517249969381964668627612078815670905651204),(1821,1711437685778685997),(1822,4685896368825488023584),(1823,126037785108353634982600729),(1824,75566682328031935172329626),(1825,1126031314254446770),(1826,8412688192243149996164),(1827,262473817026211139639362863110),(1828,1139514622123343916),(1829,8376949638745599509925398699556902),(1830,140202833346653),(1831,169329086054420),(1832,140754603065531),(1833,58156280634436545555098157024400359444),(1834,980563363679120080605477978178),(1835,14563311640),(1836,66497819940297229112336524),(1837,4612217497064990793781),(1838,76775202269751642232078534),(1839,1603343596663906349),(1840,68614657803417266240544902),(1841,1026915278745280556),(1842,1603338648727339013),(1843,1947311891812675323878802223988742),(1844,9335178522162772295744),(1845,75566534542408513138040986),(1846,1139548709266366516),(1847,1139548160853377212),(1848,4686035995257544884256),(1849,5152276789468475225108085965226110),(1850,1153060609002873020),(1851,9335083948769620656224),(1853,66499000599488434212601996),(1854,9298244510966569345148),(1856,77380661380311127191584943),(1858,76170739305850543842598937),(1859,517250301749810843667535316035428029693958),(1860,1711436584656314445),(1861,9445872513900143796412),(1862,8080529691580627828893),(1863,8892389116999154548900),(1864,1950115816477630472),(1865,1153061707574919358),(1866,84628386437713650757320721),(1868,982944340645534065972954054660),(1869,66499000599488434414002316),(1870,1058449279075770522),(1871,126458737082518),(1872,14765694997),(1873,12544736280227311427604),(1874,77380587521250845002809429),(1876,21103786607843360405955800021114101766),(1879,1878069770264682516),(1881,1157550457016418404),(1882,141295700672576),(1884,1157548810836099116),(1885,1153060609606656188),(1886,140204712763580),(1887,292763116058681369),(1888,13134644792564009181252),(1890,131956697014313),(1891,23958298644),(1892,15301746793),(1895,162743827464240),(1896,1080987062314213425),(1897,1715930838636208179),(1898,131945757835313),(1899,9298239945234266333225),(1902,71334482607099957166186636),(1907,21103563432003405450316180622955118598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2313457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3232096c12d07cd 0x1f842d24c8d88ee 0x1f863658e748b4b 0xd1a73ac3cb1671) (w 0xd1e2a985931cbe 0x1bc0de8ac30025 0xb4462a847b091e 0x39ac00d4e798cd6)) (q (w 0x2f0a73fc2910242 0x1a5c34a847b0b52 0x22f2741c6cb1bbe 0x29ac4764e9785a6) (w 0x39b45e24ea791d6 0x23b43658a2d178b 0x202a736ce97117a 0x3aec34a847b0b52))) (q (q (w 0x1b2c5034eab8d2e 0x5be0b781269d5b 0x2f52758c42115e1 0x19741cf4bd585a6) (w 0x289232ec6ab0d52 0x392a75bc69508f6 0xdd42d24e4b8ba2 0x6242328e7086eb)) (q (w 0x3b0e14789e68b4b 0xb22765c38d0b8d 0x4a0b7c2c302de 0xc4c16188a303f2) (w 0x18fc31b83d107a6 0x2b8a164cb4d059a 0x228e501833b1b02 0x19ec5a6c7d30a09)))) (q (q (q (w 0x281a33dc58f0aa6 0x360633c896d1c6a 0x3632766c7cf0a01 0x35466d4d8d85a2) (w 0xc0c04d84cc99b7 0x35473a4ed98322 0x164c1d88a829ceb 0x12ec5a14a838aa2)) (q (w 0x201c40989e90eee 0x12be0b584ae8977 0x30a25dcc75f1771 0x38c0c94c2987a2) (w 0x33262768cc89db7 0xc0414b8cd31db5 0x97c3bb875f0ec6 0x2fd45fb881d04e2))) (q (q (w 0x1f46e847638cbe 0x37463bb875f060a 0x3b6e06a8d3119b5 0x32ee135825b1975) (w 0x207a08ec7210239 0x1c8602188410ea6 0xc1c4928acf10d1 0x1bc3ee430b8616)) (q (w 0xa525accb59029e 0x314c24e4edf9116 0x3b8621986a898a7 0x3e4771c2851ce9) (w 0x37a66f4870d1dcb 0x1f72774c39f0d4d 0x39e4247847b1cfe 0x19ac33c84b918aa))))) (q (q (q (q (w 0x39e62e286988973 0x138c3804eeb891e 0x1c066bc8a0f073e 0x27c41b885630f1d) (w 0x123c23d84cd07ce 0xdc6434886d089e 0x173c2ea81ef0411 0x1b2c2c1887904d2)) (q (w 0x1d141b886970d32 0x18c4141888b0d4e 0x26643e282950c56 0x125c4f48749131a) (w 0x38f43b6876f0eea 0xaac40f88690602 0x2f9c50a41ef8cd6 0x1dbc4c682951116))) (q (q (w 0x27c21b8c269130e 0x1a546ef83e78b52 0x36341b888790d96 0x7bc0ba817f0322) (w 0x19ac40f886910da 0x64643080e5019a 0x1a5c34a847b07cd 0xa720f7c6cb1bbe)) (q (w 0x261c3b7898d0322 0x218433581ef10f2 0x108451941918842 0x380c22f8c790ede) (w 0x217a0c8c19110ba 0x217a1b8ce031c1a 0x6441f3c86518ea 0xb441f3419190c2)))) (q (q (q (w 0x21841b8885d0322 0x2c5ef81ca8323 0x18ac1418a15047e 0xa546d580e501aa) (w 0x27a44c6873b053a 0x9b43b6876f0ee2 0x207c434885f192a 0x28b443c84b910ea)) (q (w 0x31e20e5c1910cd6 0x72c42e8e0314a6 0xdc65f8885e8397 0xf9e247847b13e1) (w 0x2e8a25cce030a6d 0x28b42dd869b091e 0x21741b888790d96 0x6440e588650972))) (q (q (w 0x217425c88648397 0x6440e582d3059e 0x81c1d08d828323 0x222c14a875b0e9a) (w 0x9a417082e31806 0xa542c48c7c8397 0x1d244c682090742 0xe5c3b6876f189e)) (q (w 0x21a0e5c2690396 0x5d402789f100d6 0x324400b81fd03f6 0x8407280f10fba) (w 0x207c434886d0396 0x4ac08882c303c6 0xb140928d251502 0x217c335828905b2)))))) (q (q (q (q (q (w 0x3cc33581ef10f2 0x217a027c86105be 0x217470181891922 0x13e430804f00d7) (w 0x19ac775812513e1 0x1c9c3df8eb08397 0x380c0c4845f0262 0x28b443c81cb10ba)) (q (w 0xb14088804f16ce 0x3cc144866b05b2 0x28cc3df404f85be 0xb4403588608223) (w 0xb7c079804f059e 0x126c1cf404f8322 0x6463a8827280d7 0x1dbc0e5c98d0389))) (q (q (w 0x63c0fdc30103df 0x1d62139c04f03fb 0xa245b58c3b024a 0xdc63358eeb01fe) (w 0x15c6548ba11779 0xb0c100889f0ac6 0xdc421182890552 0x1e00380f88743)) (q (w 0x1b2c6ef8e8b0f25 0xdc461d88d3024a 0x13a25cc66b0512 0x1c1d045378396) (w 0x319c60180f50e1a 0x1c84566810f18e6 0x1c543df83970712 0x108c06f85370ede)))) (q (q (q (w 0x63c62080f30cd6 0xb8417182d9009e 0x117c772400784e6 0x300c386887f0743) (w 0x1c845668c6704da 0x1c543df8dd9072e 0x37c00381cb0ede 0xb8c027818f0846)) (q (w 0x39bc45b400784e6 0xaa416182010aea 0x2b3407a866b0512 0x81464881cb0e2a) (w 0x12e60c780df0972 0x113c22f883f0d2d 0x1c846f48acc8a6f 0x1dbc38a87bf060a))) (q (q (w 0x1c25c85371466 0x3cc335842301be 0xb64027818f1882 0xe82003c27305c6) (w 0x324443f44b98e1a 0x300c38683a11102 0x2b340878c670126 0x1c543df83050e42)) (q (w 0xb3c16881cb0ede 0x3cc13982e3000e 0x37c211818f1882 0x3b441814007809e) (w 0x11ec74d404f8bea 0x16c40fc822484e7 0x2b0c0378368844b 0x3fc4238bff1cfe))))) (q (q (q (q (w 0x175449943a18cd6 0x36dc31582830d4e 0x18a477445378532 0x1d744db8c7718a2) (w 0x30c4191865d0a6e 0x844b488b10aa6 0xe842b18369037a 0x5ec1398bff1cfe)) (q (w 0x224034804f02ea 0x211449486790ff6 0x3bac07f80df108e 0x2852027c8930cd6) (w 0x2ed43188a910d62 0x1dbc4f4898d1332 0x37c13489870eda 0x1dbc40c804e84e7))) (q (q (w 0x19e413988cd0396 0x7ea027c4250256 0x1eec24e41fb980a 0x2e5435484390dca) (w 0x5ec3b089e9055e 0x197c14087550316 0x13c47f8c811a56 0x21cc422894503f6)) (q (w 0x113c751404f800e 0x15d42be87310c82 0x2a72139c66b0586 0x123c34c88b10b06) (w 0x26dc3a6827317fe 0x37c0e2875d0eb6 0x49446682c303c6 0x19ac16c8289058a)))) (q (q (q (w 0x9ce21282df01e6 0x9a41398ebf1125 0x3b441824273919a 0x30142fa81cb0ede) (w 0xb7c079827306e2 0x1c439804f05b2 0x318c21b846e809f 0xc8e705887284e7)) (q (w 0x13e003804f1cee 0xb7c4c88771130d 0x324445843a19902 0xe8407982d1180a) (w 0x7ea1d0c0df119a 0xb3c16988ff05be 0xf2c08d41fb8742 0x9cc1f443a18792))) (q (q (w 0x1bfc3d887230742 0x31ec17e817b0dca 0x3604458841f04c2 0x79433c8845128a) (w 0x26dc3b88a93055e 0x1d744c887610e36 0x197c16f82810eaa 0xb4419188ff1902)) (q (w 0xc8e43980df0256 0x11be1308a5305f9 0x14de6478b011915 0x30142becaed1161) (w 0x21cc0fd88cd0646 0x22c461588728647 0x36cc1678c0511fe 0x13c0fd896d0646))))))) (q (q (q (q (q (q (w 0xe22003c00710e6 0x22bc465895d1b3e 0x22ba027c00710e2 0x32643b8873b0dc6) (w 0x7ee003887112ba 0x25740c78d9f0749 0x3ca191c0f3115e 0x7ec16c82df06e2)) (q (w 0x3244457404f809e 0x9b475f41fb9196 0x224443888af0cbb 0x2242027c007009e) (w 0xb3c1688e2b1d7e 0x1c438804f0646 0x19ac1688eaa809f 0x63c51681fa8647))) (q (q (w 0xc8c44880d70cd6 0x1ac416781fa8d63 0x63c191889101ae 0x36ec07941fb92ba) (w 0x13c717896303f6 0x1c438895d031e 0x325442f40078cf2 0x11743f388130eee)) (q (w 0x7f4027c87310f6 0x7bc64a41fb800e 0x7ec02788b10d63 0xe5c059404f800e) (w 0x11743f388130eee 0x21a440f887310f6 0x9b452a41fb90da 0xf1460488b88e43)))) (q (q (q (w 0x13c17081fb01be 0x36746d64751800e 0x62c40687e71962 0x37c0e28a551322) (w 0x115463e47598ca6 0x1e4e4c68eaf052e 0x25142fa8ed10eb1 0x7ec4b788451252)) (q (w 0x13c17182e10ea2 0x3b64059404f800e 0x21b442f8cc70976 0x204c3bb881f10d2) (w 0x11743f388110f8a 0x217c1a580b283f7 0x1ddc40f886910da 0xb8422e87e71026))) (q (q (w 0x2ce439887b03f6 0xc9408789cd159d 0x37c318888b00a6 0x1c5471f851483f7) (w 0x157c693810f0c6a 0x25dc47d802100a6 0x37c31881fb1116 0x75c4c088551272)) (q (w 0x215421180219806 0x63c62080f312aa 0x3a12029c3c505b2 0x150c56783170a2a) (w 0x16f414c81e10c62 0x37cc4c689990dd6 0x1fec38a87190c6a 0x14c0448bd100ae))))) (q (q (q (q (w 0x3cc4c0842301be 0x14e1e2818f1882 0x108c029826b0041 0x3104079895510aa) (w 0x63c64888d505b2 0x1d4a010c3c501be 0x1dbc38a8dfb0972 0x8444d845f1466)) (q (w 0x255442a842301be 0x7f445c82e3078a 0x13c05983c519ae 0x11543bc4021800e) (w 0x5ec37d837d0aca 0x331c65a8a990fce 0x1dc440686a70602 0x194c3aa899113d2))) (q (q (w 0x1fec13c877c809f 0x75e2348e7080a7 0x16dc28b863500a5 0x13c0e241fb8abe) (w 0x21144948945009f 0x127435244b99162 0x32dc3dd85650977 0x194c42289450dca)) (q (w 0x1d544f482e105c6 0x1f9c22a8a9906fa 0x22c23a8c991101a 0x26443b88751196a) (w 0x844b784b9038a 0x1e3a010c0070166 0x1f9c2b2837d1b7a 0x26344d586a71532)))) (q (q (q (w 0x1db43b7849713d2 0x24944208c9911f2 0x2402059c6531282 0x161c4c689ab1b7a) (w 0x125e6ec8ab90ede 0x210424b826d115d 0x25943298941124a 0x84003887112ba)) (q (w 0x1a9425a809c892f 0x11846ed856500ca 0x27a44d587e71202 0x1db43b787731572) (w 0x36c65a826b00ae 0x36f414e86f51806 0x1fda032c653031e 0x36c067888b079a))) (q (q (w 0x2dc14287f6813b 0x12cc04e810901f2 0x159c2b2870d0d4a 0x1f9c6a68c0308a6) (w 0x1dc4406834b1532 0x1d744c889e90e36 0x382401880650eaa 0x63c4a089251082)) (q (w 0x22bc17189650ca6 0x21c44ae89650166 0x2760248d8a8063 0x1c01084970061) (w 0x1a9c03586a8800f 0xc63f08c348043 0x2e84266818d19e1 0x1a9c24d85d50b9e)))))) (q (q (q (q (q (w 0x243c1f486290d52 0x108c5d688371216 0x230463f820c80d7 0x305419789170b82) (w 0xb4439886f70b06 0x197c32d88f317f2 0x2f4401086270c52 0x1c6c41b890b121e)) (q (w 0x2eb43ad89a10e9a 0x221c22d844f0846 0x27a44db806b08be 0x7143ae87c50eaa) (w 0x229448a886701be 0xc616880308043 0x46c11d871f0df5 0xc447982af1526))) (q (q (w 0x1a9c24d8d71110e 0x2f2c31886290d52 0x2eb441b890f07d2 0x108c38d8bd1136e) (w 0x19ac534403181be 0x1a9c11d856a80d7 0x197c1408a930d52 0x116c443806b11e6)) (q (w 0x2f44018844f08be 0x108c06f88371216 0x246c71288a50e36 0x1d743b089e90042) (w 0x244c33c81c50eaa 0x860038867122a 0xc6247847b1781 0x20e46648d3d0e55)))) (q (q (q (w 0xc462a872a8167 0x219c1f783170166 0x1a62059c66b1a4a 0x17408540b78b7e) (w 0xb44059449781f2 0x1b7c38684968167 0x2cc4798b9505ce 0x18446b88917110e)) (q (w 0xb6441b890f17a2 0x28cc40c87390e2a 0x1d744db84231796 0x219c06f8915038a) (w 0x1c0108913114a 0x49414482c48167 0x19ac39885bf1782 0x2f224dc6d505b2))) (q (q (w 0x1e3c36c815b02be 0x18b41928c691956 0x30c42c28cad0c5e 0x160c48b8553065e) (w 0x243c16887310936 0x2f444db88371216 0x37c48a84230e36 0x5d457640bd90ce)) (q (w 0x8433c80bd097a 0x221c228845b089e 0x1bac3ae80b308be 0x24540e2875b1342) (w 0x229400388671226 0x3adc03540b3800e 0x19e400382d11c4a 0x28aa059c66b0166))))) (q (q (q (q (w 0x117c05eca330e2a 0x125a192c42301be 0x37d2197c0df1cea 0x113c43384bd02ea) (w 0x2f4436f870d065e 0xb9c14c875d0e36 0x2cc479828105ca 0x20dc4878325110e)) (q (w 0x244c433842301be 0x1c0108679122a 0x2f02010c007114a 0x16541cf40b38b8a) (w 0x49445482c4864b 0x85448e432f8cea 0x245448984230042 0x1f72003c00710ce))) (q (q (w 0x1c43140219246 0x1b2c5e28e82842b 0x125e5f988ec873f 0x3b547678b971d61) (w 0x239c0c7849b91da 0x12ce003839f042a 0xedc5f287010fd5 0xaa447480f50aa6)) (q (w 0x4940f18201181e 0x160c2ba8c3b0586 0x19ac1b887310512 0xb7c17182e101e6) (w 0x116c228849705b2 0x3b5447684b3089e 0x238446e882f073e 0x85400388e70846)))) (q (q (q (w 0x1f8460888e8873f 0xe7c441845f0936 0x85400388e7031e 0x71c4ef88ea873f) (w 0x7642a1854f11d2 0x172c02e81e11842 0x1dc44f4873b0d4e 0x197c16f8ba50eda)) (q (w 0xb4474b80f304c2 0xdec1308d1883b3 0xc046638cb50056 0x1dc409a83ef060a) (w 0x1c5438b87271332 0x117c1dbcce901b2 0x238441781d91106 0x239c1cf818f0846))) (q (q (w 0x1f8a0ecc215000e 0x764450421588f6 0x98461041d9800e 0x11460118d82873f) (w 0x2c3222dc9991619 0x123c05b449798c2 0x1c3407c8d0a816f 0x105a24dc2e31806)) (q (w 0x218a259c3d701f6 0x12d647786531362 0x126a25cc55f11d1 0x108c0c788e1105e) (w 0x126c3bb8cb48937 0x203437787a31796 0x117421187e71026 0x12d443188a111de)))))))) (q (q (q (q (q (q (q (w 0x12d6021870e8937 0xf6c00381d90935 0x126e3e28c6683b3 0x39fa2b5c0b50969) (w 0x32c038863707b2 0x32e0908c5f1cb2 0x239a1ecc18b0df5 0x7660ec83db000e)) (q (w 0x19fa2bac5930bd5 0xc3429345cf88aa 0x1f4456843098612 0x196e521859d101a) (w 0x18bc316812d055d 0x2052096c4fd1bda 0x3a44409470184da 0x64a387c26d1c76))) (q (q (w 0x331c64a830505c6 0xb7c3b1475184da 0x26b44e347638502 0x1d623d8c1770efb) (w 0x275c3f1c2e105c6 0x220c411888d1112 0x205632987b104da 0x75a41fc4e119f9)) (q (w 0x36743c941d78306 0x37c690831f1356 0x1e4e2128b3708ce 0x2443028e910fe9) (w 0x12c418287510132 0x23ee1368db503b2 0x248e73f86730035 0x34e223ac475090a)))) (q (q (q (w 0x11546d48099012a 0x26ac3c2867f0c0a 0x21b447d876f0ee6 0x1c04431881f10d2) (w 0x34042ca85870ca6 0x23ee136854d0ba2 0x230c41588c70eb1 0x53a4e3c26d117a)) (q (w 0x1214038842516ee 0x10c422a83c91786 0xc1465a81751b52 0x20542ca858703b2) (w 0x1c0417082e3138e 0xd941368d010ca6 0x36a24e6c5d10a9a 0x181422a89d7876a))) (q (q (w 0x1dcc4d587850cfe 0x16542c389cd0ede 0xd944e38b6b059a 0xb84171881505b2) (w 0x174468086530e02 0x9b43ac826d0a9a 0x194c38082e305c2 0x11429681de902b)) (q (w 0x1f6a296c0470082 0xc1c46e83091a42 0x15342e8852d102a 0x27b4637481584da) (w 0x205447d49cd989a 0x194c136854d139a 0x9f60f9827c902b 0x9b45fb881501e5))))) (q (q (q (q (w 0x23ee13687e2902b 0x24c44758877009e 0x205640a884d129a 0x1d7c08c80b91769) (w 0x19fc4038813087a 0x1bec22a83c90e3e 0x194c52a818b1b52 0xb8416f80df1b6a)) (q (w 0x1d7c0e240b985c6 0x19fc21ec8130233 0x1a8c05c49df8ca6 0x2e64ef84670bae) (w 0x1602351c0df14a9 0x27a425d49ed981a 0x12c425dc29d0eaa 0x1eec06f865303b2))) (q (q (w 0x2e4351818b0dca 0x277c22a82e305c2 0x37c32984ba8173 0x36a437285d70f76) (w 0x119c22a80b904d6 0x12c417082e313be 0x21e405cc04f03b2 0x254449a897b11da)) (q (w 0x2dc225dc81510a2 0x2ed2351c0df08aa 0x15b43af81eb0506 0x1de4403881309ce) (w 0x1bec3a182691b4a 0x30da0f5c92f04e2 0x2a6440389e9093a 0x1b943dd86a3125e)))) (q (q (q (w 0xb8417187e304e2 0x5ec0f5456d8ca6 0x3204658845504be 0x26ac75782ff0602) (w 0x207440c87770ebe 0x217c06f856d17be 0x22dc45a85d11142 0x12ec41388a71156)) (q (w 0x7ae0ec84b10ca6 0x41a25dcc170539 0x1dc438b873b185e 0x15b60c58cb500ae) (w 0x1a8e6f9878d1939 0x26044778c1d10f5 0x36a20f5c1eb1172 0x26ac33f8d9d08aa))) (q (q (w 0x36d432987510ede 0x24b42a9820e8ef3 0x2440f0420f860e 0x9b43b78739060a) (w 0x2460ec84b10ef2 0x2423bcc8690756 0x1e36329867f1356 0x36743ddcedf0f1d)) (q (w 0x1154048898d1356 0x21a43bc80e50f1a 0xc6437e40918aae 0x20440c98099011a) (w 0x119c2ca8cb113fe 0x218c4348db50122 0x9b432981d90962 0x23640f82e305c2)))))) (q (q (q (q (q (w 0x2462ad84eb1941 0x172c2c785f710ea 0x26ac39d86a71532 0x1db43b7877113d2) (w 0xc66136865305fe 0x52403781210f8d 0xc6237ec0ff029e 0x23642f81eb011a)) (q (w 0x22ac13685571399 0x3b9a046c653011a 0x32b402e81df008a 0x1f443a082e10aa6) (w 0x204c3bb8cb5101a 0x163c13686530cfa 0x174581853a8ef3 0x204c3a08d010b96))) (q (q (w 0x9b42ab86530cfa 0x1de447484eb0ab6 0x26240a5478d8a3e 0x484160821303e6) (w 0x6ec16687c708ea 0x165c5fe89c7037a 0x20c4441878d0b06 0xb6432987b111d2)) (q (w 0xb7c07982e305c2 0x7ac0ec851f0ef2 0x2444744213811a 0x2a642e585f70b1e) (w 0x27a44d5873b0d4e 0xbfc3b6876f0ee2 0x1b8a23ac65304da 0x3043e345f78c1e)))) (q (q (q (w 0x170c19586fd0296 0x2dac5e1848500e2 0x74415189891d1a 0x74607f88310512) (w 0x84e0f5821308e9 0x83e107884911f5 0x2dac2c08e0504a1 0x1dc46558ccb020a)) (q (w 0x26440c5871b0dd6 0x71452a875d0eb6 0x160c5fe81bd0376 0x38ec6ce8a99138e) (w 0xa2408c87a91026 0xb643d8826d0d3a 0xb7c07982e305c2 0x13ac5b8845508ce))) (q (q (w 0x83c329855b01be 0x84c358851f0ef2 0x2382082c08d03d6 0x313440e875f038a) (w 0x4160468653020a 0x115421e8da50eb1 0xb841718b7108ce 0x22ac45388270ca6)) (q (w 0x17e417f420f81be 0x26444f487710d4e 0x2a643c78dbd0eaa 0x119c22a843d1b3a) (w 0x228406f820f16e2 0x41441388a71156 0xeda046c653011a 0x1d5a082c18308d2))))) (q (q (q (q (w 0x26443b8880d196a 0x214445b8975038a 0x83e476893512a2 0x1743868cdb18b5) (w 0x1dc465a8c03084a 0x7143ae89910e36 0x2a642c18a57062e 0x156c08c87a91026)) (q (w 0x277c2338455041e 0x214445b82e105c6 0x13c47680df12a2 0x254449a887911da) (w 0x7ac04688b710a2 0x23ba046c87b009f 0x30744c041eb809e 0x7ac046804f1172))) (q (q (w 0x2360bd8ca4809f 0x1eaa082c4250209 0x1374253898903e6 0xeec242807109a6) (w 0x20c45b582cd1786 0x7ac082888283d7 0x196c45e842d1552 0x23ac41788e111d2)) (q (w 0x1b4416c82df01e6 0x512082c33b03b2 0x2b401788010576 0xf5c18983c100d2) (w 0x10644c48b25010e 0x7ac15282eb05da 0x2aa441882cd01fe 0x7b40ae82b0805f)))) (q (q (q (w 0x2c3d98747093a 0x1fdc06882870dae 0x175c20a83c719da 0x2d0c35385d9092a) (w 0x764258876113d2 0x212056ccdf0ca6 0x331c1a987e71bde 0x1dfc4038cb518ba)) (q (w 0x42a042c05d0eda 0x2b406e8cc10e2a 0x12546a4854909c2 0x152404289e91686) (w 0xc7466f805d0cb6 0xbc0794085884a 0x764368842d010a 0x220c470882f11ba))) (q (q (w 0x23ac32d88bd03ae 0x218c027810511d2 0x13c0ec8b870676 0xb3474681ea805f) (w 0x1b4416c82df01e6 0x2b616681d0810b 0x3762ae8dc503b1 0xbe450804f005e)) (q (w 0x1e3c280888b0f99 0x3542cd858b09ca 0x297c67d8cdf01ca 0x207c43a8555063a) (w 0x18c41f1886d10d2 0x203414a829d0fce 0x14043eb87d10ebe 0x21dc43a84e1063a))))))) (q (q (q (q (q (q (w 0x1f4428040e58ca6 0x168c33f862f101a 0x157c07241058ca6 0x7646e285430aba) (w 0x2e2072c02f009e 0x1e8205cc9731092 0x51602e89310a9e 0x7645c389490171)) (q (w 0x27b205cc1450c22 0xbec38d86eb0ee2 0x2bb43ae875b1322 0x17421280df038a) (w 0x39406e80b8828b 0x217c05cc02f009e 0xf45928ac681bb 0x137419a8197001a))) (q (q (w 0x16f41dd8071072a 0x3cc1668b6b1886 0x39636882d905be 0xbfc0bd818b0321) (w 0x10b455480e50602 0xcec32d85d9113e 0x17d40ec83db116a 0x21fc45588270ca6)) (q (w 0x109459b844f16b6 0xc7469088190ede 0x4643d440e59166 0x35143db8c528233) (w 0x26444068def0dba 0x39428f81190d5a 0xc7469087151032 0x17d40ec84b11166)))) (q (q (q (w 0x37c45588a70ca6 0x109459b845508ce 0x4661b0824681cb 0x3740ec8b8701c9) (w 0xbe027802f0172 0x2e62588c3f1569 0xbe0ec804f005e 0x220c027c48700d5)) (q (w 0x1d4402d8b2a81bb 0x9b43bb87411c1e 0x160c3b5886081cb 0x74618e85051766) (w 0x383c0ebc04f10b9 0x2fc407981d10fae 0x207c434886d10ea 0x74676286cd10f2))) (q (q (w 0xfa41f683410c09 0x380c70787a90fea 0x190442e844f078e 0xf6c4cb8a3d0d26) (w 0x9b44368869103e 0x21720f5c66b0aae 0x1fd42398e0f00d6 0x16fc2d685ff13e2)) (q (w 0x3cc14481eb0b06 0x1b3425885d10ec6 0x9b44368869103e 0x10b450941eb8aae) (w 0x21e40f58876841f 0x7440ec86cd041e 0x7460ec802f10c6 0x2a7c70181d701e5))))) (q (q (q (q (w 0x29aa0ebc6cd053a 0x14042708877085a 0xc740eb875b1342 0xbc1ed88750aaa) (w 0x7444318b8703b2 0x5d469c41d183b2 0x121c03584bd03af 0x19e41ed8d1f1106)) (q (w 0x1b344768ed500ba 0x2b1457741eb9d8a 0x120c565421399d2 0xbc0f581d8848f) (w 0x29446f6428783a2 0x1c544cc87cf07de 0x13c44180d919d2 0xc742aa84250cd6))) (q (q (w 0xdd42b482ac8563 0x115c09683530c62 0x26643e7870707d6 0x1c5438c82050ec2) (w 0x36467482d50e26 0x155402e84250256 0x1e741dc412d863a 0x31246df859f0316)) (q (w 0x30b4282835305fa 0x26643e787870ee2 0x1cdc39c873f0e76 0x76425882611842) (w 0xc742aa805d084a 0x320a15dc2df0cbe 0x220c0968a87048e 0x19e415d8e6d117a)))) (q (q (q (w 0x238441788dd0bea 0xac407982df0cbe 0xbc47481d90d9a 0x225a096c1d1050e) (w 0x3ca123c8991c6e 0x1b345fb8d1f01ba 0x83c4768ed511d6 0xbc366812d170e)) (q (w 0x28ba06ec1d103b2 0x370a096c3db183a 0x2262143c05d084a 0xaee0278287183a) (w 0x91c195c4870979 0xa0414981750306 0x4b410782bb01e6 0x37c366867907b6))) (q (q (w 0x2252096c05d084a 0x225215dc04f1b86 0x5d433c81830656 0xaec07982810526) (w 0x184409683db170e 0x37c02e84250d9a 0x7440ec802f01ba 0x234c71b88d081bb)) (q (w 0x37ec399834683a3 0x76c0228c6f198e 0x38dc4ba41db84c2 0x37442f42bb92e6) (w 0xcae195887e866b 0xc746b085430f4d 0x1d6c4db89a1084a 0x228406f81c50eba)))))) (q (q (q (q (q (w 0x76401788b3066a 0x174419f433581ba 0x18bc1078425116a 0x60c13483d5060a) (w 0x13c5e9887f113e 0x217c06f88b70d9a 0x76401783351142 0x60c195433f81ba)) (q (w 0xcfc0798c4102ea 0x7641ed88a110be 0x2e1c06e802f0cf2 0xf62017c1d9066a) (w 0x1046cc40dd82f6 0xcae314849683b3 0x38ea08fc11f16b1 0x42219ac269157a))) (q (q (w 0xc1219fc18301b2 0x3f40434341830e 0x49c72043478092 0x3541428296824f) (w 0xde1c7803681ab 0x1cba1bac42d1a45 0x16ec73e438f8b66 0xf5e1ed8942876f)) (q (w 0x32321ecc9bf0e39 0x12473043e388fe 0x10f62778ac887d7 0x248a22bc665194d) (w 0xb3c1124475859a 0x125e1698eea844b 0x3b6a191c5330645 0xb441b8449d850a)))) (q (q (q (w 0x139607f8e7286e3 0x392a228c08b08a1 0xe6473345818c86 0x183e43789648baf) (w 0x107232dc0591675 0x15242ba441d8c46 0x15162a285ea8aeb 0x47a1b9cc6706e5)) (q (w 0x10ac40b411f859a 0xf6633283d88bd7 0xd6a228c04108a1 0x16472d435b884e) (w 0x15d613285748c47 0x220208fc0ff023d 0x218a356c2d1059e 0x2f3a358c02f00b2))) (q (q (w 0x26240a746fd81f6 0x5ec2ea87028e0f 0x1fb4181834f0bfe 0x1f441da87770f0e) (w 0x13f45ee87d70faa 0x190c3bc44fd863a 0x1ac402c88e111de 0x22b43e345d5805e)) (q (w 0x3a341548bc301f6 0x3fc1668b6b015a 0x155c4738365117a 0x1754474855b0fe6) (w 0x190c47582d90d3e 0x187c47787b11106 0xbc02c82890d62 0x17427e45d58bea))))) (q (q (q (q (w 0x9b43218621084a 0x23a42c785530d62 0xbc02c88ef0baa 0x12540ba8c9289fb) (w 0x1aac1818351089e 0x27a43bb87831346 0x1fa43fa87ed0f0a 0x3b3c5df834e8607)) (q (w 0x17fc2c18a57062e 0x2b429d85cb0606 0x155c02e88e7085a 0x34d419b84250fe6) (w 0x22f427e855b09d6 0x23ac1ed85d5066a 0x220c136869d0c86 0x1ac430f88ef0f62))) (q (q (w 0x2b62fa802f00b2 0xbfc3b8873b1d9d 0x2b407982df0607 0x17d4017805904da) (w 0x2b601780591142 0xcd6009801d18d5 0xba27ecce91141 0x5642b545d580b2)) (q (w 0x1b3410781ea82b3 0x23ac05686b10bea 0x2b6450802f0c86 0x17d405687f311cd) (w 0x2b62ea802f0d62 0x11602380450a55 0x19fa023c549107d 0x152427085010fa6)))) (q (q (q (w 0x15ae1be87248a57 0x181a10ec2610439 0x1e1428281e10686 0x1dc43b987cf0e76) (w 0x21922eac5930ede 0x11e423a461f8af2 0x32e06586218916 0x18dc5d1838d0805)) (q (w 0x175234fc6970d36 0x1a62355c55304da 0x194c6c946b1946a 0x3a407587dc8e07) (w 0x1c9674689f08e27 0x218c02c802f1cad 0x300421f8a388e5f 0x2a62399c3cf13a6))) (q (q (w 0x33dc2c7862f1632 0x217239bc6530aa6 0x113c240867f1c22 0x194c4368869103e) (w 0x37bc2cd8c7c8ea3 0x18cc27f8e65120a 0x16470787d71026 0xb22319c5550ca6)) (q (w 0x2761668637013a 0x1c4c0068989023d 0xb3407f8a790fba 0x188c432863310ba) (w 0x28e41e3863707a6 0x345443b886109c2 0x21e43688a450aaa 0x21a440f88750e6e))))))))) (q (q (q (q (q (q (q (q (w 0x21c43a8865310da 0x275a08fc059005e 0x1fd44098605120a 0x34042c385951c1e) (w 0x1c4c202462384da 0x188c42e80ff013a 0xb641b2886510c2 0x207c38085d11c6e)) (q (w 0x153c329886d10d2 0x1b44503409d90ee 0x21e43a8809c86cb 0xbc438811f06ca) (w 0x16c69c409d80b2 0x2a641928187830e 0x383c3118813120a 0xc962ab82e304da))) (q (q (w 0x1c3c51883ad08a1 0x9b4329859713c6 0x3a3461c46238aae 0x188c4308b6b059a) (w 0x21a440f832510ba 0xbc438875110da 0xa2417082e305b2 0x16418c82df10ca)) (q (w 0x47c1b2809d10f2 0x1a7419d8732813b 0x21dc43a84e10a92 0xc661e78c00823f) (w 0x190421f84ef07d5 0x27cc60084490542 0xcec192c3cf13a6 0x27408f869d0893)))) (q (q (q (w 0x47e02c802f10e2 0x3fc1af83610ced 0x1c4c68483330c82 0x280c6bd821b09be) (w 0xf3c4a388751472 0x27c4140861e8c47 0x113c24584790b46 0x345443c88610c46)) (q (w 0x1a7443a87030aaa 0x19e402c802f10e2 0x21cc70c885d0ca6 0x207c434886d013a) (w 0x102c1e883268c3f 0x14e438985dd080a 0x218229cc4eb02e6 0x19d40dd886518ea))) (q (q (w 0x3774305832717fa 0x34240e78cc50c82 0x280c6bd821b0e26 0x21c429c804d079e) (w 0x284c2ad8059005e 0xcb401041cf89d6 0x177452b8cc50802 0x122c23c89f10b4e)) (q (w 0x156c50986d3039e 0xbc438869d0c3e 0x386442e867900b2 0x21a4436809d10e6) (w 0x1cbc431811f103e 0x300c09782fc8043 0x1f4130805f041a 0xb3c14e885d10c2))))) (q (q (q (q (w 0x1ddc3af874f0a66 0x301c43587d710ca 0x28e431b86930b06 0x21b4434881f09c2) (w 0x37f202fc8750d3e 0x218435581db0e7a 0x219429982cf10ba 0x3945f887d70fea)) (q (w 0x17c43b8a6b10f2 0x21b4434881f10ea 0x1b3423f869f0962 0x27602c802f10e2) (w 0x16fc2d689d913e1 0xa2433586930a0e 0x21e443b8e3710ca 0x150c04e83650ab6))) (q (q (w 0x21c4366847f0c9e 0xe4a04ec059005e 0x218443280e58b06 0x9b41228bf10a8a) (w 0x17a08fc87510f2 0xbc438811f0d96 0x17e43a854900b2 0x17c23b833b0631)) (q (w 0xbc438869d10ee 0x218202fc09d00b2 0x1fd42ea860701ca 0x207c0c48e0f060a) (w 0x154c136886d10d2 0x39643988790762 0x1fd43f5875f1b5d 0xb4434c85830c0e)))) (q (q (q (w 0x21cc1d880e510ba 0x2194335855304da 0x29ac04e887917e2 0x304a072c87500be) (w 0x122423b89f1079e 0x2fc4432828901ca 0x21c402f8a6b10f2 0x1c9202fc059005e)) (q (w 0x2de16886d5016e 0xc1416c818910ba 0x359c3fa8777192a 0x38dc43282890cd6) (w 0x242072c26d0ba2 0x1dc439d8d670b96 0x47e2ab87730f0a 0x3ab443c826d060a))) (q (q (w 0xa2433580b6825f 0x325c64a886505b2 0x4bc0c4885d023e 0x27443980e510ee) (w 0x17c756887904da 0x17440488876816f 0x1e144a985570b96 0xc143b887730e76)) (q (w 0x2dc246885d0312 0x17c756887904da 0xbc438809d10e6 0x1cbc010887b00b2) (w 0x2912010c85f10c6 0x384444c405f8da2 0x24622784810cfe 0x1a9c2cd8def0bb5)))))) (q (q (q (q (q (w 0x204c40e8a99120a 0x1cdc32980591c1e 0x2de1e78080813b 0xc9c20140e588fe) (w 0x18dc3398675023f 0x25443298090825f 0x196a048c851126a 0xeec67041cf8cbe)) (q (w 0x24140c38a0e83b7 0x11ac4098def197e 0xb841718e0f08b2 0x2e9465e41878aaa) (w 0x1f44c88771192a 0x1a9c1be85650f1e 0x207454c867f120a 0x194c02c8e0f1026))) (q (q (w 0xc661358340848b 0x3a3a200c66b1ab1 0xbc472453989da 0x239405688ec8a8b) (w 0x190c4a788ea8acb 0x17562b286d10a8a 0xf0a2edc59d19b9 0x117441e87a51342)) (q (w 0x23a447788a111ce 0xf0e2ea854511ca 0x155418d859b19f5 0x162c21a87908637) (w 0x15163188b330b46 0x35c3198631165d 0x365a2eac05d0306 0x1ddc2ec8cb501ba)))) (q (q (q (w 0x204c36b86d913d2 0xa0c1428321100e 0x194c2d181050fce 0x222c6a545d98aaa) (w 0x38f22eec0591b7a 0x286a305cd391ad6 0x135c11783c1094e 0x182c0ba808d09ba)) (q (w 0x25044208059000e 0x1d6c4d08e64845f 0x10cc1178dbd0bba 0x1514216822f8f22) (w 0x17432984b11b86 0x1cdc4b186d10aaa 0x162c270831b000e 0x257c2ec844f1076))) (q (q (w 0xbc4208941124a 0x3d420e44a780b2 0x18cc2ea8187103a 0x24944a088411c02) (w 0x10742a2822e883b 0x176422784a7083e 0x138419d883b0b16 0x250442084b10a3e)) (q (w 0x155402e8653124a 0x1c39b89630da2 0x164017895f0636 0x1cd46638cd0845f) (w 0x204c00587770e82 0x1f9c14182850642 0x2e2aa85a3020a 0x10761dd85bd193d))))) (q (q (q (q (w 0x11b427185dd0f59 0x10c4405446d8f22 0xc5c190841d08da 0x24944a088410962) (w 0x1a9220ec891089e 0x10c4219880b03b6 0x350c2c1858b0f22 0x3454465841d19f6)) (q (w 0x151439b89630ca6 0x250449285550636 0x76e02c80070962 0xb7c1408b85153d) (w 0x15e43c880f3086e 0x12c401081db0ac6 0x24944a08059000e 0x258c3298d151196))) (q (q (w 0x2720edc31b0e6e 0x157400581db030e 0x2504420822f12c2 0x1554010805d124a) (w 0x257c39b89630da2 0x22bc02c8007005e 0xf0c02c802f12ca 0x24142cd8da8813b)) (q (w 0x1bbc6ad41db9bde 0x1f9c18b8813080e 0x3b2117c6530a56 0x8bc2278a030436) (w 0x8be1e7812b0306 0x2d0c18b8ecd1031 0x220c24080851af6 0xa8407d8495045e)))) (q (q (q (w 0x1744f98ae301ea 0x138421788bd11da 0x15247148653008e 0x21628f833b0c86) (w 0x8be21583cf1cb9 0x147c19d869d010a 0x26ac0ed867c810b 0x2c9c086826b0e2a)) (q (w 0x76e0c1865311ee 0x21601080850139 0xf0e2c78a6f02ed 0x2a6202fc42f00bd) (w 0x10762c786e3175e 0x109c6c38b4903b5 0x23ac476805f11ce 0xf0c41788dd11c2))) (q (q (w 0x10ac1e7805d0256 0x3fc61385ea83b7 0xb6416f80f30af2 0x39a1e1c05f0d3a) (w 0xd3c07b87090642 0x1e0c7438e551c2a 0x1dbc3b889ab0e2e 0x9ac1e18c9911ee)) (q (w 0x176c69c88bd04b6 0x239c19b8427031e 0x1074476805f045e 0x17432983db0d3a) (w 0x237441785550042 0x366a073c88311c2 0xc3c1998d0901fe 0x28246bd821b01d2))))))) (q (q (q (q (q (q (w 0x3de1e789470902 0x2740ed80e711d5 0x23da042c021010a 0x2282073c8f91692) (w 0x3a41874085810a 0x28240edc4030436 0x34fc1a843c38902 0x3fc1e1441d8996)) (q (w 0x39e0c780e688db 0x34e2042c08511d1 0x282c1a744a784c2 0x17438b87831c2a) (w 0x21447744cb884e 0x1ee407f88d0810b 0x28e410d80e909c2 0x7a295c4811412))) (q (q (w 0x166e202821b01d2 0x60c06b8a530601 0x3ac03787068bab 0xf4c53c801f001a) (w 0xb3407f859b0c6e 0x204c4828da8803f 0x166e75f8e0f04d6 0x187e0e1803d1575)) (q (w 0xafc12b81d70295 0xb34029822d160e 0x1fea029c5bd00e2 0x187c1ca8637077e) (w 0xf602981c3007a 0x3a345ff80710b7a 0x2dac16680ff089e 0x2334449896d0016)))) (q (q (q (w 0x1cdc4228929108e 0xa242aa86531a2a 0x3a407587ee80a7 0x11b6164846c83af) (w 0x23439c898d1b79 0x7a30fcd3903c2 0x7e46988990902 0x154454c8ed31665)) (q (w 0x17c45a46238b1e 0x63c24d4633916e 0x194c62689451036 0x196e62587548937) (w 0x28e233bc5bd0c39 0x13842ec869f889e 0x17c2958823112e 0x194c68a8737003e))) (q (q (w 0x10c2cd401f8aaa 0x1abc38d858b020e 0x60c06b829d0eba 0x155402e831b003e) (w 0xc3434f81048a57 0x3544446430d860e 0x231c40e846d0ebe 0x1554186852b189a)) (q (w 0xb6432980591a2a 0x14ae16f80f30042 0x20ac41180ff0bd5 0x9ac33f8e87089e) (w 0x63c2658d39101a 0x194c68a869d00a6 0xf3c2aa830d00ba 0x61c00540538856))))) (q (q (q (q (w 0x14c6e18427108a 0x17417082e305b2 0x10ac1e78555061a 0x2514213849a80a7) (w 0xcec28f805900a6 0x3cc295822f066e 0x251c010869d05be 0x3b82029c42b079e)) (q (w 0x138c27d87911a86 0xa040e785a31666 0xf6c00f854501e6 0x12c42ea865300b2) (w 0x842aa830d0636 0x120418b8d7a803f 0x7c626888d1a86 0x10ac32980590aaa))) (q (q (w 0x7e01085d5079e 0x15e407f81d70aed 0x61e4b688cd1126 0x132e02c842701cd) (w 0x75c4f48b571989 0x113c54f8a030eaa 0x61c005855d01e6 0x132c422896d1126)) (q (w 0x16402e8555061a 0x1cdc21583cf0ca6 0x147c01085d5043a 0x14c00f822f0676) (w 0x3874409400b8d3a 0x113c08287e7062e 0x18cc27085471472 0x7e21583cf0c46)))) (q (q (q (w 0x35c2328da11bfd 0x204c47e86de80a7 0x17aa082ca4304ce 0x64407f83b3089e) (w 0x1efc6ec8105113e 0x1a743118a650ede 0x229c41388ab0ca6 0x63c213805310fe)) (q (w 0x7c458842b079e 0xb7c17182e101e6 0x14e005802105b2 0x274042800b003d) (w 0x26ac71c8dc0803f 0x132c3b78055131a 0x209c45388b11932 0x2c029801f1156))) (q (q (w 0xf3c32980850042 0x41a005c09d0856 0x1d7444a871b01ae 0x182c4678dbd08da) (w 0x3d424a826105f6 0x153c4f98ae30c3e 0xf3c4a389730676 0x252449688490856)) (q (w 0x7e17082d900ba 0x25d4762826d0c3d 0x24b4424801f00be 0x3cc170805d1292) (w 0x343200fc02105be 0x2c44368805382ea 0x3dc07f80f30576 0x3341998e0d119e)))))) (q (q (q (q (q (w 0xf0c5048d7b0436 0x7c12288950902 0x21241e789470d3a 0x10ac0058949125a) (w 0x12d200fc085013a 0x38540868cb5019e 0x1d744c8871b0ee2 0x194213818f00ba)) (q (w 0x386426582e305c2 0x16402e801f12d2 0x25244968849079e 0x274010842b0016) (w 0x2e00588b3010a 0x2df200fc0eb029d 0x226c4c687cf0902 0x9b43718ebf0e72))) (q (q (w 0x10bc05c83cf1302 0xf202ac5550042 0x136c35183b700e2 0x3fc1668b6b1d1a) (w 0xf6c69c826111aa 0x3b5c144889b10ae 0xf64bb85551a72 0x2002032c1db0809)) (q (w 0xf6c1eb84db03f2 0x53207bc89b059a 0x1f7c1db80eb1316 0x3dc03283d307a2) (w 0x260407f82cd00d2 0x95c130826d11aa 0xbb41758afb010e 0x155442b803d05b2)))) (q (q (q (w 0x3cc215889b12ee 0x63c2138dbb1b86 0x27402e805512de 0x21400589770042) (w 0x98a005c00b1172 0xf61368177134e 0x15621683650ac9 0x258c13685570c3d)) (q (w 0x17449289411082 0xb8402c802f115e 0x32d46de8c02810b 0x21204ec7770ebe) (w 0x36f40464085970e 0x1ddc3af8cc70602 0xbc49289411082 0x373c54c40f780b2))) (q (q (w 0x91407b8813103a 0x2504420865309f2 0x21402c802f124a 0x16401784b1115e) (w 0x156005802100aa 0x239401786a111cd 0x1a042c0550042 0x15404280f780b2)) (q (w 0x165c6ab89ee80ab 0x355c61b40858ca6 0x5dc3b6810593d2 0x21445e846d1106) (w 0x10bc329833b11d6 0x11f45e140859062 0x61e3398675025e 0x23ac04282d90e01))))) (q (q (q (q (w 0x13ac4f040858ca6 0x23b476a8187010a 0x10bc1b282891142 0x21602a800b0042) (w 0x2c1b28ed50605 0x3cc16f8055085e 0x10cc61b4085810a 0x36a4409881d0fce)) (q (w 0x22242ca8587013a 0x32d429689cd1a02 0x164329826d02ee 0x11ac6d2409d8ba2) (w 0x20644d58eaf120a 0xc145718495186e 0x229c43f818301ae 0x194c04e88ab104e))) (q (q (w 0x11403e409d85c6 0x1e4406b82970c5e 0x36742ca84330f1e 0x313461b8a990fce) (w 0x27a44c689ab0612 0x2743b6876f0fb2 0x1641ed86530ba2 0x300c4c6807c808b)) (q (w 0x35c0bb856d0ede 0x24c4426889704da 0xcec02288b5129a 0x155c45a404585b2) (w 0x237c61c409d8a96 0x4bc0c3c3cf1552 0x1140edc48103af 0xa2421784b10042)))) (q (q (q (w 0xc02022c09d0676 0x21fc40e81830eee 0x276329870117be 0x24c44268245112d) (w 0x76c04e88b5129a 0x8421784f9008a 0x75a022c33b0512 0xcec02288b70122)) (q (w 0x11621783650512 0x19cc09784d10621 0x13ac50983cf0c82 0x10bc1448045013b) (w 0x11604280550016 0x207440c83cf1771 0x76e140865317ea 0x76e0ed8bf11169))) (q (q (w 0x57421c80cf0ad5 0x2d0c4da8a991482 0x27a44c689ab055e 0x194c3b6876f0ec2) (w 0x57614082df00b2 0x7dc5c58141044d 0xf0c61c81bb138a 0xf3c5548a03128e)) (q (w 0x91c0ae82ff04ae 0x31d40e88091048a 0x22dc4a8893510a2 0xb7c27c833b03b6) (w 0x2c420a0c42f06ca 0x2ff20e8c18301ae 0xf0c2d783d31a7a 0x10bc1b2817304a2)))))))) (q (q (q (q (q (w 0x26d20b9c4eb0ab6 0xf0c0668cc5106a 0x12040edc3cf1406 0x194c5f8882910fe) (w 0x156c16f8059085e 0x14f4025817283ef 0x76a025c4eb0ab6 0x244469804b009a)) (q (w 0x7dc45b889918ea 0x1a741b281410ab6 0xb7c02c842f0ca6 0x8402280f303a2) (w 0x11604280550016 0x152025c675064d 0x19d44ec40858856 0x1904277830e8123))) (q (q (w 0x10fc33a8d7b0436 0x27cc5718c01017e 0x251c144833b1146 0xe45f04141879e) (w 0x101c28c85b50b6e 0x19cc33a832714ae 0x13ac50986410da6 0xa241e781410ab6)) (q (w 0x114c09f41738d3a 0x23243b085a5055e 0x39c47b876d0c4a 0x239c02e818f1932) (w 0x39e16f86531142 0x6ec2d1844f00c9 0x76e44988cd1382 0x194c3b68c4b02b9)))) (q (q (q (w 0x5760e8828100b2 0xbfc458826103b5 0x126c0e8815d1932 0xb7c07380590502) (w 0x109c47340e7879e 0x22c463a81da83ef 0xe740ae41db8502 0x7440ed8c9911f2)) (q (w 0x1b4c07381f700b2 0xc9419d84eb1426 0xb7c34e83cf128e 0x84042817301e6) (w 0x11602280550016 0x260202ac5b50a29 0xbfa042c0ad0172 0x2e613682df1b3e))) (q (q (w 0x11f464e8df311bd 0x39e1e78aa903ae 0xa24073809d0675 0xd944c080b901e6) (w 0x2594217800b0042 0x11445c8045010a 0x25942158140810b 0x27634e8a8d005e)) (q (w 0x39e017805911dd 0x19cc33a838f1a39 0xf3c32786410da6 0x13ac07389650856) (w 0x1a74144809d0ab6 0x10ac1e78b46813b 0x23bc02c80070d52 0x23dc3b680f513d2))))) (w 0x25bc213818f0602 0x3cc32f82df00ba 0x2c01088b9013a 0x5c045010a))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1008922873287327797),(5,16912474177),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,66498779238544706290942085),(16,8523358232),(23,69826907906113),(24,1139539363417530432),(27,15302434957),(30,508942494772469785),(35,4612235514213554298921),(37,9261319493223376789691),(39,1153060607928787101),(41,77380144799408472895103009),(42,8892375604550803497156),(44,974901),(47,132506655138005),(50,66498890031626627358892166),(51,195720318345317),(53,1153060607593242781),(59,14942214005766452543494),(62,14648101939498054819846),(63,9224218816401005355167),(64,633901773896604304574244364498),(65,140202431004822),(67,95668115996806),(70,119686534126683053747281926),(72,1017933926604693682),(75,3122256788917757960300927649347426896278781958),(85,9445818464107210014865),(86,69826572361793),(89,9335119983066211524672),(91,77380587633862830148223189),(92,4685981937218206638105),(94,1967621539120944757821159466278932),(99,1711436585461456925),(101,4543787170501123152868281863536787),(106,169330495365139),(110,118477608307068424572575750),(114,77380587633862830483767509),(119,14228357269),(121,1523770),(123,123159530430517),(124,152834129715218),(127,102815948365981),(128,309519165960714326864380141609),(129,1022603762192187832230591914085),(130,124829450079968415953330279),(136,13023815695588877836308),(137,85837127659277656353087508),(138,1157541660923494484),(140,77380624486819681036681421),(142,14610226662232278917138),(143,70730610047153344981147858),(147,41543222946071605709378039526515245202),(150,5132043908949492808949925469823001),(151,9261296970277639069883),(155,141295700901984),(158,1031441425878114438),(159,49479902519319),(160,76775276079250333454999739),(162,53800335212112142850662425),(168,1711436585461620813),(172,351306061514465296),(176,84628054283725385901481992),(182,119859250946199),(183,619035913036677177452637946002),(187,11806425149668885504025),(192,84628054184644544429195281),(195,619039238947888818818685386930),(200,2271823009066154195719340926566406),(201,1947304454500553425822304321011718),(202,1947304459941199242945950717706246),(206,15033704604),(208,9445872508951737442492),(212,84628054283725385901482004),(213,584378427639960483573290868876),(220,75868766168444007664091299),(224,15302230181),(226,169330495365145),(229,229253879078937),(231,572011034249224245),(232,4685765761137155219481),(233,126455515504802),(236,237708063293524588113074257929),(245,5132043909859802735499344355860505),(247,176477320945689),(253,72846230082835415831912582),(254,3579051192006268592153),(256,128654404575399),(257,191583502366884301248551732599959229192817736848343172),(263,140752992379105),(265,38386531012023421044498457),(266,1139532766213791901),(267,71636086715060426458071173),(268,9408924972660920434854),(269,990910679573217413),(274,9335110950025614958756),(279,1144039664711803078),(283,9408970009756571443397),(286,1153061709118423103),(292,15436439719),(294,131403183644834),(295,58491711424078890621701320873661898772),(298,140753059455189),(305,1333127615330197529),(313,473729549459023703516738106775474431811604),(314,1139539363417989184),(317,42540427933788688125379713754247438420),(318,8855279425829293351056),(323,3136239255646212694041),(329,26598323611591230288461832),(335,76473782489601626667851933),(344,42540427871876570492652336797343621145),(350,131956832239721),(352,855787295844155546),(355,9445881516150992199878),(356,534854480056560543610554261638),(377,1148522920890466438),(380,102767106765392143265890329),(389,1531340427444641845),(391,887298196832829572),(392,1053966022762799317),(393,950348591616016516),(394,1022406185653944452),(396,1441187617638162449),(397,563005483926331433),(401,9445872508948716953684),(402,9371977436918919635142),(403,1053968221517553861),(405,3791295484243229327861710183860627337149382676),(407,66195699233428501764817028),(408,1053962173800874181),(410,75566497784037700388667526),(412,21878325319),(413,1884359),(415,84628054382822719511273494),(416,1441187618107924497),(419,11678179472),(420,172884213875435734259517426036511363768326),(421,1441205211434917905),(428,14942340130748496445506),(429,4169401061503622520857),(430,923326993851793540),(433,1711436585461579853),(434,132506520920280),(435,986377388634980484),(436,1058434982672908420),(438,128657491853447),(440,1139515171880149149),(441,7971858516062876695849520710828064),(442,16175079623),(449,128452353245149422426816524),(452,11806425167262682292249),(457,1139540462862295213),(459,1441214009675620369),(463,10920927390935567114248),(464,10404346509172259651611),(465,9335047913369357680668),(466,1441221704109482016),(467,9298149873240913420309),(469,27984830484),(476,12396716473473078755344),(482,563003285439946777),(486,1787978535727161362),(490,279800140950478200850467782681),(492,139105067008126),(496,4612140935321770958889),(497,1139539363417989216),(498,5132021623311875980964822426746908),(499,1139539363417530392),(501,8375812720143709257879),(512,1139536614571597997),(526,257520848090868998546271764488),(542,1031441426414936227),(544,121510733480134),(546,5071181823651981825033096855437474),(548,9371981943267862970581),(552,23576857594766550171230217),(555,1148557009375428796),(557,15385138550811373772820),(567,19647332203718386087362580),(570,8043699253277296402579),(587,1139548158436941981),(590,396363501016621075),(591,1576329145188302878),(592,9445872493555621273726),(595,3837215526049129168904),(599,1144037465621479585),(601,14899937427),(602,2877899257575767162896),(604,132506788331572),(605,4169202877829640036372),(606,990908478737612924),(615,1153060059246952572),(618,1144042962843959422),(621,9298212976966775767068),(626,628940037776913478527738871934),(628,14647192232167689969698),(635,1053968771944571042),(638,10330559522983293198361),(658,9371972926716181389337),(665,1153060607123480733),(667,77380587633869977712107732),(668,1085496718383685796),(672,1148547113099509926),(688,122060287819967),(696,1878047777414856729),(698,4685981958111746170921),(699,70730573135648049870381204),(700,1085496718316232877),(702,8264573737318907904025),(703,9408924976504311513222),(704,124826276857169123925016614),(706,1603343596932366437),(716,139102516387988),(721,572025878327238706),(740,218255071567890),(743,1711436586065551445),(746,292768064196550681),(747,237708969987889299084955287558),(749,309521885785522502704942096409),(750,8052418699641006934947351435984900),(758,1080995317913796782),(759,17114644705),(760,3984960646211776692265),(761,9445881521099397791878),(763,34156139355743491419611161),(775,619035913922125366899616940076),(776,454910295165706265),(777,140204713033918),(779,14295400541),(781,229256563998828),(784,8154420250116200046739),(802,1711436585864274005),(813,1391679362986172466),(814,4169256923773947584537),(827,77380144830929271703077037),(829,37783433377473436244803625),(854,1139514622123278364),(855,1391681011582828645),(856,76473782453573927482794147),(874,1139539913710731452),(876,14647012050793696116740),(877,11806353092075116109849),(878,14794766178158820032578),(879,14610172612439680614406),(880,3318039),(881,1333127616471048217),(882,15089787958356128956422),(883,139105066459262),(884,11400650846886532259932),(885,3481897),(886,139105066270805),(887,3547417),(889,76473302856242410617045036),(891,3350797),(892,14351918195407746891782),(893,14462598659850004201478),(894,102814874501267),(895,14794640053176776130566),(898,1914091968401842201),(901,19948530537359028045004804),(902,3252503),(904,990912329042010260),(905,959355791609077784),(907,3449113),(909,3514649),(910,140754468954238),(911,3219739),(912,4169256923773947609108),(915,3416349),(917,1333160055285293081),(918,3547421),(920,1139540462862303419),(925,3449129),(926,2531625),(928,3547433),(929,3219755),(932,3416365),(934,3481901),(935,3547437),(937,84628386424216047893815318),(943,3547445),(944,3383611),(947,311984466277949301900057903110),(949,1153060608666984621),(955,3547457),(957,3252551),(958,1445724208050642973),(961,3449161),(962,3481969),(963,3514697),(965,14352044320389790793794),(967,14610298737421724516418),(968,2150173130585465956269840052797468),(969,8458074323887858613777591752138758),(970,15053020595190753755202),(971,89070240825384),(972,1144003375592931454),(975,9335119983066211024996),(977,3449173),(988,1035916984536039526),(989,6247244628416751966908546252062724),(993,567044548187548226914440323212),(994,3514721),(995,89070240825396),(997,89070240825408),(999,3416421),(1000,3449189),(1004,3383655),(1006,89070240825368),(1007,1134996176338190460),(1008,139104396026044),(1010,9224227824150619988131),(1011,208915733127260),(1015,1008895386771816544),(1016,954852191243370580),(1017,72540235185854160384303129),(1019,15237560108916392214578),(1020,563009331009069076),(1021,9224214305103387164806),(1022,9445872497403911209004),(1023,8043699253277296517184),(1025,292763116193054752),(1026,66498779121444518171295876),(1028,1153060608600219836),(1029,1053962173800874068),(1042,990909029164671124),(1046,1130522268021661844),(1049,3246865665346995650568),(1057,1080989263283986472),(1061,7859155234852317593747),(1065,23958347829),(1077,3984960646212179370025),(1093,14647012061241271173124),(1095,1053962173263609884),(1108,986391134744920196),(1122,140200283291802),(1135,1126029114828538034),(1137,1035948870507216980),(1146,106390084249006641569308697),(1147,26598766387492194846162952),(1152,980563363679120083354257047618),(1154,208915598630941),(1158,8191345281055881388189),(1160,8634107672321068671133),(1168,141304357847136),(1171,14648101949944287895558),(1173,1148547663124029610),(1177,554626153516774707917492453380),(1179,1130524467246309524),(1181,85838345315541998721253396),(1183,1148547113166889158),(1187,14497235079),(1189,76776124665503221772820606),(1193,13577312605487772475433),(1195,37783433377478385121165360),(1197,77380587633865579531305157),(1219,1441214007528112173),(1220,1013405584475791494),(1221,584365431650461100515561529484),(1222,3416373),(1223,208915598770235),(1224,3449141),(1225,9445872513899808170197),(1226,2150158270771006118228631549427716),(1228,3416405),(1229,1148522921024913564),(1230,139105067114622),(1231,140202833756358),(1232,3481957),(1234,554002134774620213),(1235,2629929),(1236,1053968771944571045),(1237,3416445),(1238,3121473),(1239,124809469542550),(1240,37783433305407044301864985),(1241,209461327675424),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,209460522270740),(1246,4612172457768638652436),(1248,1085493419445690532),(1249,37783433305411993916342304),(1250,1067479020399337635),(1252,22884556820),(1253,633901773269419509667746979988),(1255,1955499000746660233224),(1256,11400484168065083408392),(1257,122060287942854),(1258,31435650271091025005191176),(1260,1126024166355148978),(1261,1711436586065731685),(1262,9335178530960543547549),(1264,137454121820338),(1265,37783433377475084706750505),(1266,9408979025752724644060),(1267,1139534964633067698),(1268,3383679),(1269,106389051217824416216391709),(1272,128657491853336),(1273,118761551610006),(1274,9445872513899337982109),(1275,4612172463818771538005),(1276,2892097),(1277,11843246596168608317472),(1278,117112082825364),(1280,139103322153108),(1281,14765695124),(1282,9445872513898264363165),(1283,140753663467736),(1284,8302007727800892760212),(1286,118761551200325),(1287,2150158270771006118235229424582662),(1288,1004422574141300882),(1289,140752992379096),(1291,1157541660923265108),(1292,7859114700806403817619),(1294,12987503176741796053024),(1295,2629941),(1296,1153060057568477296),(1297,10920940892388331929625),(1298,1139541012483276864),(1299,2531629),(1300,9445881522746786422941),(1301,10330613552983138574356),(1302,1139548160852983981),(1303,72543961847000059248713753),(1305,15384998937023700443156),(1306,1139541012483776675),(1307,32644723808797624140898324),(1308,544758907139085299434449027125),(1309,31435797993673398306619412),(1311,1080987070099333232),(1312,208915598639163),(1313,1711437685778587693),(1314,140753663484120),(1315,1148557009375518910),(1316,29319919509901366918627353),(1317,1153061709319864540),(1318,1153060609606656197),(1319,140202900865211),(1322,292763116058705940),(1323,1062977070912282820),(1324,633901773896604307323023433938),(1325,619026846056096037842839535750),(1326,140204712984792),(1328,75566313316601913243377842),(1329,12987016787981905428505),(1331,742854090684827965437199532044),(1333,139104396042456),(1334,1139529467276009620),(1336,1153061709118447806),(1337,1148557009979449534),(1338,1139541005369638976),(1339,1148557009979408572),(1340,1126003273486426285),(1341,1053959424954695720),(1342,1351210183560634380),(1343,111225861386506744800010320),(1345,13577312600539970150445),(1346,208915598639155),(1348,37783433282890696774795284),(1349,138003609075862),(1351,208915598680155),(1353,11585127269531094761514),(1354,139653010940059),(1355,111225344855152482161369129),(1356,208915733127276),(1357,9445881507354093748384),(1358,11068532868722635128873),(1359,20670013493),(1360,13577880060690558484528),(1361,1062978720246833348),(1362,1085496718383685828),(1363,990912329042010308),(1364,123709756735686),(1365,9408979020804519690448),(1366,106389051208817216625811481),(1367,8449599696438547857613),(1368,797232802361991302),(1369,995382389537726610),(1371,1139534415078654100),(1372,37783433354953237272592409),(1375,1603409567697117252),(1376,99136086609457797749088264),(1377,9335110950025413558412),(1378,2629913),(1379,71334187369106840803901597),(1383,102761941677051505598177305),(1385,12544240887016877957140),(1386,12544240887016878153757),(1387,10330559509787811454996),(1388,17181769953),(1389,1333157305902301225),(1390,37783101313563760603562032),(1391,37783433377477285340905520),(1392,12544240884268300673044),(1393,14899912902),(1394,1391674411626864665),(1395,10330856773201741160456),(1396,2433305),(1397,2292162375698713508339665565024264),(1398,382835108136353817),(1400,12987016787981905887264),(1401,1333122667527872537),(1402,11843278118066659557384),(1403,454910295904002089),(1404,1337604827618082848),(1405,31434469665959508711833608),(1406,85772041625732),(1407,10330613577173199724569),(1410,1445712658212134920),(1411,71334187369105191335133341),(1412,1004422576154566802),(1413,77380513734289947086135456),(1414,12544339963460102823956),(1415,1157565307067269232),(1417,972894631594852445),(1418,9335119958324179501084),(1419,17181769941),(1421,26598544986030913685192712),(1422,4612172464368527310899),(1423,140204712927445),(1424,120960574963908),(1425,311984466277949300250790461446),(1426,1085464828586475654),(1427,26598766324441800062976008),(1428,8707894651364685750405),(1430,29319587364910404303265800),(1431,16020111928430140967780360),(1432,118761551593620),(1433,4612172464368526991410),(1434,9408695264887715373203),(1435,4612100397977322299417),(1436,27808540860944495759736852),(1438,123709958013078),(1439,1126026914529951907),(1440,4612235516962535153762),(1442,140200551514246),(1444,118761349439511),(1445,1053962173263610005),(1446,1715930838636208196),(1447,13356130436),(1448,13577312604388730871856),(1449,15385147558010628513860),(1450,1153061708111863998),(1453,4686035993059863732253),(1454,140754602909886),(1455,9445881513952169935035),(1456,8892375604548789969060),(1457,1153061708514549950),(1458,5071186778737607447326195296411852),(1459,1058450378654703789),(1460,8670825501388973645981),(1461,1058450378587480221),(1462,118761551610047),(1463,25568911380),(1465,1153061707172241598),(1466,8523413673437543301283),(1468,777511577077821967731574161436),(1469,15435898981),(1470,7221300456463084496801182784462901),(1471,1603340847951945779),(1472,8449410519962276364451),(1473,2398342471100536193044),(1475,16175112417),(1476,1148555359906414687),(1478,9445881522747860492493),(1479,141304223498304),(1480,11400650838089365364756),(1481,140204578537635),(1484,12101573072442370629657),(1485,9335106465120504160280),(1486,70730646931626592939688038),(1487,1053962173263855674),(1490,1441187619047579689),(1491,14093884494344469569567),(1492,4169401056555820195865),(1493,1053968771273293926),(1494,12544222869320035377172),(1496,1153061708313157854),(1497,1603343596529557549),(1498,1387155418031472665),(1499,21542953013),(1501,240188780625134525141582520349),(1503,2695465),(1504,128657491853376),(1505,128657491853364),(1507,141304223744064),(1508,257518127491175944729464569864),(1509,12544200349672429264915),(1510,9335119983066211024940),(1512,84628386437713650757304337),(1513,1153060608197222573),(1514,9445872508950931677341),(1515,1126015367510270115),(1516,14294949909),(1517,139105066909760),(1519,14093884496544566927422),(1521,8620598555554103547119667207864368),(1524,9445746397716004733009),(1525,27984879669),(1526,21542428725),(1527,4169256928722958065705),(1533,1603338648727339093),(1534,129757876101284),(1535,1053965472738410592),(1538,1008892082800304153),(1539,1603340847884836905),(1541,1080995318115123374),(1543,1139541013222342708),(1544,3726679198785180246041),(1545,1139539913844867250),(1547,1391674410486013977),(1548,1391669462683688968),(1549,128108473483328),(1550,4169347002364370165785),(1551,1261056275853246471),(1552,1333121018260430856),(1553,1914087019458666504),(1554,1391667813416247321),(1556,1139531116745236628),(1561,3345258796717500485362797743522003450299809796),(1563,14093884496544566927454),(1566,279803767727964067984755073044),(1568,38386531012023421849829401),(1569,128657491853352),(1570,202864257794080),(1571,1044962122310926447),(1573,1860053724232704050),(1578,9335178527112722612397),(1579,1157564200911765568),(1580,1441187618846269481),(1582,1441187618846138393),(1586,1053963823134769180),(1587,1585320401054588960),(1590,140200283259030),(1592,1261056276323049479),(1593,106390158035981287140532256),(1594,4685765761137155350569),(1596,1441205211435089949),(1597,84628054292737532555853841),(1599,94565583691817),(1600,1387155418434150425),(1602,1139541013222342768),(1603,1139541005369638964),(1604,1139541012483776624),(1605,1139543212379906244),(1607,9445872513900143747292),(1608,2398315445104255696916),(1610,1441214007528112169),(1612,1441205211435089945),(1613,14094316844858177667134),(1614,1135035763589218428),(1617,1062975419295498403),(1621,31060032041904160473561125012703293039438213578768),(1622,1603340847951945763),(1623,1531274456747122755),(1625,1441187618107891729),(1626,1441187617638129681),(1628,1148547112965390514),(1629,5152044032257279179542126351687710),(1630,2271899778577775274351287710793772),(1633,170159960854643537020378042922129953071110),(1638,1153061708514549982),(1639,13134568228071808999492),(1641,96725650673923516201844767),(1642,34894767854672817187206438496635401990685411377158),(1644,12986944727638819987479),(1647,562999987106652228),(1649,309519165702428369790238531609),(1650,102763306790157805840179220),(1651,140202833838240),(1652,10330559522982555000857),(1653,1148557009174143198),(1655,13134644787616005505069),(1657,25568911410),(1658,563017030878797874),(1659,4612235519711112503346),(1660,37783433377478385121165392),(1663,2892057),(1665,9445881521098995515567),(1666,1022435876964696212),(1667,1148541614534860998),(1668,108313908920452),(1671,1153061709118398654),(1672,8412706208291128754380),(1673,8701688573535722508650004925849620),(1675,9298208420038216753177),(1677,131957033566311),(1679,4169347002363564761113),(1680,1878047778421514265),(1682,9224227824150619857043),(1684,2398315446752919101445),(1686,176480005865580),(1687,3023169),(1688,187470289715220),(1689,1441205211435089951),(1690,9372026980363983814854),(1691,9445872508951536042110),(1692,3837215527698396610568),(1693,15385971723340379357237),(1696,1139548159779446972),(1699,1148557008368713906),(1701,11400637341584805478450),(1703,38387564173810035390095380),(1704,169328347684889),(1705,111225344864159682825420845),(1706,11843318662559813140528),(1707,14295810143),(1710,119686534126683053747314694),(1711,990908478737317921),(1712,16980443361),(1713,13135468948547038912565),(1714,194068164771872),(1715,13577312605487772336169),(1716,1950120764279955481),(1718,42540468498608193416901851415195287584),(1719,71335183677961896250146981),(1721,10330613559581013680153),(1722,436878303664775193),(1723,9445872493554614640766),(1725,120960776315076),(1726,118761551593565),(1727,119989614149839496648482822),(1729,1582216129874555527191914881269764),(1730,1441187617906696224),(1732,129665153358410437695766560),(1733,9224407969235293659286),(1735,12987016787982040104992),(1736,76776124651994073097543806),(1738,9335137999115062558772),(1742,208915598811243),(1745,29058572308),(1746,517249969199395741771411336494911381028870),(1747,6862760788310314188820),(1749,10920981453922506186790),(1752,7708078258234493011926402763825158),(1753,9335137991964142837856),(1755,169328347652115),(1756,419240837358325359305714266051415610802180),(1757,571992890763812896),(1758,14648101939498054787078),(1761,3246919720087664664584),(1763,106390084249006641368277017),(1764,13023797650400015990792),(1765,4138077081123561902506967917707388),(1766,20771337609745775615846075549136060422),(1768,589382020818824303714407374620712511971334),(1769,1387210944106897428),(1770,1801509126556827678),(1771,140203303641304),(1772,1441205211434975257),(1773,208915598762029),(1774,1085496718383702182),(1776,141294761148480),(1777,13135468946347814060085),(1778,108203214755541699262816303),(1779,1148541614534836422),(1781,14020912673430744506413),(1783,208915598762085),(1784,13134644787066249257001),(1786,10330613552983339900948),(1787,1139536065151541452),(1788,15385147560757058314260),(1793,116551789551637),(1795,15302172819),(1797,8412724156710349348889),(1801,1153061707440677054),(1802,10330613566178083414036),(1803,9445872506202085826686),(1805,20670750773),(1807,9445881521099398168751),(1808,141302344581184),(1809,141295700803648),(1810,141295566585920),(1811,12013568064),(1813,954857686586523697),(1814,1157519670690938924),(1816,1157557054086283376),(1817,66797763769219176452522016),(1818,1157548257858945120),(1819,4685981958109330366505),(1825,1126031314254446770),(1826,8412688192243149996164),(1827,262473817026211139639362863110),(1828,1139514622123343916),(1830,140202833346653),(1831,169329086054420),(1832,140754603065531),(1833,58156280634436545555098157024400359444),(1834,980563363679120080605477978178),(1836,66497819940297229112336524),(1839,1603343596663906349),(1841,1026915278745280556),(1844,9335178522162772295744),(1845,75566534542408513138040986),(1846,1139497024904134700),(1852,9335178522163913654445),(1853,66499000599488434212601996),(1856,77380661380311127191584943),(1858,76170739305850543842598937),(1860,1711436584656314445),(1861,9445872513900143796412),(1862,8080529691580627828893),(1865,1153061707574919358),(1866,84628386437713650757320721),(1867,1139514620110077996),(1868,982944340645534065972954054660),(1870,1058449279075770522),(1871,126458737082518),(1872,14765694997),(1874,77380587521250845002809429),(1875,1139529460497563700),(1876,21103786607843360405955800021114101766),(1878,139104396026072),(1879,1878069770264682516),(1880,12987016787981905862688),(1881,1157550457016418404),(1882,141295700672576),(1884,1157548810836099116),(1885,1153060609606656188),(1886,140204712763580),(1887,292763116058681369),(1888,13134644792564009181252),(1889,1139534964633067683),(1890,131956697014313),(1891,23958298644),(1892,15301746793),(1893,8855504637150434468012),(1896,1080987062314213425),(1898,131945757835313),(1902,71334482607099957166186636),(1905,414379549934395411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2313457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11637c879b0771 0x21622a83c91511 0x1e5204ec67311bd 0x39e22985a10b1a) (w 0x129c02781831105 0x239c2aa805d0d9a 0x129a0aec8a111d2 0x2284474855500ba)) (q (w 0x5760ae818f02e7 0x2042dc85a914f5 0x22dc217847f1326 0x28b447641d79162) (w 0x57405688bd1c92 0x28b20edc66b11ca 0x129c51788cb059e 0x150c02e8183007a))) (q (q (w 0x13c6b088af1122 0x164003802f0d9a 0x5da01ec66b03b6 0x220c4768ed5160a) (w 0x22f47248371145a 0x23a40ae805d0aaa 0x386a0aec66b1142 0x225c39c83e5131a)) (q (w 0x22542ba86e30512 0x76e1348ebf10fe 0x129c3658a591809 0x3afc44a88990aaa) (w 0x344a0fbc05d04c2 0x75c3ae844f084e 0x35c365829d0102 0x7dc43f88b70306)))) (q (q (q (w 0xf3c215866b03b6 0x3b0c27a8eca83af 0x1a646bd86cb03b7 0x123429982d100ca) (w 0x251c335820503ae 0x34e20ebc42b079e 0x29620fbc05d180a 0x9b40fb421d8d9a)) (q (w 0x2acc1f541f79d92 0x2a5415484b301fa 0x279c162833b0a6a 0xa2411782cf0fca) (w 0x10ac1e7821d113e 0x109c6e140fd8cd6 0x19e43658e351132 0x279c297833a848b))) (q (q (w 0x8743278289045e 0x91e335842b079e 0x3f402e81f70489 0x19ac21583cf043a) (w 0x76c6bd40fd848e 0xa7c16880650d32 0xf3c4a3866b091a 0x5740eb80fc83b7)) (q (w 0x1a7412386cb03b6 0x3f616c803d0856 0x232c0c180d71921 0x1b340278bd31122) (w 0xbc45788e5000e 0x272c4ec8b4a82bb 0x193c2df85ad0a0e 0x1b34217847f1326))))) (q (q (q (q (w 0x23b4365853683af 0x190c47288eb015a 0x576335815d00b2 0xcec0a0847f030d) (w 0x19ac14489e709d6 0x5740c3c3cf0856 0xb7c07980fd0d3a 0x39207ec0210016)) (q (w 0x396366842f0cd6 0x3082128c0d71065 0x36ea133c26115f2 0xa7e476896d031e) (w 0x7441d18d5f1b75 0x220a0e8c67911ca 0x306454f42bb9cda 0x1c47242df8aaa))) (q (q (w 0x5ce0b982ba85c3 0xd92171ce3712c1 0x19a408f42eb885e 0x2a8a08fc6370cce) (w 0x28bc476430387f6 0x1a74123803c8613 0x4b40f5430d8d9a 0x1a6a096c4b103a2)) (q (w 0xe3401b83850406 0x86c20183611616 0x28046fb847f0102 0x3cc09681d1879e) (w 0x84366842d061a 0x63c57d412d8016 0x174056826d12ba 0x23b20f5cec50612)))) (q (q (q (w 0x76c02e81f7048a 0x1a740f5842b048e 0x239c16f89688407 0x7dc53680cd1a9e) (w 0x7ac215826d00ba 0x4b410180f3053e 0x4b601080fd0016 0x7ae47482b111c9)) (q (w 0x99c46582cf0c1d 0xbc4af88910306 0x19ac02781eb00b2 0x3a9a027c05d0cf2) (w 0x391a0f5c0590c86 0x15a405d843b034a 0x2a4c15781dd0a02 0x1d6c3b086eb1342))) (q (q (w 0x138443581cf0eaa 0x25044b08a9f0502 0x197c4af88e51082 0x2c02e804f01e6) (w 0x742027c02101fa 0xbc02780e581ca 0x29ac2a18aa903d6 0x17d42168d6106ea)) (q (w 0x13e005812d0d96 0x25a44ae861111cd 0x84c6208172834b 0x239402c82e082e7) (w 0xf40798173039f 0x2c01081a5031e 0xf6027812d0bea 0x5ce535833b045d)))))) (q (q (q (q (q (w 0x4b4027803d0856 0x22ba01ec00b0d3a 0x228402c802f01ca 0x369a027c6cd085a) (w 0x21fc53681db019a 0x10ac458818f0baa 0x13c4508059000e 0x8400580fd007a)) (q (w 0x164003842b02e6 0x1a7401e804f1142 0x7ac017403d8016 0xb8c4b1404f815a) (w 0x1b34216820f009e 0xbc3f9896c809f 0x13e02781cf015a 0x1f141578c73027d))) (q (q (w 0x84c3b687750ec2 0x239c0c78c9911ee 0x174017862500b2 0x3ab420f81cf0cbe) (w 0x574079804f170e 0xf407e800b0042 0x35ec08f895a809f 0x10ac3668d6108fe)) (q (w 0x27a464d841681cb 0xe9447b876d01ea 0x7ac4b6818f084e 0x197c756805d0172) (w 0xf3c072818701e6 0x8434e804f0856 0x13e01e80fd0016 0xbe01780591141)))) (q (q (q (w 0x105c35382a7188d 0x13ac3b6849513d2 0x197c1d28a490ab6 0x61c19280f30676) (w 0x109c1d888a100b2 0x3ab445888b7031e 0x22bc21583cf01ca 0x1a7401e804f005e)) (q (w 0x2e07e800b0042 0x276a017c05d04cd 0x287c6c2403d9356 0x3fc23a87b8809f) (w 0x5d418240b991a2 0x4b6071829c81fb 0x26d20aec0ff0f71 0x145a0b9c2811a96))) (q (q (w 0x1c423a41879ade 0x1a46e541cf9cb2 0x7460a6814900e2 0x39aa0c8c0930321) (w 0x195c2e741db8ce6 0x3e4370876883d7 0x80e233836283ef 0x32bc32a83790db9)) (q (w 0x266433f868316a6 0x32d2109c9ab03d6 0x29c2122cc7b158a 0x3ae453842478d8e) (w 0x7dc5934267919a 0x91402b82e901a2 0x1ada039c00b00e6 0x15ec10040d19242))))) (q (q (q (q (w 0x80612686b683ef 0x32ca122c44b1421 0x36741018a0f1b4a 0x1adc254857e849b) (w 0x3a7a14fc6c90d72 0x2622158c4a50c6e 0x121435d84d90bc6 0x12415842e18776)) (q (w 0x129435d82e10bc2 0xb6412342b18d92 0x1aec298833a85c3 0x1b1c2528ad9133e) (w 0xb64170863705c7 0x6a60ab81a885c3 0x932184c80d1b49 0x9360f58771101a))) (q (q (w 0x14a2186ceaf0edd 0x22842a1810d03aa 0x160c3b3861d02be 0x1a0c12b82330c4e) (w 0x2c6ec89c30c8a 0x108c0c7882f11c2 0x1ddc3de87d908ba 0x1efc4d587c90dde)) (q (w 0x125417088e71b8e 0x23ac04485cb0d72 0xb6436286b70bc2 0x19644e1415f877e) (w 0x12ac2ef8bc302be 0x1ae435b85f3092a 0x63c41882d90d8a 0xb84473845d0846)))) (q (q (q (w 0x1ddc76a8dd882bf 0x37520eacdc70f92 0x1dbc4d5821303d6 0x7540b18ed5060a) (w 0x108c0c788e10016 0xb840af88e708ba 0x3cc144814482bf 0xb840af83c51162)) (q (w 0x2a7451381c483ab 0x6962af81a48427 0xcce1df82790ced 0x84c0bd818b1645) (w 0x165c06f800b1922 0x9842a78af28427 0x2ffc0d2833304ce 0x17cc4b584ab1162))) (q (q (w 0x24842f085df0d72 0x2c1ed8a3f01a2 0x203412683c5108e 0x32043ad89910dd6) (w 0x21140ea82db05ba 0x57c1e289451252 0x337a068c2e105b2 0x1edc086849f0686)) (q (w 0xc1404d86ff096a 0x1334211818f0016 0x1bbc3d187c51796 0x204c40688110eee) (w 0xb6c16e89c30cfe 0x23640c7842308ba 0xb84470882f11ce 0x26e06886710ca2))))))) (q (q (q (q (q (q (w 0x9320a2c1451161 0xf140a2415f901a 0xb8406886390136 0xf6c5c385248137) (w 0x1f0c26a40d18016 0x3a3469280f10076 0xb343fd84e500d2 0x25e446b817516d6)) (q (w 0x22ec66182130e42 0x2cdc2278469113a 0xf6c14480d11306 0x24f442d895910b2) (w 0x25c416c890901be 0x2c04d88f1078a 0x6f43cc4145884a 0x52c15f8121160e))) (q (q (w 0x170c07f82cd00e2 0x1c844bc88d702ea 0x22ec44e8cc30426 0x216459b844f08d2) (w 0x135406f893d12b2 0x260c0a286730cea 0xf144b8890901a2 0x109404d800b11e2)) (q (w 0x57c0688982828b 0xb6c16e8c811322 0x24f41e28971028a 0x26c42c895911e2) (w 0x19c4483409b8016 0x2c3c53841458cca 0xdcc37d41d5828a 0x2bfc61187188427)))) (q (q (q (w 0xb44724888304c2 0x23ac5e1854f1d7a 0x17842ef88a100ba 0x1adc47788e70956) (w 0xb6407986c50d72 0x754476809b028a 0x363a0eac2d90136 0x1bfc3db8bad093e)) (q (w 0x1a545af8bc2849b 0x27aa15fc6bf1d7a 0x3924441838913f2 0x125425582bf05a2) (w 0x29cc47386bf0d72 0xafe16c809b11de 0x236210ac4ab0429 0x75404d8145057e))) (q (q (w 0xafe123896e83ab 0x108c15f8a7311cd 0x26c16c814503aa 0xb8604d88ee83ab) (w 0xcca1a1c01b0669 0x220c16a8c110972 0x3af452588a1091e 0x177c5e185b90d82)) (q (w 0x17cc35c86b70956 0x20c415588ed0d82 0x2c3768a7311ce 0x2ea4450436585b2) (w 0x754473836506e3 0x2c17086ed14e6 0x1b0c75241d585b2 0xd0e1b6834285c3))))) (q (q (q (q (w 0x15bc1a14365892e 0x1a5c5b98ebb0d2a 0x123c52543738d6e 0x13dc320438f8b72) (w 0xece2e58b88874b 0x26dc06f800b0499 0x9360c7875d0f8a 0x23521dbc423057d)) (q (w 0x324464e864d0666 0x1adc45c84ab0bbe 0x1b1426785f30d72 0x1cc45c43b990ae) (w 0x37c0d4876704e2 0x26c005895510aa 0xf0e13688b880e7 0x1cc38b8771060a))) (q (q (w 0x1ce0c7809b0556 0x37c04d83c31705 0x424141870a8787 0x263438b80d5176a) (w 0x34a4182876f0ee2 0x215406f80750466 0x241c039809b1272 0x37c1dc89810786)) (q (w 0xafc0c783b703aa 0x15c2039c2d90136 0x2b5c45c40759116 0x2cf206ac75d0e36) (w 0x35464042bf894a 0x75406f8073028a 0xb8c4b740d58136 0x5140c780d4828b)))) (q (q (q (w 0x1cc04d863705b2 0x1d9403a876e80e7 0x1d9c174839700a2 0x24c12640518016) (w 0x6a40288c811706 0x295a028c0df021e 0x2ffa03aca4d0b7e 0xb4475e869516be)) (q (w 0x63c5398c05042a 0x29cc2be40d58d7e 0x1cc37681d501aa 0x2aca0a2c00b05b2) (w 0x7dc0e988c50032 0x1c543a980f518da 0x16e4349844f1466 0x291c2f185df0686))) (q (q (w 0xb3c168861301be 0x12b4255828906e6 0x2c37686bf0d72 0x2bb445b41f78846) (w 0x7dc00586ed01aa 0xb640ea8073028a 0x18c45dd887e83ef 0x37c0fb8c9107aa)) (q (w 0x35435c849503aa 0x1afc144837305a2 0x1cc16c800b0dda 0x131a0fbc1450846) (w 0x1ab422f8a330f7e 0x12540a2842303ee 0x1afc14483730d72 0x37c03986ed01aa)))))) (q (q (q (q (q (w 0x35600582d903aa 0x2ffa0a2c05d1161 0x1afc75e86950ade 0x114453e8a4a83ef) (w 0x856095836f091e 0x113c0448ee30969 0x15bc2f38693010e 0x37c0a2810e849b)) (q (w 0x3cc640875d0e36 0x109400586ed14e6 0x24c0f48212828b 0x11442c182150416) (w 0xe3c24789511496 0xb6c10282d50256 0x12d2049c36f05ba 0x3b8c2628399012a))) (q (q (w 0x24e0498bcc812b 0x108c60f8c6700a1 0x17c43cb41e981be 0x742e38a470f72) (w 0x321404980130036 0x125435f84ab0f3e 0x15bc2c180f30502 0x7a458a82d90c26)) (q (w 0x113c22f86971496 0x1d4c60f830b012a 0xf6c0a28423165a 0x1afc35c849501be) (w 0x2c16c80730dda 0x1c6c14082dd05b6 0x1d343ae87c5136e 0x3540798c810eb6)))) (q (q (q (w 0x360c106409383aa 0x292c25a85830002 0xdbc10a848f0216 0x9c0f389328003) (w 0x3b8c59c83ef16f2 0x934349810b089e 0x37c0008bff0ade 0x211c4a288450502)) (q (w 0xb4c38f8267084a 0x251460281f701ba 0x29cc25584ad108a 0x2c37686bf0d72) (w 0x1c6c3aa87610c26 0x1d6c3a6875d136e 0x63c0c581831902 0xb6c16e809305f6))) (q (q (w 0x1cc0ea80d501e6 0x22c0ac400185b2 0x1cb419f8131026a 0x43c06c81830dde) (w 0x22ea039c0d90dde 0x3444c18093983a 0x2c00088f112e2 0xa04729809481ab)) (q (w 0x1ed451987bf05b6 0x25677180f90e1a 0xb4444e8ce91175 0x43c0d480951212) (w 0x113c51987150ea6 0x23c406f86950d26 0x404d89850dda 0x354211818f0016))))) (q (q (q (q (w 0x3762d98524812b 0x1c546ec823300a1 0x24f44ac88590ede 0x108c0c7800b0002) (w 0x1a5c168889c80a3 0x3204227845f1212 0x260c028898d1466 0x354211809501ba)) (q (w 0x1bb41ed88f101be 0x4005809b130a 0x23c40e58050812b 0x44c286cb1c62) (w 0x2c04d8095026e 0x1464d9867c8003 0x2ec204ac5930bed 0x178429f853b081e))) (q (q (w 0x26e3628a450aba 0x240c42787fb11a1 0x4c60cc8b4481ab 0x106c31b82a5048d) (w 0x51621684a5133e 0x17720acc55d058d 0xdd40a241a9863e 0x476a82fe8397)) (q (w 0x228476a826283ab 0x23b40ea87710e76 0x19c4177824683ab 0x1dbc4c68c8101e6) (w 0x10947268b3683cf 0x754000830102ea 0x72c0ea81e70396 0x1b141d88a3e83ab)))) (q (q (q (w 0x371c26684950d72 0x1dd407987c505de 0x26c418086510cb2 0x239c0c7842308ba) (w 0x6a20f3c00107b6 0x1742a7835307be 0x159c30a85e112d6 0x1e1c406867d0b06)) (q (w 0xa7432a875d1322 0x96c0468a0f008a 0x1154233817b04ae 0x2cdc65a830105fe) (w 0x251449480df0002 0x107c2fa83c5108a 0x5ce32c8172808b 0xf6c0d280450c9d))) (q (q (w 0x79c36283c51162 0x712022c1e703de 0x5ec12f815f1322 0x24a4000830105fe) (w 0x57e1e28845128a 0x28fc0af87930edd 0x24a44a28845008a 0xf6c0ea81e7078a)) (q (w 0x3a1410785ee808b 0x23bc45c86c707b6 0x57c0fe896e82bf 0x116000804511de) (w 0x178c306898909b1 0x16a45e184a319d6 0x121c5258831071e 0x26245f4860082bf)))))))) (q (q (q (q (q (q (q (w 0x384c67582f50b96 0x23a20d2c4870946 0x155c0d28c0f012a 0x20c43b987851142) (w 0x9a42438a4b0b06 0xb8474b815f11da 0x5d467340958016 0x121c000809505fa)) (q (w 0x3a5c0af88ed04d2 0x220c022800b05c2 0x180c2e58d6c812b 0x292c0178c8682bf) (w 0x23a20d2c8a10002 0xea4555855f005e 0x2f0c6668495098a 0x1f140d2844f08f6))) (q (q (w 0x228413082fd0eea 0x4476838f0576 0x108c0c78883008a 0x239c1b8809511ce) (w 0xbe02286bf012a 0x25633086630655 0x29cc673804d0261 0x2c3768487028a)) (q (w 0x9cc59c4131808a 0x1bfc39187af0742 0x25415682af03ca 0x2a426940958502) (w 0x10b4673804d168a 0x1bb40a28a73094a 0x17942f741a58016 0x223c02284a519d6)))) (q (q (q (w 0x4c40d2848308e6 0x11bc17c4131808a 0xabc3148acf1cc6 0x63c3a98bad027e) (w 0x40058d371c16 0x1d543b0828101be 0x32043ae89b70e36 0x63c23788b6834b)) (q (w 0x40d288d312da 0x1ac16980f301be 0x109400586ed0d2e 0xbbc1448372834b) (w 0x2520eac2d10353 0x36cc466817b0316 0x1d4c084894512da 0x2c341e482af027e))) (q (q (w 0x307c185844f1672 0x41ed8425034a 0x1d8414080df0cf2 0x1d744db871b0eaa) (w 0x4c401780f31902 0x11400586ed03aa 0x62c2128094827f 0x37c13482fd02f6)) (q (w 0x1d744db87550ec2 0x326442289451252 0x464089910ee2 0x1a5c23d86f2812b) (w 0x233416984970d2a 0x26443b88c99012a 0x75409f80f31902 0x11437686790002))))) (q (q (q (q (w 0x256098802f0016 0x4c404a81fd1125 0x11435f802f0002 0x1163be8300805f) (w 0x1ada04acb45053d 0x4c60438b450bd2 0x44e07981130df1 0xc04022845b0edd)) (q (w 0x14c4675404588d2 0x11468b413f95b2 0x60c000842d1bae 0x4fa022c02f01b2) (w 0x17bc0228145094a 0xc3418040458d8e 0x1162128044827f 0x1ce6f280730f51))) (q (q (w 0x25b20a2c9fb0601 0x22c20c5c8b11a3e 0x79a0d2c8e7050e 0x2f445c41e7878a) (w 0x2f622f80d911de 0x22cc270807315a5 0x3640c185430abe 0x26ba0f4c8ab08be)) (q (w 0xe1c2628187092a 0x34dc2d9861d0752 0x2b4c5bd807283df 0x7a40f788b309c2) (w 0x22ac45088b500b2 0x3640c183db19d2 0x95c22f833b0016 0xcfc07a87bf0fb6)))) (q (q (q (w 0x2f4c08940738e2a 0x18c47488bd0de2 0xdec18e826104b6 0x2384450808f0056) (w 0x28cc09a83ef105e 0x60c03987271332 0x13f2015c45f01b2 0x1dbc3b88a330e2e)) (q (w 0x79c05e802b05fa 0x1b1421281a508be 0xbc06c81830002 0x62c017402b808a) (w 0x23b2031c02b008a 0x1dd451987c515e2 0x60c00083010ede 0x1ce22f842301b2))) (q (q (w 0xae017802b00c6 0x178420782a30d75 0x1b140ac8a450136 0x18c039818a80c7) (w 0xae022802f0056 0x387a017c2ef01e5 0xbfa022c08705e6 0x34447840739a5e)) (q (w 0x2cb2047c02b0016 0x1dac02e89090502 0x261446b86cb01ba 0x23c406f83c508de) (w 0x63c00083db1176 0x2c015808f12e2 0x2c01580928003 0x2c000898311e2)))))) (q (q (q (q (q (w 0x16a446940018056 0x522015cc89179a 0x146a047c14d013e 0x336425a4093938a) (w 0x6ac03480868137 0x2f62148d06813f 0x376c34184610f75 0x37633289e481a3)) (q (w 0x2afa089c78502bd 0x56612a8ab7062e 0x26ac14b80db01a1 0x1dbc3158657131a) (w 0x165c13483891572 0x57e3af8a9e81a3 0x196433e818b9026 0x1e3c32b8900834b))) (q (q (w 0x23611c808c8357 0x1d3c18282ff0412 0x37ac6de88130eee 0x11e45ff41e78b3a) (w 0x1abc0f341e98916 0x7be2158a0683cf 0x445781f78d8a 0x10bc50985ee83fb)) (q (w 0x4457820b8d8e 0x22c406888a0841f 0x22ac0fe88b7041e 0x79a0fec827114e) (w 0x150c0e588b704d2 0x445786c704aa 0x167441388a71156 0x72e45081fd1166)))) (q (q (q (w 0x12544d28e331471 0x1ae45bd842709be 0x10ac1e780630c82 0x1b14338828905de) (w 0x3440d288b701e6 0x22840e588b1031e 0x209c0fe88b30b3a 0x22bc45c88ab114e)) (q (w 0x196430d41a58002 0xbbc18080f30ede 0x69444f41cb85b2 0x9542888402834b) (w 0x44c3b941e7885e 0x63c1c483b1084e 0x9a41e881e71162 0x2e342d688b71886))) (q (q (w 0x4457869d1a6e 0x199435f86930b06 0x19c03188b48227 0x18fc5ba831280cf) (w 0x87407480eb0c76 0x22c40f1842f02b2 0x397c1c48209116a 0x1dc403388b704d2)) (q (w 0x1d6c4c8874d1342 0x44c45981c1052a 0x123414086930b06 0x22bc414889f1142) (w 0x199435f81d501e6 0x2572089c001034a 0x26b434141598856 0x93a0d2c5970712))))) (q (q (q (q (w 0x385c5b241e3884e 0x199434e85b301ba 0x2a846b641e7971a 0x23d20fec3b1084e) (w 0x66a084c1091692 0x26e44da419b8152 0xc9c02a420f9482 0x69623281a480ab)) (q (w 0x19a109c001115d 0x281c459859d1d8e 0xb8c4584067913e 0x22dc2cb80d10396) (w 0x22ac1e7842b00ce 0x60c44f8827114e 0x84c43f88a101ae 0x177c30940678226))) (q (q (w 0x122423b82a51886 0x281c19d808113e6 0x19941e7842b00c6 0x1dcc3c281fc8397) (w 0x72c45b82690712 0x22e43328b1f1162 0x227c2a1818300ce 0x44c215864f10fe)) (q (w 0x69445b40678426 0x21fc44f88b91162 0x19c35f86c70d8a 0x64414940678226) (w 0xb7416d82811706 0x6465f683008227 0x264423084530611 0x6964da820f1706)))) (q (q (q (w 0x1d9a10ac4291535 0x368a10ec25f04e2 0x1194578424d81ae 0x101c4888404849f) (w 0x99e23c8e7a84bf 0x32e16682910195 0x31741808da50225 0x1f143b8880d18ce)) (q (w 0x118422980411896 0xa4c3aa875d1322 0x1645c189b5041e 0x44e0c786590502) (w 0x1e5a138c6c5140d 0xb3459a825f01d6 0x1a0c2fd84c884e7 0x93410e881302c6))) (q (q (w 0x3abc3b787bf1bb2 0x21fc06b8465027e 0x228413888b704e6 0x1a74033809d09de) (w 0xa2415588271156 0x84c1e78a4f0856 0xbbc12388b1031e 0x89a09fc8b90ce2)) (q (w 0x13dc4d4806d03ea 0x12ac2ef86091886 0x193c35c86b704f2 0x20a436285f300c6) (w 0x1112036c2ef0ce2 0xb345b580650916 0x204a10ec28901fe 0x21fc2328683049a))))))) (q (q (q (q (q (q (w 0x22840368843043a 0x91c52788b1027e 0x84c033842b079e 0xbbc33888b91052) (w 0x19b409e88de80db 0x694066825f080e 0x20a4450819105ba 0x3cc41388a71156)) (q (w 0x9c445b83cf00da 0x22c40c788b90856 0x83a09ec2130416 0x21fc23288a101ae) (w 0x22e410588b1027a 0x4f6109806d01e6 0x109c0898bd91385 0x2b8c4588495031e))) (q (q (w 0x18c19d88a1017a 0x3cc32c8067040a 0x44e45c821300da 0x204c3af8a9f1141) (w 0x44c45b865913b6 0x1b4079813d1166 0x9ec34a406d9172 0x3222089c2d3092e)) (q (w 0xb3c3b5869708ee 0x199416781a8827b 0x64635f81ca827f 0x1a5c2d884771885) (w 0x1afc3328ebd0d2a 0x1c6c3e281e2834b 0x2c7c45882970eba 0x64445b842b079e)))) (q (q (q (w 0x35dc43f818301ae 0x3cc140869d0d7e 0x22bc0d288a1059e 0x1b6033806d0002) (w 0x64633882011189 0x85426981670335 0x10a425283cf082e 0x6dc12282ca8337)) (q (w 0x55c0b041a58032 0xf4c1e8812882af 0x11e4337844c82c3 0x2e4c5eb41a987a2) (w 0x80607d8a188397 0x82e6f78ddb119d 0x1902109c1650251 0x8562048cb9046e))) (q (q (w 0x189c3b787cf0a05 0x8de2ce85db0db6 0x4a633586690251 0x32a122c00b1181) (w 0x155467740cb81d2 0x16d40488bc0848f 0x157c2758a570b4e 0x9366ed89008123)) (q (w 0x1f2448a818514c5 0x100a12fc867089e 0x10bc23f89930c6e 0x9ee2148d7a84e7) (w 0x35ea143c67302dd 0xaee18b829f8856 0x35a43fa42c78a0a 0x1454323869a8597))))) (q (q (q (q (w 0x2f0424485bf023e 0x18d43338669064e 0x123412f888685c3 0x6b44ec8bc084bf) (w 0x1a640df85bf0a1a 0x1d7c12f86d518aa 0x350446d8039053a 0x30c0ed41bf819a)) (q (w 0x1b9c734425f8182 0x24742c786ae85c7 0x1a947548b8e85d3 0x160c2c885f90d36) (w 0x1234171865f058e 0x2684131858505d2 0x1d543ad89e90dd6 0x219c47982810532))) (q (q (w 0x20dc48580ed01fe 0x154446d8059019a 0x19a451a42c7914a 0xb8e2468a050d36) (w 0x1ba4760844f0575 0xaee3ad89a10b1e 0x7040e18e07058d 0x2f02163c039122e)) (q (w 0x1a5475d84770b5a 0xb840df42e98d2e 0xb9c47941bf858e 0x17e40978a0f0d4e) (w 0x98c320826f04ba 0x30c20188670a1e 0x23040dd87cb018a 0x1f9c2cb837d089e)))) (q (q (q (w 0x375c48f8a990ca6 0x20dc487890b085e 0x1d544f480590072 0x20346ce875b0dd6) (w 0x236c066829d1322 0x24545158866818b 0x1d7438d8905018a 0x236c14e8991101a)) (q (w 0x6ec63f40c5819a 0x3a443387cb04c6 0x6407642e18072 0x2fc4f942e78072) (w 0x193419d82e70f96 0xb8444380c50ab6 0xa743ad86eb114a 0x33416381bf123a))) (q (q (w 0x306c0dfc8db0072 0x114c25b8cd4858f 0x2a643f38ddb06fa 0x20343aa89e90ca6) (w 0x16d40e542e79322 0x9c41ff83f30a2a 0x6b446082e7123e 0x3a43e584ef0376)) (q (w 0x28ac5e8817d110e 0x243c48584271bea 0x1c6c02c8039106e 0x33446d829d0eba) (w 0x72c17589148397 0xb1c0e5c8a510ce 0x6fc48d87e1123a 0x245419d80bc858f)))))) (q (q (q (q (q (w 0x25c20f8427148a 0x1740f081dd0462 0x243c4338e230aaa 0x247c102891b106e) (w 0x1d6c375875d0e36 0x25e46d80cd053a 0x7044528917037e 0x389417142e7858e)) (q (w 0x1a9a171c67901da 0x8ee17282ad0476 0x63408d80b5165d 0x7b437282b300ae) (w 0xd643ca87230e8e 0x8ec5d384530dba 0x15e02c86530502 0x138451c83c702e5))) (q (q (w 0x10bc02f891916f6 0x2d602c89150902 0x37bc3fc837d00ad 0x27a440680b50fce) (w 0x26d43aa89910ec2 0x4ac07f886711e6 0x33441b890f1216 0x24740d18205114a)) (q (w 0xb9c17180ed016b 0xe40e081c31c0e 0xb1c48b81bf1236 0xff4756417391b6) (w 0x6fe2d986cb0d26 0x203432989db1235 0xb4c4c8891d016a 0x236c06680ed053a)))) (q (q (q (w 0x351c1fb8692816b 0x25a156c6e70d7e 0x33448e829d0576 0x247c15688a511b6) (w 0xe40e181af035a 0x5cc27c81c10442 0x381c05a88a50aaa 0xe427c81c10386)) (q (w 0x4645e0409782e6 0x18d433286670cd2 0xc9c6454119837e 0x6fc08c86670cd2) (w 0x245c2af81cb123a 0x72c7124119812e 0x245c48d855f0232 0x19240624119812e))) (q (q (w 0x221c5158b8f123a 0x1d6c38d86eb05c2 0x334433829d0eba 0x25c48b88a511b6) (w 0x11fc08f40c58232 0x30c48a81d7085e 0xb8444380ed1456 0x1d743ad871b0dd6)) (q (w 0xe40668867053a 0x25c48b88a511b6 0x58c35241ad8232 0x17e422c8a0f0d4e) (w 0x9bc12e88870b2a 0xb8454c87e71b3a 0x27a4375880d04c6 0xa743aa875b1322))))) (q (q (q (q (w 0x20dc487890b10ce 0x245c4528059019a 0x247432988db012e 0xb5a0d6c119035a) (w 0x9542898273118a 0x88451580c1122a 0x31fc44380ed0422 0x1c6c375826305c2)) (q (w 0x219c14e875d0eb6 0x46406281ad123e 0xe40668097122e 0x25e452817311b6) (w 0x31615a824b03fd 0x35c489848d110d 0x443e411981be 0x23ca0d6c00b12ce))) (q (q (w 0x25c28d41af9902 0x2f6c13a85bf0812 0x6fe31a86370cce 0x2c820e0c47f04f5) (w 0x16b42df8bc107a2 0x17441941cb8d22 0x12344438185114a 0x109c0e586930232)) (q (w 0x70617481c1122a 0x1e02c80070e39 0x3fc06580eb0f95 0x23141248c6c8397) (w 0x6dc166819083af 0x23141778a4f058a 0x301c45241918512 0x397c62b8a4b0b06)))) (q (q (q (w 0xa04727875b1342 0x230448c891711b6 0xc120ffc69d11e6 0x11dc5cd42118312) (w 0x92607f88608443 0x283a0fec18f03f9 0x12a125c26f04ba 0x33c07c404b8ce6)) (q (w 0x6342138df51d2a 0x9346ed870d141e 0x1c6c4068ba70476 0x1184229876113d2) (w 0x168c3aa875d1322 0x236c02c8a9f0502 0x20dc487890b114a 0x388c71286531bc2))) (q (q (w 0x190207cc8f31182 0x50404884eb0096 0x12e1e7842b0512 0x229414a862f048d) (w 0x204c406875f0fa2 0x3dc02589171486 0x3e471188c11c4a 0x388448d86c510ce)) (q (w 0x9e43fd404b91b6 0x1ffc33985ab0452 0x280a048c8391782 0x1bc13380910916) (w 0xb3406581cb0f96 0x10ac07b409181fe 0x3e646d8e211c46 0x53c0a683d10425))))))))) (q (q (q (q (q (q (q (q (w 0x113c2d14141880a 0x3ac03780f90282 0x23cc1408e25001e 0x388471180f70122) (w 0x3e602588db1236 0x50614086170b45 0x2702109c8db11e6 0x15c452423b89de)) (q (w 0x203411d89171bde 0x26440d1876113d2 0xa5c3e584610eaa 0x33404b80e9041e) (w 0x20dc487890b0426 0x23cc140812b040a 0x389443380f911b6 0x388c07b80911bc2))) (q (q (w 0x12c46d891b1c42 0x23cc074814080af 0x3e646d80f70122 0x19405a823b122d) (w 0x20e40a0809701d6 0x236c14085a3089e 0x3dc04888f3079e 0x12c02b80f911b6)) (q (w 0x246c7128e211c46 0x388c46d80f70856 0x1c546fa404b9c42 0x236c06b88a51d5e) (w 0x12c4438465030a 0x12e4338de11c4a 0x229202bc55f16c1 0x2d646d809195ee)))) (q (q (q (w 0xec02b80f9922e 0x247a02bc91b0072 0x167451b40f781ee 0x11742af88a5122e) (w 0x4940c841419182 0x26f400980ef11e6 0x160c2da86350c76 0x245c29c851d0a32)) (q (w 0xec01c804b016a 0x33402b814108ba 0xf6c46d80f71236 0x109c41940578962) (w 0x219c0c288a500ba 0x3ac46d888701df 0x15e06680571226 0x245c53a855f0a39))) (q (q (w 0x50c34941419236 0x1e07580070d2a 0x221c46d80cd01dd 0x1ac03181fe81df) (w 0x3dc51285bb08f6 0x246c07780eb000e 0x50427c84b1019a 0x247446d80390076)) (q (w 0x2462003c04b00ae 0x17c4d08583180e 0xa74489875b04e6 0x246c43388a50c22) (w 0x3340a088db0096 0x1c48a803b0072 0x41c02987fe80af 0xaa427b80f513b2))))) (q (q (q (q (w 0xadc15a82b903f2 0x2304116822705ae 0x37c40e382570b06 0x26840ee81e1180e) (w 0x1d743ad871b0dd6 0x151c452805d053a 0x3ac02f88671232 0x12c0488913085e)) (q (w 0xcc01c8011019a 0x13e448d8007122a 0x2292019c057123a 0xcc46d40538c22) (w 0xcc5c389168067 0x1e48d8007122a 0x3b2019cb871235 0x27cc51c80fb0902))) (q (q (w 0x13842a388db079e 0x10bc02f83751232 0xcc48b80071236 0x244c01980f880af) (w 0x274414e403380ae 0xcec46d841901ea 0x17421583cf148a 0x246c43388a5084e)) (q (w 0xcc48a80cd0096 0x244c02988da80af 0x772029c05710ce 0x42c0be84b50392) (w 0x1c6c3758df517a2 0x153c0d7875d0eb6 0x2fc060891903ae 0x3c4031805d015e)))) (q (q (q (w 0x229446d80f710ce 0x246c00380cd121e 0xcc48a89130842 0x14c48b855f162e) (w 0x193a003c04b1236 0x5c416240338096 0x11617980450d72 0x33942278d371239)) (q (w 0x8c425a83cb1796 0x1bac08581e103ba 0x1d743ad871b136e 0x17448b817d031a) (w 0x184457681c50d3a 0x244c07b886701be 0x243c216842b122a 0x14e20f804b1236))) (q (q (w 0x288a02bc0330a9e 0x15c46d40918a9e 0x236c03180f680af 0x2464258891b07b6) (w 0x1b2466640c180ae 0x155445240ef894a 0x8542858a4a81e3 0x1afc1ff83fb07e2)) (q (w 0x19041fa8a4a81f3 0x3e452e85090a22 0x20e40e0832d1a12 0x3e635f88670cca) (w 0x281a059c5b10165 0x39420a0c55f03ce 0x10b407b41718bc2 0x24640b8818d8856)))))) (q (q (q (q (q (w 0x394202bc64d00ae 0x282411781918bbe 0x184448983cf0aee 0x157c2ae89170676) (w 0x2294003891b0066 0x229448d805710ce 0x1384506850080af 0x10bc02f81a39232)) (q (w 0x245c2aa86111226 0x26845158915170e 0xa743ae875b0e36 0x15c443886701ae) (w 0x15e45280071236 0x15540038a450345 0xa0414a875b1342 0x246c452805711e6))) (q (q (w 0x1e452855500a6 0x219c00386111225 0x2e1c48a4007914a 0x229448d855f0182) (w 0x244a029c007122e 0x157c01980530856 0x236c48d8007122e 0x3ac196840a800f)) (q (w 0x1b3435f80f68067 0x1e025800680a7 0x12e3698687023d 0x17d40258a130891) (w 0x16bc5e0404b800e 0x46448e40578b86 0x113c04d83490216 0x7845be825d04de)))) (q (q (q (w 0x20dc487890b1b6e 0x219c02e8557084e 0x1d043e787c111b6 0x1e043c1875f0dde) (w 0x8bc19b8ac10f12 0x247c28f800709f2 0x2454213842b079e 0x145204dc86700ba)) (q (w 0x2d3c10d832d0d1e 0xc9402586d30c82 0x245c50984eb0ab6 0xf3c00385f50136) (w 0x394224804b8856 0x112204dca5d114a 0x236a060c09b0ab6 0x2a9c5e040e581f2))) (q (q (w 0x3e62d685110d22 0x3e2060c0e50181 0x47c34982e90b7e 0x26c060847f0d9a) (w 0x16c13781de8137 0x26943178b408183 0xb4444340e59666 0xa7414080d711e6)) (q (w 0x1a740c640f9852a 0x68e02e82de831b 0x1b445d41af84c2 0x8341bd85048383) (w 0xc4c20141d78b3e 0x74009801b061e 0x2cc46041e786da 0x84e3368d0283ff))))) (q (q (q (q (w 0x31c5078da50681 0xc4210acd9d120a 0x12945388d7b0cda 0x390c35b42278d8e) (w 0x199453b42478cda 0x74403788a884ab 0x2c220e8c125029a 0x280c48942738896)) (q (w 0xa64066811901be 0x219c60b862f10ce 0x2ccc48e427b84ca 0x164c2a9862f04f6) (w 0xab6132826284f7 0x13fc3eb874110ce 0x9ee2c9855304f6 0x39c33e42b5800e))) (q (q (w 0x3a345ce40e78cfe 0xbbc1448b6b166a 0xc4a15bc0ff059a 0x24e31d83d30126) (w 0x25fa15cc9c51945 0x7a15dc00b00da 0x2c48c401f80de 0xfe404942c592fe)) (q (w 0x117c556409387a2 0x2b5c5748262858f 0xb7e3608a4a85af 0x1c405c82f3065d) (w 0xb34427806f00d2 0x36f436f40b991a2 0x2584000887685c3 0xe54054804485c7)))) (q (q (q (w 0x16f4194814f104a 0x3ac16686710916 0x32c05c87b9056e 0x1b14427820501fe) (w 0x36f4315824c808b 0x1dbc4c689ab052a 0x11446886db0173 0x2534498884d10ee)) (q (w 0x22d4475853312fa 0x2c4bf86c505c6 0x316425a40458962 0x1dc4086834b19a6) (w 0x1d744c887610e36 0xa4c06786590eaa 0xa54065c281031e 0x25f443b842700ba))) (q (q (w 0x240c140894d1aee 0x25fc36288b5008a 0x2a7a0a7c8eb0016 0x25cc0a0897d0196) (w 0x21dc213805d0346 0x23ac0228903129a 0x22d40a788d104c2 0xb8c005897f0d8a)) (q (w 0x109c02e8250808b 0x62447588770197 0x11645a8045112e 0x5220a7c2810565) (w 0x11448c424d8c42 0x3ac074815c808b 0x100412f83a482bb 0xf4c14882cf0cd6))))))) (q (q (q (q (q (q (w 0x3abc3b7817684a3 0x25f4232825f8576 0x23ac43b891904a2 0x225c066804512f6) (w 0x97c48c425182ba 0xec14f425f91d6 0x3b400c82508077 0xaea01dc15d0076)) (q (w 0x23ac48c818f1922 0x21dc01d88d1019a 0x5dc5628e148077 0x1144bd89190576) (w 0x9461368dd882bb 0xaee022897b0576 0x23ac43b8c3d1169 0x2464066804512f6))) (q (q (w 0x190201dc03b1206 0xb9627782e38516 0xb9e43b80011231 0x40201dc03b12c2) (w 0x195c04241018b2e 0xba61368210810b 0xb7416d8dcd1481 0x93e0c4824e85d7)) (q (w 0xb4c1b285b113b9 0xbe616989dc85e7 0x13e447582bd01c9 0xbee22e8a40857b) (w 0x238a17ecd6515e1 0xaf201dc03b05ce 0x97a15ec97b0b1e 0x1144bd88eb01ae)))) (q (q (q (w 0x572173c03b089e 0x2584246889701ae 0xec47589190002 0x2fac15b890282bb) (w 0xaec468897f0ede 0x213448c80d10016 0x25ec475894d1262 0xf144b0848b008a)) (q (w 0xec0ae897d11d6 0xec17388968077 0x2dfa01dc15d12fa 0x21da022c2950b26) (w 0x2c7c4bf403b8076 0x2464000800b12c2 0x57643b803b12d6 0x35c44b84811405))) (q (q (w 0x2584066803b12d6 0xade43b88eb01be 0xec4b586c70589 0xec673896a8577) (w 0xb1648c800b12fe 0x2c4bf82bb0335 0x21dc48c800112c2 0x2520cdc03b12d6)) (q (w 0x26241098bab0562 0x66c0cc8b451c26 0xec4b5884f058a 0x2464005897f0576) (w 0x240c09780d4812b 0xaf46488b8312e6 0x66404a897b04da 0x25f416281750336))))) (q (q (q (q (w 0x10bc15b88eb02ba 0x21dc48c800112c2 0x25ea04ac03b12d6 0x2eac44b825f01de) (w 0x113c23e848108e2 0x2c4b0897f012a 0xec4b589190002 0xadc0ae897d10ee)) (q (w 0x1f43c7403b916a 0x35613b8e80812b 0x3674063898d0129 0x2c7414a4095920a) (w 0x1f2a077c59d0dd2 0x10ac4f9412f8016 0x2082024c04d0092 0x1243f887cb0002))) (q (q (w 0x3600b800d002a 0xea00ac55d0075 0x147c19d40178ab2 0x136275803a8093) (w 0x13da0aec4f10075 0x178401d419b8a3e 0x9de29d803a84bf 0x74a158c51f0bd9)) (q (w 0x156c01d41d38a3e 0xaee279803a856f 0xea15ec5e50075 0x284c01d42c58bd2) (w 0xc2659f803a85cf 0xea185ca6b0075 0x24fc01d430d97c6 0xc7e495803a8623)))) (q (q (q (w 0xea195cbfd0075 0x15e401d432f9bba 0xcfe2a0803a8677 0xea1a0ca570075) (w 0x304c01d434396aa 0xd6669a803a8693 0xea1b2c51f1b15 0x291401d405f80be)) (q (w 0x18e031803a86db 0xea03ac0750075 0x147c60541318262 0x86610c803a86e3) (w 0xea025c04b0075 0x3194402403b82e2 0x341b480cd01ae 0x1740c7883282e3))) (q (q (w 0x79c20f842f0fde 0x403687f102e2 0xd9c1b487c70f96 0x5c6006867906ba) (w 0x113c1078a4f173d 0xda420381e7019a 0xc541ae830f06ce 0x1e6400087f10626)) (q (w 0x1fc4215800d0016 0x27f218ac7c70002 0x1e640b8848d01da 0x1f7c189830f0016) (w 0x3400087f1062a 0x10e021870a82e3 0x146218ac3291db9 0x21a1b4c04d056e)))))) (q (q (q (q (q (w 0x343fd4087801a 0xdf60068a5a86eb 0x2d121c4c00d1649 0x341ae4397801a) (w 0xc4e006831286bb 0xc3a1b3c00d06cd 0x34454430f801a 0xe960068d088743)) (q (w 0x17ca1dbc00d1561 0x3416443b9801a 0x7ee00681fa8593 0xcd2032c00d00c9) (w 0x340984335801a 0x876006821c8263 0x74204fc00d013d 0x3404941d1801a))) (q (q (w 0x7d407f816e801b 0x10ac19240938032 0x7d6164821c82df 0x1d7c6e8807d1ab9) (w 0x984612829c843b 0x4f40a088cd12d2 0x224c06b871d12da 0x25c4439806d0a66)) (q (w 0xb26572829c827b 0x1dac12a85b107c5 0x19740334325859e 0x224c4398915027a) (w 0x4f64b883250a66 0x26342468ea10539 0x98c32e87391126 0x68c4b4814112da)))) (q (q (q (w 0x233448a806704c2 0x4dc09e80f310e6 0x27ca033c97112de 0x107c07a830b0092) (w 0x68c58d8b2f1da2 0x32e2192c05d0502 0x10ac1e789f30542 0x103c18843c38092)) (q (w 0xf8c1e182e7056e 0xc944b485c11496 0x28a444980d7180a 0xaf40248ae28623) (w 0x25a42e08a4b07c6 0x301418883250d6a 0x224c06b891500da 0x4f407980671452))) (q (q (w 0x25c409b871d10e6 0x2c48a406792de 0xc460ac836c827b 0x21ca033c13d00cd) (w 0x4f64ae89150002 0x16b4525406780ce 0x1adc0558396864b 0xb740bc83008157)) (q (w 0xaee15d82e282f3 0x239a171c25f0d69 0x1240b7406780ce 0x248400589708787) (w 0x1ba414d43c99bc2 0x5c02682188797 0x308413089148433 0x37c43eb805d0e82))))) (q (q (q (q (w 0x193c4b480151162 0x17d41e48067140e 0x1ce43e78df087ab 0x2454000815887af) (w 0x261a1eac87307aa 0x1dc454e8dbd011a 0x1ce439d8749131a 0x155c02e86e31a72)) (q (w 0x2114458891518fe 0x165c43989451252 0x19c46683d512da 0x101c1c58492811b) (w 0x23604688e687ab 0x8ae0fc85af0455 0x23e047837d0291 0xf2a090c1210499))) (q (q (w 0x26ac04a4149963a 0x23421581f4812b 0x9361778671027a 0x2543b7817710e5) (w 0x239c4b8824d1126 0x251449488450016 0x8521bec8b100ce 0x31640bc821d1026)) (q (w 0x239c04ac0950ede 0x251449488451126 0x19c1be88ff1162 0x26d45ec867e82f3) (w 0x4f43b7898d1356 0x23fc03388e70cb2 0x2fac473421586fa 0x26d210ec37d11fe)))) (q (q (q (w 0x18121e5c13d1d42 0x1dc04c80c10a42 0x7b43a2874709d2 0x1d843fb814f034e) (w 0x10d42ab83cb0eaa 0x113c2ca8791086e 0x8146ce867f0cfa 0x4ac09e83db011a)) (q (w 0x19641408cf700b2 0x25145f782dd05b6 0x85418288451252 0x1fac39c85f51da2) (w 0x23fc0bc88e7043a 0x62c03388b106fa 0x1de1be88ff11ce 0x2362c7855301c9))) (q (q (w 0x3b203bc0771229 0x3012008c0190022 0xa94083824703d2 0xa7c20c80f50542) (w 0x24540ac83cf045e 0x140418b887300ba 0x1d743ad871b1342 0x152409e83db053a)) (q (w 0x1244b484e11162 0x4f200cc8e7019a 0x101a04cc049045e 0xf1c280831702b2) (w 0x1d543ad87f71342 0xf6c32c8281153e 0x4f4270854900ce 0x30645888e700b2)))))))) (q (q (q (q (q (w 0xf3c50184ab07a9 0xbbc33886b902b2 0x26406088ff049a 0x25a41ed80670cf2) (w 0x281a00cc13d0032 0x25b409e83db02b2 0x55425a406780ee 0x6204cc10f0216)) (q (w 0x1dc1e4401980ce 0xf2418840198032 0x1dc4b6813d07b6 0x28456140198032) (w 0xbb400780870386 0x24c161828714f2 0x3e335829904fe 0x3c3ae87c514c5))) (q (q (w 0x221c0c280d7000e 0x1ffc13a844f10ce 0x26c1c984770912 0x3dc00c891f031a) (w 0xa1c0648e44801f 0xa3c3e5406783b6 0x25c01a80670522 0x26c00782250452)) (q (w 0x11dc13a818d0ffe 0x3dc48f83930912 0xd60c68d10801f 0x72c39881d10165) (w 0x52a033c48d0cf2 0x1de0948087014e 0x24e2578167082d 0x52c0b68273082d)))) (q (q (q (w 0x2c1c12180770126 0x10140b980e9158e 0x18dc5ed818d00e2 0x123448f81ff05f2) (w 0x19e07b88c100ce 0x26c48b82b51149 0x24e1e780f680ef 0x3dc16782f9001d)) (q (w 0x10ac03b80f6801f 0x3dc00788c100ef 0x1de03b80f6801f 0x17042e284770069) (w 0x247c03b88c103fe 0x3e007809301ee 0xf3c43381e3000d 0xa5c3ae871b0f8a))) (q (q (w 0x219c0c280d70502 0xaea01ac8870856 0x245c14b87550206 0x29b4032809b019a) (w 0xd424683cf0856 0x3c07982810cbe 0x6448f800701ee 0x23041698066801f)) (q (w 0x19ac07980350cd2 0xd600c80f7001e 0x19a43338327037d 0x245c13d88a480cf) (w 0x3dc007803500ce 0x234452400f800e 0x3c48e8007006b 0x3dc1e1804a801f))))) (q (q (q (q (w 0x3e452800f122e 0x3ca025c08d1309 0x35dc29988d7035e 0x32440e040678016) (w 0x1de06b818f0016 0x11dc1fd8aa509a9 0x3ab469b855f0912 0x12427c822e8127)) (q (w 0x2840b789788143 0x3c024800b035a 0x235c64888ba8143 0xaec31f83d105e6) (w 0x1b9c07580e90f32 0x2c4c2818f019a 0xbe424b894a8167 0x12340598a028183))) (q (q (w 0x2840d6887d0032 0x2ce007800b130a 0x86c196868f0681 0x1344f0828d0f32) (w 0x10ac1ec83cf056e 0x22ea064c00b035a 0xa5c4c8877105d2 0x11dc26a834904fe)) (q (w 0x3de06b821b0912 0x105c24a835b1175 0x3dc0b88e45017e 0x10ac1ec82bb0192) (w 0x260c059889d079e 0x6b400c887d0d96 0x3c00589850142 0x260c1368d388167)))) (q (q (q (w 0xc2c1738ec500ba 0x2c0c7842b0382 0x6443e89850166 0x284007800b035a) (w 0x190433a80f28167 0x2272064c27f0502 0x33406b8a0308f2 0xf441af8d1081ef)) (q (w 0x109c08441038856 0x3abc44e87150f7e 0x34441e8844f08f2 0x21f40c7842b01ee) (w 0xd7c00c80b30016 0x41e00781ad07a2 0x1d7438d8e151175 0x6443e80f7052e))) (w 0x284083804d0192 0x3c0d6800b07a2 0x1ef 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(3,917568),(5,1040449),(6,69218862436267560658968708),(7,139653009637429),(8,10940022933),(9,128657491853445),(10,16175145062),(11,132506789388390),(12,1835104),(13,128657491853459),(14,128657491853475),(15,66498779238551853317988485),(16,8523358232),(21,1139541012483276844),(23,17114325050),(24,1139539363417530432),(25,8449599696438547423365),(26,563012082606800949),(27,15302434957),(29,1153061708514156646),(30,1878069772278440037),(33,2435123356611209478148),(34,107605761649015340908585005),(35,4612235514213554298921),(36,1630311),(37,76776087272057784441937961),(38,15369789542),(39,1391648022005620768),(40,4612235516959917588512),(41,1157564206682734645),(42,596757829656321447083443396813),(43,1067479020399337536),(44,974901),(47,132506252386406),(49,17114734694),(50,8117540287063797285021),(51,42540448223618676428238945078156271641),(53,1153060607593242781),(54,140192094945305),(57,202864257908784),(58,77380587633865029775368294),(59,3578961113415510368281),(62,14648101939498054819846),(63,9224218816401005355167),(64,633901773896604304574244364498),(65,140202431004822),(66,562999987106652180),(67,11678236816),(70,563012082606710825),(71,619036517499586984766352867476),(72,10920936388788704559129),(73,77380624540868923878973566),(74,20771479539563118955765326721988141062),(75,117109062541376),(76,5679292590045132641174649800097800),(77,1139536614303375424),(78,1058471820607840434),(79,4787228079226556281432398797979805),(80,139653009956917),(85,77380661420846273020133608),(86,69826572361793),(89,139653010128949),(90,6778691648),(91,77380587633862830148223189),(92,6510962997101336666152764105236486),(94,140202833780934),(96,628950013739417743627197325438),(98,860291444220715170),(99,1711436585461456925),(100,1017933926402269235),(101,3578907063622039740441),(104,20771479586608467262989130801130708998),(106,77380661380311127191576749),(110,1148557009375502556),(114,563009334029361205),(115,1010273924621969205002758537261),(119,4612154448320146087981),(120,7047258176),(121,1523770),(123,139653010907189),(124,11364333864018952757273),(126,175932665503792),(127,102815948365981),(128,37783101295542764218720297),(129,125359091310805),(130,124829450079968415953330279),(136,13023815695588877836308),(137,77380587633854030900600916),(138,1157541660923494484),(140,9335047832002611060757),(142,14610226662232278917138),(143,9335183030712350212309),(144,527419283148955378952613036179),(147,41543222946071605709378039526515245202),(150,169330495365149),(151,89070240825471),(152,9445881521093827756134),(155,141295700901984),(159,1153061709319463085),(160,9445881522748665929941),(162,29319919527920163474620448),(164,37782916828106975730901012),(168,1711436585461620813),(171,10330573032681254363144),(174,15772442726),(175,29058621493),(176,959382731590189211),(184,729663412841750553),(187,11806425149668885504025),(192,84628054184644544429195281),(195,8707908163813708038348),(197,25568960565),(200,1153061708514549947),(201,1947304454500553425822304321011718),(202,1947304459941199242945950717706246),(205,1053967672365301863),(206,15033704604),(208,9445872508951737442492),(209,3726508044407623983129),(210,619038634411056911275171012764),(212,9408839397119966290074),(213,980563363679048020811141709890),(214,17047388225),(215,30527775287740486996271129),(220,75868766168444007664091299),(224,69273594953753),(226,169330495365145),(231,66498963701488990584733843),(233,95668720124007),(234,9445881522749269565597),(235,107605466460576114031329325),(236,237708063293524588113074257929),(243,8634067138275356352716),(245,208915598630997),(247,140753663467733),(250,75565833678725352730763421),(251,140203907653845),(253,8892362070658620096669),(254,61149680734389647049906098141479174169),(255,1139541012482883628),(256,959364587500765331),(257,1711436585461522509),(261,1711493214270103659),(263,563000534916046868),(264,1441205211434975261),(265,1153061708111528111),(267,71636086715060426458071173),(268,1148550411499913318),(269,990910679573217413),(272,1139539363417989144),(275,9408852906269581279422),(277,71032841357924768882655372),(283,309515538777264968922904731673),(285,1085493415888847011),(286,1153061709118423103),(290,11543765036),(291,9445881512850980585650),(292,842262751052398616),(293,18777495598732707710884511605890203654),(295,106390084321065884874973213),(296,11806425167262682259481),(298,140204712886460),(303,140203907735654),(305,1333127615330197529),(307,66196547783655892404306060),(312,140203907653848),(314,1139539363417989184),(315,1071984269830963302),(317,4169419059408652312617),(318,8855279425829293351056),(329,26598323611591230288461832),(335,14765695172),(342,1333127615128870937),(344,1080995317913337959),(347,15638241382),(348,8449590678241492107427),(350,140203773485158),(351,140202833756310),(352,855787295844155546),(354,140203772993638),(355,106389051190801168848887833),(356,4169256923773947551764),(357,1661890388128243737),(363,34155290566801129059065876),(367,1148557009375559900),(368,6247175296520074595593909465907206),(369,9445881521099398430822),(370,137454323122339),(371,140752858054758),(372,11806425167262682259485),(373,517249969057436205706030699464956550709254),(380,9335178530960543424669),(381,1711436584387780667),(382,34155733486843122430640160),(385,71335294371938787261096149),(388,1126015367510253670),(390,8620598554945360952153755846574128),(391,108312768168068),(393,116009349562500),(394,71334482607099954548801669),(396,1441187617638162449),(397,563005483926331433),(399,1148547663123529830),(401,9445872508948716953684),(402,9445881522748263276764),(403,1053968221517553861),(405,129757741351014),(407,1085496718383169638),(408,1053962173800874181),(409,9445818460806594273425),(410,9224425999028039598226),(412,21878325319),(413,1085496715363328102),(415,1148547110884655206),(416,1062977070777794662),(417,1153061708111528038),(419,11678179472),(421,1441205211434917905),(428,9372026979263331221606),(429,4169401061503622520857),(430,112710814679172),(433,1711436585461579853),(434,9224227824150619799655),(435,120407396073604),(436,125907236061286),(438,140753663361126),(440,1080995318114664551),(441,77380661434362016482951346),(442,1126002722790940816),(449,128452353245149422426816524),(452,132503030833310),(455,9445881522748665733277),(457,1139540462862295213),(459,17114325136),(463,10920927390935567114248),(464,120409074065540),(465,9335047913369357680668),(466,13221912708),(467,9298149873240913420309),(469,27984830484),(473,1148555356684542047),(475,97318457319579),(476,1153061709118578832),(482,563003285439946777),(486,1787978535727161362),(491,10957928986368522166313),(492,139105067008126),(496,4612140935321770958889),(499,1139539363417530392),(526,257520848090868998546271764488),(542,1031441426414936227),(544,121510733480134),(552,23576857594766550171230217),(555,1148557009375428796),(587,1139548158436941981),(590,396363501016621075),(592,9445872493555621273726),(595,3837215526049129168904),(602,2877899257575767162896),(605,4169202877829640036372),(606,990908478737612924),(618,1144042962843959422),(621,9298212976966775767068),(665,1153060607123480733),(688,122060287819967),(699,70730573135648049870381204),(704,124826276857169123925016614),(706,1603343596932366437),(716,139102516387988),(721,572025878327238706),(740,218255071567890),(747,237708969987889299084955287558),(777,140204713033918),(779,14295400541),(784,8154420250116200046739),(813,1391679362986172466),(829,37783433377473436244803625),(854,1139514622123278364),(855,1391681011582828645),(856,76473782453573927482794147),(876,14647012050793696116740),(877,11806353092075116109849),(879,14610172612439680614406),(881,1333127616471048217),(882,15089787958356128956422),(885,3481897),(887,3547417),(891,3350797),(893,14462598659850004201478),(894,102814874501267),(898,1914091968401842201),(904,990912329042010260),(905,959355791609077784),(907,3449113),(909,3514649),(910,140754468954238),(911,3219739),(912,4169256923773947609108),(917,1333160055285293081),(918,3547421),(925,3449129),(926,2531625),(928,3547433),(929,3219755),(932,3416365),(934,3481901),(935,3547437),(943,3547445),(944,3383611),(947,311984466277949301900057903110),(949,1153060608666984621),(955,3547457),(957,3252551),(962,3481969),(963,3514697),(965,14352044320389790793794),(967,14610298737421724516418),(968,2150173130585465956269840052797468),(970,15053020595190753755202),(975,9335119983066211024996),(994,3514721),(997,89070240825408),(999,3416421),(1000,3449189),(1006,89070240825368),(1008,139104396026044),(1011,208915733127260),(1016,954852191243370580),(1019,15237560108916392214578),(1022,9445872497403911209004),(1025,292763116193054752),(1028,1153060608600219836),(1029,1053962173800874068),(1042,990909029164671124),(1046,1130522268021661844),(1049,3246865665346995650568),(1061,7859155234852317593747),(1065,23958347829),(1077,3984960646212179370025),(1093,14647012061241271173124),(1135,1126029114828538034),(1146,106390084249006641569308697),(1152,980563363679120083354257047618),(1158,8191345281055881388189),(1171,14648101949944287895558),(1179,1130524467246309524),(1181,85838345315541998721253396),(1193,13577312605487772475433),(1195,37783433377478385121165360),(1219,1441214007528112173),(1221,584365431650461100515561529484),(1222,3416373),(1223,208915598770235),(1224,3449141),(1226,2150158270771006118228631549427716),(1228,3416405),(1229,1148522921024913564),(1230,139105067114622),(1232,3481957),(1234,554002134774620213),(1235,2629929),(1237,3416445),(1242,169328750534676),(1243,3514709),(1244,3121461),(1245,209460522270740),(1246,4612172457768638652436),(1249,37783433305411993916342304),(1252,22884556820),(1255,1955499000746660233224),(1257,122060287942854),(1258,31435650271091025005191176),(1260,1126024166355148978),(1261,1711436586065731685),(1264,137454121820338),(1265,37783433377475084706750505),(1268,3383679),(1272,128657491853336),(1273,118761551610006),(1274,9445872513899337982109),(1275,4612172463818771538005),(1281,14765695124),(1283,140753663467736),(1286,118761551200325),(1287,2150158270771006118235229424582662),(1291,1157541660923265108),(1294,12987503176741796053024),(1296,1153060057568477296),(1300,9445881522746786422941),(1302,1139548160852983981),(1305,15384998937023700443156),(1308,544758907139085299434449027125),(1309,31435797993673398306619412),(1312,208915598639163),(1317,1153061709319864540),(1319,140202900865211),(1322,292763116058705940),(1326,140204712984792),(1328,75566313316601913243377842),(1329,12987016787981905428505),(1331,742854090684827965437199532044),(1343,111225861386506744800010320),(1345,13577312600539970150445),(1346,208915598639155),(1349,138003609075862),(1351,208915598680155),(1355,111225344855152482161369129),(1356,208915733127276),(1358,11068532868722635128873),(1359,20670013493),(1363,990912329042010308),(1367,8449599696438547857613),(1379,71334187369106840803901597),(1386,12544240887016878153757),(1387,10330559509787811454996),(1389,1333157305902301225),(1390,37783101313563760603562032),(1391,37783433377477285340905520),(1392,12544240884268300673044),(1393,14899912902),(1394,1391674411626864665),(1395,10330856773201741160456),(1397,2292162375698713508339665565024264),(1398,382835108136353817),(1401,1333122667527872537),(1402,11843278118066659557384),(1406,85772041625732),(1407,10330613577173199724569),(1411,71334187369105191335133341),(1417,972894631594852445),(1418,9335119958324179501084),(1419,17181769941),(1428,8707894651364685750405),(1432,118761551593620),(1435,4612100397977322299417),(1446,1715930838636208196),(1448,13577312604388730871856),(1453,4686035993059863732253),(1454,140754602909886),(1457,1153061708514549950),(1459,1058450378654703789),(1460,8670825501388973645981),(1461,1058450378587480221),(1462,118761551610047),(1463,25568911380),(1465,1153061707172241598),(1472,8449410519962276364451),(1473,2398342471100536193044),(1478,9445881522747860492493),(1480,11400650838089365364756),(1481,140204578537635),(1484,12101573072442370629657),(1490,1441187619047579689),(1494,12544222869320035377172),(1497,1603343596529557549),(1499,21542953013),(1503,2695465),(1504,128657491853376),(1505,128657491853364),(1507,141304223744064),(1508,257518127491175944729464569864),(1512,84628386437713650757304337),(1513,1153060608197222573),(1514,9445872508950931677341),(1516,14294949909),(1517,139105066909760),(1519,14093884496544566927422),(1526,21542428725),(1533,1603338648727339093),(1547,1391674410486013977),(1552,1333121018260430856),(1556,1139531116745236628),(1561,3345258796717500485362797743522003450299809796),(1563,14093884496544566927454),(1570,202864257794080),(1573,1860053724232704050),(1578,9335178527112722612397),(1580,1441187618846269481),(1582,1441187618846138393),(1590,140200283259030),(1592,1261056276323049479),(1594,4685765761137155350569),(1596,1441205211435089949),(1599,94565583691817),(1607,9445872513900143747292),(1608,2398315445104255696916),(1610,1441214007528112169),(1612,1441205211435089945),(1614,1135035763589218428),(1621,31060032041904160473561125012703293039438213578768),(1622,1603340847951945763),(1626,1441187617638129681),(1628,1148547112965390514),(1629,5152044032257279179542126351687710),(1630,2271899778577775274351287710793772),(1638,1153061708514549982),(1639,13134568228071808999492),(1641,96725650673923516201844767),(1649,309519165702428369790238531609),(1657,25568911410),(1658,563017030878797874),(1660,37783433377478385121165392),(1663,2892057),(1666,1022435876964696212),(1671,1153061709118398654),(1672,8412706208291128754380),(1677,131957033566311),(1680,1878047778421514265),(1686,176480005865580),(1688,187470289715220),(1689,1441205211435089951),(1691,9445872508951536042110),(1692,3837215527698396610568),(1693,15385971723340379357237),(1704,169328347684889),(1705,111225344864159682825420845),(1706,11843318662559813140528),(1707,14295810143),(1713,13135468948547038912565),(1715,13577312605487772336169),(1716,1950120764279955481),(1721,10330613559581013680153),(1722,436878303664775193),(1723,9445872493554614640766),(1725,120960776315076),(1726,118761551593565),(1727,119989614149839496648482822),(1729,1582216129874555527191914881269764),(1730,1441187617906696224),(1732,129665153358410437695766560),(1735,12987016787982040104992),(1736,76776124651994073097543806),(1738,9335137999115062558772),(1742,208915598811243),(1745,29058572308),(1749,10920981453922506186790),(1752,7708078258234493011926402763825158),(1755,169328347652115),(1756,419240837358325359305714266051415610802180),(1758,14648101939498054787078),(1761,3246919720087664664584),(1764,13023797650400015990792),(1769,1387210944106897428),(1772,1441205211434975257),(1773,208915598762029),(1777,13135468946347814060085),(1779,1148541614534836422),(1783,208915598762085),(1784,13134644787066249257001),(1786,10330613552983339900948),(1788,15385147560757058314260),(1793,116551789551637),(1802,10330613566178083414036),(1803,9445872506202085826686),(1805,20670750773),(1811,12013568064),(1813,954857686586523697),(1814,1157519670690938924),(1832,140754603065531),(1834,980563363679120080605477978178),(1841,1026915278745280556),(1852,9335178522163913654445),(1860,1711436584656314445),(1861,9445872513900143796412),(1862,8080529691580627828893),(1865,1153061707574919358),(1868,982944340645534065972954054660),(1870,1058449279075770522),(1872,14765694997),(1876,21103786607843360405955800021114101766),(1880,12987016787981905862688),(1881,1157550457016418404),(1882,141295700672576),(1887,292763116058681369),(1893,8855504637150434468012),(1898,131945757835313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2313457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c2e180d111ad 0x13419380550682 0x24f442c8959056e 0x3342bb405589aa) (w 0x32c02e889d1066 0x1540c788bb084e 0x6443e80b301ee 0x2c050842b079e)) (q (w 0x25e202ac00f035a 0xadc45d8983011a 0x334c65d40d1802a 0x114c23087610ee2) (w 0x2e0c10787551322 0x3cc32c8281136a 0x2c64888d70676 0x2c5c36988bb0ac6))) (q (q (w 0x15433c818f035a 0x284059801901a2 0x3de007800b10fa 0x19e40d686d3162d) (w 0x2c05080b301a2 0x109c4e14107801e 0x105c5018495089e 0xcec0798659079e)) (q (w 0xa9c58b864b031e 0x34600580d1065e 0x34446b80b91b09 0x63c49e885912b2) (w 0x22ec0d6800b10fa 0x15407b80cd020e 0x3c00580a10166 0x38ac4b1400f8032)))) (q (q (q (w 0x286215811e80ab 0x2f2059c00b121d 0x256205cc9590092 0x2e44a040b38166) (w 0x21b448780010016 0x2ce36380b28173 0x109c2a7805d0839 0x1b41ce839b0732)) (q (w 0x64487800f031e 0x6205cc86d0172 0x10b400c40bd9bce 0x3de29980f281a3) (w 0x243a083c6c5001d 0x64455839d06b6 0x2cc083895110da 0x41e37189508167))) (q (q (w 0x1d0470a801900be 0x44a088ab0dde 0x17e05c886d121e 0x2504084c2b7162d) (w 0xa9415f410f8002 0xc5c00c8227079e 0xd441a6841f084e 0x1e2408789490aaa)) (q (w 0x25641cd839900be 0x44a0805d0016 0x22ac05980b9121e 0x107c506405f90da) (w 0xe6c1cc8351069a 0x47e2a18b16821f 0x243c0008b171281 0x41a094c0b310da))))) (q (q (q (q (w 0x1e243a08129002a 0x17c066811f021e 0x243c000894100ba 0x2e4455886d0166) (w 0x1b04367800e80bf 0x2ce3638018801f 0x6205cc6cd0031 0x1b0c00c4107885e)) (q (w 0x47e3678018821f 0x62094c47f0031 0x121c00c413d8da2 0x53e0cc80188297) (w 0x620acc4810031 0x120c00c41678d92 0x5be23e801882db 0x620b9c3bb0031))) (q (q (w 0x128c00c4179894a 0x6662548018831b 0x620d3c3c10031 0x11c400c41bf877a) (w 0x72e23980188387 0x620cbc1970031 0x134c00c41d189ba 0x6626b801883b7)) (q (w 0x12420cec4b10339 0x12c424941e38962 0x67e258819e83d3 0x24320f6c1290745) (w 0x1b041c7421588f2 0x5063658140843b 0xe6c25a40938126 0x89e0948696844b)))) (q (q (q (w 0x2382114c1790d69 0x5e4666405f80be 0x6405481da845f 0x5cc0b781da8033) (w 0x90e1e78d1082e7 0x93621f84470805 0x1812139c107140d 0x230212cc5d304b2)) (q (w 0x12ea13fc8610002 0x4c097428784ca 0x16fc147c01b003a 0x4ac07642998a36) (w 0x4c244840881db 0x19a433386370072 0x6c00e812e8073 0x19a41938039133a))) (q (q (w 0x122405040398cce 0x18d419382990072 0xe64ce86690cce 0x2864ce800b11b5) (w 0xec422f8111058d 0x262088c42501c6 0x109402e8181093a 0x74204cc05f01c6)) (q (w 0xe146b98ad702ea 0x1c6c0718bc110ce 0x38c14082970eba 0xfbc22f80d0825f) (w 0x4bc698841f01c6 0x4be18b828101c6 0x348416987390e55 0x60648d8867110e)))))) (q (q (q (q (q (w 0x2c3348667025e 0x1a2433580f3133a 0x157c28d83170d1a 0x28431a868b0a2e) (w 0x244c4ce800b114a 0x4be4ce800b0072 0x146c34d838b0661 0x4bc33486670c6a)) (q (w 0x267400580a100a6 0x305c14d40a18072 0x16fc5e0412f81be 0x19a4333800b0142) (w 0x2b43e540a1933a 0x4c00e80391016 0x1e7c4ce85bf0036 0x2b6333866909f2))) (q (q (w 0x1b7a14cc05f0ecd 0x17c3c7429b80be 0xad602f86fa854f 0x1e5215dc05f0dc9) (w 0x17c3c542bf80be 0xb6e02f8caa858f 0x1e42176c05f1865 0x17c65e42f380be)) (q (w 0xc4602f8a0e8617 0x360a0cac05f0329 0x17c6dc432f80be 0xcee02f89008663) (w 0x39521a4c05f1b61 0x17c0c9435f80be 0xdf602f84508327 0x26520ecc05f03b1)))) (q (q (q (w 0x17c125438f80be 0xbae02f82ea8497 0x39a170c05f05c1 0x17c04a40e780be) (w 0x17e02f81aa812b 0x1c63f812f10cd 0x2c33580f30502 0x267400588a5133a)) (q (w 0x6ae4ce800b11b6 0x5b4443811110cd 0xa3c00580070062 0xd42088c6670cd2) (w 0x8c41378155044a 0x1e1c375810b03ba 0x10940978aed0e36 0x219c3ae875b00ba))) (q (q (w 0x221c1d480e31ba6 0x1a6c10f82d3072a 0xa3c05685130222 0x3cc14086670cd2) (w 0x155c01c80530cd6 0x6ec3e580af000e 0x2840de899d0016 0x97438a80988143)) (q (w 0x219c0c0812f1a42 0x145418b838b0d36 0x17d414080530142 0x1c14788a511b6) (w 0x19a433386350356 0x267400580ad0072 0xe4489866b01e6 0x9d201cc99d0016))))) (q (q (q (q (w 0x192c32686930606 0x61a04cc0390136 0xfba050c36109da 0x2b628a83171392) (w 0x344057caff10cd 0x221c0718a330e2a 0x107c32680a10062 0x1a4c2278913114a)) (q (w 0xc601c809900a6 0xf1c20c82a10c81 0xfa421288668143 0x5b45e084ed0142) (w 0x26dc0248441015e 0x229414e875d0e36 0xe4349844f1226 0x264029803105ce))) (q (q (w 0x78402e88668143 0x3cc54f875b0dd6 0x221c16982d118fe 0x153401c86950142) (w 0x264029803105ce 0x219a018c8a5000e 0x14c34980310232 0x219a018c0390132)) (q (w 0xa1c452409981be 0x17044608099000e 0xc646d88670062 0x244c04cc42b0135) (w 0x1b446b40318062 0x26e005826d04d2 0x28608380b90c9d 0x181a057c00b0381)))) (q (q (q (w 0x26c088cd690fea 0x79a097c031015e 0x4a419281db031a 0x1afc1d483b1171a) (w 0x93426a41558856 0x193c2df85ad0a22 0x4a408381db0d26 0x6061d480390762)) (q (w 0x6040d5c3b10171 0x3ca0aac00b02aa 0x18403586f51d32 0x35c06781ed1122) (w 0x2a74106829d0052 0x98c39c8749131a 0x1b41d683b1076a 0x210449281151196))) (q (q (w 0x19e4097815512ce 0xc404d80010016 0x3afc1d881ec825f 0x19e44b381151496) (w 0x160c04d80010016 0x292c1d88128822b 0x1dc44e41558d7e 0x1de349848d0252)) (q (w 0x4540aa88d70356 0x4562c1800b0072 0x1de005803900ed 0x1243ba84271b11) (w 0x1dc05c818f1bb2 0x160c04d800b11ae 0x1f142644077822a 0x376435c8775092a))))))) (q (q (q (q (q (q (w 0x1234094899b031e 0x1afc5258695089e 0x160c04d803900ee 0x1de018812f022a) (w 0x26e1318bbf1731 0x2f1a08ac0d7050d 0x4be246869304a2 0x9645e8817d05b5)) (q (w 0xd6406f82d7175a 0x25e401c812f12ce 0xde42c185930b12 0x1dc43f683530c0e) (w 0x1cec4cc871b0f0e 0x227419b87390e7e 0x155c1d8809b04c6 0x1742fa811504ca))) (q (q (w 0x6b448f409b884e 0x1ce406b83aa825f 0x9840338c21113a 0x24c4bc891f00ba) (w 0x3e0978983001e 0x19e33a8125011d 0x23e46581131121 0xb741768117055d)) (q (w 0x9c0f2837d0116 0x824106850503ae 0x1bac3a689a103c2 0xa043aa875b0ec2) (w 0xdd2013c9a5153e 0x5e435c408b8ce2 0x4960658890822f 0x18620aac6c10645)))) (q (q (q (w 0x154c6aa41818712 0x6ae1368c950b1e 0x70617b81990d71 0x2420ebc2dd1a65) (w 0x53c04341dd934e 0x33340cc8180829f 0x69c1cb41e58bbe 0x34420a41e78d6e)) (q (w 0xc42112c179043f 0x4a4349423188a6 0xb6016829c84b3 0x21f2157c47b1b21) (w 0x2f5446b85f5001e 0x16a445d82af11e2 0x1a4c246812e801f 0x3e365800f0e3a))) (q (q (w 0x1dc438b8ea11c29 0xadc0268276825f 0x122c23c84d4855f 0x41c09480b685af) (w 0xb6e0d68bc6816f 0x242446b82150181 0x68c04d8495113a 0x26e136835b1d7e)) (q (w 0x21f210ac98d1a75 0x2f1c36589830136 0x23c432582db07b2 0xb6e1368c448137) (w 0x17a04dc09b1175 0x26ac14a8de31afe 0x3942c5898d0f9e 0x261404d813681cb))))) (q (q (q (q (w 0x16c13581e08137 0x2174124871280b7 0x29413e424990ca 0x170c18a8b07158e) (w 0xfc133822b0026 0xfe166832d00de 0xb52052c3970d71 0xf4c189422b840a)) (q (w 0x41c1e780bc84cf 0x13842a38bfa817b 0xb7600588f084fb 0x6e627a81b90c81) (w 0x86e10d8afd0809 0x235a176c10713e5 0xcfa181c6c5048a 0x6d418481b10826))) (q (q (w 0xaf418f86b5018a 0x31634886670686 0x6c614e80d710c1 0x232c37181030055) (w 0x1bac460886104fe 0x1ab445f8a9f0eb6 0xa7c46541038d22 0x155428283171cc6)) (q (w 0x1d6c4d088cf0b06 0x40e34881030362 0x91471641b1913e 0xc2623b8aa6848b) (w 0x11dc33483d10101 0xc5604688bc8627 0xec46b383b30985 0x17344ab431f8842)))) (q (q (q (w 0x12405e43238caa 0x233c19fc2e7066f 0x2cc13f88cb020e 0xd66460800b11ae) (w 0x89c12c81031179 0x235c059889f0e3a 0x2304005827f1196 0x2352081c35909f2)) (q (w 0xd64081889f062a 0x234c19b80148207 0x41c059864f0206 0x9fc00588cb11ae) (w 0x3ac1ae41039182 0x1ddc128431581d2 0x155c1acc1fd0fea 0x5458b435b98fe))) (q (q (w 0x12340d88a4a86bb 0x24c6e188810942 0x174213835b11a6 0x235c13f88cb0206) (w 0x19e4122800b0e3a 0x22f443088c1113e 0x91616d8b508363 0xd6e02e826d13a9)) (q (w 0x40c430889f0aae 0xd0615b834086eb 0x1c521bac3751181 0x63c18d810d01ca) (w 0x17407a88c1117a 0x124467889f0832 0xdb45038543084e 0x20ac21583cf0c9e)))))) (q (q (q (q (q (w 0x235408188611186 0x232c1ba88d30362 0xdd4469410384fe 0xc32081c1030606) (w 0xbbc1b241b1856e 0x9ac0ab829884ff 0x293a135c23300ba 0x52c5254303879e)) (q (w 0x1f414d4365821e 0x1d7c6698c590632 0x201c40987610eee 0xe434b407d8502) (w 0x195432b82a68633 0x199c765840286eb 0x89e113869b0c6e 0x8ba1bcc10f1719))) (q (q (w 0x41c202416782ce 0x164c088422f879e 0x53e0cb814e8223 0x1c720cbc25f0155) (w 0x9643338669051e 0xe261998102851f 0x1dba178c2f10585 0xb640d5403d807a)) (q (w 0x6ae35a86b90b96 0x236432c803d05fd 0x2c47882d905de 0x16ac0f2403d91b6) (w 0x236c005809a83cb 0x2d4204dc8ef0d7e 0x1ce525858300e6 0x236a1ccc0bb0799)))) (q (q (q (w 0xe6e36282dd85ba 0x9121cec0b305b9 0x15440c788a11daa 0x26c1cd88ed0b1e) (w 0xe74474886311b6 0x405b88e4848b 0x236c005871d10c6 0xe6e04d84f911de)) (q (w 0x292c2e284a70205 0xe7600588f10912 0x23b476a82db03f9 0x7f64508555031e) (w 0x1adc16dc42b16d9 0xc4a1d1cbc30bbe 0xe741d183ab8856 0x23bc33284f9031e))) (q (q (w 0xd74024805d0aaa 0x236a04dc8db0136 0xe8e472839d8002 0xe8a04dc8a10136) (w 0x36520a0c8e90282 0x41c12c83130b52 0x13e404d839d11ca 0x26e47786650282)) (q (w 0x7920a0c3d7073d 0x2920f3c5df03ce 0x6340e180a58032 0x239419b836c873f) (w 0x1b141b643a38d8a 0x218c1ce83a28767 0x4431439d81a2 0x236c1d1c42b11ca))))) (q (q (q (q (w 0x218c362809a8777 0x31741a582308137 0x1dc433f8def18b2 0x385438a87171356) (w 0x2f0c1b7882d019a 0x19c4336866f11b2 0x239446e882f0ca2 0x4bc62e42318002)) (q (w 0x10a097c00111ca 0x333c65680b10642 0x1bbc3e88e15021a 0x162c6f78813101a) (w 0x63c213805d0aaa 0x7240ee8c588087 0x10c18840b184b6 0x22604483b88087))) (q (q (w 0x10a0eec2ef03e9 0x2374417812f0162 0x119444181dd11b2 0x4472844f08a6) (w 0x8c404481410206 0x26c1ce836d11b6 0x9c4474886300ba 0x3262021c6c50776)) (q (w 0x204c35c877705b2 0x19644e1867f092a 0x9ac6ec4089831e 0x5143e487770dde) (w 0x1ae4441849511ea 0x22407982ef03ba 0x63c213869d105e 0x22646d800111ca)))) (q (q (q (w 0x8c404484610085 0xdb446d81410206 0x218c450805d0d8a 0x9c404d88e9073a) (w 0x5dc44140438776 0x7443fa814f0eee 0x4c40b781bf0bfe 0x6645e185cb058a)) (q (w 0x23940d5839f0d6e 0xd0c2c788a10aae 0x23a476a839b007a 0x43278d1b11da) (w 0x742044c04311b6 0x204c1d4877701fa 0x2f0c4ed8adf02de 0xd0c04486510cde))) (q (q (w 0x23941cd858f007a 0x228447685571daa 0x43278d1b11d2 0x23ba01ec04311b6) (w 0x19c433288d919c6 0x23b4474803d03fa 0xf646d88a10086 0x19bc1938b1305f9)) (q (w 0x63c1ac86370cda 0x155c00088e5084e 0xf415b8049017a 0x447288ed0c9e) (w 0x10c46d8ed51142 0x3d46e48d8e807b 0x12457189f3092a 0x10c00088e511da)))))))) (q (q (q (q (q (q (q (w 0x63c21388a100ba 0xc343b982508113 0x109c1d88089056e 0x155c01e82450166) (w 0x236c76a88a111da 0xf646d83a30086 0x13415b8075030d 0xf601e88628087)) (q (w 0x193a03acadb055d 0xf416e408981a2 0x2c613682fc8137 0x2c207ec06d10bd) (w 0x442097c427031e 0x4462aa82650762 0x16432c8c4b05d5 0x299c6ed82ea8263))) (q (q (w 0x1d6c4c8874d101a 0xc0128023053a 0xbaa001c041000a 0x2a7c32c82810cb6) (w 0xcbc533400580b2 0xad43a1800906aa 0x376c00282988013 0xbfc182817f0082)) (q (w 0x2a7c0058298800b 0x5fc02082ff0eb6 0x5061a58261060a 0x2644406800b0009) (w 0xc004888b052a 0xad414d874d0e86 0xd2c17f82110282 0x104130830502fe)))) (q (q (q (w 0xb1c32b80e68007 0x1bdc434888b19e6 0x163403086f50de2 0x81c10480230702) (w 0xe3a004c0410e9a 0x2a14229846110d2 0xa5401282850506 0x203c3ad8ddb053a)) (q (w 0xbfc10882390012 0x1041308dd90696 0x31d44dc80048013 0x9840048003153e) (w 0x443a40038696 0x262ab8898800b 0x40a011c55710f1 0x34417340258376))) (q (q (w 0x33d2073c0b300c3 0x2c48b41418b2e 0x2c003417792f2 0x6ae24482de8333) (w 0x6ee30382350bf9 0xd8427685ad030d 0x27c41778d0e837f 0x1afc01c86930b7e)) (q (w 0x2240c482fc83a3 0x178c0e941fd883e 0x21e402182e518da 0x7f4348840d0822) (w 0xa2417783730d72 0xe442f82611ca2 0x6fc0e8844f14ba 0x219c35f8bd30206))))) (q (q (q (q (w 0xba4073404390ba 0x20a0dfc21910f2 0xa8c15281bf0092 0xa0414b89910ee2) (w 0x38e433809b01c6 0x1b141b6804913a5 0x12543e2824f10f2 0x21f463c81450eea)) (q (w 0x51623281890016 0x19fc432807d0135 0x21a435c86510ce2 0x1b1416c8465103e) (w 0x1f6005887d10be 0x1d7c4d583490135 0x125426387c90f7e 0x21a4138887500fa))) (q (q (w 0x624005887d103e 0x2c442f407d88ca 0x2c643384650312 0x2c443c807d0289) (w 0xcf4293407d90ce 0x1efc0c084c90b96 0xe1c07281030fb6 0x16418d80ef0722)) (q (w 0x125410d809b03d2 0x274c25684ab13e6 0x150c02484e1079e 0x193c1b6887510be) (w 0x207c43486c504e2 0x2c6005887d0cf2 0x12544e9804900e9 0x155c6b384c90b96)))) (q (q (q (w 0x1e143b8873b0762 0x11943ba87c50ee6 0x219c0c4826d060a 0x1dd43e28eb080eb) (w 0x3be0c4830508ca 0x21c403a841f05f9 0x219c0c4826d01de 0xa7203ac85f08ca)) (q (w 0x119404d8e031722 0x40a077c8710842 0x7dc43c41458b6e 0x2c43e80ef00ea) (w 0x163c56e407590ce 0x3be2aa826d0762 0x1f2058c41f0161 0x3bc43c80b10856))) (q (q (w 0x11940c4812b10be 0x2c662a810280fb 0xf9a077c43305e5 0x6fe22b86c11d16) (w 0x78a0e8c16d13e1 0xccc42f887101c6 0x27d442e855f0126 0x21941cb869d01ba)) (q (w 0x21c2071c66505de 0x7a611081e3863a 0x13842a485df0a02 0x7f633281970156) (w 0x12456a82db10e1 0x26dc4d081fd002a 0x217454f875d0eb6 0x26c16f82d310be)))))) (q (q (q (q (q (w 0x19941778865145a 0x38e07188750b76 0x7f63ad89a104f9 0x219443a8863153e) (w 0x72c0e8420785de 0x97c10380dd03a3 0x9640f3818110e2 0x19942dd80e3034e)) (q (w 0x187206ec39705ee 0x20c4f840e38abe 0x157c30a82a50bbe 0x9e407183bf0092) (w 0x5c30a40e3872e 0xe5c13c80e304be 0x38e0b381d0802f 0x18244f8818d0d69))) (q (q (w 0x47c16f85b90b52 0x47c04480e30cca 0x38e1ee87f68113 0x47e43e800b10cd) (w 0x20240e840898112 0x214c5d941678632 0xdc41b2899a83cf 0x2e4044816705ce)) (q (w 0x94c433800b10fa 0x21d40f3802e82cf 0x5e408b86b502ce 0x21f4044887901a2) (w 0x219c00580b90e3a 0x21c2017c863040a 0x2c38e802f016e 0x27c2044c0b910ce)))) (q (q (q (w 0xde419285110612 0x41c12c864f0112 0x21f401788710252 0x2e4433800b0e3a) (w 0x5e42b08116805f 0x1c7443e82e70092 0x34443380b90016 0x9542d881d08113)) (q (w 0x21f405c82cf0ed6 0xbc08188670016 0x1d744db8ae0816f 0x28ea0b3c863136a) (w 0xfb20e8c62d07ba 0x26dc0b381d1063a 0x21c470189b50eba 0x113c0a5812910ba))) (q (q (w 0x2194140808910ea 0x3443278543016e 0x292044c0b910c6 0x16c42e289f1031a) (w 0x40c06880890d26 0x2c43e871d005e 0x2a5a017c0b910ce 0x9946a940898b26)) (q (w 0x10844f98870816f 0x1ad424a84c3083e 0x1e143e28d670b96 0x1cc3b98775089e) (w 0x9b416c82a505fe 0x2c38e887d10be 0x1ce01783b110ce 0x21740ea815f10c9))))) (q (q (q (q (w 0x254c3fa87770422 0x12403986130b96 0x217c136802f0a9a 0x1c7443e886310f2) (w 0xaa2039c8670016 0x13bc35c81d30822 0xb5405680dd0c7a 0xf9c42e80431c06)) (q (w 0x113c43185df0bc6 0x34dc20f80ab10e2 0x157c13885b30126 0x1c7443e80730fc2) (w 0x177c0f440438016 0x2c43e80dd0c26 0xb5424681e2815b 0x1a4c4d08501015a))) (q (q (w 0x2a7c2c1875b0d2a 0x1c74039886510d6 0x217c2a484e10016 0x4b2056c04310ea) (w 0x75442e887103fa 0x376005871d10fa 0x1a4c2dc84ab13e1 0x1ae42ef80dd0442)) (q (w 0x1cc05682ef1ca2 0x21d4005871d10fa 0x10e43388630086 0x9a039c6bf023d) (w 0x28a443281030b26 0x21f4434885d03aa 0x2b6136800b0e3a 0x1ad434984951439)))) (q (q (q (w 0x254c5a885cb0b06 0x1dcc3ba87850f8a 0x155c136818905d2 0x42443a40dd8762) (w 0xbc2ab80dd015a 0x1c7443e804310be 0xf9a056c0730016 0x1a5434982d3018a)) (q (w 0x3612062c71d10fa 0xb4c0ba810317da 0x42633c8255097a 0x21d40818553004d) (w 0x4241f385ad0b62 0x75443280c50b06 0x1c7443e886910ba 0x217c13680730016))) (q (q (w 0x10c42f80ad01ba 0x1cc005871d10fa 0x2b64338863005e 0x21f4056806310f1) (w 0x1cc02188670016 0x1ce15c81028087 0x40a056c2230205 0x94c15840c583e6)) (q (w 0x42623d806681bb 0x40a08fc2cd0205 0xb3c081414b837a 0x59e2e0810282bf) (w 0x40a0bac98b0205 0x171408141bd845a 0x1c6038810283a3 0x40a0e9c2d30205))))))) (q (q (q (q (q (q (w 0x16bc081406f80de 0x78e2d8810283ab 0x40a0f3c1f90205 0x1a408141e983e2) (w 0x7c65b5810280d3 0x40a0f9cb670205 0x81463f41f9842e 0x81e58a810283fb)) (q (w 0x40a104c43d0205 0x35dc08140ff81fe 0x85e24b81028423 0x40a0fdc1fb0205) (w 0x44c08142198726 0x4fe09f81028227 0x40a04fc09f0205 0x1ac4081421b8c42))) (q (q (w 0x15e02b81028443 0x40a105c2050415 0x7c08142238476 0x35606a8102803f) (w 0x40a006c00d0205 0x484081422d96d2 0x15610280548243 0x40a0fac1f50205)) (q (w 0x304081423185f2 0x22e04581028183 0x40a01fc03f0205 0x2ca408141cf839e) (w 0x7960f28102846b 0x40a11dce790205 0x81403b41818302 0x816102822680ef)))) (q (q (q (w 0x40a0eec1dd0205 0x19c0e74017802e 0x16002891680cf 0x4c081c1710fb9) (w 0xfdc11040138036 0x33fc6fa401b87a2 0x78c13a41cf94c6 0x21ec03a885c844f)) (q (w 0x16002895e848b 0x21ea009c01d0025 0x3f4003401d805e 0x18dc112424f8bea) (w 0x6940cd42538092 0x89431b81168337 0xeca0d2c6c50092 0x1acc20d425f81a2))) (q (q (w 0x9f443881af0302 0x268443585830092 0x4a135ca9f0eb6 0x94c359839f02e6) (w 0x21ac2c181e50302 0xe5c0d380d104d6 0xa9417b82ef01e6 0xf4127825f034a)) (q (w 0x5ce36285f5000e 0x6bc017859d10f5 0x17d4003886b02e6 0x69417780f3007a) (w 0x12017c24f04be 0x344503802f017a 0xbe362825f0092 0x2f643d800112c9))))) (q (q (q (q (w 0xbea0b9c0d71bf1 0x12ac00941818316 0x65c17185a90b72 0x17d400386c5002a) (w 0x6ac00940158cca 0xcd20cbc69d1c2e 0xa9407d848916c6 0x106418980810542)) (q (w 0x24c33283cf0856 0x1b141ae80490d3a 0x6bc6e1808e81f7 0x23e00088e5000a) (w 0x20e04182a516e5 0x202c1c4821d0455 0x2ac1dc85df0106 0x157c64781a10b66))) (q (q (w 0x109c02e8049011e 0x407d8015115e 0x1c36282ab0086 0x56332802f0bea) (w 0x10c0c780010249 0x20c03680428107 0x17d4003802f007a 0x55400081be8107)) (q (w 0x642047c66505a2 0x2ae00a80f30d8a 0x2ac0cb85b90025 0x3cc04780830d8a) (w 0xeac2fa8007002a 0x3cc04780830126 0x1c362869d002a 0x10ac0fa40158bea)))) (q (q (q (w 0x19c403e885d0107 0xf203ec87505de 0x167431586af052a 0x21ec43a807d008e) (w 0x1c0f7885f0a9e 0xec00a802f0bea 0x1b6402f40478d8a 0x2124496846100fb)) (q (w 0x37c41058283150a 0x26343e789ab052a 0x32443b780db019e 0x23e0c7806d0db6) (w 0x32c41984db074d 0x63c047842700ba 0x20a047c06d007a 0xc0a041c2ef0ce2))) (q (q (w 0x7dc04780830336 0xa245b186b9008e 0x1b1433882ef0076 0x5401785f5000e) (w 0x2f64149403b87b6 0x1964213805d1386 0x63c140842b1442 0x1b1407e803b01e6)) (q (w 0xf401785f5000e 0xd740248d57002a 0xc0f040478d8a 0x264437587710007) (w 0x23e13082950eb6 0x15a43fb83990565 0x118422982bf09ce 0x29044c7829b0576)))))) (q (q (q (q (q (w 0x20340eb8c590696 0x1d544c887610ee2 0x2a7c32c828100b2 0x207c434887b0127) (w 0xbc01e80fd008e 0x17d4003801507b6 0x1b141ae803b01e6 0x5144fb80048077)) (q (w 0x12ac11e40478b06 0x1ddc00982ff0cde 0x1440985b50b4e 0x11c4fb868304c2) (w 0xbc22e80630d8a 0x217c00a803b017a 0x160c2fa80070002 0x61c2558e92808f))) (q (q (w 0x12b454540ab8026 0xe2404383b9068e 0x35400b8b630156 0xf41f080050abe) (w 0x217c0318049005e 0xec05e80470002 0x1b142fa8007002a 0x1ddc3a08002802f)) (q (w 0x9840478a851026 0x153c00b803d0007 0x1174000885f00c6 0xbc00a803b017a) (w 0x1fc200bc5f5000e 0x3340fd86fd0296 0x3cc07f84271066 0x224442089250126)))) (q (q (q (w 0x18c2a784a70196 0x22bc438818f00ba 0xec05e801711ca 0x17d4003802f002a) (w 0x9fc38a8ae6807b 0xf4002831b01ca 0x24c0798671023e 0x153c25380cb1122)) (q (w 0x22bc0c7842700ba 0x21c44728841124a 0xec05e8063002e 0xbc2fa8007002a) (w 0x560128222800b 0x5e1af8e8906e9 0x32d40ab825b0535 0x1ddc3778dd91932))) (q (q (w 0x24f442c80171026 0x66443e402f8016 0x6b201dc0050bea 0xf609e800504e6) (w 0x11e09e810706d9 0x22740c180d7139d 0x27cc51c80f502b2 0x1384024805d079e)) (q (w 0x25e408380470a92 0x2c0d6803d1176 0xec00285f5000e 0x36f400b403b8136) (w 0x172200bc98d1356 0x4340178157019e 0x26c02e818f1066 0x47c7468012805f))))) (q (q (q (q (w 0x109c017403d83e2 0x21f43b787151932 0x5a017c00b130a 0x26c4c2893d10b2) (w 0x22ec005887d005e 0x1c002800b001e 0x22ea00bc03b0bea 0x17d4003800b000a)) (q (w 0xc541338408805f 0xf416b814b064e 0x7c40fd811f1d1a 0x1c0d6800b0512) (w 0x5c0bb80150bea 0x2ec08d4047800a 0x15a42b382b30fee 0x20345478131131e))) (q (q (w 0x1d544c8871f0ec2 0x196462e82e1056a 0x32d402380f30502 0xb64119802f0db6) (w 0x24f442c8c99060a 0xec095887d031e 0x3c4c2809b00b2 0x142fa80070016)) (q (w 0x40c066884a805f 0x11c0a582a5053a 0x5dc0d6801503f6 0x263454f80f3002e) (w 0x1404d802f0ede 0xcea00ac5f5000e 0x5414a8ddb0c56 0x21f449e88591b7a)))) (q (q (q (w 0x3c4c2809b0076 0x142fa80070016 0xbc3b789ab131a 0x26c6ba803a801f) (w 0x2c007889d10fa 0x3e00285f5000e 0x24ec39489910539 0x3c45d401582b6)) (q (w 0x17d400280070016 0x33414e88f0800b 0x5e0128072801f 0xbe44e800b110d) (w 0x1444c808d1135 0x154c1ad403b90fe 0x9b40048af2808f 0x226412887710e76))) (q (q (w 0x2174443887f000a 0x2cc083833e8013 0x4448802f0012 0x112031c85d110e) (w 0x1ce4c680458f9e 0x1b8c4428739027e 0x226443f826d0346 0x18c44a803b000a)) (q (w 0x41c32785430136 0x224401780090166 0x2642e88870002 0xa9a017c25d0329) (w 0x7ac1018d9d124e 0x18e11a82668077 0x64a055c10f04b1 0x18dc00d40bb85c2))))))))) (q (q (q (q (q (q (q (q (w 0x2f62ab8b508037 0x1da065c1891921 0xb9c0b3887d0a86 0x23c405c82590c9e) (w 0x1de01c80051306 0x9b44788ebf10f9 0x35648f80051306 0x2f613285970179)) (q (w 0x3960e681e91701 0x2c207dc9ab0075 0xe60e98039091a 0x260c227812f02b1) (w 0x2c60008967000a 0x36f46ce815100bd 0x37643b7898d1356 0x2b944c1405f84da))) (q (q (w 0x3c117410d800a 0x2614058805f021a 0x2449e88590072 0x259c002898311e2) (w 0x19ac06040398002 0x3c48482890212 0x3e0e988f1153e 0x26443b882510171)) (q (w 0x25e40258211001e 0x259c47880090072 0x3e00289830002 0x9c05c806b1211) (w 0x12c2c98047091a 0x259c004893d0aa6 0x144c1826d0002 0x247c06a887d001e)))) (q (q (q (w 0x41c03b403991e2 0x1742ab84a7031e 0x44b380051306 0xdfc179404b90fa) (w 0x1d34406820d0d06 0x1d6c4c886570caa 0x1de2cb82950282 0x2a740bd82390175)) (q (w 0x1d3c4c38d85196a 0x19f440987770ebe 0x165c02f80770c56 0xe44bc804b130a) (w 0x44c1826d001e 0x35448f887d000a 0x3e478893d10b2 0x22ea01cc1590011))) (q (q (w 0x78c009400f801e 0x19613380648097 0xee3aa88070075 0x1de5ed81ff0d29) (w 0x2c63fe816d0396 0x482033c21b00cd 0x13c14a40bb81d2 0x2f605e891a809f)) (q (w 0x30613081fd1235 0x34b205ec0bd1239 0x35602783050c56 0x1ce2084c00510f1) (w 0x35c472410d842a 0x19bc05240d981b2 0x84a052c1c3031a 0xe4117411b85ea))))) (q (q (q (q (w 0x8a2090c0cd01ae 0x2aba092c66d057a 0x11e4004412b82de 0x4fe23d8008827b) (w 0x246a0a2c1d50469 0x4c418041558aae 0x1d541408def0696 0x2a7c4c8880d0ee2)) (q (w 0x55e0bc800e8263 0x2457280d90539 0x259409b86650226 0x258c07e808d008e) (w 0x2c00780050136 0x7ca06cc87112be 0x314178411385de 0x239404688ae818b))) (q (q (w 0x257c002896312ca 0x1fac3af804482b7 0x257c54185510fea 0x2394002896301b2) (w 0x7b403580f2808b 0x454013c009004e 0x1142a8887100da 0x24940ad86bf11ca)) (q (w 0x164c02a800b001e 0x3644af800512c6 0x21c4371806c808b 0x144b1800b001e) (w 0x258c128887080ab 0x1cec02a406b800a 0x156457806b0ee2 0x1ae33882ef022d)))) (q (q (q (w 0x5e431b85610d71 0x285c02480d1044a 0x184005800f00aa 0x2c02a8a17008a) (w 0x1561488066808b 0x49201fc14b007d 0x44c00740678166 0x85c02540d98016)) (q (w 0x122411d404b8462 0x45c06c8012822f 0x1afc00740d982be 0x24d2092c00b022f) (w 0x1c6c6b9414b800a 0x1b406b89b50eba 0x3c055800b001e 0x2402181e30016))) (q (q (w 0x12e06c804b01e6 0x74424481250d25 0x41a025c04b0026 0x1afc10380811ae6) (w 0x1d6c38d870504aa 0x3c0368a9f0eba 0xe7a040c1670016 0xf4404040d9820e)) (q (w 0x206021804b08ee 0x204079815f04a9 0x2c007804b08ee 0x20435f8e168103) (w 0x12e025800b001e 0x20600080450cca 0x49631d83f90a35 0x1120adc18d001d)))))) (q (q (q (q (q (w 0x5c20afc001053e 0x13b40a28cb9051a 0x240088c9d022a 0x4bc0ac816f0386) (w 0x2604005800f00da 0x1141fb844f000a 0x2cc2008c15f0002 0x113c008812f020e)) (q (w 0x2c007806d02be 0x144c08001008a 0x41c09b833e8023 0xec457a412f801e) (w 0x1742ab8251084e 0x4418b812f026f 0x4022800f00da 0x4600289810016))) (q (q (w 0x1b8a097c0cd0591 0x25dc2a98317021a 0x2604007806d0022 0x112086c00b000a) (w 0x43409780011662 0x444bb8047020e 0x402280051302 0x46005800f00da)) (q (w 0x11e00083370089 0xa7c0e1816f0025 0x4022804700ce 0x3262023c00b001e) (w 0x560b9876f002a 0x326465a825b0532 0x1b40b9876f1bb2 0x37d2033c00b001e)))) (q (q (q (w 0x63c036875d0e36 0xa74086c00b001e 0x1b2023c0cd008e 0x63c005800f0e42) (w 0x19c0418008825f 0x3244000804510a2 0x63c005800f00da 0x19e00280f3025e)) (q (w 0x70472881270025 0x5bc31f83d305de 0x102c20380a502b2 0x3c33881070166) (w 0x402280670107 0x19e07980470016 0x2c00080830089 0x222a041c0f3008e))) (q (q (w 0x1c5c0a5833b18e2 0x18ac2cb858d1356 0x13c06a876f0ee2 0x3c03682610db6) (w 0x4a052c18f0016 0x49e0ba8395045a 0xb6464c8bb700a1 0x49c2c181f90586)) (q (w 0x1fc0cf80a30152 0x1bc00f814d076e 0x3fc0c783d104ce 0x35c004811f018a) (w 0x3c07988250ce2 0x102c20f80a50016 0x20c0008045008e 0x114204806701b6))))) (q (q (q (q (w 0x2a12023c0470002 0x44a028c76f1356 0x4c005800f023e 0x402284790916) (w 0x1b6c028804e80ff 0x63c023844f00fe 0x19c06b80090106 0x2c007806d01e6)) (q (w 0x1460028850808f 0x62c520844f053d 0x11e0008045008e 0x76a033c66f01b1) (w 0x62041c38502f2 0x46c043810702f2 0x4022866d0382 0x66005800f0166))) (q (q (w 0x3cc1778289048d 0x56400480d7041e 0x11c00c844f07ea 0x3c0598001008a) (w 0xe2c04140198016 0x2cc03380190026 0x3c0008045020e 0x6600880470016)) (q (w 0xbbc64c8bed01e5 0x64005800f05b2 0x324407f809e8107 0xe3406683150276) (w 0xf3c5ae80130aee 0x3c0368001008a 0x63c00880470016 0x67c053807b033a)))) (q (q (q (w 0x11421580830032 0xca4187407b8002 0x3fc01e83ff00aa 0xa2433881dd023e) (w 0x3542cb8eb2807b 0x3c0368261046e 0x4402383170016 0x3aca04fc019031e)) (q (w 0x1b4424892d00be 0x4400c800b001e 0x29602881308147 0x3cc05180a7811a) (w 0x1ec041809f007a 0x3c0368001008a 0x63c00880470016 0x25d203dc019033a))) (q (q (w 0x2124496800500be 0x3c09b806c80bf 0x6402383170016 0x12ac226409f8022) (w 0x11e417283670246 0xcb419383d10cde 0x3c000804500f6 0x67400880470016)) (q (w 0xf3c530407b8032 0x3c336836b074a 0x4022832d0016 0x1ee03d8011008e) (w 0x2c007805f00d9 0x3ca02fc0110032 0x8dc041803d014a 0x11403d805f011a))))))) (q (q (q (q (q (q (w 0x2c007806d0002 0x63c0088047062e 0x3ca01ec019033a 0x8dc02881310116) (w 0x2c007806d011a 0x63c0088047062e 0xf403c8019033a 0x47c0f382c080f3)) (q (w 0x222c4d5833a80f7 0x13c3b780db0c56 0x63c03686db1922 0x5940d483270ac6) (w 0xf40b58019033a 0x1440a5800b001e 0x11403c805f013e 0x20e00880470002))) (q (q (w 0x29044c784610615 0x1ec079818b151e 0x27c2b1814b0106 0x6a403c805f064e) (w 0xf40b4816b02ca 0x3c0008045033a 0x4400c80470016 0x13e404f830a807b)) (q (w 0x2904230898f151e 0x1e600c80110316 0x2c00780a700d9 0x1ee00c818f0022) (w 0xd9c1ff81230401 0x19bc1d282e500ca 0x1e42b1832707a2 0x17c196809f0296)))) (q (q (q (w 0x62c520844f00f6 0x2c0078001008a 0xc3a02fc011008e 0x3fc03f801f0176) (w 0x11402f80f3023e 0xf400880470002 0x52c028807c803f 0x16842c685971356)) (q (w 0x1dbc06d80cf0506 0x1b6c648804f01aa 0x2c007806d04c2 0xf600c818f0022) (w 0x14412d810d05c1 0x9446ec8cb50296 0x35c0b980150ede 0x6401e801f0012))) (q (q (w 0x2c007806d0022 0x2406b80ca8023 0x3c03680110102 0x402285990016) (w 0x1b41308a55019a 0x2c00780110102 0x3afc0134015831e 0x25d40838a5d0a86)) (q (w 0x1b404082610296 0x2ac2c1810f000a 0x40228665002a 0x66005800f0022) (w 0x2c007870500d9 0x2a7c07b8008803f 0x11400f875b1aa2 0x3c00a810f0002))))) (q (q (q (q (w 0x6600c80110016 0xde42d680670025 0x54055810f0032 0x2c00780110cca) (w 0x10c000c001008a 0x4e4c680fa8023 0x6044328671063d 0x1efc3f58c9505b2)) (q (w 0x207c13680130ede 0x3c002887910d2 0x4443d845d0042 0x56000885f0002) (w 0x6c200cc00110bd 0x200c049875b097e 0xa04434881f052a 0x19fc1d8802304da))) (q (q (w 0x54008887b0cb2 0x3cc000800510f2 0x3cc1408cf30032 0x15401f81028033) (w 0xaac08f80ff0492 0x1d412280050032 0x114000801110f6 0x18ac4f14015802a)) (q (w 0x354001808f0982 0x1443c82690b2e 0x1407e80230002 0x3c00a801110f6) (w 0x1aa001c0010042 0x4010800f0166 0x1a40a340158006 0x5840728087029e)))) (q (q (q (w 0xb9414583f90382 0x5c1048b93004a 0x19c0ac803300ca 0xd4200cc0b3020e) (w 0x148c290834d01c6 0x7642eb81df0c0a 0x1fac6698c59060a 0x1d843b787390f02)) (q (w 0x64022803b0026 0xc011826d00b2 0x2414086590282 0x207c00a80f3012a) (w 0x4443d800510f2 0x8400780fd10d2 0x3c00180e70002 0x244a001c0010042))) (q (q (w 0x408c4011808a 0x662a980b6802b 0x3e200fc5530111 0x161c19140218002) (w 0x9618c82048047 0x3a013c665001d 0x19b400740338ce2 0xfe337800e807b)) (q (w 0x3a021c2ef001d 0x1ae400740458d6e 0x13e35a800e808f 0x22007c6bd001d) (w 0x122c0044051891e 0x17e038800880ab 0x22032c0e90011 0x50c0044067891a)))))) (q (q (q (q (q (w 0x1ae075800880d3 0x22036c1390011 0x74c004406f80de 0x14c3258c288013) (w 0x6c342864080e3 0x6f405681b7036a 0x1ac03280970f96 0x1a6200dc0670ffa)) (q (w 0x6c038893703fe 0x236c03387fd0c96 0x4fc02880768037 0x236c00d80530ffa) (w 0x1460ab821e8037 0x13e02780dd008d 0x55c0218033008d 0x71443340479d6a))) (q (q (w 0x10941a7405391b6 0xc5c19c815500ba 0x3ad454c85830682 0x1d743c388a5000a) (w 0xa9c3bd8867078a 0x1c6ce820303d6 0x24740298991101a 0x2d448b88db0062)) (q (w 0x24741e280611216 0x2d448b88db0062 0xed4188405390ce 0x24401186050392) (w 0x9bc01740238a9a 0x1a9c56b81630046 0x1ce43f584670d4a 0x21459b89e90e2a)))) (q (q (q (w 0x174402c803b0026 0x10945ad80df0ca6 0x108459b8866805f 0xee48e88db08ba) (w 0x34420d802f02ad 0x20dc38a810b01ea 0x14c02480071216 0x17446d80df123a)) (q (w 0xec4338425114a 0x1c48588370026 0x23ca009c8db123a 0x1cf4010402f808e) (w 0xc4009403b855a 0x28e2009c0b5122e 0x1a6434d86370c96 0x1c2c185930012))) (q (q (w 0x11e009801100ce 0x443fe82270d29 0x9ec0138bc70026 0x7fa029c8a5000e) (w 0x35d412c81070626 0x245c029803b0012 0x22940138bc7000e 0x264009801110ce)) (q (w 0x14e009801111b6 0x54030c185039d 0x2f2200ac44f00ce 0x280c6bd80cd062e) (w 0x86447982810856 0x1c1d88427002a 0x219c02e88db0a86 0x1c645280130022))))) (q (q (q (q (w 0x141424a85f90d49 0x1bac4d081db04c6 0x1d6c18b838513d2 0x194401084030eaa) (w 0x96414780b10c6e 0x1c408381290172 0x150c02c8053000e 0x236c0188917114a)) (q (w 0x86009801110ce 0x19c08380b90049 0x1408a81110076 0xee6ba8008804b) (w 0x3444083864b0ffa 0x7fc0e8847707a2 0x229443380250042 0x236c0098011000e))) (q (q (w 0x363a010c031122e 0x1f3c3e085851d52 0x73c38a871708c6 0x35c0c28d7315d6) (w 0x166213805d0aa6 0x3444184822104cd 0x1bc02f803717b6 0x4c00887fd0c96)) (q (w 0x181c27d8046806f 0x1cec3c387ed06a6 0x6c12b82630e7e 0x5401d8059006e) (w 0x20dc02e8025084e 0x14c00980111216 0x236c01889170aa6 0x229443380070762)))) (q (q (q (w 0x4c00880210142 0x4c2158010802b 0x247401a88da8037 0x23ca010c007002a) (w 0x1b44da87cb1d3a 0x44066806500d6 0x2f0459888db0026 0x6c0098011027a)) (q (w 0x102a012c31706de 0x6c00980111c36 0x1a4598403191b6 0x4c0088031004a) (w 0x1a0a012c3170036 0x16540128991101a 0xddc00a891d000e 0x24741b18006804b))) (q (q (w 0x54c08e4031802a 0xa5c09981351116 0x1d7c3968db7005a 0x204c018402d81ae) (w 0x9406b89bd005a 0xd5c46d890b106e 0x5448e80070b2a 0x96433837b06ee)) (q (w 0x26444068a9900a1 0x165446d8461052e 0x1c0668015123a 0x2a6475a864e805b) (w 0x1322018c59502a2 0x3c198849502fa 0x6ec021826f0b96 0xebc53f8add0bfa)))))))) (q (q (q (q (q (q (w 0x3e2a6859508c2 0x236c00d8b6f0061 0x1c0668015123a 0xcc02180448063) (w 0x33e401ac5cb0ba2 0xeb400a891d0b2a 0xa04479862b000e 0x174467c403791b6)) (q (w 0x24742ca80371d6a 0x18ac00383ad002a 0x33e43248034806f 0x236c315828111e6) (w 0x153400a891d0b2a 0xd600383ad114a 0x31c016806b0019 0x247400385950d06))) (q (q (w 0x4c0088097002a 0xd401089170092 0xd446d89bb0062 0x219a006c0cd0062) (w 0x3344528007050e 0x1a006c00d11b6 0x185c008402d875a 0x1a0a006c00d0026)) (q (w 0x16540068383101e 0xb40128015123a 0x1964017400d800e 0x1c2ca8a990d02) (w 0x341bf8015123a 0x219c0908296804b 0x1d7c46d80130022 0x153401b80251026)))) (q (q (q (w 0x219a012c007114a 0x23cc0148033001e 0xa5454f829d0506 0x20443e2890b106e) (w 0x1d7c407878514fe 0x153446d86831026 0x1c2ca800d06fe 0x940168015123a)) (q (w 0x1546bd400d914a 0x3e00980110036 0x1c46d81151149 0x219a012c00f10ce) (w 0x1194452800700c2 0x4ac014c015123a 0x3c0128057024a 0x245c00d8bc1064e))) (q (q (w 0x4404b80cd0042 0x454433400f8026 0x236c28d8057114a 0x960038021122e) (w 0x2fc00982ed0021 0x12406680ed0052 0x4404b8025065a 0x245c00784ed0026)) (q (w 0x3bc10740258042 0x23cc4da87550b02 0x6e404e803d038e 0x242c1fc8e2705ca) (w 0x3446d8015123a 0x3c2b18097019a 0x9403580650f96 0x245c2a580130022))))) (q (q (q (q (w 0xe46bd80070042 0x4c00880250036 0x2f406082ca801f 0x1c0028017114a) (w 0x1e2200bc867002a 0x109c02e83531b46 0xc5c2a583b1114a 0x219c3e5800f002e)) (q (w 0x1c012806500d6 0x334010891711b6 0x2f22007c0130022 0x236c433842700ba) (w 0x33400383b1114a 0x13bc06488a50a9a 0x1c46d8021122e 0x3c009801107a2))) (q (q (w 0xc5c1268ae2802f 0x44007801b002e 0x1f2a00bc0490026 0x5c014806500d6) (w 0x5e06680130022 0x2f7c0b1824b0045 0x8e32985d1186e 0xfc0ad8eb5009d)) (q (w 0x1e144068d9d0046 0x1d6c4c889e90dd6 0x20dc433829d0eaa 0x247446d80051216) (w 0xdac066800d002a 0x1c00b800f0862 0xcb47134005914a 0x441e7840711be)))) (q (q (q (w 0x8448b801b0026 0x10fc571400d800a 0x4419380490e22 0x8448b801b0026) (w 0x824031400f800a 0x150c1d888a50202 0x2f040b783910a2a 0x101c682844f07a2)) (q (w 0x44003800f0816 0x6c00a891d0026 0x3e0028021122e 0x1f9c0248105100d) (w 0x194449b803d089e 0x1c002800f001a 0x247400d80130022 0x113c49b4005802a))) (q (q (w 0x4419580970b46 0x1446d801b0026 0x2292006c015123a 0x245c688844f0cf6) (w 0xf44798281001a 0x18dc32886730ae6 0x6c0098011000e 0xd8400a891d11b6)) (q (w 0x24742c78b4c801b 0x1a0a007c007002a 0x1c078800f0b1e 0x245c18b8015123a) (w 0x3c2278242801f 0xd8400d80130022 0xcac04b8a02801f 0x5e00280130022)))))) (q (w 0x280c06181b30f95 0x5c2b7827713c2 0xadc0ae80130022 0x389c3204023800a) (w 0x3c196802307ea 0x4c008815d001a 0x6c317000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,4362510361),(1,15368462389),(2,843840),(3,917568),(4,139100904849436),(5,1040449),(6,15772196928),(8,1736788),(9,696384),(10,2072640),(11,129757741809728),(12,13577312605488040747049),(13,1777728),(14,8322285592),(15,13577312600538829135913),(16,827456),(19,16980598910),(21,1139541012483276844),(31,16846119038),(37,9335178518306226610220),(38,15369789542),(45,1333122668668723217),(57,15385093521413041987629),(70,563012082606710825),(75,117109062541376),(77,52),(87,4362403865),(100,1017933926402269235),(120,7047258176),(132,917528),(139,17249050750),(150,169330495365149),(158,121510733455388),(159,139103053766684),(164,37782916828106975730901012),(263,563000534916046868),(333,1783450743219552262),(372,11806425167262682259485),(403,1053968221517553861),(436,125907236061286),(446,2804112281281264459785),(455,262470491963644302907209203716),(464,120409074065540),(706,1603343596932366437),(904,990912329042010260),(925,3449129),(962,3481969),(994,3514721),(999,3416421),(1000,3449189),(1093,14647012061241271173124),(1193,13577312605487772475433),(1222,3416373),(1223,208915598770235),(1224,3449141),(1243,3514709),(1260,1126024166355148978),(1322,292763116058705940),(1356,208915733127276),(1386,12544240887016878153757),(1432,118761551593620),(1448,13577312604388730871856),(1490,1441187619047579689),(1692,3837215527698396610568),(1713,13135468948547038912565),(1726,118761551593565),(1735,12987016787982040104992),(1749,10920981453922506186790),(1777,13135468946347814060085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2313457 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x23cc10780d710cd 0x110c09e89d90742 0xcb400a891d089e 0xc9c002804d11b6) (w 0x3e00680130022 0xfc47983a113b1 0x26444068a99131e 0x5c0668583052e)) (q (w 0xf44064800f0e22 0x44026832d064e 0x247446d801b0026 0x360068005002a) (w 0x360068021122d 0x6c0098b310021 0x52446d400f801a 0x5448e858f019a))) (q (q (w 0xda448b80f1000e 0x4c008800f012e 0x346be800d000a 0x1600980110036) (w 0x1e4c887d11ac5 0x21d2006c0010135 0x3e48b88e90002 0x26c000808d0211)) (q (w 0x72000c00f000a 0x4e0028001001a 0x4c45280af10bd 0x217c000887a8027) (w 0x3600680048003 0x4fc01540018002 0x5600486950d2e 0x160c00387ed16a1)))) (q (q (q (w 0x9c08b80090d2a 0x3c2a980130136 0x45c00a400984da 0x140008009004e) (w 0x1d744db8ad48013 0x3c04d8009025a 0x12c43140098026 0x8fc24c829a802b)) (q (w 0x16c4a983451b1e 0xc1c141888b071e 0xa542c28dab0b22 0x1c3c287c51bc6) (w 0x1044c687cf0e76 0x1dcc3ba80d301c2 0x295469c876f0ee2 0x6242a9826d05d2))) (q (q (w 0x140138014802f 0x600080090022 0xdf40f080730e71 0x8340bf83af0482) (w 0x2e94182801f0032 0x1c3b887ed0e96 0x42413085530b26 0x3c00980050002)) (q (w 0x5c08440018136 0x4009800f0136 0x217c000c00d000a 0x600088a5015e) (w 0xc000800b0009 0x50136 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h18 h30 h36 h58 h64 h91 h92 h100 h107 h122 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1072 u69 69),Z2161,Z2882⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),Z2368,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z559,Z4059,Z559,Z559⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z2565 u18 18) u58 58),Z3388⟩,⟨⟨Z769,Z4163,Z769,Z769⟩,(R u37 Z1915 37),Z2748,Z3653⟩⟩,⟨⟨⟨Z35,(R Z3896 u76 76),Z35,Z35⟩,Z1120,(R u36 Z2234 36),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z3981 u84 84) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u92 (R u91 Z1370 91) 92),(R u107 Z2409 107),Z3230⟩,⟨⟨Z631,Z4082,Z631,Z631⟩,(R u36 Z1728 36),Z2607,Z3445⟩,⟨(R (R Z810 u76 76) u96 96),(R u101 (R u71 Z1988 71) 101),Z2773,Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u101 Z2307 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z418 65),(R Z4002 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1494,Z2450,Z3292⟩,⟨⟨Z695,Z4114,Z695,Z695⟩,(R u36 Z1829 36),(R Z2646 u123 123),Z3515⟩,⟨(R (R Z912 u84 84) u90 90),Z2057,Z2797,Z3760⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3941 u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1193,Z2343,(R u57 Z3123 57)⟩,⟨⟨Z457,(R Z4023 u90 90),Z457,Z457⟩,Z1562,(R u57 Z2490 57),Z3326⟩,⟨⟨(R u7 Z723 7),Z4135,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 Z1892 101),(R (R Z2696 u84 84) u100 100),Z3589⟩,⟨(R (R Z996 u18 18) u28 28),Z2126,Z2837,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1098 u18 18) u30 30),(R Z2168 u122 122),Z2886⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,(R u121 (R u91 Z1274 91) 121),Z2372,Z3188⟩,⟨⟨(R Z569 u28 28),Z4064,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u37 (R u1 Z1672 1) 37),Z2570,Z3415⟩,⟨Z774,(R u101 Z1934 101),Z2757,Z3660⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3900 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1126,(R u107 Z2250 107),(R u57 Z2924 57)⟩,⟨⟨(R u71 Z369 71),(R Z3986 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R u91 Z1393 91) u123 123),Z2418,(R Z3234 u64 64)⟩,⟨⟨(R Z651 u69 69),Z4089,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1756,Z2616,Z3454⟩,⟨(R u65 Z840 65),Z2011,Z2781,Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u101 Z2316 101),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u65 Z431 65),Z4007,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1498,(R Z2459 u64 64),Z3298⟩,⟨⟨Z701,Z4120,Z701,Z701⟩,(R u36 Z1839 36),Z2651,Z3528⟩,⟨Z924,(R u57 Z2070 57),Z2804,Z3764⟩⟩,⟨⟨⟨Z287,(R Z3946 u76 76),Z287,Z287⟩,Z1197,Z2348,(R u121 Z3137 121)⟩,⟨⟨Z473,(R Z4028 u90 90),Z473,Z473⟩,(R Z1579 u27 27),Z2511,Z3333⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u101 Z1899 101),(R u37 Z2710 37),Z3611⟩,⟨Z1032,(R Z2140 u58 58),Z2850,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1107,(R u107 Z2203 107),Z2897⟩,⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1280 121),Z2377,Z3204⟩,⟨⟨Z599,(R Z4069 u96 96),Z599,Z599⟩,(R u101 (R u65 Z1698 65) 101),Z2579,Z3428⟩,⟨Z778,(R u101 Z1939 101),Z2765,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3904 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),Z2276,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z389 1),(R Z3992 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1471 u30 30),Z2435,Z3251⟩,⟨⟨(R Z675 u30 30),Z4093,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1760 u100 100),Z2626,Z3500⟩,⟨(R u65 Z849 65),(R u36 Z2028 36),Z2788,Z3749⟩⟩,⟨⟨⟨Z152,Z3931,Z152,Z152⟩,(R u71 Z1174 71),Z2330,Z3105⟩,⟨⟨Z444,Z4012,Z444,Z444⟩,Z1536,Z2464,(R u124 Z3307 124)⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,(R u36 Z1843 36),(R u36 Z2659 36),Z3545⟩,⟨(R u91 Z961 91),(R u121 Z2096 121),Z2811,Z3778⟩⟩,⟨⟨⟨Z293,(R Z3951 u76 76),Z293,Z293⟩,Z1202,Z2356,(R u121 Z3144 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4033 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1594,(R u121 Z2525 121),Z3372⟩,⟨⟨(R u71 Z746 71),Z4152,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u37 Z1906 37),(R u101 Z2732 101),Z3616⟩,⟨Z1050,Z2145,Z2857,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1113,(R (R u107 Z2220 107) u123 123),Z2909⟩,⟨⟨(R u7 Z343 7),Z3976,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1312 u18 18) u28 28) u58 58),Z2386,(R Z3209 u122 122)⟩,⟨⟨(R Z620 u5 5),(R Z4074 u96 96),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u36 Z1723 36),(R Z2591 u122 122),Z3436⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z2769,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3910 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1143 7),(R u37 Z2291 37),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z404 1),(R Z3997 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,Z1482,Z2440,(R Z3260 u123 123)⟩,⟨⟨Z685,Z4099,Z685,Z685⟩,(R Z1791 u43 43),(R Z2641 u123 123),Z3509⟩,⟨Z859,Z2035,Z2793,Z3756⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3937,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1186,Z2339,(R u57 Z3112 57)⟩,⟨⟨Z453,(R Z4018 u90 90),Z453,Z453⟩,Z1553,Z2485,Z3321⟩,⟨⟨(R u7 Z716 7),Z4130,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R Z1888 u5 5) 37),Z2674,Z3566⟩,⟨(R (R Z991 u18 18) u28 28),(R u121 Z2109 121),Z2824,Z3784⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3956 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1224,Z2362,Z3158⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4054,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R Z1603 u96 96),Z2541,Z3382⟩,⟨⟨Z761,Z4157,Z761,Z761⟩,(R u37 Z1911 37),(R u101 Z2740 101),Z3620⟩,⟨Z1058,Z2152,Z2863,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1075 u69 69),(R Z2164 u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z3962 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1244 57),Z2369,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z561,Z4060,Z561,Z561⟩,(R (R Z1631 u28 28) u64 64),(R (R Z2566 u18 18) u58 58),Z3390⟩,⟨⟨Z770,Z4164,Z770,Z770⟩,Z1931,Z2753,Z3654⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3897,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1123,Z2236,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z365 71),(R Z3983 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u91 Z1372 91) 92),Z2411,Z3231⟩,⟨⟨Z632,Z4084,Z632,Z632⟩,Z1729,Z2613,Z3446⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z2776,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u101 Z2310 101),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),Z4003,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1495,(R Z2456 u64 64),Z3293⟩,⟨⟨Z697,Z4115,Z697,Z697⟩,(R u36 Z1831 36),Z2647,Z3519⟩,⟨(R (R Z914 u84 84) u90 90),(R Z2059 u100 100),Z2798,Z3761⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z3942 u76 76) u90 90),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1194,Z2344,(R u57 Z3124 57)⟩,⟨⟨Z459,(R Z4024 u90 90),Z459,Z459⟩,Z1563,(R u57 Z2493 57),Z3327⟩,⟨⟨(R u7 Z725 7),Z4136,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 Z1895 101),Z2700,Z3596⟩,⟨Z1023,Z2130,Z2841,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1101 u18 18) u30 30),(R Z2169 u122 122),Z2887⟩,⟨⟨(R u7 Z335 7),Z3967,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u91 Z1276 91) 121),Z2373,Z3193⟩,⟨⟨(R Z570 u28 28),(R Z4065 u96 96),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u37 (R u1 Z1677 1) 37),Z2573,Z3424⟩,⟨Z775,(R u101 Z1936 101),Z2758,Z3661⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3901,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1127,(R u124 (R u107 Z2252 107) 124),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z370 71),(R Z3988 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1447,(R u107 Z2420 107),(R Z3235 u64 64)⟩,⟨⟨Z652,Z4090,Z652,Z652⟩,Z1757,Z2618,Z3456⟩,⟨(R u65 Z843 65),(R u36 Z2022 36),Z2783,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),(R u101 Z2317 101),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨Z436,Z4008,Z436,Z436⟩,Z1499,(R Z2460 u64 64),(R u124 Z3301 124)⟩,⟨⟨Z702,Z4121,Z702,Z702⟩,(R u36 Z1840 36),(R u36 Z2653 36),Z3530⟩,⟨(R Z943 u27 27),(R u57 Z2074 57),Z2806,Z3769⟩⟩,⟨⟨⟨Z288,(R Z3947 u76 76),Z288,Z288⟩,Z1199,Z2349,(R u121 Z3138 121)⟩,⟨⟨Z484,(R Z4029 u90 90),Z484,Z484⟩,(R u91 Z1590 91),(R u121 Z2516 121),Z3335⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u101 Z1901 101),(R u37 Z2716 37),Z3613⟩,⟨(R Z1044 u5 5),(R Z2141 u58 58),Z2853,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1108,(R u107 Z2207 107),Z2906⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1309 u18 18) u28 28) u30 30),Z2379,(R Z3205 u122 122)⟩,⟨⟨Z602,(R Z4070 u96 96),Z602,Z602⟩,(R u101 (R u65 Z1703 65) 101),Z2583,Z3432⟩,⟨Z780,(R u101 Z1940 101),Z2766,Z3668⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1137 7),(R u37 Z2278 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z395 1),(R Z3993 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,(R Z1472 u30 30),Z2436,Z3257⟩,⟨⟨(R Z677 u30 30),Z4094,(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1761 u100 100),Z2630,Z3501⟩,⟨(R u65 Z851 65),(R u36 Z2029 36),Z2790,Z3752⟩⟩,⟨⟨⟨Z155,Z3932,Z155,Z155⟩,(R u71 Z1175 71),Z2332,(R u57 Z3106 57)⟩,⟨⟨Z446,Z4013,Z446,Z446⟩,Z1546,Z2482,(R Z3314 u96 96)⟩,⟨⟨(R u7 Z707 7),Z4125,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u36 Z1844 36),Z2660,Z3550⟩,⟨(R Z966 u84 84),(R u121 Z2100 121),Z2813,Z3780⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3953 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1205,Z2358,(R u121 Z3149 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4050 u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1595,(R u121 Z2529 121),Z3373⟩,⟨⟨(R u71 Z751 71),Z4153,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 Z1907 37),(R u101 Z2734 101),Z3617⟩,⟨Z1051,Z2147,Z2858,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1114,(R (R u107 Z2221 107) u123 123),Z2910⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1313 u18 18) u30 30) u58 58),Z2392,(R Z3210 u122 122)⟩,⟨⟨(R Z621 u5 5),(R Z4075 u96 96),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u36 Z1724 36),(R Z2592 u122 122),Z3437⟩,⟨(R (R Z805 u76 76) u96 96),(R u37 (R u7 Z1971 7) 37),Z2770,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3914,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1145 7),(R u37 Z2294 37),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z405 1),(R Z3998 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1487,Z2442,(R Z3262 u123 123)⟩,⟨⟨Z690,Z4100,Z690,Z690⟩,(R Z1814 u100 100),(R Z2642 u123 123),Z3510⟩,⟨Z897,Z2051,Z2794,Z3757⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3938,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1187,Z2340,(R u57 Z3116 57)⟩,⟨⟨Z454,(R (R Z4019 u90 90) u96 96),Z454,Z454⟩,Z1555,Z2486,Z3322⟩,⟨⟨(R u7 Z719 7),Z4131,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 Z1889 101),(R u124 Z2675 124),Z3568⟩,⟨(R (R Z992 u18 18) u28 28),Z2117,Z2829,Z3786⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3958 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1229 u84 84) u96 96),Z2365,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4055,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,Z1614,Z2547,Z3384⟩,⟨⟨Z764,Z4158,Z764,Z764⟩,(R u37 Z1912 37),(R u101 Z2742 101),Z3645⟩,⟨Z1060,Z2154,Z2875,Z3853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,(R Z2166 u122 122),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z332 71),Z3964,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1245 57),Z2370,Z3186⟩,⟨⟨Z564,Z4061,Z564,Z564⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2567 u18 18) u58 58),Z3395⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,(R u101 Z1932 101),Z2754,Z3656⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3898,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1124,(R u36 Z2238 36),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z3984 u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u92 (R u91 Z1373 91) 92),(R u107 Z2414 107),(R Z3232 u64 64)⟩,⟨⟨Z635,Z4085,Z635,Z635⟩,Z1732,Z2614,Z3449⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1999 71) 101),Z2777,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3925,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u101 Z2311 101),(R (R (R Z3024 u27 27) u43 43) u60 60)⟩,⟨⟨(R u65 Z422 65),Z4004,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1496,Z2457,(R u124 Z3295 124)⟩,⟨⟨Z699,Z4118,Z699,Z699⟩,(R u36 Z1833 36),Z2648,Z3521⟩,⟨(R (R Z916 u84 84) u90 90),(R Z2060 u100 100),Z2799,Z3762⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3944 u76 76),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1195,Z2345,(R u121 Z3132 121)⟩,⟨⟨Z460,(R Z4025 u90 90),Z460,Z460⟩,Z1568,(R u57 Z2497 57),Z3328⟩,⟨⟨(R u71 Z733 71),Z4138,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u101 Z1896 101),(R u37 Z2703 37),Z3609⟩,⟨Z1025,Z2135,Z2843,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1102 u18 18) u30 30),(R u107 Z2197 107),Z2888⟩,⟨⟨(R u7 Z336 7),Z3969,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 (R u91 Z1277 91) 121),Z2374,Z3194⟩,⟨⟨(R Z571 u28 28),(R Z4066 u96 96),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),Z2574,Z3425⟩,⟨Z776,(R u101 Z1937 101),Z2762,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3902,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1128,(R u124 (R u107 Z2255 107) 124),(R u57 Z2926 57)⟩,⟨⟨Z386,(R Z3989 u84 84),Z386,Z386⟩,(R Z1469 u30 30),(R u107 Z2427 107),(R Z3236 u64 64)⟩,⟨⟨Z659,Z4091,Z659,Z659⟩,Z1758,Z2619,Z3458⟩,⟨(R u65 Z845 65),(R u36 Z2023 36),Z2784,Z3745⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2325,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z440,Z4010,Z440,Z440⟩,Z1534,(R Z2461 u64 64),(R u124 Z3302 124)⟩,⟨⟨Z703,Z4122,Z703,Z703⟩,(R u36 Z1841 36),Z2654,Z3531⟩,⟨(R u91 Z954 91),(R Z2086 u43 43),Z2807,Z3775⟩⟩,⟨⟨⟨Z289,(R Z3949 u76 76),Z289,Z289⟩,Z1200,Z2351,(R u121 Z3142 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4030 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u91 Z1591 91),(R u121 Z2519 121),Z3337⟩,⟨⟨(R u71 Z742 71),Z4149,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R Z1904 u69 69) 101),Z2722,Z3614⟩,⟨(R Z1046 u5 5),(R Z2142 u58 58),Z2855,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1109,(R (R u107 Z2217 107) u123 123),Z2907⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58),Z2382,(R Z3206 u122 122)⟩,⟨⟨Z609,(R Z4072 u96 96),Z609,Z609⟩,(R u101 (R u65 Z1704 65) 101),(R Z2588 u122 122),Z3433⟩,⟨Z782,Z1957,Z2767,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1139 7),(R u37 Z2281 37),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z398 1),(R Z3994 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1475,Z2437,(R Z3258 u123 123)⟩,⟨⟨(R Z678 u30 30),Z4095,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1762 u100 100),Z2636,Z3505⟩,⟨(R u65 Z854 65),(R u36 Z2030 36),Z2791,Z3753⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3935,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1177,Z2335,(R u57 Z3110 57)⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R (R Z1547 u90 90) u96 96),Z2483,Z3318⟩,⟨⟨(R u7 Z710 7),Z4128,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 Z1874 37),(R u36 Z2663 36),Z3563⟩,⟨Z976,(R u121 (R u107 Z2102 107) 121),Z2815,Z3782⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3954 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1206,Z2359,(R u121 Z3150 121)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,(R u91 Z1597 91),(R u121 Z2532 121),Z3375⟩,⟨⟨Z758,Z4154,Z758,Z758⟩,(R u37 Z1908 37),(R u101 Z2736 101),Z3618⟩,⟨Z1054,Z2148,Z2859,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1115,(R (R u107 Z2222 107) u123 123),Z2911⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,(R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58),(R Z2404 u43 43),Z3211⟩,⟨⟨(R Z625 u5 5),(R Z4077 u96 96),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u36 Z1726 36),(R Z2593 u122 122),Z3439⟩,⟨(R (R Z807 u76 76) u96 96),(R u37 (R u7 Z1973 7) 37),Z2771,Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3918,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1146 7),Z2299,(R u121 Z2943 121)⟩,⟨⟨Z410,(R Z3999 u90 90),Z410,Z410⟩,Z1489,Z2444,(R Z3263 u123 123)⟩,⟨⟨Z693,Z4101,Z693,Z693⟩,(R u36 Z1823 36),(R Z2644 u123 123),Z3512⟩,⟨Z909,Z2052,Z2795,Z3758⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z3939 u76 76),(R u36 Z161 36),(R u36 Z161 36)⟩,Z1189,Z2341,(R u57 Z3117 57)⟩,⟨⟨Z455,(R Z4020 u90 90),Z455,Z455⟩,Z1556,Z2487,Z3324⟩,⟨⟨(R u7 Z720 7),Z4133,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 Z1890 101),(R u124 Z2678 124),Z3569⟩,⟨(R (R Z994 u18 18) u28 28),Z2119,Z2833,Z3801⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z3959 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1233 u84 84) u96 96),Z2366,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4056,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R (R Z1627 u28 28) u30 30),(R Z2562 u58 58),Z3385⟩,⟨⟨Z765,Z4160,Z765,Z765⟩,(R u37 Z1913 37),(R u101 Z2745 101),Z3651⟩,⟨Z1067,Z2156,(R Z2880 u64 64),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1097 u18 18) u30 30),(R Z2167 u122 122),(R Z2885 u64 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3965 u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),Z2371,Z3187⟩,⟨⟨(R Z567 u28 28),Z4063,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u37 (R u1 Z1666 1) 37),Z2568,Z3408⟩,⟨Z772,(R u101 Z1933 101),Z2755,Z3658⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3899 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1125,(R u36 Z2241 36),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z368 71),(R Z3985 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u92 (R u91 Z1375 91) 92),(R u107 Z2415 107),(R Z3233 u64 64)⟩,⟨⟨(R Z647 u69 69),Z4086,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1755,Z2615,Z3452⟩,⟨(R u1 Z830 1),(R u101 (R u71 Z2000 71) 101),Z2780,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u101 Z2313 101),(R u124 Z3095 124)⟩,⟨⟨(R u65 Z424 65),Z4006,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1497,(R Z2458 u64 64),(R u124 Z3296 124)⟩,⟨⟨Z700,Z4119,Z700,Z700⟩,(R u36 Z1836 36),(R u36 Z2650 36),Z3524⟩,⟨Z917,Z2064,Z2802,Z3763⟩⟩,⟨⟨⟨Z285,(R (R Z3945 u76 76) u96 96),Z285,Z285⟩,Z1196,Z2346,(R u121 Z3136 121)⟩,⟨⟨Z465,(R Z4027 u90 90),Z465,Z465⟩,Z1569,(R u57 Z2499 57),Z3331⟩,⟨⟨(R u71 Z736 71),Z4139,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u101 Z1898 101),(R u37 Z2706 37),Z3610⟩,⟨Z1028,(R Z2138 u58 58),Z2847,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1103,(R u107 Z2201 107),Z2891⟩,⟨⟨(R u7 Z337 7),Z3970,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u121 Z1279 121),Z2375,Z3198⟩,⟨⟨(R Z572 u28 28),(R Z4068 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),Z2577,Z3427⟩,⟨Z777,(R u101 Z1938 101),Z2764,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3903 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1129,(R u124 Z2261 124),(R u57 Z2927 57)⟩,⟨⟨Z387,(R Z3990 u84 84),Z387,Z387⟩,(R Z1470 u30 30),Z2432,Z3246⟩,⟨⟨Z663,Z4092,Z663,Z663⟩,(R Z1759 u100 100),Z2623,Z3469⟩,⟨(R u65 Z847 65),Z2025,Z2786,Z3746⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R u71 Z1172 71),Z2329,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z443,Z4011,Z443,Z443⟩,Z1535,Z2463,Z3304⟩,⟨⟨Z704,Z4123,Z704,Z704⟩,(R u36 Z1842 36),(R u36 Z2657 36),Z3534⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2093 107) 121),Z2808,Z3776⟩⟩,⟨⟨⟨Z290,(R Z3950 u76 76),Z290,Z290⟩,Z1201,Z2353,(R u121 Z3143 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4032 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u91 Z1592 91),(R u121 Z2523 121),Z3339⟩,⟨⟨(R u71 Z745 71),Z4151,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1905,(R u101 Z2729 101),Z3615⟩,⟨(R Z1049 u5 5),(R Z2143 u58 58),Z2856,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1112,(R (R u107 Z2219 107) u123 123),Z2908⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2385,(R Z3207 u122 122)⟩,⟨⟨Z615,(R Z4073 u96 96),Z615,Z615⟩,Z1712,(R Z2589 u122 122),Z3434⟩,⟨Z788,Z1958,Z2768,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3909 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1141 7),(R u37 Z2285 37),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z402 1),(R Z3995 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1478,Z2439,(R Z3259 u123 123)⟩,⟨⟨Z682,Z4096,Z682,Z682⟩,Z1765,Z2639,Z3508⟩,⟨(R u65 Z856 65),Z2031,Z2792,Z3754⟩⟩,⟨⟨⟨Z158,Z3936,Z158,Z158⟩,Z1182,Z2336,(R u57 Z3111 57)⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R (R Z1549 u90 90) u96 96),Z2484,Z3319⟩,⟨⟨(R u7 Z713 7),Z4129,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 Z1875 37),(R u36 Z2666 36),Z3564⟩,⟨Z989,(R u121 (R u107 Z2106 107) 121),Z2817,Z3783⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3955 u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1212,Z2361,Z3155⟩,⟨⟨Z494,Z4052,Z494,Z494⟩,(R u91 Z1598 91),Z2537,Z3380⟩,⟨⟨Z759,Z4156,Z759,Z759⟩,(R u37 Z1910 37),(R u101 Z2738 101),Z3619⟩,⟨Z1056,Z2150,Z2860,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3895 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1119,Z2223,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z362 71),(R Z3980 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u92 (R u91 Z1369 91) 92),(R Z2408 u43 43),Z3229⟩,⟨⟨Z628,(R Z4078 u96 96),Z628,Z628⟩,(R u36 Z1727 36),Z2594,Z3443⟩,⟨(R (R Z809 u76 76) u96 96),(R u37 (R u7 Z1974 7) 37),Z2772,Z3701⟩⟩,⟨⟨⟨Z87,Z3920,Z87,Z87⟩,(R u7 Z1148 7),(R u101 Z2304 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1493,Z2448,(R u124 Z3291 124)⟩,⟨⟨Z694,Z4102,Z694,Z694⟩,(R u36 Z1825 36),(R Z2645 u123 123),Z3514⟩,⟨(R (R Z911 u84 84) u90 90),Z2053,Z2796,Z3759⟩⟩,⟨⟨⟨Z261,(R (R Z3940 u76 76) u84 84),Z261,Z261⟩,Z1191,Z2342,(R u57 Z3118 57)⟩,⟨⟨Z456,(R Z4021 u90 90),Z456,Z456⟩,Z1557,Z2488,Z3325⟩,⟨⟨(R u7 Z722 7),Z4134,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 Z1891 101),(R u124 Z2684 124),Z3570⟩,⟨(R Z995 u28 28),Z2122,Z2834,Z3803⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3960 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2367,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z2563 u18 18) u58 58),Z3386⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,(R u37 Z1914 37),(R u101 Z2746 101),Z3652⟩,⟨(R Z1070 u69 69),Z2158,(R Z2881 u64 64),Z3855⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
