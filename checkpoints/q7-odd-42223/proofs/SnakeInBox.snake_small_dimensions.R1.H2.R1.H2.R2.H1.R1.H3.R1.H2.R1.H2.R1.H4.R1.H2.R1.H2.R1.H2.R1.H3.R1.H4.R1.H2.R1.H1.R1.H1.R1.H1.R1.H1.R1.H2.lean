import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2423742 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3959873587) (lf 1153045214564942032) (lf 14362402902)) (node (lf 29139004497941) (lf 35738221977629) (lf 13429720636300764741676) (lf 12214829110)) (node (lf 106113677893777) (lf 680003) (lf 2023543) (lf 106113677893777)) (node (lf 32438613270563) (lf 9003002017000365523092) (lf 3522857) (lf 32438613270563))) (node (node (lf 10000375941) (lf 1387141674136010772) (lf 13134568226422340206660) (lf 1695768)) (node (lf 819742003734659206) (lf 106115557138589) (lf 132507192090799) (lf 14227767368)) (node (lf 29139809902597) (lf 963883583311200390) (lf 8389615723) (lf 29139809902597)) (node (lf 130303739076749) (lf 5704851481) (lf 3408193) (lf 130303739076749))) (node (node (lf 95118293082253) (lf 105015642742935) (lf 9076843046387410583718) (lf 11274879016)) (node (lf 981871590655615122) (lf 106115691405471) (lf 9445818464107210014928) (lf 117661971955796)) (node (lf 125906229502117) (lf 14832738501) (lf 14093884496544902398014) (lf 125906229502117)) (node (lf 12819226791) (lf 68725718605853) (lf 3178861) (lf 12819226791))) (node (node (lf 14026940557) (lf 105015911211163) (lf 131957033566376) (lf 117659824472116)) (node (lf 10671579287) (lf 9371806279240076607646) (lf 2007251) (lf 10671579287)) (node (lf 127005875364007) (lf 132506252353681) (lf 3227907) (lf 127005875364007)) (node (lf 106114751766697) (lf 1008927826794610844) (lf 3383707) (lf 106114751766697)))) (node (node (node (lf 1597573) (lf 12148170899) (lf 1153045214564843680) (lf 17046757502)) (node (lf 99516339626131) (lf 68723839311901) (lf 132507057823949) (lf 116561118134336)) (node (lf 864779649745649808) (lf 1728707) (lf 974903) (lf 864779649745649808)) (node (lf 102816082665643) (lf 1108007568553951430) (lf 3391797) (lf 102816082665643))) (node (node (lf 13221666949) (lf 134702591025301) (lf 13134568226422339960868) (lf 15301640216)) (node (lf 2214797335) (lf 851282596235411612) (lf 140203773485287) (lf 15435874376)) (node (lf 99517145063587) (lf 1794253) (lf 17114816747) (lf 99517145063587)) (node (lf 8707709976289488486540) (lf 598041) (lf 3195211) (lf 8707709976289488486540))) (node (node (lf 112711552966797) (lf 9076653868811560468630) (lf 7047274597) (lf 126455112319016)) (node (lf 121506572230805) (lf 140200686117047) (lf 9445818464106941382832) (lf 126458199326806)) (node (lf 1368103) (lf 14832738445) (lf 140203773386943) (lf 1368103)) (node (lf 35737416622125) (lf 68725718556701) (lf 3359091) (lf 35737416622125))) (node (node (lf 11879587985) (lf 9224227824150620029082) (lf 16040960235) (lf 105565330604086)) (node (lf 14966579351) (lf 1441187618913386528) (lf 2023635) (lf 14966579351)) (node (lf 26940786663461) (lf 14698586323) (lf 3449251) (lf 26940786663461)) (node (lf 132504104607917) (lf 140202833862875) (lf 196615) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 12550824099) (lf 15504023779) (lf 12080021528)) (node (lf 117108525670533) (lf 68723570745373) (lf 1080994218402152620) (lf 1597512)) (node (lf 11476967587) (lf 55531042054213) (lf 17114783959) (lf 11476967587)) (node (lf 129205167022243) (lf 1108007568553853078) (lf 3359031) (lf 129205167022243))) (node (node (lf 319495) (lf 9002857884217955877012) (lf 9003074083391570215076) (lf 17046683672)) (node (lf 32437539397651) (lf 69823350956087) (lf 9372026984762097385646) (lf 14228774996)) (node (lf 125906229436579) (lf 1925339) (lf 16846119099) (lf 125906229436579)) (node (lf 7449468971) (lf 14967087323) (lf 3277149) (lf 7449468971))) (node (node (lf 1433745) (lf 106115288703145) (lf 7047258185) (lf 100067101294636)) (node (lf 8117414155484147122316) (lf 105015911309471) (lf 974899) (lf 126459138850916)) (node (lf 100616656707747) (lf 909391) (lf 9445881521099197104318) (lf 100616656707747)) (node (lf 35737416572945) (lf 123709890977949) (lf 3219847) (lf 35737416572945))) (node (node (lf 1812127763) (lf 1548349) (lf 16846282987) (lf 12214460470)) (node (lf 35736342749209) (lf 141300197744825) (lf 2056371) (lf 35736342749209)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 3211535) (lf 6789194545579406164104)) (node (lf 132503030800529) (lf 140202833862815) (lf 12080701492) (lf 132503030800529)))) (node (node (node (lf 2483200005) (lf 1387141674136125476) (lf 15504007331) (lf 548888)) (node (lf 954862087049461892) (lf 103916399665325) (lf 69826438324327) (lf 1966275)) (node (lf 1351717) (lf 125908377182341) (lf 16577650871) (lf 1351717)) (node (lf 1053944579064422562) (lf 712777) (lf 3391803) (lf 1053944579064422562))) (node (node (lf 1630343) (lf 11437512784544503578646) (lf 128108608413863) (lf 98967321215016)) (node (lf 102814874558611) (lf 69823216705591) (lf 132507191877809) (lf 1966159)) (node (lf 99517145063557) (lf 14027432133) (lf 14020088513050138345532) (lf 99517145063557)) (node (lf 12819243183) (lf 14967070875) (lf 3424613) (lf 12819243183))) (node (node (lf 2214731785) (lf 94905178124558541550665770) (lf 132506789404901) (lf 100067638165556)) (node (lf 6375596055) (lf 140200551833775) (lf 13651140118577370775602) (lf 139653412798566)) (node (lf 127005875314855) (lf 1958095) (lf 141304358904001) (lf 127005875314855)) (node (lf 132503030849709) (lf 1008927827197329612) (lf 3441021) (lf 132503030849709))) (node (node (lf 10403111059) (lf 33539064504349) (lf 1941613) (lf 123157516910646)) (node (lf 87046200935750735069642768) (lf 9445602264933595480224) (lf 9224480056518695862450) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 1098999269653364932) (lf 3178785) (lf 8560118009301034123400)) (node (lf 3691421747) (lf 141302345490653) (lf 589831) (lf 3691421747))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 1013431976714698912) (lf 15436144742)) (node (lf 29138736029701) (lf 68723839311925) (lf 132507057873125) (lf 139650191573046)) (node (lf 123705863938193) (lf 811075) (lf 1040503) (lf 123705863938193)) (node (lf 58827831877675) (lf 1098999269653250196) (lf 3309867) (lf 58827831877675))) (node (node (lf 11074117765) (lf 103916265447603) (lf 13134568226422340206628) (lf 14227767320)) (node (lf 963857191810515078) (lf 106115557073053) (lf 140203907735783) (lf 14362001480)) (node (lf 55528894308389) (lf 1035941177349128326) (lf 8389615707) (lf 55528894308389)) (node (lf 6936768500368374268044) (lf 696345) (lf 3522881) (lf 6936768500368374268044))) (node (node (lf 112710479126669) (lf 9076653869361651925158) (lf 9076870068535266164902) (lf 116559507521576)) (node (lf 981886983952621714) (lf 140200686117051) (lf 9445818464107210014896) (lf 126458065109076)) (node (lf 125906229436549) (lf 15906480325) (lf 141304358985967) (lf 125906229436549)) (node (lf 16040583343) (lf 68725987057749) (lf 3211631) (lf 16040583343))) (node (node (lf 10805715081) (lf 138001528610971) (lf 1925227) (lf 125356405981236)) (node (lf 12819095707) (lf 1581121) (lf 2007219) (lf 12819095707)) (node (lf 6715398561535624495238) (lf 1008921229322190992) (lf 3252619) (lf 6715398561535624495238)) (node (lf 97318390276241) (lf 1826911) (lf 3408255) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 1153045214430625952) (lf 10469212184)) (node (lf 117108525670547) (lf 33538661785629) (lf 132507057823917) (lf 117660629778496)) (node (lf 2617548835) (lf 1859779) (lf 8523800631) (lf 2617548835)) (node (lf 102815948431523) (lf 999917328870719638) (lf 3424565) (lf 102815948431523))) (node (node (lf 13221798021) (lf 103915996881045) (lf 9003074085041039229124) (lf 15435874328)) (node (lf 2214797333) (lf 1564735) (lf 140203773452463) (lf 1966152)) (node (lf 125905424130211) (lf 1925325) (lf 17114816731) (lf 125905424130211)) (node (lf 8707709974640019669132) (lf 1794139) (lf 3244363) (lf 8707709974640019669132))) (node (node (lf 918828891648401540) (lf 106115288719541) (lf 57731273498665) (lf 16107503656)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 9445818463007429755056) (lf 16107880534)) (node (lf 30239321546787) (lf 15906480269) (lf 9445881521099734106334) (lf 30239321546787)) (node (lf 35737416622121) (lf 68725718491165) (lf 3252619) (lf 35737416622121))) (node (node (lf 14027071633) (lf 9224227824150619963546) (lf 15906726115) (lf 12214362166)) (node (lf 14966841503) (lf 106115691421881) (lf 2023603) (lf 14966841503)) (node (lf 10920940892388331929636) (lf 14295916691) (lf 3482023) (lf 10920940892388331929636)) (node (lf 132503030833297) (lf 123710025195679) (lf 1105944) (lf 132503030833297)))) (node (node (node (lf 1597603) (lf 12550824083) (lf 15772459235) (lf 12214255640)) (node (lf 117110136348821) (lf 106115557187765) (lf 1067481769849749676) (lf 14228676692)) (node (lf 11476983971) (lf 55530236715013) (lf 17114783927) (lf 11476983971)) (node (lf 1053937981860438178) (lf 9076798001593970114710) (lf 3408183) (lf 1053937981860438178))) (node (node (lf 1122439) (lf 1499191) (lf 1892455) (lf 100066027552796)) (node (lf 32437673615379) (lf 69823350956079) (lf 9372022478413690945710) (lf 14362992726)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 1144052309766652090) (lf 99517413531813)) (node (lf 4228243495) (lf 14832853203) (lf 3211615) (lf 4228243495))) (node (node (lf 1433759) (lf 101717040857256) (lf 7047258153) (lf 13087637548)) (node (lf 8117414157133615890572) (lf 140200551866551) (lf 1007715) (lf 16107995236)) (node (lf 127004935774371) (lf 1712335) (lf 9445881518900173848766) (lf 127004935774371)) (node (lf 11215908654132681342992) (lf 123709890928845) (lf 3375485) (lf 11215908654132681342992))) (node (node (lf 10134659219) (lf 35738222026805) (lf 16040943787) (lf 13893025846)) (node (lf 35736342732825) (lf 7121298999747529801888) (lf 1859795) (lf 35736342732825)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3244303) (lf 8560118009301034123428)) (node (lf 132504104607889) (lf 140202699579551) (lf 12214255623) (lf 132504104607889)))) (node (node (node (lf 10000343173) (lf 1387141674136125460) (lf 15772442787) (lf 1597464)) (node (lf 1237015) (lf 103916399665309) (lf 13503516619794991923246) (lf 1597564)) (node (lf 29139809902627) (lf 954875284410613892) (lf 966760) (lf 29139809902627)) (node (lf 1417261) (lf 712729) (lf 3440955) (lf 1417261))) (node (node (lf 40134926082057) (lf 11437512784544503480342) (lf 9076870068535266394310) (lf 100066832859176)) (node (lf 120409073885339) (lf 69823216705583) (lf 132507057856721) (lf 1966287)) (node (lf 125906229469349) (lf 14832771277) (lf 2089087) (lf 125906229469349)) (node (lf 11745452199) (lf 9224371956933029675162) (lf 3457381) (lf 11745452199))) (node (node (lf 3288604689) (lf 94905178124558541550665754) (lf 128108608659625) (lf 13087703092)) (node (lf 6375858207) (lf 140200551833759) (lf 2023669) (lf 1966204)) (node (lf 100617059360931) (lf 132506252353741) (lf 141304358772929) (lf 100617059360931)) (node (lf 106114751783081) (lf 1008927827197329564) (lf 3473789) (lf 106114751783081))) (node (node (lf 12013723795) (lf 68723570860085) (lf 68726792478821) (lf 125356540198966)) (node (lf 106113677910173) (lf 9445602264933327044768) (lf 16443547861) (lf 106113677910173)) (node (lf 8560118009301034107016) (lf 990909030104334484) (lf 3375401) (lf 8560118009301034107016)) (node (lf 3959857203) (lf 123710025212065) (lf 1105992) (lf 3959857203))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 1153045214564941984) (lf 1966215)) (node (lf 46732801155093) (lf 35738221912093) (lf 132507057873069) (lf 12482838586)) (node (lf 123708011454621) (lf 1614019) (lf 974951) (lf 123708011454621)) (node (lf 10994736874783114616866) (lf 1761367) (lf 3309873) (lf 10994736874783114616866))) (node (node (lf 13221601413) (lf 103916265447573) (lf 13134550210374361710628) (lf 14362001432)) (node (lf 963870386419851398) (lf 103915996946589) (lf 132507192058031) (lf 15033172040)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 8389615675) (lf 55528894341157)) (node (lf 8707709976289488486564) (lf 794697) (lf 3547567) (lf 8707709976289488486564))) (node (node (lf 112711552868493) (lf 9076653869361651925142) (lf 9076870067985174806694) (lf 117659019165736)) (node (lf 1286173) (lf 106115691372719) (lf 8892402629997261095088) (lf 16107864148)) (node (lf 6641602578041397330052) (lf 13758931085) (lf 141304358985919) (lf 6641602578041397330052)) (node (lf 8781505959783715651750) (lf 68725987057741) (lf 3309935) (lf 8781505959783715651750))) (node (node (lf 11879456905) (lf 7010609527555859234970) (lf 7315742763) (lf 16107601972)) (node (lf 14966579355) (lf 1441187619047702576) (lf 2056439) (lf 14966579355)) (node (lf 8486322024707362447494) (lf 1080978823360118928) (lf 3285391) (lf 8486322024707362447494)) (node (lf 132503030833321) (lf 105784551419033653416149022) (lf 3441023) (lf 132503030833321)))) (node (node (node (lf 1335431) (lf 12282388643) (lf 6913040483) (lf 11274616856)) (node (lf 117110136283283) (lf 68723570810925) (lf 132507057627309) (lf 16107700288)) (node (lf 2886000675) (lf 1613893) (lf 7986798647) (lf 2886000675)) (node (lf 129205167038635) (lf 1108007568553951382) (lf 3473717) (lf 129205167038635))) (node (node (lf 73735) (lf 9002857885867424759972) (lf 9003074085041039229092) (lf 1966104)) (node (lf 2214797321) (lf 35738356244535) (lf 9372026984762366017742) (lf 1015880)) (node (lf 99517413499043) (lf 1794243) (lf 17114816699) (lf 99517413499043)) (node (lf 8707709976289488437388) (lf 6376104027) (lf 3260747) (lf 8707709976289488437388))) (node (node (lf 9961593105864873607174) (lf 101717107974313) (lf 7047274569) (lf 11275305000)) (node (lf 8117414157133615939732) (lf 140200686117023) (lf 1007735) (lf 14362312790)) (node (lf 30239724216359) (lf 8707854109071898083468) (lf 9445881521099734106302) (lf 30239724216359)) (node (lf 35737416605737) (lf 105180088500219139439820828) (lf 3449251) (lf 35737416605737))) (node (node (lf 7674638256168252833928) (lf 9224218816401005428890) (lf 16846266603) (lf 13087719478)) (node (lf 1318945) (lf 106115691421873) (lf 2056419) (lf 1318945)) (node (lf 10920940892388331913224) (lf 14698602707) (lf 3547567) (lf 10920940892388331913224)) (node (lf 106114751733905) (lf 140202833862871) (lf 11275395112) (lf 106114751733905)))) (node (node (node (lf 873787397950718084) (lf 6863008549520194945170) (lf 15369789603) (lf 12482723864)) (node (lf 117110136283269) (lf 106115557187757) (lf 1080994217999302828) (lf 14362894422)) (node (lf 12013854883) (lf 125908377247941) (lf 16577781975) (lf 12013854883)) (node (lf 1053944579064430763) (lf 712789) (lf 3522871) (lf 1053944579064430763))) (node (node (lf 1237127) (lf 11437260579116744491030) (lf 108203214782563847118798918) (lf 10469572636)) (node (lf 10404368998033204142098) (lf 69823350956063) (lf 141303419363565) (lf 15034081376)) (node (lf 95119098552453) (lf 6241755205) (lf 1711436586065690684) (lf 95119098552453)) (node (lf 7449600047) (lf 16846135515) (lf 3318163) (lf 7449600047))) (node (node (lf 927837191354318982) (lf 105565532897448) (lf 57731139051561) (lf 11543314476)) (node (lf 4228128799) (lf 140200551866543) (lf 1007667) (lf 15301836900)) (node (lf 100617059377319) (lf 1695943) (lf 9408965512754617893054) (lf 100617059377319)) (node (lf 97318524526761) (lf 123709890928797) (lf 3391869) (lf 97318524526761))) (node (node (lf 10403094675) (lf 35738222026781) (lf 16846250155) (lf 116560447045686)) (node (lf 35736342732817) (lf 9445602264933595545776) (lf 1859763) (lf 35736342732817)) (node (lf 8560081976655523119240) (lf 121510330785941) (lf 3293455) (lf 8560081976655523119240)) (node (lf 8855301943827497287824) (lf 1843297) (lf 12214919222) (lf 8855301943827497287824)))) (node (node (node (lf 11074084997) (lf 1387137825643986964) (lf 1876069) (lf 589848)) (node (lf 118209782145171) (lf 103916399599773) (lf 132507192090855) (lf 647240)) (node (lf 29140078370853) (lf 1026932878448541828) (lf 2056315) (lf 29140078370853)) (node (lf 59926672416811) (lf 794709) (lf 3350935) (lf 59926672416811))) (node (node (lf 79174032212100) (lf 101717107957911) (lf 9076870068535266394278) (lf 105564391079976)) (node (lf 120409073868947) (lf 106115691405495) (lf 132507057856689) (lf 1695868)) (node (lf 125905424130181) (lf 15906513101) (lf 14093884496544902529118) (lf 125905424130181)) (node (lf 12819226795) (lf 1810525) (lf 3539301) (lf 12819226795))) (node (node (lf 9731940489) (lf 94905178115550791936065562) (lf 132506789404841) (lf 12080185396)) (node (lf 10805829783) (lf 9371810785588751483038) (lf 2056437) (lf 17047617662)) (node (lf 127005338427555) (lf 123709085556881) (lf 141303419248833) (lf 127005338427555)) (node (lf 132503030849705) (lf 1008927827197264028) (lf 3539325) (lf 132503030849705))) (node (node (lf 1220629) (lf 68723570860077) (lf 68726792478765) (lf 126456051843126)) (node (lf 123705863954589) (lf 9445602263833815416992) (lf 16443547829) (lf 123705863954589)) (node (lf 1400875) (lf 1098999269653364884) (lf 3408169) (lf 1400875)) (node (lf 3557187619) (lf 123710025113761) (lf 1695879) (lf 3557187619))))) (node (node (node (node (lf 1335429) (lf 12148170915) (lf 9445746397716005126304) (lf 1106044)) (node (lf 29139004465157) (lf 68723839311917) (lf 130307900350637) (lf 12885491776)) (node (lf 123708011454609) (lf 1630403) (lf 974935) (lf 123708011454609)) (node (lf 96218878664867) (lf 6376054807) (lf 3375413) (lf 96218878664867))) (node (node (lf 11074183301) (lf 134702859493557) (lf 13134568224772871192612) (lf 15033171992)) (node (lf 1677910037) (lf 864795044787617948) (lf 140203907735727) (lf 15301640264)) (node (lf 95119098552483) (lf 1679555) (lf 8523833403) (lf 95119098552483)) (node (lf 8707655931444491223180) (lf 794649) (lf 3162443) (lf 8707655931444491223180))) (node (node (lf 95118293049477) (lf 9076626847213796245654) (lf 1908841) (lf 123156577386536)) (node (lf 86322065875085) (lf 106115691372703) (lf 9445818464107209818288) (lf 125358687682646)) (node (lf 8412526037914533249156) (lf 15906611405) (lf 140204578693311) (lf 8412526037914533249156)) (node (lf 1450033) (lf 68725987057693) (lf 3482023) (lf 1450033))) (node (node (lf 14026940553) (lf 9224227824150620029098) (lf 7449960491) (lf 102266795671606)) (node (lf 12819095703) (lf 1441187619047702560) (lf 2023651) (lf 12819095703)) (node (lf 1384489) (lf 14430150867) (lf 3293443) (lf 1384489)) (node (lf 106114751766673) (lf 123710025195735) (lf 3539327) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 12282388627) (lf 7181475939) (lf 11543085080)) (node (lf 99516339626117) (lf 68723570810909) (lf 130307497500845) (lf 589891)) (node (lf 11208532131) (lf 55530505183301) (lf 17114783975) (lf 11208532131)) (node (lf 129205167055019) (lf 1108003719927611542) (lf 3522869) (lf 129205167055019))) (node (node (lf 188423) (lf 9002839869819446395028) (lf 9003056068993060733092) (lf 1015832)) (node (lf 1269787) (lf 69823350956091) (lf 9372026984762365821102) (lf 17046683720)) (node (lf 125905692565667) (lf 1925315) (lf 16846250171) (lf 125905692565667)) (node (lf 7449485359) (lf 6241869851) (lf 3342667) (lf 7449485359))) (node (node (lf 1302673) (lf 106115288719529) (lf 7047274537) (lf 139649252048936)) (node (lf 8117414157133615939724) (lf 105015911309487) (lf 974947) (lf 16107962464)) (node (lf 56628540153895) (lf 778319) (lf 9445881521099733975230) (lf 56628540153895)) (node (lf 35737416605713) (lf 123709890978005) (lf 3187075) (lf 35737416605713))) (node (node (lf 1543675923) (lf 9224227823600260169882) (lf 15906726059) (lf 12214403126)) (node (lf 35736342749213) (lf 106115691389105) (lf 2056403) (lf 35736342749213)) (node (lf 101716168335497) (lf 14430134419) (lf 3162383) (lf 101716168335497)) (node (lf 132504104607913) (lf 123710025162911) (lf 11543830572) (lf 132504104607913)))) (node (node (node (lf 4630585349) (lf 1482805) (lf 15772475619) (lf 12885426200)) (node (lf 810733704834072708) (lf 106115557187741) (lf 1957999) (lf 1966147)) (node (lf 8338730055520019054755) (lf 117111747289221) (lf 16577781943) (lf 8338730055520019054755)) (node (lf 1053944578930204834) (lf 794711) (lf 3359035) (lf 1053944578930204834))) (node (node (lf 1368199) (lf 11437512784544503578662) (lf 131407277777063) (lf 94569274638376)) (node (lf 102815008792731) (lf 34638576148527) (lf 132507192074417) (lf 15436734566)) (node (lf 125905692598437) (lf 7315628109) (lf 1711436586065559612) (lf 125905692598437)) (node (lf 11879702695) (lf 14832853147) (lf 3391845) (lf 11879702695))) (node (node (lf 1187857) (lf 105565532881064) (lf 7047028777) (lf 117659287601196)) (node (lf 2080595991) (lf 140200551866527) (lf 811059) (lf 16108011622)) (node (lf 127005338443943) (lf 1827023) (lf 141304358904033) (lf 127005338443943)) (node (lf 106114751783085) (lf 121510330736797) (lf 3416479) (lf 106114751783085))) (node (node (lf 12013707411) (lf 68723839311931) (lf 9224444023324234498218) (lf 117659958689846)) (node (lf 35736342700049) (lf 9445602264933595545760) (lf 1728691) (lf 35736342700049)) (node (lf 8560118005452542083208) (lf 134705007206549) (lf 3326235) (lf 8560118005452542083208)) (node (lf 1466419) (lf 123710025212113) (lf 1597575) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 11363464594523139899412) (lf 59930430971941) (lf 647192)) (node (lf 118209782210711) (lf 106115557138605) (lf 140203907735787) (lf 1695816)) (node (lf 55528357437477) (lf 1630279) (lf 8523849851) (lf 55528357437477)) (node (lf 130304007577765) (lf 696393) (lf 3375425) (lf 130304007577765))) (node (node (lf 86321394720901) (lf 105015642841239) (lf 8781695141208057757862) (lf 13087604776)) (node (lf 837756402579759250) (lf 106115691405487) (lf 141303419314353) (lf 17047347326)) (node (lf 99517413499013) (lf 14027432077) (lf 14093884496544902529086) (lf 99517413499013)) (node (lf 16040452267) (lf 68725987057755) (lf 3359079) (lf 16040452267))) (node (node (lf 10805715085) (lf 105015911276699) (lf 132506789388457) (lf 13893009460)) (node (lf 12819112095) (lf 9371810785588483047582) (lf 2007267) (lf 12819112095)) (node (lf 127005875298467) (lf 132505178579089) (lf 3195139) (lf 127005875298467)) (node (lf 132504104607919) (lf 995415378645057692) (lf 3359103) (lf 132504104607919))) (node (node (lf 29139004465171) (lf 68723570860061) (lf 68726792429613) (lf 16107618358)) (node (lf 123708011454623) (lf 565315) (lf 16443416757) (lf 123708011454623)) (node (lf 32438747504683) (lf 1098995421161226388) (lf 3457321) (lf 32438747504683)) (node (lf 3557187603) (lf 123709890896033) (lf 14228185172) (lf 3557187603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5e1cb83a50d45 0x5e2197c32f0029 0x19020bcc45d02b2 0x112422986a902b2) (w 0x40c07e80548dbf 0xa7413081a88dc3 0x16262eb85888dc7 0x14d2372c4490a35)) (q (w 0x15a42c546e78a4a 0x15842e585aa8dd3 0x8e22e5c001064a 0x15b42d146eb8136) (w 0x1bb60fc821a8b47 0x1634377c5c70b75 0x1582379c4230de3 0x15c22b0c0010ac6))) (q (q (w 0x4026855f0ba2 0x158e2f085908abf 0x17842df45918b3e 0xdc61b884f88b7f) (w 0x175237ac361080d 0x1bde2d085d58bae 0x1bdc17346f98a6e 0x6a408881988df7)) (q (w 0x7ec10d41ad835a 0x1bfe37485d88dfb 0x10b2380c1230431 0x50421647038916) (w 0x67417247058916 0x1520cec2590a6a 0x862383c0ff020e 0x862384c28d024a)))) (q (q (q (w 0x24c118470b823a 0x13662e484d88e1b 0x14d22e4c44f0d51 0xd9c1c4470f88f2) (w 0x163e2b6858e8e23 0x282389c39b0d45 0x179203cc0e100f2 0x17842ef45e58b9a)) (q (w 0x15b62b685948bbf 0x28a2cac367071d 0x1c56121824701ce 0xc942b885d10b51) (w 0x158c2bd4571809a 0x1a9c22f86aa8e2f 0x7bc26147198c82 0x16e62e685b88e37))) (q (q (w 0x1a9a38ec4470a35 0x5238fc65d0276 0x16242d046938d26 0x1c8e288838c8e43) (w 0x16da392c36906f9 0x76c02a45b78bae 0x1c9e2b5858c83b7 0x37e0dc80df00a9)) (q (w 0x8da160c2c100a9 0x1cae284872983f2 0x1532396c6f10849 0x872397c2c90a26) (w 0x834123473183f2 0x171c2ed473382a2 0x176e29285368b8f 0x1cd628f847f0a69))))) (q (q (q (q (w 0x8c239bc7210441 0x10442154739825a 0x1cf6284851a8e77 0x692372c5050dc9) (w 0xa0c317473f8316 0x1d0e15e82448e83 0x1d1616582cd00a9 0xb023a3c1d500a9)) (q (w 0x62c13642c1857e 0xfb4288854e8e93 0xb5416b80548e97 0x1a6e34d80148e9b) (w 0xc923a7c2cf04cd 0x105421647518b52 0x5ee0f7817a8ea7 0x9a23a7c1890e9d))) (q (q (w 0x1d3c02a80b705a2 0x1d5626a85368e9f 0x1d5e29a84790351 0x1d6628582b90471) (w 0x962378c6f10431 0x6fc133475b8a4e 0x6fe23484af0386 0x14d22e6c5cd0bb1)) (q (w 0x7ec13d821f0dfe 0x1d7e28f85348ebb 0x8623b0c40d0845 0x18d23b1c1fb04e6) (w 0x15231ac60b0752 0x15323b2c1f303be 0x104c215476789da 0x77402a47698906)))) (q (q (q (w 0x1dae095842c83bb 0xb923b6c6ff0ebd 0x46410c476f8562 0x1dce07682e68ee3) (w 0x1dd624e84170875 0x1d9416683f10aa5 0x1dde251850f0992 0x13ec09e8319085d)) (q (w 0x1dee18a83788ef3 0x5aa3bec28d0431 0x14d23bfc44b029e 0x8da3c0c42309a6) (w 0xc6a286c50d029e 0x10b42178343003e 0xc6e3bc813d02ee 0x1e0e29c84d30845))) (q (q (w 0x15a42b585d90b76 0x6622b4c58b0b1a 0x8da0ccc1bb0226 0x16b20ddc14d056e) (w 0xade2d883250aca 0x90a2b2c3150861 0x116c21645ad82a2 0x1b6628286d88b63)) (q (w 0xc923c2c0f305cd 0x142434145ab8b56 0x1e2613a87848f0f 0x10b23c5c09d048d) (w 0x944116478d88b2 0x564121478f8276 0x15ae2b5857e8f23 0x1374205833906f1)))))) (q (q (q (q (q (w 0x103421a479389de 0x16ee2e385ba886b 0x171e0f381d700a9 0x1c523cac1010581) (w 0x1c9c2bf479782a2 0x1bf613d86fc8aff 0x1df2393c1230e61 0x13f43c7473183f2)) (q (w 0x1e3e2dd84228efb 0x1e6626a84d70a72 0xdee1bd84e10705 0x86a1c1c27b0bb5) (w 0x8c2270c1fb04e6 0xc923cdc2050532 0x6c01e45af8b5e 0x128c21d479d80c6))) (q (q (w 0x147c2a0479f8a1e 0x7ec13d821e8f43 0x55c252843c843f 0x45a0abc4db09be) (w 0x62c0d147a38316 0x11cc0c947a5824e 0x162c2f2853c88e7 0xf8c1c645e587c6)) (q (w 0x173429b47a78136 0x10443cf458b8b16 0xf8419483da8b9b 0xf861cf861c87b7) (w 0x15462a984e50aa1 0xcca2a9c3a307c1 0xe8c31647a98d32 0xd961a983648f57)))) (q (q (q (w 0xb6e16c82db00a9 0x15420edc1ed03b5 0x19020f6c74507e2 0x115c30e45c98b92) (w 0x19223d7c60d0f5b 0x17262e48457089a 0x8623d8c4ef0a95 0x18ca3d9c7990ad2)) (q (w 0xb1402a47b5852e 0x140c36c42c5858e 0xaac24b853e8db3 0x162e28f858a8f6f) (w 0xbe2375c2ab0dd5 0x1ee63a2805503ae 0xbe21efc0c507bd 0x1ef614a87bb8586))) (q (q (w 0x19da3dfc48d098d 0x9a233bc5070a12 0x14323e0c3b5076e 0x140c3c3450d83f2) (w 0x9ac27882648f0f 0x128c3b3879e84cb 0x1e7e1ce86ce84d7 0xe423e1c51f0a6d)) (q (w 0xb821c5c38b09d2 0x15e21c8c051009e 0x15be026856f0b9e 0x13ac10884730a99) (w 0x1d9405b826504d2 0xb0c14b81df0ab2 0x11e426344738a5a 0x15e61cf866e89d7))))) (q (q (q (q (w 0x1eea08ac11509f1 0x10c2239c29708e6 0xd1c263443189ba 0x48c314433b8676) (w 0xe8c2f547bb8c1a 0x182428982488f8b 0x6a2304c035006e 0x18921a4c3470692)) (q (w 0x170a3e3c3950746 0xc9424d85a90ba2 0x170e29782668b53 0x1523e4c18b04cd) (w 0x13620ecc1eb03b2 0x78c02a44d98bc2 0x173c2e084808f97 0x10f2192c3250b4e))) (q (q (w 0x1a406f448189da 0x165e2f0859681bf 0x1cf22d3c4530a35 0x114c36945c188a6) (w 0x6922f0c64b0b9f 0xe8c31041a588f2 0x1ef62ac87bc8c43 0x1f362ad83ed0809)) (q (w 0x1e7203cc03500f1 0xc1c191479d8066 0x12ce1ac84b28647 0x12c2190c3070641) (w 0xd6425744b186b2 0x12b61ac84ac895f 0x58a18ec3050639 0xdc0b24163806e)))) (q (q (q (w 0x29601a80a482cb 0x28a050c0350141 0xd4c1b140a3806a 0xce019803c86a7) (w 0x1c1201ec45d02ad 0xd3c1f2415789fa 0xd8e1a8849a869f 0x1d621f2c4510dbd)) (q (w 0x7a43de449b8402 0x1c161e987928dbf 0x16a20dfc359037d 0x82c3a7435186a2) (w 0x1d3e2ad87768b53 0x11ca18dc0090635 0x159c00044738dbe 0x159e2b9804c8003))) (q (q (w 0x1662026c5750099 0x16942c045738bae 0x16062e887508aeb 0x132000c5b50001) (w 0x16742bb404d8b6a 0xc2e18580148aef 0x52182c3050029 0xc2400a4327864e)) (q (w 0xc1e18380148613 0x52196c32d0029 0x194c00a45998d22 0x169631f80148b3b) (w 0x522dac6950029 0x19b400a45d18cb6 0x186e30d80148baf 0xcca00ac6990029))))))) (q (q (q (q (q (q (w 0x2419940118022 0x4e00983328013 0xc8a199c5f70665 0xd54190432386aa) (w 0xc1e01c83068643 0x1662199c5fd0665 0x17bc2ce45998bf6 0x16962f685a48b3b)) (q (w 0x1a4a2dac6010b69 0x17c42e845ed8bfe 0x175e2fa85d68ba3 0x1a6a2f7c5eb0c35) (w 0x181400a45f18c0e 0x17de292875c802b 0x11ca2d4c29d0b51 0x240a344738ab2))) (q (q (w 0x68c242848b0026 0xc141c041478352 0x17f627184f70422 0xcb22ffc0110bd9) (w 0x139c2214605817a 0x7e411c443f887e 0x138c27b83808887 0x1374277837e8c0f)) (q (w 0x18fe108826c8c37 0xb0402a80b704c9 0xa540eb81e70ca7 0x79e296826683af) (w 0x99232dc20b05a6 0x9a2168c0b705a2 0xe02302c5310c0a 0x1582336c3470686)))) (q (q (q (w 0xcb2348c1fd03fe 0x13e2349c2130422 0x1a6627d86958826 0xe2c1c685150645) (w 0x1a6e1d2861c8717 0xea435246df874e 0x1d4636f86a58c4e 0x1d661cc83a90c49)) (q (w 0x1c4e3ac87130c39 0x18c4357c3a90d5d 0x19bc1d486128eb3 0x1dde29883ba8ebb) (w 0x110c10d85890b25 0xe9c309479383f2 0xe6c2da47bd8cf2 0xe9435a47cf8bde))) (q (q (w 0x14bc13446b58d3e 0x1f041eb80b90022 0x157417c47c18426 0x170c00947d183d2) (w 0x105c23b45c38316 0x13bc1be47d38952 0x1040d147d589ba 0x142c11b47d7853a)) (q (w 0x17fe00985fe8fb3 0x119c00085830309 0x119e1f184048003 0xd8e02685c506c5) (w 0x4c00880090ba1 0x109618884248b8b 0x1746363811f0cad 0x4c00480110bad))))) (q (q (q (q (w 0x47c21146578ce6 0x171632f85c48fb7 0x197e206844b0845 0x1f7615982b50acd) (w 0x5b23efc72105cd 0x1c84172457f8afe 0x138415787de8fc3 0x1f8e15787888fbf)) (q (w 0x7d22ffc0090bfd 0x1d92027c053009e 0xabc2a041f5858e 0x1f7e13987de858f) (w 0xc06180830309b1 0xc0e184830b09f1 0x1366044808f0bdd 0x146a3d4c6bb0f51))) (q (q (w 0x1ac42ff47e5899e 0x1f9e1d486a08bff 0x4c00480110be1 0x3c417345f18d7a) (w 0x3de07b85668d7b 0x92c17e81f505ed 0x1fa61b684f883eb 0x96a3f5c2090bad)) (q (w 0xadc1e647ed81ae 0x74e2c281d2856f 0x10f21e6c3e10c45 0xf8628b841902be) (w 0x72e0e582b305c9 0x161624f85290a95 0x10820ddc2010375 0xe8c3f3440f881e)))) (q (q (q (w 0x55a3f3c3cd0843 0x23c2eb41578822 0x15dc2d7408f8c66 0x96412d8465016a) (w 0x1f6a038c25b00e2 0xa7c17e40b588fe 0xd7c3df446583d2 0x83c18241eb83d6)) (q (w 0x9e410d435f841a 0xd043ea45778102 0xfa420245af8c36 0xa418e461b879e) (w 0x37405047bf86fa 0x1d0e10587428fb7 0x9a20eec1f103b9 0x1f220f8c2130172))) (q (q (w 0x149434047c98422 0x13dc1be47ef8cce 0x26c1f1838a8fe3 0x1fce20884408137) (w 0x1fd6103824d0f2d 0x197a380c1f90e01 0x105c27c465f8246 0x1fe61b383788fef)) (q (w 0xe2407480730141 0x1d9c22247fb871e 0x1d9e28784a30aae 0x83428b815f0491) (w 0x1ffe14382e48ffb 0x20063af82b10df5 0x200e00d802702ed 0x1a422d5c47b0b55)))))) (q (q (q (q (q (w 0x20e11082190106 0x201603e83bd06f9 0x5a611b81690431 0xb92291c5230a6d) (w 0x168c2c7856d02d2 0xeb4192416983f2 0x1c0438583370932 0x14d429b853f0f42)) (q (w 0x164c2ee85e70b12 0x7e4141872902d2 0x53c158850b0a3e 0x86c4028536829f) (w 0xeb607480a082d3 0x52e0a6814b0abd 0x536290847d0a69 0x8620f2c1e50985))) (q (q (w 0x12dc0f6447d83f2 0x1520f6c1f30eca 0x131c2a8836107e2 0x1414227851a8933) (w 0xfb42ab854a896f 0x1a141d486148a43 0x15b622c85cc8abf 0x10f207dc0fb00a9)) (q (w 0x3ea2e6c49d082e 0x11640ab40fb8202 0x1ca603f821a82af 0x882402c4510a35) (w 0xde403e830d0e5a 0xf2c2d5472d86fa 0x1d542b085350782 0x1fc04384d503fa)))) (q (q (q (w 0x1fe14782210432 0x1c320fec3c10a45 0xc0a291c4ff054a 0x440048333042a) (w 0x194408e863a842b 0x4400480968b57 0x85600982148e1b 0xd6428887b10725)) (q (w 0x1fa21c9c35506ae 0x45a3aac52b0a22 0x11023d8c1bd0382 0x104409e812b060e) (w 0x1106107878a827b 0x5da3c5c1b90f95 0xc1a032c17300ca 0x10e419147cb841a))) (q (q (w 0x105c24e84448fd3 0xfa4295854e900f 0xd641ab854a9013 0x20360de81929017) (w 0xdf41bc808d0609 0x20461438734901f 0x204e1b580730701 0x1e5a2d6c20d0b59)) (q (w 0xdc1234797841a 0xd0418e4815806a 0xc221a0c37f06fa 0x8ba40bc1290272) (w 0x13de1b5881709ee 0x18bc30882830c2d 0x91c07382429033 0xc3c18985ca848f))))) (q (q (q (q (w 0xa7405c80d0861f 0x172e00787968627 0x1e5e20c81530879 0xdf401480730615) (w 0xcc0bb481b86f2 0xe4190403380ca 0x5de40a871480cb 0x90a190c45b0fe5)) (q (w 0xc8238ac2bd0416 0x10b23f9c1590a2e 0x9b2273c4e709b6 0x141988605101a) (w 0x2f605e8213001e 0xafc13681110325 0xf3c1e98012901b 0x16ee2dd8538902b))) (q (q (w 0x1dc240ec18d04d9 0x62413347718b12 0xc8e01c83228313 0x1f4a01bc0370fd1) (w 0x146422047d38a52 0x1e36208878c8883 0x2f2290c5110a41 0x84c2fe40bd8a62)) (q (w 0x181634986048bfb 0x9aa2bbc1fb0aed 0x342e5426b8a1e 0x4f622d813c8b97) (w 0x194a2e1c2110b85 0x3c3fa4653852e 0x7b625f81ec8fd3 0x206a25fc4ff101d)))) (q (q (q (w 0xc40a547f589e6 0xbfe17f830e8297 0x1252187c5570931 0x2f2248c4910656) (w 0x343f440bd8016 0x126626f87f4892b 0x9ba3f4c0bb0eed 0x11da237c52f08de)) (q (w 0x6360c68485093a 0x1fd624684850be1 0x3a41a080050141 0x203e1b387110ff6) (w 0x84420c81270f45 0x3e62b780f88f47 0x46e090811b0ac1 0xc0c197832d0a65))) (q (q (w 0x20e14180828243 0x34429783450cad 0x7c43e086050702 0x175c005836b0172) (w 0x8c4339812d027e 0xa6c27f82050126 0xa6e1ce867481a3 0x1586080803f01a5)) (q (w 0x149410f86ff0a71 0x14e6241842c843f 0x87a2b7c52f0c7d 0x87e146847f024a) (w 0x24c2bcc5790ce9 0x19d41ea87bc8c0b 0x6442eb463f8aa6 0x1ef20f8c1f104ce)))))))) (q (q (q (q (q (q (q (w 0x15743de47c1820a 0xafc0c782669037 0x15040da853c831f 0x1fae10387ea836b) (w 0x1f9c27f86070461 0xbe417b81ef04a6 0x8c06680e31036 0x207e31f80d3004a)) (q (w 0xe761ce837b0ce9 0x208e2ae88218cf2 0x209631f80d3004a 0xee41ce84050cf1) (w 0x209417c82c10186 0x14012881f0eca 0x34c2fa86730096 0x131a061c63f019a))) (q (q (w 0xbe21cec2f10386 0x1d9402a839d1046 0x20821dcc5f50ce6 0xee40728823080e) (w 0xcfc1a58345019a 0x39631f80d30186 0x19cc3b2882305f9 0x208c17b43b98bea)) (q (w 0xd1407283b901c6 0x18fc06980cd0186 0xcfc20387bc8187 0x3ac06780210096) (w 0x1d9440d82f701c6 0x19cc2fa80c30c7e 0xee640d82fc81cb 0x1db411040e581ca)))) (q (q (q (w 0x1db623f828d024a 0x1f43b686050cb1 0x19cc2fa84730d06 0x44421882688c0b) (w 0xd2c0c98211082a 0x84025832b068a 0x77c05b8653019e 0xbe20c9c2c10eca)) (q (w 0x181433d81931036 0x17d433982c10d02 0x64e06186510c7e 0x94a044c08904a5) (w 0x2260628089011e 0x94c047c0930fcd 0x39440d82f903de 0x117412941df8186))) (q (q (w 0x131c265839d0966 0x12c195834b067e 0x165c12d80af019e 0x19640fd86fd0b0e) (w 0x1f431f80930122 0xbbc15580c31036 0x1d14341852701ca 0x9f433985f503be)) (q (w 0x1f9c0c986670ca2 0x1d8433e404b8d02 0x131c26584a3088e 0x2cc17f866e8187) (w 0x111c21483350ae2 0x30c24984690992 0x107423f821f075e 0x194433885f30cd6))))) (q (q (q (q (w 0xf0c33a40b38d02 0xeec20383690cf2 0x120c24f84c68187 0x1524061853681cb) (w 0x14ac29a8479098e 0x2ca061c0e50cae 0x184061867b024a 0x60405780cf0086)) (q (w 0x96412d818302fe 0x1ba42cb86ef0bb2 0x7ec37e85870b1a 0xbe433387ef0556) (w 0x17d4339855908e6 0x12c0f980570c7e 0x1a04328828d00fa 0x1ba42ec87348167))) (q (q (w 0x2240c8856e8187 0x132c22c845f0966 0x117c0ba4089898e 0x9b411081130b56) (w 0x1a4c2c785d7101a 0x195c2ee80bd0a62 0x22423c84830ebe 0x174030876d0cf6)) (q (w 0x17d4021803f018e 0x1944146807d00a2 0xbe41c886830d02 0x1964059804b03e6) (w 0x4ac0b78116807f 0x19ec2eb8253082a 0x7cc036876d0036 0x1ef2021c65900fa)))) (q (q (q (w 0x98412f804306c2 0xe4401f80cf00ea 0x12c0f9863f05f2 0x196405986830ca2) (w 0xee4047881b0d02 0x7c201fc04b03e6 0x10e05d86570a5e 0x1843de855d0815)) (q (w 0x12c31f803f01a6 0x10404780d2807f 0x19ec0a085228097 0x34c02385a70fd6) (w 0x1ee43c387e70126 0x19cc17880e30096 0x18ec01f863f0bea 0x1f443de404b84a2))) (q (q (w 0x33203ac03f00bb 0x18fc03a804b011e 0x12c40d84648097 0x5f43ab404b807e) (w 0x7a406780af04ba 0x1ba42ec85870b2e 0x1ef4233854080eb 0xaac3a286830f0e)) (q (w 0x1d4020881b05f2 0x1f437e85870bbe 0x1fbc0f485f50ce6 0x12c32c827b03f6) (w 0x199c31f803f0d02 0x14d408c81a480eb 0x6f437485d30432 0x96c02a859b0b2e)))))) (q (q (q (q (q (w 0x9ec0fd82ab01c6 0x17d4339805d015e 0x12c32c87ef03d2 0x34c02086670d02) (w 0x18fc03a80cd007e 0x123424286568097 0x10406786e30176 0x18fc2fa86730582)) (q (w 0x176025803f03d2 0x22c12987a50bad 0x99203ac0d30122 0x22c06385d70316) (w 0x17f40214089808e 0x1240238089019a 0x85c2a9867500ea 0x34414d40438bea))) (q (q (w 0xbcc33c80430cb2 0x7a4025805d0fa2 0xfe3e0863f007e 0x10e264833d0985) (w 0x19fa025c2c303cd 0x1a4c3a4403f807e 0x17614e80bb0a62 0x1f6203ac0870d21)) (q (w 0x15fc11040878572 0x199435582830076 0xee32585cf0c5a 0x2261bc80c906fd) (w 0x1b5a047c1d705bd 0x2be32586d30896 0x4a047c1b9011d 0x4b429140b3891e)))) (q (q (q (w 0x6a42468146817b 0x1ec40718054818f 0x124009841b0ade 0x84409387a50fae) (w 0x34003805d053a 0x68423b40c98316 0x16a416f87b10386 0x106c2b7852f01c6)) (q (w 0x10400982c10e9a 0x17414e82110092 0x3460c5800d000e 0x4a059c4870165) (w 0xa74067856f07ae 0x62c006800700ba 0x4bc247856481cb 0x76406480c68227))) (q (q (w 0x344006800700ba 0xa74133826d01c6 0x6aa0a3c2110316 0x19fa059c12f0166) (w 0x1a5c34686d7029e 0x53e35c86dd0cca 0x1b3c0b7c3a70c59 0xb3c0a786da82ff)) (q (w 0x606325817f0dc2 0x60416a86e102fd 0x37c06480c70f2a 0x62c0688211017a) (w 0xa74006800700ba 0x5fe36c851a8193 0x1cf433f4181815e 0xb4c0c8c0af0307))))) (q (q (q (q (w 0x12dc36b41938302 0x62c05981928343 0x51c006800700ba 0xa7406480e504c6) (w 0x64e10880bd01a2 0x38c0c9878b0f49 0xa7400680c901ca 0x14b40bf40c981a2)) (q (w 0x113c14e80c90f92 0x64c2d386d08327 0x170c089852d0db2 0x13b4006800700ba) (w 0xa7406487c909ba 0x1e940f187468227 0x7643254193801a 0x6f6063864a834b))) (q (q (w 0x64c0898211017a 0x1240c58265016e 0x1c02e80c90b86 0x64c0d2829d001a) (w 0x99402480b70226 0x17414e80c90b86 0x3260c5800d000e 0x1c02e818b0379)) (q (w 0x84405e829d001a 0x99406f80e48227 0x62c08981a5016e 0x1e8a089c29d001a) (w 0x3442e141bd82a6 0x1c02e829d0092 0x173c28d40d1801a 0x95c121878703bf)))) (q (q (q (w 0x14b427281d703b2 0x79e14e8265016e 0x6a4044c3430111 0x9940de811303ce) (w 0x170c3e484ef09ba 0x62c06880b30192 0xa74006800700ba 0x1a020f3c211017a)) (q (w 0x6aa0f8c6d50b82 0x13bc0f3810f0112 0x1f242e1826509ba 0x34003805d0316) (w 0x19fa044c0d1053a 0x108c26b84cf046e 0x15ec2be85630b6e 0x1b4c229812302d6))) (q (q (w 0x39407181d90cca 0x6ac0e380df08f2 0x524087815f0346 0x1c02e818b0166) (w 0x84405e829d001a 0x3240de80d10226 0x1b6a0f3c0890556 0x37c07280e303b2)) (q (w 0x7ce006808901a2 0x46403e803b0d19 0xb9201dc419022e 0x1b74141851f0df2) (w 0x4a10fc68d0cca 0xef41eb821f0fa6 0x7cc155803b01a6 0x37c07280e303b2))))))) (q (q (q (q (q (q (w 0x2cc0e381d7033e 0xa74006800700ba 0x2240de80d1017a 0x32420c81e7022e) (w 0x60a01dc2110316 0x2262e786dd0cb6 0x224071c5030a35 0x2f401d80c70b9e)) (q (w 0x3240de81130422 0x1740c580d10166 0xee14e800d000e 0x1b6c0ec82d103e1) (w 0x6ac0d481270c9a 0x1740c580d10166 0x2f614e800d000e 0x17405e87f50db5))) (q (q (w 0x143205ec00d000e 0x1502064c77f0e2e 0x14b425740e58f4e 0xd1c06741138a5e) (w 0x170c3e9808e833f 0x34003805d0026 0x62c068829d0352 0x4143cf86c4811f)) (q (w 0x68c09680c70076 0x62c0eb81bd01a2 0xa74006800700ba 0x19fc2e7873c83cf) (w 0x7ce059864b03e3 0x3440d1812d018e 0x1740c581d7037a 0x87e14e800d000e)))) (q (q (q (w 0x170c04c834901a5 0x4b40f3821f057a 0xa7400781d70346 0x62c006800700ba) (w 0x1ff20f3c03b01a2 0x90a051c00f0146 0x6fc08981c304ae 0x6a4063846107c2)) (q (w 0x1c02e80d10166 0x196c0f381bd001a 0x45c0968517053a 0x8440c5841902be) (w 0x1b7428181de8227 0x17406880b30cb6 0x3408981d9000e 0x69414e818b05a2))) (q (q (w 0x340c582d10226 0x192a089c1bd053a 0x1dc40d541bf837a 0x193c3b7848d0b42) (w 0x14bc29681c70026 0x7e40df8147018e 0x2f431e863b0506 0x1740c580d1042e)) (q (w 0x44c14e800d000e 0x8820dfc1e7037a 0x1a220e1c2830fc2 0x32c03e81c30aa6) (w 0x6ac15580df0232 0x4c05b848d04ca 0x31c29781c703b2 0x1c02e829d028e))))) (q (q (q (q (w 0xec068818b001a 0x79c0de8217017a 0x1bbc2ec8780818f 0x7c20a3c58d0dd2) (w 0x2cc08981bf018e 0x34003805d01a2 0x8d2063c29d0316 0x7ca0dfc23b09a2)) (q (w 0x15bc05b8193090a 0x34003805d0026 0x70e14e818b01a2 0x192c0e1815f0341) (w 0x2dc0c98485022e 0x844009841b0ade 0x1740c580d10232 0x686006829d000e))) (q (q (w 0x224063853b02fd 0x34405985cf0cca 0x34003805d0316 0x1f942114089853a) (w 0x5240b5857d0b6e 0x4b40d18117038e 0x192c0d085cf0112 0x106c05982110da6)) (q (w 0x62c2b780b70326 0x121423c829d01a2 0x34003805d0026 0x7640c9864a8113) (w 0x2dc06880890352 0x1c02e80130ade 0x5fe0c5829d001a 0x15bc05b8113011d)))) (q (q (q (w 0x34003805d0026 0x23e044818b053a 0x19fc36980c90cc9 0x12c432d80c98dae) (w 0x7640dc817f011e 0x11dc08c812d038e 0x2dc04481ab0352 0x106c2b7852f0556)) (q (w 0x34405980130b86 0x34003805d0316 0x6dc0b24089853a 0x59c2468190811f) (w 0x32c05b81d882cb 0x46409680990192 0x2cc00781650356 0x1c02e818b01a2))) (q (q (w 0xaac044803b053a 0x32600680df038e 0x2cc0d4848d03e1 0x1c02e818b01a2) (w 0x596044829d001a 0x45c0ec812d029d 0x994276852d016e 0x59404780c90f92)) (q (w 0xa74108800d02ce 0x192a047c0bd0316 0x694064c1a9091a 0x34413280b70326) (w 0x22414e800d0316 0x1e94064414f811e 0x1c8437640c98316 0x18e414182e502cb)))))) (q (q (q (q (q (w 0x6ac065812d00fa 0x192c0ec848d016e 0x71c155863d0c76 0x22404780c901be) (w 0xa74068818b017a 0x67a05ec00d029e 0x49c0c981ab016e 0x53c06480df017a)) (q (w 0x340c580d1011e 0x34a047c089053a 0x3c0e280fb0132 0x2241a4803b000e) (w 0x75c0d1812d021e 0x62c14e80d1001a 0x1b0c18886a88133 0x158c377850d0852))) (q (q (w 0x199439385870b1a 0x19fc32580af0da6 0xb0408080d300fa 0x4b425680990556) (w 0xd2423c848d0232 0x12c3d281a90346 0x2cc108808f03ae 0x1c02e818b01a2)) (q (w 0xcac01d829d001a 0x2cc0c0403b8112 0x196c006800700ba 0x62c01d82d10326) (w 0x6a2025c29d01a2 0x12c047c1d9091a 0x344044803b05a2 0xee14e800d0316)))) (q (q (q (w 0x4b40d5848d0305 0x12c39e86588097 0xa740c580d10112 0x12e01d80c70226) (w 0x1f2426e82550459 0x198c22986388133 0x13c16f8098815f 0x6ac08b848d036e)) (q (w 0x12c057812d0346 0x62c06880b30422 0xa74006800700ba 0x79c0de84190112) (w 0x12e01d80c70226 0x1c02e80b30bc1 0xb5c047803b037a 0x224108852d04ce))) (q (q (w 0x3414e818b01a2 0x99c16b808f0306 0x224108804b0a5a 0xa74006818b01a2) (w 0x1cd201dc03b0226 0x12e14387ff0dee 0x13e09186f10cbd 0x202a02ec6210d61)) (q (w 0x73c2b840898a26 0x266141875e811f 0x124a057c45301c5 0x90422240b38336) (w 0x1544044839309da 0x1afc35b86730d66 0x140c28285090a0e 0xd541ab83590a02))))) (q (q (q (q (w 0xd5c28a87108113 0x80404340bd86aa 0x2242ab86be810f 0x5043cd40898a06) (w 0x47411040c789fa 0x346227873c8193 0x2f435b844d0a35 0x22434f83990d66)) (q (w 0x17635a805d0d76 0x1bb203ac0750441 0x9cc17340898516 0xe8436240bd855e) (w 0x14bc0c640df8d56 0x162c10c40fb882e 0x4f418d80328203 0xa41be41138822))) (q (q (w 0x116c089413d86f2 0x7c00d837a8227 0xdea09ac13502ea 0x8620a0c091062e) (w 0x17402a414f8de6 0x5fe02e82c080ab 0x1c1a0c0c05d0e9d 0x1743b2418d80ba)) (q (w 0x64e02e81d88323 0xb6a0cfc05d0e89 0x17416241a180ba 0x4e02e80128347) (w 0x420d2c05d0b8d 0x174004401180ba 0x6a602e81f48013 0xc3a0dcc05d03b9)))) (q (q (q (w 0x1740f641bd80ba 0x75e02e82148387 0x20520ecc05d0e19 0x1740ed41dd80ba) (w 0xee02e803a83b7 0x1c0a02ec475022d 0x10b20efc1370822 0xe220f3c4f308f2)) (q (w 0x203c1c741ed875a 0x17540b441f186ce 0x7ce26684d10b12 0x10220fac10f02c5) (w 0xc8c1c442158ee6 0xd401c838e843f 0x8ee2818758846b 0x166212ac56d0d95))) (q (q (w 0xe9c323425d8026 0x986039809684bf 0x95603282550d91 0x1ab20a3c1470431) (w 0x168410a42638752 0xaac0d081f306c2 0x128c290855109ba 0xfb411a86ab0aae)) (q (w 0x1a8c354866f06ce 0x140413182830d42 0x141c28287510476 0x1a1c1d483a30a12) (w 0xe8c32141a18752 0x5061eb814083e7 0x1cba10ac41509f1 0x128c39742638952))))))))) (q (q (q (q (q (q (q (q (w 0x4c18242658ab2 0xc6418a83330022 0x19dc13286ca84cf 0x114c35342658a0e) (w 0x4c2da426d88ae 0x12a4139c0090022 0x1b24164872f1012 0x141c28285010cee)) (q (w 0x10dc124427d8ab6 0xce402a873b013e 0x75a124c35d067a 0x1f3430d869907a6) (w 0xb2c050818d00f6 0x1d2c16482cd0586 0x1c8c11a84fb0ab6 0x99436441d787da))) (q (q (w 0x141c282855b0e96 0x19d41b381d68537 0x1d4414d823a83af 0x1bd433f429b8342) (w 0xfb40c680550583 0xb3416586770bea 0x8ec2ad829b0592 0xa6e28481a10ea2)) (q (w 0x141c13e83d30d81 0x1d2c16481d684fb 0x140414d855304fa 0x1d4411d855b042e) (w 0x9520ebc5090342 0x956283823b0a0a 0x101a13ec2670ff1 0x12ac3048249031a)))) (q (q (q (w 0x154436186750bfe 0xe8c13e855b07da 0x142428285030a02 0x14ac29484dd09e2) (w 0x1d4411d825503ae 0x7641bf42498342 0x9f61e983d504ce 0x154414dc4a30d89)) (q (w 0x9f4361855b07da 0x85c12a82490aa6 0x137428287510342 0x75c295852909de) (w 0x1c142bc42498476 0xb2c2fa8657031a 0x14a429582490592 0x8ec2ad850903ae))) (q (q (w 0x98a0ebc7510342 0x12ac0c642498a52 0xfb42ad8705043e 0x70c275421f89de) (w 0x1bbc30481810846 0x163427884a306b6 0x134410e82650d96 0x9cc2298123099e)) (q (w 0x141436486770492 0x141c2ad85011012 0x70c0b081bc8303 0x9ac3b386090cda) (w 0x13c426e84ef0946 0x1f403282650d96 0x1b1c12482730302 0x202428186770d92))))) (q (q (q (q (w 0x141c282855b0a02 0x41410f81d8837b 0x14a43e682350faa 0xfb43a583670aa2) (w 0x14044048217037a 0x2140c041c38ab6 0x141c28186c70d82 0x154425180de810b)) (q (w 0x75c0e1808507da 0x1d440d0823b0ab6 0x37e1d186c2810b 0x8ec28281c3010a) (w 0x2160d0875103ae 0xfb40c682c1033d 0xb2c28486770bea 0x8ec2ad80850592))) (q (q (w 0x1b02042c1a10ea2 0x1c420c0c507037a 0x7740048011060e 0xa6c361418d87a6) (w 0x1d2c2a88529031a 0x1404404818107da 0x6062a985050ab6 0x63429484a90a95)) (q (w 0x19f433a83ed079e 0x154c0c082c90cee 0x156c04285050a12 0x14043a881d70476) (w 0x60612f80858342 0xfb42a884a30c95 0x18ec16481810ab6 0x141c28486490c8a)))) (q (q (q (w 0x684042864f0a0a 0x83c3e540858a06 0x686133842e8303 0x6060ac81810641) (w 0x6f636984510d55 0x10443bc818109f1 0x19421f418188b6 0x70e365845d0946)) (q (w 0x75e28285070d91 0x70a0ecc4810a41 0xf3c0c641dd8a0e 0x10f41f084170932) (w 0x1aaa0c6c367046a 0x63422e820f8752 0x1d4404281590a02 0x634251820e831b))) (q (q (w 0x7741f683670e46 0x8ec04281590ea2 0x6360328444810b 0x10820ecc45d03b1) (w 0x128c0ec4085810a 0x214284875c83b3 0x37c1918710810b 0x1b640eb83ed0a02)) (q (w 0x21604285050ea2 0x109206fc7410c2d 0x18b20ebc4cf08aa 0x1a6413341dd810a) (w 0x9142a3838c843b 0x17ba10fc4f109de 0x11740f242358022 0xdfc00f834083cb)))))) (q (q (q (q (q (w 0x9263c785348477 0x95628180850c61 0x10f42a88241043d 0x128c22c85570a42) (w 0x10443a883ed0c5a 0x85c12b82550a02 0x184c283862502ce 0x86210fc0850a12)) (q (w 0x214268858f01be 0x16f40eb861c84af 0x18a40b387bb04ae 0x1cb20ebc085043e) (w 0x128c1de852109ba 0x18bc06f81dd0a6e 0x1d440eb862306ce 0x1eec22982570bba))) (q (q (w 0x1334312821f0c52 0x9542838085099e 0x1eac36241d782ce 0x14a42958012843f) (w 0x97e251862c84af 0x8d600480130469 0x184a01fc03f0c65 0x1542131c509010a)) (q (w 0xb2431283ed04be 0x75c3a8855b04c6 0x75e12a8507010a 0x19140ac81c304a9) (w 0x189a0e1c50703ae 0x183212fc0850d36 0x7720ebc1d7010a 0x75c0e1815903b2)))) (q (q (q (w 0x184c280825504be 0x18aa0e1c509010a 0x21628281c3010a 0x70e04680950605) (w 0x13fc11781390681 0x1c63f6807083af 0x14f20ecc7210ec5 0x8620dac1b506a2)) (q (w 0x159a03ac11b00ea 0x1f7207ac0ef01ea 0x734174411b83a2 0x16602c80f883a3) (w 0x5c40ea81e300a9 0x76405e40f9824e 0x5c614281d0817b 0x2d6206844b0169))) (q (q (w 0x3d4173811b05d1 0x7fc39440f58396 0x163c14080f500ea 0x134c0a740758b46) (w 0x1b9436340f589aa 0xd04015837e8237 0x72e0e687fe829f 0x6fa0eac0250639)) (q (w 0x1cfa017c02f0062 0x20740084031825a 0xdc205cc2130172 0x9b428d41bf8426) (w 0x8e404d87a083b3 0x15020eec5630bbe 0x394221409b8136 0x1bb2072c5630bbe))))) (q (q (q (q (w 0x145403241e38dfe 0x4dc27341ff887e 0x84e2248434826f 0x75a12ac7bf0ff1) (w 0x13da0ebc22f0276 0x30c384425f89fe 0x49c0a981748187 0x98e23f8800824f)) (q (w 0x17ba047c14d011d 0x1362132c1290272 0x2741c6426b8076 0x4c43a9409d86de) (w 0x4fc09685a484fb 0x4e42ce42858c6e 0x4e614281330252 0x52142c5170f21))) (q (q (w 0xca14dc1310286 0x14bc00842c19006 0x3c407b40b98172 0x44004825c81e3) (w 0xb6016805881ef 0x16601a809f00a9 0x9f20eac34503a9 0x146404e425d89fa)) (q (w 0x9f60428442813b 0x2e20efc45903bd 0xa6401840b9853a 0x3e600680f88063) (w 0x70a14ec0850f25 0x145c0c041c389fe 0xb16285851a8303 0x3920ebc4ff03ad)))) (q (q (q (w 0xa1c04740e5810a 0x60627d8180811f 0xc0a047c1c9011d 0xa12167c0090026) (w 0x11243534285849a 0xb5e07182d1889a 0x2bc28d84570d4d 0x2342f740af8a06)) (q (w 0x31c30742db812a 0x31e13b82870c2a 0xb7e04580910bdd 0x5a404c811903cd) (w 0xa0c2c385d308fa 0xde20b4c1f90a3e 0x13bc297853104ce 0xbbe015830483cf))) (q (q (w 0x75418e8343034d 0xbce209853885e3 0x52131c28704c5 0xc1200ac095011a) (w 0xbfe1bc813d0116 0x126a187c13d097d 0x177c2b185270136 0x20439b82e68137)) (q (w 0xdac1a0431181e6 0x159c2c78082862b 0x73e40881cf0bba 0xdf218cc09101a5) (w 0x2043ef42ff85fe 0x14c4133431b81e6 0xcd6244842a8643 0x163c174808301e1))))))) (q (q (q (q (q (q (w 0x4942ee81cf0b46 0xacc15a82831022 0x73c2d186bc8107 0x49402585dd0392) (w 0x1a62025c2831022 0xcdc15b40f18a5e 0x7263af87c3029a 0x142c15881dd02d1)) (q (w 0xc420e7c1f909f6 0x106418741dd8502 0x20c02542b389e6 0x20e26b84268097) (w 0x1d7a15ac4510c39 0x9ac30a42b7883e 0xa1c13b860b0c1e 0x18bc40c80c70512))) (q (q (w 0x12405c40c785c6 0x44167426b8626 0x1bec29a42778666 0x7e40fd8666859f) (w 0xc4e04288048623 0xcde173859104f9 0x15cc2ea859f0339 0x149414385930ac6)) (q (w 0xe0c37f86fc833b 0xcd61338334867b 0x59219fc0810dd9 0x29e19b82e7014e) (w 0x29c05480ab0539 0x2a62208064814f 0x90a055c12302d9 0x9f20b2c2030496)))) (q (q (q (w 0x14ac1dd40d981b2 0xcde29487f6853b 0x19021a0c3a70c5d 0xd9c38943498752) (w 0xd4623f87808697 0x124a1aac4510e79 0x169a198c3290662 0x6c429f4357810a)) (q (w 0x1a1a0d8c2bb04b2 0x86215dc6170752 0x17642c785b90106 0x20e23f87350bba) (w 0x137427182bf0311 0x173424e81fe8313 0xf4c11a84470c5a 0x184a0ffc3cd079e))) (q (q (w 0x14bc376860d0302 0x177430a858f00ea 0x18bc28f8537067a 0xf3c1e98375046a) (w 0x187c30c85e9077a 0xd6603e8281079a 0x145c0f3834b09f1 0x86c309861503ee)) (q (w 0x13ec14086ed09c2 0x1852140c411079a 0x14740f38541055e 0x14541c584f907c6) (w 0x1dc1b580730e26 0x111c3d78779012e 0xa042c385df0a36 0x85c28185eb06b2))))) (q (q (q (q (w 0xf3427d807d018a 0x18ba140c7510822 0x18742288629039e 0x184c1e685eb06ce) (w 0x107c31441cf888e 0x174c0b482190ebe 0x7e422383cd0b0e 0x5a617180df0c5e)) (q (w 0x161c2e982b70431 0x8e41c387a0856f 0xac428185630bbe 0xadc27d86288473) (w 0x18bc06f823902d2 0x18940fc83cd05c6 0x140c28d8613039e 0x101425a879681bf))) (q (q (w 0xf3c1f380ed061e 0x11e424482351002 0x18b409d878d05e6 0x115c28a83670c1a) (w 0x1d442f5861d0e26 0x31c1e684ff088e 0xad431440c78c5e 0x37c30880c702d3)) (q (w 0x31e30985030a36 0xd9c27c8207061d 0x93412f40df8a2a 0x13fc2f5837d0f5e) (w 0x16c0778362839f 0x168c17282e7035e 0x14dc11a85dd08c6 0x73c1de83cf07a6)))) (q (q (q (w 0x17a424b83e105b6 0x111c28f80c70c3e 0x140c21982890a36 0x4e202dc3cd0ea2) (w 0x9340ac8173011a 0x1ebc0e7808f02ce 0x71c07783bd0796 0xb9417381fd0f86)) (q (w 0x179c2f185a30baa 0x146c223805b0a7e 0x140c30f86190bd2 0xa2428f80c7079a) (w 0xa143d7851a80b7 0x31c02d82ab0406 0x73c28d405b8a06 0x16c305809307aa))) (q (q (w 0x31c1e687510a06 0xa041a5837c80b7 0x18440b483cd09f6 0x23e071862f00b6) (w 0x79c0ef8195022d 0x127425284fb0256 0xd9c31686290302 0x1e5c30e871308a2)) (q (w 0x145c16f820d0832 0x38c3d78159088e 0x23c30580c7079a 0xd9c0c08628811f) (w 0x1f5430e871308a2 0xf3407187af011e 0x5640ff408f818e 0x177403a860d0a36)))))) (q (q (q (q (q (w 0xef41ea85370c16 0x16c3088819011e 0x18642f4862f0a3e 0x1d4428182e30c3e) (w 0x13e202dc0c7079a 0x14bc19040758a5e 0x31e1038738811f 0x3be2db85d506a1)) (q (w 0x26a061c28d0185 0x135c124412b8572 0xde207ac14701ea 0x2400883050612) (w 0x1f6a09cc3330026 0x2340eb414780e6 0x42c00041818412 0x21c3ad853f00de))) (q (q (w 0x6c400c82b90936 0x6602d862a8003 0x16e05a847f0b75 0x16c2037c0850a35) (w 0x17543c140b58822 0xea4354410b8b6e 0x5c407785a0832b 0x3be1448453023e)) (q (w 0x17542db811f06a1 0x3540d9802c82e3 0x168c172816b02da 0x11c18c402d8aea) (w 0x3560ca862a808f 0x146a0b5c36706f9 0x1c2a0cac085056e 0x8620d7c7990ad2)))) (q (q (q (w 0x6ba0d8c1fb04f6 0x49404141af88fe 0x18041cd85ea8107 0x71e2fa85190367) (w 0x73e01c80350b29 0xc0e785530bd9 0x71c0d9800d0016 0x71e3e285ec8367)) (q (w 0x71a0e7c5150b29 0xe00680030016 0x113430081cf0c05 0xe401a85fb0732) (w 0xc0d985090a36 0xbdc0f082528007 0x120c260400b85f2 0xd62cb8258801b))) (q (q (w 0x35201cc45901a9 0x10cc191417982f2 0x71e20880d48367 0x3520e7c41701a9) (w 0x10ec06a41e18946 0x7fe21e80d483fb 0x35211cc44501a9 0x116c06a42498a2e)) (q (w 0xa0622e80d484bf 0x35215bc51501a9 0x56406a42df8a1e 0xb9620c80d482b3) (w 0x352173c49d01a9 0x12ac06a43058952 0xc8625280d48633 0x3520afc15f01a9))))) (q (q (q (q (w 0x10e406a415382a6 0x5860b080d48647 0x17220aec15d01a9 0xf406a43338866) (w 0xd2e1f080d4807b 0x3521acc78d01a9 0x55c06a435d8b9a 0xd8e40380d482af)) (q (w 0x35207dc0fb01a9 0x28c06a41138226 0x6360c680d48147 0x3521b7c73b01a9) (w 0x79406a41df83be 0x49e09380d483cb 0x3521b8c7f301a9 0x1dd406a4285850a))) (q (q (w 0xace15980d4870f 0x35219bc33701a9 0x2d406a40df81be 0x3560f6838e816b) (w 0x16620f6c28f0dd9 0xfc33443918752 0x32614580c8807f 0x152145c1b702c5)) (q (w 0xc0bf40558006 0x646001819082ff 0x67a0c9c0030325 0xc0d1419f8006) (w 0xe2e001838a8347 0xc22193c003064d 0xc19743098006 0xcb6001832c865f)))) (q (q (q (w 0x692185c0030615 0xc34941a58006 0x6a600181a88727 0x6e2181c0030605) (w 0xc1af41b98006 0xe7600184be86bf 0x4821d0c003102d 0xc0ed41218006)) (q (w 0x70e00181c283b7 0xaca187c003061d 0xc04d42b38006 0xbfe00182fe8137) (w 0x4aa177c00305dd 0xc06f412b8006 0x37e107862c8007 0x83e1b382b709f1))) (q (q (w 0x1521d6c19b0921 0xbdc0db80dd00d2 0xd2c3db8242836f 0x5fc13443af82be) (w 0x7ec13c821884d3 0x92410684f884f3 0x7842a543b985ca 0xf5e13d86e68787)) (q (w 0x38a1f0c1c709f1 0xbac118440d88ae 0x92c11742eb845e 0x92438a44118406) (w 0x80c126822e8827 0x6660cc81a6882f 0x158c2cb85df0001 0xe0c19e81010ba6)))))))) (q (q (q (q (q (q (q (w 0x7ec13d8525010a 0x69e22782c48003 0xbe2162c3a90c3d 0x414352441983de) (w 0x108e2ad86a4820b 0x1a92212c55d0d49 0xf5435241038206 0x109e2ab86a487ab)) (q (w 0x1a921e9c3d30d49 0xfe4352435b86b6 0xfb61f686a487f3 0x1a921f4c3e90d49) (w 0xfc435243eb87d6 0xfbe1f786a487e3 0x1a921fbc3f70d49 0xff435243fb87f6))) (q (q (w 0xd861b086a487fb 0x1a921ffc3ff0d49 0xf4435243cf879e 0xf9e1f386a487a3) (w 0x1a9207fc0ff0d49 0x41c35240fd81fa 0x102e20586a4820f 0x1a92200c4010d49)) (q (w 0x101c3524405880a 0x100e20186a4880f 0xf6a204c4090d49 0xfd41a943db87ea) (w 0xf661fa83d886a7 0xcd21eec3f507b9 0xa3404143358652 0x47608e81ae8107)))) (q (q (q (w 0x132204dc50b0135 0x1540c881af8642 0x10a61f6854a87eb 0x10b628883ed0b09) (w 0x10be202806b0801 0x10c61ad83d30801 0x1a7212ac36704a9 0xbb40b942c5858a)) (q (w 0x4ec3be828502b2 0x68a0b9c20304be 0x56405442ed820e 0x3c0a240a986e2) (w 0xb140264371800a 0x10ce1628580809b 0x1c2192c2c50649 0xb140a54071858a))) (q (q (w 0x1fe162807e8297 0x12a0e4c2c50391 0xb14016404b858a 0xe1598002805b) (w 0xace28885290d29 0x32162c2df0785 0x92427c400d85ce 0x2bc3ac43c38406)) (q (w 0x19540978358815f 0x17643af81c908f2 0x1a1413d86fd0dd2 0x25c2cc80c50fd2) (w 0xeac1f3838b00e6 0x1ce03e865d0d1e 0x17dc1e583c10649 0x3ec31a8685067a))))) (q (q (q (q (w 0x43c0a282ff0336 0x118c179835d0232 0x1fe403e807304ce 0x13ec20e837d027a) (w 0x1aac34780e3088e 0x1ce32e82b706ce 0x88432a81190e05 0x1f0c2ee858f0192)) (q (w 0xf5431a8081051e 0x59c32e8073077a 0x38c22381c709f6 0xbcc0d040738d56) (w 0xfdc00640c989f6 0x1d74343809d084a 0x52434280870fc6 0x824008835d01e2))) (q (q (w 0x32409881430b32 0x174c2ee85630b46 0xf3c31a82910f86 0xe9c1de83d507a6) (w 0xd9c0718447038e 0x55c32a8713056e 0x92c343400d8752 0x168c3ae87e3075e)) (q (w 0x174c2ee85df0256 0x1a1431a827f0a6a 0x9740f3809308f2 0xc3c001837d040e) (w 0xd9c15b8073001a 0x38c22386ab0e26 0x12dc3ac85030a3e 0xea41d183a709f6)))) (q (q (q (w 0xfd2006c421015e 0x1ce212810701fe 0x3ec1b8811105dd 0x1da4241852f08ee) (w 0x21e0e382e705e6 0x402057c4210c45 0x132207dc28f078e 0xe64360410f8372)) (q (w 0x50e02883528223 0x1520a2c2b1014d 0x131a0d0c0ff020e 0xa243c241c98326) (w 0xdc61f68388864b 0x76a1c4c06503f9 0x94417a82f701fe 0x3fc1f784088757))) (q (q (w 0xf1e1f482c4875f 0x1521fac3bd080d 0x5641ae41038206 0x49407a435d8502) (w 0x4961c9826881eb 0x9a612781590825 0x3d21c9c4250e35 0x94430640f588fe)) (q (w 0x8406744138c2e 0x109420c4021819a 0x10d622686aa8833 0xdc221bc36b0611) (w 0x146a1b8c3670a22 0xe641394435886a 0xa6014835e84e7 0x16d221cc3990cc1)))))) (q (q (q (q (q (w 0x13fc20b443b8732 0xd0c0228198882f 0x3841dd40458656 0x106c02e84f88333) (w 0x4f4130837c80bb 0x10940d082fa84c3 0x95419c840a8837 0x10f608283d50ff2)) (q (w 0x92403ac1cf00e9 0x8bc2e581c2887f 0x13fc101824d0742 0x70e1b3836b09d2) (w 0x110632a83a90c1d 0x64210ac20d0429 0x6dc17a444381fe 0xbdc22182f4836f))) (q (q (w 0x138c3f842f5884a 0x111603c838a8887 0xf9c1c580790eed 0xc142aa436986d2) (w 0x10b6213842c8897 0x3961b382b701c9 0x9402a8607031d 0x3340698561016e)) (q (w 0x14bc1ea81050122 0x24628c8214804b 0xb940af82490319 0x33607e8102816f) (w 0x184413283670301 0x157a07ec6230c4a 0xd9c09541038aee 0x62614a81888303)))) (q (q (q (w 0x44a0c6c1e90881 0x1972054c0a902b2 0xc1a089c6110752 0x56600980090022) (w 0x25a097c12f0881 0xf14038407780ee 0x9ec1c183d70936 0x158c0fc851f0572)) (q (w 0x1ba42ec85870b2e 0x101c1f5819080e3 0x63e21280730996 0x33c01080410249) (w 0x14c408283d10176 0x7e407d4021852a 0x41df80708083 0x1012000c0410362))) (q (q (w 0x7e41468101077a 0x147c28487310bca 0x2ee22f813680e3 0x1102067c5050425) (w 0x113430e41258916 0x6409bc5030a36 0x6c627f820e8033 0x141c31283a507d9)) (q (w 0x10c20f4c5030c62 0x18b40f483a5084e 0x141419b8755046a 0x18941b385010406) (w 0x21430884ff0a0e 0x7a630e85030c62 0x84e21383ed0589 0x14140f484ed0d36))))) (q (q (q (q (w 0x141c31285030c62 0x7ac22041e98c5a 0x7a60f483cc83d7 0xeec20280ff017d) (w 0x2fe1f3836d013a 0x74a00cc0190c2d 0x36c06c41d3809a 0x167c268803481b3)) (q (w 0xd613a87890a36 0x10d2018c0310881 0x144421440db8a0a 0x1d0c14981b6842b) (w 0x1102132c2bd0e2a 0xa942204275853e 0xa5615184408527 0x1102099c1330881))) (q (q (w 0x4b4220413f827e 0xa6614c8440825b 0x110214fc48d0881 0x66c15442a3890a) (w 0xa9e0cd82a6854b 0x11020cbc19b032d 0x6ac22040498092 0x6b60d684408357)) (q (w 0x11020c5c18b0881 0x64c2204187830e 0x6960d284408327 0x1102154c19b0ba1) (w 0xec2204135826a 0x77e0ef84408077 0x110205cc0b90881 0xbc422040f981f2)))) (q (q (q (w 0x31e0638440857b 0x11020cdc19b0661 0x11c22041898312 0x2e0058440808f) (w 0x11020f2c1e50881 0x49c220415782ae 0x9ae1358440824f 0x11020e4c1c90881)) (q (w 0x842204045808a 0x2ee05d84408043 0xb161a1834706f1 0xd1414c818b0355) (w 0xc3c09c85330686 0x10da09cc4ef06f2 0xe442f7413f827e 0x8c20d5c0110012))) (q (q (w 0x482063c0c7027e 0xe02090c095011a 0xbca09fc607018e 0x4c0d5423188be) (w 0x18741d186a08357 0xc443da803e8533 0xf2178c2e303f2 0x136c0d087110366)) (q (w 0xf3c1f38255080a 0xa1c0e842f3884a 0xcc6173839283a3 0x42a036c06d0345) (w 0x68e08f847f0522 0xb6a0b8c28702e1 0xcde04680950722 0x38a1a2c12506b1))))))) (q (q (q (q (q (q (w 0x9fc2ed436d883e 0x157c09182788703 0x9e608286348247 0x18d21c1c3d50c69) (w 0xf1c3ac4295852a 0x19141cc86408723 0xd261a4860c877f 0x18d21cdc39b0c89)) (q (w 0xe7c14c43c58126 0x51c0b580a4878f 0x11240d740a581ba 0x65c0e24147888e) (w 0x28e051832102c2 0x1f4040838302d5 0x92c1328120832f 0xd9c27f87fb0406))) (q (q (w 0x2360468095060e 0x6be29483050429 0x67c0d083190aa1 0x67e211842f080a) (w 0x67c1e783d301ed 0x10841b881b3035e 0xe9c211871307da 0xb9c355419f8752)) (q (w 0x6be1e780f70366 0x44c34282050361 0x2820e2c28f04fe 0x1ee073823f00f6) (w 0x39c02a83610d55 0x17210ac3a9074e 0x234115823f82a6 0x190412881d70756)))) (q (q (q (w 0x163c2bb800d0226 0x14bc34283810bba 0xd9c1d384f109ba 0xea435682b70842) (w 0x11bc261408d833e 0xd74140810300f2 0x6c4355811303de 0x19042ee858f056e)) (q (w 0x73c0e287c3001a 0xea40cf87590842 0x9fe0cb821a8457 0x1d7404dc2b90135) (w 0x44c10283c30d0a 0x8ac0fb84e304fe 0x1f0c2e985dd0b1e 0xd9c1d3808d038a))) (q (q (w 0xea435681cf0842 0x7fa115c19f0eb2 0x19bc0718241088e 0x140c1c085d30302) (w 0x8542044241856e 0xd9c1c683a70342 0x1a1210ac2b70842 0x8ac10a82bf0482)) (q (w 0x67c3ac838d035e 0x1ab41de82b706ce 0x3dc0e783d50c6a 0xea41d38421079e) (w 0x14bc34241af8366 0x73c3e18381038a 0x1d7419f8112842b 0x71417d824f04a2))))) (q (q (q (q (w 0xaac320808d03b6 0x177c2c78541001a 0xfec10a85d30bba 0x147c0d783e307de) (w 0x3dc3568635039e 0xe9c1de83cf07aa 0x67c3ac85030752 0xa046c1b30842)) (q (w 0x9a4337400389fe 0x15dc04086850dda 0x10840e280030226 0x3432085dd0b1e) (w 0x1c7a0d7c3a9033e 0x1a1420e80b50aee 0x1374297846d04aa 0x163c0068641035e))) (q (q (w 0x10840cf83a90bba 0xdc02e40b5839e 0x4f41ce813104ba 0xf8c2ef81b4806f) (w 0x9842bb838b0b0e 0x95434280370226 0x13c426e852f08da 0xadc1b3868f0a06)) (q (w 0xf0423180c50a3e 0x10840d982150796 0x1dc10740378752 0xc1b3816b027a) (w 0x794006864080bb 0x1a9c39a86ab05ce 0x1d7c23c805d09f6 0x73c05a8037038a)))) (q (q (q (w 0x2340d983a90842 0x1de062819f0eb2 0x6bc35387350311 0xa3c26f84fb017e) (w 0xeec089826100f2 0x67c3ac83a90006 0x10841b3838d018a 0xf9c20281a1056e)) (q (w 0x5840ff40bf874e 0x137412a80a50072 0x68419080bf09da 0x10bc200840506ca) (w 0x1dc07b83e7071a 0x10841b383a9074e 0x1de04681b3056e 0x111c0c0834b0cdd))) (q (q (w 0x1bf403784710b0e 0x101408983e701ee 0x18d408282ff0126 0x79c34286ad00ee) (w 0x2343ea825500fa 0x10841b383a9074e 0x67c3ac850309ba 0x1c7403986aa80ef)) (q (w 0xea40cf87590a06 0xe9c21083d30816 0x1dc1e983790672 0x13742108367074e) (w 0x1de1e9877a80e7 0x67c3ac80b5006d 0x1aaa01bc3a90d5a 0xe9c039808d884a)))))) (q (q (q (q (q (w 0xe4c06d40bf8752 0x11c403784470666 0x23421e826708da 0xea40d9871107ce) (w 0xd9c26e837909ca 0xf543ea80930226 0x161a046c421074e 0x1f5206dc6fd0136)) (q (w 0x2fc3fd871107f2 0x13942108367074e 0x18d4120822a817f 0xf54356868508e2) (w 0xf9c0478267077a 0x1c440f887d506fe 0x2fc03987fb0b2a 0x10841b383a9074e))) (q (q (w 0x1d6427284dd09da 0x174c1c04073833e 0xef435686850136 0x18d43ea837f011e) (w 0x6cc04687fb03e2 0xd9c1d4875d00e6 0x1d6427284dd0842 0x92c0eb4073833e)) (q (w 0x1a1c0898641011b 0x163c3f18577001a 0x1a141c085dd0b46 0xf5407b86350a5e) (w 0x1f542d783bd079e 0x18741d3853b09e2 0x1904101808c817f 0x163c2bb800d0226)))) (q (q (q (w 0x23630e83810bba 0x1904168835d0379 0x62629d800d01c6 0x1a1410581af8d32) (w 0x2fc29d808d03b7 0xf3c1e980f7077a 0x76a046c61d074e 0x1f0c2ee85a30fc6)) (q (w 0x3dc04686870512 0xe9c1de83cf07a6 0x49a046c0bf0c3a 0xcb4201837b0f3a) (w 0x15409a8361063a 0xf408981b90096 0xe3404e80e10d0e 0xeec17982550006))) (q (q (w 0x17e419483cf07ce 0x18741b385190d1e 0x13ec03b403d8d4e 0xabc224803480ef) (w 0xaf4342800302fa 0x64c09680310272 0xfbc03b86a70656 0xc3c1f687590a3e)) (q (w 0x18d41b38379027a 0xf4c27f816b0126 0xb3c1558284806b 0x11fc37286410cde) (w 0x3cc01a80ef04c6 0x5ac10380930c6a 0x1a9c1e984ff061e 0x1d6428f836700ee))))) (q (q (q (w 0x177c0ca403587da 0x147c28182c703f6 0xaac08c81dc824f 0x2fc1bd826f057a) (w 0xec31a80970182 0x3c003820d0316 0x44c02583d30652 0xe9c03b86a70d1e)) (q (w 0xc9a003c5f90842 0x18d403e814104d6 0x163c2ea807f0442 0xa0c19485e70bc6) (w 0x125c38e84c4801f 0x147c281800f0a7a 0x262007c04b053e 0x14f42f185d506da))) (q (w 0x3c38e84c5092e 0x19bc342835b000e 0x49c3558193053e 0x85c141804b028a) (w 0x1a9c1e9868f0bf2 0xf8c210836700ee 0x1d6428f850307de 0x3e1d3871307da))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,21104029974466313015501873017417662470),(1,9224362946984592973926),(3,19184495070912570388830454282407064652082808627225),(4,128657491853445),(5,633883637795520631413245476908),(6,139646365671449),(7,67405178171575337608454169),(8,128657491853459),(9,128657491853475),(10,1080981020705308821),(12,12885942296),(16,8080543201827740188716),(18,581896200885313200202848444512),(20,108314177724565),(22,589386341418282894916238396016171080187928),(23,170428463505415),(24,8707705475438841454636),(25,8560118005452542083204),(26,180359169669515255288475169426499312145891329896316953),(27,41709295278767198230446085903164350489),(28,132506789388390),(29,102815277228076),(30,1532675899670238717505035566955949180907751388019440746568),(31,846776789799190556),(32,38388006895662307666591773),(33,9445818464106941358256),(34,507614962566603453970093580332),(35,66498779238544706290884652),(36,112710479093804),(37,2576175535201395697160257873846278),(38,1823983139865886726),(39,32644797613770723155132457),(42,11678236816),(44,968374536876777616),(45,309521885859327508242703425577),(46,619043772456605861275753480294),(50,1753287),(54,515041394060995091872334577800),(55,852021),(56,42538541365128445169255276495719735332),(57,1130521716923482137),(58,74357940975869038209417318),(59,1031441426750742624),(60,12215083159),(61,12819259543),(65,4686036000205548462125),(66,974901),(67,4949504701422895359772427023614054),(68,11363442076524667445268),(70,40878243810334502204232458134778085405),(71,1130529414847176891),(72,75566866768464819942514851),(77,15237978994261218517047),(78,122060220588179),(80,100066162565266),(81,328071085971567516186164386290897806737453),(82,9003002016998486188183),(83,2398355985748178935833),(84,74357940948833146525524070),(85,89464348029142593159110664),(87,1736788),(89,1067481769849749549),(90,63309250210272081165105891651560382489),(91,1071974371340607590),(92,8043699253276222578732),(93,9113777069680456179756),(94,4685765761137155276832),(97,4686036000204541804589),(99,604179122256532828507451064364),(100,72846340952480183121256612),(102,95668317429856),(103,1612349146651205702),(104,6912663593),(106,9076766473646994014354),(108,1396168114978594847),(109,532377690184279263353227354132),(111,240),(113,1040488),(114,8377167544905018515577380977172533),(119,37782658398018768581427229),(120,74357608907455764484284594),(122,4612154448317998604333),(123,128657491853384),(124,55616823449457014810411052),(125,38388006895661207953637405),(126,55616823444911079018627096),(127,106113677910112),(128,38388006873147058308923428),(129,1387210943368503321),(130,106113677893728),(131,106113677795424),(133,1032479775680835256241600561188),(135,77380144857964063808102558),(136,117661971939401),(137,1474612),(138,75566940623001156505100451),(141,125358687707222),(142,309516445619311716127276900393),(144,5152341179579186842014680561762453),(145,11364032074464669016093),(146,132507057823788),(149,124829523920987906051104823),(150,99516876611628),(151,125905155678252),(153,99517145063468),(155,8523669528),(158,1098999269653364869),(159,604181237950540163048855994412),(160,117111746961541),(161,114912656744545),(162,4685765761687045447705),(163,77380144722825286446293093),(165,163424709428498568361369796612),(166,1711436585058664493),(167,9003038045797384233108),(169,92919941062758),(171,1085493416425209900),(172,128657491853511),(174,96218475946086),(175,100616522457190),(176,100617059360870),(177,819750800968704162),(178,9076667383459068944550),(180,15301681176),(181,1098999269787607188),(183,1966177),(184,126035128849273409797201961),(185,69218124444912921037054054),(187,74356833941526190629372050),(188,72844569857856033065599078),(189,72846340790327503502999688),(191,106115691405456),(192,124829523934498704933216311),(193,16107618408),(195,96218744381484),(196,609137532132848980885125005337),(198,132504104607788),(199,4888645092304410363104644838506592),(200,132504104607902),(201,132503030710316),(202,124524045456307010006327346),(203,73752408055763575509295125),(204,75566055071195379098968215),(205,130307430506541),(206,93998594453823910320685101),(207,17114341401),(208,106114550341728),(209,1032479775533247787902085439517),(210,106114751643692),(211,69825901027369),(212,77380144655277889642995872),(213,15705260236),(214,584378427639960483573290598444),(215,340323245448702532416702360933153328660505),(216,75566202622626670157643878),(217,1630311),(218,63473212966842433501781209536843579458),(219,77378373754336014710923415),(220,132503030800542),(221,11437512782895236112425),(222,16107995241),(223,75566940623001157109244051),(225,9224331419586164859049),(226,5071162014798296278138818981765149),(227,15369789542),(228,77380144857966262831267884),(229,11806479192865823367209),(231,15772442726),(232,11806479192864682483744),(233,19344621101943064459608070),(234,15302434957),(235,64383048355751810750029972),(236,15301787689),(239,9003096601385881092140),(240,140203907735654),(241,1715904447068413972),(244,12281896984),(245,9445818464105128927276),(246,11363757329598631878676),(248,74357940944346591341887670),(249,116559507161113),(250,819750800968704165),(254,9076870068534930620518),(255,9076870068534930358374),(263,75566866754954021261688934),(265,9408965510004294336608),(266,63143096698418958984124460934460145693),(270,619044377030187124733630783666),(271,1966292),(280,9003096604688443056292),(282,128657491853336),(284,9076870065234516426854),(285,9003038045797384093833),(287,4990076948269622526469250026332262),(291,9076626847213796245663),(292,16577388646),(298,9003038049646010867916),(299,140204578537635),(302,1062977070777671843),(303,128108473950310),(304,73752592523266993291493527),(305,38388006913682203868504096),(306,77380329122718077049823413),(307,1053968221517553861),(310,15301681193),(313,1053962173935091785),(314,106115557138476),(315,75566940623005555088785586),(316,106113677393948),(318,1396149973036736534),(319,6247586337651507305790175711739929),(320,132506788896870),(322,7010587006259187490918),(325,819752450236145826),(329,103915996815404),(330,106115556016156),(332,1736776),(333,1080989816798355602),(334,9408839397670125191322),(335,132507057627180),(337,132507057872940),(338,851282596235280429),(339,864795044787486765),(340,8412679115213833052197),(345,77078024070012401092280498),(346,7047258136),(347,16577650790),(349,1572928),(352,8560118005452542083221),(354,1099008615502201037),(359,37783433354935644885319712),(360,15301681255),(363,15301861479),(365,959366237305085976),(367,17114783846),(370,15235047526),(371,132507192090726),(373,73751596299991878120800404),(374,869299743725199456),(375,108312969625746),(376,869294787197820956),(378,8892199942722308997216),(383,9003002017000365244573),(384,1860053724232704050),(385,75566940622974765004636292),(386,140203773485158),(387,109412279795844),(388,116009349562500),(389,124805442584708),(391,9003002017000365400226),(392,102266795630643),(393,6778593333),(394,9003038045793223336068),(397,4685765761137155219481),(398,125358017388676),(400,132507191599206),(401,128106460668006),(402,11806479192865823236121),(407,129203489095812),(408,596758434229925211493939069024),(409,11275149415),(410,604187585586018543077418508493),(411,117110136389781),(413,9445818464106203160752),(414,563000534916046868),(416,1015905),(418,9003096601385545547820),(420,1376296),(421,1071984266945257574),(423,12913153249393756520478),(424,940942028866989159237881798692),(425,114912656490593),(426,6778593335),(427,6778429481),(428,9003096605238198829158),(429,132505178579040),(431,108314177724548),(432,132505178087520),(433,9076883580981200863334),(436,66499000721099919816310880),(439,9003074085041038983270),(440,1148536116775272544),(445,120960574849172),(449,121510329843740),(451,9076883580983482826854),(452,9076870068534930751590),(453,122060220809366),(456,77380476912861037133086816),(457,72846562344937561884270688),(459,1753185),(461,117659018788889),(464,950359038520238226),(470,131957302001709),(471,9445701354021337686112),(476,9224471030624857383014),(479,14362673192),(481,75566866754951270469378150),(482,117110136283164),(483,1736789),(486,1736728),(487,121510733455456),(489,121510330736736),(490,121510330343520),(491,1711436585125765173),(492,995415378645057633),(493,121510263226465),(494,995415378107793505),(495,995415378645057565),(496,75566940623002805772632166),(498,100616521982053),(499,122610245099616),(500,140202699612256),(501,122610244640864),(502,140202699579488),(503,122609976205408),(504,140202699120736),(506,9445732879216514170973),(507,122610379268192),(508,141302211256416),(509,122610378874976),(510,122609573568608),(511,121510061940832),(512,1153043565163184224),(513,999920077515260000),(514,1153043565162791008),(515,9445732885816805687392),(516,1153043564357484640),(517,1153042464845856864),(518,8523423785),(519,13134568228071808999492),(520,9002880403315805683860),(521,833265441161150488),(523,7859137233649222844564),(524,72844901930781154299084896),(525,72844901930778955745706080),(528,1736729),(529,141304358510688),(530,141303418986592),(531,141304358903904),(534,1148550411902967904),(535,1153043565162668128),(536,9445818455309573267552),(537,1769972933713297474),(540,117659824365620),(541,963859390498111561),(543,73753145912065761513717862),(545,120960574709908),(546,999917328870588571),(549,77078245480484180512456806),(586,9076761955202818711715),(680,1153061708313116862),(681,85),(687,1523770),(689,3383607),(693,3481897),(700,14228570166),(711,3547445),(714,1108003720128938134),(715,3383611),(716,89070240825416),(721,3547457),(726,9076653869361651851427),(735,3383655),(736,6778445865),(738,1053962173263806516),(751,3383679),(759,89070240825368),(760,128657491853436),(767,1053962173800874068),(794,1277980),(827,14362787959),(844,75566940582470409327886514),(855,17046683673),(879,97),(882,843877),(884,3449141),(885,11437841596249796960306),(887,3481957),(891,3121473),(894,1387177408666705940),(896,11363649245956488470569),(903,1711498158918287420),(904,1108007568553976006),(905,214),(908,128099816112168),(913,1148539965200285846),(914,1098999270056042644),(917,1396149973036736550),(920,11363757329598632009764),(921,9076626847213192241302),(926,852023),(940,2080894),(942,1490998),(943,1711437685778645052),(949,73753182904656193364762787),(956,8560320698775009304709),(974,10805747849),(980,131957100593356),(982,7046766616),(985,309517654655852345188011122724),(993,1711437685778513980),(995,1753173),(999,117658617004164),(1009,11806488200064876650521),(1011,212),(1021,9076766473646994014357),(1033,9003002016999425630355)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2423742,get4 s2423742 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2423742 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18d414480350d55 0x13fc162816b0126 0xf4c194800f0226 0xe9c389842106ce) (w 0x51c28d400f8d5a 0xebc20581910342 0x1a9c355835b084a 0xd9c03b83d30a06)) (q (w 0xe9c389819f0eb2 0x9340bc40358842 0x1b9408986410cde 0x17e402580ef04c6) (w 0x1a1c35580f30d1e 0xe9c03b86a7006a 0x1fe210871306ce 0x146402282250485))) (q (q (w 0x81c09682dd035a 0xc3c018816b014a 0xf4c195836709fe 0x17c034805101ba) (w 0x27400383068063 0x136c33786850e22 0x44c13081450636 0xa7c1a683170062)) (q (w 0x1a4031805f00fe 0xd6c20180dd0212 0xe9c1e987590d56 0x10841b3800f0716) (w 0x1a1c31a82890e26 0x84c3554007806a 0xf4c13084dd0063 0x1a1c1b3800f0716)))) (q (q (q (w 0x1c1b881b3006a 0x1163898421074e 0x81c1a5828508c1 0x109c2a18545014a) (w 0xde419c84010806 0x11427f830f0006 0xf4c00383710366 0x3c1c583a700ee)) (q (w 0x10841b380350d0e 0x24c0b540078e26 0x46405e404589fe 0x5740c38685022e) (w 0xc1c0d982e50076 0x14641af809d0e22 0x12414f866f069a 0x3b4066804b028a))) (q (q (w 0x10c420184270d5e 0x44c14186ab06b6 0x17e40038141008a 0x1dc35383d30d1e) (w 0x10843898367074e 0x1ab401a8687001e 0x1a1418d8686800f 0x3dc10e843f006e)) (q (w 0xfb41f381b30eb2 0x98431a809d0b2a 0xbfc01485990226 0x5ac09e8379061e) (w 0x10841b383a704aa 0x3e3898519000e 0xf9c3ac818901ed 0x1ab400383a707da))))) (q (q (q (q (w 0x108427d87130a32 0xd628c81888053 0x111c1f281b902e9 0x1d6400680e30c82) (w 0x9c00d86ab0426 0x1c4404f85990366 0xe9c014838b013a 0x1c4c28c86ad06ce)) (q (w 0x108427d86a709ba 0x111c1f281748037 0x64c00680e30c82 0x1aac10987590106) (w 0x6cc3568713074e 0xeec1c5871101c2 0x14641b383a707ce 0x44c35384dd0e26))) (q (q (w 0x7c015830d09fe 0xdec27d8007063a 0x6e210800f0036 0x1c4c1d3842d0d55) (w 0x7c0c48758803f 0x3c27d801b01ee 0x146435680070842 0xf407b400f8e26)) (q (w 0x6bc32086ab088e 0x6cc0af800d01c6 0x95426e80290e22 0x10841b383a7083a) (w 0x8343898519000e 0x6e356853b001e 0x3423c876b0c81 0x1ba422385d907ae)))) (q (q (q (w 0x23c34286fd00de 0x10540488379032e 0xe9c00d86a709f6 0x3c389842106ce) (w 0xb0200dc6ad0a76 0x1904223824d02a2 0x14ec356800d01c6 0x954007813102d6)) (q (w 0x6c08984ff000e 0xc200dc4210e26 0x1d641b882570366 0x10841d3800f0036) (w 0x29a007c0070e26 0xc15581130506 0xa7407b85290896 0x1c8c34381b300f2))) (q (q (w 0x67c28883ed06e2 0x1c4c2108367074e 0x3c3ae86ad000e 0x9e14181448037) (w 0xec02380b90b31 0x18d434281050042 0x9c4147827b051a 0x1664045837a8043)) (q (w 0xa5c27d8025063a 0xcc4320402585fe 0x111c22981bd08f2 0x13ec037875f0d4e) (w 0x1cc31a805d016a 0x9c34380210e26 0x3c3ae801b0eb2 0xe9c21080070d5a)))))) (q (q (q (q (q (w 0x13ec3534029839e 0x36c0c08197032a 0xae0fc850906ce 0x84406186990d4d) (w 0xadc01480250076 0x3dc03981f906ce 0x84015868506d2 0x6c3ac80270d0e)) (q (w 0x3c38986ad0eba 0x960038421074e 0x125c25081a100e1 0xe4c21280bb0232) (w 0xccc35584830462 0x5ac3fd806f088e 0x940d982d709f6 0xac342836901ee))) (q (q (w 0xe9c01386870042 0x1c389842106ce 0x6c3ac800f0eba 0x11141dd40218d5a) (w 0x69c38c402587ce 0xc35580250192 0x3c3ae83a700e6 0x4c420e801b0eb2)) (q (w 0x9541b3830f082a 0x1c010811309fe 0x972001c4210e26 0xb3c28d8479088e) (w 0x1a1c15880f30512 0x95418786350006 0x8408984ff008a 0x142400d87590a3e)))) (q (q (q (w 0x10841b3800f0eba 0xe35680070e26 0xac43e186f70649 0x1ec225400f8512) (w 0x1c8c29482b30366 0xd9c28883ed06e2 0x82c078401b89f6 0x168c28c87e30d0a)) (q (w 0x1f0c00785dd0cde 0xa241b3801b0eb2 0x3c01a866e8037 0x3dc1ea86350036) (w 0xc1de8007079e 0xe9c21087130d5a 0x3c00f8758801f 0xc00383cf01ee))) (q (q (w 0x1a12007c3a70842 0xf0c102875d0256 0x17742c7827f0226 0xd9c0e282150ba6) (w 0xf3c07b83bd0e26 0xc1ea8635000e 0x1d6428183a70842 0x1ab40078687033e)) (q (w 0x13c427181f709ea 0xbdc15281a48037 0x80c105823d05f6 0xfbc1fd83f900f6) (w 0x6cc388838f03e2 0x1c4c1b384e30036 0xe9c210800307aa 0x1d6200dc00f0d0e))))) (q (q (q (q (w 0x3c343819f05ae 0x484094823e803f 0x44c320825103ae 0x17742c78103001a) (w 0xd9c00f821500ea 0x3dc1de86ad0e26 0xf5431a8007079e 0x1d641d384210006)) (q (w 0x6c0078687033e 0x1f0c0f1875c8037 0x44c040828f011a 0xd9c00d84ff06ee) (w 0x18d41de86ad0e26 0xe9c210800307aa 0x3c343819f0eb2 0x6c16b82b68037))) (q (q (w 0x1a1c0cf87590e26 0x8c4355401b801e 0x1ab400686410276 0x13ec0078687033e) (w 0xc1e780f70036 0x3600383a70842 0x19bc0fb8519035d 0x14bc2c781ed0436)) (q (w 0xcf43e186850bba 0x340898081051e 0x3c343819f0eb2 0xf3c1ea80f70c6a) (w 0x1c3568003077a 0xe9c210871306ce 0x1c3a003c61d0007 0x361a28359051a)))) (q (q (q (w 0xd8402a83eb0809 0x68413383cf031e 0x13ec1b7832105ce 0xbb417a400f884a) (w 0x6e12584250352 0x31a00fc0d30c69 0x8627f837d0886 0x1d62012c50903b1)) (q (w 0xea4001402787da 0x14940fd83008007 0x109c3ac4029810a 0xc615682368057) (w 0xd627d832b0669 0x80c0b281b70489 0x83c03240378496 0xf61f487588077))) (q (q (w 0x70a022c2030509 0x13fc187404789de 0x12e12781728093 0x6fa02ec24b04c9) (w 0xa3407a405f8a62 0x1a627f813e80c7 0x472018c2010061 0xe4043406f851a)) (q (w 0x1ce296875880e3 0x1d6203ac5130eb1 0x14a43ac40778a22 0x1ee295875880f3) (w 0x1d6203fc2df0eb1 0x15643ac40818a8a 0x21e16987588107 0x1d62045c1e10eb1))))))) (q (q (q (q (q (q (w 0x129c3ac408d893e 0x2461648758811f 0x1d62049c2c30eb1 0xb643ac409787e6) (w 0x27616587588133 0x1d6204fc2cd0eb1 0xc143ac40a585aa 0x2d62118758814f)) (q (w 0x1d6205cc3f10eb1 0x15343ac40bb8aa2 0x2fe2a78758817b 0xb82060c54b0eb1) (w 0xa8431a40c38a76 0x33614b8634818f 0x18d2069c2930c69 0x3141ed40cb8196))) (q (q (w 0x376062810881b7 0xa9a070c0c507b9 0x23c05e40c5818a 0x3be15181c881db) (w 0x30411c802700c9 0xe2a078c1cf014e 0x452079c367004e 0x3a40cc40f585ca)) (q (w 0x3d41ba82ea81d3 0x1f1a081c20709fe 0x40c05783d9004e 0x2741d881f502c6) (w 0x20c03f80bd0182 0x2cc13a41058116 0xfdc1fd84c705f2 0xa2c04e80bb074a)))) (q (q (q (w 0x1e400980f702c6 0x22c041810500f6 0x25c1cb41058072 0x64404f80bb0172) (w 0x22c04181050676 0x7f404b8064820b 0xa2c04f82e50176 0x22c041807f0322)) (q (w 0x4260ac81fc812f 0x1fc276807b00f2 0x58c08183d8822b 0x2741d883f703ea) (w 0x132408a80bd0182 0x22c08280970676 0x1f9a04bc07f0106 0x81c0fe80650362))) (q (q (w 0xffc17c410385ca 0x4161ef83d9018e 0x132417c835307fd 0x73c01d8386822f) (w 0xffc17d822304ee 0x13fc08b80c701c2 0x58c02881c1020a 0x58a070c4c90206)) (q (w 0x13fc1e780f50286 0x40e07083b30992 0x32c17e822901e9 0x144030806b02c6) (w 0x132406d80c706a6 0x40c07083b3076e 0xb941c6838880a3 0x704061816301ce))))) (q (q (q (q (w 0xf840cd406182fe 0xbec13a82270446 0xffc1b0806105f2 0x3841d883b300a2) (w 0x14626484c3012e 0x1f3a030c2b70e25 0x1ae00980090022 0x25e03a8091017d)) (q (w 0x2ea043c0870189 0x1fc08440bf811e 0x30e01581150722 0x2f41fb80eb021d) (w 0x316140807f0182 0x15604f809d00a9 0x32e13c80c705f9 0x22a06dc39f015d))) (q (q (w 0x9d400d40d181a2 0xd1c1e781aa8037 0x352070c7e708d2 0xc240ac806b056e) (w 0xf3c00980090022 0xe40fe406b868e 0x1ac00d82490166 0x56400980110616)) (q (w 0xf3c07083470012 0x684036841a8037 0xe1c0b084bd0976 0x74011806502ee) (w 0xdac05b822f0606 0x9241e181b106ea 0x13fc070824b0406 0x7600d846b08da)))) (q (q (q (w 0x14c05085950e25 0x81c0d887128047 0xd8c140802302c6 0x6c235846d070e) (w 0x38c0784023803a 0x11b421284470646 0x142029c0230036 0x9440bd40518516)) (q (w 0x25411d814f00a2 0x1941b380f5065e 0x14c0ff84ff084a 0x120c07083470046) (w 0x7400d846b08da 0x18427c401d80c2 0x82423584ff06d6 0x6e00d846d003a))) (q (q (w 0x2fc0d0401d8fce 0x312011c42507f6 0xe6428d864105a2 0x11a4236802b0a0e) (w 0x191401380c080a3 0x14e01580c500fe 0x14c28282d10a35 0x146234846d00a2)) (q (w 0x14e01380770e21 0x1461a380510165 0x4407b80530875 0xa8c0ac80090026) (w 0xf3c1a380510013 0xf3c1a380088023 0x4e1cc86a68013 0x6c32e40518dca)))))) (q (q (q (q (q (w 0x16840e583990d0e 0xaac009806f0346 0xef4028807f017a 0xe0c008826d0056) (w 0x24059846908da 0x72c3454013868e 0x42c33085a1003a 0xaac15486c70f66)) (q (w 0x1fc06080bd004e 0x11b40158479077a 0x6e1a380b308d2 0x6c0d980530235) (w 0xe0c00482910026 0x302004c01104da 0x1b32008c02700ee 0x11b423480110732))) (q (q (w 0xf3c00486ad0be2 0x36c004c02b068e 0x2ba004c0090532 0x14c1394013879e) (w 0xd1c00985ff0037 0xf3c07b40138906 0x154c009801d8d42 0x120c1a3808b0366)) (q (w 0x4408840138012 0x4c01583b5079e 0xd1c0048483003a 0x17fc0ac801a8027) (w 0x24241801d0026 0x8a004c553068e 0x2f2009c1a1013a 0x1f9a00dc0750132)))) (q (q (q (w 0xc00c401d879e 0x14600181688047 0xc02884830469 0xd1c00e800901c6) (w 0x1600283148013 0x8200ec1d5003d 0x7e1e280d30706 0x53c1b383a1077d)) (q (w 0x2f2002c4ff000a 0xeb2010c08b0106 0x33c04540518012 0x14c05d831f092e) (w 0x82035c02b004e 0x1fc0458055022a 0x24403a80bc8043 0x2ec013843880db))) (q (q (w 0xea4353406f8cba 0x26412140778c52 0x24403a80368107 0x10c1b08020806f) (w 0x1a2010c08b0992 0x761e28383003a 0x10e17c83fd098d 0x1a62038009098d)) (q (w 0x69204ac03d012d 0x28617b8099813e 0x1062010c0b50041 0xa0401040b3819a) (w 0x294076402183de 0xb4174407380e6 0x17741a8402d8b46 0x47c0e6802d0b7a))))) (q (q (q (q (w 0x7a428d402d850e 0x170405bc579014b 0x2fe22983730746 0x30603b83570225) (w 0x302062c0030c5d 0x1dc05f80af003e 0x744056816c803f 0xb40b885a10afa)) (q (w 0x3140e68453023e 0xd2403b801f0576 0x1e40468010803f 0x101421780dc8023) (w 0x6ac03d83cf01d2 0x3cc1b384310022 0x9405b402d804e 0x2bc1d1807708a6))) (q (q (w 0xb433b851a804b 0x292056c4530306 0x2b4001807708a6 0x9603b801f004a) (w 0x94052c02b01bd 0x37c016839a804b 0x9400f860d03e6 0x11ec207401f814a)) (q (w 0x1d40aa8082804b 0x3cc375806a805b 0xd5430e406b8a12 0xc4c30e408380ee) (w 0x102404083b8814b 0x3e43ce80670366 0x91c013805300b2 0x5442d68733092a)))) (q (q (q (w 0x11c20b802d066e 0x13fc099824d0406 0xb603a80a50c22 0x184c01682b500c5) (w 0x7c3f3862f0106 0x1420b404780ee 0x163088167078a 0x6cc11680870089)) (q (w 0xdcc1c2805301fa 0x116101824d09fe 0x1402283990c49 0x1dc3f3802d0c3a) (w 0x184c00f80470c22 0xbf2002c0030106 0x2d4129800b0132 0x1413c8295003a))) (q (q (w 0x69412982fc8017 0x9e411980b5013e 0x63410f401d852a 0x2d400e801f85f2) (w 0x8cc005829504f2 0xf411a401d800a 0xd840f580ef00d2 0x69410f80d1005b)) (q (w 0x2d413c809f00aa 0x2d414a8279003e 0x104c05080ca803f 0x2c14a801d003e) (w 0x1405a82e304f2 0xf42e2400b8466 0xd840f580ef00d2 0x189200ec66501a2)))))))) (q (q (q (q (q (q (w 0x23c1ca80bb004e 0x2d40d086230c5a 0x61400b8024803f 0x52c0e985830156) (w 0x2c406b810d009a 0xbc395827d0376 0x15ac377825b04b2 0x149401485630b2e)) (q (w 0x48c2af85870b1a 0x41c00e828f03f2 0x27c02a81a500ae 0x2d417182ab0126) (w 0x1ba00bc4530a12 0x7605a866501a2 0x7e4316806b0e25 0x1c042c385bf0ac6))) (q (q (w 0xf3400b801d051e 0x183403b800b000a 0x27c01680548017 0x5e0c680b505f2) (w 0xf4151829f0469 0x68404e80bb0086 0x18b4068818d002e 0x2c13a860d016a)) (q (w 0x29c05e400b800a 0x18ba00bc07f00f2 0x144205400b8016 0x3440c88361098e) (w 0x27c02a81070c5a 0x2e0058005016a 0x2ec00ec0270e25 0x2d4005862d01a2)))) (q (q (q (w 0x8d2005c60d000a 0x234311807b07a6 0x2ec2a98097080a 0x2d4048862d003a) (w 0xd0c0e44025800a 0x1e41fe8379046a 0x2ec26e84ef00f6 0x7c009808f00da)) (q (w 0x18b401280ff0342 0x1405a86130122 0x74202401f8016 0x7ec02780a2803b) (w 0x2ec30a8079004e 0x64404780730036 0xef400e80ff0342 0x11fc05a828d0f66))) (q (q (w 0x24403a811f08a6 0x16a00ec60d0c5a 0x2ec04584b907ea 0x2d417d81910172) (w 0xf240248622804b 0x5840ad84ef00b6 0x684009808f0036 0x9c430a8525004a)) (q (w 0xdc02e8165018e 0x18b400e86110496 0x183430980750122 0x2c00280b500ee) (w 0x2e001862f003e 0x1c4c00180530c45 0x84009c5530366 0x16002800b01be))))) (q (q (q (q (w 0x12005c1e90c25 0x142400540058dbe 0x114407180048017 0x1603b80030c3a) (w 0x4940c6800f0985 0x3e00284250072 0xd404583870185 0x1403f81c70072)) (q (w 0x45401d81fc8037 0x13ec01c808b006a 0x76002807f038e 0x8ba00fc4570e79) (w 0x54c16d85ef0412 0x1de409d82510066 0x140e384fb04be 0x7e00f860c8043))) (q (q (w 0xc309861d0042 0x55c31640218226 0x6740184025800a 0x8140a48615055a) (w 0x22c00e81ff03ee 0x1fc012862d0072 0x6430b86130016 0x44c0108005038e)) (q (w 0x2e001862f0006 0x14124824f0151 0x2d403d80948043 0xc3d6851a804b) (w 0x1402583490a06 0xa627d8004804f 0x12016c1250009 0x99c002402f8856)))) (q (q (q (w 0xce1ac80048063 0x1201bc0390009 0x71c00240398536 0xf612f80048077) (w 0x12021c0710009 0x77c00240458192 0x1260978004808f 0x12025c3450009)) (q (w 0x340024035806a 0x2c0138112800b 0xf4c4098038801b 0xa400a87a90822) (w 0x2d401280170062 0x80c122801d02de 0x2440b2815f0496 0x2c089800d0492))) (q (q (w 0x8c00e80de801b 0x2c089800d0406 0x17a400086148017 0x3ec14a803f074e) (w 0xc2000c2e30622 0x464000804300be 0xbbc10b8047001e 0xdc01d802d005e)) (q (w 0x184014804b0092 0x37c005800f0682 0xe0c03e816a8003 0x163c0fc83a50436) (w 0x1774389875d000e 0x3614680290ebe 0x3423c803301bd 0x1f4044400d8052)))))) (q (q (q (w 0x17742c7875d0e4a 0x1401980450012 0x147c01d8029006e 0x2c00686df01be) (w 0x9e405940058002 0xe9415586150c1a 0xd9c072809b08ae 0xc389875d000e)) (q (w 0xbc410c858701c6 0x1e14680df0a3e 0x16cc06c8385069d 0x53421981b50e26) (w 0xf042b185df0bb2 0x4042c386e90796 0x2140fc87310082 0x1c3ae828d0a3e))) (q (q (w 0x400580050232 0x1872000c023018a 0x192002c003003e 0xac00d80c30022) (w 0x1e01d80350116 0x1d74002803d01be 0x1862000c0010dbe 0x1872000c0010006)) (q (w 0x64010860d081a 0x600080290006 0x18b401b86df000d 0x2bc000c0010006) (w 0x4da000c001078e 0x2001c0010006 0x36f80030026 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h64 h76 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2423742 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1248 57),(R Z2482 u108 108),Z3924⟩,⟨Z452,Z1512,(R Z2776 u56 56),(R Z4048 u126 126)⟩,⟨Z798,(R u37 (R u1 Z1677 1) 37),Z2999,Z798⟩,⟨Z1028,Z2168,Z3515,Z1028⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1314 u28 28) u58 58),(R Z2562 u58 58),(R Z3950 u76 76)⟩,⟨(R Z540 u76 76),Z1538,Z2836,(R Z4105 u100 100)⟩,⟨Z878,(R Z1813 u100 100),(R u57 Z3110 57),Z878⟩,⟨Z1121,(R u44 Z2238 44),Z3615,Z1121⟩⟩,⟨⟨Z287,Z1384,Z2644,(R Z3987 u100 100)⟩,⟨(R Z647 u69 69),Z1582,Z2906,Z4132⟩,⟨Z908,(R u101 Z1936 101),(R Z3234 u64 64),Z908⟩,⟨(R u71 Z1172 71),Z2339,Z3810,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1487,(R (R Z2699 u100 100) u124 124),Z4026⟩,⟨(R u71 Z742 71),Z1605,(R u121 Z2933 121),(R u71 Z742 71)⟩,⟨Z961,Z2057,Z3321,Z961⟩,⟨Z1219,(R Z2381 u126 126),Z3881,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),(R Z2486 u108 108),Z3938⟩,⟨Z472,Z1516,Z2791,Z4070⟩,⟨(R Z805 u76 76),(R u101 (R u65 Z1703 65) 101),(R u60 (R u57 Z3003 57) 60),(R Z805 u76 76)⟩,⟨Z1051,(R Z2217 u108 108),Z3564,Z1051⟩⟩,⟨⟨(R u65 Z70 65),Z1330,(R Z2567 u58 58),(R Z3954 u76 76)⟩,⟨(R u44 Z553 44),(R Z1551 u126 126),Z2843,(R Z4109 u100 100)⟩,⟨Z892,(R u101 Z1891 101),(R u121 Z3142 121),Z892⟩,⟨Z1126,(R u60 (R u44 Z2243 44) 60),Z3663,Z1126⟩⟩,⟨⟨Z293,Z1393,(R u60 Z2649 60),Z3994⟩,⟨Z685,Z1586,Z2910,Z4142⟩,⟨Z917,(R u101 Z1940 101),Z3257,Z917⟩,⟨Z1184,Z2348,Z3833,Z1184⟩⟩,⟨⟨(R u71 Z368 71),Z1496,(R u101 Z2729 101),Z4035⟩,⟨(R u71 Z749 71),(R (R Z1632 u28 28) u64 64),(R u121 Z2937 121),(R u71 Z749 71)⟩,⟨Z971,(R u121 Z2096 121),Z3333,Z971⟩,⟨Z1223,Z2411,(R Z3895 u76 76),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1279 121),(R u121 Z2516 121),(R Z3942 u76 76)⟩,⟨Z484,Z1520,(R Z2801 u126 126),(R Z4080 u100 100)⟩,⟨(R u65 Z843 65),Z1726,(R u121 Z3037 121),(R u65 Z843 65)⟩,⟨Z1067,(R Z2221 u108 108),Z3572,Z1067⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1339,Z2592,(R Z3959 u76 76)⟩,⟨Z605,Z1560,Z2857,Z4115⟩,⟨Z899,(R u101 Z1901 101),(R u121 Z3150 121),Z899⟩,⟨(R u7 Z1145 7),(R u101 Z2304 101),Z3746,(R u7 Z1145 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1431,(R u60 Z2661 60),Z4000⟩,⟨Z703,Z1591,(R u57 Z2922 57),Z4153⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z3261,Z945⟩,⟨Z1199,Z2359,Z3868,Z1199⟩⟩,⟨⟨(R u1 Z398 1),Z1500,(R u101 Z2740 101),Z4039⟩,⟨Z764,Z1639,(R u121 Z2941 121),Z764⟩,⟨Z1017,(R u121 Z2109 121),Z3384,Z1017⟩,⟨Z1227,Z2418,Z3904,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u28 28) u58 58),(R u121 Z2529 121),(R Z3946 u76 76)⟩,⟨(R Z490 u76 76),Z1531,Z2817,(R Z4096 u56 56)⟩,⟨Z864,Z1758,(R u121 Z3041 121),Z864⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2231 44) 60),Z3591,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1364 u28 28),Z2630,Z3981⟩,⟨Z631,Z1566,Z2895,(R Z4124 u56 56)⟩,⟨Z904,(R u101 Z1932 101),(R Z3183 u58 58),Z904⟩,⟨(R u71 Z1163 71),(R u101 Z2317 101),Z3778,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z339 7),Z1469,Z2674,Z4017⟩,⟨(R u7 Z723 7),Z1597,(R (R u57 Z2929 57) u58 58),Z4161⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z3299,Z952⟩,⟨Z1212,(R Z2376 u126 126),Z3876,Z1212⟩⟩,⟨⟨(R u65 Z424 65),Z1506,Z2753,Z4043⟩,⟨Z780,Z1656,(R u121 Z2945 121),Z780⟩,⟨Z1021,(R Z2164 u108 108),Z3469,Z1021⟩,⟨(R u57 Z1239 57),Z2464,(R Z3915 u100 100),(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),(R Z2483 u108 108),Z3930⟩,⟨Z454,Z1513,Z2780,Z4049⟩,⟨Z799,(R u37 (R u1 Z1678 1) 37),(R u60 (R u57 Z3000 57) 60),Z799⟩,⟨Z1032,(R Z2169 u108 108),Z3524,Z1032⟩⟩,⟨⟨(R u65 Z67 65),Z1315,(R Z2563 u58 58),(R Z3951 u76 76)⟩,⟨(R Z541 u76 76),Z1540,Z2837,(R Z4106 u100 100)⟩,⟨Z879,(R Z1814 u100 100),(R u57 Z3111 57),Z879⟩,⟨Z1123,(R u60 (R u44 Z2239 44) 60),Z3619,Z1123⟩⟩,⟨⟨Z288,Z1389,Z2645,Z3990⟩,⟨(R Z651 u69 69),Z1583,Z2907,Z4135⟩,⟨Z910,(R u101 Z1937 101),Z3239,Z910⟩,⟨(R u71 Z1175 71),Z2341,Z3820,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1489,Z2700,Z4028⟩,⟨(R u71 Z745 71),Z1606,(R u121 Z2934 121),(R u71 Z745 71)⟩,⟨Z964,(R Z2059 u100 100),Z3322,Z964⟩,⟨Z1220,Z2382,Z3882,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),(R Z2487 u108 108),(R Z3939 u76 76)⟩,⟨Z473,Z1517,Z2792,Z4071⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1704 65) 101),(R u57 Z3012 57),(R u1 Z814 1)⟩,⟨Z1054,(R Z2218 u108 108),Z3566,Z1054⟩⟩,⟨⟨(R u65 Z71 65),Z1331,Z2588,(R Z3955 u76 76)⟩,⟨(R u44 Z559 44),Z1553,Z2850,(R (R Z4110 u56 56) u100 100)⟩,⟨Z894,(R u101 Z1892 101),(R u121 Z3143 121),Z894⟩,⟨Z1127,Z2276,Z3665,Z1127⟩⟩,⟨⟨(R Z296 u69 69),Z1421,Z2651,(R Z3995 u56 56)⟩,⟨Z699,Z1588,Z2911,(R Z4143 u56 56)⟩,⟨Z919,(R u101 Z1941 101),Z3258,Z919⟩,⟨Z1187,Z2349,Z3854,Z1187⟩⟩,⟨⟨(R u71 Z369 71),Z1497,(R u101 Z2732 101),Z4036⟩,⟨(R u71 Z751 71),Z1633,(R u121 Z2938 121),(R u71 Z751 71)⟩,⟨(R Z992 u28 28),(R u121 Z2100 121),Z3335,(R Z992 u28 28)⟩,⟨Z1224,Z2412,(R Z3896 u76 76),Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z1280 121),(R u121 Z2519 121),(R Z3943 u76 76)⟩,⟨Z485,Z1527,(R Z2804 u126 126),Z4086⟩,⟨(R u65 Z849 65),Z1728,(R u121 Z3038 121),(R u65 Z849 65)⟩,⟨(R Z1072 u69 69),Z2222,Z3574,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1341,Z2594,Z3963⟩,⟨Z611,Z1562,Z2858,Z4117⟩,⟨Z901,(R u101 (R Z1904 u69 69) 101),(R Z3155 u126 126),Z901⟩,⟨(R u7 Z1146 7),(R u101 Z2307 101),Z3752,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1444 u76 76) u124 124),(R u60 Z2662 60),Z4004⟩,⟨Z704,Z1592,(R u57 Z2923 57),(R Z4154 u56 56)⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z3262,Z947⟩,⟨(R Z1206 u56 56),Z2366,Z3873,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z1501,(R u101 Z2742 101),Z4040⟩,⟨Z770,Z1653,(R u121 Z2942 121),Z770⟩,⟨Z1018,Z2117,Z3385,Z1018⟩,⟨Z1228,Z2427,Z3905,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1311 u28 28) u58 58),(R u121 Z2532 121),(R Z3947 u76 76)⟩,⟨Z493,Z1532,(R Z2829 u56 56),(R Z4100 u126 126)⟩,⟨Z866,(R Z1760 u100 100),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z866⟩,⟨Z1076,(R u60 (R u44 Z2233 44) 60),Z3593,Z1076⟩⟩,⟨⟨Z161,(R Z1366 u28 28),Z2641,Z3982⟩,⟨Z635,Z1568,Z2897,(R Z4125 u56 56)⟩,⟨Z905,(R u101 Z1933 101),Z3211,Z905⟩,⟨(R u71 Z1167 71),Z2325,Z3780,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z342 7),Z1470,Z2677,Z4021⟩,⟨(R u7 Z725 7),Z1598,(R u121 Z2930 121),(R (R Z4163 u56 56) u126 126)⟩,⟨Z954,Z2051,Z3300,Z954⟩,⟨Z1213,(R Z2378 u126 126),Z3877,Z1213⟩⟩,⟨⟨(R u65 Z427 65),Z1507,Z2758,Z4044⟩,⟨Z787,Z1657,(R u121 Z2980 121),Z787⟩,⟨Z1022,(R Z2165 u108 108),Z3508,Z1022⟩,⟨(R u57 Z1242 57),Z2465,(R Z3916 u100 100),(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),(R Z2484 u108 108),(R Z3932 u56 56)⟩,⟨Z456,Z1514,Z2783,(R Z4053 u100 100)⟩,⟨Z800,(R u101 (R u65 Z1692 65) 101),(R u60 (R u57 Z3001 57) 60),Z800⟩,⟨(R Z1046 u5 5),Z2170,Z3550,(R Z1046 u5 5)⟩⟩,⟨⟨(R u65 Z68 65),Z1326,(R Z2565 u58 58),(R Z3952 u76 76)⟩,⟨(R Z544 u76 76),Z1543,Z2839,(R Z4107 u100 100)⟩,⟨Z882,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57),Z882⟩,⟨Z1124,(R u60 (R u44 Z2240 44) 60),Z3620,Z1124⟩⟩,⟨⟨Z289,Z1390,Z2646,Z3991⟩,⟨Z652,Z1584,Z2908,(R Z4136 u56 56)⟩,⟨Z911,(R u101 Z1938 101),Z3241,Z911⟩,⟨Z1177,Z2343,Z3824,Z1177⟩⟩,⟨⟨(R u71 Z366 71),Z1494,(R u37 Z2710 37),(R Z4030 u56 56)⟩,⟨(R u71 Z746 71),(R (R Z1628 u28 28) u64 64),(R u121 Z2935 121),(R u71 Z746 71)⟩,⟨Z968,(R Z2060 u100 100),Z3324,Z968⟩,⟨Z1221,Z2404,Z3883,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1276 121),(R u57 Z2490 57),(R Z3940 u76 76)⟩,⟨Z476,Z1518,Z2795,(R Z4075 u56 56)⟩,⟨(R u1 Z823 1),Z1712,(R u57 Z3014 57),(R u1 Z823 1)⟩,⟨Z1058,(R Z2219 u108 108),Z3568,Z1058⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1336,Z2589,(R (R Z3956 u56 56) u76 76)⟩,⟨(R u44 Z564 44),Z1554,Z2853,(R (R Z4112 u100 100) u126 126)⟩,⟨Z895,(R u101 Z1898 101),(R u121 Z3144 121),Z895⟩,⟨Z1128,(R u37 Z2278 37),Z3666,Z1128⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1422,(R u60 Z2655 60),(R Z3997 u126 126)⟩,⟨Z701,Z1589,(R u57 Z2919 57),(R Z4145 u126 126)⟩,⟨Z922,Z1957,Z3259,Z922⟩,⟨Z1193,Z2351,Z3861,Z1193⟩⟩,⟨⟨Z386,Z1498,(R u101 Z2734 101),Z4037⟩,⟨Z758,Z1634,(R u121 Z2939 121),Z758⟩,⟨(R Z996 u28 28),(R u121 Z2102 121),Z3339,(R Z996 u28 28)⟩,⟨Z1225,Z2414,Z3900,Z1225⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1282,(R u121 Z2523 121),(R Z3944 u76 76)⟩,⟨Z486,Z1528,(R Z2805 u126 126),Z4088⟩,⟨(R u65 Z851 65),Z1755,(R u121 Z3039 121),(R u65 Z851 65)⟩,⟨(R Z1073 u69 69),(R u60 (R u44 Z2226 44) 60),Z3579,(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1362 u28 28),Z2615,(R Z3968 u100 100)⟩,⟨(R Z621 u5 5),Z1563,Z2887,Z4119⟩,⟨Z902,(R u37 Z1910 37),(R (R Z3180 u58 58) u64 64),Z902⟩,⟨(R u7 Z1149 7),(R u101 Z2310 101),Z3756,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1445 u76 76) u124 124),Z2663,(R Z4005 u100 100)⟩,⟨(R u7 Z713 7),Z1594,(R u57 Z2925 57),(R Z4156 u126 126)⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z3263,Z948⟩,⟨Z1209,Z2368,Z3874,Z1209⟩⟩,⟨⟨(R u65 Z418 65),Z1503,(R u101 Z2746 101),Z4041⟩,⟨Z772,Z1654,(R u121 Z2943 121),Z772⟩,⟨Z1019,Z2150,Z3388,Z1019⟩,⟨Z1233,Z2435,Z3906,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1312 u28 28) u58 58),Z2541,(R (R Z3948 u76 76) u100 100)⟩,⟨Z535,Z1534,Z2833,(R Z4103 u100 100)⟩,⟨Z875,(R Z1761 u100 100),Z3105,Z875⟩,⟨Z1080,(R u60 (R u44 Z2235 44) 60),Z3613,Z1080⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1370,Z2642,Z3984⟩,⟨Z644,Z1580,Z2898,(R Z4129 u126 126)⟩,⟨Z906,(R u101 Z1934 101),(R Z3232 u64 64),Z906⟩,⟨(R u71 Z1169 71),Z2329,Z3783,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1472,Z2680,(R Z4022 u100 100)⟩,⟨(R u71 Z736 71),Z1603,(R u121 Z2931 121),(R Z4164 u56 56)⟩,⟨Z956,Z2052,Z3310,Z956⟩,⟨Z1215,(R Z2379 u126 126),Z3879,Z1215⟩⟩,⟨⟨Z440,Z1509,Z2762,Z4045⟩,⟨Z788,Z1658,(R u121 Z2981 121),Z788⟩,⟨Z1023,(R Z2166 u108 108),Z3509,Z1023⟩,⟨(R u57 Z1244 57),Z2470,Z3920,(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1270 121),Z2485,(R Z3936 u126 126)⟩,⟨Z457,Z1515,Z2786,(R Z4067 u100 100)⟩,⟨Z804,(R u101 (R u65 Z1698 65) 101),(R u60 (R u57 Z3002 57) 60),Z804⟩,⟨Z1050,(R u44 Z2177 44),Z3563,Z1050⟩⟩,⟨⟨(R u65 Z69 65),Z1327,(R Z2566 u58 58),(R Z3953 u76 76)⟩,⟨(R u44 Z550 44),(R Z1550 u126 126),Z2841,(R Z4108 u100 100)⟩,⟨Z891,(R u101 Z1890 101),(R u57 Z3118 57),Z891⟩,⟨Z1125,(R u60 (R u44 Z2242 44) 60),Z3661,Z1125⟩⟩,⟨⟨Z290,Z1391,Z2647,Z3992⟩,⟨Z683,Z1585,Z2909,Z4141⟩,⟨Z914,(R u101 Z1939 101),Z3253,Z914⟩,⟨Z1182,Z2345,Z3830,Z1182⟩⟩,⟨⟨(R u71 Z367 71),Z1495,(R u37 Z2716 37),Z4034⟩,⟨(R u71 Z748 71),(R (R Z1629 u28 28) u64 64),(R u121 Z2936 121),(R u71 Z748 71)⟩,⟨Z970,(R u121 Z2093 121),Z3325,Z970⟩,⟨Z1222,Z2409,Z3886,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1277 121),(R u57 Z2493 57),(R Z3941 u76 76)⟩,⟨Z483,Z1519,Z2798,(R Z4079 u100 100)⟩,⟨(R u65 Z840 65),Z1724,(R u121 Z3036 121),(R u65 Z840 65)⟩,⟨Z1064,(R Z2220 u108 108),Z3570,Z1064⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1338,Z2591,(R (R Z3958 u76 76) u126 126)⟩,⟨Z599,Z1557,Z2856,(R Z4113 u100 100)⟩,⟨Z897,(R u101 Z1899 101),(R u121 Z3149 121),Z897⟩,⟨(R u7 Z1139 7),(R u37 Z2285 37),Z3670,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1425,(R u60 Z2656 60),Z3998⟩,⟨Z702,Z1590,(R u57 Z2920 57),(R Z4149 u56 56)⟩,⟨Z926,(R u37 (R u7 Z1973 7) 37),Z3260,Z926⟩,⟨Z1196,Z2356,Z3866,Z1196⟩⟩,⟨⟨(R u1 Z389 1),Z1499,(R u101 Z2736 101),(R Z4038 u100 100)⟩,⟨Z761,Z1637,(R u121 Z2940 121),Z761⟩,⟨Z1004,(R u121 Z2106 121),Z3382,Z1004⟩,⟨Z1226,Z2415,Z3902,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1288,(R u121 Z2525 121),(R Z3945 u76 76)⟩,⟨(R Z487 u76 76),Z1529,Z2806,(R Z4095 u56 56)⟩,⟨Z859,Z1756,(R u121 Z3040 121),Z859⟩,⟨(R Z1074 u69 69),(R u60 (R u44 Z2229 44) 60),Z3589,(R Z1074 u69 69)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1363 u28 28),Z2627,Z3980⟩,⟨Z628,Z1564,Z2892,Z4123⟩,⟨Z903,(R u37 Z1913 37),(R (R Z3181 u58 58) u64 64),Z903⟩,⟨(R u71 Z1161 71),(R u101 Z2311 101),Z3776,(R u71 Z1161 71)⟩⟩,⟨⟨Z334,(R (R Z1446 u76 76) u124 124),(R u60 Z2667 60),Z4009⟩,⟨(R u7 Z716 7),Z1595,(R u57 Z2927 57),(R Z4158 u56 56)⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z3298,Z950⟩,⟨Z1210,Z2373,Z3875,Z1210⟩⟩,⟨⟨(R u65 Z421 65),Z1504,Z2748,Z4042⟩,⟨Z775,Z1655,(R u121 Z2944 121),Z775⟩,⟨Z1020,Z2162,Z3449,Z1020⟩,⟨Z1235,Z2463,Z3914,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1313 u58 58),Z2554,(R Z3949 u76 76)⟩,⟨Z538,Z1537,Z2834,(R Z4104 u100 100)⟩,⟨Z877,Z1765,(R u57 Z3106 57),Z877⟩,⟨Z1115,(R u60 (R u44 Z2237 44) 60),Z3614,Z1115⟩⟩,⟨⟨Z284,Z1379,Z2643,Z3986⟩,⟨(R Z646 u69 69),Z1581,Z2903,Z4131⟩,⟨Z907,(R u101 Z1935 101),(R Z3233 u64 64),Z907⟩,⟨(R u71 Z1171 71),Z2332,Z3784,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1485,Z2686,Z4024⟩,⟨(R u71 Z739 71),Z1604,(R u121 Z2932 121),(R u71 Z739 71)⟩,⟨Z958,Z2053,Z3319,Z958⟩,⟨Z1217,(R Z2380 u126 126),Z3880,Z1217⟩⟩,⟨⟨Z446,Z1510,Z2771,(R Z4046 u56 56)⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R u121 Z2982 121),Z794⟩,⟨Z1025,(R Z2167 u108 108),Z3512,Z1025⟩,⟨(R u57 Z1245 57),Z2476,Z3922,(R u57 Z1245 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
