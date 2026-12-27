import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2190832 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 417827) (lf 8255266875) (lf 141839281831940)) (node (lf 1946361877) (lf 106115691405471) (lf 3391797) (lf 1946361877)) (node (lf 85837127663781805736230924) (lf 15101206729) (lf 3539327) (lf 85837127663781805736230924)) (node (lf 100617059377319) (lf 876643) (lf 100617059377319) (lf 100617059377319))) (node (node (lf 13221666949) (lf 105015777091735) (lf 140203706269886) (lf 13221666949)) (node (lf 47832446984211) (lf 1581121) (lf 3342663) (lf 47832446984211)) (node (lf 14966841503) (lf 12618104419007622332438) (lf 14966841503) (lf 14966841503)) (node (lf 101716705222823) (lf 1071984270166769830) (lf 101716705222823) (lf 101716705222823))) (node (node (lf 110512261243017) (lf 67624193450027) (lf 3178761) (lf 110512261243017)) (node (lf 10330320810210796666888) (lf 106115221553312) (lf 3539287) (lf 10330320810210796666888)) (node (lf 123705863954585) (lf 1826971) (lf 123705863954585) (lf 123705863954585)) (node (lf 164930771091498) (lf 1648378493627318318) (lf 164930771091498) (lf 164930771091498))) (node (node (lf 5436219409) (lf 4362575901) (lf 3490073) (lf 5436219409)) (node (lf 7969822186296669536392) (lf 1646665) (lf 3506535) (lf 7969822186296669536392)) (node (lf 11476983971) (lf 17114587351) (lf 11476983971) (lf 11476983971)) (node (lf 12819226791) (lf 974899) (lf 12819226791) (lf 12819226791)))) (node (node (node (lf 10872832132) (lf 3959840803) (lf 70927023595583) (lf 10872832132)) (node (lf 237589) (lf 140200686117047) (lf 3522869) (lf 237589)) (node (lf 86321998758028) (lf 123159329702032) (lf 1376296) (lf 86321998758028)) (node (lf 127005875298467) (lf 23891607650) (lf 127005875298467) (lf 127005875298467))) (node (node (lf 40133852209157) (lf 104465954168998) (lf 3195139) (lf 40133852209157)) (node (lf 10256777044239291965458) (lf 70922862583841) (lf 3195211) (lf 10256777044239291965458)) (node (lf 53330676293663) (lf 999917878962077846) (lf 53330676293663) (lf 53330676293663)) (node (lf 8560118009301034123428) (lf 7047274569) (lf 8560118009301034123428) (lf 8560118009301034123428))) (node (node (lf 1946296333) (lf 12752216234) (lf 3162383) (lf 1946296333)) (node (lf 101715094462613) (lf 4899512325) (lf 3342687) (lf 101715094462613)) (node (lf 123705863938201) (lf 1567305453124812828) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228259887) (lf 17114718383) (lf 4228259887) (lf 4228259887))) (node (node (lf 11879587985) (lf 35738356244527) (lf 3277083) (lf 11879587985)) (node (lf 32437673631771) (lf 8560262142083443769540) (lf 3309935) (lf 32437673631771)) (node (lf 11275640964) (lf 1843297) (lf 11275640964) (lf 11275640964)) (node (lf 4362477609) (lf 811091) (lf 4362477609) (lf 4362477609)))) (node (node (node (lf 9592613174099549683717) (lf 169328817618964) (lf 115457138711704186634616894) (lf 9592613174099549683717)) (node (lf 85771907383428) (lf 105015911309471) (lf 3359035) (lf 85771907383428)) (node (lf 4228112411) (lf 186923151409220) (lf 1638472) (lf 4228112411)) (node (lf 1035927981531652258) (lf 1892455) (lf 1035927981531652258) (lf 1035927981531652258))) (node (node (lf 9740205143287027277828) (lf 104465886920854) (lf 3326211) (lf 9740205143287027277828)) (node (lf 118208171548823) (lf 11806492703664705601568) (lf 3178833) (lf 118208171548823)) (node (lf 35736342700049) (lf 123709622509769) (lf 35736342700049) (lf 35736342700049)) (node (lf 3959808043) (lf 15638257865) (lf 3959808043) (lf 3959808043))) (node (node (lf 86321394720901) (lf 4362575931) (lf 3293455) (lf 86321394720901)) (node (lf 119307817394327) (lf 1613956) (lf 3514795) (lf 119307817394327)) (node (lf 106113677861009) (lf 69825498701855) (lf 106113677861009) (lf 106113677861009)) (node (lf 7449600047) (lf 1958097) (lf 7449600047) (lf 7449600047))) (node (node (lf 3422724115) (lf 69823350956079) (lf 3260711) (lf 3422724115)) (node (lf 10671595675) (lf 8560262142083443769480) (lf 3252619) (lf 10671595675)) (node (lf 30239724216359) (lf 12987084341976450695200) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879702697) (lf 8523800679) (lf 11879702697) (lf 11879702697)))) (node (node (node (lf 10000375941) (lf 11437512784544503578646) (lf 140203773386943) (lf 10000375941)) (node (lf 47830433718291) (lf 140200551833775) (lf 3408193) (lf 47830433718291)) (node (lf 10805829783) (lf 186923151294484) (lf 2080894) (lf 10805829783)) (node (lf 1333091880732508168) (lf 108203214782563847118798886) (lf 1333091880732508168) (lf 1333091880732508168))) (node (node (lf 110511187370117) (lf 106115288604825) (lf 3514795) (lf 110511187370117)) (node (lf 819742003801809042) (lf 106115624272048) (lf 3359063) (lf 819742003801809042)) (node (lf 88521357631641) (lf 123159866687688) (lf 88521357631641) (lf 88521357631641)) (node (lf 58827831894059) (lf 13355992209000575549482) (lf 58827831894059) (lf 58827831894059))) (node (node (lf 1433745) (lf 4094124061) (lf 3227927) (lf 1433745)) (node (lf 119309428007049) (lf 127008023060679) (lf 3506533) (lf 119309428007049)) (node (lf 7084274890716363292816) (lf 17114603743) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16040468655) (lf 130857454665904) (lf 16040468655) (lf 16040468655))) (node (node (lf 84672462880915) (lf 69823216672815) (lf 3522857) (lf 84672462880915)) (node (lf 12550660251) (lf 6241755205) (lf 3416479) (lf 12550660251)) (node (lf 10846928735012546469922) (lf 123709958062240) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 11879653521) (lf 7986798647) (lf 11879653521) (lf 11879653521))))) (node (node (node (node (lf 1204357) (lf 417811) (lf 2089087) (lf 1204357)) (node (lf 1946361877) (lf 140200686117051) (lf 3424565) (lf 1946361877)) (node (lf 720662262378037388) (lf 123709085524113) (lf 3211649) (lf 720662262378037388)) (node (lf 127005338443943) (lf 811043) (lf 127005338443943) (lf 127005338443943))) (node (node (lf 13221798021) (lf 101717107859607) (lf 70927023611969) (lf 13221798021)) (node (lf 47832447049751) (lf 35738356260897) (lf 3408201) (lf 47832447049751)) (node (lf 1318945) (lf 12618104422856248573974) (lf 1318945) (lf 1318945)) (node (lf 101716168335497) (lf 127558852591782) (lf 101716168335497) (lf 101716168335497))) (node (node (lf 756688309946753156) (lf 94905178124558541550665770) (lf 3227913) (lf 756688309946753156)) (node (lf 1261025489527685140) (lf 1613893) (lf 3195229) (lf 1261025489527685140)) (node (lf 123708011454623) (lf 1818778) (lf 123708011454623) (lf 123708011454623)) (node (lf 164930771091468) (lf 1648386740300103726) (lf 164930771091468) (lf 164930771091468))) (node (node (lf 11879456909) (lf 499741) (lf 3522841) (lf 11879456909)) (node (lf 7969822190145161576584) (lf 12101532530700077023300) (lf 3539303) (lf 7969822190145161576584)) (node (lf 93469629776035) (lf 17114587295) (lf 93469629776035) (lf 93469629776035)) (node (lf 16040583343) (lf 1007715) (lf 16040583343) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 20670021682) (lf 69827243663455) (lf 1409359877)) (node (lf 172037) (lf 140200686117039) (lf 3359031) (lf 172037)) (node (lf 87971467526284) (lf 712787) (lf 1490998) (lf 87971467526284)) (node (lf 127005875364007) (lf 195720049868868) (lf 127005875364007) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 104465954168982) (lf 3227907) (lf 22541666230281)) (node (lf 100615582834835) (lf 70922862469153) (lf 3244363) (lf 100615582834835)) (node (lf 35736342732825) (lf 122060287959190) (lf 35736342732825) (lf 35736342732825)) (node (lf 8560118009301034123400) (lf 7047274537) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 1946263557) (lf 12752216218) (lf 3211535) (lf 1946263557)) (node (lf 119307280507029) (lf 630853) (lf 3375457) (lf 119307280507029)) (node (lf 106113677893777) (lf 1826911) (lf 106113677893777) (lf 106113677893777)) (node (lf 7449485359) (lf 140203773452463) (lf 7449485359) (lf 7449485359))) (node (node (lf 14027071633) (lf 69823350956091) (lf 3490077) (lf 14027071633)) (node (lf 32437539397651) (lf 7969930299079227113608) (lf 3342703) (lf 32437539397651)) (node (lf 1368103) (lf 53332690051105) (lf 1368103) (lf 1368103)) (node (lf 3288670225) (lf 811059) (lf 3288670225) (lf 3288670225)))) (node (node (node (lf 10000343173) (lf 20670021652) (lf 115457138711704186097745982) (lf 10000343173)) (node (lf 1237015) (lf 140200551866551) (lf 3277119) (lf 1237015)) (node (lf 4228112407) (lf 186923151409172) (lf 1753174) (lf 4228112407)) (node (lf 1384489) (lf 57731273252903) (lf 1384489) (lf 1384489))) (node (node (lf 9740205152083120300036) (lf 106115288719529) (lf 3350935) (lf 9740205152083120300036)) (node (lf 118209782161559) (lf 11806492703664705503264) (lf 3391829) (lf 118209782161559)) (node (lf 53328528744465) (lf 123709622509721) (lf 53328528744465) (lf 53328528744465)) (node (lf 3959775267) (lf 15638257833) (lf 3959775267) (lf 3959775267))) (node (node (lf 9664831620) (lf 4362575931) (lf 3326223) (lf 9664831620)) (node (lf 119309428007063) (lf 1630279) (lf 3375461) (lf 119309428007063)) (node (lf 123705863905425) (lf 69825364418591) (lf 123705863905425) (lf 123705863905425)) (node (lf 11879702699) (lf 1958065) (lf 11879702699) (lf 11879702699))) (node (node (lf 1812127763) (lf 69823350956063) (lf 3408169) (lf 1812127763)) (node (lf 102814874558611) (lf 8560262142083443753096) (lf 3449251) (lf 102814874558611)) (node (lf 56628540153895) (lf 12987084341976450596896) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953460911) (lf 8523800663) (lf 12953460911) (lf 12953460911)))) (node (node (node (lf 11074117765) (lf 11437512780695877238806) (lf 17114710238) (lf 11074117765)) (node (lf 30238650343447) (lf 140200551833759) (lf 3440961) (lf 30238650343447)) (node (lf 12819112095) (lf 1761367) (lf 12819112095) (lf 12819112095)) (node (lf 1333122667527872550) (lf 108203214755541699262988326) (lf 1333122667527872550) (lf 1333122667527872550))) (node (node (lf 92919001391241) (lf 105565532897432) (lf 3522821) (lf 92919001391241)) (node (lf 963857191877664914) (lf 106115624272032) (lf 3408215) (lf 963857191877664914)) (node (lf 106113677910173) (lf 123159866687640) (lf 106113677910173) (lf 106113677910173)) (node (lf 58827831861283) (lf 1957999) (lf 58827831861283) (lf 58827831861283))) (node (node (lf 11678236816) (lf 4094124061) (lf 3277079) (lf 11678236816)) (node (lf 6789122479188201341064) (lf 14362935495) (lf 3539301) (lf 6789122479188201341064)) (node (lf 6644097059) (lf 15101321375) (lf 6644097059) (lf 6644097059)) (node (lf 11745452199) (lf 1007735) (lf 11745452199) (lf 11745452199))) (node (node (lf 1220629) (lf 96114251522628260181950494) (lf 3391789) (lf 1220629)) (node (lf 12550627475) (lf 5167947789) (lf 3359103) (lf 12550627475)) (node (lf 10847144912193109418018) (lf 123709957996704) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953460881) (lf 7986667575) (lf 12953460881) (lf 12953460881))))) (node (node (node (node (lf 1335429) (lf 3959873587) (lf 70927023824959) (lf 1335429)) (node (lf 1677893637) (lf 106115691372719) (lf 3473717) (lf 1677893637)) (node (lf 87971467575444) (lf 14027399313) (lf 1245208) (lf 87971467575444)) (node (lf 127005875314855) (lf 7047241797) (lf 127005875314855) (lf 127005875314855))) (node (node (lf 7231862348606289805445) (lf 105015642742935) (lf 211114890608736) (lf 7231862348606289805445)) (node (lf 10256632915856673923090) (lf 70922862583869) (lf 3490121) (lf 10256632915856673923090)) (node (lf 18144022470681) (lf 122610110881991) (lf 18144022470681) (lf 18144022470681)) (node (lf 128105521160359) (lf 130857387475110) (lf 128105521160359) (lf 128105521160359))) (node (node (lf 900803498022609028) (lf 94905178124558541550665754) (lf 3326217) (lf 900803498022609028)) (node (lf 1261025489527668744) (lf 5167980613) (lf 3277149) (lf 1261025489527668744)) (node (lf 88521223381137) (lf 6510321741) (lf 88521223381137) (lf 88521223381137)) (node (lf 1433647) (lf 17114718439) (lf 1433647) (lf 1433647))) (node (node (lf 10805715081) (lf 1564735) (lf 3195163) (lf 10805715081)) (node (lf 7969822190145161560200) (lf 12101532526851584983048) (lf 3359083) (lf 7969822190145161560200)) (node (lf 11275640994) (lf 140202699579551) (lf 11275640994) (lf 11275640994)) (node (lf 1450033) (lf 1007699) (lf 1450033) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 169328817618964) (lf 69826975096895) (lf 4630585349)) (node (lf 86321931657363) (lf 140200686117023) (lf 3408183) (lf 86321931657363)) (node (lf 2214846491) (lf 679955) (lf 1523770) (lf 2214846491)) (node (lf 819750800968704162) (lf 23891558468) (lf 819750800968704162) (lf 819750800968704162))) (node (node (lf 40133852274697) (lf 101167352037526) (lf 3252619) (lf 40133852274697)) (node (lf 118207768879251) (lf 11806208975238779502624) (lf 3260747) (lf 118207768879251)) (node (lf 53328528777241) (lf 118761685827734) (lf 53328528777241) (lf 53328528777241)) (node (lf 8560118009301034107016) (lf 57731273269289) (lf 8560118009301034107016) (lf 8560118009301034107016))) (node (node (lf 5167620109) (lf 12550750362) (lf 3244303) (lf 5167620109)) (node (lf 88520954929289) (lf 565253) (lf 3408225) (lf 88520954929289)) (node (lf 123705863938193) (lf 69825498701911) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228243495) (lf 139654017630382) (lf 4228243495) (lf 4228243495))) (node (node (lf 7674638256168252833928) (lf 35738356211743) (lf 3359011) (lf 7674638256168252833928)) (node (lf 1270031589472165906) (lf 8560226109437932765320) (lf 3482023) (lf 1270031589472165906)) (node (lf 30239321546787) (lf 70925010329633) (lf 30239321546787) (lf 30239321546787)) (node (lf 4362477585) (lf 679987) (lf 4362477585) (lf 4362477585)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 115457138711701987074490430) (lf 11074084997)) (node (lf 17044108140563) (lf 140200551866543) (lf 3350935) (lf 17044108140563)) (node (lf 6375858207) (lf 186922480205844) (lf 1835104) (lf 6375858207)) (node (lf 26940786663433) (lf 61029808136231) (lf 26940786663433) (lf 26940786663433))) (node (node (lf 84122371432581) (lf 106115288719513) (lf 3449251) (lf 84122371432581)) (node (lf 118209782145171) (lf 11806492703664571285536) (lf 3490133) (lf 118209782145171)) (node (lf 53330676293657) (lf 119311441666201) (lf 53330676293657) (lf 53330676293657)) (node (lf 7181131819) (lf 128108608430249) (lf 7181131819) (lf 7181131819))) (node (node (lf 148437157003280) (lf 35738222026781) (lf 3490067) (lf 148437157003280)) (node (lf 119309428007061) (lf 56630687899719) (lf 3391845) (lf 119309428007061)) (node (lf 123708011454617) (lf 1576312652513853470) (lf 123708011454617) (lf 123708011454617)) (node (lf 11879702695) (lf 1908945) (lf 11879702695) (lf 11879702695))) (node (node (lf 3422740499) (lf 34638576148511) (lf 3424553) (lf 3422740499)) (node (lf 10537361555) (lf 22146793548) (lf 3187075) (lf 10537361555)) (node (lf 56628540137507) (lf 12987084341976316379168) (lf 56628540137507) (lf 56628540137507)) (node (lf 106114751733905) (lf 8523800631) (lf 106114751733905) (lf 106114751733905)))) (node (node (node (lf 13221601413) (lf 93696104730988573316399126) (lf 17114710206) (lf 13221601413)) (node (lf 47830836387863) (lf 7084410014100092207262) (lf 3522881) (lf 47830836387863)) (node (lf 14966595743) (lf 12618104422856248672326) (lf 14966595743) (lf 14966595743)) (node (lf 1333122667058085896) (lf 130857454854342) (lf 1333122667058085896) (lf 1333122667058085896))) (node (node (lf 110511187435657) (lf 101717040758936) (lf 3547567) (lf 110511187435657)) (node (lf 1253401) (lf 106115624206496) (lf 3424599) (lf 1253401)) (node (lf 123705863954589) (lf 119311374549144) (lf 123705863954589) (lf 123705863954589)) (node (lf 102816082649251) (lf 69826438324327) (lf 102816082649251) (lf 102816082649251))) (node (node (lf 1187857) (lf 532541) (lf 3375385) (lf 1187857)) (node (lf 7969714099905612644488) (lf 15436677319) (lf 3359079) (lf 7969714099905612644488)) (node (lf 10699552943005631823907) (lf 140202833862871) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 12819226795) (lf 974947) (lf 12819226795) (lf 12819226795))) (node (node (lf 172051) (lf 106115691405495) (lf 3457325) (lf 172051)) (node (lf 1286173) (lf 1712209) (lf 3383707) (lf 1286173)) (node (lf 100616656707747) (lf 123709555343520) (lf 100616656707747) (lf 100616656707747)) (node (lf 450611) (lf 8523833451) (lf 450611) (lf 450611))))) (node (node (node (node (lf 1335443) (lf 3691405331) (lf 70927023726687) (lf 1335443)) (node (lf 204821) (lf 106115691372703) (lf 3506485) (lf 204821)) (node (lf 87971467575436) (lf 15101206673) (lf 1277980) (lf 87971467575436)) (node (lf 100617059360931) (lf 195720049868868) (lf 100617059360931) (lf 100617059360931))) (node (node (lf 1122313) (lf 855785096552431766) (lf 3187075) (lf 1122313)) (node (lf 10256777031044749778962) (lf 70922862583857) (lf 3162443) (lf 10256777031044749778962)) (node (lf 35736342749209) (lf 122060287959238) (lf 35736342749209) (lf 35736342749209)) (node (lf 6789194545579406164104) (lf 1908841) (lf 6789194545579406164104) (lf 6789194545579406164104))) (node (node (lf 1155085) (lf 105015911211163) (lf 3178765) (lf 1155085)) (node (lf 84122774184073) (lf 598085) (lf 3318163) (lf 84122774184073)) (node (lf 106113677893785) (lf 6510321693) (lf 106113677893785) (lf 106113677893785)) (node (lf 3288719399) (lf 16040911023) (lf 3288719399) (lf 3288719399))) (node (node (lf 11879456905) (lf 35738356244535) (lf 3244315) (lf 11879456905)) (node (lf 1269787) (lf 119311039013063) (lf 3285391) (lf 1269787)) (node (lf 11074289796) (lf 1144037465621446814) (lf 11074289796) (lf 11074289796)) (node (lf 4362477615) (lf 1007667) (lf 4362477615) (lf 4362477615)))) (node (node (node (lf 4630618117) (lf 20669939732) (lf 115457138711704186634747966) (lf 4630618117)) (node (lf 86321931657349) (lf 105015911309487) (lf 3522871) (lf 86321931657349)) (node (lf 2080595991) (lf 5570600981) (lf 1572928) (lf 2080595991)) (node (lf 1035923583082487970) (lf 23891607620) (lf 1035923583082487970) (lf 1035923583082487970))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 3285391) (lf 40134926082057)) (node (lf 100615985504407) (lf 11806492703664705601584) (lf 3342667) (lf 100615985504407)) (node (lf 53330676293661) (lf 122060220711062) (lf 53330676293661) (lf 53330676293661)) (node (lf 1400875) (lf 7047028777) (lf 1400875) (lf 1400875))) (node (node (lf 9887797112474236461060) (lf 104466155389082) (lf 3260687) (lf 9887797112474236461060)) (node (lf 101715631349911) (lf 1638597) (lf 3490145) (lf 101715631349911)) (node (lf 123708011454621) (lf 53332690001951) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449468967) (lf 1958121) (lf 7449468967) (lf 7449468967))) (node (node (lf 1204243) (lf 69823350956087) (lf 3227943) (lf 1204243)) (node (lf 102815008792731) (lf 8560262138234951729288) (lf 3359091) (lf 102815008792731)) (node (lf 56627600613411) (lf 70925010313249) (lf 56627600613411) (lf 56627600613411)) (node (lf 106114751783081) (lf 13651140118577370775602) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 13221568645) (lf 11437512784544503578662) (lf 115457101795695841518534718) (lf 13221568645)) (node (lf 30238247673875) (lf 140200551866527) (lf 3375425) (lf 30238247673875)) (node (lf 10805829787) (lf 1531274456344330260) (lf 1884262) (lf 10805829787)) (node (lf 57727649128457) (lf 108203214782563847118798918) (lf 57727649128457) (lf 57727649128457))) (node (node (lf 92919001325701) (lf 101717107875993) (lf 3482023) (lf 92919001325701)) (node (lf 118209782210711) (lf 869299194036617376) (lf 3539285) (lf 118209782210711)) (node (lf 53330676293649) (lf 123709622395033) (lf 53330676293649) (lf 53330676293649)) (node (lf 32438747488291) (lf 15638012073) (lf 32438747488291) (lf 32438747488291))) (node (node (lf 1302673) (lf 499771) (lf 3211543) (lf 1302673)) (node (lf 119309428072601) (lf 179226167279687) (lf 3457381) (lf 119309428072601)) (node (lf 123708011454609) (lf 15101321431) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819243183) (lf 1712305) (lf 12819243183) (lf 12819243183))) (node (node (lf 82814444134824463330082835) (lf 69823216705591) (lf 3457321) (lf 82814444134824463330082835)) (node (lf 12550643867) (lf 6241787981) (lf 3219847) (lf 12550643867)) (node (lf 56628540203047) (lf 123709958062288) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953460905) (lf 7986798679) (lf 12953460905) (lf 12953460905)))) (node (node (node (lf 11074183301) (lf 105015777091751) (lf 17114579134) (lf 11074183301)) (node (lf 47832447000599) (lf 9371806279240076607646) (lf 3547567) (lf 47832447000599)) (node (lf 12819095703) (lf 12618104422856248672278) (lf 12819095703) (lf 12819095703)) (node (lf 92919941079177) (lf 130857454854310) (lf 92919941079177) (lf 92919941079177))) (node (node (lf 110512261177481) (lf 105565532782744) (lf 3383707) (lf 110512261177481)) (node (lf 10330320810210796666888) (lf 869299194036617376) (lf 3490135) (lf 10330320810210796666888)) (node (lf 106113677910169) (lf 123159866572952) (lf 106113677910169) (lf 106113677910169)) (node (lf 11678343330) (lf 69826438291503) (lf 11678343330) (lf 11678343330))) (node (node (lf 3288473609) (lf 4362575901) (lf 3408153) (lf 3288473609)) (node (lf 7969822190145161576596) (lf 15436792007) (lf 3457383) (lf 7969822190145161576596)) (node (lf 11208532131) (lf 140202833862815) (lf 11208532131) (lf 11208532131)) (node (lf 16040452267) (lf 974931) (lf 16040452267) (lf 16040452267))) (node (node (lf 15944596496389) (lf 106115691405487) (lf 3375413) (lf 15944596496389)) (node (lf 85837127663781805736280084) (lf 1513254010118275088) (lf 3441023) (lf 85837127663781805736280084)) (node (lf 127004935774371) (lf 843875) (lf 127004935774371) (lf 127004935774371)) (node (lf 483379) (lf 8523833403) (lf 483379) (lf 483379))))))
set_option maxRecDepth 524288 in
private def p2190832 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8aa17ac3e508020be417a427584ea08622fac30106f517ce03182c0898b07fc10644bf885a17c2217c2f9085d12b613584ac80030bd40008209097d0be618982f9062910be21784c5069116d604385b4888f021c12885f2884f0fcc28943ed8716136c26c8489096a083c1f6859680ef1634242847d090e07ac0e181c1009a012c03b404f8386070402781b5084e111a04ac16b012608c203bc08703fe06cc0d881b509560bd42168433061a03ac04a80768be716d4135853d0561112622484848be309c413984308947135425145ef89b60e2a2f6c51f071115b61ff826b0ad9117618585a7063e12e422e45eb81060d1c189418f83c2063a2f4c3ab0afd179e03e808b09051796163838a8adb0fcc2b645ab813e0c2c23f84870972118425a85aa8bc70dfc1cd45ab88f216ac18945e1875e0b1c2d0401b8036042a2efc48d041d04ce0158133018907ae0f580490385176618683128b630b1c1d7838e8a47006c00444fd89320534105420d810e0832256c1e9095913de2d8847904ca13d61a5841e89e306c429144ed87ea085a272c1fd094a0834246c14d0919093e149824e80db00f4182806c89bf03dc0b444d18402080c21644c781f205a224ac4950495130e1c083ee897f0e0c1f744a583fa086224fc1fd042d125607d800888f30fec2ec4001892a0002222c49508890156263805488df13c4237445989e21162235c4f708d510a627b842888db13dc261443b89ea10ea008c49f0021115624f847880ef134403b445189a212fa226c4d10949112627684de877313f41dc415d89fa05721dcc4e507710576236815c80ef115403b405588a2015221dc44900a910c62268054802310ec0084001886200022b0c2370ac117061db85c083070ecc0c145dd86fe0e622edc2d907391766185809f063d151622d844f889e0152214c4290001124627e84908a7f01a42a24467816a08aa1f7c4fd07dd10ae07680010856119a05bc0b70455139e29f820c865302cc194431186a614c2187c30f0621113e273844e8b1f07f42c745d787620f141ec4477841e11dc0cd430f87d20c3c1c540ad815a0caa2eac1b50485174e18583128ac308ac11480af0ac117460c082288b9f007c04845cd823e016a2e5c287050a016a27cc1f509f10a6e14c829b00b5172605980e28b87170c1c645c786160c822e2c3e107be12ba2e1c2c305e5060e0c183c7073d17060fc803f035516fe02081aa888713c422145bd878a0e722a0c2330a8112be10684ef06250bd625782f48b77021c2db45b9837e093a2dbc0c5090208322dac1ff04a208322a1c22d045607842a145b387ca0c4a04bc09b012e148a29fc3ed062511de29f84768b63027c1fd821888c70b541cd443d887a118a225c44b00a916be24080c4886f10dc23b44f3830a08a223ac4f308e9095612a85ae895712ac17a45af82560ac22d6c0b3065916ae1b580c28b5305ac0cd45a7826a030a2d2c0890b470d1c2ce45a187160fa418a459f858e11922cec2c70631166e059822a805f00bc0624599816608dc1154597810e0c52066c0cd034d16560be8228895b094c157442f85ea10bc256446189a211822c9c25703fe082a229c14108a51646059822c8b1f0fe40b9821689f70eac0b9819a87cf0f9c1f084fa8b1b021c10944b989fa12e20b4c27d049505960b2800502d1124e0a881f504720afa13dc05504f6113c27384928b1701a402d458986ba106a2c3c357064d16160c283a28b070c041bb41f383f607cc02d44a7860a016a0ecc06903b2016a213c427094e0bd22c0c1ff04a2082a2bfc37f071115f616f83b505b515ee185831e882b021c10683ed0629104e20a83db082515e61ff82428aef0f841f384108aeb1484105457381de0a44125457183c206aa254c3e9071911ae25482f4887310e4235455384a2154a2b7c295052e016a140c35d083d09fe13f82808adb0d34208456b852608aa2b4c301066e0df22b3c28b051a016a2b2c1ab02be06b22b1c27d045515860c0805a8abf13bc18a455d89de08422adc2b50ab314f4109415986ee0df408e81588aaf0a6c1154555878a10722a9c2670559154616c832c8a4b14941cd454f8582046c15c454d82fa08b22a5c1fd041d1526144841c8a8f14841c542818502016a2a0c1810a8115160eb85438236016a0f8c1f100b5150614282268a7f10dc242447d89da11f227cc1ef00b5135627c84d482cf06b40d5815f02cd0bbe16882ee88cb0c2c18a445788ae13dc232447b89f211ea26bc485086e135c1c6453d829a126229dc30105e114e611c850e8a6f0cd4289453583ee0f62238c4e708e113ee27d82ae899714cc265443f863e12e421f845d018514c602a82f5089613dc25444cf89a2133a27dc40f0a6213ea247c43d091d14ce27e84fa897b13cc25e453189fa125a244c43d091114be1e8837a8903120427c845e89df12d4243445382a6016a1f7c4ef07dd110602a8033089213d4220443380aa10cc229452d8286055c02d452b83f200ec0d54529826a0ac225ac4390969149e183837a8a4b134c26ec4fd09b9122e27e848a8a47000402a842909ee112a216c001085710b42154521890a147e27684d68a3b07f4106449d887a1272259c4f90965120e00082f5085613c42554435886a120a0a6c4f9090104f60a6813d00b5146e1d981850355) (ReplayFast.packedGroup 6 0x1ce2338008805f04ec039802f0a32128c2d4851706ba0fe428583038512107a0ecc33106ba160a09dc4a30a2e0fe42858073005e14642d4835d0b7a0f7c1f082810536083424384b50c8a1444198830306ed043e1d2857d073d01ce1da813b0946145c1fc850b00e6076428740738946145c1fc850b0b520c6c1da80870a2a0f6c1f0825d041a171423f8487068e124423082f70c2e0994149850d048a043c0394617876a128c2a485a88bd7095c28641d9846607622dec25d0a1d16a628983f70a2d16161e28361083515261b0841e8a5b0a4c11844a3876a04ec1d983c50aaa128c20d81f106c2144c1fd850b030a0a641d084a705b504ee09d850885670a242aa413b8566021c017851902760f8410784850a3e17a430b8516899f0f142c4413b87c2142409d83b5010e083c242851f07ba10f61c483ab0a2e10ee1e28359083504ee1da80bd047e0f84284850f0a2a04d40438605041e14442438485086a118421b849b05ee024c21d843d03d204ec156851704ca0eac22bc5a9044d04ee09a81e9027510f6128856b0a1910ee28583f907f6145c289840d85b20ec42de43b5805e14621b2c29b083e10741b283738792016a0ecc1d90a91087e0b58265044d04ee15682650aa903b61a0832a805f03b4287813b07ea142c10f83f10a2e00bc284818504520a14296862305ff13e416040ed805e14241f8851707ea03b4285413b8a2a00bc28483f10a2e0fcc28983f50a1604ec2888185043e08b404983df07c2021c32284b7091210f417b850f0c4e143412b821085ef021c2d3421f805e14241fa850b0466143c1f8851701db0fcc289813b0a220f7c1f080ec82770ed416c858481db0974106804f89de1912017c02f07e60fd41f883df07c2143c28b85130a16021c02780ed0a2a083c24384b50bd6141c302851107620b642ed83a3078e04ec099c2bd043e0b02027c04f0a2a03b61f9851307e2145c30282f70a21013e076850d03ca021c1ef82570b2617142438485068a0d1c23084b508fa04cc2cb82cd009d03b61fa850b005e143c04383df07c2137c28385eb096e1224107407380e603b422b80a885ef0b64198858680870194021402f85ee09741ef83e1041a121c25a802f0586165a017c3f30a260fc428b802f0a2a181428882d907620c0417442f787e6144c017851506620ace3028510805f021c09a81e908460f841078487086a1184267849b005e04cc159827104e6103421d82f705fe0dca17bc37105ee0dca322c2c70b2d190e16182ec89cb027c272464185aa0c7231cc49d0c710ade11a8147056d05761c1815c87cf09741f384fd055d18fe04983228c7b00c422184308c7703cc301822100f118e613282ae8b9b08142e6452586fe0b5429281be89db07f413784ec838307a40e045218bd214842c046378aea17a2067c189000e185411480cf017518d60c48615019208a2240c481018518ce04385048c6307f4285462f810204ac2ad45cd84ee13b2274c0f7020d015602a84e8859f03dc1254025859e00920ebc2c10576075c03385cc8c5b08d4115462b8a3e17a2224c3ab0891186624784da882b0fd420a444986fe0fe40b9854b08920e6a308c34701120c2c257407784c601da08ac3b302290b961fb82e48c170fdc30845df8466182a2b6c25f0c3108761fa821c892b108c2b6444d83fa021c2ef821a85cb0b54185837f07520b1c1c584d309b212e422684b506420b9418a8093004e01ec07041bf86fe0ea41c440fb81f6001c0018495037e0932308c4b909ba1844190462784fa08a2305c6270c16172a05bc5cb016e016a314c181051e08a2313c2b9057607bc09d417f82fe0e7a227c1e7089d178e1d485e2877306d41dc4625816a0cba231c3a906fe118a311c22d023e08a2171c2c705aa0ea41bf82e2879b0f341ec445188a21362310c1a9002a06aa258c3f104e20efc20744ab825e0d1c25542ff89620bfa0eec3bb074106fe0ee81be8c1b09f415c44ab8c1a0dc210ec20504ee0872234c03f0359113e22784690a6203b42008244805f04d401741b9895606e4218461f86b2107a30ec1890459005e00b82d0822f045c2c545f9870217e2117c23903ea07bc2e5805b015e08ba30bc4a30aaa07cc14584a687970f2c145841c86eb0edc0d641cb846e02bc0714115846e06140d580e501c204640f8406183920dd41b88061022a10c20e3c1cb038e0e622ebc2c7062904ee0a5813a89970b4c052413b8276016a253c5d70946129a0ecc28905760ae430b81d889470f1420d812108390e1e20884cb06e10b8e1c384a305c5186e09b82b48c33020409585af8b5e084a30bc1190455183630684cc8c2b062411844e189c20c8a309c3fd0a610296185831c80eb01d4052461187d20e5a2f3c3450bcd183e0fe820a8c1b12cc189460b829607d41604609896612ea303c451090d18161d782c707d5139604384e487d7021c1f545ff87de11fa270c45109c116ee136816182520ac2048c0e301c2051404840c5826a16ea042c1db02c10036042800d018a117c0a6820e801b00342ff460381e6092a0b0c161037d07c60fc81f08a53108c2944601810604ac12f80c307da117a20ac1fd04de08621f6c14d096610521f5c3ed07d60fa42ffc55f041d17f618082f28bf70e041c44275840a026c13a45f989560e0c21645f78512)) (q (ReplayFast.packedGroup 6 0x7a4033849b08ea0eac0cd4039807202cc21184a30012061c118828f00db0acc284406784ba094200dc01b0a3100d60578041046e07c40d581ad044a005418285608037006c28a40258a66009200dc01b0a1d009625c84dd063a0f941f48411043e0e6a00dc42302c608dc0128041006a024c05580af0196034429b834d01a615ec28384bd09fe1254286806700b606041478249037a074c004801b034d019e02083b703e201b42b28523035900d60b180250082108c29b834d01a6141c11b822d006a05f40dc4025804a058c03c833901660b7411b822b04ca141c033834b065d019e1a3812f08460e1c1f2806680f30ce4059823700f202341c1c08f045a0e060be800880f30ce416e80b3046e08b401a807902fa036c01b800882c7143c0b18514862717fc2c0418f845a063c11541638a321424189825d0846058a1bac3470112053424c8250829b053425984e6862f0c5c1a8c265059d070623d81c0862f07a41578497093214cc0a6857704150c4e12e8423004a0acc28b84230ae607a41678265051e0bfc1f3805b092e12641df805d0a66053410582130402080c2bb808b08520d4422541db851e089c0ed8248838309740e0430f81ee041217fc25d03d20aba128c1e90569091e1a380890ba505861398160845f0d340524165858e1354259838b02ca17841c083830bcd059616384d509660c3c2ce4025804a0594287417b85b606141d983a282cb146428a842302ca141c0bd853703130d34069417b846e06142c8833882cb08dc0c28591046e0ce4020843d015e04e40b280da82b7056c0bd410b8912160201ac0d103ad009628a8519004a144c1a6850f084600d406bc50701a70c2c0334035806a03540658164806b143c28c8515004a144c01a850d00a307fc12884950a02122410540358672145428785190a1209742898423069a034c289834d084607a401a80930af6130425c849d0c3601c201ac0d7006a014408540d384ba07a40c480930156034c2bd83130c7213020c4c30b01ae00d402e803d01b601c425c831d05a6062431d800880e307a423f84970416084c15780710402022c25f418983120e941dd81e907ce099411480d30c29009605983350a2a143c288802501aa08bc0b2c08d011e187400441638a0e04bc04480f383d2156a012c50f066a144428a822f0a12146428a80b302ca108c01282b3006a05140b180f30011058e0c481630c2a091c0824025804a00d4159c50d0533160429e84ac806b062c2b9805a804b00d402880248317062c1478230845f141c12f80890b4a13bc10940d781ae075e0a28542816b097c1094079816a01e41a0862481db02d40768078802b005401182ec8377109c28c40f381e601e2033c089095500be0a280dc801f00bc007850500ce16a428b83f107f214642858289046a166a072c185045d019e0178505001e06ec1e5813b0532142c1fd837500ce14dc28882c70566159c072807b0112141c2f9810a81cb0f7c18a84b70912152a033c00f005e14140dd83cb02760dd4159828d00ce0bfc2844067801e00bc28281bb079604ec14c850b06ea0acc2b3806707c20c5c107807b03ae039218bc3fb0a26121428f831680cf00bc282800f00ce038a1bac00f005e14140dd82a10a720a6428583fb0a260dd400781bb05660a0c28684db0912164a1bac509062f0ed42068510856715540dd4299801e0acc0ddc02f0a0a003c1ef83e10a320fd41f9850b0a2608d405980630a1a0dd412b83db066a144416381bb0b960c5c14c43db801e00bc28283f50a1608d41f9851300c6143412b80b306ea0f741f0862d01c6037c2e5803b00f600f428482110a2212141d785ec86eb05442e5862c862f01ec06d806780ce0b02189c009031208a20ddc02f0a0a0fd428583f30a2602cc316800e8277054409f805a80c702cc2b1400f8276003c28583fb0a260fe42c28516801f04ec01785050a1e018c11b8557016608b4007817d005e14142ab85830a2e08dc05983350666144428a8551005e14141ef803b0376141c044834706260bee25a84d9037d06ee0a281b981b606de047808d0011003e01785050aae02cc11b85510076038c007815382a61452007c02f0a0a155c2a88583001e01be16e85ac801f00bc28282370aae02cc2b5850d04a200bc28282370166010407181450a0e01a402e812301c201ec0be83df07b60f84108847f090e124421c84b506ea0024039806f04ca0914121834701d20c5c08082fb001e06e421681b7037614c21bac041003e0dd22c1c0b308cd155e01785050b5208dc2ab80af0b05155e2d482370aae160e2a884a7807610f60f8851a8533157c1084103846e08b2031c50f00c6142412e851707c218da031c0630b0a04ea031c50f027614241ee83e100c6145412e820b090a147c21e40638a12144c2d4802f0a0a0f7c1f083c50aaa097420d826505320a6c1058485086a0d0428f849b0c220ed42838511028a129c0f28063055a0abc081836f00f612ba2bec1890745154614d8560894700f402d413b827614641fa850a827700bc09d85190a0a0fc41f982370a2e144c0c2859088cf08dc0c2822c876b0f741da41dd82d60b4c0ee413b8a320fcc1f885170a1e1424017850507ba0f8412e820b090a147c09d853708cd04ee28983dd0276119e28883b5875e179209dc0b30aa1) (ReplayFast.packedGroup 6 0x100c150800704ba06e4242851f0196144201bc00f0a0a100c15080070026009428480310a1609bc12e81b908fe122c0ad816b0a661444163851707660ccc16d83a107760f1c229803707c6105c1a5852e806f141400784030542001c12e84d7037100c628b83b3018e04e40c28115020600dc05980ab05b615f400440258026003c20182a10a0a001c12e81b908fe121421a843708fa126c0128511066e0c040f4856906ee070c091814908a60d5c15680670a0e0714289840503d6012c18585f104de00c203ac3c708a60df2012c505001e100c150800704ba06e4242851f0b61004e007840305421414003839106fe072c009850b04ba01d40128041076e17f416184d70c1d00961c8837f04ba009203ac00f0542001c12e8337004b14440a2801b858e01b2009c00f08060a84282800703960e4411b802500ea01041db80e10026006a03ac0250a0a072c11b83910a220b742d682e50a25009628281cb046e064c1bf8391001e100c1508007066e0ccc2888513028a0b1c01284d30715009616a837f001e12e426e814d05aa003c01280748397141400784030542001c284825d037207063158484837b0ffc01e41b98b02084c286807b0112141c0a4830e835f03cc284407f86620b72008c07f002106a61fb81a880e30fe40384165875e0592008c2c9002102a612e80a8807b003c01e4139866e04e2063c237018d03ce12e80f280730fdc01c41a9875214920d3c25f0c5d01c61d5807083330fcc117418f87f613920c5c00f0899043e1fb810e805f00fc0174063846a018a0c4c00f0949056e007849e806311bc22184d100620fbc0ad8198830f04ac04180c282fb0ff4076c3e501d9049e277859e8217049c085417b83fa08320bcc58f091a183a0b1c2e9002f005c1784011809600a400885ee82c30edc0f88131030206a2098c3b703e211a402d40738b2a01ca063c185045a188c063843c81c30cdc020813101c202cc16f401b8036059a0a6c10f080e0e5a058c0b101c504e6199817a80eb0dfc16a830b042a137429983ef00ea178c258820108b611c40bc402587c6137409c8024828b0ea428b40758616085425c802507de171c1a980748273102c1cb4131876e14ea087c30b0c81004e00980210bf9035e20182a101ad042e098844a81db10bc2d940df839a0e6206bc0610a1d034e254864481a30c341f740cb858e0e32054c1e90ab20ab2048c2cb0631018600385050a2a01841a3825d0a2a108c09a84470a1a141c0438213086a126c1a8852880fb0b342cb4061800e141428a8423010e04d412e814d0932117c26681610a520ad42d3837104de01841a68459015201e6101807880db151c30740078a32001c28a403581c2024c10e40078a1e001c036803500fa144c1a6826f01a2122c25c8533012213b41178413072a03261d9851680fb001c05e807c8117022c166855f01a5029e04582cd01a613bc18c407d863609bc036825d0c1e11fc2438435091614cc25a849b082a0abc15885bb014e07b40f3807d061a032417c80ca814f0abc2dd81ed03ce1514053407980fa01e2069c08b041d034612e847f0c1d02461a6826f091612e4299809109da08bc20983950a2d032e1b586130821024624584b90a660242064c07d0bb1024624f822f03ba104a03cc30d095d01c60b985dc80d3022428e4007800e142a01ac5150a12143c0348007006901a6034806d8846143a034c50f000e142c0fe825d09fa0bfa028c5370a2100d6137850a800f001c28c401b846e07c40fc80af0a86072a003c5150a1e001c00d82370b06061408786230452078c253805a8037001c00d803500da08dc059806f0b5a0cac115822d05ba04840c0804100b6038c035806900e100d628b823700a20b7c289809100820edc03c803505dd024611b82e50a2101e60eb80e280a308dc037808d00a100be1db802e80e30edc0d682f3003e0b42036c4230a260d3406b4051846e02cc1c1806e807b07fc1894025897218fc012403988c60b54270402f860a0bc2003c5150a1e14240038517084600e4283802f00f6023c04680090c6a099412e855905fd00e6211806c805f142421182b30a12108c00d802f0a260d3412e8316805f15cc059802f0316016c0a2830e800f145428780070a1a14242118298800f014401c83910036001c289834d0a12108c069803d0a0d001e059832d031e08b411582dd000e00140c3829100b6128c04840518072006c038850d00a201bc2894071884600e400d806f00e206242894071803600e4037850904ba141c2898573069a01e4049857b098212e424e842300ce04dc038407981c2037c0ed806500b501be05980e101be01942a1402f80de00bc16740398a1e00e4064801b084601e428683ff04d6014408585130a0210441a5832a80f31424211803900f600f4283812f04be03ca01ec42300f60974109843509360d4417f40398072143a017c291051e016c251802e807300e41a6830b007a024c110831f097612f427f84950a12143412481af038100f601c834d0846035c01c801b00a21434167850908460a44147805b00ba051406e803d0a220b5411784b904ba01c201cc5130072108c284850700db04bc12f83748073108c036857300360e44037807901da00e203cc01b0166037409c814500b6108c28482b3051e08c40b581230846))) (q (q (ReplayFast.packedGroup 6 0xaec0ea81190b15017e0b981fd001e086c2c7811309f606740e4805f0c7900ae0b9837f03fa003c043818b0a96112423b809f013611fc24282d709ba10dc25081c7033a00ac219405584b601520a4c263042502fe1db8305017d051606480ff01cd05061e4828b084101661c88058827b13cc28b413987220f3209ac17f0a2d0396072851682570e442d4412588ce145a08ac5db0a2d043e0c1851682170b6428b4103878e145a07fc1850a2d03f61d8851681e70e440c840ed8742145a073c3a30a2d03861ce851681b30f1428b40d787220b7a069c39105b9033e28d851680d3096403440b5808202cc05a85410275031613e82488187010411c81ac816b0cd42e440618472018202cc30500b20edc1e6409d8926154204ac2ed01b20ba203fc09b024a030a03ec2c105760a1c27c4031825a00c2003c00f064e161c1b08006803b00741684067801e07fc1ff83ee80c30b0415c815104fd01561ff82450af203a407584f0807b07fc31b4037864a0b6a019c547042100be18283d8805b01541e1402982ea10b2006c25d001a004c28c400d801a00a40168087001e02f428980330a2a0cec01b850d0526155416f802f0a2d00de01985150052144c0ff8611013900be15080bd083e10741a583c908ba01f40498511045608fc017836300b500ce21d83690052144c185800d005a021c007801305be145c1bf80370a120eac10983eb08fe121c21a82cb096a126c01982930a1a00f420080cf08d6095428184248067107c20e834b077600ca01bc061060e021c30f82930a1a16d401b84870a2212d401f83b70c861192019c4b909ba0c7c04a839880531614006808700fe1454014836500ba04d428b837f00ce0b842d7858d08fe121c2428435092212d428f849b0a920ab414983610a1a07a40ff838d06860b340738033048a111417a4067810e145405e833f05ba144419682c701260fb40334029826a003415080bd0a1608ec05a81fd08fe10d4062848b0936009c0ad82ad02d606540f2850903560edc1d9802880ff0d74267807f0502047c2c483c900b6024c069850703b21444163860081a704f429340618536018203fc32f00fe0caa04ec5b508fe121c25a808708c210d424d849103fe003428a8513026a031417b830b055a017c04c809d05f2113a067c40101d902461a28090805b00b428940cb82360a7205fc03f05d902d60bd850a805b063c28540298a16144428b800f010e05ec0fe847f0b6e122c0168029004902a6149822880eb0e34166842a801b004c28c8075001a0a8c09a812b010e02a418582650a0e145420f835f016a143413485b503fe042c24384af08da12d417c8348816b0c6c05e8603017602d203ac00d054602a428581fd02f611fc24584b909ed003612e80a900ea021c007830b04ca142c20f834b087e024c04c80b50a1a16d40ff847f090e121400684b9096a147c05282f903fe003c13285550a2e0dfc1f784010482120c0ae8393071102d629680850682093a054c51304ca152204bc34701fd01f62cf8609021d01d6043817b013e1202033c45f0b4d018620f841d06be0dca027c209036615e2023c0890169009610b821902ee05d404b4013809e004c012850b04de0fd406b830104ba063c289833100cd0096027801308060a840128047001e0184043825d06d20c042c6847f090e10d429984b5093601d41be837702460d2c05482ad0a1207941db83d9077605f420b40758026003c150840300c2097402783010b1a121428f848708c2021c02380250256034c28980750a2e01f405f809306ae0caa03ec37f004e02a403e850880cf0d5c1bb40478026011c12e858c808f004c027802504ca09ac286800f0542100c030808706020b3c28380470812019a03ec3b70b85019e24384b508c211fc25c8087001e02f4150856d030e009c04980670a26119405282c305a60baa033c075045608c411f81a5030206841e64047860202f415080fd025606bc1bb806706fa05641ab834106b60b7c06780590b71009602782e10026100c01284230a2a0cc428981bb061601f4043825d0b1a11fc2438485086a12e423084b508fa126c2cb82f9059a034c28380cb02460aac2fa834b063e0264023850d0bf206f2023c1c3008e13a2065c5af0196030a069c30b0026163424384b50b2e0b3404384350936118402782e1025615b40c380cb855a027402f80a903ce110203ec04f004a108c28a83310a260c2c20181bb0602004c05e82a104ca0a9415482a70812021c2c685af087e11fc2438485004e024c25c84b5086e02942cb82d305860bb41d383b70a1208fc22b402584ba013c00984030542003c030808706d20cc4289830b00fa00942c6847f090e10d429984b5093605f4158841102460d2c2fa407d809e0b84009826504d609cc138850d00fa031e167850680fb04ac04380f30b1a069c2b6848703da12d403e844080eb0b641d8816280cf0c040178158809f09742888013010e0b1c1098487090a12d428f80d2806f0c2c02785b4806302042d74025825602042ac82b08027003c20182a10a0a001c0098517004a14241d98031066e0c0403a83d903e205042b440318a0a003c20182a1000e004c01285090062142c137825d0a2e0ecc0dc847f091614cc0ad816b006e019c1f1839f07760f1c20b845306960de2033c505001e) (ReplayFast.packedGroup 6 0x69c0d981a50679028e069810e80df028c03740b783fa18da005c3ab0015021e04381aa80e318642f4405f84ca076c13f400b82e601c42718489091e11542a5800b00bd02d60d281ae8167062c07e81c88153062c0e3409f84c61842043c56501e501f60948137089501ce0e880de8047008c28540118022142a012c44104f20092037c26d043101561e8841a8017002c0ce4045840e0342016c09f057100560a0814303650046284801500460114016807d030208cc282806f00aa0a24008406f822e14342ef850704b207fc037830306c21844289406f810e045c286806f0bbe141c0c08233002204e415f806b00b6046408e834704b207fc0398611090e144c25a859d065e0cac173851080df07fc1d383b70a220dfc03740118a32045c28685df0a0e096413285cb00ba0164008851080ab01540e982be80fb00b401180150a1218cc03e827d0a1a07fc2e582330b8214441bf83a900dd01f6119822880df0b1c12b803280ab055c15f4011810207fc1bf83a90422004402a847e808b14240fb802c8073060c0d9402d802a1414006850e804f121c24284b50a3e1682011c509002a003c06480ff0a0a18cc006850f046607ac0c281f70a1a06ac310813d04ae07fc1168027008a099414480930422017428c847f090e0ffc248853308c212d41228243018204340d881b50866132427583c1081e105c0bd836d06a90056284801501fe032405440158a12018c28780130a3201bc18d823701ae008c2888041076e02a40c0801500ae154200ac3b703e204c402d801502cd008e284806f004605ac0d440238a1208dc031850f00261464037831b0072008c095850d04a61544116822900ba024c13281ff07520b540d481bf09a6124425c860b06420c8c0e783e5069e1754016403980de0c6c06b812b046e01f42888039045a024c0f140a980c6143c0098519046e14ac2a8407d876e01f201cc16b035201ba011c0630a1e004c28c806f063608dc2b5862901520a4c0598551012602bc0b580ff01ae008c28880130a3213d401c4015860a0052059c0630a1e004c28c8237030e0e0405440ad82ba06ca03ec04103220752011c0bf004604c2037c513016601bc19a807d01a6049203ec51300fa02cc1978013013b0d8428c406f8a2616b428980cd046e02cc2a68009015a02dc037859101fe150c035807b02d602d429f807d013a004c28c856b0832143406783a707b1033e1bf81ff001e0b4c1cd84e309120842066c5130b5a02d405b82370a2601bc00f859101fe046c0b080d2816f02d428980b3046e038c020803b0b22060407f805b0242034c19440b58b32144a055c2fb0b49027612e807d8a1e018e04e807d00c6144405580b7036d02ae0318511008208dc06d80ab0b9608942e040ab813a018c288804101b602bc27c82b6813b01f405580cf06fe018c28880b50a260104283809d0a1a173c185808901b601cc23f848700ce12d428c82470512076204ec07d015609f428380630a2201042e780db019a027206dc2370a8204ec06d40cd80c6144405a85130616033c095809303b20d341238609063d02de0af806c8157018c28880b50a26010411b80ab0a8204ec07280db00f602342838247096e122403985630a1901ce0ff811280c701f4067823705c2034c0e180b300c61504066854d0a1a04ec07180db034201ec00f81b7001201cc28385f7016e1894132800f03fe09641a3851900ba0d2c10883ff08fe121c2488533096a091420b831901d20ef41df82c50a61070e06781c30126144c09581e2813b027428c41e385aa171c22881be83b308dc05784f90401070e11b85410276033407181d905c2070a066c07d046e067c01d85cb044d01f6066807c81cb01040c880e2819b07bc06640cf81ca033a065c41b083e0a6c2b781e3019507b60f681e70861080e0d981af03160cf20f7c1ef027500660828019020d08060aa82be83b308cc0fb81d9057107ae11980ff0c4d02de2e585d1016d079613f824883bb0f44210405983f201620edc05d004907662e5815700f90156248805483af03ac24141ad832a06b20a1c14302ae016a0eac18b05e107360a781b2802f062c07e81950216005c0e641c982ae050c0e4417b86160be4188415982f605620e9c14300b50736085819505d1072e0c785668393016c0f9810307b1071e0c88155034d015612d805480570eac015402587f20092066c2390199033e11c80ce82f708d40bd406d876e01b205ac235016901f6119807c838b097430741c386d20ce20dec369067506ee1b4830883730da41b341b386f614520d7c3790a2906b61bb8514834f0df428a415782ae14520a1c1430a2906961ab851482ab055428a41a1866614520cac3310a29064619b8514831f0c1c28a418b860214520c1c35b0a2905761ac8514829f053c28a406183ee01820a8c263041501b60fb81828037183c242843708fe122c1bf801b07560544036401b86fe0eb400d40cd827606040668540819f05740674187815615aa0c2c0ff046617042e5813c830708e42df417b82f604fc0f9417f819203b208bc2330c1a09f40b482bb03de045a02ac04f00a9047e05c811f02320af20bec27f049505ee0ac82b9050a04ea0aec13d0076172a04ec2890139056611a82bb058207ec2e54151859a017a0a6c1e509f5044e12c8210813f)) (q (ReplayFast.packedGroup 6 0x34c1dd82650166006410b82190a1a01740bb809b012a14c2005c0b501e100260058009000e000428880ab01c605642858165002a11cc0a682bc801700242888509002206fc0fe8007001a136c24481508013001c004800b04c6142405b850b003602b4011401b846a02c409d801d0066016a005c00700120b8428480e3017a0564285800b0776005415e80cd019607ca00ac265016617ac0bc4009800e010411c806303ee0edc004800703ee08e415c400d81c608e415d80270181001e003850e801315c40434007801a141400480150002064c00d801103fa030c04f8511000e144a00dc193002202241a3800f04c204bc0e281fd08fe121c21a80c3013e122c21c849b0a22144c04b81010096012400d850d0aa6016407480eb03ce00a200dc3b7007e027406940098a1e003428280150002143c0c98011038a11fc24580210312024c0ad84850a3e12e400482e1003605dc0ba802f0a26014404e832a805f071423f848b031210d424d81fd04ba0c2c03780a1011610b421481ed00fa0ab2010c26504ce031c286401b876e003c0548021000e035404085130696048402d80a505a600e2004c193002214440df80c90152008409a80d504ca0024090818902b607c4049816b005e02fc0dd806b006e00ec06e4009811e023400440158a12143c00a800104c204bc0f4804701120d1c24384350872126c04b8101055a012c024804d04ca00840888047090a147c21b847f09ba003c13081e906fe0eac00d8073033617ec079827a802b0004287805304ba003c021850d03fe1604290801508fe02a407e81150972035407085130696132a029c25d03d218c4285820b003611fc21a80a90916126c067826505fe056c156816d02e201f41b78079014e10a2021c099018d00ce057862c802b144400a82c701e900be05480c907b100b602d80e50579009e0fa8018804702c406740218152033a00ec1fb057d006605c80b500b5001605880d28007000c05480cf017207cc05a805b005e02c405980d5013a0b6c07083a70bd61444318807b0065000e00c80270006042c16980050001006600c805701f205f200cc001004e000c08580d900320d0c06f863101ad0066013800302160b4c0008159000a031426380fb010a02ec13e8230800b144c28681990c0e164a001c02701fa039c0708103005a000c00c8239031a001416880528033009c07e80e10206000c09d83d30581000e016802701fa038408180e7008607dc00181a3033e153c09840038002009c07e80e107a2058c0de80e7010a00b402181f7032605ac17682d1003a0084001811f065e0d0412680ef004600642864043820603f40c6823d000a0b441e983d10582010c176402d804e03f4070810301ce00040ac81450a0a02141e983d1018a058c0de802d02660cbc091811d00b6019407282ed01060b0c284850d04c616bc1f5819700ed00b611282230059035e085809f0a25005e28680170a15009e28880270a12008c0fe81f700020b1c06180a3018218ca051c0a30a95030e04485a304c61572013c511002a009c03dc07b0c660b1c04480e3071e136c076848901be164c2864027858e181401385050a96056428540c18472038c160402f81fa00ba05fc0a902fd00fe06081f10186016c04c803f010202a4043837f007e0c14285823b038a121428f838d058602fc179833501ad03d62ba838e81e705bc0eb40f1815a033a077c1090a0d03b60828506811f023c28340e58296141a071c1470a0d0236046850681bf03dc28340db81de141a06cc4030371035620d851881a7107c28c40cf883a1462066c4210a31032e1b1851881870a5428c40c1852e146205cc28d0a3102d6145851881670a0c28c40b185121462056c3c90a3102a606c851881330a4c28c401b801a006a034c34700d101661028058812b10041dc406f87f601ba015c605005502060fc80ce80d3020c096810080cf0c6c170804100a214e406184f9027e02c202cc267042d00a6014843080ab02040a4405387a20f3c04a403982060784076401784ae005a00cc5cd091a01a200bc60f091a173200ac3af0a21000600c80150a32014c2828055002e143412b84c5090e12d423f83ff0c66062c00080b306fe019c18580390a25000625c81ff001e069c0d981950696144c185857b01320be404580cd0001005e02a80530c66005c068854b0a0e137c285401780aa00640c5801508fe121425c851f002e15fc1d383ab0a1207dc02c85350272077c0f2401780aa00640c580530a0a02cc00b81b30a260d2c1a0847902d2142a00cc0530c6600642888507058e0524051c027090e121425a851f01a60e3201cc1a50359006602a814f0072014c00a80c1031e0f5c00c82bd068203dc07880f50b96080c14f80b9047a028c197405380aa055405480ad03420b6c029803901aa04141a081cd05fa0f541e880e10a260b8c2884053815a068402a80a900a500e602a82c103e60f5c01c40ad80aa02a40aa80b5034e06bc0c783410032014e2838513015a144200cc1070032014a056c089024e034202ac01501b6146200ac15d00aa00540e581dc80ab057402a850f0196003428281530159032e06581b281b7004c28740d387d20e1418a4033858e0844019848707d212d42eb4007866a042c00340d181120522067c3b7005d033620084c28183) (q (ReplayFast.packedGroup 3 0x14009850f0012000c005827d018d002e28685eb0079001e0048215000a004c2878003000e05cc071801700160994038858e80170af412580db03e5002600881fd000a004c287850903ee000c060837f0a0a18cc00a847f090a122c28f8009018e017c16680a28013124424581fd001e001428685eb07fe09dc1228045009e09d403a40078a1600ac2824005800a000c0034005801a002400283ab06fe141402a85ed09090016003800d00121414005802b0a1602c4011800507a6032c016400d8002001c004800c802b0044319854a801b00440fe8505001e0dfc319854b08fe121c2d5848b096a144c048809d01aa) (ReplayFast.packedGroup 2 0x7000a004c28780030002070406840018002001c00280130a1e000c0558511068e02241318509002207f42a5861108fe121c289848b08c210e4004850500fe01a4053803100920092004c3b703ee0014009823900c20144020806d00ce14340b3816b003e00d2003c0070a16)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2190832 : (runProg 5 (evenMask 217) (s2190832,get4 s2190832 0) p2190832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h60 h118 h120 h122 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u110 := (R u126 (R u122 (R u118 Z3201 118) 122) 126)
  have u94 := (R u126 (R u122 (R u118 Z3202 118) 122) 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u22 := (R (R (R Z4014 u60 60) u86 86) u124 124)
  have u26 := (R (R (R Z4031 u60 60) u90 90) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u42 := (R (R (R Z4137 u60 60) u106 106) u124 124)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u18 := (R u50 (R u26 (R u22 Z882 22) 26) 50)
  have u109 := (R (R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103) u117 117)
  have u45 := (R u109 Z2276 109)
  have good : Claims4 f s2190832 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 (R u26 Z1244 26) 57),(R u57 Z3123 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u26 Z452 26),Z1582,Z3564,(R u26 Z452 26)⟩,⟨Z678,(R u120 Z2054 120),Z3886,Z678⟩,⟨Z948,(R u57 (R u50 Z2493 50) 57),Z948,Z948⟩⟩,⟨⟨(R u65 Z70 65),Z1373,(R (R Z3262 u123 123) u128 128),(R u65 Z70 65)⟩,⟨Z509,Z1606,Z3651,Z509⟩,⟨(R u71 Z751 71),(R Z2194 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1001,(R Z2643 u113 113),Z1001,Z1001⟩⟩,⟨⟨Z187,Z1462,Z3351,Z187⟩,⟨(R Z568 u44 44),(R (R Z1658 u94 94) u128 128),Z3724,(R Z568 u44 44)⟩,⟨Z791,(R u109 (R u101 Z2317 101) 109),Z791,Z791⟩,⟨(R (R u22 (R Z1098 u18 18) 22) u54 54),(R (R Z2829 u39 39) u56 56),(R (R u22 (R Z1098 u18 18) 22) u54 54),(R (R u22 (R Z1098 u18 18) 22) u54 54)⟩⟩,⟨⟨(R u7 Z344 7),(R u22 Z1514 22),Z3437,(R u7 Z344 7)⟩,⟨Z596,Z1818,Z3791,Z596⟩,⟨(R u65 Z849 65),(R u109 Z2420 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1172 71),(R u57 Z2922 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z1253 57),Z3221,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u42 (R u26 Z459 26) 42),Z1586,Z3570,(R u42 (R u26 Z459 26) 42)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R Z2059 u102 102) u103 103),(R (R Z3996 u60 60) u124 124),(R (R Z703 u94 94) u110 110)⟩,⟨Z958,(R (R (R u50 (R Z2563 u18 18) 50) u54 54) u58 58),Z958,Z958⟩⟩,⟨⟨Z156,(R (R Z1389 u89 89) u123 123),Z3319,Z156⟩,⟨(R Z519 u3 3),Z1616,Z3663,(R Z519 u3 3)⟩,⟨Z768,(R Z2218 u105 105),Z768,Z768⟩,⟨Z1018,(R u50 Z2650 50),Z1018,Z1018⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z1495 u89 89) u94 94) u125 125),Z3382,(R u22 Z261 22)⟩,⟨Z575,(R u50 Z1728 50),Z3757,Z575⟩,⟨Z797,(R (R Z2353 u45 45) u62 62),Z797,Z797⟩,⟨(R u7 Z1137 7),(R u120 Z2841 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1555,Z3446,(R u71 Z368 71)⟩,⟨Z602,Z1865,Z3824,Z602⟩,⟨(R (R (R Z916 u86 86) u90 90) u114 114),Z2435,(R (R (R Z916 u86 86) u90 90) u114 114),(R (R (R Z916 u86 86) u90 90) u114 114)⟩,⟨(R u22 Z1193 22),(R u57 Z2926 57),(R u22 Z1193 22),(R u22 Z1193 22)⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),(R (R u26 (R Z1313 u18 18) 26) u58 58),Z3234,(R Z61 u18 18)⟩,⟨(R (R Z491 u90 90) u106 106),Z1591,Z3589,(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z719 7),(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R Z4111 u60 60) u124 124),(R u7 Z719 7)⟩,⟨(R Z969 u67 67),Z2594,(R Z969 u67 67),(R Z969 u67 67)⟩⟩,⟨⟨(R Z163 u3 3),(R (R Z1393 u89 89) u123 123),Z3327,(R Z163 u3 3)⟩,⟨Z526,(R Z1629 u28 28),Z3689,Z526⟩,⟨Z775,Z2254,Z775,Z775⟩,⟨(R u22 Z1025 22),(R u120 Z2679 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩⟩,⟨⟨Z284,(R u26 Z1501 26),Z3388,Z284⟩,⟨Z579,(R (R (R (R Z1763 u97 97) u102 102) u106 106) u114 114),Z3763,Z579⟩,⟨Z801,Z2392,Z801,Z801⟩,⟨(R u7 Z1149 7),(R u120 (R u118 Z2888 118) 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z395 1),Z1562,Z3503,(R u1 Z395 1)⟩,⟨(R u109 Z629 109),Z1869,Z3854,(R u109 Z629 109)⟩,⟨Z922,(R Z2458 u44 44),Z922,Z922⟩,⟨(R u120 Z1215 120),(R u57 Z3010 57),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1364 u28 28),Z3257,(R u65 Z66 65)⟩,⟨Z497,Z1597,Z3615,Z497⟩,⟨(R u71 Z736 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z4166 u60 60) u124 124),(R u71 Z736 71)⟩,⟨(R (R Z991 u18 18) u28 28),Z2616,(R (R Z991 u18 18) u28 28),(R (R Z991 u18 18) u28 28)⟩⟩,⟨⟨Z182,Z1437,Z3337,Z182⟩,⟨(R Z540 u67 67),(R (R Z1654 u94 94) u128 128),Z3716,(R Z540 u67 67)⟩,⟨Z785,(R (R Z2270 u106 106) u124 124),Z785,Z785⟩,⟨Z1038,(R Z2722 u54 54),Z1038,Z1038⟩⟩,⟨⟨(R u71 Z321 71),(R u26 Z1506 26),Z3425,(R u71 Z321 71)⟩,⟨Z592,Z1799,Z3782,Z592⟩,⟨Z805,(R u109 Z2411 109),Z805,Z805⟩,⟨(R u71 Z1165 71),(R (R u120 Z2910 120) u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1571,Z3515,(R (R Z436 u89 89) u105 105)⟩,⟨(R u109 Z641 109),(R u37 Z1910 37),Z3875,(R u109 Z641 109)⟩,⟨(R Z938 u3 3),(R (R Z2484 u110 110) u128 128),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u120 Z1227 120),(R u57 Z3014 57),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 (R u26 Z1245 26) 57),Z3211,(R u65 Z21 65)⟩,⟨(R u42 Z453 42),Z1583,Z3566,(R u42 Z453 42)⟩,⟨(R Z700 u110 110),Z2055,Z3888,(R Z700 u110 110)⟩,⟨Z950,(R u57 (R u50 Z2497 50) 57),Z950,Z950⟩⟩,⟨⟨(R u65 Z71 65),Z1375,Z3274,(R u65 Z71 65)⟩,⟨Z512,Z1609,Z3653,Z512⟩,⟨Z758,(R Z2195 u44 44),Z758,Z758⟩,⟨Z1004,(R (R Z2644 u113 113) u123 123),Z1004,Z1004⟩⟩,⟨⟨(R Z188 u67 67),Z1469,Z3353,(R Z188 u67 67)⟩,⟨(R (R Z569 u28 28) u44 44),Z1712,Z3743,(R (R Z569 u28 28) u44 44)⟩,⟨Z794,(R (R (R u109 (R Z2325 u105 105) 109) u110 110) u125 125),Z794,Z794⟩,⟨(R (R u22 (R Z1102 u18 18) 22) u54 54),(R (R Z2830 u39 39) u56 56),(R (R u22 (R Z1102 u18 18) 22) u54 54),(R (R u22 (R Z1102 u18 18) 22) u54 54)⟩⟩,⟨⟨(R u71 Z363 71),(R u26 (R u22 Z1517 22) 26),Z3439,(R u71 Z363 71)⟩,⟨Z597,(R Z1839 u44 44),Z3792,Z597⟩,⟨(R (R Z859 u89 89) u113 113),(R u109 Z2424 109),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u71 Z1175 71),(R u57 Z2923 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R u26 (R Z1310 u18 18) 26) u28 28) u58 58),Z3225,(R u1 Z37 1)⟩,⟨(R u42 (R u26 Z460 26) 42),Z1588,Z3572,(R u42 (R u26 Z460 26) 42)⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 (R u42 Z2067 42) 57),(R (R Z4047 u60 60) u124 124),(R (R Z704 u94 94) u110 110)⟩,⟨Z961,(R (R u50 (R Z2565 u18 18) 50) u58 58),Z961,Z961⟩⟩,⟨⟨Z158,(R (R Z1390 u89 89) u123 123),Z3321,Z158⟩,⟨Z522,Z1626,Z3665,Z522⟩,⟨Z770,(R (R Z2219 u105 105) u123 123),Z770,Z770⟩,⟨Z1021,(R u50 Z2651 50),Z1021,Z1021⟩⟩,⟨⟨(R u22 Z264 22),(R (R (R Z1496 u89 89) u94 94) u125 125),Z3384,(R u22 Z264 22)⟩,⟨Z576,(R u50 (R u42 Z1729 42) 50),Z3758,Z576⟩,⟨Z798,Z2382,Z798,Z798⟩,⟨(R u7 Z1139 7),Z2850,(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z369 71),Z1557,Z3456,(R u71 Z369 71)⟩,⟨Z605,Z1866,Z3825,Z605⟩,⟨Z917,Z2439,Z917,Z917⟩,⟨(R u22 Z1194 22),(R u57 Z2927 57),(R u22 Z1194 22),(R u22 Z1194 22)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R u26 (R Z1314 u18 18) 26) u28 28) u58 58),Z3235,(R u65 Z63 65)⟩,⟨Z493,Z1592,Z3610,Z493⟩,⟨(R u7 Z722 7),(R (R (R u42 Z2140 42) u44 44) u58 58),(R (R Z4144 u60 60) u124 124),(R u7 Z722 7)⟩,⟨Z970,Z2604,Z970,Z970⟩⟩,⟨⟨(R Z164 u3 3),Z1425,Z3328,(R Z164 u3 3)⟩,⟨Z529,(R Z1631 u28 28),Z3708,Z529⟩,⟨Z776,Z2256,Z776,Z776⟩,⟨(R u22 Z1028 22),(R u120 Z2680 120),(R u22 Z1028 22),(R u22 Z1028 22)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),(R u22 Z1502 22),Z3390,(R (R (R Z296 u69 69) u86 86) u102 102)⟩,⟨Z582,Z1765,Z3775,Z582⟩,⟨Z802,Z2401,Z802,Z802⟩,⟨(R u71 Z1158 71),(R u120 (R u118 Z2889 118) 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨(R u1 Z398 1),Z1563,Z3509,(R u1 Z398 1)⟩,⟨Z631,Z1870,Z3861,Z631⟩,⟨Z926,(R Z2460 u44 44),Z926,Z926⟩,⟨(R u120 Z1217 120),(R u57 Z3011 57),(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1365 u28 28),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z67 65)⟩,⟨Z499,Z1598,Z3616,Z499⟩,⟨(R u71 Z739 71),Z2170,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z992 u18 18) u28 28),Z2618,(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩⟩,⟨⟨Z184,(R (R Z1443 u90 90) u124 124),Z3338,Z184⟩,⟨(R Z541 u67 67),(R (R Z1655 u94 94) u128 128),Z3718,(R Z541 u67 67)⟩,⟨Z787,(R (R Z2272 u106 106) u124 124),Z787,Z787⟩,⟨Z1041,Z2806,Z1041,Z1041⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u22 Z1508 22),Z3427,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z593,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3783,Z593⟩,⟨(R u1 Z827 1),(R u109 Z2412 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z1167 71),(R u57 Z2919 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z440,Z1579,Z3528,Z440⟩,⟨(R u109 Z644 109),(R u37 Z1912 37),Z3880,(R u109 Z644 109)⟩,⟨(R Z943 u3 3),(R (R Z2485 u110 110) u128 128),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u120 Z1228 120),(R u57 Z3015 57),(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z1248 57),Z3215,(R u65 Z22 65)⟩,⟨(R u26 Z454 26),Z1584,Z3568,(R u26 Z454 26)⟩,⟨(R (R Z701 u94 94) u110 110),(R u120 Z2056 120),(R (R Z3957 u60 60) u124 124),(R (R Z701 u94 94) u110 110)⟩,⟨Z952,(R u50 Z2544 50),Z952,Z952⟩⟩,⟨⟨Z87,Z1384,(R (R (R Z3285 u56 56) u60 60) u62 62),Z87⟩,⟨(R Z514 u3 3),Z1610,Z3658,(R Z514 u3 3)⟩,⟨Z759,Z2201,Z759,Z759⟩,⟨Z1005,(R (R Z2646 u113 113) u123 123),Z1005,Z1005⟩⟩,⟨⟨(R Z189 u67 67),Z1470,Z3359,(R Z189 u67 67)⟩,⟨(R (R Z572 u28 28) u44 44),(R u42 Z1723 42),Z3746,(R (R Z572 u28 28) u44 44)⟩,⟨Z795,(R u42 Z2340 42),Z795,Z795⟩,⟨Z1129,(R u120 Z2837 120),Z1129,Z1129⟩⟩,⟨⟨(R u71 Z365 71),Z1553,Z3443,(R u71 Z365 71)⟩,⟨Z598,(R Z1842 u44 44),Z3801,Z598⟩,⟨(R (R (R Z912 u86 86) u90 90) u114 114),Z2427,(R (R (R Z912 u86 86) u90 90) u114 114),(R (R (R Z912 u86 86) u90 90) u114 114)⟩,⟨Z1182,(R u57 Z2924 57),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u26 Z1311 26) u28 28) u58 58),Z3230,(R u1 Z39 1)⟩,⟨Z467,Z1589,Z3574,Z467⟩,⟨(R u7 Z707 7),(R u57 (R u42 Z2074 42) 57),(R (R Z4062 u60 60) u124 124),(R u7 Z707 7)⟩,⟨(R Z964 u67 67),(R (R (R u50 (R Z2566 u18 18) 50) u54 54) u58 58),(R Z964 u67 67),(R Z964 u67 67)⟩⟩,⟨⟨Z159,(R (R Z1391 u89 89) u123 123),Z3322,Z159⟩,⟨Z523,(R Z1627 u28 28),Z3666,Z523⟩,⟨Z771,(R (R Z2220 u105 105) u123 123),Z771,Z771⟩,⟨Z1022,Z2657,Z1022,Z1022⟩⟩,⟨⟨(R u22 Z267 22),(R (R (R Z1498 u89 89) u94 94) u125 125),Z3385,(R u22 Z267 22)⟩,⟨Z577,(R u50 (R u42 Z1732 42) 50),Z3759,Z577⟩,⟨Z799,Z2388,Z799,Z799⟩,⟨(R u7 Z1146 7),(R (R Z2858 u103 103) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨Z386,Z1559,Z3477,Z386⟩,⟨(R (R Z621 u5 5) u45 45),Z1867,Z3830,(R (R Z621 u5 5) u45 45)⟩,⟨Z919,Z2445,Z919,Z919⟩,⟨(R u22 Z1196 22),(R u57 Z2928 57),(R u22 Z1196 22),(R u22 Z1196 22)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,Z3236,(R u65 Z64 65)⟩,⟨Z494,Z1594,Z3613,Z494⟩,⟨(R u7 Z725 7),(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R Z4150 u60 60) u124 124),(R u7 Z725 7)⟩,⟨Z976,Z2613,Z976,Z976⟩⟩,⟨⟨Z178,Z1426,Z3333,Z178⟩,⟨Z535,(R Z1632 u28 28),Z3713,Z535⟩,⟨Z777,Z2258,Z777,Z777⟩,⟨(R u22 Z1032 22),Z2683,(R u22 Z1032 22),(R u22 Z1032 22)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1503,Z3408,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z588,Z1773,Z3776,Z588⟩,⟨Z803,(R (R Z2404 u39 39) u45 45),Z803,Z803⟩,⟨(R u71 Z1161 71),(R u120 (R u118 Z2897 118) 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z401 1),Z1565,Z3510,(R u1 Z401 1)⟩,⟨(R u109 Z632 109),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u45 45),Z3866,(R u109 Z632 109)⟩,⟨Z932,(R Z2461 u44 44),Z932,Z932⟩,⟨Z1225,(R u57 Z3012 57),Z1225,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1367,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z68 65)⟩,⟨Z500,Z1600,Z3619,Z500⟩,⟨(R u71 Z740 71),(R Z2191 u44 44),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z994 u18 18) u28 28),(R (R Z2641 u113 113) u123 123),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩⟩,⟨⟨Z185,(R (R Z1444 u90 90) u124 124),Z3339,Z185⟩,⟨Z546,(R (R Z1656 u94 94) u128 128),Z3719,Z546⟩,⟨Z788,(R (R Z2273 u106 106) u124 124),Z788,Z788⟩,⟨Z1060,Z2817,Z1060,Z1060⟩⟩,⟨⟨Z334,(R u26 (R u22 Z1511 22) 26),Z3432,Z334⟩,⟨Z594,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3784,Z594⟩,⟨(R Z833 u18 18),Z2414,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u71 Z1169 71),(R u57 Z2920 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z1580,Z3531,(R u42 (R u26 Z450 26) 42)⟩,⟨Z652,Z2011,Z3881,Z652⟩,⟨Z945,(R (R Z2487 u110 110) u128 128),Z945,Z945⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z3116 57),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z1251 57),Z3219,(R u65 Z31 65)⟩,⟨(R u42 (R u26 Z456 26) 42),Z1585,Z3569,(R u42 (R u26 Z456 26) 42)⟩,⟨(R (R Z702 u94 94) u110 110),(R u120 Z2057 120),(R (R Z3977 u60 60) u124 124),(R (R Z702 u94 94) u110 110)⟩,⟨Z954,(R (R (R u50 Z2562 50) u54 54) u58 58),Z954,Z954⟩⟩,⟨⟨Z141,(R Z1388 u89 89),Z3318,Z141⟩,⟨(R Z515 u3 3),Z1615,Z3661,(R Z515 u3 3)⟩,⟨Z764,(R (R Z2217 u105 105) u123 123),Z764,Z764⟩,⟨Z1017,Z2647,Z1017,Z1017⟩⟩,⟨⟨Z247,Z1487,Z3372,Z247⟩,⟨Z574,(R u50 (R u42 Z1726 42) 50),Z3756,Z574⟩,⟨Z796,(R u42 Z2342 42),Z796,Z796⟩,⟨(R u7 Z1135 7),(R u120 Z2839 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1554,Z3445,(R u71 Z366 71)⟩,⟨Z599,Z1849,Z3823,Z599⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R Z2433 u103 103),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u22 Z1184 22),(R u57 Z2925 57),(R u22 Z1184 22),(R u22 Z1184 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z3233,(R u1 Z42 1)⟩,⟨Z477,Z1590,Z3579,Z477⟩,⟨(R u7 Z716 7),(R u42 Z2126 42),(R (R Z4076 u60 60) u124 124),(R u7 Z716 7)⟩,⟨(R Z966 u67 67),(R (R (R u50 (R Z2567 u18 18) 50) u54 54) u58 58),(R Z966 u67 67),(R Z966 u67 67)⟩⟩,⟨⟨Z161,(R Z1392 u123 123),Z3324,Z161⟩,⟨Z525,(R Z1628 u28 28),Z3670,Z525⟩,⟨Z774,(R (R Z2222 u105 105) u123 123),Z774,Z774⟩,⟨Z1023,(R u50 Z2663 50),Z1023,Z1023⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1499 u89 89) u125 125),Z3386,(R Z269 u5 5)⟩,⟨Z578,(R (R (R (R Z1759 u97 97) u102 102) u106 106) u114 114),Z3762,Z578⟩,⟨Z800,Z2389,Z800,Z800⟩,⟨(R u7 Z1148 7),(R u120 (R u118 Z2886 118) 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩,⟨⟨Z387,Z1560,Z3501,Z387⟩,⟨Z628,Z1868,Z3833,Z628⟩,⟨Z921,Z2451,Z921,Z921⟩,⟨Z1213,(R (R u57 Z2929 57) u58 58),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1363 u28 28),Z3237,(R u65 Z65 65)⟩,⟨Z496,Z1595,Z3614,Z496⟩,⟨(R u71 Z733 71),(R (R u42 Z2142 42) u58 58),(R (R Z4159 u60 60) u124 124),(R u71 Z733 71)⟩,⟨Z989,Z2615,Z989,Z989⟩⟩,⟨⟨Z181,Z1428,Z3335,Z181⟩,⟨Z538,(R Z1653 u94 94),Z3715,Z538⟩,⟨Z778,Z2267,Z778,Z778⟩,⟨Z1034,(R u120 Z2692 120),Z1034,Z1034⟩⟩,⟨⟨(R u71 Z320 71),(R u26 (R u22 Z1505 22) 26),Z3424,(R u71 Z320 71)⟩,⟨Z591,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3780,Z591⟩,⟨Z804,(R u109 Z2409 109),Z804,Z804⟩,⟨(R u71 Z1163 71),(R u120 (R u118 Z2901 118) 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z410,Z1566,Z3512,Z410⟩,⟨(R u109 Z635 109),(R u37 Z1907 37),Z3868,(R u109 Z635 109)⟩,⟨Z935,(R (R Z2482 u110 110) u128 128),Z935,Z935⟩,⟨(R u120 Z1226 120),(R u57 Z3013 57),(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1372,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z69 65)⟩,⟨Z503,Z1605,Z3620,Z503⟩,⟨(R u71 Z748 71),(R Z2193 u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z999,(R (R Z2642 u113 113) u123 123),Z999,Z999⟩⟩,⟨⟨Z186,(R (R Z1446 u90 90) u124 124),Z3341,Z186⟩,⟨(R Z567 u28 28),(R Z1657 u128 128),Z3722,(R Z567 u28 28)⟩,⟨Z790,(R (R Z2275 u106 106) u124 124),Z790,Z790⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),Z2824,(R (R (R Z1072 u69 69) u86 86) u117 117),(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 Z340 7),(R u26 Z1512 26),Z3433,(R u7 Z340 7)⟩,⟨Z595,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3789,Z595⟩,⟨(R u65 Z840 65),Z2418,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R u57 Z2921 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨Z451,Z1581,Z3563,Z451⟩,⟨Z675,(R (R Z2034 u39 39) u56 56),Z3883,Z675⟩,⟨Z947,(R u57 (R u50 Z2490 50) 57),Z947,Z947⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z3118 57),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2190832 ok2190832)
