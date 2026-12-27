import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 1414164371881811994) (lf 1585320401457348688) (lf 3440961)) (node (lf 1253525) (lf 581699) (lf 62129453998121) (lf 3187075)) (node (lf 6375858207) (lf 647239) (lf 13577312605488242360368) (lf 15033172008)) (node (lf 129205167038635) (lf 119311307448473) (lf 1157564758855778496) (lf 14227767375))) (node (node (lf 40134926082057) (lf 68723570745373) (lf 15772459235) (lf 3162443)) (node (lf 1761431) (lf 127008023060679) (lf 15906726115) (lf 12885426183)) (node (lf 35736342700049) (lf 101553901350691461298487312) (lf 991333) (lf 131952938975276)) (node (lf 4228259887) (lf 14967070931) (lf 3547567) (lf 117661971955796))) (node (node (lf 9961593105864873607174) (lf 69823216705567) (lf 1062977070777794724) (lf 3318163)) (node (lf 972865490711117960) (lf 128106595131529) (lf 110016382146554406048989228) (lf 116558433779736)) (node (lf 8264866511433774596240) (lf 1531274456545656852) (lf 17114816699) (lf 12885450816)) (node (lf 62126769446957) (lf 68725718491165) (lf 3277079) (lf 131956428636256))) (node (node (lf 14026940553) (lf 1581121) (lf 1071983720075411622) (lf 3309933)) (node (lf 51129237020685) (lf 1794255) (lf 69826438324327) (lf 117658213859356)) (node (lf 1368103) (lf 999917878962176150) (lf 140204578824383) (lf 14362001475)) (node (lf 1540244) (lf 69825498701855) (lf 3227943) (lf 16644014200)))) (node (node (node (lf 2483134469) (lf 1126004373065261210) (lf 1585320401323032608) (lf 3547567)) (node (lf 1745045) (lf 97926681115943859833552900) (lf 128108608659657) (lf 3416479)) (node (lf 12819095703) (lf 1695943) (lf 141303419314353) (lf 16643981352)) (node (lf 26941055131685) (lf 136904298930329) (lf 3187075) (lf 15034081376))) (node (node (lf 13423018121) (lf 103916399599773) (lf 13134568226422339960868) (lf 3178833)) (node (lf 84626873552489231146975240) (lf 1646665) (lf 15772442795) (lf 15301640199)) (node (lf 123705863954589) (lf 132505178546321) (lf 827477) (lf 105565599039546)) (node (lf 11745452199) (lf 9224371956933029675162) (lf 3244301) (lf 131955623329876))) (node (node (lf 1433759) (lf 106115691405487) (lf 1612349146718330950) (lf 3440993)) (node (lf 1270064574955225115) (lf 8560262138234951729288) (lf 132507057823949) (lf 126454038577176)) (node (lf 2885984291) (lf 990910679573217428) (lf 1711436585126035516) (lf 116561118134336)) (node (lf 62126769446929) (lf 123709890928797) (lf 3424537) (lf 126459138850916))) (node (node (lf 1237141) (lf 11806208975238779502624) (lf 57731273498665) (lf 3441009)) (node (lf 103914654638229) (lf 1679437) (lf 132507192090799) (lf 131951865233436)) (node (lf 15503581351) (lf 123709622509781) (lf 1153061708313116862) (lf 1015875)) (node (lf 12752044182) (lf 105785658223678075989245982) (lf 3506473) (lf 12752044182)))) (node (node (node (lf 188423) (lf 35738222026797) (lf 123709890961569) (lf 3260743)) (node (lf 14295474325) (lf 125908377247941) (lf 132506789388489) (lf 3539325)) (node (lf 35736342749213) (lf 53331750395977) (lf 9445818464107209818288) (lf 105564659515436)) (node (lf 90673421238059478307651596) (lf 9150593986187843141784) (lf 3260675) (lf 16107044943))) (node (node (lf 9887797112474236461060) (lf 864795044787617948) (lf 130307497681061) (lf 3408215)) (node (lf 10330428900450345598984) (lf 12101532526851584983048) (lf 68726792478765) (lf 85772107743256)) (node (lf 88521223381137) (lf 14430150867) (lf 140754200363224) (lf 117660227125306)) (node (lf 16040452263) (lf 53332555816989) (lf 3260687) (lf 123159664394326))) (node (node (lf 1187857) (lf 17114341567) (lf 131407277777123) (lf 3539297)) (node (lf 120409073885339) (lf 745549) (lf 1080994218401956012) (lf 139648178307096)) (node (lf 24741763391523) (lf 1761367) (lf 210015244632126) (lf 126456722931776)) (node (lf 106114751766673) (lf 1008927827197264028) (lf 3195163) (lf 139653278580836))) (node (node (lf 1728663) (lf 106115691421857) (lf 66527500755017) (lf 3539313)) (node (lf 2214846487) (lf 5167947789) (lf 140203773485287) (lf 11543085096)) (node (lf 89464347790445215167578120) (lf 136904298930391) (lf 141304358969537) (lf 117661166649416)) (node (lf 12752044182) (lf 140202833862871) (lf 3457325) (lf 12752044182)))) (node (node (node (lf 22541666164741) (lf 68723570860061) (lf 9445746397716005126304) (lf 3424585)) (node (lf 1253527) (lf 56630687899719) (lf 7449976939) (lf 3441023)) (node (lf 53328528777241) (lf 53331750363153) (lf 2056403) (lf 117659287601196)) (node (lf 8707709976289488486564) (lf 14967087323) (lf 3416479) (lf 1015887))) (node (node (lf 112161730035853) (lf 69823350956091) (lf 1062977070778040516) (lf 3539287)) (node (lf 720660063086346376) (lf 119311039013063) (lf 68727060930605) (lf 105563317338136)) (node (lf 123708011454621) (lf 1761491) (lf 140754200363224) (lf 131953878499386)) (node (lf 35737416622121) (lf 68725987057741) (lf 3195157) (lf 136353804124246))) (node (node (lf 9731940489) (lf 140200551866543) (lf 1071984270166999238) (lf 3457383)) (node (lf 1286173) (lf 12175328519692063703106) (lf 69826572574827) (lf 105563585773596)) (node (lf 55528088969221) (lf 188022327394326) (lf 141304358985951) (lf 139650862661696)) (node (lf 1080969475564880044) (lf 53332690034775) (lf 3490077) (lf 139653412798566))) (node (node (lf 15944596496389) (lf 1153027620231151776) (lf 62129454227497) (lf 3449251)) (node (lf 4228112411) (lf 15906480325) (lf 1974385) (lf 647208)) (node (lf 32438747504683) (lf 123709622493385) (lf 141303956250849) (lf 131954818023496)) (node (lf 66524279021593) (lf 8265145767599913156766) (lf 3326271) (lf 66524279021593))))) (node (node (node (node (lf 872488965) (lf 1414163272302936090) (lf 1585320401457348640) (lf 3473729)) (node (lf 14295441557) (lf 1613893) (lf 66527500509225) (lf 3219847)) (node (lf 10805829783) (lf 778319) (lf 13577312604388730732592) (lf 15301640232)) (node (lf 128654538801323) (lf 136903762026649) (lf 1157564758318907584) (lf 14228774996))) (node (node (lf 110511187435657) (lf 12953559227) (lf 15772475619) (lf 3195211)) (node (lf 14429708439) (lf 117661570236615) (lf 16846266603) (lf 13422362631)) (node (lf 53328528744465) (lf 132505178579145) (lf 991317) (lf 136350985551916)) (node (lf 7449468971) (lf 16846151899) (lf 3383707) (lf 123159530176596))) (node (node (lf 1302673) (lf 11732417495893935505438) (lf 1892455) (lf 3342687)) (node (lf 1269787) (lf 128107668906121) (lf 132507057873125) (lf 117657945423896)) (node (lf 8265006124671624773784) (lf 119311307530437) (lf 16846250171) (lf 109964048269376)) (node (lf 35737416572945) (lf 123709890978005) (lf 3326231) (lf 136354475212896))) (node (node (lf 11879587985) (lf 96716463925156082222497824) (lf 1908841) (lf 3285391)) (node (lf 51131384569877) (lf 1925327) (lf 69826438324271) (lf 123155772080156)) (node (lf 56627600613411) (lf 972895731106496662) (lf 1153061709118554334) (lf 15301640259)) (node (lf 1343636) (lf 69825364451415) (lf 3375401) (lf 139654620758136)))) (node (node (node (lf 4630618117) (lf 1126003273486385306) (lf 123710025212065) (lf 3178821)) (node (lf 10537345173) (lf 117111747322053) (lf 136905372803303) (lf 3441021)) (node (lf 14966579351) (lf 1827023) (lf 9445818464107210014928) (lf 1015848)) (node (lf 26941055082509) (lf 136903761928345) (lf 3195139) (lf 15301640271))) (node (node (lf 1155085) (lf 12953559213) (lf 130307766132963) (lf 3211601)) (node (lf 10330320810210796666888) (lf 44535120437257) (lf 16846250155) (lf 16107044871)) (node (lf 106113677910169) (lf 132506252353681) (lf 2039929) (lf 109963645616186)) (node (lf 12819226795) (lf 1810525) (lf 3162383) (lf 136353669906516))) (node (node (lf 1695903) (lf 106115691405471) (lf 1612349146718330918) (lf 3473761)) (node (lf 10671595675) (lf 8560262142083443769480) (lf 132507057823917) (lf 131951596797976)) (node (lf 2886000675) (lf 972894631594852500) (lf 2089087) (lf 117660629778496)) (node (lf 106114751783085) (lf 123709890863261) (lf 3473689) (lf 131956697071716))) (node (node (lf 1269909) (lf 11806208975238511067168) (lf 66528037642343) (lf 3457393)) (node (lf 8117288054694580748428) (lf 5436448837) (lf 140203907735783) (lf 136349911810076)) (node (lf 15436464295) (lf 119311441764553) (lf 1148555359906676926) (lf 13422420040)) (node (lf 1556646) (lf 123710025195735) (lf 3522857) (lf 1556646)))) (node (node (node (lf 319495) (lf 35738222026781) (lf 141302345474257) (lf 3342663)) (node (lf 1237015) (lf 116561924391109) (lf 136904835899593) (lf 3359103)) (node (lf 35736342749209) (lf 62127843418185) (lf 9445818464106941382832) (lf 109962706092076)) (node (lf 90673421238059478307602444) (lf 6376104027) (lf 3293443) (lf 16107823216))) (node (node (lf 9887797121270329483268) (lf 1564735) (lf 125909316706469) (lf 3424599)) (node (lf 10330428900450345582600) (lf 12101532530700077023240) (lf 68727060930661) (lf 10200875032)) (node (lf 106113677893785) (lf 14698586323) (lf 17181909224) (lf 123157785346106)) (node (lf 16040583343) (lf 53332555767885) (lf 3293455) (lf 125358687682646))) (node (node (lf 1140957193) (lf 140200686117039) (lf 128108608643239) (lf 3391845)) (node (lf 14698143899) (lf 745551) (lf 1067481769849749676) (lf 10469310492)) (node (lf 55528088969251) (lf 52232641372183) (lf 210015244501054) (lf 131954281152576)) (node (lf 132503030833297) (lf 995415378645057692) (lf 3244315) (lf 131956831289446))) (node (node (lf 1728667) (lf 141300197744829) (lf 66527500754985) (lf 3252619)) (node (lf 4228128799) (lf 14027432133) (lf 140203773452463) (lf 12482723880)) (node (lf 89464347826474012186542088) (lf 136903762043081) (lf 141304358904033) (lf 123158724870216)) (node (lf 35737953443865) (lf 123710025162911) (lf 3522861) (lf 35737953443865)))) (node (node (node (lf 22541666230281) (lf 35738221912093) (lf 9445746397715736690848) (lf 3457353)) (node (lf 10671562903) (lf 98530627489893313900199942) (lf 7449960491) (lf 3473791)) (node (lf 35736342732817) (lf 62127843385361) (lf 1859795) (lf 123156845821996)) (node (lf 8707709976289488486540) (lf 14832853203) (lf 3449251) (lf 1695868))) (node (node (lf 647185) (lf 69823350956079) (lf 1062977070778040484) (lf 3391835)) (node (lf 972865490711134356) (lf 119310502125705) (lf 68726792429613) (lf 109961363914776)) (node (lf 106113677861009) (lf 1794259) (lf 140754200363224) (lf 136351925076026)) (node (lf 35737416605737) (lf 53332555702301) (lf 3277077) (lf 14362312790))) (node (node (lf 10805715085) (lf 17114325167) (lf 1071984270166999206) (lf 3506535)) (node (lf 15944730714125) (lf 1695949) (lf 69826572574823) (lf 109961632350236)) (node (lf 10773348923200854310916) (lf 1540282755446259734) (lf 141304358985919) (lf 13422362691)) (node (lf 1080961229026328720) (lf 69825498701915) (lf 3359011) (lf 136355548954736))) (node (node (lf 46731190542357) (lf 1153027620231053472) (lf 66527500738601) (lf 3473785)) (node (lf 6375596059) (lf 15906611405) (lf 62129856946257) (lf 1695784)) (node (lf 32438613270563) (lf 136904298930389) (lf 141303956250817) (lf 136352864600136)) (node (lf 1531963) (lf 9371954918371161129118) (lf 3350935) (lf 1531963))))) (node (node (node (node (lf 4630585349) (lf 855787295844155546) (lf 12986944728738600452128) (lf 3506497)) (node (lf 1286293) (lf 55531042054213) (lf 132506789404901) (lf 3375485)) (node (lf 12819112095) (lf 909391) (lf 141303419363565) (lf 15435874344)) (node (lf 128655344124075) (lf 136904298930377) (lf 1157561459784024256) (lf 14362001487))) (node (node (lf 10201727113) (lf 12685107373) (lf 128658297356515) (lf 3244363)) (node (lf 1253401) (lf 126457663258823) (lf 16846282987) (lf 14227767303)) (node (lf 53330676293657) (lf 132506252353741) (lf 1024101) (lf 11543740460)) (node (lf 11879702695) (lf 14698569883) (lf 3178765) (lf 125358553464916))) (node (node (lf 1433745) (lf 11732696719620923834398) (lf 61029942616135) (lf 3375457)) (node (lf 32437673631771) (lf 8560262142083443769540) (lf 132507057873069) (lf 123155503644696)) (node (lf 8265006124671490523280) (lf 119311307415701) (lf 16846119099) (lf 12885549120)) (node (lf 62126769446953) (lf 121510733455517) (lf 3375385) (lf 15033401440))) (node (node (lf 14027202705) (lf 11806208975238779568176) (lf 62129454243941) (lf 3375473)) (node (lf 85837127663781805736280084) (lf 1925339) (lf 69826438291503) (lf 125354795368476)) (node (lf 56628003282983) (lf 999917878962077846) (lf 1153061709118554302) (lf 16107044931)) (node (lf 12617810068) (lf 69825364418591) (lf 3424553) (lf 17046683772)))) (node (node (node (lf 2483200005) (lf 1126004372998013082) (lf 123710025179297) (lf 3227973)) (node (lf 117108525703317) (lf 125907840344261) (lf 136904835915977) (lf 3473789)) (node (lf 14966841503) (lf 1958095) (lf 9445818464107210014896) (lf 17046683688)) (node (lf 90671650296583557193433100) (lf 9150593986187843240136) (lf 3227907) (lf 15302516836))) (node (node (lf 24740957921293) (lf 12953559197) (lf 128108474425541) (lf 3391829)) (node (lf 10330428900450345598996) (lf 12101532530700077023300) (lf 1941613) (lf 16643981319)) (node (lf 123705863954585) (lf 8855446076609906966728) (lf 206716307046456) (lf 13893058618)) (node (lf 16040452267) (lf 53332555817045) (lf 3211535) (lf 14228095060))) (node (node (lf 1695919) (lf 12953575599) (lf 1612345848116068390) (lf 3490145)) (node (lf 12550643867) (lf 8560262142083443753096) (lf 132507057627309) (lf 136349643374616)) (node (lf 1306066984232058915) (lf 990909030104334484) (lf 69826438225983) (lf 123158187999296)) (node (lf 132503030849709) (lf 121510330736797) (lf 3490073) (lf 136354743648356))) (node (node (lf 1728661) (lf 11806208974138999439392) (lf 62129454243913) (lf 3482023)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 132507192058031) (lf 10469998620)) (node (lf 89462576903014139050622984) (lf 136903762043093) (lf 141304358969585) (lf 13893173320)) (node (lf 1556630) (lf 140202833862875) (lf 3391789) (lf 1556630)))) (node (node (node (lf 581639) (lf 68723839311931) (lf 123709890896033) (lf 3375433)) (node (lf 47830836387863) (lf 125358017413317) (lf 136905372803273) (lf 3383707)) (node (lf 53330676293663) (lf 62128917192781) (lf 9445818463007429755056) (lf 13892943916)) (node (lf 103915728511141) (lf 6376087579) (lf 3326211) (lf 16643981391))) (node (node (lf 112710479126669) (lf 35738356244527) (lf 128108474179749) (lf 3473751)) (node (lf 119307280507029) (lf 12101532530700077006856) (lf 62129722662957) (lf 94568200896536)) (node (lf 123705863938201) (lf 1745107) (lf 17181909208) (lf 125356808634426)) (node (lf 1450033) (lf 68725987057749) (lf 3326223) (lf 126458199326806))) (node (node (lf 5435957257) (lf 140200686117023) (lf 131407277777063) (lf 3359079)) (node (lf 14698373275) (lf 876623) (lf 1957999) (lf 94568469331996)) (node (lf 24741763391493) (lf 188022797295686) (lf 1720444884026638398) (lf 136352327729216)) (node (lf 132504104607889) (lf 1008927826794610844) (lf 3326235) (lf 136354877866086))) (node (node (lf 115459056910484) (lf 141300197744801) (lf 57731273269289) (lf 3375481)) (node (lf 6375612447) (lf 14832771277) (lf 8855513644349823500462) (lf 12885426216)) (node (lf 89464347826477860678582280) (lf 119311441666201) (lf 141304358904001) (lf 125357748158536)) (node (lf 66524816023593) (lf 140202699612375) (lf 3359035) (lf 66524816023593)))) (node (node (node (lf 40133852274697) (lf 68723839311917) (lf 9445746396616225063072) (lf 3490121)) (node (lf 14429659287) (lf 98531217785703672605851654) (lf 1630363545496281130) (lf 3506559)) (node (lf 53328528777233) (lf 62128917192721) (lf 16779067602) (lf 125355869110316)) (node (lf 8707709976289488437388) (lf 16846135515) (lf 3482023) (lf 17046683727))) (node (node (lf 647199) (lf 69823350956063) (lf 1044961022799544484) (lf 3539291)) (node (lf 972861642219094152) (lf 128107668906181) (lf 59930162339885) (lf 10201194520)) (node (lf 123705863905425) (lf 1744981) (lf 17114816747) (lf 12483264570)) (node (lf 26941055115281) (lf 68725987057693) (lf 3211543) (lf 125359358771296))) (node (node (lf 10805715081) (lf 17114325151) (lf 1044962122311188646) (lf 3539303)) (node (lf 51129237069845) (lf 1794253) (lf 62129856897071) (lf 13892812828)) (node (lf 15369347237) (lf 122610110881943) (lf 141304358887615) (lf 1695811)) (node (lf 12684927125) (lf 69825498701911) (lf 3178789) (lf 16107143280))) (node (node (lf 46730922074117) (lf 1153027620096835744) (lf 57731139051561) (lf 3506553)) (node (lf 4228112407) (lf 1695823) (lf 13577312605488510992464) (lf 14227767336)) (node (lf 58827831877675) (lf 123709622493337) (lf 141303956119745) (lf 13422788680)) (node (lf 34638576050203) (lf 1843297) (lf 3375425) (lf 34638576050203))))) (node (node (node (node (lf 1409392645) (lf 1126004373065261226) (lf 1585320401457250336) (lf 3522881)) (node (lf 14295474325) (lf 97926090784102505085681668) (lf 136904835916005) (lf 3391869)) (node (lf 12819095707) (lf 1712335) (lf 132507192074417) (lf 16107044904)) (node (lf 1417261) (lf 123709622395033) (lf 3162371) (lf 14362992726))) (node (node (lf 13422952585) (lf 12685107357) (lf 1876069) (lf 3342667)) (node (lf 13745439023113) (lf 126458200178887) (lf 16040943787) (lf 14362001415)) (node (lf 53330676293649) (lf 132506252353737) (lf 1024085) (lf 139649520484396)) (node (lf 12819243183) (lf 16846119067) (lf 3195149) (lf 126458065109076))) (node (node (lf 1695889) (lf 12953575611) (lf 61029808136231) (lf 3408225)) (node (lf 50031738724379) (lf 8560226109437932765320) (lf 130307900350637) (lf 125354526933016)) (node (lf 2617548835) (lf 990910679573217476) (lf 1144052309766652090) (lf 13893107776)) (node (lf 62125695639569) (lf 123709890928845) (lf 3408153) (lf 139653010145376))) (node (node (lf 7674638256168252833928) (lf 11806208975238779568160) (lf 57731273498697) (lf 3408241)) (node (lf 85837127663781805736230924) (lf 128657491869900) (lf 132507192090855) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 999917328870719638) (lf 1153061709118423230) (lf 16643981379)) (node (lf 12819161239) (lf 105784551419033653416149022) (lf 3457321) (lf 12819161239)))) (node (node (node (lf 73735) (lf 1548349) (lf 141302345474265) (lf 3211591)) (node (lf 14295441557) (lf 125908377215173) (lf 136905372803301) (lf 3506557)) (node (lf 1318945) (lf 1712209) (lf 8892402629997261095088) (lf 102266124582956)) (node (lf 90673421238059478307651620) (lf 8265118743802991411352) (lf 3252619) (lf 15436734566))) (node (node (lf 24740957888517) (lf 12684992669) (lf 128108474425509) (lf 3359063)) (node (lf 10330428896601853558792) (lf 12101424440460528091144) (lf 62129722712109) (lf 1015815)) (node (lf 123708011454623) (lf 8265082710607389065360) (lf 141303956185305) (lf 116560715481146)) (node (lf 12819226791) (lf 68725987057755) (lf 3244303) (lf 139652204838996))) (node (node (lf 113261375897744) (lf 12953575583) (lf 13208364209916567142438) (lf 3514795)) (node (lf 14698127515) (lf 647245) (lf 130307497500845) (lf 10201563160)) (node (lf 1351717) (lf 990910679573102740) (lf 210015244632158) (lf 125357211287616)) (node (lf 132504104607919) (lf 1008927827197329564) (lf 3522841) (lf 15301836900))) (node (node (lf 1269911) (lf 106115691421873) (lf 62129454243881) (lf 3506545)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 140203907735727) (lf 139648446742556)) (node (lf 89464347826477860678582308) (lf 119311441764505) (lf 141304358969569) (lf 116561655005256)) (node (lf 1360022) (lf 123710025195679) (lf 3440941) (lf 1360022)))) (node (node (node (lf 1122313) (lf 68723570860077) (lf 123709622460577) (lf 3408201)) (node (lf 1252047977422446598) (lf 1630279) (lf 1080992019110461640) (lf 3408255)) (node (lf 35736342732825) (lf 62128917192777) (lf 2056419) (lf 116559775957036)) (node (lf 103915460010125) (lf 1558297154291458074) (lf 3350935) (lf 16644694136))) (node (node (lf 112711552966797) (lf 35738356244511) (lf 130307497435301) (lf 3490135)) (node (lf 119307817394327) (lf 119310502125765) (lf 68727060930637) (lf 102264782405656)) (node (lf 123705863938193) (lf 14698602707) (lf 16712007896) (lf 126456320278586)) (node (lf 26941189365801) (lf 53332555767837) (lf 3490065) (lf 131955757547606))) (node (node (lf 82209907429036952849055752) (lf 17114325179) (lf 128108608413863) (lf 3424615)) (node (lf 981886983952629915) (lf 876635) (lf 62129856929895) (lf 102265050841116)) (node (lf 55528357437477) (lf 188022797295638) (lf 141304358985967) (lf 12885917760)) (node (lf 864788446912544912) (lf 1826911) (lf 3391773) (lf 15436054630))) (node (node (lf 1220629) (lf 1153027620231151792) (lf 62129454227529) (lf 3424633)) (node (lf 2080595991) (lf 14832738501) (lf 9372026984762365821102) (lf 13422362664)) (node (lf 89464347826477860678565896) (lf 136903762043033) (lf 141304358772929) (lf 126457259802696)) (node (lf 66524816023577) (lf 140202699612319) (lf 3277119) (lf 66524816023577)))) (node (node (node (lf 40134926016521) (lf 68723839311901) (lf 15504023779) (lf 3539273)) (node (lf 1302679) (lf 98531217821735768159698950) (lf 16040960235) (lf 3539327)) (node (lf 53330676293661) (lf 101553901283135817486237712) (lf 1024121) (lf 126455380754476)) (node (lf 3288719399) (lf 14832853147) (lf 3514795) (lf 17047347326))) (node (node (lf 647215) (lf 69823216705583) (lf 1062975421309026468) (lf 3277151)) (node (lf 972865490711134344) (lf 119310502109321) (lf 68726792233005) (lf 13892780056)) (node (lf 123708011454609) (lf 51132995510293) (lf 17114816731) (lf 139650460008506)) (node (lf 62125695672361) (lf 68725718556701) (lf 3227927) (lf 126458870415456))) (node (node (lf 11879456905) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3441003)) (node (lf 33537319477269) (lf 1925325) (lf 69826572574767) (lf 116558702215196)) (node (lf 15302230181) (lf 999917878962176198) (lf 141304358756543) (lf 14227767363)) (node (lf 1540260) (lf 53332690001951) (lf 3309861) (lf 139654083887216))) (node (node (lf 1243039678521843716) (lf 565315) (lf 66528037642281) (lf 3539321)) (node (lf 6375596055) (lf 663631) (lf 13577312605488510992432) (lf 14362001448)) (node (lf 102816082665643) (lf 136903762026697) (lf 141303419248833) (lf 139651399532616)) (node (lf 1414164371881812010) (lf 53332690051153) (lf 3408193) (lf 1414164371881812010))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a3f3c28f068d 0x10223f4c3b107b2 0x13a1ddc3150776 0xb9a094c1370252) (w 0x18923f5c53d0a7e 0x416c858d0ce6 0x18b6344862c8fdb 0x1fbe3bb84730ded)) (q (w 0x16323f8c5a10c0d 0x163e000858d8b1e 0x1fce07380330b52 0x1042c586830b59) (w 0xbc06287f58002 0x1802017c0e701ca 0x1fe633b87f78cf2 0x7ba3fdc15f03c5))) (q (q (w 0x1ffe0b587fd80d2 0x7ba400c6950ca9 0xe0c29a48038132 0x201e3448686900b) (w 0x6140cd48098bfe 0x203603b81e09017 0x203e265815d0875 0x16d2408c3bd0805)) (q (w 0x184c2cbc0410b2e 0x184e04881e48b6b 0xd22409c13d009d 0x20e0418815866a) (w 0x17f240bc33106bd 0xccc28e48198d2a 0x207633c86329037 0x20861ab881f8d32)))) (q (q (q (w 0x1d41ee80930a9e 0xdec1a287710ee6 0xb9c1d3853706da 0x145c3b684390522) (w 0x6c40f548238a32 0x208c28284f70366 0x13542ab84a50efe 0xdb429b48238eda)) (q (w 0x208c22c82a3104b 0x208e28b85330eda 0x209e3b785270ef9 0x168434f48239046) (w 0x166c33b852c9053 0x20b608b826c9057 0x100a417c3350a39 0x136c27f483187ba))) (q (q (w 0x168c31783569067 0x19de33c8676906b 0x8cc41bc09303d9 0x82403781ec9073) (w 0x20f60f9826a9077 0x100a41fc6950d25 0xd8a420c3b7023e 0x20ac3004843813a)) (q (w 0x7b2422c2651057 0x212611988478132 0x154a32bc6790cad 0x1a4a303c6071052) (w 0x20a62a888199032 0x78a425c15d03bd 0x2240f0484d8112 0x214641f8664909f))))) (q (q (q (q (w 0x199a429c4ff0a9e 0x13fc42ac549100e 0x1c4c26d83bd0972 0x15f4115877f0ee6) (w 0x1dba42bc20f0ae2 0x21663be8527109a 0x9b242dc33106c5 0x7cc09285990bfe)) (q (w 0xe0c2a486bb0d0e 0x2241a6834b0756 0x1dcc293876f066a 0x1d0c0dd821d0ade) (w 0x1de425c86f70ae2 0x1c4c28f877b0ada 0x14943ba885902ba 0x1fac28e485d8efa))) (q (q (w 0x1db442e84330522 0x14943ba8859066a 0x1fae3be85270ede 0x153c222844702dd) (w 0x18bc34985e506aa 0x208c2d1859b0eee 0x49413685fd0c02 0x1c4c37b814f0376)) (q (w 0x2164427820f02ba 0x1dc41ee85250eea 0x1dec1bd877306da 0x1df4293876f0a3e) (w 0x191a222c7eb0efe 0x100c223c6870d12 0x12e41de81190a92 0x15ec11687790db6)))) (q (q (q (w 0x83c1ee84450e86 0xdb442787730ee2 0x1dbc28f877b06f6 0x21640ae87130a4e) (w 0x1dfc3be85250eea 0x147c3bd85370fd6 0xe0c29b44458efa 0x6fc23788568d27)) (q (w 0x1de436d877710af 0x1d0c2bd822d1046 0x1aec22281f3109e 0x1dbc28f877b0d26) (w 0x57438986f70a4e 0x1df4292877510b2 0x208e21a834a888b 0x215c36d485d8a5e))) (q (q (w 0x215e2bd822d0ef2 0x1814326c64f0c99 0x494136840310bf 0x215c3a181bb03e6) (w 0x213c3b8820f07ba 0xeac207836d0ee6 0x10cc3bb834d0696 0x111435d851d083e)) (q (w 0x1bdc3f5877f0d26 0xcd442e815d0e26 0x149c3b788590112 0x147c3bd85250eea) (w 0x202413644458efa 0xeac25c81250a92 0xd343bc877303e6 0x10d4247837b0d76)))))) (q (q (q (q (q (w 0x11142998535100a 0x1bdc0dd85250eea 0x83c04481e3066a 0x121c29947eb909e) (w 0x1fae3f5877c90af 0x5743be85250ee9 0x2186049807490b3 0x5e418e80db005d)) (q (w 0x7fc204819302f6 0x191c2f885d90402 0x16642ce859f0bea 0x1a1c346868f0b46) (w 0x12e40df85490d0a 0x1a8c299848f0ef2 0x14943ba876b0eb6 0x14ca017c3bd088a))) (q (q (w 0x13542b4459f891e 0x199c20184ff07ae 0x1a1c2a385990c8e 0x6fc1e8854905be) (w 0x14743bc839d0972 0x10d4217848f069a 0x1dd4222853308c6 0x1b6c1de83fd0a4a)) (q (w 0xcd401782330efa 0x1b6c395877d029e 0x14ee411853a805f 0x1dcc35d8119005d) (w 0x1bdc29d837b0706 0x1df436d85250eea 0x1fac3a18223045a 0x78c10788590e26)))) (q (q (q (w 0xcd40448445109e 0x11162478530805f 0xdec2a3c3c90691 0x16b434186228b33) (w 0x135c2d1c04105b2 0x1a5433245d989ba 0x1a1e1b685348be3 0x78a351c83f0c89)) (q (w 0x6bc0b5475b8102 0x209a3f5c1ef03da 0x121c298402f805e 0x1ebc2b787aa9047) (w 0xcd403a48278f46 0xe2c1c087aa90b3 0x219611581de90c7 0x782433c4930a6d))) (q (q (w 0x22442c48698102 0x17b634485ec90d7 0x16f42e8c6830ba1 0x21be1c5886690db) (w 0x14da2cdc59b0c91 0x1a2432948718716 0x21ce082804e8ca7 0x92c02741a7834e)) (q (w 0x21d612885648497 0x9b243bc3350695 0x150410647f98ff2 0x21ee2ce867a90f3) (w 0x7b2308c6630c21 0x1a242eb487d84ba 0x21fe20f84388baf 0x7b2440c1ab009d))))) (q (q (q (q (w 0x17c432a4883848e 0x94c12a804e8be3 0x195628d834884ab 0x2202442c25703d9) (w 0x2206104820b020a 0x92a443c3dd0aa5 0x84439e42498492 0x222611282088497)) (q (w 0x13f2311c62305b1 0xa3c21c488b89b6 0x50c0218144911b 0x72418e85028287) (w 0x223e341858a828b 0x224626d83dd0aa9 0x16262c4862105b1 0x18860ea81cf009d))) (q (q (w 0x94422c85170ac9 0x130c21084389127 0x225e04d804e912b 0xfae1f5833706bd) (w 0x108e273842308b1 0x107c14784890879 0x226e241852c9133 0x18ba44ec291068d)) (q (w 0x15ec299462f8d2a 0x7ba450c48f113f 0xc5c15948a3813a 0x4b440948a58902) (w 0x204e3fb85c8825b 0x24c11980ad04c6 0x1732453c1ef03d6 0x22a633e85cd8c9e)))) (q (q (q (w 0x9920c2c1a90309 0x5540bb48ab8422 0x22be1c48534915b 0x14c2458c0210165) (w 0x46445848b38926 0x22de04e81ec916b 0x2b245cc2850681 0x19b42e548bb824a)) (q (w 0x5dc05988bd8bce 0x22fe0e281f30042 0xb62460c11704cd 0x84c46046258c4a) (w 0x230e05081ee9183 0x1792462c3170811 0x5dc13587f78fee 0x232603d88b4918f))) (q (q (w 0x792465c5230fc5 0x19e42f248cd82ba 0x233e3fb81768bcb 0x7b2468c5290fa1) (w 0x1a43ff81ef035e 0x1fe63fc852c91a7 0x1fc413448d5823e 0x23660b081ea91af)) (q (w 0x16742f348db8466 0x23761c285348b3b 0x179a46fc08503c1 0x123429845e790f6) (w 0x238604881e090f7 0x1122471c08f03c1 0x2243d748e58532 0x16b62d6804091cf))))))) (q (q (q (q (q (q (w 0x1fe2474c37b0a69 0x173a475c1c103ee 0x2241a445a18b42 0x172633c85c88b9f) (w 0x13a476c1190811 0x11320e5c1d10396 0xdc429a48ef8532 0x12541c2853891e3)) (q (w 0x23ce32484088a73 0x21ca47ac1bb0ff1 0x21ce0f781ed035e 0xd3a47bc3190565) (w 0x9b247cc3c906f2 0x7b247dc0b11026 0x12542c148fd8206 0x79247fc5370a6a))) (q (q (w 0x189c16c4901844a 0xd3c198839085b3 0x20042f14627869a 0xd9419b83fa9207) (w 0x166c319433786c6 0x1852319c4030b37 0xab4482c3550c5e 0x24262758458920f)) (q (w 0x1832485c2570ac9 0x161c000460d8ce6 0xf641aa45878d02 0x243e2538182921b) (w 0x244604983d706c1 0xf3a484c41f1211 0x10e21e7c3d505ba 0x107c22c43d58922)))) (q (q (q (w 0x245618b85029227 0x12ee25d84b90f95 0x245e18683070a25 0x13a48cc09d017d) (w 0x1c1248dc25b04ba 0x1fbe3f7848308e2 0x2476127824d009d 0xd7a48fc09306ad)) (q (w 0xb9a490c39b0732 0x144c28a82fb093e 0x1cfc1ee87309247 0xe7c10449258e66) (w 0x198c2d84927873a 0xb6c17083d28b63 0xc2c183841a87a7 0x24ae26a85009253))) (q (q (w 0x81a496c4cb0881 0x7b20c0c5430302 0xf5c1af492f8146 0x42c685d29263) (w 0x734027458d8192 0x2840f641cd83a6 0x69e03181a683a7 0x11622e9c6950be9)) (q (w 0x162c00045f5890a 0x24ce2a0856a8b17 0x223e000888f0b79 0x11622d8c5b10081) (w 0x6b448749358542 0xfe618583f8835b 0xfea27bc30d09ed 0xc3427a43fb8616))))) (q (q (q (q (w 0xcb6183832c89eb 0x14e2197c307065d 0x95c49945398af2 0x25e0088096921f) (w 0xa6a190c2ff0641 0x5414e429b802a 0xa7e00a829e853b 0xa22143c27f050d)) (q (w 0xc0c1f3428984fe 0xfa618183e887cf 0x59a18fc2ff063d 0x120445f41678026) (w 0x248e48b8922917f 0x157424f850509ed 0x16562ca80009267 0x22c8c5910001))) (q (q (w 0x16bc02040018b26 0x16ae2d580408b27 0x15a020c5b30081 0x176c0a640578b6e) (w 0x16be31d8396829b 0x12721cbc63d072d 0x1a540a6449d8cbe 0x16ce336861a829b)) (q (w 0x19aa2dbc66d0cb1 0x193c30e45db8cda 0x187632786368c37 0x16ba02bc64f00ad) (w 0x19e430c45af8d12 0x17ce30485f28c33 0x16aa2f5c6090bd5 0x1a0c2d345ab8d02)))) (q (q (q (w 0x16e634185b88b4f 0x188a2c5c6830b15 0x19cc2df46098d06 0x178633985e08b7f) (w 0x22c8c6630b21 0x190402040018c82 0x170e2fd85c28083 0x17e22eac5fb0ba9)) (q (w 0x17ec2ca45f98bf6 0xa6e140829a8b2b 0xa7a14ec2810539 0xc0414d42818502) (w 0xa76180829c8537 0xa92140c3010501 0xc24151429f8612 0xa9618482a68547))) (q (q (w 0xd32153c1b31265 0x21e217cc2fb05f2 0x108428e45fb84ae 0xb9c2a182088c47) (w 0x18de49383cd019a 0x5da2cbc5970c85 0xc6402b463b82ae 0x122c298463d805a)) (q (w 0x190e40980b28c83 0xa02327c1c10a05 0x19a2140c3010b6a 0x140a32cc5030bca) (w 0x1724479465f837e 0x844524663862e 0xedc33188c88cd7 0x6ec45546638232)))))) (q (q (q (q (q (w 0xad419f84088cdb 0x8424083171162 0x14ca339c125067f 0x193419f46798916) (w 0x16cc2e5433f8c32 0x1a0e3a382e68d03 0x532344c8510a05 0x12040bb414d82f6)) (q (w 0x48c05946958042 0xf842d148798036 0x5840b948ab87b6 0x249e26d855091e7) (w 0xdcc499c48d0a6d 0xa0c14b82ac926f 0x12b426a843908b2 0x16cc2ed85030a02))) (q (q (w 0xce428e4939883e 0x24f646981e09277 0x102249fc44302d5 0x22aa4a0c66f0c9a) (w 0x1062455c3190622 0x249a4a1c3d7061e 0x8e44a2c2651032 0x12b426a84fe928f)) (q (w 0x207e40f83549293 0xc3c20c83d70a9e 0x11740d884f69297 0x7cc339494d88b2) (w 0x193430086190b92 0x83c0ef46738c0a 0x124c1b98536929f 0x107c243843a92a3)))) (q (q (q (w 0x2556294874e92a7 0x14024abc64d0cdd 0xfec1af49419282 0x8cc0e940a38146) (w 0x256e04987ea92b3 0x19a433785a1067d 0xcfe18b85010ce2 0x714092867304d5)) (q (w 0x45c371495d83e6 0x24c057495f824a 0x5840f181ef00ee 0x2be0bb8175029e) (w 0x2ba4b0c239110d 0x11224b1c5eb0b42 0x259626d82990cba 0x250e1aa89430565))) (q (q (w 0x1994334862f0c32 0x252c28049678532 0x1624314494b92ce 0x135422c4967863e) (w 0x28c1b14969852e 0x16a630685a88147 0x25ae0b0809303e1 0x9f413c824f0395)) (q (w 0x5f42c485a492db 0x16260c9818f0062 0x25be0108481015d 0x13fa4b8c2391181) (w 0x136c493897390a2 0x11bc26d885292eb 0x64c015806690a7 0xa3614683d492ef))))) (q (q (q (q (w 0x2b2120c2410aa5 0x136c2a743d58126 0x1f5c49b87ba92f3 0x1c924bdc927110e) (w 0x8cc0f6497d8456 0xd5c41c897a92ff 0x20e61ee862f107e 0x100a4bdc22d11bd)) (q (w 0x1eec1ee88390c8a 0x121c49c483992a2 0x176c28084db0fae 0x120418b84090c96) (w 0x4641db88390efa 0x14a43e7897b0dda 0x20e6367857d0f8a 0x7844c0c0850dd9))) (q (q (w 0x24ca4c1c20f0426 0x25bc3be4985870a 0x1f5c2e485e5130a 0x260c13289470c02) (w 0x1d5c2c181f30472 0x152c27c86cf1072 0x25be29487ce9073 0x1d5c11581df02ba)) (q (w 0x20e40df81c50e4a 0xedc1dd87f29073 0x77c392822f0dda 0x5bc0a7815702a6) (w 0x1da435788a702c2 0x181432685ff0bae 0x11e4057801b0032 0x9b430085e50b92)))) (q (q (q (w 0x7144c181f3024a 0xac0ec806682a7 0x64c12d891b061e 0x58425a81eb0a06) (w 0x53c117816f0e4a 0x1ec0f181e10dda 0x2bc00b815300ee 0x17b427c879b08f2)) (q (w 0x18042f285c90bfe 0x49413686030bb6 0x1d5c0e2898303e6 0x1c940ec89768057) (w 0x10f421c815d095a 0x107c22c82b9056e 0x13e40b7846f0fae 0x56a0a9c757038a))) (q (q (w 0x163c2ef859302f2 0x54c0ff81490002 0x8cc12d855d1236 0x25400b801903da) (w 0x2cc43c81610126 0x1da435788a71176 0x7140f9879b0f32 0x15c43ab81251306)) (q (w 0x124c29b856f0f8a 0x63e789510f76 0xea401a842105cd 0x1bc03880eb0a3a) (w 0x7bc2ad855f1236 0x155c0a9403583d6 0x27c038804f0a3a 0x107c0b680170f36)))))))) (q (q (q (q (q (q (q (w 0x7140b7846f0fae 0x54c48d41498eae 0x5a40a481ed0aba 0x5bc00b846f0fae) (w 0x53c01a816102da 0x1dc03d81e30dda 0x1f3c24985370002 0x17242f2877d0056)) (q (w 0x180433985d30bda 0x49413685fd0bfe 0x1f140f981c51306 0x1f942b8856f0eae) (w 0x6367879b1072 0x4641db83171281 0x1eec14c894a806b 0x8401a87c506e2))) (q (q (w 0x1f5c376877d09b6 0x1f3c42b897b0926 0x14d429984630a52 0x6fc4be827c8293) (w 0x12340b54153836a 0x1f3c42b816a83b3 0x9ec0f581a50a52 0x54c0a487e504a2)) (q (w 0x5263d680010d9e 0x17943be8021015d 0x1f5c300848d0b92 0x118c11c894704ca) (w 0x54e4c181c503e6 0x124c3e2802b0f9d 0x1d5c0a987e5070a 0x494339826c8057)))) (q (q (q (w 0x250a0a9c1c503e6 0x1f141b887bb0532 0x1f3c42b87d702a6 0x258c30f86390a52) (w 0x260c015877d0042 0x5243ab81f3038a 0x4299853508c6 0x639e86cf0f5a)) (q (w 0x25ba015c24f0c41 0x206413341499142 0x1f943dd823912c2 0x1f142b68373024a) (w 0x125429c85330a6e 0x1c940dd816c856f 0x7bc0a7822f02c2 0x1bb404981e303c2))) (q (q (w 0x22c446480b100ee 0x99c30085c90bca 0x1f943e28239024a 0x1df4010856d0af2) (w 0xade0f98983056e 0x14cc15cc48f12dd 0x1f740a48757056e 0x1b3c39e87e10002)) (q (w 0x8e449340018f5a 0x6000870a8293 0x8fe11f84df0aa1 0x25a120c3e10481) (w 0x15a15bc5b10b82 0x14e600d81c7063a 0x3d607980f50aa5 0x14e22efc88f012d))))) (q (q (q (q (w 0x8d413245398246 0x8dc13346738372 0xc0c20347f38226 0xbac1a0483985fe) (w 0xc1428042ed85da 0x3c058488f85fe 0xeb420148c98022 0x250e01081729283)) (q (w 0x1c424a5c2390cd9 0x18224bbc1bf038a 0x6f40bb497d895e 0x26263c182e6930f) (w 0x99a415c82b1295 0x2140f2498b824a 0x263e3cd82e6931b 0x7aa4c8c25103d9))) (q (q (w 0x25ac0ba499384a2 0x265e03781f0932b 0x5d20b3c16702e9 0x1eb24ccc177028e) (w 0x6000899b8a46 0x56600c815902ed 0x2c24cec29b0899 0x4842c94995932a)) (q (w 0x56e2ee815a933f 0x9e22eec0191159 0xd62015c27d0056 0x9442b448ad8c5e) (w 0x268e0e086f09343 0x1e2c3b186a90b45 0xbfc18184008d53 0x8b411586d48ec7)))) (q (q (q (w 0x1b8c117871a934b 0x70c090826c934f 0x138e27185509353 0x9924d5c15d10c9) (w 0x9b24d6c1b90476 0x26c60dd89af824a 0x6320adc58702b5 0x3fc20149b382a2)) (q (w 0x74412a40f181e2 0x14424dac27904fa 0x107c40744e989d2 0x26de04286e6901f) (w 0x1a2a4dcc33b0a39 0xc542ec49bb8c32 0x176628184ff063a 0x237a416c1c51059))) (q (q (w 0x237c36a49bd845e 0x2706243893c937f 0x14da4e1c15d137d 0x26d24e2c493070a) (w 0x45c45849b58456 0x10724e3c1f300f6 0x10762bc8327070a 0x5b2496c15d1259)) (q (w 0x7bc0f18161029e 0x2cc04989c980ee 0x25a42a749cb8162 0x25a6317883f06aa) (w 0x11224e6c3dd0a9d 0xc3c28589cf89aa 0x274623a82990566 0x83c10f88df0dad)))))) (q (q (q (q (q (w 0x27562e4864893a7 0xd2a428c85109f9 0x2543fa49d78a36 0x7b40b488968feb) (w 0x2ca44bc91d03d6 0x1f924ecc01900f2 0x124c3e749db84a2 0x22c44eec5290efa)) (q (w 0x27724efc6510b42 0x1f924f0c409062e 0x8cc12887d7124e 0x24c3e781ed090e) (w 0x168431680ab1172 0x19143288647107e 0x1f7401083170812 0x1ec0f9875713ba))) (q (q (w 0x22e615c83b70232 0x7b40f7824d02d5 0x22e44ef89e093bb 0xedc08c807b0e16) (w 0x22e63e282b90fba 0x100a14dc5b50535 0x173432680ad1222 0x11240b2829a8b6b)) (q (w 0x15ec29a429b8896 0xcc2d385ac9223 0xce07280e701f2 0x58426d89db03d5) (w 0x1f74231844d0892 0x1f5c3dd82990572 0x1f3c249877d090e 0x22e4478865b0a52)))) (q (q (q (w 0x77c10788a681cb 0x22fc0ba814f02c2 0x1d5c0f98117038a 0x1f7403d846301ca) (w 0x124c3be80210572 0x3962f485290f9e 0xa641ac809313b9 0x271c3ab88f10f76)) (q (w 0x1df407285cd0c3a 0x1f3c24384930fae 0x20b2072c8b90a52 0x17240a78601129e) (w 0x7cc03d89c7117e 0x236c13540f9822e 0x172440086010896 0x229e26d81c50b8a))) (q (q (w 0x9ac22585b70c05 0x7b40f7823302c2 0x1ec45383d511b7 0x7cc08b81c509b6) (w 0x3e43be848d0fae 0x15f42b787570fca 0x1f7445c846301ca 0xa7a072c70b0572)) (q (w 0x15e4298848b092a 0xae6066820881f3 0x15921eac1a90305 0x205a453c1af0362) (w 0x26f438848b986da 0x1ca410c82170db2 0x276e2ed8602929f 0x99a4e9c21513a5))))) (q (q (q (q (w 0x228439c49dd822a 0x1c3c118873d0972 0xe041a549df81b2 0x2496492840293c3) (w 0x1cf24f1c0210569 0x10d434949e58a3e 0x46435b83830696 0xcd44f2873b0e66)) (q (w 0x15f41bd853a93cf 0x27ae21a853293d3 0x12e445289bb0a91 0xa64299848f0e72) (w 0xdfc35b872b0042 0x1cdc4f5834b0706 0x1bcc34388570e62 0x1ccc1de820f0e1e))) (q (q (w 0xcd40ae823113d2 0x1cf436b89e50e76 0x1ccc1b689248e63 0x1524347864d0a6e) (w 0x1cc442e857113be 0x27a439989e7077a 0x279439d86d70462 0x83c39e833502ba)) (q (w 0x17242f289ca8daf 0x8413687318c02 0x1adc395812503e6 0x217429b838306fe) (w 0x1c3c37981bb066a 0x9b239cc73302ba 0x8423a88a5919e 0x1adc395812503e6)))) (q (q (q (w 0x1cdc29d838306fe 0x53c399873910ae 0x1c3c37981bb066a 0x8b4394859902ba) (w 0x279439d820f0dae 0x14ee0f181e1066a 0xa522ccc7f702e9 0x1a5236bc34905ee)) (q (w 0x192a395c1f3038a 0x149439e47338b66 0x273229dc53b0e6a 0x22f4058473592e6) (w 0x1cde23e802102ee 0x78a39cc60104c5 0x2643f5473b829e 0x1cbc293873c8fd7))) (q (q (w 0x14da29dc53b119f 0x14ea492c441068a 0xd5229dc8cf0112 0x233e224865b0c3a) (w 0x20f22f8c5f10891 0x12d427f483d824a 0x277e42f826a9377 0x15941eb8233080e)) (q (w 0x20d42fe49e58ac6 0x236422549e79316 0xcc41a348d99002 0x27ae39982ac93d3) (w 0xc24f6c20f10d1 0x10e22d2c5ab0b4a 0xdcc14f42938526 0x20842aa49ef854a))))))) (q (q (q (q (q (q (w 0x7ac0f782330126 0xcdc086892e9043 0xc5c203433786ca 0x27c610e8264925f) (w 0x4940e281f304d9 0x27d6050885a93e7 0x78a2afc55f03d9 0x11224fbc08f02ba)) (q (w 0xd524fcc46509b6 0x157c1b249fb8b36 0xa641594365813a 0x1dc2da455f88da) (w 0x6cc12f45b58756 0x46440849fd8aba 0xc5c236888a93ff 0x99c40980b09403))) (q (q (w 0x137c26c85a29407 0x137e1bf853689b3 0xd5a043c0871029 0x14fc1fc4a05812a) (w 0x42c43e4a078ad2 0x94431085070ad2 0x282603481ec8a0f 0x14d2505c9fb0801)) (q (w 0x15c44024a0d8ae2 0x70c093826c941f 0x284e24385369423 0x2856099808d0175) (w 0x2a250bc56d0a65 0x8bc30940a980ee 0x162e03e858a8c27 0x151a4b9c9730aa1)))) (q (q (q (w 0xe641fd4a198122 0x154c35184029437 0x106c1cc8922943b 0x9402e805f083a) (w 0xe142bc83270596 0xb2e3f8863880bf 0x10f2193c3350a8d 0x20644c5441b829e)) (q (w 0x151e27085a2883b 0xd2240cc46512e9 0x1592491c33106da 0x26c43e4a1f89de) (w 0x242624289089443 0xa1a407c485101d 0x10222c3c5870c16 0x216a06fc0df01c6))) (q (q (w 0x1002071c09d06de 0xf6c201460b862e 0x15144c743b18762 0xa641ee88ce9447) (w 0x1474039820c919f 0x253422c8543094e 0xb9a039c41f090e 0x7cc45846dd8dba)) (q (w 0x27c0f64a25824a 0x28a6232844a944f 0x196c515c61d06ad 0x196e1ee84db1452) (w 0x289e48e8a27009d 0x1b7c1ee83bd1439 0x1ea2516c7a30f5a 0x1f02517c7490af6))))) (q (q (q (q (w 0x1f7a518c74d0af6 0x287a519c5710af6 0x15ec3db425384a6 0x15f43a94a1f8e96) (w 0x15b43a94a358af2 0x1f72519ca330eb2 0x224251bc7570af6 0x24c34c81ed0466)) (q (w 0x136c514865b0cae 0x196e11681e08caf 0x22463a481c10e2d 0x195c26d81611041) (w 0x7043ab465787ba 0x18bc48f48218e4a 0x28ee1de86b09473 0x78251ec0850dc9))) (q (q (w 0x26f438b4a3f844e 0x1e8c08c8a2c9483 0x12cc40c4a2d8dbe 0x21f604f887c9033) (w 0x290e11d84e50aa1 0x1cd623284db0e69 0x7ac40081611451 0x206427f82330cca)) (q (w 0x206626d84b308ca 0x28a619a80690699 0x1522522c06f0bf5 0xef4523c409088e) (w 0x2140f14a498232 0x1b5e36b834a9497 0x291e1de811f148d 0x2922526c5f109f9)))) (q (q (q (w 0x5f424e4a49862e 0x1504485449d89ae 0x7bc08481ea9217 0x119e23388ee949f) (w 0x3ba1adc59b06b5 0x1022077c229019a 0xd9a2cdc319024e 0x97a1b3c3390142)) (q (w 0x18bc1aa48ef820e 0x294e16f829494a3 0x295623684db119d 0x253416f849f0525) (w 0x7aa52bc41f08b2 0xa644564a59848e 0x1eac19887b894b7 0x20b60f9882c94bb))) (q (q (w 0x2b252fc60104d5 0x11b41564a619026 0xa3c1a542ad862e 0x186030802494c7) (w 0x5b2340c6810161 0x5ba45ec0b1117a 0x288a532c46f038a 0x1e5c1734a238a86)) (q (w 0x28c651a8a3094cf 0x260a140c0150501 0x13241464983842a 0x253e4e9894e851b) (w 0x26a2129c57504a5 0x125402f49a983e6 0x97612e88fc80bf 0x26d208ec11d0c79)))))) (q (q (q (q (q (w 0x9fc2c3463d8ae2 0x26d610f8a468b0f 0x13623fac0110fe9 0xc0c45544d9860a) (w 0x274e1ee89e69157 0xcfa283c5090a0d 0x223c2ec433f8902 0x176623689648a13)) (q (w 0x2234147838113ad 0x25964eb8438911f 0x131626684c5131d 0x263a266c47d0c75) (w 0x23a231dc4c90986 0x125426f49e78afa 0x29a64c18946948f 0x287251fc08b147d))) (q (q (w 0x29ae1de811f07ba 0x1522536c1f50a59 0x181c4c54a6f8772 0x29c619a85ce8c0f) (w 0x3462a280d10411 0x1a52309c15d0c25 0x179e23f852d0bce 0x1f2a47bc01f11ed)) (q (w 0x1f6a539c7d10ada 0x29d63f187c30ae6 0x29de3ac856f0e99 0x29e61bb838b0545) (w 0x29ee3e5847d0ef1 0x29ec23c84810ee9 0x1c1c232870494f7 0x11e43e944658e06)))) (q (q (q (w 0x11bc3e54a7d88d2 0x11962328a7d0f92 0x29f638081c50f81 0x27e44bc82971261) (w 0xb32498c801107e 0x1e9253fc385091a 0x2a0e2938a818a4a 0x2a161c283710545)) (q (w 0x2a1e41284df0545 0x244a544c5250f19 0x1e6a489c309061a 0x243c3cf4a8b8a3e) (w 0xb8429284c4951b 0x2a3e221893c898b 0x224548c5270f05 0x131626287929527))) (q (q (w 0x7aa54ac15f03bd 0x13142694a9782d6 0x131617182db084e 0x134e489804d152d) (w 0xb2c1aa4a9784be 0x1db414c83dd135e 0x1a4c26f87870d7e 0xc2c29387831172)) (q (w 0x1a4c54842cb8612 0x1e7c16581f30d7e 0x245c2bc856d0f12 0x1d1c0eb81bb043a) (w 0x1c540268047113e 0x18ec24789130f1e 0xb84262878d0996 0x2682165c6fb0f26))))) (q (q (q (q (w 0xc344d044c58aea 0xcd41a649178616 0x1e5e54587969343 0x245c3cf42cb8596) (w 0xd9e1b387869517 0xa5232dc0910cb5 0xd341a48435057a 0x24060ae8900857b)) (q (w 0x78a54cc08b03c1 0x89454b4a9b811e 0x15b4025815d03be 0x134285857b03ae) (w 0xc343cb848f0a1e 0x11c1658793060e 0x75e4028a908097 0x12e3cd804b1511))) (q (q (w 0xb2e40285290f05 0x1e4e3c685250f35 0x2489c4871225 0x195c3c74a91821e) (w 0x2241c74a978f1a 0x2a7611581e110d2 0x4642818957125d 0x1c5436e81bf096a)) (q (w 0x7cc3a38a9d0cb6 0xb8c16d86bf071e 0xc5c15483fd05c2 0x244c3c682cb0096) (w 0x118c29a8a550f1e 0xf7402583510a66 0x124c2468a968597 0x14cc02582cb0eda)))) (q (q (q (w 0x1e6c0eb86be8597 0x245c3a381f303af 0xc2c1b382cb0f3e 0x14a43c642cb8612) (w 0x1e6a4abc91306cf 0x20143c14a978a4e 0x23743c44a9f952e 0x22bc3c44aa18596)) (q (w 0x5ac0f74aa38596 0x1b7403d80ab0126 0x13417182db0272 0x4e64f3878305c2) (w 0x106413e822d07a5 0x4e2183c3070616 0x16840ed8307021e 0x1e3c24b85d91356))) (q (q (w 0x12c27c804d008e 0x14cc3b688f10f0e 0x1db4010895713ce 0x279c3c18aa1008f) (w 0x2a8c35f81f30e8e 0x1d1c54582cb0f12 0x4e655186bf03e6 0x279c1c280470f05)) (q (w 0x11e48b879f0a6a 0x6fc0edc9630ca1 0x2a741ee8715125e 0x198c3c188b90f0e) (w 0xc24185876d0042 0x11c3c484630272 0x1b7448b879f0096 0xb8c299853512f6))))))))) (q (q (q (q (q (q (q (q (w 0x1e32165c2db05c2 0x1e1c3c786570926 0xc1e0258373091a 0x1b7418381190595) (w 0xb6c023878912f6 0x14d429982e105c6 0x11e0eb89170f3e 0x24a41bd8a970f05)) (q (w 0x53c03b88be83af 0x2292165c1df03c2 0x83c07483078e76 0x120408781c50596) (w 0x1db21e9c04b0042 0x4d435f83d311ba 0x11c3a3813903ae 0x15340ed892e826b))) (q (q (w 0x8cc19f85690f3e 0x1204010895d024a 0xdcc1bb876d0d7e 0xc3445c87830a6a) (w 0x71409c83090616 0x75e02580470e8e 0xc1a0edc14f1149 0x841658091041e)) (q (w 0x71409c876d071e 0x14cc23181d70096 0x11c3a386bf024a 0x1e4a09ac1350f12) (w 0x2a7c29981350926 0x87c3cd41358a6a 0x102432887f104da 0x1db408f83b7062e)))) (q (q (q (w 0x20141c587890f06 0xb8c36e804b115e 0x75e29a82db05c2 0x1a43b681d903dd) (w 0x14cc02681e10596 0x7140eb86bf022e 0x4d436e81390096 0x1d1c16d82e105c6)) (q (w 0xd9c3c141d9808e 0x1db41bf84930597 0x17242f280af0042 0x764107826d0c02) (w 0x45c29a853308c6 0x12c0e281d70d7e 0xb8c09a86dd0272 0x11c3a382db05c2))) (q (q (w 0x784549879a808f 0x1ffa09cc20f026b 0x77c0f0815f1226 0x118c41941d7809a) (w 0x12c48984d30f1e 0x152434685db1512 0x9cc11686dd077a 0x1c540df84b903ae)) (q (w 0x12c17082e305b6 0x1e7c3cd857d0f12 0x4e609c80470ae2 0x4d609c822b0269) (w 0x7840ae80890595 0x78209cca9503be 0x13409c89130ffe 0x1e6c4898a88809b))))) (q (q (q (q (w 0x7cc4fb86be8273 0x11c2b7879f128e 0x12c09a8747038a 0x4e43c7804d041e) (w 0x1a427d88da83af 0x19340f185490812 0x20b42ff8605100e 0x83c0e286bf03e6)) (q (w 0x12c09c878f08de 0x1e2408f83bd02ba 0x1cb4293878303ae 0x4d43a385250f1a) (w 0xb8c026822f0dba 0x1e344fb82db05c2 0x75e29387830a4a 0x7660f1833510b9))) (q (q (w 0xebc2c442cb8d26 0x17740a2814f0772 0x17942ed81e30a92 0x180430185ed100e) (w 0x15bc3c489af0bfe 0x1afc0f989470f3e 0x12e406c80910596 0x1e0c0eb87150462)) (q (w 0x1d7417e872d0a4e 0x4d43a381c5008e 0x1e3c237804d041e 0x14943c6804b0272) (w 0x1e242b7879e828b 0x152427f83bd09b6 0x17fc30188070bb6 0x23c16541d78096)))) (q (q (q (w 0x13fc26d8a8c8597 0xefc2a4868d0bb6 0x20b435f82cb0f06 0x1b7438a84b903ae) (w 0x1e340a28227044a 0xc2c16d830d0a4a 0x71402382e105c6 0x13410781350e8e)) (q (w 0x12c09c878f08de 0x87c41640478f36 0x16442dd807e8097 0x1bec0238796809b) (w 0x4d614c8354808f 0x4e609381c904d9 0x23aa0a2c2990559 0x248c3d641c9824a))) (q (q (w 0xf144c741d78f76 0x1eb4156c6ed079a 0xb861d1851c85b7 0x1eea171c5790a69) (w 0xbf63f087c506e2 0xc1e064886d012d 0x7b2184c59d02e5 0x123437b427584ea)) (q (w 0x150c2a28a668617 0xc3620f82910a3a 0x13a094c0470251 0x11c124404f808e) (w 0xcfe02388808493 0x1882096c0470259 0x11c4394367808e 0x73602381cc87a7)))))) (q (q (q (q (q (w 0x246a12ac04704a9 0x11c0d344d3808e 0x13ee023891c834f 0x18da0e5c0470395) (w 0x11c1734591808e 0xae023802a85cf 0x18f22ddc047112d 0x11c4b64621808e)) (q (w 0x141e02385068c6f 0x289a19bc047066d 0xeac1a74047808e 0x195e29e82e68c7b) (w 0x1f12331c1c1135d 0x1f1a35fc7e50ade 0x18f236ec57d0ae2 0x3f4058463d8506))) (q (q (w 0x1f442b787bc81fb 0x1b7636e8a768df7 0x13a38ac8a702d5 0x11fc3fc472d89de) (w 0x1d1e04980b08e77 0x299a39dc1c50e75 0x299a3aec3c5079a 0xa44173476d851a)) (q (w 0x1e1e1b489e90f07 0x1e261e683c505cd 0x1e3629f87830879 0xc1a3c7c53d0c45) (w 0x16a414340f781ee 0x38c22b88a2850f 0x115e3c1887e860f 0x14ea183c3071049)))) (q (q (q (w 0x8c02745a98472 0x1e5e42f826c8f27 0x1e0a3cdc6230f05 0xf1c533479f8a7e) (w 0x196032850c8fff 0x20ce2b6856f0f81 0x299a42ec00b0065 0x2fa436c4c90986)) (q (w 0x7b413a84fb0046 0x4ec095804e8047 0x4ae2a082b8817f 0x4ee29f83f50ad5) (w 0x29b2439c1d50a29 0x131c21f48818906 0x79e0f38568912f 0x22fe279825b0ad5))) (q (q (w 0x1bfa46dc0cd00e9 0x160a46ec74b03e6 0x23c629b85350916 0x2de05b813107a5) (w 0x1bf2098c48714ad 0x149c4b749138a4e 0x246e54087ac922f 0x149c3dd491d922e)) (q (w 0x255e46887ae9253 0x9a4aec1311239 0x2e44fe896d8086 0x107c22c809903da) (w 0x2574245815f0a66 0x89c11780b703c6 0x29e41c58a990116 0x4c448b495d8706))))) (q (q (q (q (w 0x289e1c58a790706 0x12d438b822510d1 0x176c4b085030a76 0x24bc322864b107e) (w 0x29ec0e28317023e 0x1ea43d286df07ba 0xddc51387a10dfa 0xe2c53c83830262)) (q (w 0x4c44ab838b005e 0x255e1c58a790706 0x1ef2513c5270f89 0x25744ab87a30a52) (w 0xe2c53c83830262 0x255c4aa874892af 0xe0c53c838b0262 0x47c0dd88d692ab))) (q (q (w 0x1c2c37687250d3e 0x24a41ee85270aaa 0x1b7c53587ac91af 0x83c11988d70f42) (w 0x20404c81e103da 0x107c407845909aa 0xe0c1bb891d0916 0x149c3f248d794f2)) (q (w 0x235c4abc7af1253 0x289c3d148d78706 0x235e1c188d714af 0x1d24536c5270ead) (w 0x25744aa88d714ef 0x149c3f048d78706 0x258425c868892ab 0x1ee4117853b0e46)))) (q (q (q (w 0x238418b8481147e 0x218c3d5877b06de 0x1f0c3ed81c512aa 0x25b412f46898fc2) (w 0x2e40b4895d947e 0xe3404e81ef03da 0xe3619e80b70116 0x26442c88ef03d9)) (q (w 0x107c242845d02d2 0x28fc15185250f9a 0x22c1c687ab06de 0x149c431438d8fc2) (w 0x1d543f08689071a 0xe3646b87090fc6 0x10c08280270171 0x191451c81ec8d13))) (q (q (w 0x29ac408896d8466 0xdbc3dc83dd0fc2 0x47c3f189550f56 0x1f0c3aa838d0dd6) (w 0x454201438d91ae 0x1eec4b0873c91af 0x2a060dd88d49473 0x1d82544c51f0dd9)) (q (w 0x2e23b0c83f110e 0x26404581ed12ba 0x25764018169016e 0xb9a545c51f1471) (w 0x127c19d894d051a 0x107c43f807508b2 0xb0c15f810702be 0x7b405c825f0576))))))) (q (q (q (q (q (q (w 0x28fc117809902d2 0x22c4ae8a9903c6 0x1f92045c803016e 0x147c3e240b78a3e) (w 0x200e28f875684bf 0x2a224aec51f0e15 0x266a546c267023e 0xdbc1c68a938a3e)) (q (w 0x2a5e29187ae952b 0x2a760fa81bb04d9 0x2040f0820f1519 0x19fc3f8838d03ea) (w 0x1bfa546c1ed0466 0x7b41198a8d110e 0x22c54a8675107e 0xe043be408b8132))) (q (q (w 0x14b4549851f0906 0xe34045895d03ea 0x1c6a045c38d016e 0x97c1c64a8d8376) (w 0x22e1c688030116 0x2a020d4c1a902d5 0x6a40f5438d8436 0xe0c3d04a81840e)) (q (w 0xe0c36f4a958f72 0x2a6436f4a9f8dd6 0x238c10787ad043e 0x22c3f54a99841e) (w 0x207e14c881e8117 0x147c550c5210f9d 0x210429386ec9547 0x19f2420c67d0c9a)))) (q (q (q (w 0x51c2264aa58c9a 0xf6e1ed8940828f 0xf4a4a0c21b1539 0x17605e80bb00ba) (w 0x110c3f540bd813a 0x2aa628f87ba954f 0x2aae14784910589 0x9a408780990175)) (q (w 0xa3c43b4aad8376 0x2ac628f87ac955f 0x1c92544ca3f1511 0x2a740f08ab3844a) (w 0xf7442088111532 0x2a2406c811f1552 0x19fc33e87f10c9a 0x2abc3be4841817a))) (q (q (w 0x2204549851f1546 0x210604588411103 0x19d441f80bd1515 0x22c44088410116) (w 0x2f2420c08112ba 0x25543d540bd8102 0x1f6c242850a9103 0x12b425c87cd061e)) (q (w 0x1524292840509aa 0x20fc403864d0a9e 0x10162fe85ff0c0a 0x6ec202884904d1) (w 0x1bac391811f077a 0x83c1ee8a3f044a 0x1ee404781e10fc2 0x14943e64405817a))))) (q (q (q (q (w 0x2ab439189f71513 0x8e4443869f0fe2 0x16043f084050a76 0x220404781e1041e) (w 0x1f5438480bd0f72 0x2f6553808b1082 0x2f4202c8030ea9 0x2f412f87c2817b)) (q (w 0x1c4c52a8720817b 0x27419b425f8e32 0x200e0e28946866f 0x2062420c5830a69) (w 0x295436d4819838a 0x77a4a3c6e70dd2 0x149c3d049c39386 0x2a2e293874893ef))) (q (q (w 0x23c54cc3350dad 0x160c2478495123a 0x2f404585370a6a 0x2641e980ba817b) (w 0x232e05e88ca9553 0x14dc420848f11a1 0x2f43d7808b1196 0x5fe0bf816a9197)) (q (w 0x201416588ff1531 0x22c04780b70fc6 0x236a045c8cb017a 0x146403a40bd8672) (w 0x117a465c0cd0572 0x6ec4f8445f82c2 0x1f5423a877a91b7 0x1e0c1a649f18fde)))) (q (q (q (w 0x6ec10d8264955b 0x7144ef892e956b 0x15602a840893bf 0x19b2438c48d10e1) (w 0x8543874ab79052 0x124c446470f8e4a 0x182e1ee860a9573 0x22e41b1810b1435)) (q (w 0x248c1a5828f053e 0x47c10d82669437 0xc1418185549577 0x217e42f82688aab) (w 0x193a46bc3e111ad 0x193e23b84b5062e 0x1b8255ec29513d1 0x150c5564947928e))) (q (q (w 0x10ea556c5190a8a 0xf8426c4abf8842 0xecc18a840889b3 0xece00c80b2862b) (w 0x13662a884d90aa5 0xca560c1f50d65 0x26a400582f10376 0xd041368267135a)) (q (w 0x175c316860101ce 0x1ec0f985c70b92 0xce0dd84cc8017 0x18a430484e30b55) (w 0xaac26c831f0c56 0xc7e0f987088557 0xaaa001c0030b49 0x2cc1a082ed04fe)))))) (q (q (q (q (q (w 0x1724155c8c90aaa 0x17fc300883f0c5a 0xbb620483db0bfa 0x2ca266c3e11439) (w 0x18142e4864d00aa 0x172452f40558c02 0x136609288790386 0x193409284cd05d9)) (q (w 0x15602a82ed8c0a 0xedc03d81251576 0x1d40d788ee89c7 0x49402a88c08aab) (w 0x1561db807b0472 0x9aa1f3c59707cd 0x149c367459794c2 0x18ae54989548b4b))) (q (q (w 0x1baa43cc5230fc1 0x149c43c48ef8a3e 0x297e293870a935b 0x298619c80a106c1) (w 0xaaa55dc22711bd 0x17f441f812509b2 0x18042e485ff0c5a 0xece03e83b28557)) (q (w 0x1b4a561c37311fd 0x4415b4ac5844e 0x2b1e112884a856f 0x230c19c855503d9) (w 0x7cc38545558142 0x1f3a565c6cf1593 0x6ec2948725158e 0x2b0c3be8021117a)))) (q (q (q (w 0x98420183dd0f76 0x7b404981250a96 0x1cf411981eb02c2 0xedc45d89d50472) (w 0x24c55d86ed00f6 0x8cc11c873d03da 0x2756563896e917b 0x20f4113880d0555)) (q (w 0x1c9427181bb0dda 0xf6c46b840913aa 0x1b3c56588bd024a 0xcf431585270116) (w 0xada155c54b04c2 0x1dc26688bb110e 0x83c0e181b903c2 0x1fc42d0898b04d6))) (q (q (w 0xaac3228651107e 0x2b2c45e81250f32 0x18ac293808b0d9e 0x9ae2a58261067a) (w 0xedc155cabb0dd9 0x1c92135c52704d6 0x843be43db937a 0x179451c89cb1586)) (q (w 0x17f4300883f0b92 0x152c130866d0376 0xf6c29d88bd024a 0x9ac29d80550dda) (w 0x18ac2938acb0d9e 0x152c130808b067a 0x1baa02ac5270e16 0x62c136426b810a))))) (q (q (q (q (w 0x17242eb860101ce 0x24c56588bb0b8e 0x257c37681ed076e 0x89411386cf0e4a) (w 0x78c0ef8077041e 0x8e4119853b029e 0x7cc0fa86cc8317 0x984045818a87b7)) (q (w 0x62e2a580550a4e 0x1c943768acb09c5 0x77c3678225044e 0x53c130854b0116) (w 0x13360c5852700aa 0x152c04581f30d9d 0x1692271c52704c2 0x18ae130854b0116))) (q (q (w 0xeac00080e90285 0x1dc4c584d905da 0xcf40ef81e3041e 0x53c130854b0116) (w 0x18ac0c5852700aa 0x15652f84cd09c6 0x4842d640e9944e 0x77e559873c8317)) (q (w 0x1b3a176cac50de5 0x13362938233108e 0xa6426d846d0891 0x138e2bc867889b3) (w 0x1eec45181610895 0x249c34d85b709b2 0x1f3c4e2877d09b6 0x133429485270fba)))) (q (q (q (w 0x14dc23188af0af2 0x112e07485a50712 0x133623884750e11 0x148c293844b0fc1) (w 0x13660b081708897 0x1f841c48a130fad 0x148c0748527122e 0x30404d87928b6f)) (q (w 0x4b61c3812d0176 0xe1e2d2844b0b6d 0x112e3ea89c50eed 0x125a2dbc3891425) (w 0x18ae29b85350af2 0x297a379c1c11375 0xe1e1c3880d83e6 0x32e04f80cb00e9))) (q (q (w 0x1b2c36488190d8d 0x7144a248198d9e 0x4b40228aa8908f 0x22f62928702825b) (w 0x1fac2d248d78e16 0x275651e81e0928b 0x270a513c6e5044e 0x289c56386d5044e)) (q (w 0x14dc07282aa944f 0x844b185d905fa 0x14a43e789c50efa 0x149c237852b07fa) (w 0x3a40e28a690a76 0x1f2a155c945070e 0x149c3ee45d98a4a 0x26dc0f042ab8556)))))))) (q (q (q (q (q (q (q (w 0x26de29387d6928b 0x7447d42ab8556 0xaac52f41218242 0x28f601081748557) (w 0x284c4e28a850261 0x1b9411789d494d3 0x271a554c71d13ab 0x45c1df800b8016)) (q (w 0x254c4a4845a877f 0x17242f280ae88b7 0xcf4534896e815f 0x149c15580e90a96) (w 0x59e4cc81668557 0xf524a4c113133d 0x2a04102854302fe 0x2bc300417f83d6))) (q (q (w 0xe1407c805e840b 0x3e62bc88ae80bf 0x187a4b7c0e90556 0x1c9415881bb12c6) (w 0x1bb417e89bd0532 0x14cc3eb80e50a6a 0x15e429583fd09c6 0xa16142847d0042)) (q (w 0x14ac1fe82fd05c5 0xa1424787ce85c7 0xa163be85790a66 0x1b3c385838700be) (w 0x3a4155852712de 0x714102826481d3 0x1c84401871e8557 0x44e089818a85fb)))) (q (q (q (w 0x62e08b807b0b2d 0x24021c3c0e91359 0x25be391853b04d6 0x87410a899f843e) (w 0xde01b80ee9503 0x2b2077c96b0161 0x9b24b5c11700f6 0x7e42f3411b8236)) (q (w 0x42608486888bcf 0x1272001c0530005 0x7d439d4053895e 0xe0078002893b) (w 0x160a007c15d1531 0x2f22dbc8570b6e 0x17844a440bd8142 0x59e0f9899502ce))) (q (q (w 0x9b22f0c4a90849 0x1a2608b882d1346 0x113239dc0e912a9 0x2362009c0150026) (w 0x13fc4b986650466 0x213200ac4db0972 0x71400a86b502ba 0x110c40c86cb08de)) (q (w 0x23662bc88e89033 0xa641ee89fb0805 0x1b1a4aac8250d86 0x255424789738a4a) (w 0x2364362811f077a 0x206640c8a470d76 0x25560dd846f0029 0x207e44383dd103d))))) (q (q (q (q (w 0x1aec36285550d86 0x25543658a4711b2 0x8bc35b86b50472 0x1ac404888e1044e) (w 0x98436086cd1032 0x1ade553873b0a96 0x78c1be812d001d 0x26402e4819811e)) (q (w 0xdf6047837d00bb 0x284c4b949a38f56 0x215c4b94ac386f6 0x152c1308ac30b06) (w 0x187448f80749587 0xd0c1a2881b074e 0x273421c87830d3a 0x116426a850509ce))) (q (q (w 0xf7429286c7083e 0x209454385330d86 0x138c24588f10d8a 0x1b0436686c91586) (w 0x1adc39d854b04c2 0x4b6096862a89c7 0x57a561c08f0712 0x2b0c4c28ac5801e)) (q (w 0x2a0c1c4808f03c6 0x206404787fa9587 0x138c39d8ac30f56 0x16dc16587a69033) (w 0x98440c89a3115e 0x138c35b873b0a96 0x138c2a582610116 0x152c07c808a8b6f)))) (q (q (q (w 0x1eac1be808a81f3 0x98427185b701f2 0x1b3c07cc73b0a96 0x23c165812c86fb) (w 0x22c45783890f5a 0x4b62a582610886 0xb2c0f1848d1589 0x23c40286930706)) (q (w 0xdf409687ad0fae 0x3e43f0873b01f2 0x4b652a86c281f3 0x22f21bec0f90d65) (w 0x3e437e88050596 0x3e4385873b06fa 0x78a07cc0f90e12 0x15e4222400f801e))) (q (q (w 0x138e2bc864086fb 0x150c2a28783068d 0x10b428e45b78a32 0x15342244641868e) (w 0x1ade186829e8a9b 0x1ffa08dc1c30235 0x3a448d47ff8786 0x22be29287ac9033)) (q (w 0x268e10e821f1551 0x181a1c9c39306a9 0x269c4704ac387ba 0xe6455e49a78dc6) (w 0xcc445c80a305ba 0xdb44fa40a386da 0x99c3fb81728733 0x7b40f7823302c2)))))) (q (q (q (q (q (w 0x138e1bd84e2957b 0x2132184c3090b95 0x2441934ac5829e 0xc9e1bd88d90dd2) (w 0x28c565c8f1053d 0x22400740a386da 0x110c14f8398801f 0x2b3611388e08733)) (q (w 0xaca567c20f109d 0x18ca399c4070e66 0x20b2319c90d075e 0x1f2c0e28ad1840a) (w 0x14dc46c846315a7 0x16a256ac37b03e6 0x78423182ab044e 0x3e40f98537064e))) (q (q (w 0x1b94155c37b0122 0x1dd407c802115aa 0x1c7440889d4864f 0x23ec2e481bb0c92) (w 0x8cc0f680930162 0x1ef409283dd0c0e 0x840f987b3064e 0x1c0c4d1877501f2)) (q (w 0x2b4c37243279032 0x14dc50c88d908c6 0xdb413080a3159e 0x1dd401081f30662) (w 0x206419380f90a96 0x1bb2193c5250e06 0x2bc300882d0556 0x18ac27187dd038a)))) (q (q (q (w 0x206401081f306f6 0x1df407c87cf08fa 0xaae40c8acf064e 0x2b140b083090161) (w 0x7cc0f681eb0126 0x3e4092847d0042 0x24c5628abc8613 0x7cc184823313a6)) (q (w 0x3e4092847d0042 0x138e0dd88a48613 0x2b3c3be83090f75 0x1f3c40c82ab0f8a) (w 0xaae193870b064e 0x7cc08b8ac51149 0x118c3be8021038a 0x1bb43858acf0a6e))) (q (q (w 0x28c1718a190fba 0xcc41a8854b04c2 0x3e419382ab06da 0x15341aa40a39032) (w 0x7cc40686fc8557 0xc262bc859e85c7 0x7b4113806f02fd 0x152c09880e90dbe)) (q (w 0x1ba20bfca850612 0x25544a243279576 0x1b7c1138a69144e 0x5fc1be8327070e) (w 0x23ea0bfc4270a96 0x7b40e283558126 0x3a43b787a90042 0x5fc10f81170612))))) (q (q (q (q (w 0x5fe11982e31226 0x1ea44238a690f4d 0x2b1c38b454d8a96 0x1bf4293854d043a) (w 0x5fc17183090a4e 0x3a42a686fc82ff 0x8e410a82e30612 0x28c07c817f0a76)) (q (w 0x8740dd88fa82ff 0x7cc56380930e2e 0x1bf401081ed024a 0x8cc074876f0f46) (w 0x153655d86e28613 0x1c5c0dd873111b5 0x8409281f3158e 0x3a43b787a30dfa))) (q (q (w 0x1dc2aa43098612 0x221c51287a10aab 0x17f4300883f0b92 0x1bf409281f304ce) (w 0x854074876f0f46 0x984184853b0472 0x5fc05180f90a96 0x1bc40e0801482ff)) (q (w 0x2b1c23180158e0a 0x7cc29b8a130e0e 0x251411386e68613 0x18044168a2712aa) (w 0x16a60e281750bca 0x45c0dd859904d9 0x109c2d483270e42 0x25543894599958e)))) (q (q (q (w 0x1664010844b0ef2 0x1c1a225cac701f2 0xf5c45c4015802a 0x16a601080ae8b33) (w 0x211c13287770c02 0x2a40f1462b838a 0x231c300814f0b92 0x8408b8ab50376)) (q (w 0x18ac3bc83270e42 0x7bc0f580930466 0x118c00a844b02c2 0xc2429b8a13158e) (w 0x2a607c837b06fa 0x83c10e821f1385 0x2a60bf80a30152 0xc26010811711f5))) (q (q (w 0x18ac30085a90ef1 0x85411c81bb1296 0x3c17e432783e6 0x5fc07c81f3064e) (w 0x14dc231853b042a 0x5217ec0a31426 0x284c23182fd001e 0x3e0bf80a30a6e)) (q (w 0x5d40a7816108b5 0x28c1be800e802b 0x3e054817f06f6 0x8424080150e55) (w 0x560e2841f090e 0x2a6236846f0ded 0xcc41f586230f0d 0x23ec010802e85fb))))))) (q (q (q (q (q (q (w 0x27fa193c1f312be 0xf7414c809306b6 0x7b437b87010e0a 0xd6e13081f311ba) (w 0x1c6c1f5c1bb064d 0x1c040f68ac70126 0xc9e41b83268897 0xf7414c8a510b89)) (q (w 0x1c7c38c80210162 0x7b4563802f0126 0x257c11983270376 0x16a64fd89fe88b7) (w 0x1c141ee862b8532 0x112c22d86f70dfe 0xd6e119821f06b6 0x2b3c51381bb064d))) (q (q (w 0xdb4213835b0da6 0x1c02193cacd0466 0x9840f988dd14d6 0x2b1c54689ca88b7) (w 0x22aa395c7730042 0x1ed43b884991486 0x1d8444385490812 0x15442a9821f077a)) (q (w 0x1cac3804499907e 0x179432688c90932 0x180430288070b92 0x116c13385fd0bfe) (w 0x7cc5614499843e 0x1cae36986e1159e 0xdb44af84990a9a 0x27fa193cacd064e)))) (q (q (q (w 0x1cc61ee89cd0d46 0x1c641f5c09307d5 0x1cc437f8ac703da 0x112e06c821f0896) (w 0x2b1c0f683eb0da9 0x112c56686d3159e 0x99a1f5c36d0466 0x45c10f845b1052)) (q (w 0x1534566872a8897 0x116426a83eb0896 0xa8c1938487083e 0xc642a3432786da) (w 0x18cc39988cf0622 0xfae1ee829908ea 0x280a22dc5450f05 0x85411c811712b6))) (q (q (w 0x252a2a3c02103e6 0x151c4d381bb040a 0x1dcc3df802108ea 0x53c55e420583e6) (w 0x1dc50181e30126 0x1dc451284750042 0x18041ee85c90f6a 0x814092898b0c0e)) (q (w 0x8160f982150472 0x151e11c8ab7134d 0x8e42a388291315 0x116426a844b03e6) (w 0xa8c1028487083e 0x7b2102c2150472 0x167c28789fd123e 0xc3c0658435086e))))) (q (q (q (q (w 0x101c1a681b50e0e 0x78c19a8269125e 0xeac3f8861d0c9a 0x287434f869d0122) (w 0x4941ee89610da6 0x1bdc38086ff14d6 0x85411c8261040a 0xdb4193853b040b)) (q (w 0x3c0bf80a301f2 0x45c1ad8498864f 0xd6a225c54d159a 0x123c4a3435b81b2) (w 0xd6c287c537159a 0x1264287435b8896 0xd6e225812506b6 0x1e0c225c5451035))) (q (q (w 0x160c28284e710fe 0x121c20f882308b2 0x984151835b0933 0x1a442d435b8a96) (w 0x143e198829f1436 0x152c130835b11e2 0x81456589f486b7 0x14ec1ad854b04c2)) (q (w 0x28c07c832706b6 0x10e2007c00f02fe 0x2b3c416417f8992 0x2b3405786ed0c02) (w 0x120401081c503e6 0x1eb41bd837d0fba 0x176c00a420581d2 0x1f5c30086030bca)))) (q (q (q (w 0x8e44c1880304ca 0x1df200ac1c503e6 0x16dc17e4205840a 0x54102853a85fb) (w 0x28c07c837d0fba 0x3a43d6837b0efa 0x56007870b001e 0x17142f181bb1395)) (q (w 0x7cc5638a510e4a 0x1df401081250532 0x277a102c7bb07ba 0x1ce3ee80730466) (w 0xa441a18a230a39 0x21fc225863a864f 0x98424c8073064e 0x1f5c20f84870f8a))) (q (q (w 0x1df40f98125040a 0x1f143dd83dd0546 0x1ce2a580e90f5a 0x1a7c3f889831315) (w 0x1cc29d8a390472 0x3c00a87c50146 0x143a039c0f903e6 0x152c07487ad06da)) (q (w 0x86c1db800a840b 0x2b1c55d87250dda 0x2e09286af0f32 0x150c2a2863b08ad) (w 0xcc4298851d0b06 0x107c00587ad06da 0x152c1308205090e 0x2e38587c50efa)))))) (q (q (q (q (w 0x18042e485551449 0x152c130898304ce 0x1df40f987c5024a 0x1cc005853b0472) (w 0x5405180f90e16 0xf2c01b400b801e 0x3e11480d114ce 0xc8200ac5250fc1)) (q (w 0x1f3201bc5ab0c52 0x28e0058073802a 0x1bac1358181001d 0x83c10e821f0e46) (w 0x6060ab84e2801f 0x172445880771195 0x9b447d86010126 0x89c384802103e6))) (q (q (w 0x150c1e58a66840b 0x89c06682b901da 0x344102810f010a 0x1bac4b782270376) (w 0x1e54356800f077e 0x8cc0fd87090146 0x1dec07c87ab0fc2 0x1543e142058016)) (q (w 0x15600587ab040a 0x1f544f882990555 0xccc18642058ef6 0x5b4273841b0f06) (w 0x12040b084590fb6 0x107c0b381f108c6 0x17242f282050886 0x17f4300862f1002)))) (q (q (w 0x45c47d826d0126 0x840f987950d5a 0xa8c051823b0466 0x2c3bd80f90f72) (w 0x150c3c141678376 0x3444658a290572 0x7c61e48091044e 0xbf2102c0891201)) (q (w 0xda419889e90d6e 0x9ae2a186228453 0x8a619882290ffe 0x3c0f886eb02ce) (w 0x8cc10287230fc2 0x7c00b0146 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302908),(1,23576857594766550171230217),(5,1121506266901839937),(7,4564069583731552052423392410198057),(9,196819561537543),(10,16643981413),(17,9482599341920093413526),(21,1153054008711544992),(23,16711745608),(25,732891031327407791653662302216),(26,2292184663456931902743279120392217),(27,2271867584580155762065474714730502),(32,14942214005766452543494),(35,12953436304),(37,96718677764131256136867865),(38,25389877335262724232364036),(39,11678236816),(41,15495773987504701005869),(42,64080447979447787440316479),(43,129660245848911147956273160),(46,14496768148),(47,1121528813467541656),(48,14026997897),(50,77380144857966264442298513),(57,16644866168),(65,120960776315033),(67,120960776315037),(69,139653010686105),(75,152837887868951),(81,1026930674727059521),(84,109958746939495),(87,127243279689435022388043784),(91,17046683769),(94,118210050629780),(95,106114550341785),(101,115459392512148),(104,986392784616775837),(111,12986944721039938265109),(113,118211795796121),(114,9187527955595959443481),(116,136897721180225),(119,84631817387995073616224264),(120,1585320401322631191),(122,210015244001311),(123,405371247342608407),(124,69827041959960),(126,84627131914996503032307720),(132,900824939506114708),(137,118477608307068424572575750),(141,96716463916146682937712657),(142,1062181872851422762905601449992),(144,180758892994095774673597022225),(148,123706736386205),(149,1148522371202113693),(150,529884280681270071676941967384),(152,628948804444721803117698023622),(154,1540287703718486089),(156,96718234970215894344990737),(157,1148548761561784510),(161,1008911880453062808),(162,99136086636484344456749124),(163,13208337187766832242723),(164,14093884491596093202491),(166,15237276342003666550819),(169,279803768465896887926265290777),(172,732891939054749633958316810245),(173,30225580658762185879633924),(191,8892375604550803497156),(192,2109620682314967801158933888106504),(194,128655344099495),(197,210469454010731877566282670102),(211,12819243169),(212,15436439719),(214,16040427691),(228,299615645498825792033369989145),(229,106114751766686),(230,132503030833310),(233,1761470),(235,9187469421997560873044),(236,9482747978302399094932),(237,3346855095777955409303014878740488),(239,103912170799148),(243,9445881514501053145239),(258,125908377100461),(276,614087478790724778070812090488),(287,1720444884227678255),(288,1720444883153936415),(292,106115691405456),(293,837737704774410285),(297,1148555360107765935),(298,140200686117008),(302,17114079391),(303,594275903767804233058056151084),(309,129207985914043),(314,141300197499030),(320,3763523139640452431888),(322,41377109986653455141280393188308492313),(323,9924726655810712150020),(324,11953940565911115702276),(326,1085493419445952713),(329,71335183677961896250147016),(333,487302628425351562695454515688255405555718),(334,179227241021511),(335,15436677319),(337,14362935495),(338,15436792007),(339,141303285129407),(342,1053963823134769180),(347,3173191286739758669840),(348,1126004373065261213),(350,70428046519326764671738004),(357,1157562008801550489),(364,15053020595190753755202),(365,1053963817161752604),(368,124259781009618),(369,116552595087385),(371,15705260236),(374,103907741466652),(380,1067470223769706644),(387,1121523315238412441),(388,1480776851407632586134903368917014),(389,1121524415822626856),(390,614088083401199529126352347256),(394,12987016787981436035104),(399,1116958682648092697),(406,1080987069898653896),(407,1008921229187940496),(411,9371954914522669039769),(415,9224218816399864447120),(426,373877539122615097558330187784),(434,9482774990553374834841),(435,132504104607902),(451,8523522113),(454,299612925157333121948908331037),(457,1540282205959020614),(459,1945606722245320730),(460,1121514519011065959),(472,12987079838376621506589),(473,84627943571740694122012677),(477,12987016787980898795549),(487,123160135106716),(489,10805756048),(490,128654404575399),(493,1116976274834137129),(499,1947346557762028715567063146561542),(500,12913288357382577635358),(501,95044101595966700771953947632452120516523706275659782),(508,1008928926708973726),(509,1144037465621479582),(514,16644571200),(526,115758226189219107797663769),(529,1085496718383702214),(546,1153058409979617496),(547,3121505),(557,9261319493223376789691),(559,1071984270166769703),(562,131956832239721),(563,13208332683068834390054),(590,4464621008333759127584),(605,1080989263283986477),(610,1148550412104351937),(614,136346489118793),(617,17114325136),(620,89466672332403930195853320),(623,136904768659657),(628,77380144848958513820860591),(634,1080995317913796782),(635,1144046262788374702),(637,12953575568),(643,1148550411768570033),(644,500914421643819640010762882085025894088710),(668,129661463554701342867070988),(669,1523770),(687,99136086636478846428848136),(707,25390246441303525124259844),(708,224496517633718386492145986908729745885438107503951876),(709,118780098020886115820675078),(710,222849155601905811259270414340),(711,1787965338231554052),(712,8154420251766474367133),(713,14610172612439680614406),(714,1842008533760000004),(715,160950945523554989120541605908),(716,1121514519011049567),(717,12986944727637813633041),(718,3481897),(719,140754200436965),(720,3547417),(721,2150158270771006118235229424582662),(722,10201243672),(723,3219725),(724,37782510954693659789074457),(726,14462598659850004201478),(727,1878052727834763290),(728,14794640053176776130566),(729,3481929),(730,71284334221343605186022511657191997465),(732,3219733),(733,127006546272400),(735,3252503),(737,3350807),(740,3449113),(742,3514649),(743,120960776315090),(744,3219739),(745,3383611),(746,3350811),(747,3416349),(748,131956697178224),(749,3481969),(750,732891937394506636878170759173),(751,25994340245071138465562628),(752,126459139874987),(754,3449129),(755,36574175336292354722398233),(757,3547433),(758,3416365),(760,1661888742619406406),(761,3547437),(762,8892402627248280846534),(764,3350847),(765,140200283291802),(771,314466089897892898503926415385),(772,14499618272979467206722),(773,106390158108042179981795401),(774,3252549),(776,3285319),(777,125908376985757),(780,3449161),(781,3514697),(782,3514711),(784,1148554807130562720),(785,137454725931218),(786,14610298737421724516418),(787,614085967448973804700899147924),(789,309516143240291881924310573081),(790,3416405),(791,3383639),(795,1153027620096811168),(797,1085497817693896828),(798,972894627433259077),(800,75566460940097947514347730),(801,11843061914494528815112),(806,3514721),(807,111225344823623436009480237),(809,3416421),(810,1022438076189417620),(811,140204578652364),(812,10957874945921974403120),(813,14295769245),(815,111225344855152482161369129),(817,792315780876008606474164346905),(821,99136086609449551411879961),(822,96716463925155532466659369),(825,96716463916148333211934761),(827,3449209),(828,140754200436967),(832,12138209819673881657352),(833,1053962173263904832),(835,140754200223957),(836,792333613122143732613196783641),(841,136904768659609),(842,732894658104826098746225098777),(849,3137889),(852,564532698138107373520033136656),(863,1157562001888608352),(875,8412688192243150422164),(878,1157562001888378944),(889,111225344864159682825560109),(893,9482747975546706886752),(903,837764093053476908),(906,1153061709118488743),(918,1148550412170936464),(920,38388006954232194848235545),(921,257520848090832965900962103304),(922,314470926117851349313292787760),(923,2048704126141286925042070294044694),(924,126939609415521811590152224),(925,69827042123841),(931,10330856755609555116040),(941,1343641),(942,9150639024383072641144),(945,193520556802127),(950,614091105900288072827924979832),(961,1053968221517553861),(964,128657693253789),(966,631425288764845945698136006820),(967,140203505000658),(969,905319193217540233),(971,13023694083003829846048),(973,9224403481030506987717),(975,9408970009756571443397),(1011,8449599696438547857609),(1012,12986944727088997072925),(1013,1884313),(1014,262470492037476332791580901380),(1015,126457259958377),(1016,3547457),(1017,96716463916148333211803673),(1018,1764762774112797123438590556241924),(1019,2629929),(1020,36573843258876829008003104),(1021,15302230164),(1022,1360021),(1024,3383655),(1026,140754200207513),(1027,3416445),(1028,3121473),(1029,584378427639960483573290868876),(1030,46733606723609),(1031,132506655170733),(1032,12987070831177568092189),(1033,2629913),(1034,120960776315028),(1035,999917878962200774),(1036,1121521665768939585),(1037,137454121869525),(1038,3449175),(1039,4685936918815998287934),(1040,864785694777548849),(1042,136904768676053),(1043,9482581286284998475860),(1045,314473343821745466103629717545),(1046,96718234826097956214775833),(1047,16779067605),(1048,12987079838376689066016),(1049,1157565308677783648),(1050,227055460081686),(1052,193520556695584),(1053,137451705696443),(1054,96717644530288697490612249),(1055,3383679),(1056,9372067517708096962752),(1057,972895731106496665),(1058,36573843258877928788131888),(1060,1253439),(1061,15369470125),(1062,1745060),(1063,1745084),(1064,14130714927699797540944),(1065,38387564223370525569056809),(1066,1661896989224960060),(1067,140754200355045),(1068,117108324352148),(1070,1740983784122442582180239336839755547642213425324222423046),(1071,13023694084103609909280),(1072,115459056893975),(1073,977391630326628436),(1074,12953428132),(1075,136904567357641),(1076,1540249),(1077,14295449750),(1078,9150670558377631498360),(1079,136904567234713),(1080,136904701452441),(1081,77380144848956864553558161),(1082,1153061709118554305),(1083,118761551593620),(1084,16644014165),(1085,1153058409308422345),(1086,2089119),(1087,1062977070912282820),(1088,16644735096),(1089,12953542806),(1090,17114292374),(1091,1720444883154165822),(1092,1126004372998037658),(1093,111225861386506744800010320),(1094,8707908163813708046537),(1095,71335183677954748685951124),(1096,7822284272946888998961),(1097,77380661366798129219289281),(1098,1085496718383685828),(1099,8671001163216125796516),(1100,1040457422299799716),(1101,1693419985244192809),(1102,8449599696438547857613),(1103,136905372795073),(1104,136905372770497),(1105,14429765785),(1106,2109531549120834369277268628602888),(1107,1153061709118038183),(1108,3088665),(1110,227054990180374),(1111,14227906644),(1112,84627500849882925092773908),(1113,1153058409174204617),(1114,693275741144415467583658205204),(1115,14429962393),(1116,1121518367436087494),(1117,84628386334139105665007636),(1118,15301845032),(1119,1148555359436914863),(1120,96716463925155532466528281),(1121,1761446),(1122,12987016787981905764384),(1124,1261038684137005063),(1126,125906699264148),(1127,38387453524891685003911241),(1128,139653278580821),(1129,1884309),(1130,299612925157333124148669841437),(1131,1867816),(1133,96718677547956825762406441),(1135,1540253),(1136,14295728285),(1137,14295728281),(1138,13208364209916567281737),(1139,139647976980564),(1140,140754200305877),(1141,299615645498681674095508324377),(1142,12986944727638283100185),(1143,136349911851036),(1145,89466672332408328242364424),(1146,299612923976718983233360175136),(1147,99135754568056224639950865),(1148,8301994210404001357972),(1149,160950341060645181805954252808),(1150,12752003231),(1151,9372067508911466946752),(1152,125906632155284),(1153,2941225),(1154,180875971715142),(1155,31435539689723368883929156),(1156,1148550411634647238),(1157,140754603065531),(1158,1540284404982276166),(1159,140203706269883),(1160,136905372664001),(1162,111225344855152483302449200),(1163,1867861),(1164,972895727750684808),(1165,15302557780),(1166,1867988),(1167,188026622558295),(1168,995415928669397190),(1169,1121517267924459668),(1170,75264340179174478960689301),(1171,1720444884228038718),(1172,17046683733),(1173,13577880060690558484528),(1174,1085495068914647213),(1175,12987016787982039982112),(1176,1022603762377029074485538250853),(1177,136904701575369),(1178,8781695141208057897161),(1179,136904701567177),(1180,8620598555554103547119666670936112),(1181,16779067607),(1182,1884348),(1183,11678310503),(1184,96718529973994889230417949),(1185,732891938021731961982089986073),(1188,119686534126683053747281926),(1189,96718751334931471333171241),(1190,76775645036654204836135110),(1191,105565599539261),(1192,136904567349449),(1193,1121526065091354788),(1194,38388006967746290788966441),(1195,17047388286),(1196,1761343),(1198,991272),(1199,1008892082800304153),(1200,14093884482798926438459),(1201,130870057148278909912162312),(1202,71335183677956398759051412),(1203,2271892346101135253292025345753104),(1204,124830151204916430780481623),(1205,84627943612281336904228886),(1206,194070111248447),(1207,9150616450849195786268),(1208,96718751334931471333040153),(1209,125354527137816),(1210,38387564223371075928965168),(1211,864785694038827049),(1212,1720444884228038750),(1213,1581213),(1214,973055027054508584266096984109),(1215,1228863),(1216,10000236572),(1217,4362575931),(1218,136904701649097),(1219,732891937394493123879929782280),(1220,1053962173800874068),(1221,96717644530288698296041497),(1222,12617810077),(1223,128657491853436),(1224,17114341526),(1225,17114341542),(1226,49187115389179558831165582860662022152),(1227,12752044187),(1228,89464347826477860678557704),(1229,14228095097),(1230,108210888601076361631170598),(1231,614087475100948039991111925804),(1232,120960574849172),(1234,106115556016156),(1236,11806208974137992618001),(1237,15369511085),(1238,2031701),(1239,96717644530287598515912729),(1240,792310943992116007042155880473),(1241,742782159229612500528939687948),(1242,4612172460518827106333),(1243,15435874389),(1244,16779067611),(1245,111225344864159682825420845),(1246,1417373),(1247,103365636096028),(1248,136904835899580),(1250,136904567431369),(1251,84627943648315082530856985),(1252,89466044926932641957191688),(1253,732945130130569678362230595592),(1254,1720444884026662999),(1255,1612420065218322502),(1256,487338852971504678199287786186679093895176),(1259,1022435876964696212),(1260,84626873593025476553809925),(1261,3023169),(1262,96717644530288698296041503),(1264,7859258841836089974932),(1265,99135754491495030840434713),(1266,42540468498608193416865814371235135520),(1267,136904298897601),(1269,13023869734385554604100),(1270,1253437),(1271,136904634474695),(1272,1117019164847710249),(1273,96718234970215894344867865),(1275,117661972275286),(1276,13208440776058035019846),(1278,9482702919763586662558),(1279,12987070831177568067609),(1280,111225861386506744732852297),(1281,160950945671164970507236982792),(1282,1540282755445940249),(1283,633902378396452638231413375134),(1284,1556629),(1285,3579091739247999844422),(1286,140204444418241),(1287,1148554808472903833),(1288,96717644530287598515855377),(1289,136904701681880),(1290,7969952812676565639318),(1291,140204444623080),(1294,4685909895569302077472),(1295,9482747967849185853504),(1296,17114063001),(1297,138002401026172),(1298,84628386370172851560062996),(1301,235851553103894),(1302,554661216424246094485516697625),(1303,9482747966749674209344),(1304,1157562000948854848),(1305,1157562001888510016),(1306,1157562008532287552),(1307,1157562001754292288),(1309,5756068766866727477272),(1310,732891938021731965830582026265),(1311,12550643865),(1312,116558769324076),(1313,1720444883556638767),(1314,140200283291799),(1315,136905372639433),(1316,309519165960682791220285775897),(1317,1343645),(1318,34156213174255431560331334),(1319,1360031),(1321,129207918723269),(1322,4685981958111478079561),(1323,15034122336),(1324,12953542822),(1325,1860043276791914518),(1326,1117008714118381652),(1327,696360),(1328,14899937495),(1329,8449581680390569533588),(1330,732894659211671279963491057700),(1331,1117021365079736440),(1334,12885598272),(1335,14020088505352818630716),(1336,14765719765),(1337,9482747975546706985060),(1338,9482743415871583944800),(1339,14228652096),(1340,136903761911961),(1341,1080989268317118505),(1342,1080987062314213425),(1343,75264155680196998796443784),(1344,9150616453602135777341),(1345,15302557821),(1347,136904768659655),(1348,136354743689336),(1349,116561118470208),(1351,1540199),(1352,8117522257817988202529),(1353,1736825),(1354,8006850782430895980628),(1355,139652204839033),(1356,1026939476592099476),(1357,14295531673),(1358,96718529974003135836135456),(1359,8006589573652508475420),(1360,15301836921),(1361,1867897),(1362,3088737),(1363,1253479),(1364,125351036813340),(1365,72846230213461798211363014),(1366,9261296970277437530260),(1367,1031443076219478164),(1368,14228070484),(1369,103916399198252),(1372,9187541524128665870537),(1373,1532061),(1375,1062978720246833316),(1376,684613668176338968),(1379,15369461933),(1380,68174083465241),(1382,14295720093),(1383,1744957),(1384,18777454972011057539135551994618650632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13543ed841f0be9 0xfac4e6892f0faa 0x1d9c3dc82a307ba 0x59e3bd87950d5a) (w 0x27c41d5830d0c4d 0xcc415b89950b36 0x289403b816706a2 0x20fc2e485e50c9a)) (q (w 0x23ec2fe86010c0a 0x8743e18125135e 0x81439181bb001e 0x7cc3f08795014a) (w 0x2c3bd80f90042 0x28c11d823d0466 0x3e005870900aa 0x220202ac5270f55))) (q (q (w 0x117c4f841678016 0x5444cc816d08c6 0x12fc25882d882db 0xb6424d819083e3) (w 0x7c42a483c101c2 0x45c4ec80b30b2a 0x1baa070c1bb03e6 0x13540b680e1159a)) (q (w 0x17942a9855107c6 0x20fc2f688070b92 0x236c2fe85ff0c02 0x1e5435687670376) (w 0xa8c01081f30fc2 0x2c3bd80f90f72 0x1dc32182668477 0x1c8c4b78901022e)))) (q (q (q (w 0x840f980a30476 0x2c3bd80f903f6 0xaae10e899e8477 0xef41d881f10a91) (w 0x25c1b485c30f86 0x154c1eb80ff06c2 0x1e543b38a030126 0xcc41a8877b0042)) (q (w 0x17fc40385fd107e 0x1f8446d86050c9a 0x3e408b81f30016 0x1dc05e86ea81ff) (w 0x18042e48a2501fe 0x8a43e181f311b6 0x1f840fd82ab0476 0x3e4005877b0146))) (q (q (w 0x172403b8a24817b 0x262c39186011202 0x8ec11487c3017a 0x2c3f0877b0556) (w 0x7ec07c81f30146 0x2c384800f02ce 0x1c0f88192801f 0x3242c685d5001a)) (q (w 0x1744064400d8166 0x7fc0bc800d0226 0x13540b680e10402 0x154c2a883e507c6) (w 0x17b440385c90bca 0x17fc30085d3107e 0x7cc0dd894b0bfa 0x2162006c2150472))))) (q (q (q (q (w 0x2cc03b82010186 0x180404985d30b92 0x45c4608a030bfa 0x85411c802103e6) (w 0x184c37540bd81f2 0x3439180bd0187 0x1ab43b387b90546 0x1c2401080a30f2a)) (q (w 0x3c29d877b01f2 0x360b3800b0fc2 0x3410a823901fd 0x3c29d870902ce) (w 0xf9a05ec00b0fc2 0x5e45018121024a 0x7fc1ca80f701f6 0x20fc05e85530402))) (q (q (w 0x6ec4a585fd0ba6 0x840f987950d5a 0x8e43bd80f90e12 0x1f84007853b042a) (w 0x2f600683510016 0x16f42a482ef0c11 0x37406d81c300ae 0x280c05982b7012e)) (q (w 0x68c24d811703e6 0x8040ff80c5018e 0x20fc40385c90aa2 0x17fc30086050ba6) (w 0x1e543b388c10bfa 0x1dec07c802103e6 0x2c3f082150472 0x2f439180c306a2)))) (q (q (q (w 0x3c29d8167001a 0x2e051800b0e12 0xa7a006c41d12c1 0x8e4006400f9426) (w 0x15e17180f8801b 0x28e40c89c50015 0x2f607c81f311ad 0x1c0c4aa89850f91)) (q (w 0x1f5a061c00b0a4a 0xc3c26d828314fe 0x140c3798429002e 0x12d423c81570302) (w 0x194c06187cf0e16 0x9b430185db0bfe 0x36e00580bd0382 0x36c06ec5d90fb9))) (q (q (w 0x3e4052800b00be 0x386292871c81b7 0x3e408b80db1566 0x1bb206dc225041e) (w 0x89c06d86e50a4a 0x11e40ab842881b7 0x30c3e7870b096a 0x70413285ff0ca6)) (q (w 0x23e414180dd017a 0x9840c382310122 0x3e4052800b00be 0x36c29d8239041e) (w 0x149449987c88187 0x25c42fe883f0292 0x1b9207bc00b01f2 0x3dc292871d045e)))))) (q (q (q (q (q (w 0x1f5a07bc00b070a 0x17f441f81491266 0x1c9411786ed12e2 0x2c05e838501ee) (w 0x30c06d853b01f2 0x294005805f01ba 0x28c00589c501f2 0x28e1c3891a80bf)) (q (w 0x210205ec26111fd 0xdfc27c854b04c2 0x30e02f800b0146 0x160c06184930a65) (w 0x152c02f826109f2 0x3a43d640c38016 0x125426f881881b7 0x152c02f82610b06))) (q (q (w 0xdfc29a40dd8016 0x37440c800b01ef 0x2f41bf805681bb 0x15e02f800b0a96) (w 0x204404988350c89 0x89c11986df03da 0xf74092853b0c0e 0x3a43d087a3001a)) (q (w 0x254402f820f01f2 0x2f602b80dd0016 0x2c07dc37f10cd 0xb24194802481ff) (w 0x372089c28f1556 0x206a05ec0bd01fe 0x21fc146863b1446 0x14ec08982a5083e)))) (q (q (q (w 0x3e405287bb001a 0x2c147837f0926 0x1f143ee80db12a2 0x2c06e8057017a) (w 0x36061805f041e 0x282202bc1c10e0d 0x25fa02fc7fd035e 0x1e840428a2d00d2)) (q (w 0x17c0b5898501d2 0x2c07c81e10ffa 0x2614469405f801a 0x23fc005800d03c2) (w 0x98402f837f001b 0xb1202fc00b0a96 0x18614782c900c2 0xdcc2a582610019))) (q (q (w 0xb9a006c00b00be 0x18202fc3470516 0x1eaa030c37f0926 0x1db205ec00d0e76) (w 0x34415c85170a86 0x3400a40c3844e 0x1f9a068c00d0f9a 0x12e42a483ab066a)) (q (w 0x3760448aae81b7 0x34400580bd06f2 0xc8c06a8a6681d3 0x142c04488590842) (w 0x12e43ed84910872 0xd5c2a48093095a 0x191c26a862f100e 0xef440887310c8a))))) (q (q (q (q (w 0x3e409282610b02 0x34414787e11502 0xdac3dc83dd0a96 0x3a43e180bd0016) (w 0x16441a640d5801a 0x1bac0488227066a 0x14ec102872301aa 0xa3c00682330472)) (q (w 0x35605e800b01a2 0xf7406a831f0c0d 0x1f0c005836b0f72 0x1f8454080f901d2) (w 0x35605e80d1001a 0x1524256808912c9 0x124406186eb077a 0x17fc40380db0fb6))) (q (q (w 0x81439181bb135e 0x1f0c11982390a76 0xa3c3f08a8101d2 0x34406a870903e6) (w 0x3e4006800b017a 0x36e044834a8187 0x17f441f888714ba 0x1c240f980c31316)) (q (w 0x1f0c19e80f901aa 0x343f08a8101d2 0x2f400580d1051e 0x92a061c51f001b) (w 0x35638780d1843a 0x1592074c4a707a9 0x2401840f9835a 0x4aa004c191031e)))) (q (q (q (w 0x7cc4d840ff844e 0x4861ae85348227 0xfe424a82e509e9 0x229c0858455071e) (w 0x159c2b285330a6a 0x1c52095c1eb03da 0x13bc094414988aa 0x57a094c5690832)) (q (w 0x3b40f18167845e 0xf2c094840d00d2 0x7342884129864a 0x6062a0873c82db) (w 0x20c8c49d0e15 0x1eea0d1c143079e 0x5320d6c52712b2 0x5ba0a6c15102c6))) (q (q (w 0x21720e6c47902ae 0xd0433181390776 0x18b4300864901ce 0xedc2e385c90bae) (w 0x7c6376807b12d6 0x1c2c09584950509 0xcf4052856d142e 0x14ca095c5270466)) (q (w 0x7ac35f85650292 0x25ac40986628293 0x2aec44486ed0e4a 0x26ca114c5270466) (w 0xc542c5800302f6 0x172432685ad1176 0x1804302801b0bda 0x1c2c33188fb0bfe))))))) (q (q (q (q (q (q (w 0x3644de87251042 0x1da43cc86af04c2 0x1cf411b8235024a 0x4ac3ee81490452) (w 0xe1c0f6809300de 0x7c429387e10466 0x494114873d046a 0x1abc09587dd0292)) (q (w 0x1bc04983870f32 0x149c3f0823303da 0x1bb4094838e8257 0x167c29a80e5092a) (w 0x1bc19e856d142e 0x2c2094c0a503da 0x5d42f485cd1522 0x1c940e0870b0042))) (q (q (w 0x1df437689bd0796 0x14cc1c2846301ca 0x2943e286bf0a6a 0x5840f68093067a) (w 0xe1c09487dd03d6 0x526293823306a2 0x1fb41d683d9072d 0x6340be81fd02f6)) (q (w 0x1dc03e81e3029e 0x17b42e480031176 0x17fc30087f111f6 0x26f439286630382) (w 0x1da43cc86af01b2 0x8cc0f680930a4e 0xe0928237046a 0xd04331813910b9)))) (q (q (q (w 0x175c316860101ce 0x25ac1db85c70b92 0x49400186ed00f6 0xba409487dd0292) (w 0x14f40c0898f046a 0x24c09585410a7e 0xd4411987e103da 0x149c3cc86af035a)) (q (w 0x20ec39e40038a46 0xc10782331306 0x260c0c0407d8a4e 0x2b24001852700fa) (w 0xe1c389290a4e 0x1f60e2847f1089 0xac2073c25703d5 0x95c07f41298d02))) (q (q (w 0x2bc300866c81ff 0xe14231877d0042 0xc2b785350a66 0x125450b412b8376) (w 0x7bc12d816a8293 0x636049818183da 0x12bc53281630fd9 0xf7c0f18509029e)) (q (w 0x165c1ab807707b2 0x11bc09281bb0006 0x1f3c4a887bb031a 0x1e6435787d70a52) (w 0x176c2fe862f0ed2 0x843be83b30c06 0x18042f285c91396 0x98c302864d062a))))) (q (q (q (q (w 0x63600181bb024a 0xf64307897d0b11 0x29c1ac8357053a 0x5ec0bc87f4814f) (w 0x1e6405380ad03fe 0x78c0a784430ed2 0x63449b87bb1302 0x1df40a487dd062a)) (q (w 0xecc4e580210036 0x17b42e485e50c9a 0x180430285d30c5e 0x49413185fd0bfe) (w 0x297c0dd812b0f8a 0x3fc4de873d0e4a 0xc4d685270dda 0x4ae2458a16814f))) (q (q (w 0x29a0bcc3f70acd 0x204c4e340a7901a 0x13cc2b2418d84c6 0x6320d6c04f09a6) (w 0x149c072418d838a 0x15bc0f8c533014e 0xc0c641fd935a 0x5241c7418d822e)) (q (w 0x1c040c687c083ff 0x7140c5418d8ee6 0x15b40f8418b8126 0x14a437d41f1935a) (w 0x6341b989510a6a 0x7c40fe8387014e 0x180413341f1935a 0x60404988bb0b92)))) (q (q (q (w 0x1ec08b800303e2 0x39429941f1814e 0x297c0a9877c8453 0x24dc0c685270fba) (w 0x7c409580a703fa 0x7fc29a4153935a 0x26b419e80a50ada 0x22120a9c1fd02a6)) (q (w 0x1f740d18a5f0316 0x36419e8261014a 0x29c0fe81530a4e 0x1522001c80d0006) (w 0x5943fa40a79012 0x24a20a9c99902ea 0x20ea001c3870006 0x260c29d854104ae))) (q (q (w 0x24020c5c003041e 0x83c46f418d80d6 0x2b1c46841a38006 0x1bbc001821b0e4e) (w 0x68e0c583870346 0x68c39f82150fc9 0xe1c3818b0006 0x167a0c5c56f11d1)) (q (w 0x145c3c641a38ada 0x1e8c1b687b083e3 0x12e4053866283fb 0x7fe17d84d0814f) (w 0x8e618b892b13c9 0x29220bfc78302fd 0x1e0c21f423b8966 0xa1625987a48497)))))) (q (q (q (q (q (w 0x2afa145c3bd1189 0x15b4222428d898e 0x150407c85fa853b 0x3ce07980fc81f3) (w 0x3f62b5856f07f1 0x2fe09e80bf0115 0x281a09ec8570e29 0x5ac09e80490362)) (q (w 0x2a8c039413d90ae 0xaae0fb8ac082d7 0xaac37a81f90d71 0xd3431187888557) (w 0x238215cc091066a 0x59e04881e302ce 0xf140b3878f05cd 0x1ca2164c335079a))) (q (q (w 0x3543ab8711042e 0x15e0dd805681ab 0xd343c7879f0a39 0xb240b38433066a) (w 0xb244d0809103c6 0x6fc0e641678122 0x1ebc00186d0839b 0x86c13642c9801a)) (q (w 0x135c22442e3823e 0x8e6092823885d3 0xbbe25c82210a91 0x1d3c17ec2cb1009) (w 0x1d5c29385250e92 0xc56292874e861b 0x78a190c3351515 0xc960ae84cb124a)))) (q (q (q (w 0x1a0c193c39d0a39 0xd0626182f90862 0xae414c85a90db1 0x10e443f85170ea2) (w 0xae61ee834d0682 0xac21a0c54308b5 0xd5e14c8475120a 0x7b434e80931455)) (q (w 0x116426a89fd139a 0x8c406583570ea2 0xa0c219851d0682 0xf7437a82b90042) (w 0x1d2c0f181e10642 0x2a1c41280890e86 0xc3435c8a47064a 0x123c51b8a331462))) (q (q (w 0x149c51b40cb8ea6 0x1d2406583148573 0x32e2998a370572 0x1d5a15cc4751479) (w 0xc963a783218a4a 0x32e0658753091e 0x13fa1a0c4eb1215 0x113a1abc4db0be2)) (q (w 0x10a21acc4dd02ca 0xbc625e819305e2 0xcde14f8383066d 0x1f4c19b881f143d) (w 0x28d43bc8a0f0fbe 0x2ea19bc2611462 0x1ba4408810f011e 0x1874326891f142a))))) (q (q (q (q (w 0x287c1ee88870d3a 0x28c450787df0706 0xcdc18387dd04c2 0x28c4474410f900a) (w 0x223a19bc2610f82 0x15243e584ad0926 0xef434b88070a4a 0x8b43ee86e9110e)) (q (w 0xcdc50787df041e 0x43c04781e1011e 0x27401143378f6e 0x43c1c183370d0e) (w 0x15ec40240238f52 0x122c2758892821f 0x22843d243378af6 0x8c087835b915e))) (q (q (w 0x43e1de82ee8047 0x1fb219cc3391085 0x1d521aec15102aa 0x5c15a437d8196) (w 0xc04487a6856b 0xe3e0f1875b0d92 0x1c7c292815d0f91 0x1b9c1de80a7071e)) (q (w 0x14ac00687d902ce 0x14943e4438f83e6 0x1f4c2b6859f072b 0x1f643f586c9071e) (w 0x1f5c107852b001a 0x22841ca438f8e0a 0xe521cbc7510fa6 0x29243bb84df0926)))) (q (q (q (w 0x1fea1cac3970972 0x1b24402808f0596 0x8ac373871f072a 0x83c1c78751045a) (w 0x343a8438f8fae 0x26dc3d343958fb2 0x62c1ca438f871e 0x1efc4db87a713ce)) (q (w 0x62e49e852b071e 0x62c3ea851f0fad 0xe3e04489d68317 0x125a1cac0c50401) (w 0xe5e29a85330716 0x197a1d6c37f1419 0x124444643b18972 0xcc41b783488767))) (q (q (w 0x9e40e88248877f 0xdd448c41d184fa 0xa2e08f828a8493 0x13f21bac7971189) (w 0x48c20443c18966 0x57421088968797 0xf96261850a87c7 0x62a1f3c8570315)) (q (w 0x12140c543eb8916 0xa7e221829e87ef 0x62a152c4430549 0x110c212441b883e) (w 0x107e229818a883b 0x62a212c4510315 0x11740c5443388b2 0x1126230818a888b)))))))) (q (q (q (q (q (q (q (w 0x62a225c44309e9 0x12340c544518912 0x115e243818a88a7 0x62a22cc443092d) (w 0x13c40c5445b89ce 0x115622a818a88bb 0x62a22fc4ed0315 0x5a40c542a18542)) (q (w 0x118644c818a82d3 0x1fba242c44311a5 0x24e40c544878886 0x122e4a9818a8913) (w 0x62a246c5bb0315 0x24240c5449792d2 0x126e509818a8933 0x62a253c9370315))) (q (q (w 0x24d40c544bd929a 0x132622189ee8987 0x1192269c80f0315 0x110c0d444658886) (w 0xc2e185818a8353 0x62a183c3070315 0x22fc0c544d790fe 0x4c6098818a89c7)) (q (w 0x62a273c44313e1 0x108c0c544eb90f6 0x4ae095818a8847 0x6020d6c1ad0315) (w 0xcdc0c541818886 0x13b6438818a866f 0x62a278c6790315 0x110c2f0418b8682)))) (q (q (q (w 0xe5e22183968683 0x110e2bd852f0979 0x100a279c37f0695 0x177a07ac3e101ea) (w 0xa143d440118022 0x106c22b843c850b 0xddc1b28534887b 0x1f6c01186ca86cb)) (q (w 0x13d604482f88047 0x18c027450b866a 0x18e13c81a50206 0x24c05888ad0b89) (w 0x24c4253410383da 0x13ec13d427986e6 0x8dc088826686e7 0x138e271804e8223))) (q (q (w 0x13a287c2a30889 0x23aa0bcc25502f2 0x106c28e45118436 0x150e55383e68a63) (w 0x1516198828f01b5 0x14d42ac879b01b5 0x151414f88b907ea 0x87c13640db8662)) (q (w 0x2bc371895f0c02 0x1843b9802102ce 0x1f0423780db054a 0x7cc14e8a7d0f8a) (w 0x28343a680a50e02 0x15141cc40db8936 0x12e41ab429d8936 0x123c38087c1037e))))) (q (q (q (q (w 0x1c6c3e387c508c6 0x1dcc14c85371356 0x1f1c006874d0936 0x36c14e87b10a56) (w 0x126c14e82a500c2 0xd5c3e340db814a 0x4f40f5429d8f82 0x6fc14e82510ae2)) (q (w 0x26ac3e0871b0972 0x4f638087c51142 0xa760f980af0e71 0x71453e88330b3d) (w 0x87c0818233053a 0x1f1c0b386e312be 0x4f43a6800d03e6 0x1f14380802108ea))) (q (q (w 0x1dcc14c836d0a56 0xcf406d81fd06fe 0x110c006874c827b 0x14ac2ab84a50f8e) (w 0x106c21983e7105e 0xdfc151813d08ae 0x1ef206dc0db06da 0x295c3e280db0a4a)) (q (w 0x9cc2ae808a81b7 0x29e4219809903da 0x126c1f384570836 0x1b1455380db0d8a) (w 0x2a9c362408b81b6 0xe0c54c413d81b6 0x7743e285270f46 0x1b1409e84ed0116)))) (q (q (q (w 0x36c362875b01b6 0x22e06d86c510d2 0x3e1bb800f06c9 0x1f14045851f0f85) (w 0x36e49f81ea8117 0x74c461824d127d 0x7f629f851c827b 0x5e21b2c22b109d)) (q (w 0x94413d41798a7e 0x29e424d43998ae2 0x12b424543f58262 0xc441dc84088a8b) (w 0x12f424f84d68a8f 0x22443d444bd8866 0x11d448282b28a9b 0xc0c18082ff0042))) (q (q (w 0x1e7400687448aa3 0x1e542b7857d0aa7 0x1e742b887448aab 0x11540f54559824a) (w 0xe161c2808a8b03 0x1e44141850509ad 0xc0417f866b055e 0x156441c42af8042)) (q (w 0x186441f86490a9e 0x22c18183050c2a 0x1112282c52b0aaa 0xde404542a18542) (w 0x15562b7808a86f3 0x22a1bdc37b0115 0x15dc045437186e2 0x15be2be808a8ab3)))))) (q (q (q (q (q (w 0x22a1c4c3890115 0x103c04545778af2 0x15e62bf808a881f 0x22a09bc1370115) (w 0x15cc04543c98792 0xf1e1e3808a8ae7 0x22a1f8c3f10115 0xfbc04543ed87da)) (q (w 0xfce1f9808a87df 0x22a205c40b0115 0x105c045432b8656 0x105620a808a882f) (w 0x22a209c4130115 0x1034045436986d2 0x1046208808a881b 0x22a1e1c3c30115))) (q (q (w 0x4fc045412f825e 0x22e20c808a827f 0xfe21e7c3fd079d 0xff41fd43f987fa) (w 0x50e1fe814287f7 0xcba196c3fd0659 0xff42c2432f87fa 0xe461fe83908833)) (q (w 0x5021e8c3fd07a1 0xff42c1414187fa 0x2fe02280be87fb 0x44a2bec10511f9) (w 0x95c07c4113843a 0xd66237835881f3 0x29a088c2130221 0xb740bf40a7843a)))) (q (q (q (w 0x110e2b8844282ff 0x13c1b3845f0a25 0xd9c27d82768a27 0xae015812f027e) (w 0x4d22bfc37b0a69 0xdc429a45838c5e 0x16261e385ce8b0b 0xc0417f84b31499)) (q (w 0x22322c5c799060a 0x3722c6c4510836 0x8437c40dd86f2 0x147c3ca45918566) (w 0x1e622cac7990afe 0x14943c545978a3e 0x16a60fc88b08b37 0x1e542b785550aa5))) (q (q (w 0x154e3cc85950a3e 0x1e522cac1f91135 0x13ca2d5c597094e 0x165c3ca828f0112) (w 0x291c3c845b78662 0x16dc3c584690b16 0x165c3ca86f90b56 0x118c2c587908b57)) (q (w 0x1e541bf8537148e 0x114c29b458b8b2e 0x1e541bf858b0b6f 0xa94030458b8b2e) (w 0x16ac2c586a90936 0xfc01e803b014a 0xdfc16a82d3059e 0x166a2c5c5970f2a))))) (q (q (q (q (w 0x1e642c586bd05fa 0x1a1a2c5c5970f2a 0xc0417f82b30a0a 0x162c3b585970f2a) (w 0x166c23185368b37 0xdb42c5876b0042 0x1af437c85970f2a 0xa0c4f587628b37)) (q (w 0xefc1a584630756 0xbfc2cd808f0d26 0x162c3b585530602 0x165c3ca836d0662) (w 0x241c31e8a0a877f 0xe0c047869308c6 0x1e54181830105fe 0x1dac1df87850b2e))) (q (q (w 0xf02181c5530b16 0x18643c8878b0cd2 0x154415983eb08ae 0xbfc23186f90042) (w 0x1e543cc83050602 0x1dac1df87850b2e 0xc1618186bd0b16 0x14cc28282ff0b21)) (q (w 0x1e5418186bd060a 0xc042c5876b0b2e 0x106c157843285ff 0x1be42a8847d0d52) (w 0xc14299850505fe 0x1e1415183030d7a 0xfc01e803b077e 0x154c16a82d3059e)))) (q (q (q (w 0x162c3b585970f2a 0xec29387808077 0xc388403b8f32 0xe9c28e403d8d6a) (w 0xe84170403f874a 0xb3e1ee8978855f 0x19fa169c48503c5 0xec2c942d592c6)) (q (w 0xbfe01d862485c3 0x16b2020c03b0081 0xec2d843018076 0xb6601d82d88607) (w 0xa6a182c03b0b45 0xec15b429b8076 0xe8601d8948856f 0x1fb201bc03b006d))) (q (q (w 0xec0a943a58076 0xd7601d835c82a7 0x14d201dc03b12cd 0x163c17043bf8712) (w 0x1eac41383be8783 0x45c4a040bd817a 0xbfe30682fe87d7 0x255a1f2c45b07c9)) (q (w 0x14943f2450585fa 0x154e29487ae8aa3 0x162e19983c30fcd 0x15e409f812f0a25) (w 0xe141b882a28a27 0x6ae0d5804e8b23 0xdca2c9c1a711f9 0x2ba1b9c32b082e))))))) (q (q (q (q (q (q (w 0x246a057c53308c6 0x8942a08209031a 0x147c3d5418d84ae 0x4bc09f804e882f) (w 0x63406187ae8b2f 0x15f40e5418d8f5a 0x91c11281d104ee 0x1bf20c6c18d0e92)) (q (w 0x1dbc43186c113e6 0x12c37e41d18516 0x1b7c0e880bd0d82 0x1cbc10a89bd0a6a) (w 0x112a0e8c7ab031a 0x14fc2b3856304b6 0x1d2400582af0f5e 0x219424984570856))) (q (q (w 0x2624265815d0a66 0x2a0c29584cf098e 0x14cc3d5400b882e 0x2e00587ac84b7) (w 0x66402d81050355 0x19340e84105833a 0x666348868f0fe2 0x60408b802106a9)) (q (w 0x115c05e876f0d82 0x152454183bd0926 0x1bf40e287ad0332 0x26f436f82130a66) (w 0x6343978ab10f56 0x1ea42478a828333 0x1eac3d685330332 0x72c13b41999562)))) (q (q (q (w 0x8ac310825104ba 0x2ac43d581990e92 0x4140ae891a8333 0x8ac005827704fa) (w 0x6643d7800d0e92 0x164c31b41059562 0x1d2411581050396 0x2ac40cc87af001a)) (q (w 0x66c255880a820b 0x24fc20f805b0a3a 0x7bc1e981a7049a 0x18dc036806903da) (w 0x784005818d0a66 0x2e55887ab0456 0x2a0a02dc3171369 0xc5c3d4806d8b3e))) (q (q (w 0x26f43b786df136a 0x7cc36080bd10c6 0x1d2429a87ad0dfa 0x2ac43d581050016) (w 0x72c12a82768017 0xa12082c12f027e 0x4be00587ad1096 0x4fe08b80210539)) (q (w 0x2f408f885f0515 0x1eb4295813f0d82 0x7cc18440bd838a 0x7b404980b50d82) (w 0x124c3b780bd0466 0x11bc299853503c6 0x8bc36f86fd038a 0x26ac3a48215025e))))) (q (q (q (q (w 0x1eb4142815d0916 0x12b40c6872f0f52 0x1b43d6400b8016 0x8dc4ee400b8016) (w 0x1eb4005841680db 0x2d60be83048017 0x14d205ec2110391 0x2144493412f870a)) (q (w 0xa5c224413f89b6 0x240c233418d82c2 0x147c12d419982de 0x67620b87ac8337) (w 0x320d3c33b03f9 0x27c0f441ab9562 0xd9c49f84fb0393 0x7220e5c1cf03aa))) (q (q (w 0x1fdc15c41c9849e 0x1eb42478416839f 0x7440cd87ac83a3 0x150c48d419b9236) (w 0x60408b874683a3 0x1bf436081f30dbe 0xa641c980b48303 0x26a43f986730626)) (q (w 0xec43d08549031e 0x198c3d683710972 0x3fc46f872f041e 0x5dc2f485cd0302) (w 0x17bc31c82d3029e 0x258c300868b0cd2 0x1b040f98021015e 0x1d7c00687af03a2)))) (q (q (q (w 0x14d422b84630d4a 0x66c3d486fd037e 0x124c3b7800b0e2e 0x2d63d5891b0a66) (w 0x6c41cc840d0ad1 0x24fc0c0c251034a 0xd5c3d7825103d6 0x29242c287a10532)) (q (w 0x270410787ad0972 0x115c23185350d82 0x66c3d486fd037e 0x124c3b7800b0e2e) (w 0x246c4bd86df0a66 0x115c05a8749154e 0x2ac43d5891b0a66 0x27405f83d28017))) (q (q (w 0x15e41b940b58492 0xf241bd8086817f 0x16f42dc807e810f 0x15ec278407f812e) (w 0x37c1a9807e8337 0x564335840701e6 0x20f41368a250162 0x16842f586190c9a)) (q (w 0x19c4334866f0fe2 0x840e2831708ee 0x9e4342407f83e6 0x746289808a81bf) (w 0x6120f4c5270f9d 0x6162b5890f0a7a 0x8461c485550a69 0xf4a10ac32b00cd)))))) (q (q (q (q (q (w 0xa9c00542498086 0x2a5c0518439070e 0x41c03a851b0866 0xb0c1c081ed154e) (w 0x2ec01382bf0576 0x10c04082490172 0x13b203aca210136 0x20408440a3927e)) (q (w 0x26c0f680490146 0x1d400687e3149e 0xe0c02e40759442 0x14143e88553011e) (w 0x1f60fa807c80bb 0xea204dc2a30891 0x104413d40a3807e 0x165c13d40b9881e))) (q (q (w 0xdac15240bb8af2 0x14fc1fc4107859a 0x42612888750ad2 0x1c42124ca451109) (w 0x15b42bd8727001a 0x6bc0868792849b 0xd8445b88a3016a 0xdbc0718331053e)) (q (w 0xe14275409d813a 0x38e1ee8496816b 0x15ec2b8825f0e4d 0x9361268722835f) (w 0x1c7212ac5250e49 0x1c8c35a825505fa 0x976293872484b7 0x1c5a12dc25b0e2e)))) (q (q (q (w 0x15fc38b425f8a4e 0x155412d80a5007a 0x1c8c388800d0e4e 0x9f64d289be84f3) (w 0x97e391837b04bd 0x9e4142c56f0a69 0x97e392825f0e46 0xc38b80f70e25)) (q (w 0x245213cc25b0e46 0xc39284b300fe 0x12040e2825f024a 0x19a203fc25b0de2) (w 0x1bc40f98723015e 0x76c21f40af84b6 0x14fc2a0878301aa 0x8e425685170a7a))) (q (q (w 0x7cc0928261122a 0x2bc2408021038a 0x9e4010807f0e3a 0x1c9c38b86f1038a) (w 0x97c12d800d0006 0x2be22b84d680ff 0x46436a89a511c1 0x1c5c12f825b118a)) (q (w 0x9f206ac07f0e22 0x1c9412f80d5077a 0x38203fc07f0e22 0x1c6430c855f07ce) (w 0x1c5c03f86870c92 0x8412f83170e4a 0x1bc412e872304b6 0x97407b871680ff))))) (q (q (q (q (w 0x1fe03f87130e46 0x1c84392859f01c1 0x38203fc72300fe 0x1c8c39284df0926) (w 0xa7c2cc897881ab 0x934390825f035e 0x1fc39185710e4e 0xa0c24089e281c3)) (q (w 0x38422b84d70de2 0x1924256883f0c32 0x2314524871d0c8a 0x35438983170476) (w 0x96c36a83bd0232 0x934390872504be 0x1c8c12e871700fe 0x35612e87170cb6))) (q (q (w 0x3860b383bd0da9 0x1c8c46280fb0e25 0x29401e8717024a 0x1bc44f986050c9a) (w 0x354388825f04b6 0x1c7403f824d0e42 0xff438b80e104aa 0x96c05280d5007a)) (q (w 0x1fc126872504be 0x14ea06acacf00ff 0x1b5410c80691106 0x1fc10781e10e4a) (w 0x29406a8717007a 0x1c5c01e897b04b6 0xf612d80a501aa 0x2aba03fc37f0b6d)))) (q (q (q (w 0x147c39240d586fe 0x3de0a788f281c3 0x9da01ec0e10079 0x7e44a1406380c6) (w 0x4341fc40e18906 0x162a086c5630aca 0xda41a441af86f2 0xef447642198662)) (q (w 0x93618d85028473 0x17a12ac6590d29 0x194197405f86fe 0x1f742b687e480cb) (w 0xc0212dca37001a 0x205a093c115024e 0xbfc144425d86d2 0x73c339425f84fe))) (q (q (w 0x10ca0b2c1b902ca 0xfe20dcc41b08ae 0x42c4c841cf8216 0x9e620d84bc84ef) (w 0x110c21984a50c45 0x9f61a1852f0836 0x17040b186111339 0x18da13fc0970022)) (q (w 0x15bc11585350822 0xa2e1b2897b079e 0x7cc39b81c504b5 0x24c292870b0efa) (w 0xdd214ec52b024a 0x29cc0f982a7838a 0xa7415dc7030eea 0x49428e841d00fe))))))))) (q (q (q (q (q (q (q (q (w 0xc9419a852b001a 0xafe18686b8853b 0xe0c161c9730d9d 0x147420e807f0dae) (w 0xe741cf886b053a 0x213c10783ab05ca 0x8ec369429d866a 0x19443f889f30e16)) (q (w 0x96a166c125118a 0x96e29582cd0a4a 0xaec12d85250ef9 0x96e295800d024a) (w 0x1d5c3a7823b0e85 0xb0c12d86d90196 0xbdc1a584f30706 0x77419a829d07a2))) (q (q (w 0xeac427820f045e 0x21340ae814f0516 0xaee29287d0853b 0xb36295800d02ba) (w 0xa9e0f98125054d 0xb4e25c88550761 0xf217fc0030d8d 0x574268429d853a)) (q (w 0x1b6c24086e88603 0x1ea4240876e8613 0x22c1f783668627 0x22e2bc85130a2a) (w 0xc6e3e8800d0e9d 0xb9a192c35b0f51 0xf8414d432f878e 0x136c18b831d07ba)))) (q (q (q (w 0x20fc2a7831d88de 0xf219dc4db1002 0xf8c01e43438996 0xd5620d882e86a7) (w 0xf21adc0c30d9d 0x12d432f415d82ba 0xdbe0df89ba86c3 0x39c48581b1127d)) (q (w 0xdce24287fa86e3 0x2aba1bac35b0d71 0x6cc2254381811e 0xe4e29187a88367) (w 0x261a1ccc1690b2d 0x88c03143cf8036 0x91e1238a591106 0xf4e3ee85270f51))) (q (q (w 0xf2115c22b0079 0x65401e422f845e 0x65e0cb803c832b 0x8c2112c2250079) (w 0x133c01e4231830e 0x60e0c3818287c3 0x13420afc18702bd 0x61c01c43e3830e)) (q (w 0xfbe0c389768073 0xf2207c9ab0079 0x188401e4411925a 0x107e31b803c882f) (w 0xf21eac18707a9 0x61c344442b919a 0x3a60c380e88873 0xf2102c2050079))))) (q (q (q (q (w 0x61c07c428d851a 0x7fe0c381fe81f3 0xf2225c4d30079 0x61c2a6436586ca) (w 0x5b60b6803c88cf 0xf2082c1050079 0xb3401e428b8516 0x61e0c38372807b)) (q (w 0x1d22166c15f0eb5 0x15bc19043738592 0x11dc006855088ef 0x15bc0f1815d0636) (w 0x2241b944778a56 0x1d5c293852b0ade 0x122e23b856f061a 0x3419e805d0591))) (q (q (w 0x34473852b0916 0x11de29584770916 0x15fc29a83890591 0xe643fe448b8a56) (w 0x8ac23b841f090a 0x2a1ccc22b03c2 0x14d41bd841f8a4e 0xe6423b848b0eae)) (q (w 0x1b3c07289808733 0x8ac082841688ef 0x1d3a082c3990aaa 0xc2d242ff85fe) (w 0x15541df85550016 0x29b400543bf8732 0x4141df83990aaa 0x4161cc85550afe)))) (q (q (q (w 0x206a1ccc37f14e1 0x115c146878303e2 0x7c60ae841b087a 0xefe29785570865) (w 0x16020f3c1e70891 0xefc29981e70ac2 0x14fc1fc80d710b2 0xdb415181670a3a)) (q (w 0xfe20f3c87d00fe 0x19c2b1832d05ba 0x4ac29981ad084a 0x19c271412b8a2e) (w 0xa5416e82f307f2 0x145c095829d069a 0x50c014887d03ce 0x65c36b836d0706))) (q (q (w 0xcd411281dd032a 0x1fc0f8884d109e 0x4ae130810502ce 0x78c0ae8a530839) (w 0x146c1a4834d06fe 0x4ac082829d0112 0xb941e882bc835b 0x14cc0ae841d05be)) (q (w 0x414427822f03c6 0x2240d6851b0256 0x77629f881a835b 0xb9c198849f0219) (w 0x41428586570a3a 0x1cb2086c1ad03ba 0xd32033c16d00ce 0xb9c03382f505e6)))))) (q (q (q (q (q (w 0xdfc22c802910fa 0x14cc29a8195032e 0x4340ee812b03c6 0x50c0d6851d0a7a) (w 0x984402884f045e 0xbdc1a54067820a 0x50e491836d07a2 0x40a0b6c15d0495)) (q (w 0x1b840108299024a 0x19a081c6db0d62 0x147429e816d0112 0xcd408681ad03ba) (w 0x4362a0882e80cf 0x14dc1a3878308b1 0x96c161416d80be 0x7140cc4195820a))) (q (q (w 0x1f3c3ee81d70efa 0x1b3a081c103077a 0x149455441979476 0x40a0ccc105077a) (w 0x65c0cc870b03e6 0x11940f1814f032a 0xcf40828783068a 0x40e0f581611306)) (q (w 0x5b408184850699 0x147429e855b00be 0x19c14e856d0256 0x774086853b020a) (w 0x5b202fc335035a 0xcc41b6851d0a7a 0x6b40ee812b00be 0x414033829d0ada)))) (q (q (q (w 0x17c11788e080bf 0x17c1c1808280bf 0x17e0828067053a 0x1f94044803d03c5) (w 0xf602f852b001a 0x8ac3ab80d50629 0x17e044803d109e 0x1d3c033c15d03c5)) (q (w 0x22402f87430476 0x1d5c06582bf0db2 0x213c107822b045e 0x29dc01ec105007a) (w 0x14a401e88ae80bf 0x40e17f87a48107 0xf4086c5270f49 0x20e04180670f9e))) (q (q (w 0x4ae065857b07a5 0x14ac0b6c00d00b9 0x65e0408082832b 0x5742a484850a89) (w 0x14942ff87a5100e 0x1b7c1de821f0096 0xc3d686fd1482 0x12e041803d020a)) (q (w 0x17c02585a50d81 0xf42b8856d07a6 0x9d4000404b832e 0x20c29380691106) (w 0x601e828b032e 0x43d6840f1505 0x29b41b94001807a 0x65c02582c90002))))) (q (q (q (q (w 0x107c000c03d0a56 0xc367404b807a 0x12c01e80010016 0x12e02f80830102) (w 0x294041852708ed 0x4299803d0016 0x1a6294800a80bf 0x20c20780810d8d)) (q (w 0x4034805f0096 0x3c413f4001807a 0x42413b8568807b 0x13bc06d404b84a2) (w 0x944151804b066e 0x484262404b8292 0x17c277893e80bf 0x17e4c9819b0ada))) (q (q (w 0x17c02581810175 0x15b450681ed1326 0x12e50b850704a2 0x17e35d80030edd) (w 0x1eb2034c47511c9 0x62a041c6cf0006 0x2a3a05dc56d06e2 0x13c400081670462)) (q (w 0x2ee05d804b0ada 0x12c06585270105 0xc05d86c109f2 0x2c27c804b0196) (w 0x2025c56d0176 0x12e02581a3059a 0x2a05dc1630781 0x41640280db922e)))) (q (q (q (w 0x4142bd81950195 0x2082c04b09f2 0x22840824109842e 0x4140b680ca820b) (w 0x416025852b09f2 0x17242f289c91161 0x6ec47d86010126 0x1c340f980210226)) (q (w 0x874092852b001a 0x1f941648a470efe 0x34368859f0aee 0x402581050a56) (w 0x8401980008243 0x18042f2870d03e6 0xb24523877f0da2 0x48418d800d020a))) (q (q (w 0xce025852b04c2 0x12c295800d0fc9 0x12c2bb848a8243 0x48408980008293) (w 0x3408286d10292 0x1c34019804b0a56 0xce025852b001a 0x61a090c15f03c5)) (q (w 0x32c0cd8001084e 0x1f3a0a4c4f90066 0x32c0a4857b0b3e 0x32a0a4c4f90066) (w 0x57e27c80331222 0xdec19285270291 0x13e401980cb02be 0xbc24a889e82bf))))))) (q (q (q (q (q (q (w 0x5b627c80330196 0x32c02588a10575 0x12e0a484f90066 0x1b9432d85270649) (w 0x5240af83dd0c56 0xcc06588a10096 0x2a0a025c16d09f2 0x228402587b30d0e)) (q (w 0x13e401980cb0af6 0xcc065819b0292 0x12e0a4852509f2 0xcc06588a112e5) (w 0x414025814909f2 0x12e044842a8067 0x9e2082c1210001 0x132429b414984fa))) (q (q (w 0x5b629386de82bf 0x60629286e50596 0xa7c29388b90dbd 0xf5c1ee86e112a2) (w 0x12e436981bf10a6 0x1b9401986e90002 0x3ec36d41878a4a 0x180c36f85db122a)) (q (w 0x15c436c81130006 0x60435881870dde 0x1b9400084b9037e 0x1ba4369846f0a4a) (w 0x3436c41818066 0x6042aa856f0dde 0x15fc0b641818a56 0x1a1c0b641878302)))) (q (q (q (w 0xc5c010855f0dc2 0x1b6c48a86690c32 0x1b940c085330926 0x12e40c3846f0a4a) (w 0x1ba43698001037e 0x149c54f41878066 0x60429a81870d62 0x164409841818a56)) (q (w 0xcc2aa838506f6 0xcc54381488263 0x5261f3849b08ae 0x4c401983fd02da) (w 0x1b940c0849b07ce 0x176c48a416d8a4a 0x13b434686db0612 0xc1da86b10a92))) (q (q (w 0x1ba425c86d3037e 0x87424d81310066 0xf9c0b685710db2 0x429286e50302) (w 0x2a1c1df851c830f 0x5b40c386df066a 0x106c22b849b07ce 0x1bb429286e50302)) (q (w 0xadc058416d91de 0x61e1b48a608303 0xa3c047833513c1 0x5b60b686ec8317) (w 0x15bc2c2419592f6 0x6662408914832f 0x66e25c82211491 0x124c29384df0f5d))))) (q (q (q (q (w 0x12e41108a490efe 0x42a887d10fca 0x68e3f180330fbe 0x15443e841ad832a) (w 0x63c0a5858683bb 0x5641788429039a 0x55c23c84b50c9e 0x194c2f6821b0006)) (q (w 0x176c30085e50bfe 0x6fc0f982e30c06 0x5664ed89148297 0x12043f284b90226) (w 0x1f7c0df80d50efe 0x244000870d0066 0xb240d1816d03ba 0x2943f181ad0eb2))) (q (q (w 0x1b742bf89568347 0x12040108ad0835b 0xcc3ef81bf0efe 0x410d870d03e6) (w 0x3ec0d6808702da 0x15443e881ad0592 0x21e3f180a50346 0x1f8c043805d0da1)) (q (w 0x16a408b816c80bb 0x1442043c0770122 0x2dc02e40fb822e 0x2de18b82d280bb) (w 0x6660df84b90331 0x29ba0d1c3c902d9 0x2340b641ad896e 0x7361d583bd069e)))) (q (q (q (w 0x14020eec9ed0a91 0x1a3440085db063a 0x79e23784db0d0a 0xad20f8c4b90001) (w 0x1dc433480c10c32 0xa3c445808d0266 0x7341ff816d0506 0xc7427e4217877a)) (q (w 0x1a1434688010bb6 0x1a9c0f8821703ba 0x85e24d846f09b6 0x28040e6828f0ee1) (w 0x201c2ed81f103ba 0x85c4bc86970d36 0x287c37f87b30936 0x1dd210bc52b001a))) (q (q (w 0xb3c305814900fe 0x1a14347883f0c9a 0x3aa0eec1dd00ba 0xb04013805900de) (w 0x4cc50a80c10d26 0xef40b64027811a 0x9e1d581cd004e 0x16601381f103b9)) (q (w 0x16bc2fb80c70485 0x3d418883050606 0x191434c88f70802 0x18d4317881d0b66) (w 0x139414c83dd0c62 0x4d423a88cf09c2 0x1c1c1ee852b001a 0x23601986ab0eca)))))) (q (q (q (q (q (w 0xcc046886f0ef1 0x1f2c4bd816d0936 0x29410b80590046 0xff4013805d0a56) (w 0x116418340238066 0x9e019882505fa 0x2094013809d08a5 0x23c08240238046)) (q (w 0x8e0118027884e 0x8b40f3810f02d9 0x1e9424d886910a6 0x12e437e81bf0a4a) (w 0x1a9401983fd0002 0x14ac0068023145e 0x2014005802380ba 0x201400540238046))) (q (q (w 0x3418680230ade 0x2a0a011c05d0a56 0xddc54a8a5507ea 0x14ac1c5876f0f52) (w 0xe2402e83830066 0x1663d680238046 0x2363be8a550f75 0x16401382fd0f9d)) (q (w 0xce43dd40238046 0xfd414f877d14aa 0xcc3ee8023067a 0x1d5c3e7828500ba) (w 0x149c295805d001a 0x21bc0f440278046 0x232013c023004e 0xf4c0f483f50a4e)))) (q (q (q (w 0x9c1c583770712 0x8c19e803300ba 0x9c2948022804f 0x9e442805c8047) (w 0x166011838b1419 0x17204ec2110045 0xdac53140c18186 0x22409040c38662)) (q (w 0x15fc52486b2818f 0x1c1c02e8a0f0ae2 0x15bc2bf40eb8066 0x8c3598a4901eb) (w 0x1bf410780eb0a96 0x12e4116816d14be 0x401987070e16 0x22f2075c95d0e12))) (q (q (w 0x1fc1a882a500c2 0x43c06f8702820b 0x1bfc0cb89510662 0x1641d6805d020a) (w 0x1c2c0b680eb0dee 0x452f86fd045a 0x257438480330e0e 0x7ec0b3823081bf)) (q (w 0x37c37a800d00ba 0x1bf44ae87090002 0x1ac0a140eb94be 0x25441a0813b041a) (w 0x8cc37b830b09aa 0x176c134891509fe 0x43c348868d0fe2 0x20942aa8463023e))))) (q (q (q (q (w 0x12e402b820f0d0e 0xbb400080330e0e 0x1bf4198851d044e 0x14ec2a0870914be) (w 0x1bd4006805d01d6 0x3f2035c95d01be 0x61407c82e50216 0x92403783d501d2)) (q (w 0x1504442825701ce 0x297c37e81670462 0x1bd4006805d0002 0x1ac4ae870901be) (w 0x1be427806b8e16 0x37e0378a5f0df9 0x5b2073c98d02d9 0xfbc3a940918122))) (q (q (w 0x17c3a140e98376 0x165c20a84e880bf 0x3e6041875681d7 0x2ac207ec3c71139) (w 0x5b2082c00d070e 0x87c0b64121878a 0x4d6241877c8267 0x22428e839d0699)) (q (w 0xa3c31d813b866a 0x11cc20d81350b1a 0x1740608105001a 0x3423f80c10fba) (w 0x2a8c00640c180ba 0x7b2060c0c100ba 0x416434809904e6 0x1f7209ac65b02d9)))) (q (q (q (w 0x106c09d41438c76 0x22340a1828f02cf 0x1941f241858836 0x6143be406588b6) (w 0x11fc5518a930a3e 0x616231848308e6 0x2a623a80a90ef1 0xcc3bd847d0f99)) (q (w 0x10dc09d419794f6 0xcc436841b109a 0x6140cb803309ce 0xfc050886a839b) (w 0x416082839083bb 0x77408283270b9d 0x74a082c3350836 0x108c15181e104e6))) (q (q (w 0x41404484d70f06 0x73406084f906fa 0x65c01984e708c6 0x2841c84105830a) (w 0xe7443583490132 0xcd420d851d007e 0x6140cb84e70112 0x1943c141dd8066)) (q (w 0x135c148810503ba 0x118c01984e7039a 0x61a032c185032e 0x10cc1b382a307e6) (w 0x106c3c1845b0a1a 0x21aa082c57909ae 0x117c02780d3013e 0x22c151832b0866)))))))) (q (q (q (q (q (q (w 0x19408283c30432 0x30427c837d0112 0xcc27381cd0836 0x13e0c2819708c6) (w 0x1963bd84810fb5 0x30424081490e85 0x65c02780a900ca 0x5241be408b830a)) (q (w 0x1940cb80c10116 0x13e02780a9030a 0x22e027846309bd 0x1f6c23c83550f99) (w 0x299a04fc08b030a 0xb7418040d389ea 0x27c28c84a301a6 0x11e43e684610b1a))) (q (q (w 0x22c0c2804f0fb6 0x16340b3886c813f 0x13c04f8a89051e 0x27e0c2808b0fc2) (w 0x27fc069c96d1439 0x5b2082c3dd0232 0xd341d581050eba 0x30c3dc80dd066a)) (q (w 0x62c36687e10112 0xb1a082c28f112a 0x4143ed4107820e 0x27c234846f0f9a) (w 0x174231804f0116 0xca4439404f830a 0xae2bc802a8117 0x27e0c2804f1101)))) (q (q (q (w 0x27c082c03307a5 0x4120a4c04f08de 0x15bc05a4167809e 0x100c0718644816b) (w 0x25ec0b683b70232 0x254429387bb07ba 0x52405a841b08c6 0x61601185a500ba)) (q (w 0x5b4087844713fd 0xf743d6800112f6 0x129c0c287a10d82 0x13c02e8167016a) (w 0x29da05ac1490046 0x27c05a80c1009e 0x1df42408a36816b 0xcc18985330a4e))) (q (q (w 0x30423180b5013e 0x4343e740b5809e 0x13c08284790183 0x1f32027c09f016a) (w 0x2043f0852500ce 0x2061f8805c80cf 0xb9c0bf851b01f9 0xde41478491112a)) (q (w 0xb5c260409f835e 0x15cc02e40b585a2 0x416010818081fb 0x1dba0a4c25700b9) (w 0x44c0cc86c110de 0x1ea448d85ff0cce 0x2ca0b3c6fd0066 0x5f41d28019000e))))) (q (q (q (q (w 0x53c0c9818f02f6 0x172407f853b1496 0x4940f989f30c02 0x1d7c352886f0d82) (w 0x119c0d5805d1236 0x6b42f686fd04c2 0x12e410e8549075e 0x59c403810f02da)) (q (w 0x22003c0330f52 0x49c18285a702fa 0x9b408a8a110ce6 0x6e44fe81ec8013) (w 0x1d41518aa70132 0x1b040058a3f001e 0x66433887f10226 0x43c0b680070ede))) (q (q (w 0x98437e8167100e 0x1ea448d81ab00ba 0x1e00087ad0066 0x14ac00388270015) (w 0x5b2003c19d0356 0x12bc004400f844e 0xb8c09c806d060a 0x260e08265046a)) (q (w 0x112c208828f09cd 0xb7c0bf406d88c6 0xcf4431838080eb 0xbe43c783e281ff) (w 0x16340ae83350112 0x1f6c032846f08c2 0x1440124065809e 0xc3c1ec82c70076)))) (q (q (q (w 0x102420184b1097e 0x1814403864d0a92 0x494089821d0bfe 0x299c1918106822b) (w 0x10c40458179004a 0x94c14784210836 0x1d540f185750a2e 0xd341d587e1022a)) (q (w 0x27c14787b9054a 0x22426684e70186 0x118c3b3851b0836 0x1b427c86cd009e) (w 0x69c436402580ca 0x14f449d406d8766 0xcc40fe807514ce 0x139c045c4990546))) (q (q (w 0x118c032802500da 0x106c0454025809e 0x3fc027846309ce 0x7b2012c065004a) (w 0x1d92027c1eb00c6 0x1b2a031c7670066 0x172032c6cd0066 0xbac01b406d87da)) (q (w 0x22e11b8394806f 0x3fe3bd80330ef1 0x13fc18b84b90ef9 0x37404d41158a02) (w 0x4cc2a4409b8836 0x1d22093c3ab0792 0x283c0114133800e 0x4e619281328047)))))) (q (q (q (q (q (w 0x19a0b3c1f512b9 0xcc43640678002 0x5ee23c836e82f3 0x22a0bec47906c1) (w 0x15e40e8408b8426 0x60610d843882ff 0x5920c2c033072d 0x4c14d416583e6)) (q (w 0x61e2a0805c8027 0x1720c7c53d00b9 0x15c402e41978a7e 0x69e2ab805c833b) (w 0x1720d5c57500b9 0x94402e41b98aba 0x74612c805c839b 0x1720eec45d00b9))) (q (q (w 0x156402e41e78aaa 0x7c62b4805c83d3 0x1720fac56500b9 0x158c02e41fb8ace) (w 0x1762b5805c83fb 0xfea106c54b09ed 0x3340b642118a96 0x33e067816c819b)) (q (w 0x5b210bc3cd02d9 0x8b40b64085810a 0x4de09b816c844b 0x5b2113c22f02d9) (w 0x36406b40ed81da 0xe606c803881af 0x5020b6c0d907a1 0x364118414181b2)))) (q (q (q (w 0x7f40d981fa81b3 0xd3c20988b28367 0x4cc147837f0112 0x224061422d94da) (w 0xdfc11682c5054a 0x124c5368133051e 0xdfc147838e845b 0x5b2117ca6d0266)) (q (w 0xd3c1a5839b05f6 0x8b41178ab90112 0x29b4099837f051e 0xd8c0858210845b) (w 0x84633586f48217 0xe0c35c88ad0c2a 0x1d0c14c80cb06f6 0x4cc1b6874b06fe))) (q (q (w 0x84435c422f94da 0xa64065837b0706 0xdb43a5837f0e86 0x1402118ca6d0266) (w 0x2004334844f033e 0x8c426e86150c32 0x32c236837b062e 0x1d2c1bf87430532)) (q (w 0x67e536813306da 0x1760c3814900b9 0x6b4200894f07ae 0x192430b88070772) (w 0x253c10042318c32 0x9141eb805d0e52 0x17542fc87330192 0xc1416c801d0246))))) (q (q (q (q (w 0x29543a086a10462 0x24342e9819f012a 0x185440082e90c5e 0x11b41b6874b0532) (w 0x1d5c30c86490472 0x1d0c18b83830d72 0x29b4099837b06fe 0x185440089cf0196)) (q (w 0x1d0c14c80cb08da 0x4cc1b6874b06fe 0x1ae4117821114da 0xa64065837b0706) (w 0xdb43a5837f0e86 0x185200eca6d0266 0x127c0ff405d94b6 0xf8401980af069a))) (q (q (w 0x65c3c18683015e 0xcd428e84a5041a 0x10cc22281b10066 0xdb41bf82a30836) (w 0x7422b8a6d0266 0xc5453681330112 0x126c3a7401d8eae 0x242057c01d0642)) (q (w 0x29b409980d5045a 0xf5c40b874a8193 0x1b741ab88530532 0x4cc1108a490a6a) (w 0x12e415f801d14da 0x401980e90eae 0xa7c3a180cb08de 0x76429a40cb815e)))) (q (q (q (w 0x4cc06580910a6e 0x2bc064801d14da 0x7637a8757062a 0xac2057c14903e9) (w 0x6f408e40c98532 0x2a94418401f803e 0x65c0c782e68197 0x48e0e681fa823b)) (q (w 0x26b207ec0fd03f9 0x147c0bc419f8066 0x7645518a8883b3 0x50c55041d98066) (w 0xcc27c81d90fc2 0x15e40cf800b0786 0x27c019816a8287 0x206040825c813f))) (q (q (w 0x1f82003c003000d 0x334076416b8a42 0x67e00781e481db 0x76604881a31029) (w 0x7ee01080ef01c1 0x34047808706b5 0x7f623f870a810f 0x7fe0e681e904f5)) (w 0x21ac01fc03f01ad 0x894551841b0132 0x1234021808f03c2 0x100c0230fc2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2039852),(1,5704785945),(3,14227611673),(4,239479832676119236778910152841354653233377930262159366),(5,17181605972),(6,8523808833),(7,12685107228),(8,3173137236947160457220),(9,7261375016351812522042289601888272),(10,16643981413),(14,16711680064),(15,129660873150806793201623057),(17,136903493427353),(18,9150616501980647727145),(19,12550586494),(21,132504104697952),(23,16711745608),(25,2040049),(26,2292184663456931902743279120392217),(27,277327586008279246283613536262),(28,112159648751645),(29,277330608654923735874344075280),(30,3992312525391659497272708560433664929036427268),(31,1017915780971585565),(32,1823983139865886726),(35,12953436304),(37,125908377108524),(38,25389877335262724232364036),(39,140750441922748),(41,15495773987504701005869),(42,136353669947512),(43,131945757810733),(44,136902688120985),(45,37783101313559911037673501),(46,1481740908092792854),(47,954873085051469896),(48,9187509990133503410328),(49,8053981251),(50,83570937692184),(51,10268639276),(52,13208364209365737611305),(53,1548328),(54,122610244370528),(55,1744936),(57,16644866168),(58,8892375604550803562701),(62,4464621008333893500969),(63,136903493492838),(64,968391031161602144),(65,116558434107457),(66,1220636),(67,84632666357105610864468009),(69,1414166021081915421),(70,64684910619037474648547425),(72,14295408668),(75,152837887868951),(77,71939535839743624256208992),(78,16711360608),(79,132505446981728),(81,9224389972431117967570),(83,309519165554831899202223972377),(84,1080973868778971177),(87,1153058959533760638),(90,13429734148748914417708),(91,2535581006340987691637493727600681),(92,8154438267814385418336),(93,2089251611165467458102012474867716),(94,299615645498825792033302880281),(95,8892308039559061831776),(96,15302557796),(97,1031442526463664276),(99,15302565933),(100,99135754595085519187116040),(101,13909417042062166646816),(102,12550627356),(103,14698111004),(104,102258943959085),(105,106692389490886593970102304),(106,1121522215592468628),(107,981886983952621597),(108,864795044786577437),(109,17181737172),(110,125908377215072),(111,40),(112,89464975092333711976595481),(113,124830151182344005140357207),(114,9187527955595959443481),(115,12617809948),(116,1080969466973888553),(117,5192893616969057504202394837459040),(118,8117414171977224192028),(119,84631817387995073616224264),(120,1585320401322631191),(121,10330460438842279403528),(122,136903493427296),(123,89466672607154294797705224),(124,116561118691452),(125,36574175475913289288097817),(126,9224457535221755002976),(127,109959216758856),(129,1026937276159164516),(130,46524724320454141989714951477341134864),(131,70125556787483128968052839),(132,136897586765883),(133,552187151948410429119451357281),(134,125358553669732),(135,14020088508101597437981),(136,11806208973589243486237),(137,96718677692073662367473689),(138,911184319374480227582974754861),(141,96716463916146682937712657),(142,16845996158),(144,121510733455388),(145,1153058958460067966),(147,114856107283605798574096449),(148,2109551359184220242279857458954248),(149,1157562007659872320),(150,529884280681270071676941967384),(151,140754200109152),(152,9482747976102569623648),(153,14228652116),(154,14295769116),(155,88520417607708),(156,136903425654868),(157,124259512524996),(158,14429986919),(159,38387564223371075929112638),(160,5940563244048148340765),(161,1085497817156821088),(162,99136086636484344456749124),(163,13208337187766832242723),(164,12819325054),(165,2292162378419423809790433913151494),(166,15237474508084322050083),(169,27038940069582819443830034803662372305639823179780),(172,97020466474680590499651632),(173,30225580658762185879633924),(174,15369281580),(175,136904768544871),(178,255037713387343281610289389593),(179,8120705081),(180,11745419366),(181,16644014181),(182,995415378107310109),(188,1085497817693896824),(189,13577312605488040747049),(190,13577312600538829135913),(191,596757224824436216000735395936),(192,96718234826095757459955737),(193,128654538793005),(194,1153058409106579559),(195,16845856894),(197,125908377215129),(198,1071980962973802535),(199,16846250110),(200,4575337527961650167840),(202,1581084),(203,16846119038),(204,111225787599524400567001129),(205,37783101264007119117721625),(206,141303955857534),(207,102815344263196),(209,121510329843740),(211,141304090452094),(212,11476983911),(213,141303418986622),(214,14020088508101597700156),(215,1031444725486919776),(217,77380476908365690285572199),(220,141303284752510),(228,12953370783),(229,132504104607847),(230,12953575550),(231,1004422578033582177),(232,105015911243902),(233,1761470),(235,9187469421997560873044),(236,118761550774300),(237,3346855095777955409303014878740488),(238,131407411134566),(239,103912170799148),(243,141303955308640),(244,141300197212256),(248,1153052361390276734),(250,1153058959533785214),(253,49187115389184697393124272338066735129),(254,68177842020457),(255,869291495844200544),(256,7859182272393201549414),(258,125908377100332),(262,1080995317913337983),(266,72844274606351017906864224),(267,121510330736668),(268,990910129816895584),(274,12953559068),(275,12683935772),(276,9445854430221931094041),(277,12953559084),(284,12987070831176628543513),(287,1720444884227678255),(288,1720444883153936415),(291,17181450427),(294,111225344855152481691631633),(298,18777536198214840466400313523868827673),(302,999917329072046176),(303,32040223973972566092587012),(309,129207985914043),(320,3763523139640452431888),(322,136903694753888),(323,9924726655810712150020),(324,11953940565911115702276),(326,1058473471150161964),(329,71335183677961896250147016),(335,13423403111),(336,8560307181928007909478),(337,14362935495),(338,14362927207),(339,279803768724151304958199013401),(341,105563317805113),(342,1053963823134769180),(343,15168430299),(348,732891635790277062173288349721),(358,15302074413),(361,309519165813086324480763338793),(362,113945095673674101466275848),(365,1053963817161752604),(368,1783450743219552262),(371,15705260236),(372,13208377722364784074822),(375,14020088508101261893661),(376,7221280614359363798183568682098724),(385,1805968741356404742),(399,1116958682648092697),(405,132505178087520),(407,1053963823471042656),(413,1022576860013924956294701457414),(415,9224218816399864447120),(417,132507057823788),(425,129207985799212),(427,38387564223371075929030704),(428,13208377720163478659113),(430,262470491963644308956066914310),(434,14295769132),(435,132504104607902),(442,105563317854232),(444,119311307448416),(445,136903762026592),(454,299612925157333121948908331037),(456,9150562459340244189281),(457,131955623403632),(460,136903963353289),(464,14610114065644726198278),(472,111225787599528249327460393),(477,12987016787980898795549),(480,19948973277235043740205060),(481,121510733455456),(483,121510330736736),(485,12986944727638283067409),(487,732891937394493123879929847825),(489,16107864176),(493,1116976274834137129),(496,130307497500716),(497,1080994218401955885),(499,140754200338534),(500,12913288357382577635358),(501,96718529973994889230393369),(507,132506789388390),(514,16644571200),(517,122610378874976),(518,122610110439520),(519,15369510956),(520,1085495068914647084),(524,1157561459783762017),(525,15369789542),(527,17181606013),(529,1085496718383431782),(537,1071984269831225446),(545,636376444459050631286431948902),(546,1044959371652808806),(549,132506519912492),(552,128108474212454),(554,131407277252710),(555,136904835899494),(556,1080992018976014439),(559,132507191599206),(560,1031441426146426982),(579,109959283810407),(580,8620598554945360952153755309645872),(582,106113140916326),(590,4464621008333759127584),(605,1080989263283986477),(609,8781695138458540515430),(614,136346489118793),(620,89466672332403930195853320),(627,1117002665797935145),(630,136902687793254),(634,130306423800013),(637,12953575568),(644,500914421643819640010762882085025894088710),(647,8560307181378184986726),(664,137454323122278),(668,129661463554701342867070988),(669,1523770),(675,12987070831176427577376),(687,99136086636478846428848136),(695,141303955857504),(700,141303418986592),(703,140754200207456),(705,1860043277261791305),(708,972894631594926176),(710,1062975420436652134),(711,1787965338231554052),(714,1693419985244069913),(715,106114550341728),(718,3481897),(720,3547417),(730,71284334221343605186022511657191997465),(735,3252503),(740,3449113),(745,3383611),(749,3481969),(750,732891937394506636878170759173),(754,3449129),(755,36574175336292354722398233),(757,3547433),(758,3416365),(761,3547437),(774,3252549),(780,3449161),(781,3514697),(785,137454725931218),(791,3383639),(797,1085497817693896828),(800,75566460940097947514347730),(806,3514721),(809,3416421),(810,1022438076189417620),(817,792315780876008606474164346905),(821,99136086609449551411879961),(827,3449209),(835,140754200223957),(849,3137889),(922,314470926117851349313292787760),(961,1053968221517553861),(973,9224403481030506987717),(1012,12986944727088997072925),(1016,3547457),(1017,96716463916148333211803673),(1020,36573843258876829008003104),(1024,3383655),(1027,3416445),(1037,137454121869525),(1042,136904768676053),(1045,314473343821745466103629717545),(1046,96718234826097956214775833),(1047,16779067605),(1048,12987079838376689066016),(1054,96717644530288697490612249),(1055,3383679),(1060,1253439),(1063,1745084),(1065,38387564223370525569056809),(1072,115459056893975),(1076,1540249),(1077,14295449750),(1083,118761551593620),(1084,16644014165),(1088,16644735096),(1091,1720444883154165822),(1098,1085496718383685828),(1106,2109531549120834369277268628602888),(1108,3088665),(1114,693275741144415467583658205204),(1116,1121518367436087494),(1121,1761446),(1122,12987016787981905764384),(1124,1261038684137005063),(1130,299612925157333124148669841437),(1137,14295728281),(1141,299615645498681674095508324377),(1146,299612923976718983233360175136),(1149,160950341060645181805954252808),(1162,111225344855152483302449200),(1163,1867861),(1166,1867988),(1168,995415928669397190),(1169,1121517267924459668),(1183,11678310503),(1189,96718751334931471333171241),(1192,136904567349449),(1208,96718751334931471333040153),(1210,38387564223371075928965168),(1223,128657491853436),(1227,12752044187),(1228,89464347826477860678557704),(1229,14228095097),(1232,120960574849172),(1236,11806208974137992618001),(1242,4612172460518827106333),(1244,16779067611),(1254,1720444884026662999),(1256,487338852971504678199287786186679093895176),(1259,1022435876964696212),(1260,84626873593025476553809925),(1273,96718234970215894344867865),(1275,117661972275286),(1276,13208440776058035019846),(1279,12987070831177568067609),(1282,1540282755445940249),(1295,9482747967849185853504),(1297,138002401026172),(1298,84628386370172851560062996),(1307,1157562001754292288),(1313,1720444883556638767),(1316,309519165960682791220285775897),(1324,12953542822),(1325,1860043276791914518),(1331,1117021365079736440),(1336,14765719765),(1338,9482743415871583944800),(1340,136903761911961),(1344,9150616453602135777341),(1347,136904768659655),(1353,1736825),(1357,14295531673),(1358,96718529974003135836135456),(1361,1867897),(1363,1253479),(1366,9261296970277437530260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5660e081590cc5 0x1f3c01980a70f95 0x22a429642118f9a 0xa3c208422d93b2) (w 0x51c0b9422f8922 0x25c2c7829902c6 0x58e1b58a70812f 0x7e408c80cb0a59)) (q (w 0x5ce28f87ce8197 0x412118c0010f9a 0xb3411842358fe6 0x6641cc8774846f) (w 0x84430183ab0bb6 0x7cc13081030226 0x8c438182370d8e 0x8463e680330f96))) (q (q (w 0x8c61bd81e70a69 0x98411b81030422 0x5cc3e787cd001a 0x5ce18b82548207) (w 0x13fc26d819d0a69 0x4341bf807f08de 0x1a342ed81990eea 0x12ec081874f021e)) (q (w 0x1f2c0008703037e 0x302108c7cf0066 0x1d3c1088225109e 0x15fc08640c18206) (w 0x1d3c060856f0f9e 0x73402740c18206 0x30428f87cc809f 0x1b409140c18f9e)))) (q (q (q (w 0x128424f84c28207 0x48e29280c0821b 0x1d52057c187015d 0x2743f04211803a) (w 0x1f8204ecaa30246 0x84409180830462 0x20e0608521013a 0x2ba04ec51f0d9d)) (q (w 0x79c53a40af89aa 0x8407782b8846f 0x8ee007873c81df 0x19e00080670d99) (w 0x13a121c18f14cd 0x7a406d4245844a 0x8ac02740db8106 0x299a041c08303d2))) (q (q (w 0x81a115c3c70786 0x20ba103c223030e 0xf1c5334249830e 0x36c06380828497) (w 0x63c0ee81f48107 0x1ae035804e818f 0x48c36782cd00cd 0x8d206dc0c10a42)) (q (w 0x7cc09287f10b42 0x304000816a83bb 0xbc4143803082d7 0x17b432981930852) (w 0x22942ff801b0032 0x5cc0f0820f13e6 0xcc3ee8479096a 0x2440f981250006))))) (q (q (q (q (w 0x822001c1570376 0x5bc1198161132e 0x1fc42f58187107a 0x1fe433f820f01a2) (w 0xc3f0847b0a5a 0x3040b581bb02ae 0x20c09280a501f2 0x48c06d875703e6)) (q (w 0x66091816a8007 0xcc3f0847b0719 0xc00c814b0fba 0x48c3ab86af03e6) (w 0x37c06d80830182 0x85c09082e68007 0xef410f85488037 0x74425481828063))) (q (q (w 0x33428e82090416 0x2bc06c40a5830e 0xc0ce8184815f 0x36c290801481b7) (w 0xcc00a40db8182 0x91400141218182 0x3941bf800a8297 0x1f84299853508b2)) (q (w 0x4840a585250d9e 0x5206dc0c101b6 0xc06080db033a 0x74a00ac0c10a42) (w 0xcc3ee40db839a 0x1f820a5c7e10243 0xc1228173833a 0x1f8411486ce8307)))) (q (q (q (w 0xc0b982cd0016 0x65c0e741838306 0x7ac22a81f503e2 0x14cc34381cd03da) (w 0x20c0b981830fc2 0x30429280150006 0xe091816b1546 0x1eaa00ac1970485)) (q (w 0x48c0a540838272 0xde40ec41399546 0x5ce48b87ac82d7 0xc0068211026a) (w 0xa840d8820c8307 0x4ba086c4c3021a 0x48c0c1412f8ade 0x60e29487ac8247))) (q (q (w 0xb445c85390d85 0x4044fc8013052e 0x214c4ba880107ae 0x5ec332866f0e6a) (w 0x11e40df84b509b6 0x4e00181390182 0xb648e807f00e5 0x37c01680130509)) (q (w 0x84401181230552 0x24741bf8003001a 0xa02009c77d00e6 0x14409f8241047e) (w 0x8cc27d853b110e 0x5c40b081eb14b2 0x186436780210cd6 0x19c4334883f0bd6)))))) (q (q (q (q (q (w 0x4c18b817d0cca 0x84425a81730046 0x55c0398003001a 0x30406f8479037e) (w 0xdec0c140138272 0x844009856f0a6a 0x3040398003001a 0xe55180c10a4a)) (q (w 0x2484009c10b06bd 0x3600682108047 0xcfa016c1c70499 0x2140764051819a) (w 0xe001801880e7 0x12e45244019884e 0x24411381e480ff 0xa042c00302ba))) (q (q (w 0x6340ba404b8096 0x454010866b09aa 0xc0df841b0efa 0xf0c19980a28183) (w 0x20ba051c19700da 0x106c1fb8075023a 0x81400140cd8006 0x4060c5800281db)) (q (w 0x17cc00482490a75 0x19c41dc83af0fe2 0x2618b819905a6 0x40e0f481970205) (w 0x284435824f007d 0x2240f0822303a6 0x106c3dc803f826a 0xcac0bf40a18006)))) (q (q (q (w 0x117c1e182af008e 0xa8c211843314ce 0x45624980028217 0xa091c28f0005) (w 0x10bc00141398686 0x55e2208002827f 0xa0b9c43b0005 0x10dc001417b886a)) (q (w 0x5fe148800282fb 0xa0c1c42d0005 0x64144418587c2 0x63624880028317) (w 0xa0c9c43f0005 0x122400141c78c46 0x7464a88002839f 0xa0e9c63b0005))) (q (q (w 0x190400141d98f06 0x7d6540800283c3 0xa030c0610005 0x9ac00142058526) (w 0x82e14680028413 0xa108c79b0005 0x115c001421f955a 0x8fe1fb8002846b)) (q (w 0xa120c4610005 0x112c001424388a2 0x93620d8002848b 0xa06ec0dd0005) (w 0x6bc001424f912a 0x94600c825e835f 0xa129c58d0005 0xf9c00140d581aa))))) (q (q (q (q (w 0x56e00c815a84ab 0xa12bc40f0005 0x574001425986a6 0x5e60bc800282bb) (w 0xa061c0c30005 0x26c00141318262 0x9601280028137 0xa00cc0190169)) (q (w 0x14c4001407580ea 0xe1178002816b 0x46407186451061 0x8be12683bd01c7) (w 0xd4411780dd0215 0x1d428f86cd0142 0x28609a824d047e 0x1dea01fc24d007d))) (q (q (w 0x42e1178a490486 0x10cc0b484a50419 0x26a106c24d088a 0x1a4425285eb09b2) (w 0xf0c1e382ef05ce 0x8340bd834d0756 0x3743bd82a30042 0x53c19a80b50216)) (q (w 0xfc3dc808903c6 0x943ed84b9037e 0x1bc050851f0d9a 0xfe12b81350442) (w 0xe9c04dc09910d5 0x28406b809a8143 0x88c0218335016a 0x4d401f88e3091a)))) (q (q (q (w 0x13d40c783e2807f 0x3341298335016a 0x764125834c8087 0x7a40818335018e) (w 0x1dec04484b91492 0x88428f86cd0fb6 0x7340668257026a 0x7340f680430132)) (q (w 0x74a01fc257007e 0x93409182530276 0x7bc07b81e28137 0x2c445a809300ee) (w 0x165433f85a10bd6 0x840fc84830232 0x934461850e8143 0x11c0ea8214818f))) (q (q (w 0xe406381690b2e 0x1b3c050823f0052 0x802023c77d04ae 0x11c063c8e30446) (w 0x93411f80750136 0x32a023c06f026a 0x1eec044834d0756 0x374367810d066a)) (q (w 0x40409182530486 0x35e3ee81fd049a 0x7e401082d50b29 0x3dc06386ce81ef) (w 0x7f40df80d70efa 0x4d412b80470fba 0x3dc367404780de 0x3343ee81bf03fa))))))) (q (q (q (q (q (q (w 0x11c021877d00de 0x7340f6809904ae 0xfe01f87e1008e 0xf8a021c51f0019) (w 0xcd405a84f50946 0x11e129824102ba 0x76417381850325 0x63c19a81c680df)) (q (w 0x35e05180c780de 0x2d41a6818f03b1 0x2440d183350203 0x362081c24d0146) (w 0x40c12681e50492 0x4360c7832e8217 0x35c09dc3bd054d 0x35e126815d010a))) (q (q (w 0x40c085811703b5 0x71401080d70012 0x1f6c3bd81f507b6 0x1d5438486cd004a) (w 0x934044851f0d5a 0x2602180cd008e 0x35e12681971035 0x61c06c82170239)) (q (w 0x57419a80b50202 0x2404788e303c6 0x1cf2004c04301ae 0x2d42418a231056) (w 0x1df419a870b02ce 0x8fc12280750136 0x21c0f24075849a 0x19fc24e85a1041e)))) (q (q (q (w 0x1b3c0428595022e 0x1c2c3be87570fc2 0x23e0ae8a9b02ba 0x1fc40f2894b0475) (w 0x3ec0a7867f0122 0x1df40fe85e70b2a 0x212403e409b838a 0xdd403ec8e3041e)) (q (w 0x1c2c0b3808f0136 0x1f8403a87dd008e 0x57406340758eae 0x176c0608102818f) (w 0x19f433d85eb0c36 0x1b3c2ca80fb0cfe 0x1f840b3877d03fa 0x11c06387dd0e16))) (q (q (w 0x1d5c03a80cd01ae 0x1f74385807d049a 0x1f843ab8075019a 0x69a004c03f0012) (w 0x2a1c28e8433041a 0x8d401fc533066a 0x2612680090066 0x243b3851f0ed1)) (q (w 0x11e0cb806e8013 0x8d4019824d007d 0x89c07340098012 0x148c099403f82ba) (w 0x1f60048a9280eb 0x362060c5270265 0x9e04c8869004e 0x1f6004807d1101))))) (q (q (q (q (w 0x110c16f849f0409 0x3e204cca790866 0x654063c1330a4e 0x1c40f640cd8012) (w 0x10cc0d381b9016a 0x65400680cd14f2 0x14ac12685370a66 0x1e82038c07d046a)) (q (w 0x243d686c1045e 0x67429b813100e2 0x74427682350a66 0x38c3dd40b580fa) (w 0x2d41db85270d9e 0x1c412684ed03a2 0x14dc299819d0262 0x1b0205ac07d046a))) (q (q (w 0x3363d6876f0336 0x37c0df8481039d 0x46418b88c50c96 0xedc29386cf0efa) (w 0xf4c0008071019a 0x14cc09880330012 0x2d403e82350a6e 0x14cc29b80b50132)) (q (w 0x1f411a8009049a 0x26427680c68133 0x95205ac07d0012 0x1f4295800d03ce) (w 0x17c25c805a81af 0x35c05a802701f2 0x74000800d07a6 0x14ac00480710132)))) (q (q (q (w 0x14ca004c07d0066 0x2240614027833a 0x17e28f805480b7 0x276401e407180b6) (w 0x20042d0864d015a 0x1ec33a867f0cfa 0x16c3d6852d076e 0x46438581f908e6)) (q (w 0x1c43f087690d9e 0x240ca82a906a2 0x41c0c687dc807b 0xf74203830f0676) (w 0x16e00481230d5e 0xef441883dd01a5 0x50413d40718232 0x24fc0228049034a))) (q (q (w 0x1422022c0090356 0x19343f489ff07be 0x6fc346868f0bb6 0x1143ed810f0972) (w 0x1ab403881cd03d6 0xd9408c80250ece 0x1ee400486cd0e12 0x17c01e81950a3e)) (q (w 0x2cc03b89a08093 0x1684326805b002e 0xeac33a867f0cfa 0x48c08c80cb0a5a) (w 0x7e423985230f5a 0xeec1ae40178012 0x1934029816f0fd2 0x19fc33e86770bd6)))))) (q (q (q (q (q (w 0x1f7439e81bf0a5a 0x5840d48045040e 0x95c00b81cd03d6 0x46438581f908e6) (w 0x1f843b486cf0f76 0x65401e80490d5e 0x5e0048aa70012 0x1a1441f89cd13ed)) (q (w 0x1841e984db021e 0x40e8815f004e 0x5c08a8033032a 0x2a1c030403d8012) (w 0x20c2022c017022a 0x1eec26d89cd0d46 0x1eb41db81d1004e 0x52c3678119008a))) (q (q (w 0x4542958195007a 0x5c02c8009002e 0x17c01ec0dd002f 0x1f8401e899a808b) (w 0x5e00b812f008a 0x58c061836b0b69 0xcec280403d8662 0x19ec2d085db1192)) (q (w 0x46429686750cfe 0x116004846b09b6 0xf2a024c13d0011 0x7640ab40538632) (w 0xe8c0f0405982f2 0xdb441280130046 0x160a009c8b90662 0x52a011c00907ba)))) (q (q (q (w 0x1ca02dc009011a 0x5c3be405f8346 0x1ce0d587dc80e3 0x1c2a03dc3c30751) (w 0x65436780710142 0x8c322407d8a3e 0x1243dc80239062 0x46400b877b077a)) (q (w 0x1f8403e81950d9a 0x149c066407d80fa 0x95c00b82610256 0x1f2046c07d032a) (w 0x287a04cc017005e 0x98408c807f0046 0x6541de82570442 0x1fc096806480ff))) (q (q (w 0xa7c04680130132 0x2403e852b002e 0x23600b802e80ff 0x1943db81190045) (w 0xef400b829f0026 0x234019841f026a 0x2403e852b00fe 0x4d41de808d016e)) (q (w 0x118c29d8109083e 0x1fc299824701be 0x37a011c07d04ae 0x1eb40ca8035037e) (w 0x16c26d846d0026 0x9843be8a370d9e 0x14ac12b8017053e 0x4e004802300fa))))) (q (q (q (q (w 0x65434380e50015 0x4c29986cf00b6 0x5c03e852b0046 0x36c009c009154e) (w 0xa0c43b80828047 0x2ac064852700ee 0x1ee452d85c50c2a 0x46401080230722)) (q (w 0x1b343bd84e70336 0x5c28f81950e12 0x7340f6809304ae 0x3da011c0090026) (w 0x242358257037e 0x1b3c3be870b006b 0x16e009801700e6 0x6f410180c50781))) (q (q (w 0x5d40aa8189036e 0x174c0a6859d01c2 0x7e405885c50b96 0x1ac00484710042) (w 0x1abc3b4873d0232 0x13c10786cf0efa 0x95c00b805b048e 0x7b404981eb02c2)) (q (w 0x4c0118195039a 0x234011c0230fc2 0x1e4258825080b7 0x3242a387e90a92) (w 0x185432286850156 0x1a1c3db8a5b0b8a 0xf4c08c8021067a 0x7b404982570d96)))) (q (q (q (w 0x9c2318033039a 0x8941de820f00d6 0x4c011819d009e 0x16c05b800900b6) (w 0x9c2318257077a 0x13c112820f00d6 0x16e0098023033a 0x1a1c3dd805d0abd)) (q (w 0xc5c07280210016 0x16c3ee80710d9e 0x9c027806b044a 0x24c0118033033a) (w 0x2400981cd03da 0x1dea009c009154e 0x1ee2011c0170a3e 0xf5c3d5802784ba))) (q (q (w 0xd5c42985270532 0x1f6c05481bf0972 0xa7c2bc851f0e12 0x8c0098257002e) (w 0x9c410a404f8012 0x4c01584fb04de 0x11d4400844c8057 0x16e00482990e12)) (q (w 0x2e402ec0390055 0xcd40da834d078e 0x78c43b814f02e2 0xa0c044801304ae) (w 0x16c2f186150192 0x1ee4366802108ea 0x2438480170052 0x5ec0be851480b7)))))))) (q (q (q (q (q (q (q (w 0x4c1a4834d017e 0x3ac13d406b83c6 0xf0c01c8a670056 0xd9c0358143078e) (w 0xcd400982570392 0xa402d81610112 0x13c0248055002e 0xae011851f032a)) (q (w 0x214c14c83d7004d 0x1f6c25c81bf06ae 0x95c00b829f083e 0x2438484750026) (w 0x8c027851f0056 0x15bc07a841e8047 0xd22011c0130046 0x7fc0f8840b081a))) (q (q (w 0x24fc19a81a50362 0x7340f5801303d2 0x107c01180890012 0x8e009802303d2) (w 0x8c013caa70011 0xf0c075898e8047 0x1ac13d8143078e 0xae00985790046)) (q (w 0x17201cc1cb0011 0xe4035802b078e 0x15e409a8257066a 0x5c01480890026) (w 0x8c01a877c8053 0x1f7400bc70b002e 0x1b3c07a87e10052 0x1eb2014c0230026)))) (q (q (q (w 0xa4011803310f2 0xe4c01180168057 0x8c36780290056 0x4c2b787e0802f) (w 0x8a43f040138046 0x2c0098023032a 0x1b3c01480170026 0x2e0048aa70046)) (q (w 0x2c3ab80138086 0x21c0ef81e4802f 0x19fc3f885a112e2 0xc3be870b0b2a) (w 0x340fb815d010a 0x2c1ba8013002e 0x5bc1e780ba8047 0x20f42ee814f047a))) (q (q (w 0x1fc42f581e51486 0x19d433f820f107e 0x6ec29680910ff2 0x1da43858473071a) (w 0xdd40fb81250d5e 0xa60058009001a 0x8a015c4730719 0x8e00980170052)) (q (w 0x14201ac091033d 0x87c007805f026e 0x25c40ef400f8122 0xdd40fb80850096) (w 0xd201cc00b001a 0x1cf40bb814f07d6 0x8401c894b0376 0x17ac009877d0e16))))) (q (q (q (q (w 0x121c296867f0fe2 0x8c04f801703ee 0x2c0048375001a 0x8e005800d00ea) (w 0xd6006851f0fb9 0x26a01cc00b0046 0x4c014870b02d6 0xaac00b80070072)) (q (w 0x2c1ba800d007e 0xd600580348053 0xde419a8589131d 0x48c0228259035e) (w 0x4c385808f038a 0x5c00381f7006a 0x8c006852b06ea 0x1fe2009c00b0052))) (q (q (w 0x7dc38380e908e6 0x23aa01ac00b0012 0x45c10d803508d6 0x8c0148013002e) (w 0x2c004800d06ea 0x2c00e8404801b 0x55c0a783ce8027 0xaa40c681230076)) (q (w 0x1a405781e4802f 0x24005800d0112 0x1474086834c803b 0x8e09f80a3066a) (w 0x340d98517008d 0x275c03740298012 0x6bc1bc82590112 0xd3201ac15d0246)))) (q (q (q (w 0xab44d0401b8036 0x244091818d049e 0x4c54e870a8073 0x1c2c0a481fa8077) (w 0x83c06881e5029e 0x1fc42d085eb0076 0x34238852d0cfe 0xb6a01dc0090026)) (q (w 0x1cf419a834d0412 0xe43ee846b017a 0x147c01d877d0246 0x244009833d024a) (w 0x6a01cc009010a 0x48c0c6824f066a 0xe404e401b8122 0xfe0c880128073))) (q (q (w 0xfc021c20f0095 0x147c08f80030fba 0x25a01fc0390026 0x3cc05882e10b7e) (w 0x1c2c01089a9045a 0x200428f87690d5e 0x6842f585a10cea 0x1fc408f826711aa)) (q (w 0x4c238852d0cfe 0x147c01f877d0012 0x2201fc0430072 0x147c01f870b0056) (w 0xae04e80390026 0x32415982eb0315 0x17ac30d860d0bba 0x59433f867d0742)))))) (q (q (q (q (q (w 0x11c4357803b0a5a 0x8400981bb0532 0x8cc07740398012 0x1fc42d085eb04c6) (w 0xe4385403b8012 0x1df439e82190f76 0x68c00780d10a3e 0x244042802b02d6)) (q (w 0xaca007c013067a 0x186c3f980c9006e 0x19fc33e81c30fe2 0x11c429687f902ca) (w 0x2424e80210532 0x1c2c076873d0426 0x1abc14f80810f76 0x3401a851f0efa))) (q (q (w 0x4c015800f022e 0x11cc47a402b8012 0xac10d81170e16 0x2428f8013001e) (w 0x147c07c400f813a 0x2c155800b001e 0x27fc1eb8028801f 0x96441686050c9a)) (q (w 0xc09184190fb6 0x21406f81f502ba 0x4c03380070fc2 0xe0058001001e) (w 0x27fc2a4801907d1 0x1944348863f0cc2 0x4440ee83030082 0xf6c356800d0236)))) (q (q (q (w 0x594042813b077a 0x1dec0fa80ed0a76 0x1c3f080df0006 0x4007801300ce) (w 0x14c08240198012 0x174c2e4864d0116 0x642fe86010c0a 0x1dec0b283bd022e)) (q (w 0xf6c076853b0006 0x1f840fa808501be 0x3c0338001000e 0x4a200cc0090026) (w 0x1954141839f10c2 0x5cc0ab80590a36 0x21408b815d0416 0x4c1ed8007004a))) (q (q (w 0x19c06f80210002 0x5b2014c139001e 0x5fc0c180151372 0x21419a8a710696) (w 0x3c03380070002 0x224014800d0026 0x1f840fa813b0fb6 0x4c0338007010a)) (q (w 0x3c3bd829901be 0xc00c83510722 0x3f2001c0090002 0x2004036806909aa) (w 0x5419a86150422 0x94141817f0192 0xa7c04087b90042 0xc01a877b01be))))) (q (q (q (q (w 0x40338013000e 0x66004800d001e 0x6412c822b1341 0x19c00380010112) (w 0x660018013001e 0x17240a389d902b5 0x17f430088a51002 0x643ed882d038a)) (q (w 0x20401087b90532 0xc01a829f0ef6 0x37c08b802507b6 0x1c3f081f5010a) (w 0x403386ad0ece 0x240078013001a 0x5540268a248003 0x180445285c902a2))) (q (q (w 0x6ec1ed81130042 0x6c3bd80df099a 0x1ab4092833d0002 0x3c3f081f50ece) (w 0x2812001c0090026 0x176c1d8850907fe 0x17f430183af0c5e 0x941ed8113014e)) (q (w 0x1ab406187b901be 0x12e40e080910ece 0x1f8400080030fb6 0x1e004800f0026) (w 0x66007831f0025 0x7d425c846d02b1 0x1c3f087db0ef6 0x4c000800f0006)))) (q (q (q (w 0x5a001c0090032 0x1fa425684b1097e 0x179432680310472 0x17fc3008605100e) (w 0x37c01287e10226 0x13e404480c30f72 0x1d9c00981250002 0x1e0018019001e)) (q (w 0x17fc403810f0fc1 0x3c00387db0cc6 0x4001821b0032 0x54c00840078026) (w 0x1794326801f01e2 0x1804302815102aa 0xef408988fb114a 0x40dd821b024a))) (q (q (w 0x4600480210026 0x1dec06f84cd0fc2 0x1d9c00c8003000e 0x132001c009001e) (w 0x3fc0108a251332 0x1724464800f00c6 0x18042f285dd024a 0x400981f30226)) (q (w 0x1c0cc802e800f 0xcf408986030bb6 0x37c054800100ae 0xcc04880d50026) (w 0x75a003c0090006 0x18041d586190abe 0x7cc092826d054e 0x5e00483170042))))))) (q (q (q (q (w 0x83c06883350149 0x1c0a5877d002e 0x24406a80df00ae 0x4c19e8001001e) (w 0x1e00680030066 0x494030803d0549 0x37c089860503e6 0x2400080130006)) (q (w 0x2a400880fe8037 0xef405380630036 0x7cc00380330002 0x4c007800301be) (w 0x22406a40118012 0x48400b877c8037 0x15c003821b067a 0x4c06f80330002))) (q (q (w 0x224001801b0022 0xba400282508007 0x1b0c14c855f028a 0x15241d583af1246) (w 0x20044038619035a 0x199433386690122 0x87425c8915136a 0x4c00081c1067a)) (q (w 0x6c35d846d062e 0x3c00180650d9a 0xe00186cf0012 0xc07c800b0182) (w 0x49c53840038016 0x60425c85ff100e 0x27c0b583790fb6 0x3c00980010006)))) (q (q (q (w 0x33c03d40058032 0x340cb833300da 0x5410840078006 0x3c006834d02fe) (w 0xc0d18007066a 0xccc1e1834c800f 0x8c00e40118006 0xa0c008817913a2)) (q (w 0xec30f865d0192 0x6410e8007022e 0x6ec01282370fb6 0x37c01080130002) (w 0xc14f80810f72 0x3400780050ef6 0xf02008c0890012 0x5440aa8359005a))) (q (q (w 0x229432e8671012a 0x1c08b803b11f6 0x1ab410e80df0042 0x1ee414c80190ece) (w 0x34001829f0102 0x425c80130382 0x143bd801108da 0x8c40448009001e)) (q (w 0x1b32000c003001a 0x3c00680010462 0x3c3f040018006 0xc00682310002) (w 0x13800b018e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h64 h73 h84 h90 h91 h92 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u26 := (R u90 Z1288 90)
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
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R (R Z1470 u25 25) u61 61),(R (R Z2456 u44 44) u64 64),Z3616⟩,⟨(R u90 (R u73 Z469 73) 90),(R u37 (R u1 Z1672 1) 37),Z2666,Z3866⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),(R Z3992 u84 84)⟩,⟨Z1058,Z2264,(R Z3313 u126 126),Z4114⟩⟩,⟨⟨Z161,Z1520,(R u121 Z2519 121),Z3661⟩,⟨(R u91 (R u73 Z535 73) 91),Z1799,(R u101 Z2732 101),Z3909⟩,⟨Z775,Z2035,(R u58 (R u57 Z2948 57) 58),Z4013⟩,⟨(R u7 Z1137 7),(R u101 Z2313 101),Z3339,Z4132⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1569,(R Z2593 u122 122),Z3756⟩,⟨(R Z598 u92 92),Z1860,Z2776,Z3951⟩,⟨Z806,(R (R Z2139 u41 41) u44 44),(R u121 Z3144 121),Z4065⟩,⟨Z1197,Z2349,Z3427,Z4149⟩⟩,⟨⟨(R u71 Z367 71),Z1606,(R Z2646 u123 123),Z3816⟩,⟨Z670,(R u101 Z1895 101),Z2817,Z3972⟩,⟨Z917,(R Z2219 u123 123),Z3252,Z4087⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2392,Z3501,(R Z4165 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1496 u89 89),(R (R Z2461 u44 44) u64 64),Z3620⟩,⟨(R u90 (R u73 Z476 73) 90),Z1737,Z2676,Z3875⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1997 71) 101),Z2903,(R Z3996 u84 84)⟩,⟨Z1077,Z2268,Z3318,Z4119⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),Z1534,(R Z2564 u49 49),Z3689⟩,⟨Z567,Z1818,(R u101 Z2745 101),Z3927⟩,⟨Z788,Z2056,(R u58 (R u57 Z2954 57) 58),Z4050⟩,⟨(R u71 Z1167 71),Z2325,Z3375,Z4136⟩⟩,⟨⟨(R u71 Z330 71),Z1581,(R (R Z2615 u49 49) u59 59),Z3760⟩,⟨(R (R Z621 u5 5) u9 9),Z1868,Z2791,Z3955⟩,⟨(R u1 Z817 1),(R Z2166 u122 122),(R (R Z3182 u61 61) u64 64),Z4070⟩,⟨Z1202,Z2368,Z3434,Z4153⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R Z1630 u64 64),Z2651,Z3828⟩,⟨Z690,Z1905,Z2836,Z3976⟩,⟨(R u91 Z961 91),Z2250,(R Z3262 u123 123),(R Z4099 u126 126)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2408,Z3514,(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1502,Z2474,Z3647⟩,⟨(R u90 Z485 90),Z1755,Z2685,Z3879⟩,⟨Z761,Z2022,Z2909,Z4002⟩,⟨Z1100,Z2274,Z3323,Z4124⟩⟩,⟨⟨(R Z269 u5 5),(R Z1550 u126 126),Z2574,Z3718⟩,⟨(R Z571 u44 44),(R Z1842 u44 44),Z2762,Z3939⟩,⟨Z795,(R u121 Z2093 121),(R (R Z3099 u122 122) u123 123),Z4057⟩,⟨(R u71 Z1174 71),Z2333,Z3386,Z4140⟩⟩,⟨⟨Z334,(R u91 Z1586 91),Z2621,Z3764⟩,⟨Z635,(R u37 Z1875 37),(R Z2803 u126 126),Z3959⟩,⟨Z865,Z2170,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4074⟩,⟨Z1222,(R Z2379 u126 126),Z3443,Z4157⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1635,Z2655,Z3832⟩,⟨(R u7 Z710 7),(R u37 Z1912 37),Z2843,(R Z3980 u84 84)⟩,⟨Z993,Z2255,Z3297,Z4106⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2414,Z3531,(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩⟩,⟨⟨⟨Z155,Z1510,Z2485,Z3654⟩,⟨(R u91 (R u73 Z522 73) 91),Z1773,(R u37 Z2703 37),Z3883⟩,⟨Z771,Z2029,(R u121 Z2940 121),Z4009⟩,⟨Z1124,(R u101 Z2304 101),Z3331,(R Z4128 u126 126)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1557,(R Z2588 u122 122),Z3724⟩,⟨(R Z593 u92 92),Z1849,Z2768,Z3945⟩,⟨Z800,(R u121 (R u73 Z2106 73) 121),(R (R Z3103 u92 92) u123 123),Z4061⟩,⟨Z1187,Z2343,Z3413,Z4144⟩⟩,⟨⟨(R u71 Z361 71),Z1594,(R Z2641 u123 123),Z3789⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),Z2808,Z3965⟩,⟨Z880,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3240,Z4078⟩,⟨(R Z1230 u84 84),Z2383,Z3456,Z4161⟩⟩,⟨⟨Z451,(R Z1655 u92 92),Z2660,Z3861⟩,⟨(R u7 Z719 7),(R u101 Z1937 101),Z2859,(R Z3988 u84 84)⟩,⟨Z1025,Z2260,Z3307,Z4110⟩,⟨Z1414,Z2430,Z3612,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z1472 u25 25) u61 61),(R (R Z2458 u44 44) u64 64),Z3617⟩,⟨(R u73 Z470 73),Z1712,Z2667,Z3868⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64),(R Z3993 u84 84)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2265,(R Z3314 u126 126),Z4115⟩⟩,⟨⟨Z185,(R u90 Z1527 90),(R u121 Z2525 121),Z3663⟩,⟨(R u91 Z538 91),(R (R Z1813 u67 67) u97 97),(R u101 Z2734 101),Z3915⟩,⟨Z776,Z2049,(R u58 (R u57 Z2949 57) 58),Z4014⟩,⟨(R u7 Z1145 7),(R u101 Z2316 101),Z3341,Z4133⟩⟩,⟨⟨(R u71 Z320 71),(R Z1574 u27 27),Z2594,Z3757⟩,⟨Z599,Z1864,Z2780,Z3952⟩,⟨Z807,Z2145,(R u121 Z3149 121),Z4067⟩,⟨Z1199,Z2356,Z3430,Z4150⟩⟩,⟨⟨(R u71 Z368 71),Z1627,Z2647,Z3823⟩,⟨Z671,(R u101 Z1896 101),Z2821,Z3973⟩,⟨Z921,(R Z2220 u123 123),(R Z3258 u123 123),Z4091⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2394,Z3508,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1498 u89 89),Z2465,Z3632⟩,⟨(R u90 Z478 90),Z1749,Z2678,Z3876⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1999 71) 101),Z2906,(R (R Z3997 u84 84) u126 126)⟩,⟨Z1088,Z2269,Z3319,Z4120⟩⟩,⟨⟨Z247,(R u90 Z1537 90),Z2568,Z3690⟩,⟨(R Z568 u44 44),Z1831,(R u101 Z2746 101),Z3931⟩,⟨Z790,Z2057,Z3052,Z4053⟩,⟨(R u71 Z1169 71),Z2329,Z3382,Z4137⟩⟩,⟨⟨(R u71 Z331 71),Z1582,(R (R Z2616 u49 49) u59 59),Z3761⟩,⟨(R u73 Z626 73),Z1869,Z2792,Z3956⟩,⟨(R u1 Z823 1),(R Z2167 u122 122),Z3211,Z4071⟩,⟨Z1210,Z2370,Z3436,Z4154⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R Z1631 u64 64),Z2652,Z3829⟩,⟨Z700,(R u37 Z1906 37),Z2837,Z3977⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2251,(R Z3263 u123 123),Z4103⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2409,Z3515,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1503,Z2475,Z3651⟩,⟨Z493,(R (R Z1760 u66 66) u97 97),Z2687,Z3880⟩,⟨Z764,Z2023,Z2910,Z4005⟩,⟨Z1102,(R u37 Z2278 37),Z3325,Z4125⟩⟩,⟨⟨(R Z270 u5 5),Z1553,Z2577,Z3719⟩,⟨(R Z572 u44 44),(R Z1843 u44 44),Z2764,(R Z3940 u84 84)⟩,⟨Z796,(R u121 Z2096 121),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4058⟩,⟨(R u71 Z1175 71),Z2340,Z3388,Z4141⟩⟩,⟨⟨(R u7 Z335 7),Z1588,Z2624,Z3776⟩,⟨(R u73 Z638 73),(R u37 Z1879 37),(R Z2804 u126 126),(R Z3960 u84 84)⟩,⟨Z868,Z2188,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4075⟩,⟨Z1224,(R Z2380 u126 126),Z3445,Z4158⟩⟩,⟨⟨(R u73 (R u65 Z431 65) 73),Z1636,Z2656,Z3854⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z2850,(R Z3983 u84 84)⟩,⟨Z994,Z2257,Z3298,Z4107⟩,⟨Z1411,Z2415,Z3534,Z1411⟩⟩⟩,⟨⟨⟨Z158,Z1514,Z2486,Z3656⟩,⟨(R u91 Z525 91),Z1787,(R u37 Z2716 37),Z3884⟩,⟨Z772,Z2030,(R u121 Z2942 121),Z4010⟩,⟨Z1126,(R u101 Z2307 101),Z3333,(R Z4129 u126 126)⟩⟩,⟨⟨(R u7 Z306 7),Z1562,(R Z2589 u122 122),Z3735⟩,⟨(R Z595 u92 92),Z1853,Z2771,Z3948⟩,⟨Z801,(R u121 (R u73 Z2109 73) 121),(R (R Z3104 u92 92) u122 122),Z4062⟩,⟨Z1193,Z2344,Z3417,(R Z4145 u126 126)⟩⟩,⟨⟨(R u71 Z362 71),(R u91 Z1597 91),(R Z2642 u123 123),Z3791⟩,⟨Z657,(R u101 Z1889 101),Z2811,Z3968⟩,⟨(R Z889 u26 26),(R (R Z2195 u44 44) u59 59),Z3241,Z4079⟩,⟨(R Z1231 u84 84),Z2385,Z3477,Z4162⟩⟩,⟨⟨Z453,(R Z1657 u92 92),Z2662,Z3862⟩,⟨(R u7 Z720 7),(R u101 Z1939 101),Z2862,(R Z3989 u84 84)⟩,⟨Z1028,Z2261,Z3308,Z4111⟩,⟨Z1447,Z2432,Z3613,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z1494 u89 89),(R Z2459 u64 64),Z3618⟩,⟨(R u90 (R u73 Z472 73) 90),Z1726,Z2674,Z3873⟩,⟨(R u71 Z739 71),(R u37 (R u7 Z1974 7) 37),Z2887,(R Z3994 u84 84)⟩,⟨(R (R Z1075 u69 69) u81 81),Z2266,(R Z3316 u126 126),Z4116⟩⟩,⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R u90 Z1531 90),(R (R Z2537 u81 81) u97 97),Z3665⟩,⟨Z546,(R (R Z1814 u67 67) u97 97),(R u101 Z2740 101),Z3921⟩,⟨Z777,Z2051,(R u58 (R u57 Z2951 57) 58),(R Z4015 u126 126)⟩,⟨(R u71 Z1161 71),(R u101 Z2320 101),Z3372,Z4134⟩⟩,⟨⟨(R u71 Z321 71),(R Z1578 u27 27),Z2600,Z3758⟩,⟨Z602,Z1865,Z2783,Z3953⟩,⟨Z810,Z2158,(R u121 Z3150 121),Z4068⟩,⟨Z1200,Z2362,Z3432,(R Z4151 u126 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1628 u64 64),Z2648,Z3826⟩,⟨Z675,(R u101 Z1901 101),Z2824,Z3974⟩,⟨Z924,(R Z2221 u123 123),(R Z3259 u123 123),Z4095⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2401,Z3510,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1499 u89 89),Z2468,Z3635⟩,⟨Z479,Z1750,Z2681,Z3877⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z2000 71) 101),Z2907,(R Z3998 u84 84)⟩,⟨Z1097,Z2270,Z3321,Z4121⟩⟩,⟨⟨Z261,(R u90 Z1538 90),Z2570,Z3708⟩,⟨(R Z569 u44 44),(R Z1839 u44 44),Z2753,Z3933⟩,⟨Z791,Z2058,(R (R (R Z3077 u44 44) u59 59) u64 64),Z4055⟩,⟨(R u71 Z1171 71),Z2330,Z3384,(R Z4138 u126 126)⟩⟩,⟨⟨(R u71 Z332 71),(R u91 Z1584 91),(R (R Z2618 u49 49) u59 59),Z3762⟩,⟨(R u73 Z631 73),Z1870,Z2795,Z3957⟩,⟨(R (R Z833 u25 25) u49 49),(R Z2168 u122 122),Z3231,Z4072⟩,⟨Z1212,Z2373,Z3437,Z4155⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),(R Z1632 u64 64),Z2653,Z3830⟩,⟨Z701,(R u37 Z1907 37),Z2839,(R Z3978 u126 126)⟩,⟨Z991,Z2252,Z3295,Z4104⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2411,Z3528,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1504,Z2476,Z3652⟩,⟨Z500,(R (R Z1761 u66 66) u97 97),Z2690,Z3881⟩,⟨Z768,Z2025,Z2911,Z4007⟩,⟨Z1113,(R u37 Z2291 37),Z3327,Z4126⟩⟩,⟨⟨Z288,Z1555,Z2583,Z3721⟩,⟨Z576,(R Z1844 u44 44),Z2766,Z3941⟩,⟨Z797,(R u121 (R u73 Z2100 73) 121),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4059⟩,⟨Z1182,Z2341,Z3390,Z4142⟩⟩,⟨⟨(R u7 Z341 7),Z1589,Z2627,Z3784⟩,⟨(R u73 Z644 73),(R u37 Z1880 37),Z2806,Z3961⟩,⟨Z876,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3236 u59 59) u64 64),Z4076⟩,⟨Z1228,(R Z2381 u126 126),Z3449,Z4159⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1642,Z2657,Z3858⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),Z2855,(R Z3984 u84 84)⟩,⟨Z995,Z2258,Z3299,Z4108⟩,⟨Z1412,Z2420,Z3589,Z1412⟩⟩⟩,⟨⟨⟨Z159,Z1515,Z2487,Z3658⟩,⟨(R u91 Z529 91),Z1788,(R (R Z2722 u49 49) u61 61),Z3885⟩,⟨Z773,Z2031,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4011⟩,⟨Z1128,(R u101 Z2310 101),Z3335,Z4130⟩⟩,⟨⟨(R u7 Z315 7),Z1563,(R Z2591 u122 122),Z3741⟩,⟨(R Z596 u92 92),Z1858,Z2772,Z3949⟩,⟨Z802,Z2117,(R u121 Z3142 121),(R Z4063 u126 126)⟩,⟨Z1194,Z2345,Z3424,Z4147⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1598 91),(R Z2644 u123 123),Z3792⟩,⟨Z659,(R u101 Z1891 101),Z2813,Z3970⟩,⟨(R u90 Z908 90),Z2203,Z3246,Z4082⟩,⟨(R u90 Z1331 90),Z2388,Z3488,(R Z4163 u126 126)⟩⟩,⟨⟨Z455,(R Z1658 u92 92),Z2663,Z3863⟩,⟨(R u7 Z722 7),Z1958,(R Z2880 u64 64),(R Z3990 u84 84)⟩,⟨Z1032,Z2262,Z3309,(R Z4112 u126 126)⟩,⟨Z1461,Z2435,Z3614,Z1461⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z1495 u89 89),(R (R Z2460 u44 44) u64 64),Z3619⟩,⟨(R u73 Z473 73),Z1734,Z2675,Z3874⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z1988 71) 101),Z2892,(R Z3995 u84 84)⟩,⟨Z1076,Z2267,Z3317,Z4117⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u90 Z1532 90),Z2541,Z3670⟩,⟨Z548,(R (R Z1817 u67 67) u97 97),(R u101 Z2742 101),Z3923⟩,⟨Z778,Z2054,(R u58 (R u57 Z2952 57) 58),Z4016⟩,⟨(R u71 Z1163 71),(R u101 Z2322 101),Z3373,Z4135⟩⟩,⟨⟨(R u71 Z322 71),(R u91 Z1580 91),Z2613,Z3759⟩,⟨Z609,Z1867,Z2786,Z3954⟩,⟨(R u1 Z814 1),(R Z2164 u122 122),(R Z3155 u126 126),Z4069⟩,⟨Z1201,Z2366,Z3433,Z4152⟩⟩,⟨⟨Z386,(R Z1629 u64 64),Z2650,Z3827⟩,⟨Z678,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2833,Z3975⟩,⟨(R Z943 u27 27),(R Z2222 u123 123),(R Z3260 u123 123),Z4097⟩,⟨(R u91 Z1384 91),Z2404,Z3512,(R u91 Z1384 91)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1500,Z2473,Z3644⟩,⟨(R u90 Z482 90),Z1752,Z2684,Z3878⟩,⟨Z758,Z2011,Z2908,Z4001⟩,⟨Z1098,Z2271,Z3322,Z4123⟩⟩,⟨⟨Z264,(R u90 Z1543 90),Z2571,Z3716⟩,⟨(R Z570 u44 44),(R Z1840 u44 44),Z2757,(R Z3935 u126 126)⟩,⟨Z794,Z2059,Z3095,Z4056⟩,⟨(R u71 Z1172 71),Z2332,Z3385,Z4139⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R u91 Z1585 91),(R Z2619 u59 59),Z3763⟩,⟨(R u73 Z632 73),(R u37 Z1873 37),Z2798,(R Z3958 u126 126)⟩,⟨Z864,(R Z2169 u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4073⟩,⟨Z1217,(R Z2378 u126 126),Z3439,(R Z4156 u126 126)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1634,Z2654,Z3831⟩,⟨Z703,(R u37 Z1908 37),Z2841,Z3979⟩,⟨Z992,Z2253,Z3296,Z4105⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),Z2412,Z3530,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z141,Z1509,Z2479,Z3653⟩,⟨(R (R Z519 u9 9) u27 27),Z1765,(R Z2696 u84 84),Z3882⟩,⟨Z770,Z2028,(R u121 Z2939 121),Z4008⟩,⟨Z1119,(R (R Z2299 u41 41) u61 61),Z3328,Z4127⟩⟩,⟨⟨Z293,Z1556,Z2586,Z3722⟩,⟨Z579,Z1846,Z2767,Z3944⟩,⟨Z799,(R u121 Z2102 121),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4060⟩,⟨Z1183,Z2342,Z3397,Z4143⟩⟩,⟨⟨Z360,(R u91 Z1592 91),Z2630,Z3787⟩,⟨(R Z649 u69 69),(R u37 Z1885 37),Z2807,Z3964⟩,⟨Z877,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3239,(R Z4077 u126 126)⟩,⟨(R Z1229 u84 84),Z2382,Z3452,(R Z4160 u126 126)⟩⟩,⟨⟨Z440,(R Z1654 u92 92),Z2659,Z3860⟩,⟨(R u7 Z716 7),(R u101 Z1936 101),Z2856,(R Z3987 u84 84)⟩,⟨Z996,Z2259,Z3300,Z4109⟩,⟨Z1413,Z2424,Z3610,Z1413⟩⟩⟩,⟨⟨⟨Z160,Z1516,(R u121 Z2516 121),Z3660⟩,⟨(R u91 (R u73 Z531 73) 91),Z1791,(R u101 Z2729 101),Z3886⟩,⟨Z774,Z2034,(R u58 (R u57 Z2947 57) 58),Z4012⟩,⟨(R u7 Z1135 7),(R u101 Z2311 101),Z3337,Z4131⟩⟩,⟨⟨(R u7 Z316 7),Z1568,(R Z2592 u122 122),Z3754⟩,⟨(R Z597 u92 92),Z1859,Z2773,Z3950⟩,⟨Z804,Z2135,(R u121 Z3143 121),Z4064⟩,⟨Z1195,Z2348,Z3425,Z4148⟩⟩,⟨⟨(R u71 Z366 71),Z1603,(R Z2645 u123 123),Z3805⟩,⟨Z664,(R u101 Z1892 101),Z2815,Z3971⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R Z2217 u123 123),Z3247,Z4085⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2389,Z3495,Z4164⟩⟩,⟨⟨(R (R Z465 u9 9) u26 26),(R u37 (R u1 Z1666 1) 37),Z2665,Z3864⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1962 7) 37),(R Z2881 u64 64),(R Z3991 u84 84)⟩,⟨Z1051,Z2263,Z3310,Z4113⟩,⟨(R (R Z1469 u25 25) u61 61),Z2437,Z3615,(R (R Z1469 u25 25) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
