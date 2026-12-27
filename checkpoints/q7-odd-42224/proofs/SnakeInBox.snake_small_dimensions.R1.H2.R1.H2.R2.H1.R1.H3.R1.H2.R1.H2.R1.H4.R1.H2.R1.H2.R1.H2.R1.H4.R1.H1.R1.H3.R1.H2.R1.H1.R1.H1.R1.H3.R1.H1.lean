import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2292608 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 6376087579) (lf 100067101294636) (lf 17314234372)) (node (lf 6509830175) (lf 69826572574827) (lf 6509830175) (lf 6509830175)) (node (lf 4094124077) (lf 1157564759124345056) (lf 4094124077) (lf 4094124077)) (node (lf 15906480325) (lf 3506533) (lf 15906480325) (lf 15906480325))) (node (node (lf 46730922074131) (lf 139103053717661) (lf 138552693194836) (lf 46730922074131)) (node (lf 26941055082509) (lf 1666398940255895602) (lf 26941055082509) (lf 26941055082509)) (node (lf 139100905971869) (lf 3408153) (lf 139100905971869) (lf 139100905971869)) (node (lf 1744981) (lf 3408249) (lf 1744981) (lf 1744981))) (node (node (lf 100066162573463) (lf 12986944727638820388896) (lf 100066162573463) (lf 100066162573463)) (node (lf 132503030849709) (lf 8523833403) (lf 132503030849709) (lf 132503030849709)) (node (lf 516157) (lf 3375425) (lf 516157) (lf 516157)) (node (lf 118761685827734) (lf 3441023) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 10404368998033204142098) (lf 16108036296) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1499286) (lf 14093884496544902398014) (lf 1499286) (lf 1499286)) (node (lf 1638599) (lf 3359063) (lf 1638599) (lf 1638599)) (node (lf 136903762043093) (lf 117658213859356) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 110511187435657) (lf 14967070875) (lf 116560312827956) (lf 110511187435657)) (node (lf 6509830161) (lf 8523735147) (lf 6509830161) (lf 6509830161)) (node (lf 4094074909) (lf 3293443) (lf 4094074909) (lf 4094074909)) (node (lf 62128917192781) (lf 3506535) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 46732801187861) (lf 69825498701915) (lf 138552827412566) (lf 46732801187861)) (node (lf 1433647) (lf 974935) (lf 1433647) (lf 1433647)) (node (lf 8523341883) (lf 3391773) (lf 8523341883) (lf 8523341883)) (node (lf 12544200349672429617172) (lf 3187075) (lf 12544200349672429617172) (lf 12544200349672429617172))) (node (node (lf 2214797335) (lf 195720318353444) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 1711436586065690684) (lf 3959840787) (lf 3959840787)) (node (lf 499745) (lf 3547567) (lf 499745) (lf 499745)) (node (lf 66526426882133) (lf 85772107743256) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 119857371906203) (lf 7315742765) (lf 119857371906203) (lf 119857371906203)) (node (lf 434201) (lf 140754603065566) (lf 434201) (lf 434201)) (node (lf 44535120437257) (lf 3359067) (lf 44535120437257) (lf 44535120437257)) (node (lf 119311441666201) (lf 1409068) (lf 119311441666201) (lf 119311441666201)))) (node (node (node (lf 112711552966797) (lf 51133398294557) (lf 116561655005256) (lf 112711552966797)) (node (lf 3020201989) (lf 13577312605488510992464) (lf 3020201989) (lf 3020201989)) (node (lf 103916399665325) (lf 3547567) (lf 103916399665325) (lf 103916399665325)) (node (lf 12396716465226405969936) (lf 3457393) (lf 12396716465226405969936) (lf 12396716465226405969936))) (node (node (lf 117110136348821) (lf 140202699612375) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 140754200363224) (lf 7449600047) (lf 7449600047)) (node (lf 69823216705567) (lf 3309861) (lf 69823216705567) (lf 69823216705567)) (node (lf 1761367) (lf 3416479) (lf 1761367) (lf 1761367))) (node (node (lf 84122774184073) (lf 1908841) (lf 84122774184073) (lf 84122774184073)) (node (lf 1540277) (lf 140754468831452) (lf 1540277) (lf 1540277)) (node (lf 5704851525) (lf 3342667) (lf 5704851525) (lf 5704851525)) (node (lf 53332287348761) (lf 109961363914776) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 4228112407) (lf 68727060930605) (lf 4228112407) (lf 4228112407)) (node (lf 94905178124558541550665770) (lf 141304359002361) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7969930299079227113608) (lf 3440993) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 119311307448473) (lf 1638472) (lf 119311307448473) (lf 119311307448473)))) (node (node (node (lf 5436219409) (lf 68725987057693) (lf 138551887888456) (lf 5436219409)) (node (lf 161631833538599) (lf 1007735) (lf 161631833538599) (lf 161631833538599)) (node (lf 139100906021037) (lf 3244303) (lf 139100906021037) (lf 139100906021037)) (node (lf 6107603027) (lf 3359091) (lf 6107603027) (lf 6107603027))) (node (node (lf 47830836387863) (lf 12986944728738600517712) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583703087) (lf 140754200363224) (lf 7583703087) (lf 7583703087)) (node (lf 140200551866543) (lf 3195179) (lf 140200551866543) (lf 140200551866543)) (node (lf 103367511432038939215052822) (lf 3539325) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 972865490711117960) (lf 7584161865) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3691307031) (lf 1153060608667254972) (lf 3691307031) (lf 3691307031)) (node (lf 13691846853) (lf 3424597) (lf 13691846853) (lf 13691846853)) (node (lf 53332287332377) (lf 136349643374616) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 12819095707) (lf 139104396091565) (lf 12819095707) (lf 12819095707)) (node (lf 12617998490) (lf 141304224751857) (lf 12617998490) (lf 12617998490)) (node (lf 5436448837) (lf 3375461) (lf 5436448837) (lf 5436448837)) (node (lf 136904298930329) (lf 1966192) (lf 136904298930329) (lf 136904298930329))))) (node (node (node (node (lf 2483101701) (lf 104576584825608357357961242) (lf 116559775957036) (lf 2483101701)) (node (lf 2214830105) (lf 8523751535) (lf 2214830105) (lf 2214830105)) (node (lf 4094124061) (lf 3195139) (lf 4094124061) (lf 4094124061)) (node (lf 15906611405) (lf 3359079) (lf 15906611405) (lf 15906611405))) (node (node (lf 46731190509587) (lf 9298167940976811278492) (lf 139652204838996) (lf 46731190509587)) (node (lf 59926403915789) (lf 991351) (lf 59926403915789) (lf 59926403915789)) (node (lf 139100905906333) (lf 3522841) (lf 139100905906333) (lf 139100905906333)) (node (lf 12544200349672429731908) (lf 3424633) (lf 12544200349672429731908) (lf 12544200349672429731908))) (node (node (lf 117658348617879) (lf 9445746397716005191888) (lf 117658348617879) (lf 117658348617879)) (node (lf 132503030833297) (lf 8255135803) (lf 132503030833297) (lf 132503030833297)) (node (lf 516145) (lf 3408193) (lf 516145) (lf 516145)) (node (lf 1777753) (lf 3473791) (lf 1777753) (lf 1777753))) (node (node (lf 10404369013426501148690) (lf 7315742763) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 450613) (lf 14093884496544365527102) (lf 450613) (lf 450613)) (node (lf 1753287) (lf 3408215) (lf 1753287) (lf 1753287)) (node (lf 119311441764505) (lf 123155772080156) (lf 119311441764505) (lf 119311441764505)))) (node (node (node (lf 24740957921293) (lf 122060556427418) (lf 136351522422836) (lf 24740957921293)) (node (lf 88521357631641) (lf 8523735087) (lf 88521357631641) (lf 88521357631641)) (node (lf 8389107765) (lf 3326211) (lf 8389107765) (lf 8389107765)) (node (lf 62128917192777) (lf 3285391) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 99516339658901) (lf 69825498701911) (lf 138555109113976) (lf 99516339658901)) (node (lf 3288719403) (lf 974903) (lf 3288719403) (lf 3288719403)) (node (lf 8523341879) (lf 3440925) (lf 8523341879) (lf 8523341879)) (node (lf 120960776315076) (lf 3219847) (lf 120960776315076) (lf 120960776315076))) (node (node (lf 2214797333) (lf 195720049623076) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 1711436586065559612) (lf 1482805) (lf 1482805)) (node (lf 1441185969645944864) (lf 3342663) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 48934106603545) (lf 1245208) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 1286173) (lf 8389533805) (lf 1286173) (lf 1286173)) (node (lf 991285) (lf 140754603065534) (lf 991285) (lf 991285)) (node (lf 48933703852041) (lf 3318163) (lf 48933703852041) (lf 48933703852041)) (node (lf 136903762043033) (lf 1474612) (lf 136903762043033) (lf 136903762043033)))) (node (node (node (lf 148437157003280) (lf 53332555767885) (lf 117661166649416) (lf 148437157003280)) (node (lf 3557072901) (lf 13577312605488510992432) (lf 3557072901) (lf 3557072901)) (node (lf 103916399665309) (lf 3244301) (lf 103916399665309) (lf 103916399665309)) (node (lf 132506252353737) (lf 3482023) (lf 132506252353737) (lf 132506252353737))) (node (node (lf 116558702772373) (lf 1008928926708973726) (lf 116558702772373) (lf 116558702772373)) (node (lf 16040583343) (lf 17181909224) (lf 16040583343) (lf 16040583343)) (node (lf 105015911309487) (lf 3211559) (lf 105015911309487) (lf 105015911309487)) (node (lf 103367511432038939215151174) (lf 3441021) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 7969714099905612644488) (lf 925801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12617949332) (lf 140754468831420) (lf 12617949332) (lf 12617949332)) (node (lf 5704884293) (lf 3178833) (lf 5704884293) (lf 5704884293)) (node (lf 48934106505241) (lf 117657945423896) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 86441664369572614550798358) (lf 8389501005) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124558541550665754) (lf 141304359002353) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 181426532859980) (lf 3473761) (lf 181426532859980) (lf 181426532859980)) (node (lf 136903762026649) (lf 1736788) (lf 136903762026649) (lf 136903762026649)))) (node (node (node (lf 1812111379) (lf 68725718556701) (lf 117661971955796) (lf 1812111379)) (node (lf 58827831877675) (lf 974931) (lf 58827831877675) (lf 58827831877675)) (node (lf 139100906021021) (lf 3260687) (lf 139100906021021) (lf 139100906021021)) (node (lf 5704933395) (lf 3391859) (lf 5704933395) (lf 5704933395))) (node (node (lf 10256777044239291965458) (lf 12986944728738600517664) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3288702993) (lf 8523849851) (lf 3288702993) (lf 3288702993)) (node (lf 140200551833775) (lf 3359035) (lf 140200551833775) (lf 140200551833775)) (node (lf 122610110881943) (lf 3359103) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 32437673631771) (lf 8121032777) (lf 32437673631771) (lf 32437673631771)) (node (lf 12752183446) (lf 2089087) (lf 12752183446) (lf 12752183446)) (node (lf 1630279) (lf 3473749) (lf 1630279) (lf 1630279)) (node (lf 66526426865737) (lf 138548666662936) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 14966579355) (lf 139104127393965) (lf 14966579355) (lf 14966579355)) (node (lf 12752216218) (lf 141304224751841) (lf 12752216218) (lf 12752216218)) (node (lf 6241787981) (lf 3391845) (lf 6241787981) (lf 6241787981)) (node (lf 136903761928345) (lf 2031736) (lf 136903761928345) (lf 136903761928345))))) (node (node (node (node (lf 4630683653) (lf 14967087323) (lf 100067638165556) (lf 4630683653)) (node (lf 6509830173) (lf 7584210991) (lf 6509830173) (lf 6509830173)) (node (lf 8389107771) (lf 3227907) (lf 8389107771) (lf 8389107771)) (node (lf 1712209) (lf 3424615) (lf 1712209) (lf 1712209))) (node (node (lf 46731190542357) (lf 1826911) (lf 123159664394326) (lf 46731190542357)) (node (lf 103365905588364) (lf 1040503) (lf 103365905588364) (lf 103365905588364)) (node (lf 1135011022429847708) (lf 3277083) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12544200349672429731860) (lf 3449251) (lf 12544200349672429731860) (lf 12544200349672429731860))) (node (node (lf 1253401) (lf 7046996005) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 2072701) (lf 3959857203) (lf 3959857203)) (node (lf 516129) (lf 3506497) (lf 516129) (lf 516129)) (node (lf 53332287348821) (lf 3506559) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 102815008792731) (lf 1941613) (lf 102815008792731) (lf 102815008792731)) (node (lf 450585) (lf 14093884494345342271550) (lf 450585) (lf 450585)) (node (lf 1646665) (lf 3424599) (lf 1646665) (lf 1646665)) (node (lf 136904298930391) (lf 136349911810076) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 24740957888517) (lf 1810525) (lf 102266795671606) (lf 24740957888517)) (node (lf 88521223381137) (lf 16108085422) (lf 88521223381137) (lf 88521223381137)) (node (lf 8389107757) (lf 3350935) (lf 8389107757) (lf 8389107757)) (node (lf 53331750363153) (lf 3375473) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 117108525703317) (lf 69825498701855) (lf 139654889193596) (lf 117108525703317)) (node (lf 7449485359) (lf 2039929) (lf 7449485359) (lf 7449485359)) (node (lf 8523341871) (lf 3522845) (lf 8523341871) (lf 8523341871)) (node (lf 120960776315028) (lf 3375485) (lf 120960776315028) (lf 120960776315028))) (node (node (lf 1677893641) (lf 1612353545167503430) (lf 1677893641) (lf 1677893641)) (node (lf 4094074917) (lf 1711436585126035516) (lf 4094074917) (lf 4094074917)) (node (lf 1613893) (lf 3195211) (lf 1613893) (lf 1613893)) (node (lf 53332287348809) (lf 94568200896536) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 85837127663781805736280084) (lf 7584194637) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 991257) (lf 140754602934462) (lf 991257) (lf 991257)) (node (lf 128106595147973) (lf 3375457) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904298930389) (lf 1490998) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 11678236816) (lf 68725987057749) (lf 123158724870216) (lf 11678236816)) (node (lf 1315079681447600132) (lf 13577312605488242360368) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 139100906021045) (lf 3162383) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709085524113) (lf 3506545) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 116560313417877) (lf 1144037465621479582) (lf 116560313417877) (lf 116560313417877)) (node (lf 1450033) (lf 17181909208) (lf 1450033) (lf 1450033)) (node (lf 105015911309471) (lf 3227943) (lf 105015911309471) (lf 105015911309471)) (node (lf 103367511432038939215151126) (lf 3473789) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 972861642219094152) (lf 991337) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1482900) (lf 140754468700348) (lf 1482900) (lf 1482900)) (node (lf 5704818693) (lf 3375445) (lf 5704818693) (lf 5704818693)) (node (lf 53332287332425) (lf 123155503644696) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 14966595743) (lf 8389500973) (lf 14966595743) (lf 14966595743)) (node (lf 12752224443) (lf 141304358969585) (lf 12752224443) (lf 12752224443)) (node (lf 1794253) (lf 3490145) (lf 1794253) (lf 1794253)) (node (lf 136904298930377) (lf 1753174) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 3422773267) (lf 139103053766813) (lf 123159530176596) (lf 3422773267)) (node (lf 1342130966160048171) (lf 1007699) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 103915996946589) (lf 3326223) (lf 103915996946589) (lf 103915996946589)) (node (lf 6107619411) (lf 3252619) (lf 6107619411) (lf 6107619411))) (node (node (lf 118209782161559) (lf 12986944728738600452128) (lf 118209782161559) (lf 118209782161559)) (node (lf 7583703085) (lf 8389615707) (lf 7583703085) (lf 7583703085)) (node (lf 140200551833759) (lf 3522875) (lf 140200551833759) (lf 140200551833759)) (node (lf 122060287959238) (lf 3383707) (lf 122060287959238) (lf 122060287959238))) (node (node (lf 32437539397651) (lf 7584161865) (lf 32437539397651) (lf 32437539397651)) (node (lf 1556663) (lf 14093884496544902529118) (lf 1556663) (lf 1556663)) (node (lf 5839069255) (lf 3490133) (lf 5839069255) (lf 5839069255)) (node (lf 66526426865689) (lf 139648178307096) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 12819095703) (lf 1957999) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 141304224686305) (lf 1548349) (lf 1548349)) (node (lf 5167947789) (lf 3424613) (lf 5167947789) (lf 5167947789)) (node (lf 8265118743802991411352) (lf 2064508) (lf 8265118743802991411352) (lf 8265118743802991411352))))) (node (node (node (node (lf 4630814725) (lf 14832853147) (lf 102266661453876) (lf 4630814725)) (node (lf 6509830169) (lf 69826572574767) (lf 6509830169) (lf 6509830169)) (node (lf 68723570860061) (lf 3252619) (lf 68723570860061) (lf 68723570860061)) (node (lf 53331750395977) (lf 3457383) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 46730922074117) (lf 53332690034775) (lf 136353804124246) (lf 46730922074117)) (node (lf 129754989961356) (lf 8523800663) (lf 129754989961356) (lf 129754989961356)) (node (lf 1564735) (lf 3326235) (lf 1564735) (lf 1564735)) (node (lf 12544182333624451366932) (lf 3506553) (lf 12544182333624451366932) (lf 12544182333624451366932))) (node (node (lf 1677910037) (lf 195720318353476) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 1711436586065690716) (lf 3959873587) (lf 3959873587)) (node (lf 499761) (lf 3522881) (lf 499761) (lf 499761)) (node (lf 48934106603593) (lf 3539327) (lf 48934106603593) (lf 48934106603593))) (node (node (lf 120409073885339) (lf 7584194667) (lf 120409073885339) (lf 120409073885339)) (node (lf 991287) (lf 141304358756543) (lf 991287) (lf 991287)) (node (lf 44535120453701) (lf 3490135) (lf 44535120453701) (lf 44535120453701)) (node (lf 136903762043081) (lf 138548935098396) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 9887797121270329483268) (lf 53332555816989) (lf 138550679928886) (lf 9887797121270329483268)) (node (lf 3557138469) (lf 62129722499121) (lf 3557138469) (lf 3557138469)) (node (lf 8389107741) (lf 3514795) (lf 8389107741) (lf 8389107741)) (node (lf 62128917192721) (lf 3408241) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 117110136316053) (lf 69825364451415) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 1693419988264484952) (lf 3154468903) (lf 3154468903)) (node (lf 8523341855) (lf 3490079) (lf 8523341855) (lf 8523341855)) (node (lf 118761551593620) (lf 3391869) (lf 118761551593620) (lf 118761551593620))) (node (node (lf 84628054144109948558278664) (lf 1612353545167503398) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 3557072917) (lf 141304224522429) (lf 3557072917) (lf 3557072917)) (node (lf 46734412161093) (lf 3244363) (lf 46734412161093) (lf 46734412161093)) (node (lf 66526963769431) (lf 100065759117336) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 85837127663781805736230924) (lf 7584194605) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1531963) (lf 140203706269886) (lf 1531963) (lf 1531963)) (node (lf 110514274869385) (lf 3408225) (lf 110514274869385) (lf 110514274869385)) (node (lf 136903762026697) (lf 1523770) (lf 136903762026697) (lf 136903762026697)))) (node (node (node (lf 5436088337) (lf 53332555767837) (lf 136352864600136) (lf 5436088337)) (node (lf 3691372583) (lf 13577312604388730732592) (lf 3691372583) (lf 3691372583)) (node (lf 103916399599773) (lf 3211535) (lf 103916399599773) (lf 103916399599773)) (node (lf 5839167571) (lf 3539313) (lf 5839167571) (lf 5839167571))) (node (node (lf 1237015) (lf 1843297) (lf 1237015) (lf 1237015)) (node (lf 3288719405) (lf 16712007896) (lf 3288719405) (lf 3288719405)) (node (lf 140200551866551) (lf 3326247) (lf 140200551866551) (lf 140200551866551)) (node (lf 103367511405016791359471638) (lf 3506557) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 972865490711134344) (lf 860233) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1499191) (lf 139104060407996) (lf 1499191) (lf 1499191)) (node (lf 117111747322053) (lf 3391829) (lf 117111747322053) (lf 117111747322053)) (node (lf 66526963769429) (lf 131951596797976) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10671579287) (lf 7315497005) (lf 10671579287) (lf 10671579287)) (node (lf 104466222637210) (lf 141304358969569) (lf 104466222637210) (lf 104466222637210)) (node (lf 1786060) (lf 3514795) (lf 1786060) (lf 1786060)) (node (lf 123709622395033) (lf 1835104) (lf 123709622395033) (lf 123709622395033)))) (node (node (node (lf 1220629) (lf 139103322218709) (lf 136353669906516) (lf 1220629)) (node (lf 1417261) (lf 679987) (lf 1417261) (lf 1417261)) (node (lf 139100905971885) (lf 3277079) (lf 139100905971885) (lf 139100905971885)) (node (lf 5839151123) (lf 3375481) (lf 5839151123) (lf 5839151123))) (node (node (lf 118209782210711) (lf 12986944728738332016672) (lf 118209782210711) (lf 118209782210711)) (node (lf 7583703057) (lf 8389615675) (lf 7583703057) (lf 7583703057)) (node (lf 1144019321196232862) (lf 3350935) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 122060287959190) (lf 3408255) (lf 122060287959190) (lf 122060287959190))) (node (node (lf 50031738724379) (lf 136905372803273) (lf 50031738724379) (lf 50031738724379)) (node (lf 12752183446) (lf 14093884496544902529086) (lf 12752183446) (lf 12752183446)) (node (lf 179226167279687) (lf 3539285) (lf 179226167279687) (lf 179226167279687)) (node (lf 53332287234073) (lf 1277980) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 14966579351) (lf 7584211051) (lf 14966579351) (lf 14966579351)) (node (lf 4094124085) (lf 141303956250849) (lf 4094124085) (lf 4094124085)) (node (lf 14832738501) (lf 3457381) (lf 14832738501) (lf 14832738501)) (node (lf 6376104027) (lf 2080894) (lf 6376104027) (lf 6376104027))))))
set_option maxRecDepth 524288 in
private def p2292608 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xad2226c24708ba068a155c0d3059e0ad214fc2f10569060622681ac82b306040ac4057853e0ba202ac105055500d602b8055011a00d2219c025043612540ff42c9817a09c40a58433059111160f081bc880f0bdc24943b180fe010a1afc02d03590cd60ac81aa864f0b94222829285bb049c06e42ab81fa042c0688406853f09f4126429786ae0ed41644263854e08ac16e406181e203cc1318061064e05ca13fc1cb095d08460ec849e840710c416541ff857e041c18e407d80fa06de07683ca836b09fc126413186c206da064c0c903360a8202fc19900be0844101819903fe0692054c2c1045a04c203ec3fd07f60ddc1f983cb097a0fac23c807d07f20be415982b504a2097c1f88151015204841ef81b506b60d5c23a41b58386069c0d4819707ea079410b83f681530be416a407d87de12f41f583f3079601f423583df010612f41f58335056a070c159825107960fcc23c81b507e20a5c1fb81e507ea065c14f83ff05aa0b4408f826507d202f40548151034d0a7e0cb812902a2069c1af8347029602f409f429787e2070c12883f30796021c0c582d5023e04841f483df017a085c1d88296836b0cd415a81c3056609440f381f507ea0fdc0cb8087036a0ffc16a82d1023e048413283e907be02f423780a986be0d6c1a383150556052a03ec3ef05f60bc41fb83ff03b206d403e83f105f60fdc17883ff03b20cd423c829f015111e600f802501a60e6e09083de853f0a7c0c5812903b2021c0a8825d09760f1c1df83c5068e0cec1a7837b06ea052c23c8487048e08fc05f80b904c60e6a19ac101027f114c1f440a982a2069c1aa843d097501f61f783ff01ae059412984bb05060a941e18309049a093c0af834b01ba038419a807d027e02a404c41b5832e12dc11582a7078a0c640da84bf806e038225ec0e9079511d623a8246897704a41de426784ce0922098c13105c1110e2218292807305cc01c830c85570a4c093827d05d500fe01f81c0825f04b409782aa8973085c243815106b60d5c125429788ea0a5a25bc2c102520ea2258c0dd01c201f4021449d810e020c1f1403f807e08d40de446f83b2009410b81a4883b0b041d443bd85820e721d8c39506ea09021d5c0d101aa048401943a9854e11ba1cec2a505060b7a158c25f05610e6e1098393845208b418b439183360692158c1e705610e1e21e82de86ef0da41f6436b817a0a5a1b4c0e507950d9e10c808500d90cfe09b80f4866f09ac1fc4207840e03e219ac33f066d0c9e19f832680030dac000432f873a0cd2181c3ab0605004e1d4801285430ec4150407386ee01ca18cc37706cd0c561c9839086130e4c1c34203877a080a150c39b0541080e1b4820280e70cbc0394013862a004a155c31900250006184800082cf07340b340978556025a1a4c2ff09390cf6258841c83bb077400943038606000219dc3490679030e1de833a8183030c0608014896b00fc06f44b3840a0bb21eac4950595059e11c816703650a5613e829487170a0c127431b85760b2a0eec38b0635075e0eb81dd07a912c60eb81c9084912be0cb81a4895b096c1f844ab827604f400a445b807a015a1aec35d08b60b32113c197036d06760ce8227036512a615d82e0894f0afc1a8c219059505ce1a88172894b0adc251c2b504be0c02250c49f074a0b2a24fc2150349127612f81f50571126e14e81a4893305441234497823a034224ac3a50349124e0f282b486ff0dfc1234461858e0dfe230837e864709ac164431186220c8a248c1fb0569123e0c58240891b00f40e0448b8052122610b848783aa121a22ac15108a9121e0a881a8890b07ac15a448383f20ad2240c03d01bd11fe01e80e088d311a41654361877a0d8223ec28304560a6223dc0bf031e0a5a172c2bb05910b8e0cb81b485330b9414c82e288f30b0407843a587660d661d2835888e300ac23840f781d60faa032c065026a03da148c283052111de09980f488eb0994168447381fa034a238c12101a50886016822088df08ac170446d8056034a09cc13901e911ae09082d488d310f41d64467842a0902194c13701bd088611081ac85b30ec41944279823e09e416c4181830205fc1684275857609d41644465853a0b2a231c2f9056511861c983b488bf07bc15b43a784aa092a187c35d055e0c3c1d3445d86fe0e4c1ad445b86ee0eda196c31106590e3e1c7837b87620dea22cc1fb056d115e0e48455832e069a19cc3ab0671114e08f80d086fb0e941be445183f607a421343bb8776052a227c43d06d901ee03d8068889b05fc0ac434d83c20ad218bc01302e60c5c1d5834c8897049c11282ec88930d141bac37706e9111e0f982b6875f08ec1d783b106dd1116218838e888710f41c6443981fa03421ddc43907750e161d283848883085c042823a887f0b3c069443d877a0eea1d1c3a5074501de03b8040887706d41e08365874a0d9221cc3bd06810e6615082cb07320ef41d6431d84360b2a186c013061a0c7221bc1eb082510d6187835c88670d0c218c3b1075d10be0f982b487070ef41c14313803e0352183c00100260c0c1d58316801f01bc036800f00ba0c4c182c001060e0c121abc39306fd0d1e1888346869f0ec41ab430b800205cc182839d069d0a16000830d0615025e04b8285049d083e10782270475107620d81cf0839) (ReplayFast.packedGroup 6 0x11fc03883f4814f0aec1fa822b07e6104410a80c080a7014c1fb407582f6083c18b405387f601d407580a700ea022402983ef07ea12dc0e783c10746095415740a787f601d405380eb805e03da053c3fb08fe05bc1fa83fd0456073c15d80f701a6059c07e81a707bd01d61fd80a700ea11fc1f980f700560fd41fe81e307bd029e1fd83f308fe0cf403a801f01ee11c41fa827b07bd01d603a847f014e03ac205841f0856061c21340eb87e611fc07b83f507fa11cc00940a781d6107c21580a7084d01d603a81c107f603dc238847f067a0fcc1f783df07ea0b040948085070d070605a840b02df02d407b407587f6032c07b4053807a07040b081bf035a06bc102816f046a01d402941f184b209320d9c2170836122a06dc43d06c206cc14e80db05c1078e087801282f30b7c1d28289072502261ff83f70112070c0bc83fb03d607ec0f983f507e20fcc115819702ba06cc1b283c1096e0fbc0b48439092905e604481c304720fcc0f181f1005e0fd425680d3045603f40bc84b707de045408983fd075e0f7a0bcc179078108e604481a104720ff423f8411020a043c1f7816707bd08e604481c308e20f7c042821708fe0fd4115819704760e241b6801f087a034c25b811507dd069e04284cc830f004c087843507c905a608a80d081130fdc1f580f7034e0ffc25383fb03e60fca040c2bb04560c6c0b48287076e02040448375062e061c11c44af82160eba253c1a107f611841fe81eb082112662308494834f03dc0e183fb07fe07ac0fd81f307ea06441f883f30456065c0ae82f903660acc1b1825102a20d3c1bd81a6892b10441fe4029842e00a4257448f86ea123a230c3eb02160ff222fc08104750d9e1b383ea886b00ac23944238456100e04282bb0432043c0b442e387ea08ac25b83bf078a10c418c82e3084209d4201441b86b20dc424743af810a0eba1c8c3f507e60f7c115839088230fd400983f28777065c1df83c5069e0c6426143af857613321c8c19707210ea621182a708350e460148388806b03ac01a429784d60a5a01ac03509a10dbe0168180866b08741ef403587f60dbc10f80cb097a0cd401a8160866b07ac2464035866a00f40f580df006a12aa19ac03d03d60cd4217435f841a0d7a02cc059038a07542094059883607342084009801201621c7c009002901660468058806b002401a436f854a0ffa1b3c0ff07dd036e09380da843b08740bb42e9829a0ba212bc25707e1087e15483f482b3087c0ac4331841a08f20acc159035505ee11d817b047d0cbe0ed82ae812b0cbc097400180020cc404a435d82ba06ca1a9c11d08d90cfe0a98246863f0eec1de427b832e08ac1c440e7806e06e2060c1490282131205ac11501a5029610a84610331019e1f680e707f5004608b8353022e00440608065067e019c08b80b50149030608b84d101a20faa05ac0b501820c7a053c10b0025019e03380a704f60ff21a9c12701e9029e0088117014d0c7e1fc838f07fd0ba60b1817085930aec1d4401180ce004213dc27b02ed0046008817683230fdc1f8819107e90b0e12983f884c71254169419187f20ba41ff4067822e019c07c402180420e420bcc3a3055d00ee0ee831f0075059e015835c8163097c22f4071838a10d200bc10d0591004e10a82bb05960eb421e8263038a0d840cb82a704560ecc1ac81a3076e0dd40b383a901620b8c038823b0472005c0bc801306a60a0c0c8428583b20dba02fc2c300bd05ae0e283ae809b05ac0264107820e129a0dac10f06cd066612b849882e706640cd8285069605cc0af81b4834f069c067824a89430fac02284bc88fb023c13784d282eb10f416e847c807f11140ba803e85d309641418384851b0634044824081670bb417480b30519010e09e80428937037c1d882ec88cf06bc0d6814d041a12820c0c181035d0dbe043846704220dba207c0e5081d11be1ac8313090d1196135829709a9011e0e8804688770b741c743a5854a04b414582de819b085406680cf059a0e9424f4389810a085c1c4438f857609ac2324047854e08ac023432784d60c9a124c38f04910d7608980d28097009410d835d0349012607e811507de12dc09483ba808f065c023804b009211bc24f427f828a05a213ac10d04e9011e0e8821504760db41b78361069e0b8c023827e886b065c154822b050610ea1c0c26b09aa0e041be84350766126a237c46f05c5135613584d384a609221c4c38904750e1e11582170989093e129824e82870aec152828305ca0c9c1d68143070d134607183ec899f086c13f44cd843205a21a8c2bb06a10e160ae82a7039a08ac1c2449b89360b1a265c03d03c60702264c1e1056d131e0f081ac88cb094c221421188620d3c10a846504211316170844f047501060f0804088870e741418442857b0bd41594287857a067414382ca89430dfc166428788620d8a02bc22500ad0a061438281062d0ebe0cb8215094105a61d782ca809b05a402681a887130e241b744c386ea059c0d144c184a60a94126438b84a60e2a19ac1bf05ce037a0bac175040a0cd225dc02f01a901fe0c5823e808307040de807f00810936141824c887703740708127006e10ec14c4475831611d224ac18305a911d60ea824087130d3c0d24385849a0e241c28319078206cc14e826288df0d3c1b1445d85f6)) (q (ReplayFast.packedGroup 6 0xbfc13040058796002c01d807500be00641fd83f107fa07dc23883df08fe0fd400282c100f1001612a83f1032e0724157839f074210f41a782df05c20e741448225045e0fe417e81930486083400681a3000a008c0a9830a80bf01d401d83cb012e026c1fe832f073e0e8423883df06f60d3c0ed8151074e0664229816901aa0fa41f7801f012209dc13482c100be0324185409b80760fea03ac3cb007601d204bc25b07f501d603a825507f501d615d807507660e8c1fd82af0392022623f83f480eb018c13a806080e3094c135804c80c7043c18e406187d20d4c1ef404d8576050c0a38442807700ec1e54047832e071c1ae403b803207e422e83fd003207e415b848305fe09441fc843b04d6051c0a14021861205740f8400b801604ac16e84d1080900761418253064d002e00580d102520fbc08a83fc8017025c0108141028a0074069802b00160f7a00ec097058a008404f801d024a009e01580d4803b044c1ef80210282051400580d4801b065c0e481a480170aec10d82cb07720cb400f806f00da0034005812f060a066c00e8398804304ac06882dd00e20444200401987ee0b6c030801907d5006e227807e8033006416d800907fa06841d5401985b601841f58019014a006401082db00120f640eb82150136035418d801f07660d641d181a9048a0aba00cc21505760b1416d8019042a0b1401082db0012026c009831b07a60edc04e837507a2075414680a70452006c1f78313042a0c6c1d6843d057604a40ea83b706ea0a341d983590352053c0bc401b842a026c18d83b706ea006c1d9835907720cb41a380ef01aa034400f81110226127c1e683c9033602140da806300de0c9405081dd025a052a010c2db034201d41fe82db00120f2c10a82bb05b60684054806100ea0fac00cc0e5010e076402380a7045a030402a82cb075a0ee41d983b7087a0d1c188835906ea0b7c0a58021048202b400c80b5009a00ec0278027060d0156086810f01120152060c0e507da011c0ec8087042a0aec16d81270252050406f83ef059600dc1dc83b3076e0c441ac8375048202d4026804f003e009406980bb82260f7a05ac3f5013a0fc2055c11101a102760f384a48137043c1e4810d00aa00441e6408181b60fba03ac3f7013a026c00481d9010e020408f811501520fbc16081290736009410b84c5045208ac1f48075004a0454162807d07ea0fe416784630562094425c83f08103034404e407582060b040ec8087042e02f40a5834106860d1421e82d906ea01bc040800b00e9022604483de8153026c052c0ed07f5027603083ea813700241e54097824e04ac06e83ce80eb0b7c03a82e08103084c0c4824080eb08b41404061897a002600483fe80b70974137818b06d5006e116845e80130fdc00d80810012027402d83ed07fa04ac15d84d107d600bc03083df0432043c03a83f508d20b2203ac4c7035e12940bf816100ea088a030c01b00b60274040806080eb08142224061894a0dba02dc09d0036020400483ed025613441f58061012e0fd41f7822b058212dc06383c7078a0d1c19d837504420f7c0428103029603c4079805b027e02ac04280bd013602ec1fc807505f2073415c825f07e1025e01780b480d303d403480f880c300bc15a843f098d006e04e808100120fb41f9801b042e13441f5806107fa043c1a883b3094a01ce23783f080c304ac06083f900c2089411583f502d20fbc1de83c3061213040ad81bc80c30fcc06083f9042e02140958061038a075415b825105060a641e283c306ea0c2411e84c1049e057c1a58097031e0364186807300b601e60b483ee80c3085c04284c5053a035a00dc00907da04ac1f9809d01020f7c03c83fd0576085426883eb02ce0fbc02a80c705960eb41d984a5018610f41ac83f101e612a405480a5090e080400d827300c101e61ef807908e20faa03cc00909a101a603c806881b7045407a40c185f20ad2053c2bb014e050413f40a7857612a426283bf0292080a040c0c107ee029c0e1800907da0fcc1ef812b042e021403381eb03f60e441fa83f107d608ac0cb8081098a0ff406bc2c107120fbc00f80b4814f029c060c1f3013902be07b83fa814f0fdc00484d1013a07ac0e180a707d611c41fe409d8012019a044c01107d10206115821507760b22038c12b0252103202cc0370261002600483fe80a702140d9400987ee014c0448009056e0ad4038830104be05842468059005e060202cc059013a0fd411583df0806108420c8217010211bc1b8409d80b211b40b3811d07de12fc171407180a602240048071005e0aac0d64081838a1102032c3ad06c2039c06d400980a60224060842f088e094400483010162058426583eb07fa11841fa83f1045607341c2815d095e0a24145808106be0f7a004c053018210bc17c83f908fe0fd41f5844704a2035c141800907de0d9c1608129018a10741e383bf07860cec1bd82a1061203c423e819f049e02bc04c833306720c0c04e809304cd00260298447085e0be4044847f03220fd411583f904a200240ba83df06820db41bc838d010a042423e83e9023211dc07a8127026a052c1c780650522091c0c282e880cb0994147833105ad0026016811b00ca002407a81330029030603880530112126415b848d09460582038c05301120ad417c83f907e6) (ReplayFast.packedGroup 6 0x12c407e807307de025401f83c90432015a008c087008a0124043804500f6034402f8011008a0fcc00183db0792086c15a82b30386012c021825107a60f44023c19702a2011a043c2ad010d025e09183e880ef027c092407382220fa2036c11707d1011e0d1804706a901961cb8395068e0dd4032405d80ee01ca008c11f07d1001e0cc804706f100061f4809f00aa0bd41fc83df07fa00441f780cb013e083406a801f010a0afc0828323077201fc232832d000e000402e806c802304441038010812b103c1ed4057855a0f6c1e483d1000a0afc04283dd05960bd41eb848f076d011e154815d06c20e0c02b804681230ab41788087800a0ffa041c4ab01b9018e0a8815300c500f61c7803c80ff094c13582bf052e091a027c04f008a0ad2034c451086e105a029c1d500a50196042814b089601fa006c00d08ae085c0a6806900ca05c203ec02b092e000c1e6404980920ad203dc04f056900ee154803a80ef07cc2584073846e07f2034c1f707ed01960ca83f6809f07e41fb404b83ca0fda024c1ed07ed011617b83f6808707d41fb4011802201a2011c21504ba05441358043053a008a021c15103aa0854226403d83d2116a01cc2f305a100de0d5815702ed009601e832880470dfc163401d888e0944233401b83e60a7a00cc1e10355005e00d80fa802708c403b801680130afc1f7400380120ffc00180fd01da00fc25080130206043c1f783fd026e0192009c01307de0414080813f07f9004e09b8012802f08c40df400380120ffc0528045002e00fc250800307ea072c00c81a1003a008c1fe82f1009202cc039813d0466081403e4023814a005c01f84a100060fd40e5801907f2065c01c401d808a00fc0708037043e0fd40e582f7056a07d41f8815d044e0d8c1a7807b00860ff200cc0810039000e05280170106009401f84a100460fe420383f701d2038401b800307fa0bc405981bb053d000e10b81d9004a020c00c828504220d0c190814b009e02f4147804b0702066c00180008047101c1fb821705ea0ac415e802307e209441f7848902a211bc1ad83b306560d5c037824b048e028c06883e9023e041c1fe407b804a133a021c043009100e6219804b07de09c40054017803200e405282f105ee128417a83fd07be0fdc02a807b07f2021c1f782bf002d00e601c83fd094202441ef40398032025405284a107be0fdc02a807b010e0fbc15f80170071025601f80a509420ad424981c303ea0072039c13700e50246090846b04c60872040c25f057901ee08980d0804704dc0114079826e0372039c2f105da0ec4194406587f60bc416a84b304c605da024c2f1093500e61fb83f9042a0af4165825f00e60eca00ec3f507e2087c00e402381be0bb40dd82b48037082403d401985ba00fa009c0bb01e9002e05583e8801303b4002c3fb000a002406884a0800b0064009811507de002c0048121093a047c002802303ce0adc12f83e907be006c1fc40238122004c0058005001212841fa83f7023e021c05883e90092008605e83f88027002c00282db0042002c07e800502ca0b6c05a83fd07e6004c1fb402183de1292005c005001607d422e400b800a0d2407e800b07f9006e05e8020800b00141fd401989420022002c023000a01d41f9801905f20d3200cc2610991001603c8023001202541f784a107e20b04002806500320be41fa83f7054e021c11584b7098a0f1c1e2820d068e0c641ba8279047e05ec1f4818d0202052c05b825702ba0e140ce81b9051200e200cc00500ca0fd41fc83f7045612dc043801a800b020400c8004812b05a42504079804601e4004408185f607b40ac407980f2128203bc0770415008e01183fa80cb020420a808103a2104a011c00901d20ff40118009007f03941f640238122008c03283f0804705840f082db004600fa032c0910012025404b83eb0102026c15283f507be0574115806500a9026e1f1809980620352032c06504e9025e004808107ee108c1fa409583da008a01fc1e1007d02060ef81d30849006616d8075075100260048081015d002604083cb012a0fac00c803505b6002421782fb07f9006604083cb012a0fac01a82db0012006417f842e80330fac085803500320fe204ac095006a001600283f2812b020403a8408812301d41f9408180ea0f2c25d83f280f3049c094808080eb0a940024071842e02140a5844908e9018e0cb8062805307140144063853605ca030c1830669011e154804680b309b419f401d862600ea00cc28304d60aec172801d075a02fc05c8383087a0e2c16f812b0031015624b83e88033025404c4005800a03b400c83fa804304a4081831e8033001407483eb0032001407283ed004211740fa81c305f6124c23c83f507e200ee0cb815d08aa0d5402c80e08043001400c83fd01ca0fb4022802105fe124c258402180aa002e1fc83370586050a002c005001600ec026802100cd013626883ea804300640fc802107e20d241fc845d00e20ff2010c01903f200841fa849308ba0adc17f83fd04a20fe415d804d04e20e741df843100c6018202fc11d07d1008600c81f90906117417f83fd07f20aec010403b86d20f3a002c005015e00641e581f908ba0ff4005803b015e0fc41a4807107f100ee002803b079500861ce8021078500ee0b280af003207e4011c2b7056a))) (q (q (ReplayFast.packedGroup 5 0x7c1d9837d00460fd40e28197019a005a011c481004600cc01e402780020132011c03109690086010800d07f5008600083eb01d2009c1e5400980120fe200ac035006e00540108022800b0034002401b87e6006c25e4039812e0f7a01bc08b07bd00d604683de806704ec1ff4031827a0ffa017c13707fd00b617883fe8057041403f4027809e021a00dc01b010d00960128086804704e41ff402180da0f7a00bc3f909aa0ff2008c3f907fa0fcc01183f08007001c1fc400181a2000c1f9800d07f6001c00083f9000a00841ff801107fa0484178829f07be01240e181ef07e2016c1ff80fd00c9004600183f309760b1400683fb000a0ffc000800307e60ddc04c807900ed000e006801107f6001400183ff009e0f2a008c3fb0002001c1fc801107fa09c407e8215059a0ed418a802b07e2000c01083cb08b20944149827d002e009c1ef401787f600141ff80070002008407e83fd07f209c416683b9068e01ac04280770296049c00b82ee805700441fe83fb000e008c1fc401187f6001c1fc8001034203f4090801100ea0f7c1f8800300420ffc1e582f100f60acc0428217031601c41288475024e0dcc17583150529007e10a82cc80230fcc03a800307fe0f2c1788490801b0ab403381b7011206c40b182ad015e06dc016802f07e60724033807507fe020c01583df003e0044151825500620fc4187800c8063072401d402d855a03540574011855a019c05781b701c2014406a400b805a0f7a004c25d07e1001e04382f500160af412882b503d6070c008808100120fd41f88047000e083410a826500720ff200cc0ff018a00d415f82150731004600582f5085e0fca005c3cb0016000c1f9400b85ea0ddc04080090016017415a400b85ea0d32004c2f500f60f2c001804907e5000600083f30006035403e83cb0032121415a81fb027e070c018800907e200041f98011042a002c1f781ff08de0eca018c019055a0014159825100020fcc00883e7085a10a420c8217008d0026000801907e6004410a800301aa007c1e48485056a0f840e181970872002c00483d48033006404883fd010e0bd41fc800107e60ab400583ef057e10e419183b5062a0ecc1be83b9065a09ac06a802b003e004410a816b004601a415b825100b211ec03f815507be0214007401981aa000402a8032802705540314001855a00141ff8001085e0d34258837680030044178800101aa00bc01881e10032004c06e82b705ce11140b68160802707840208161002600da018c01105e2000406a802f05ea00c40d5814d01a212c407e807307de025401f807f07ad00c6017803105e200440e181ef01a2) (ReplayFast.packedGroup 3 0x4601c82d300c20b52005c00b001f03a400083ea801700441e584bb001a0fac230802107fa0f2c00883fb000e0cdc0058219059a0ecc1be8447002a0fbc009808f07fa001c19b800308c2086416683b5062a094423d83b306fa0ee4196808507d6004c04980cf005601bc0be800e802b0fac07183ed005e0372005c01107f60f2c0f9800b07fa001c19b84610039004e003801680230fcc00883cb004e00041fe802101ee0fac23083fb000e000c19b801f075a0ecc1c1835906fa11f4009801507dd004e161802b0026006200ac025002a00a41fa401187e60084013800d07fa0f2c1fd800700020fac008833708c2)) (q (ReplayFast.packedGroup 1 0x2c01083fb000e00041f58003005a0044047826f09220fc4004824900b500461fd800107d60f2c0058021003600b4008800300020fac029849107e1) (ReplayFast.packedGroup 0 0x14007800d0796))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292608 : (runProg 5 (evenMask 217) (s2292608,get4 s2292608 0) p2292608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h58 h64 h66 h73 h84 h96 h113
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u32 := (R (R (R Z3984 u20 20) u84 84) u96 96)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z3993 u20 20) u84 84) u114 114)
  have u51 := (R (R (R Z3994 u20 20) u84 84) u115 115)
  have good : Claims4 f s2292608 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u37 Z2291 37),Z4000,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R u32 Z768 32),Z2808,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u32 Z1502 32),(R Z3314 u96 96),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u101 Z1937 101),Z3782,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z444,Z2374,Z4138,Z444⟩,⟨Z1088,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z1088,Z1088⟩,⟨Z1545,Z3433,Z1545,Z1545⟩,⟨Z2117,Z3859,Z2117,Z2117⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z2461 u64 64),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨Z1212,(R u57 Z3118 57),Z1212,Z1212⟩,⟨(R u32 (R u28 Z1607 28) 32),Z3614,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R (R Z2220 u105 105) u123 123),Z3883,(R (R Z2220 u105 105) u123 123),(R (R Z2220 u105 105) u123 123)⟩⟩,⟨⟨(R Z621 u5 5),(R (R (R Z2696 u84 84) u114 114) u115 115),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R Z3234 u64 64),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3716,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩,⟨Z2252,Z3972,Z2252,Z2252⟩⟩⟩,⟨⟨⟨Z185,(R u101 Z2317 101),Z4025,Z185⟩,⟨(R u32 Z778 32),(R u51 Z2817 51),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1512 32),Z3325,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2025,Z3791,Z2025,Z2025⟩⟩,⟨⟨Z459,Z2385,Z4145,Z459⟩,⟨Z1129,(R u57 (R u51 Z3013 51) 57),Z1129,Z1129⟩,⟨(R u32 Z1557 32),Z3452,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2143 u58 58),Z3866,(R Z2143 u58 58),(R Z2143 u58 58)⟩⟩,⟨⟨(R u28 Z552 28),(R (R u50 (R Z2563 u49 49) 50) u58 58),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1254 57),(R (R Z3180 u58 58) u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z3620,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2226,Z3939,Z2226,Z2226⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R u50 Z2760 50),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z3258 u123 123) u125 125),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z1831,Z3733,Z1831,Z1831⟩,⟨Z2258,(R (R Z3980 u20 20) u84 84),Z2258,Z2258⟩⟩⟩,⟨⟨⟨Z293,Z2336,Z4105,Z293⟩,⟨(R u50 Z883 50),(R Z2880 u64 64),(R u50 Z883 50),(R u50 Z883 50)⟩,⟨Z1531,Z3339,Z1531,Z1531⟩,⟨(R Z2034 u39 39),Z3829,(R Z2034 u39 39),(R Z2034 u39 39)⟩⟩,⟨⟨Z485,Z2420,Z485,Z485⟩,⟨(R u7 Z1149 7),(R (R Z3099 u122 122) u123 123),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1569,Z3495,Z1569,Z1569⟩,⟨Z2170,Z3875,Z2170,Z2170⟩⟩,⟨⟨Z574,Z2647,Z574,Z574⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R Z3205 u122 122) u125 125),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u50 Z1726 50),Z3670,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨Z2230,Z3948,Z2230,Z2230⟩⟩,⟨⟨(R u7 Z722 7),Z2768,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1469,Z3291,Z1469,Z1469⟩,⟨Z1866,Z3760,Z1866,Z1866⟩,⟨Z2264,(R (R Z3987 u20 20) u84 84),Z2264,Z2264⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),Z2345,Z4112,(R u7 Z344 7)⟩,⟨(R (R (R Z938 u3 3) u17 17) u20 20),(R u57 Z2919 57),(R (R (R Z938 u3 3) u17 17) u20 20),(R (R (R Z938 u3 3) u17 17) u20 20)⟩,⟨Z1535,Z3385,Z1535,Z1535⟩,⟨(R u57 Z2070 57),Z3833,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩,⟨⟨Z500,(R Z2456 u64 64),Z500,Z500⟩,⟨(R u32 Z1191 32),(R (R Z3103 u92 92) u123 123),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1594,Z3519,Z1594,Z1594⟩,⟨Z2195,Z3879,Z2195,Z2195⟩⟩,⟨⟨(R Z598 u92 92),(R u51 Z2653 51),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1349 28),(R Z3210 u122 122),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z3710,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨Z2236,Z3957,Z2236,Z2236⟩⟩,⟨⟨(R u71 Z745 71),Z2794,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),Z3301,(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,⟨(R u37 Z1906 37),Z3775,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2268,(R (R Z3995 u20 20) u84 84),Z2268,Z2268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2299,Z4008,(R u1 Z38 1)⟩,⟨(R u32 Z770 32),(R u51 Z2811 51),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1503 32),Z3319,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u101 Z1939 101),Z3784,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z447,Z2379,Z4139,Z447⟩,⟨Z1095,(R u57 (R u51 Z3001 51) 57),Z1095,Z1095⟩,⟨Z1546,Z3439,Z1546,Z1546⟩,⟨(R Z2138 u58 58),Z3860,(R Z2138 u58 58),(R Z2138 u58 58)⟩⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z2482,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,⟨Z1224,(R u57 Z3124 57),Z1224,Z1224⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3615,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2223,Z3884,Z2223,Z2223⟩⟩,⟨⟨(R Z625 u5 5),(R u37 Z2710 37),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z3235 u64 64),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3718,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩,⟨Z2253,Z3973,Z2253,Z2253⟩⟩⟩,⟨⟨⟨Z261,(R (R Z2325 u105 105) u125 125),Z4031,Z261⟩,⟨Z785,(R u51 Z2824 51),Z785,Z785⟩,⟨(R u32 Z1513 32),Z3327,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2028,Z3823,Z2028,Z2028⟩⟩,⟨⟨Z478,Z2388,Z4165,Z478⟩,⟨(R u7 Z1132 7),(R u57 (R u51 Z3014 51) 57),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u32 Z1560 32),Z3454,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2164 u105 105) u122 122),Z3868,(R (R Z2164 u105 105) u122 122),(R (R Z2164 u105 105) u122 122)⟩⟩,⟨⟨(R u28 Z558 28),(R (R u50 (R Z2565 u49 49) 50) u58 58),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,(R (R Z3181 u58 58) u64 64),Z1288,Z1288⟩,⟨(R (R u32 Z1630 32) u64 64),Z3651,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2227,(R (R Z3940 u20 20) u84 84),Z2227,Z2227⟩⟩,⟨⟨Z652,(R u50 Z2764 50),Z652,Z652⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z3259 u123 123) u125 125),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z1836,Z3756,Z1836,Z1836⟩,⟨Z2259,(R (R Z3981 u20 20) u84 84),Z2259,Z2259⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2340,Z4106,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u50 Z884 50),(R Z2881 u64 64),(R u50 Z884 50),(R u50 Z884 50)⟩,⟨Z1532,Z3375,Z1532,Z1532⟩,⟨Z2054,Z3830,Z2054,Z2054⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z2430 u103 103),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨(R u71 Z1175 71),(R (R (R Z3100 u92 92) u122 122) u123 123),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1590,Z3500,Z1590,Z1590⟩,⟨Z2191,Z3876,Z2191,Z2191⟩⟩,⟨⟨Z594,(R u51 (R u50 Z2648 50) 51),Z594,Z594⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z3206 u122 122) u125 125),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,⟨(R u50 Z1729 50),Z3689,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2232,Z3952,Z2232,Z2232⟩⟩,⟨⟨Z728,(R u50 Z2770 50),Z728,Z728⟩,⟨Z1470,Z3292,Z1470,Z1470⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3761,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩,⟨Z2265,(R (R Z3990 u20 20) u84 84),Z2265,Z2265⟩⟩⟩,⟨⟨⟨(R u1 Z392 1),Z2348,Z4132,(R u1 Z392 1)⟩,⟨Z1032,(R u57 Z2921 57),Z1032,Z1032⟩,⟨Z1536,Z3386,Z1536,Z1536⟩,⟨(R u57 Z2074 57),Z3835,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z2458 u64 64),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u32 Z1196 32),(R u57 Z3106 57),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1597,Z3589,Z1597,Z1597⟩,⟨Z2203,Z3880,Z2203,Z2203⟩⟩,⟨⟨Z602,(R u51 Z2655 51),Z602,Z602⟩,⟨(R (R (R Z1388 u83 83) u89 89) u92 92),Z3211,(R (R (R Z1388 u83 83) u89 89) u92 92),(R (R (R Z1388 u83 83) u89 89) u92 92)⟩,⟨Z1765,Z3712,Z1765,Z1765⟩,⟨Z2237,Z3958,Z2237,Z2237⟩⟩,⟨⟨(R u71 Z746 71),Z2799,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1499 u85 85) u89 89) u125 125),Z3302,(R (R (R Z1499 u85 85) u89 89) u125 125),(R (R (R Z1499 u85 85) u89 89) u125 125)⟩,⟨(R u37 Z1907 37),Z3776,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2269,(R (R Z3996 u20 20) u84 84),Z2269,Z2269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u101 Z2304 101),Z4017,(R u1 Z44 1)⟩,⟨(R u32 Z774 32),(R u51 Z2813 51),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1504 32),Z3321,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2011,Z3787,Z2011,Z2011⟩⟩,⟨⟨Z453,Z2382,Z4140,Z453⟩,⟨(R (R Z1123 u82 82) u85 85),(R u57 (R u51 Z3010 51) 57),(R (R Z1123 u82 82) u85 85),(R (R Z1123 u82 82) u85 85)⟩,⟨(R Z1550 u96 96),Z3446,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2140 u58 58),Z3861,(R Z2140 u58 58),(R Z2140 u58 58)⟩⟩,⟨⟨Z546,(R u50 Z2557 50),Z546,Z546⟩,⟨(R u57 Z1242 57),Z3158,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3618,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2224,Z3885,Z2224,Z2224⟩⟩,⟨⟨Z628,Z2753,Z628,Z628⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z3236 u64 64),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z1818,Z3719,Z1818,Z1818⟩,⟨Z2255,Z3977,Z2255,Z2255⟩⟩⟩,⟨⟨⟨Z264,Z2329,Z4034,Z264⟩,⟨Z795,(R (R (R Z2855 u103 103) u115 115) u117 117),Z795,Z795⟩,⟨(R u32 Z1515 32),Z3328,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2029,Z3826,Z2029,Z2029⟩⟩,⟨⟨Z479,Z2392,Z4167,Z479⟩,⟨(R u7 Z1139 7),Z3052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u32 Z1562 32),Z3458,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2166 u105 105) u122 122),Z3873,(R (R Z2166 u105 105) u122 122),(R (R Z2166 u105 105) u122 122)⟩⟩,⟨⟨(R u28 Z560 28),(R u51 (R Z2615 u49 49) 51),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1299 28),(R (R Z3184 u58 58) u64 64),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z1712,Z3663,Z1712,Z1712⟩,⟨Z2228,Z3941,Z2228,Z2228⟩⟩,⟨⟨Z675,(R u50 Z2765 50),Z675,Z675⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z3260 u123 123) u125 125),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z1847,Z3758,Z1847,Z1847⟩,⟨Z2261,(R (R Z3982 u20 20) u84 84),Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2341,Z4107,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z885 u17 17) u20 20),(R Z2884 u64 64),(R (R Z885 u17 17) u20 20),(R (R Z885 u17 17) u20 20)⟩,⟨Z1533,Z3382,Z1533,Z1533⟩,⟨Z2055,Z3831,Z2055,Z2055⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z2432 u103 103),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1182,(R (R (R Z3101 u92 92) u122 122) u123 123),Z1182,Z1182⟩,⟨Z1591,Z3501,Z1591,Z1591⟩,⟨Z2193,Z3877,Z2193,Z2193⟩⟩,⟨⟨(R Z596 u92 92),(R u51 (R u50 Z2649 50) 51),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R Z3207 u122 122) u125 125),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u50 Z1732 50),Z3707,(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2234,Z3953,Z2234,Z2234⟩⟩,⟨⟨(R u71 Z740 71),(R u50 Z2771 50),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z3295,(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩,⟨(R u101 Z1891 101),Z3762,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2266,(R (R Z3991 u20 20) u84 84),Z2266,Z2266⟩⟩⟩,⟨⟨⟨(R u1 Z404 1),Z2365,Z4133,(R u1 Z404 1)⟩,⟨(R (R Z1046 u5 5) u17 17),(R u57 Z2924 57),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1543,Z3390,Z1543,Z1543⟩,⟨(R u57 Z2076 57),Z3854,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩,⟨⟨Z529,(R Z2459 u64 64),Z529,Z529⟩,⟨(R u32 Z1197 32),(R u57 Z3111 57),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1598,Z3596,Z1598,Z1598⟩,⟨(R (R Z2217 u105 105) u123 123),Z3881,(R (R Z2217 u105 105) u123 123),(R (R Z2217 u105 105) u123 123)⟩⟩,⟨⟨Z605,(R u50 Z2659 50),Z605,Z605⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R Z3232 u64 64),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R u51 Z1773 51),Z3713,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2239,Z3959,Z2239,Z2239⟩⟩,⟨⟨(R u71 Z748 71),Z2806,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1500,Z3304,Z1500,Z1500⟩,⟨(R u37 Z1912 37),Z3778,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2271,(R (R Z3997 u20 20) u84 84),Z2271,Z2271⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u101 Z2311 101),Z4018,(R u1 Z45 1)⟩,⟨(R u32 Z777 32),Z2815,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1510,Z3322,Z1510,Z1510⟩,⟨Z2022,Z3789,Z2022,Z2022⟩⟩,⟨⟨Z455,Z2383,Z4144,Z455⟩,⟨(R (R Z1127 u82 82) u85 85),(R u57 Z3011 57),(R (R Z1127 u82 82) u85 85),(R (R Z1127 u82 82) u85 85)⟩,⟨Z1553,Z3449,Z1553,Z1553⟩,⟨(R Z2141 u58 58),Z3863,(R Z2141 u58 58),(R Z2141 u58 58)⟩⟩,⟨⟨(R u28 Z549 28),(R (R u50 (R Z2562 u49 49) 50) u58 58),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),(R (R Z3179 u58 58) u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z3619,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2225,Z3886,Z2225,Z2225⟩⟩,⟨⟨Z635,(R u50 Z2754 50),Z635,Z635⟩,⟨(R u32 (R u28 Z1401 28) 32),Z3247,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z1819,Z3722,Z1819,Z1819⟩,⟨Z2257,Z3978,Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z2333,Z4048,(R Z270 u5 5)⟩,⟨(R u50 Z882 50),Z2875,(R u50 Z882 50),(R u50 Z882 50)⟩,⟨(R u32 Z1516 32),Z3337,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2031,Z3827,Z2031,Z2031⟩⟩,⟨⟨Z482,Z2394,Z482,Z482⟩,⟨(R u7 Z1141 7),(R (R Z3073 u58 58) u64 64),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u32 Z1563 32),Z3465,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R Z2167 u105 105) u122 122),Z3874,(R (R Z2167 u105 105) u122 122),(R (R Z2167 u105 105) u122 122)⟩⟩,⟨⟨Z568,(R u51 (R Z2616 u49 49) 51),Z568,Z568⟩,⟨(R u28 Z1302 28),Z3200,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z1723,Z3665,Z1723,Z1723⟩,⟨Z2229,Z3943,Z2229,Z2229⟩⟩,⟨⟨Z678,(R u50 Z2766 50),Z678,Z678⟩,⟨Z1447,(R (R Z3263 u123 123) u125 125),Z1447,Z1447⟩,⟨Z1848,Z3759,Z1848,Z1848⟩,⟨Z2263,(R (R Z3983 u20 20) u84 84),Z2263,Z2263⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),Z2342,Z4111,(R u7 Z343 7)⟩,⟨(R u51 Z935 51),(R Z2885 u64 64),(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1534,Z3384,Z1534,Z1534⟩,⟨(R u57 Z2067 57),Z3832,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩,⟨⟨Z493,Z2435,Z493,Z493⟩,⟨(R u32 Z1184 32),(R (R (R Z3102 u92 92) u122 122) u123 123),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1592,Z3506,Z1592,Z1592⟩,⟨Z2194,Z3878,Z2194,Z2194⟩⟩,⟨⟨(R Z597 u92 92),(R u51 (R u50 Z2650 50) 51),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1341,(R (R Z3209 u122 122) u125 125),Z1341,Z1341⟩,⟨Z1749,Z3708,Z1749,Z1749⟩,⟨Z2235,Z3956,Z2235,Z2235⟩⟩,⟨⟨(R u71 Z742 71),(R u50 Z2772 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3296,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3763,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩,⟨Z2267,(R (R Z3992 u20 20) u84 84),Z2267,Z2267⟩⟩⟩,⟨⟨⟨Z440,Z2367,Z4137,Z440⟩,⟨Z1076,(R u57 Z2928 57),Z1076,Z1076⟩,⟨Z1544,Z3427,Z1544,Z1544⟩,⟨(R u57 Z2080 57),Z3858,(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩,⟨⟨Z538,(R Z2460 u64 64),Z538,Z538⟩,⟨(R u32 Z1202 32),(R u57 Z3112 57),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1603 u96 96),Z3613,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R Z2219 u105 105) u123 123),Z3882,(R (R Z2219 u105 105) u123 123),(R (R Z2219 u105 105) u123 123)⟩⟩,⟨⟨Z609,Z2690,Z609,Z609⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z3233 u64 64),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3715,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩,⟨Z2241,(R (R Z3960 u20 20) u84 84),Z2241,Z2241⟩⟩,⟨⟨(R u71 Z749 71),(R u51 Z2807 51),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u32 Z1501 32),Z3307,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u101 Z1936 101),Z3780,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2278 37),(R (R Z3998 u20 20) u84 84),(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2292608 ok2292608)
