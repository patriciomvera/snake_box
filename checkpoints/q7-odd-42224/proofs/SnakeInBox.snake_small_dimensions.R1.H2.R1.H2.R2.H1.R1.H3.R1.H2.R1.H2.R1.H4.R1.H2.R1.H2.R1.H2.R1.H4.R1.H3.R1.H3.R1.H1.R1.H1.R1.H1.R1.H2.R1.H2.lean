import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2460461 : Store4 := (node (node (node (node (node (lf 1161964990027055108) (lf 132506252353681) (lf 3326223) (lf 1161964990027055108)) (node (lf 85837127663781805736280076) (lf 139103053717661) (lf 3539321) (lf 85837127663781805736280076)) (node (lf 90673421238059478307651596) (lf 16175145161) (lf 138550948364346) (lf 90673421238059478307651596)) (node (lf 140200551866543) (lf 1040505) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 42334217805837) (lf 990909030104334484) (lf 3178801) (lf 42334217805837)) (node (lf 14966595743) (lf 1585320401457250336) (lf 14362001432) (lf 14966595743)) (node (lf 35737416622125) (lf 68726792429613) (lf 983119) (lf 35737416622125)) (node (lf 125908377215173) (lf 16846119099) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 5436219409) (lf 6376104027) (lf 3457357) (lf 5436219409)) (node (lf 53330676293649) (lf 1603338648727093284) (lf 139648446742556) (lf 53330676293649)) (node (lf 105016045559963) (lf 9298240007368015970476) (lf 17046683768) (lf 105016045559963)) (node (lf 745551) (lf 140204578824383) (lf 745551) (lf 745551))) (node (node (lf 30238650343447) (lf 68725718556749) (lf 3391845) (lf 30238650343447)) (node (lf 10847144912193109417990) (lf 66527500755045) (lf 13422362678) (lf 10847144912193109417990)) (node (lf 12685107357) (lf 62129454063665) (lf 12685107357) (lf 12685107357)) (node (lf 663631) (lf 3293443) (lf 663631) (lf 663631)))) (node (node (node (lf 2483134469) (lf 1745107) (lf 3424537) (lf 2483134469)) (node (lf 8117414157133615939724) (lf 1826911) (lf 3391869) (lf 8117414157133615939724)) (node (lf 8707709976289488437388) (lf 15906726059) (lf 16912449600) (lf 8707709976289488437388)) (node (lf 35738356260897) (lf 1040439) (lf 35738356260897) (lf 35738356260897))) (node (node (lf 112711552966797) (lf 999917878962176150) (lf 3277119) (lf 112711552966797)) (node (lf 14966579351) (lf 123709890961617) (lf 10469425180) (lf 14966579351)) (node (lf 62126769446929) (lf 139104396091627) (lf 14228062292) (lf 62126769446929)) (node (lf 127008023060679) (lf 208915598639164) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1237141) (lf 14832853203) (lf 3490133) (lf 1237141)) (node (lf 123156108132496) (lf 1044961022799544484) (lf 109962706092076) (lf 123156108132496)) (node (lf 1126004372998013082) (lf 62129856929839) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925325) (lf 1153061709118423230) (lf 1925325) (lf 1925325))) (node (node (lf 1261025489527685140) (lf 123709890977949) (lf 3211631) (lf 1261025489527685140)) (node (lf 1400875) (lf 62129454227529) (lf 14362001462) (lf 1400875)) (node (lf 139100906021021) (lf 13577312604388730732592) (lf 139100906021021) (lf 139100906021021)) (node (lf 1695943) (lf 3449251) (lf 1695943) (lf 1695943)))) (node (node (node (lf 188423) (lf 1744981) (lf 3440925) (lf 188423)) (node (lf 2080595991) (lf 140202833862871) (lf 3539325) (lf 2080595991)) (node (lf 12819243183) (lf 62129722712165) (lf 983107) (lf 12819243183)) (node (lf 1441187618913386528) (lf 17114833147) (lf 1441187618913386528) (lf 1441187618913386528))) (node (node (lf 647215) (lf 123709622509781) (lf 3440961) (lf 647215)) (node (lf 53328528793625) (lf 9445746397716005126304) (lf 10469629980) (lf 53328528793625)) (node (lf 16174686353) (lf 139104396091621) (lf 138552827412566) (lf 16174686353)) (node (lf 44535120437257) (lf 1153060609606910140) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 1220629) (lf 1810525) (lf 3277151) (lf 1220629)) (node (lf 55528357404707) (lf 131407277777123) (lf 125355869110316) (lf 55528357404707)) (node (lf 68723839311931) (lf 132507192090855) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241755205) (lf 141304359002337) (lf 6241755205) (lf 6241755205))) (node (node (lf 12550643867) (lf 123709890928845) (lf 3457393) (lf 12550643867)) (node (lf 10994736874783114616866) (lf 128108608659657) (lf 16107044918) (lf 10994736874783114616866)) (node (lf 139100905906333) (lf 9445818464107210014896) (lf 139100905906333) (lf 139100905906333)) (node (lf 53331750395977) (lf 3178761) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 40133852274697) (lf 1531274456545656852) (lf 3326247) (lf 40133852274697)) (node (lf 6375858207) (lf 8265145767599913156766) (lf 983047) (lf 6375858207)) (node (lf 12819226791) (lf 68727060930661) (lf 138551887888456) (lf 12819226791)) (node (lf 55531042054213) (lf 17114816747) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 1695903) (lf 123159866687700) (lf 3547567) (lf 1695903)) (node (lf 53330676293661) (lf 15772475619) (lf 126454307012636) (lf 53330676293661)) (node (lf 1531963) (lf 139104127590573) (lf 15436021862) (lf 1531963)) (node (lf 128107668906183) (lf 2089087) (lf 128107668906183) (lf 128107668906183))) (node (node (lf 1286293) (lf 68725987057749) (lf 3440993) (lf 1286293)) (node (lf 1876133) (lf 1044962122311188646) (lf 139649520484396) (lf 1876133)) (node (lf 68723839311917) (lf 140203907735727) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906513101) (lf 3187075) (lf 15906513101) (lf 15906513101))) (node (node (lf 14698373275) (lf 123709890863261) (lf 3424633) (lf 14698373275)) (node (lf 26941055131661) (lf 15638257865) (lf 12482773050) (lf 26941055131661)) (node (lf 35738356244511) (lf 2056419) (lf 35738356244511) (lf 35738356244511)) (node (lf 101553901283135817486237712) (lf 3162383) (lf 101553901283135817486237712) (lf 101553901283135817486237712))))) (node (node (node (node (lf 872488965) (lf 8855378520966094717072) (lf 3277079) (lf 872488965)) (node (lf 85837127663781805736230924) (lf 139103053652125) (lf 3187075) (lf 85837127663781805736230924)) (node (lf 90673421238057828838834188) (lf 1630363545496281130) (lf 139650460008506) (lf 90673421238057828838834188)) (node (lf 140200551866527) (lf 991335) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 9887797112474236461060) (lf 990910679573102740) (lf 3359031) (lf 9887797112474236461060)) (node (lf 10671579287) (lf 1585320401323032608) (lf 983064) (lf 10671579287)) (node (lf 62126769446959) (lf 59930162339885) (lf 1695864) (lf 62126769446959)) (node (lf 125908377247941) (lf 2072701) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 10805715085) (lf 6376087579) (lf 3178833) (lf 10805715085)) (node (lf 123705863954589) (lf 130307497681093) (lf 11543167020) (lf 123705863954589)) (node (lf 1126004373065261226) (lf 9298226494919463764140) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 876623) (lf 140204578693311) (lf 876623) (lf 876623))) (node (node (lf 47832447000599) (lf 68725718556701) (lf 3424613) (lf 47832447000599)) (node (lf 1351817) (lf 57731273498697) (lf 647222) (lf 1351817)) (node (lf 16980091067) (lf 13577312605488510992432) (lf 16980091067) (lf 16980091067)) (node (lf 778319) (lf 3326211) (lf 778319) (lf 778319)))) (node (node (node (lf 4630618117) (lf 14698602707) (lf 3490073) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 105785658223678075989245982) (lf 3416479) (lf 8117414155484147122316)) (node (lf 4228259887) (lf 16040943787) (lf 14362001475) (lf 4228259887)) (node (lf 1441187619047702576) (lf 843831) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 112160656195725) (lf 972895731106496662) (lf 3350935) (lf 112160656195725)) (node (lf 14966841503) (lf 123709622460577) (lf 102265050841116) (lf 14966841503)) (node (lf 11216124826914795126800) (lf 139104127639781) (lf 138552693194836) (lf 11216124826914795126800)) (node (lf 117661570236615) (lf 1711436585126035516) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 1269909) (lf 16846135515) (lf 3490139) (lf 1269909)) (node (lf 2886000675) (lf 1062975421309026468) (lf 11543371820) (lf 2886000675)) (node (lf 1548349) (lf 62129856897071) (lf 1548349) (lf 1548349)) (node (lf 1925339) (lf 1153061708313116862) (lf 1925339) (lf 1925339))) (node (node (lf 1261025489527685128) (lf 139103053766869) (lf 3285391) (lf 1261025489527685128)) (node (lf 32438613270563) (lf 66527500738633) (lf 15033172022) (lf 32438613270563)) (node (lf 12684992669) (lf 141303419363565) (lf 12684992669) (lf 12684992669)) (node (lf 1827023) (lf 3514795) (lf 1827023) (lf 1827023)))) (node (node (node (lf 319495) (lf 186923151433796) (lf 3490077) (lf 319495)) (node (lf 4228112411) (lf 140202833862815) (lf 3383707) (lf 4228112411)) (node (lf 11745452199) (lf 68727060930667) (lf 16912449603) (lf 11745452199)) (node (lf 565315) (lf 16980599019) (lf 565315) (lf 565315))) (node (node (lf 9961593105864873607174) (lf 119311441764553) (lf 3473729) (lf 9961593105864873607174)) (node (lf 53330676293663) (lf 9445746396616225063072) (lf 117658213859356) (lf 53330676293663)) (node (lf 1351829) (lf 139104396091597) (lf 131956428636256) (lf 1351829)) (node (lf 114912455614661) (lf 1153060609606779068) (lf 114912455614661) (lf 114912455614661))) (node (node (lf 15944596496389) (lf 53332555817045) (lf 3318163) (lf 15944596496389)) (node (lf 55528357404677) (lf 131407143526567) (lf 126455380754476) (lf 55528357404677)) (node (lf 68723570860077) (lf 140203907735787) (lf 68723570860077) (lf 68723570860077)) (node (lf 5167947789) (lf 141304358904033) (lf 5167947789) (lf 5167947789))) (node (node (lf 14698127515) (lf 139103322218709) (lf 3482023) (lf 14698127515)) (node (lf 129205167038635) (lf 15638257893) (lf 983094) (lf 129205167038635)) (node (lf 1564735) (lf 8892402629997261095088) (lf 1564735) (lf 1564735)) (node (lf 62128917192781) (lf 3227913) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 9740205138888510980100) (lf 990910679573217476) (lf 3309867) (lf 9740205138888510980100)) (node (lf 10805829787) (lf 1843297) (lf 16912449543) (lf 10805829787)) (node (lf 16040452263) (lf 62129722662957) (lf 14362001487) (lf 16040452263)) (node (lf 55530236715013) (lf 17114816731) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 113261375897744) (lf 119311374647496) (lf 3162443) (lf 113261375897744)) (node (lf 35736342700049) (lf 128658297356515) (lf 131951865233436) (lf 35736342700049)) (node (lf 1414164371881812010) (lf 130307497500845) (lf 16107110512) (lf 1414164371881812010)) (node (lf 8560226109437932765320) (lf 141304358887647) (lf 8560226109437932765320) (lf 8560226109437932765320))) (node (node (lf 1745045) (lf 53332555767837) (lf 3490145) (lf 1745045)) (node (lf 15369347237) (lf 1071984270166769830) (lf 12482723894) (lf 15369347237)) (node (lf 68723839311901) (lf 140203773485287) (lf 68723839311901) (lf 68723839311901)) (node (lf 14027432077) (lf 3195139) (lf 14027432077) (lf 14027432077))) (node (node (lf 1286173) (lf 139103322218653) (lf 3449251) (lf 1286173)) (node (lf 59926672416805) (lf 132506789388489) (lf 117660227125306) (lf 59926672416805)) (node (lf 35738356211759) (lf 2056403) (lf 35738356211759) (lf 35738356211759)) (node (lf 132506252353741) (lf 3211535) (lf 132506252353741) (lf 132506252353741))))) (node (node (node (node (lf 1409359877) (lf 14430150867) (lf 3326231) (lf 1409359877)) (node (lf 103914654638235) (lf 9298167940976811344076) (lf 3219847) (lf 103914654638235)) (node (lf 8707709976289488486564) (lf 16040960235) (lf 1695808) (lf 8707709976289488486564)) (node (lf 105015844126878) (lf 991319) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 9887797121270329483268) (lf 1761367) (lf 3359035) (lf 9887797121270329483268)) (node (lf 12819095707) (lf 123710025212121) (lf 16912449560) (lf 12819095707)) (node (lf 35737416605713) (lf 68726792233005) (lf 16913129596) (lf 35737416605713)) (node (lf 116561924391109) (lf 208915598770268) (lf 116561924391109) (lf 116561924391109))) (node (node (lf 11879587985) (lf 1558297154291458074) (lf 3391829) (lf 11879587985)) (node (lf 123705863938193) (lf 1062977070778040516) (lf 102266124582956) (lf 123705863938193)) (node (lf 1126004373065261210) (lf 1957999) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 12175328519692063703106) (lf 1153061709118554334) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 10256777044239291965446) (lf 123709890978005) (lf 3539301) (lf 10256777044239291965446)) (node (lf 1908913) (lf 66528037642343) (lf 1695798) (lf 1908913)) (node (lf 103916399599773) (lf 13577312605488510795824) (lf 103916399599773) (lf 103916399599773)) (node (lf 909391) (lf 3350935) (lf 909391) (lf 909391)))) (node (node (node (lf 78582687194285503361908741) (lf 1761491) (lf 3522841) (lf 78582687194285503361908741)) (node (lf 1302559) (lf 123710025195735) (lf 3441021) (lf 1302559)) (node (lf 3154468903) (lf 15772442795) (lf 15033172035) (lf 3154468903)) (node (lf 1441187619047702560) (lf 712759) (lf 1441187619047702560) (lf 1441187619047702560))) (node (node (lf 647185) (lf 999917878962077846) (lf 3375425) (lf 647185)) (node (lf 1318945) (lf 9445746397716005191888) (lf 10469507100) (lf 1318945)) (node (lf 16174686383) (lf 130307900350637) (lf 131955757547606) (lf 16174686383)) (node (lf 126457663258823) (lf 141304224653533) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 1269911) (lf 14832853147) (lf 3211615) (lf 1269911)) (node (lf 1306066984232058915) (lf 1062977070777794724) (lf 117659287601196) (lf 1306066984232058915)) (node (lf 35738222026797) (lf 110621361578709332299202606) (lf 35738222026797) (lf 35738222026797)) (node (lf 128657491869900) (lf 1148555359906676926) (lf 128657491869900) (lf 128657491869900))) (node (node (lf 1261025489527668744) (lf 121510733455517) (lf 3342703) (lf 1261025489527668744)) (node (lf 58826892337187) (lf 66528037642313) (lf 15301640246) (lf 58826892337187)) (node (lf 16980091053) (lf 132507192107217) (lf 16980091053) (lf 16980091053)) (node (lf 1958095) (lf 3522821) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1122313) (lf 186923151433748) (lf 3522845) (lf 1122313)) (node (lf 4228112407) (lf 140202699612375) (lf 11543085063) (lf 4228112407)) (node (lf 12819226795) (lf 59930565189677) (lf 17046683715) (lf 12819226795)) (node (lf 1613893) (lf 16980599003) (lf 1613893) (lf 1613893))) (node (node (lf 1302673) (lf 123709622509769) (lf 3506497) (lf 1302673)) (node (lf 35736342732825) (lf 15504023779) (lf 123155772080156) (lf 35736342732825)) (node (lf 12617810068) (lf 139104396091565) (lf 15033368672) (lf 12617810068)) (node (lf 119310502125765) (lf 1139548160517701820) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 46731190542357) (lf 53332555816989) (lf 3342687) (lf 46731190542357)) (node (lf 1417381) (lf 1071984270166999238) (lf 11543707692) (lf 1417381)) (node (lf 68723570860061) (lf 140203907735783) (lf 68723570860061) (lf 68723570860061)) (node (lf 100344827939109294114897932) (lf 141304224686305) (lf 100344827939109294114897932) (lf 100344827939109294114897932))) (node (node (lf 120409073885339) (lf 123709890928797) (lf 3252619) (lf 120409073885339)) (node (lf 128654538801323) (lf 132506789404873) (lf 16912449590) (lf 128654538801323)) (node (lf 35738356244535) (lf 9445818464107209818288) (lf 35738356244535) (lf 35738356244535)) (node (lf 62128917192777) (lf 3178765) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 13490069641) (lf 990910679573217428) (lf 3522861) (lf 13490069641)) (node (lf 10805829783) (lf 1585320401457348640) (lf 442392) (lf 10805829783)) (node (lf 16040583343) (lf 68727060930637) (lf 15033172047) (lf 16040583343)) (node (lf 117111747322053) (lf 17114816699) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 3288473609) (lf 123159866687688) (lf 3195211) (lf 3288473609)) (node (lf 53328528744465) (lf 1603340847951945796) (lf 10469965852) (lf 53328528744465)) (node (lf 1414164371881811994) (lf 139104127393965) (lf 138554572243056) (lf 1414164371881811994)) (node (lf 8560262142083443753096) (lf 141304358887615) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 14295474325) (lf 53332555702301) (lf 3514795) (lf 14295474325)) (node (lf 1368103) (lf 1908841) (lf 524342) (lf 1368103)) (node (lf 11658900734477227884572) (lf 8855513644349823500462) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906480325) (lf 3227907) (lf 15906480325) (lf 15906480325))) (node (node (lf 51129237069845) (lf 139103053717709) (lf 3473785) (lf 51129237069845)) (node (lf 59926672416781) (lf 16175145189) (lf 131953878499386) (lf 59926672416781)) (node (lf 35738356211743) (lf 1859795) (lf 35738356211743) (lf 35738356211743)) (node (lf 132506252353737) (lf 3244303) (lf 132506252353737) (lf 132506252353737))))) (node (node (node (node (lf 4630585349) (lf 14698586323) (lf 3408153) (lf 4630585349)) (node (lf 8117414157133615939732) (lf 8265136760400524181660) (lf 3375485) (lf 8117414157133615939732)) (node (lf 8707709974640019669132) (lf 15906726115) (lf 983104) (lf 8707709974640019669132)) (node (lf 35738356260913) (lf 991287) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 95118293082253) (lf 999917878962176198) (lf 3195197) (lf 95118293082253)) (node (lf 12819095703) (lf 123710025212113) (lf 94568469331996) (lf 12819095703)) (node (lf 62126769446957) (lf 132507057873125) (lf 17046683727) (lf 62126769446957)) (node (lf 125358017413317) (lf 208915598770236) (lf 125358017413317) (lf 125358017413317))) (node (node (lf 14027071633) (lf 14967087323) (lf 3424597) (lf 14027071633)) (node (lf 88521290514576) (lf 1062977070778040484) (lf 11543273516) (lf 88521290514576)) (node (lf 1126003273486385306) (lf 62129856929895) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1794253) (lf 1153061709118554302) (lf 1794253) (lf 1794253))) (node (node (lf 10330320810210796666888) (lf 139103322218715) (lf 3359083) (lf 10330320810210796666888)) (node (lf 1044931881714614408) (lf 66528037642341) (lf 14227767350) (lf 1044931881714614408)) (node (lf 139100906021037) (lf 13577312605488242360368) (lf 139100906021037) (lf 139100906021037)) (node (lf 1712335) (lf 3416479) (lf 1712335) (lf 1712335)))) (node (node (node (lf 73735) (lf 1794259) (lf 3391773) (lf 73735)) (node (lf 2214846487) (lf 140202833862875) (lf 3506557) (lf 2214846487)) (node (lf 91277957943850287122169894) (lf 1941613) (lf 16107044931) (lf 91277957943850287122169894)) (node (lf 1441187619047604256) (lf 25233924200) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 647199) (lf 999917328870719638) (lf 3408193) (lf 647199)) (node (lf 35736342749209) (lf 9445746397716005191840) (lf 109961632350236) (lf 35736342749209)) (node (lf 11879686289) (lf 139104127639725) (lf 14362280022) (lf 11879686289)) (node (lf 57729796874309) (lf 1153060609606910172) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 115459056910484) (lf 9224371956933029675162) (lf 3244383) (lf 115459056910484)) (node (lf 1351717) (lf 1892455) (lf 123156845821996) (lf 1351717)) (node (lf 35738222026781) (lf 110621361574202983892762670) (lf 35738222026781) (lf 35738222026781)) (node (lf 1679437) (lf 141304359002353) (lf 1679437) (lf 1679437))) (node (node (lf 1269787) (lf 139103053766813) (lf 3408241) (lf 1269787)) (node (lf 58827831877675) (lf 132506789404901) (lf 15435874358) (lf 58827831877675)) (node (lf 16980091037) (lf 9445818464107210014928) (lf 16980091037) (lf 16980091037)) (node (lf 1712209) (lf 3547567) (lf 1712209) (lf 1712209)))) (node (node (node (lf 40133852209157) (lf 186922681532436) (lf 3424547) (lf 40133852209157)) (node (lf 6375596055) (lf 140202699579551) (lf 442375) (lf 6375596055)) (node (lf 16040452267) (lf 68726792478765) (lf 13422755912) (lf 16040452267)) (node (lf 55530505183301) (lf 16980598971) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1433745) (lf 123709622493385) (lf 3522881) (lf 1433745)) (node (lf 53328528777241) (lf 15772459235) (lf 125354795368476) (lf 53328528777241)) (node (lf 1396149973036613654) (lf 139104127590605) (lf 15301804132) (lf 1396149973036613654)) (node (lf 119311039013063) (lf 1153060608667254972) (lf 119311039013063) (lf 119311039013063))) (node (node (lf 46730922074117) (lf 68725718605909) (lf 3408225) (lf 46730922074117)) (node (lf 15369347237) (lf 1071984270166999206) (lf 138550008840236) (lf 15369347237)) (node (lf 35738221912093) (lf 132507192058031) (lf 35738221912093) (lf 35738221912093)) (node (lf 14832771277) (lf 141304157569248) (lf 14832771277) (lf 14832771277))) (node (node (lf 14698143899) (lf 139103322218701) (lf 3408249) (lf 14698143899)) (node (lf 1417261) (lf 16175145191) (lf 17046683702) (lf 1417261)) (node (lf 35738356244527) (lf 9445818464106941382832) (lf 35738356244527) (lf 35738356244527)) (node (lf 62128917192721) (lf 3195149) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 24740957888517) (lf 972894631594852500) (lf 3457327) (lf 24740957888517)) (node (lf 12819112095) (lf 12986944728738600452128) (lf 13422362648) (lf 12819112095)) (node (lf 1450033) (lf 68727060930605) (lf 16107044943) (lf 1450033)) (node (lf 125907840344261) (lf 16846250171) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 5435957257) (lf 123159866671304) (lf 3342667) (lf 5435957257)) (node (lf 53330676293657) (lf 1603340847951945764) (lf 138548935098396) (lf 53330676293657)) (node (lf 1414163272302936090) (lf 8855504637150434525356) (lf 16912449656) (lf 1414163272302936090)) (node (lf 647245) (lf 141304358756543) (lf 647245) (lf 647245))) (node (node (lf 1237015) (lf 68725987057693) (lf 3539297) (lf 1237015)) (node (lf 30239724199971) (lf 62129454243941) (lf 548918) (lf 30239724199971)) (node (lf 12685107373) (lf 1974385) (lf 12685107373) (lf 12685107373)) (node (lf 15906611405) (lf 3252619) (lf 15906611405) (lf 15906611405))) (node (node (lf 85837127663781805736280084) (lf 121510330736797) (lf 3506553) (lf 85837127663781805736280084)) (node (lf 90673421238059478307651620) (lf 15638241481) (lf 12483231802) (lf 90673421238059478307651620)) (node (lf 96114251522628260181950494) (lf 16779067602) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 132505178546321) (lf 3260687) (lf 132505178546321) (lf 132505178546321))))))
set_option maxRecDepth 524288 in
private def p2460461 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6422e0c54d0ba10f6e05f82590539015e02b83da8b7b05ac20045b383160644059817b018215e22b9c19504410c4e18983a6883f107c1d345618ae60ea205bc0b70ac116862178557075515de0ca82bc8ae307d4150422b809208aa1b1c31b06c5159e2a68214898f015405b825b098d111605a8215088a01a22afc20506fd149605b8068816705f4059818c8237046408d83c68227044c07a450580e20512096c1310259132e14885b2804b01fc0418093004a0fc41fd44c78ae21702249c1a109260b2224ac2910acd124e1be821e86d315dc1d5434782d6166a0f9c36906c607dc0f98346891309642af408f811e025c14e43fd87fa1152242c35307320f12188c2910621120e05d819088f7132c24a84c70af10c4611a82ae8533082c1bf428b85320c4414544738a4a0732198c331075d11c60fd82b0816302c404a82f0801f0044007806a88cf0f441e7853286cf07840f28366842f07840f182a083a308540e8821688cb02bc04b806888bb016425f431186220afa129c2530429103e291840e88a70e4c19583b4889705bc1d9444188ca0b0221ec0bf016a12d221cc4e50399106e02a825b04290ede0f782b0872b148c1ca40f18a0a0732000c001083603c21cac3b3076e0e4c1ca85a08857049c1b441a585920b1c0ee81a4884f0d6c16a441f82460c4c2bc441d87ca115220cc3a1049d105e15b837e85c3077c0ee822083d30e5417041ab83d206aa0d6c1e903591016215841887fb10ac202400188a600021fcc48508790f6e24283da87ef121421343f1890a0fda019c4830065003621c800c87db10e420e40cd88f60332122c45d0489075623981d4821f11cc08743e988e611c2181c49308ce0c0a122c44b0489075622081d4821f107c08740cd882e0332019c3f900650f861fe8032801b0fb4006400187c200021efc01107bd0d7617683e8869f055c2e6409b82b216f201cc03901350d3600783f085c3081c2ea4107865e041a14cc2e1057d03860f2834c8027004c07041f983c207e2145c1e5069d080e0f1828a8037003c00d4065802201920f3c1e7040507b60f6835c83d707ac14c4117822e12222efc4e105da13c2212c1a905a90ffe1ff803287b70f6c000411189261092022c04502210b5e1bc82d68bbb0a440fe8235055916a62d483a883af075c0ef837488d70e7c184814287ff11ac1ff45b186aa16c422c424d870216fa125c24b049a05122c9c3850b0b0e1c2744249852208d42c983c8848f09241238226889311242c283aa88f311e423d848d07510a160e582848bb70ad422c4489861603d223ac071010d0fce23a83f288b30d5416a423d88b21222111c2210446081411e443f84be0ea20e2c43f038917660af81348baf0c3c1da45d584d6093a095c2e7063204ac1c745d3841a013a1f4c1f5071e0fa423c45d184b208521efc06107bd06660cc82bc8b5316a410a45cf86320e9a204c47b0811103602d821c87df0fbc2064551824e15421fdc3fb0065173609385cb817215462a8838e8b9305d427b45c785de0b1a2bac5750545170e1c885c30a8117160fa82a28b870e442df456588ee0e3a222c565088917060cc82188b7f0e1c27b408980de02b4044440b85e60b1a084c02902110bc61c7806908fe1174205410782ce03cc08342d9856a06a417882d88b7b049c18f81750b770e9c2ac818a8b7315dc1d345b7806605fc1ff846b085104ae09583a68b6b0ad40d082f105910a36146820b044d16ce10682268437081c10d412d825a00ea2d8c379078d16361c8858c8b5f0ca419981cc88770e1c25443d987b210ec0e245ad825207dc1b4440f876e0ecc1948333081d16ae1ac812d06ed16a6246844788f6111a162c1a10589169e0d4822e8b4b012c09a45a381b2166a2d0c33d039910f621e81c48b3f05bc2cec0d50b37016409a441382be05121f5c3eb082516660a6850087cf064421783e7088a085a0c1c181030600ea2cbc3d10b2b0a441e4459386f608a22c8c281040a087204dc09b022b05140a3809f0229122e0b483b2881f0e540e64115822a00ea19cc0db06720b1a159c48b081d028615682b30142031a2c7c391075d16361aa83c68b1706a411545518aa206422c4c321074d161e0d082c88b0b117424741118222027c01d441587de1052230c48b08c111661f3845705450cd619a83b087d30a8c1f484588b07056c1d54581852208a22b8c2a30ae211122bfc339076115f602d81348af7067c16545698412013a231c47b08c50d2e1958568868f0d2c1a38579806607141fd8485087915de2ac81908aeb10d422dc45d08b515ce14e84890ae3122c22b456f84b602e414e456d872e0dfa2b5c47b08f115a619b81cc8acf081411345658916101a2b1c26307510fc6019801b07f2120c1f8440180ba04d21f2c03307ca10022b0c25f0539157e05f855a8abb15640c6455b831a0ea42acc42f0aaf122c244420184020ac22aac20f06fd154e127804d045d108e24984228aa311e423d843087bf000401983db090a0fea1eec00107be0f722a7c20b045d10de1f784368a9b122c2224037806a00dc0c2454b80a204d2210c20102620dda1f1c1c5087e00041f283e2825712242458476818b00cc09583f909061082061c0c5018600ea2a4c1f304ba0a8a2a3c4ef05ca13c22a2c1a10435150e27682e709e1) (ReplayFast.packedGroup 6 0x40a002c011027205cc1658127024a0e1c1fa84870922123424783ef07da111c22d800f087616dc0b08383070a024c04a8099048a01ac03483db000a01441ec837d00260984192821303a60092009c3d9028603a4070831701f607141f180cd080a004a070c3d9028603a412b830301c211a41f8815e87eb0ea41ec8173070a040e12c810287b30e7427b410381ee040c0a1811709ee13c427585e309d10df628685150a161514287425787b20fd40afc0230049040e09c816106fa130425d8545096900960a180e90caa040a008c15f0cb610bc008810b032100460af824d088a004413180550ac6124424683ef082a111c0368083043200f400181d30049093600f819082ff098c02a817f085217d4203800f00da00f41ff415f82e60b2c126815e848b095c12241d18b5207442bc424d82e60e1c126415f82be180e2a085fd8c8212f22fac557075109360af824d0b331904254454587a6165218ec261063913162ed839688bb117409a4397898a05642cc428d851a10e21bec4fb02c212ca082c1050c490c9e1cb816307690bee30984bc858b0adc11b82fb058a17d41938440856f08dc1be82b7088215122fac2090a89124e17f80d900b6124a0cec19d0399129e1be840c82bf05840af84a68ba3017423a459b82d6166a0e2c325062e07122d4c2570b51167e25e86130a5110060b08400822b193408a4575856e180a220c2650c750246048840287e7187c26143898b3e135200dc44f07e6006a19cc44109a90b2e1c081c9871213ca0b4c2f3067102f609080bc801b014c00640c1818215d205ec1590ba100360cd800c807f02f401f4165872e05a2015c1c9005504560b2811482e305c416540f3856a03ca213c391084d10fe0ad843e89170bcc314446b816a0154034444181aa19342ec43b781aa193a1d0c251076d02be05786568267052c1cb813307660ec430684a904ce10e40ab846a868f0ca413dc267039904ce13d848a81a712a40b084c3068e04cc22085f50052034a0c9c193057904560388441010d009e02c8071088217d40438029004e04541d080d2888309a413c80d38bfa0e7c0e6401f8ab2158a006c01f01a6005c00684408cbb0584282465b8aae158a1b1c12706c5158e0ad85628cb3095c1d4465781760fea32ac0cf0269194e2d285f08ca3193409a4347868e12a2327c0590bb1193602c84bc8807004420143378566101a141c283066d00fe21884350812116c01f806c8aeb04a40fb8575031d192e06a8134800f17140034611856e18ca03ac26f00e90cde19b83b489170e5c24545d18ba21842324c3b30c1a191e12582868c1f0adc16345b386520732165c283067a0ed20b3c0b30c1e16ca083c1cf03f1041615b82ca81e70bcc164402b865e059c0798107020a04bc0154645887612f2215c2e9063607d421546438172055c0c6455b8172056c0c644d78172097c2ad44c589ae054426245fd80e217f40e6403f807e0a8a19cc2b50671156e0ad855a88d70cbc261404f841a013a0b4c16907660ec423586328bd702e40ad85ea8b2301742c8404f80e2013a320c39d0a0918fe1cd8295078918f6267832f039918ee13885fe899708d4265463987220f441e242d786aa0bdc16b85e28c6f09342a0463584de0a0c21c463384de0a0c2ff42cb86560b2a291c30f063e0b1c06b84d4884f0f3c1d9422b873618c41644227844e08ac21382950a46087204ec0870116027402180c8899706a4265463183460732317c1a306760b32316c3b30c1a09ac2ff462b86aa178a29ec3d107a614f2314c2b501ae0b22313c1270b9913960d48426897f081425f412d89ca04b20e6c4e5039901162728044830713940c1411589ca045201dc4e50075030e27280c287270e4c26a462584d6148e13e85fe897f08cc2a2439584d201d6105807487270e5413b82670bfe0e4c2fd44738a7214bc28b82d90a6d09fe29484bd050214fa136c52b097e09fc136847289cb13942914007800e0d32311c0bf0aa1188606081290321187e06a8346863b0c741d5461d84a2175a30dc0d50bb1186606a857c8c2f02b4158461584b211e2309c0d50b7913961c384e48c2304942bc460f87f2048409283fa863314dc29d83190a7d18361d881df0765182e2a0853507a614ea142c1c90509182613d85c30765181e1bb81d906e118160d6822e8c070c9c16345e78762179c1378601865210e2201c3ff0806019220cc17302ea0f241ce84fe80eb01d420c45c78b8609ac1d7444580aa111220fc129083d07ce1b381f2847b056c11e415582aa10fa01cc2b50b8d00d601a803886a30bd41a844278572109a2ffc5230399111613184448bfb03cc0a345fb865e0ec2292c0630a4917e629482050a5d17de17182be837308bc0dc82288beb0594038808a83db0e441e483c5023a07b40e481cb060a0ebc1d8816f050d17ce134824e847b097c05c823c88930c7c1d3421580aa098c22482148be30e5c0b181448bdf0b7c15f45ed84b20ea22f5c25f0ac10d2e291834a8b5f148c2d7429987360a62107c20f0096093a2f4c291044d16361e7858c8bcf0a0c19983b486a30d4415c84248bcb13fc26dc38709b508e60d482388b37036c2cd45db82961672177c2ef0bb5178e14883d3078917861aa83c501560f1a2eac30106ed08f611e83aa8ba30c5c1d345cd817e)) (q (ReplayFast.packedGroup 6 0x103c1d8826f0b5d00160bb8007000a053c0ba84a8800b17940b9800701c205dc0c8859302e6001c07082cb000a03a40bb819100220e3c240847708fe0fbc2a6845b006213ac254805508d615bc058825300ca0ff41014031800e03841658173000a03a40bb8187032217c4008814b031208442e18113079e0e3c24083ef08ee153423f845b0062012c23e83e906ce003c0bd817d028605e41fd83e507ee11540ae80550ade094c1014143899e01d60bf85f080970e3c23e83e9030e0d9c0c4848107de003c23f845b08ee118416585c30296055c25484b502f605f40bc83e508da012c09a80cf01b212dc18d828b06c500c616585c302e600c420d84ba802305cc16585c30be2052c0a182dd00ea0b9417682e7032a05fc26484d3002213420cac0f702ae12e425784b7002306a416c82b500220b5203ac38700e906460a584ff0be212f40ab84d502ff03542d24177800e052c0bb814d02ea1674261417782ee17920bcc1f70b5a1874151417782e6001c0a5864081d3170c1e8859701fa03a4259814f09f5059606d857a82bf107410140ef870e13d2026c17509e9001e003804d070a03ba089c1630c91040e30686010761040630683b1060a17fa077c17301de04041e884f30a6a05d427f85f102c601bc2fe80bf00aa11ac19b807e82030b2c2e1817309e605d427f8163028618341d983b104960c242ff40fd82de1822077c06309e501360038385000a14fa003c00702ea0134274409187a21822026c04d000e05d40bb84f301de05cc1af82cb0b86165c27584e3017e01cc254805501fa130c04880ff8a8e05a42a1409180aa02fc2e5838f05e204a42408091082a01fa07ec35f024e15441f385470a86065406c80f280e7165c27580bf06be01cc128863506ba138407d855107e503ee16e84e50a8d01ce0b7859709d602fc1da80fd01f610e414a820b00e6093a07dc35f08a60cbc07d40fd86be0a0c19e80fb8a86154426140ef82e605d403a84f281d70d6c21240318b2e119c018853280eb13c42c6838309dd01360038175000a13d2016c29500e9001e2f280070047164c2974007804605cc0708163000e190421e4007805a03840b985f100de008c003804d00aa013c03f8411088e106a027c38709d501360b98163070e1662003c1730be20134037853509e614840bd817d009e015412d807f08220acc2048447085e115c03682190c42001a027c4bd0c9a013a070c0050199008e002802302e60384074c53107a2058c30683b10766050c184827a81c305cc00280230b2a0f44066c0cd09e901fe12d807e805b00b402bc4f1070e14ea016c173000a00b4011853109f60f3c0b184270c1a0ec412585b2805b05cc002802d0046179400281730422015c27a83cf02c60f241e384270c1a0a541a98635050d015e00281730422015c1c3853f079e058c20781650c8d015e1c380570a7d03361c3853e80af0f3c0b1860c80630f241e3860d052a00be1a981cc805b008c29e85950a6214b427d81630c1a0ec41a3842680470e441ce850080130e641cd853b0a5e12f406685fe800b0b2c002805701c2008c017839907360de4016815102ee05e40ba812b0872138c26f849709da002401884c3071e036c19d82dd058d038600280e901c2008c0178379000a136c0a8817509d602fc12c8615070617b41c784ef091a123c16e8355088e116c10982a3035e164c21284e081c3001407080e989fa05d427840e1804600bc002817309b605d42c9809587320e6c21c83d3052203341e584a906aa111402f8094819b0f4c14880bb83f609e41e582b106b2030a057c0c304f2080204ac29106f60924302402f800a0b2c01780578b92140a017c023074605cc017802d02a205d427580bf04b20e0c2b084ef05120f241e6835507ad00b60168022805f008c2c9802302e6165414883d3079a00b40a8817702f205d427184df092e13c409584ed0012130c018802f071d00c62408477086e155c32c8313063a15e420f8482805f13c42a382ed06b6122c270819f046a06a4146400982a2049c18f83a7092210dc0c880b5001100b600284da8047001427f817509e500260a883a7091a111c24883ed017602bc1f8802d0202008c004402d81de03ac02b81d0800b001429082cb000a149c1ce8173005a147405f821708ae155c2f6843f02961414258402d8596149c1c2851b073a070c0e081bf006200bc01681e503c216541e9851f012a11ec32e8413096201bc05a815b00aa098c03f83eb091e158a04ac159024e0c7c1b2846f004b155c1d34005859600140ad8159004a0e7426c861f098100960b9800502b6009400984a8804b00140ad8025070e12f2012c173000a004e0a58504800b004c1658005073a16fa002c013000a02d40128161087500960098005016a10ec0b98504804709840e982128013040407f80090045004e0b98005059602d401240118616044a002c005049a001409c82cb021600441c38445012a05fa008c011000a098c0668013012a1112066c26300aa124420a808301fa085205ec54b00d9001600282cb02e6009601286028127141425e40138cb2004c19283aa804b058425e40138a22126405e4005802205cc1658005021605ec0c8842f070a155c1d383a9063e004a002c011059600140c88387085e0e142ab83a707520c7c0b9801387b2) (ReplayFast.packedGroup 6 0x2d402a815704b60a6c26a823f00ca14ec0fa85c5098e117c29b83ef02d211ac0d6805f007e1494297403f8006052c25e815709aa0b2c2e1803100ca14ec0fa84c70a6e15fc01f83bf045901961e78334807f000c25e815709aa03540a58652803f006c28b82cb0b86000c0a5800500f6024404d83390a6a14ec09380bf031e10cc1f4842b0b4614da00dc53f0006002e0ad815902a20ce427f4003800600f2004c0650a49000e00480b5000a000c005808d031a0e1c06084f507a213aa005c0030012015405a8005059613cc0c6842f086210d4159854d0812116c03a853b003e0f4429a846b00da15bc12d8525007e01fc04b80830b8a086412182030016006a03ac3cf07a601d2001c009016a00140578003031a013c060c42f0a9a106a001c009015e14d412d8055016a001416580e3044a03a429d80c1031a10bc21884350566102422d807f010611ac03685c5053a023c00182430036080a074c009015e03a407182cb0b8601ec108807701fa0d542f0863f050e04b40eb40fd804613ca075c12d06e901de1d9858f0b5e18fc105829506b2093c1e4814100ee0612074c53500aa001429f8075085e156a072c22f037206b2057c0af0b26038e05884f2815f0b2c004801f0b8602d400280af031a10c41c3856b02f102be1658009003e170c2cb82910c7213cc057806f04ee099c2ff835b004502be16585c301c6058c080401f816a001405780b5000a007c29f406f80de163a071c2670416093c0a083b2815f0e1c00f84f4814f06b4039408d816a001400f404583f60d5417b860707960dbc02280ae803f007c0c6406f8b2e0a44037809f0c7204740c2406f8b2e0a4418880370c720ac41b6806e80e7082c14a855280df07640f340098c8a023403782cb0012170c00280a701c6013c05f818d086215ac1c1838f070e164c27782dd05da0b9c2768073056a13841de842481c70f3c069c38709e1029e0b782cb0b86001422583b10c1a09bc05380d305ce0e3c24084370316063409380bf0c79034e16585c3070e040c27840a7814e02ee1c384ec814f09bc19581cc80df001404680090a6a02fc0c6843508b610c4204842f08c210b408882cb0b86026c29d84f302de029c29b80d30a2e036c1da8015017a0ce426a84ff02e20cbc2ff838d017614bc105824f00de04f205ec21101ee0e2c29c82f9017a0cfc183838d060a109429740bd83b207740de82390375005600a80e30179036e319838d0a5e0e2c29c82b905f203aa069c0bf0596170c2e282e904a2175c0cc40a7814e002205dc29501630e3429740ad876a184416340a781b205bc32840a5813e061204dc16f00210236165800907a203f425e82cb00120f4407e843a805f0f4c2ee40298bc20612004c029019a002421d838502c2026c0b5808d005e161204dc0d3009d00be1e9802e811b00141c384c3022613c2017c291000a00bc046839b07320f041c38439014e045418780ad012b15741d3408d805e0a442f1838706a60d640c280c3014a04540af8438805f16541c38094801312f4279816102d613541c6800509fe122429a82cb09e6026c305853b097a14bc148800902ee0e6c1cc85ff022a030c08c82d700470e2c29c4009800a122429a82cb0c160024011402980520e14014838d09e500a60668029000a12240178387095213ac1e984f10256044c276859b098500be002802f091200a416584bd09e6182c04d815c805303340028489005202260a184ea805300bc0028211011a0de41cd839900520f041e180bb09e612a421c8089074e0c3c05384f10256044c27680b1098502ee0028387042212f42ff8089074e0c3c053853b0632026c05884d4814f04540fd804506e9022613c8491011210dc0ed8617031900a6046839907360de40028211005213a427984a908720a4405d84f10256044c27684c301b60cec0534029805e00141c3839907360de410884bd001217fc1af809b04f213540148089074e0c3c18c80b181b6029e0b2810901ca0692044c4870922044421b813d01120632046c02f0272001401180e909d213cc26f849709c612a414883c5023a0614061808d014e05e42408477086e155c0c583a90162094427883110c560d4c08a81ad0a9e10e20bcc38f070613bc31584cb0bbd05de14885e306a604740c280c3014a04542ff815f841617ca074c387027214bc14883c5023a061405280a701d1057630f84d481d312f402c85d280471654011402f805e0e742f2402f805e1792070c0d508b902be0ef82b0805f038401780cd015e057400280e882bb034c0a1c3870a69034e0028488815f19141e983bf000a02bc27484f1072a044c06940af870e0a6c0c080050596182c06180af0227049c18f85ba805f0604002811309ea060c01780e9891213aa017c4e90952030c14883c5072a00bc1a284f101d2034a089c3870225045613c84708227060429f8183000a044c2448534822714bc25e829101860f141a2802f0a7602bc074c127063e062c21784330aae0fa41d583a106c902be25e811509a900be061820104d202bc01740e18a0a1912058c31d0cb2107a03ac53f0b8214d2032c567080d0016002803d859618da00cc03d0699001e2b8801902bd00160708005000e05dc0b983850097052c25e814f02ae13fc03a84d48063052c25e853502ae0f441c94011879e))) (q (q (ReplayFast.packedGroup 6 0x14d417d800d801a005627f801380b61762006c17502aa15642ad4007844a14a400f802b005a06b2002c00d000a135425e801309e602c427980150a6a00640ab862708660fa42178461000614a410280070a6e0c6c2158517046600a429c82df005e008c0134029846608140d48226804f055c3138431081200a2011c0030a52055c313843307d210ac28b8233040a017c2c58022800f000c294839101b2001c25f81a10209001e0018529040a08940ab85350c4e10d422d8431081210cc05a84f30a22148424c83b90a2e17142a4825104aa001c028822303460dfc20b82b5014e17fa003c571024e01b42328007002e080c0bd844f089a0f741fc80df01da0d24087401981620b740ab8627086a116c21983e9086210242178461024e02d400185290a22126410280190a6e0c6c215851705f208cc29c8027005200be0288577043d00a605a8068804f081416e805f00c203940f9828904aa0a7200cc2f300450056001852907220f4413983b302c6000c294827307a213cc1c8806f0161004e00185290a7613cc00980b1079e0e4403b826b0c4a16bc1a9848506e20a5c0964013802613ca006c00509aa12f429f80150a6e00341908157016a006a006c53f002a14dc26a8321000a12f40ab84f30a76009c12f83ab0922123c21b845b0ab605cc0ba84ff073a003429c8355079a0a2405b400d89e6001426a853f002a14dc01384bd0642097c0ab83ab092210dc2ad817509fe02d41b48121024a126429080b30066110c0b983e1091e116c246846307de047c29d851100060b3c014800d005e018c292806b00a60062017c39d0a7614bc2fc837f005e00c41e68353057500c614483bb053e07bc0fc8373039e0c1c1a1402f8a760f241e38289052a0d4c14f81070bfd0036190825f02ae0eac246846309220fbc05a83690242049417185f7001a08f415e80d103620f7c03540298a22126416e8301057a0afc28b819b01a20f72013c53b09e6000c29483b90a6a182c013838b0a720d54210802d005206ac0fe82370b56028401d844107321782014c3550b62116416d818306f2046c014402d86aa0a4431f8485008a17fa015c291005e12142204027802614ea00fc5290a5e17e411885e8802b001426a84bd0a7e13cc06c8015061e0c7c29d80390045005626a8157016a005400dc1270b71005606c84d502ae02d427980030a5214ec17e801504be0eac248848f086e116c2ad817302ea13fc14e8289083215d400d83cd022e0dac0a482cd00f218c200ac0030a52036429d82fd0aea006c00a853480370de41154015800614a4162801b002a14e200dc2ef0c5606aa00ac00309e614a416781ad003e02c2002c01507220e8c03d80030a52135413f80270056052c0a684ff00ba006c01a8005019100ae0138535000614a403d83a304fe13cc1c8844b00ba05bc1e783b50a76189c21983e9071a14bc2fc8591044208cc28b842b0a6e0d2c1618298804f000c03d83a304fe0e441e8844a802b004426a84f30a7e05640018529017e0a6c01384ff02ea06342178557002a162429b401582ea056405f818d071a000c2fc842f0aae14a400a84490a75005606c805d05fa15d400a837f056a008a013c05d02b201ec1ce81610802036404980710ad214dc0b9809d0642063412885a0803f08c424a401b82c2174200ac37906f60e6c16382e10bfd004e17b80228023000c29484f30a6a09d402e838d0a5e17e4118821c801314a402f80630a5e17e41188580800b01c40094003807a001400880090006136c0a7843a80230024002861f000600740a685e4800b002400d8005016a10ea002c01b00220024002802b06be009c00a818f086215ac1c380ff071d00560048011003600ac013861b00a20d7c0918129003e0e1c27184a901fe096c1c782f1070a11fc22d8014803f002400f804e8057004400d82cb0b860024001814b00560194069402b8012009e001801d02ae10ea00fc0110012000c1e883870265006e16580110012000c0a5801b017e0244027401b876e006c16580110006052c2e18009000a0d7c00f818f086215ac1c3838f0b26150c176802d0506138407d8438803f049c00ec3870985006e00882cb0b860024001814b070e13c421383cf0bcd00460018011073a0e5c00d85010006053c0a580e08037000c008839d072e000c2ed815b02a212aa008c011003603bc004401b8012000c0ad843a802b023c201401180061314008861f0006052c108805900e214140a381810306004c14280f48027022c02180868023000c0a58015002609e413481cd00e2051c186837f041a004200ac0030296009a009c0030296004c0c080c300b211d2008c009070a14c40ac84cc8013007c00d8003002212f4018805504b613cc00a80090a5d005600184bd029e13fc0ab84d501aa052c09a802b0596170c03280310536084400a8183025e007401f833d0bfe0a5414c820f075a0f140f682d105a6039a01fc0d5026a00ac1d883bf041a01242b682290372169c11781b5059a0aea00ac04b0005004627980b100360e24165801b0006052c04885350b86004429d80bf09e6007c002814d024e13fc0c7802d0862102400a803f017a036c193403f81b20bfc1a580ac803f000c00f84ff029a053c26a861f0979007e00d85170596170c001814b042213cc00f84bd0062) (ReplayFast.packedGroup 6 0x406483870106039403d401d8aee0882000c0cd0106007c0258003000e0004005801c8083097c2c1403d80ea170c01e80b5076200dc2d78056807b018429d4011842200441368573058100ae05682e700ad008e02c85fe803f02b4041807f011200ac00f805705ce00f40238023009500f62e1805300ea025a015c08b09ea020c04480ad00fe00f4015401b8642006c02b403d80ca015c020803d0b2501960ad812a8057022403f806500ba00ac2c9402582b20c84012408b870e022604180798002128a00ec07900ba0072043c02d00720dda03fc07f010501ee03d800680ff0294003407b8006128a036c55706420e92031c38701c1011e2e180530192025a01ec03d00fe0814043806d00c6073402f808b01120244023807a80c7016403180a2816b01d41d940b3860e0dfa056c0bb0a6d00860f88020809b01342804069805a01a2054c1570c86062c00f812700ad028e01e806e814314a404fc4a30006141a04ec05f00b20732046c1b3036e02f2044c0a901450086191825d0042065c0ea4085813a028415e40838a0e02061c384dc80ff0814043803d045101f609685d480f701ec063407981ae191203bc2810c8901d60b7864480e301c43224073879a18da037c3c50c6d01a61e38636807f00fc31b4067830218da031c3530c6d00b6016863680c30f3c31b405f873618da02cc3990c6d01561ce8636804702d4011400183920002009c1310025014e02c863680a30584322404180ce18da01ec0750c6d00c60208119006100de1378644803f007c01e4027862a0afa00fc027006e01a400f4037806e01e40e64037804e023400f4027806e0e0c013839100be16bc03b808d019500de19980790722017c0698050804f01e4013807700a6009c031801e804f0e4402f8051006e01fc013808300de01e40e68073006e01bc03c81cd00be0e4404183310102015405b4037872200dc02f83c8806f00dc283839100be02b201bc0a500f2017c01b80c5000d00de030839100be01e419981cd006e001c04b814103d1018603c839100be01f4003809700c202cc0448333013e031c04281e9039901f603e80a58006012a03ec39100be01e403e80a5011101f6046806901e101e602f835307220f141948353003e0ca402f807900fa03aa02ec05d0c890196032864480270c0400940b380b202ca072c05b003903161dc85c7018a0732071c4a5000614aa070c4dd09ce000c24e400d81ee003200ec64b00390016002801c81bf18bc00e40dd81ee0d0206dc0f701e9035606a801c81af05ac00e40d380ee0732065c091008e0292025c009094500ce019804a819305b400e40c584fa007a061c0d70039028618a8323014103061518241054100ae1028087043900460158010803b007426a40bd84d6086a051c0a3049d02961e283c90306047405240b78112024403f823a802b005427c4055840e016c206822100aa069a059c061075d02c60a983a6815f053431140ad87060142003c0070a5101260248166814f01242bc40a180920fe204ec04907f5026e02483de811f170c0e483810b85012604d8520808708cc25380430092091c0ce406d80de01b404740478122011c047409b870e138a04bc0610765024e14d81ea81130ac40444091855e0222047c2ad01110236133808881170994044408784620222041c2a901110206155808880ff07f4044407d854e022203cc293011101de147808880eb0a44044406f83f60222036c271011101a613b808880cf0f4c044406584ea0222031c2a501110186139808880bf0f54044405987a2022202ac2370111014e19981cc80a300b41e2402382ae154200cc0190045013e079802280971094011404986a2008a022c5b50045010e0d4802280830d5c011403f86b6008a01cc2f7004500d6179802280670bd4011403185b6008a017c2d5004500b61aa802280570ae40114029856a008a013c2cf0359008e29c838709dd007e1e7858e8017002c26b4019856a102a000c0010a81005e11082e1034d00560b084ac802707fc1bb4011873e0dfa007c385094100360e381cb067d002e0ad825f08f2003407b815b00161734085825f017e0e3c21f85eb0922123c0f1809907de116c00782a300820d84062400d82b6002c2e6810b04be0e0405f801d024a0e141c3843f0bd6121c24881e3013204441f78415001e0ffc2db84510406090c09f80f90101002e2178557087d00261c3849c800f0e1c2734005865a183a000c005000614a4000816d0c3100060028001000600342944001800e001400a853f01aa002c0c6842f0aae000429a80030a5216f421f84bc8003000c294800b031a10c4204842f0aae10b4088842301aa13cc1dc829b0012182c00880b109e603dc112801309fe000409e806700fa0ea2000c13701ba144424c85cf0276032c086838b062611cc00b8000802b13cc0018529000a035400a4007800614a40028007072205b42fd862c8023004425e4007800e038a006c0b505f5001e002853f09e6000c29480d50016001c29d801906320bec05a801f001a14d200fc2910832025200cc0030a52002c06a859f016a006429a801f0a2e08cc249401f84be02d400185290b8a117c21b855b002b05d400a4019844a000c294801f0522106400c81ad05e60ad4291809480330bfc15b8586800f035429484f3000e)) (q (ReplayFast.packedGroup 4 0x15c03085c3003e000c05c8001005a01a40378173051202ac054812d086a021c22d81ef0541001e00f8079015a000c0008007001b0b9c1a74007803e01e40018057002200340038383005a016c00d80130016003a009c3850a61004602b800d000e0e0c03085c3060200b4034806f0026016c055803b003601f4018808d012500361088062801303440d8809b00d5000e00180810019000e056800d0022000400a805700560c6c001807700ba0e3c23b820908c20072001c0070006002200ac0750b86018405a860d076200dc2d9400d8022170c000850700ea00f41af84a30006001c03b805d076a00341048221002e02cc0ce4011800202b4023801100ae00540778387004a03841c1805d005a006c2c9402589c20bac01285648037081411980330086087a00ac081008d004605680470002007c18d82e7002a006c25280e3017e02bc02e8551071e14040a58477026a118406782090bde004200dc35f070e056400d80bf0939005602380ad05ce007c000831b0a12012c02e838f08ee11842ab80b1002a04d406782be809702b4173800704b201b42b240478002007c05685070a7e13cc1908159013e128c00380bf009613fc0288209008d012e0ba8094808f0154038837f028a051c033830d01b50006000804701aa03242be80e0808f) (q (ReplayFast.packedGroup 3 0x40618029006a037c00281cd00be1552004c001005200d406c8019059200bc0d1802d007e0372003c001005200d406c82c90346164c04e855e80030b2c000400380be008a000c0830006000400f80ad00f20034003801f00f2000c0008157017202b402b800f00160bac1c18039005a0024187832306420c5424d8513071e172c240847f023e0484092843708b60dcc32181ef0542030404c80a680130bac0ab80b90b960e3c0908125090211dc23f847d086e0fbc230855708b600843218193008205cc24d84a5009a13d402a817d00e60a2414e82a104aa0124042802703360022005c5190016127a007c0790706) (ReplayFast.packedGroup 2 0x1120e0c00180010141000e03180018006023c00680050002002c00385550011000600c8000801b00a4000400b809e0002004c6310001001e1958000800b03640004003800e07240028001005200d406c8009059201140d581a30006157a002c1c90009001e1c08006800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460461 : (runProg 5 (evenMask 217) (s2460461,get4 s2460461 0) p2460461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h58 h59 h64 h73 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2460461 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z2057,Z3390,(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z676,Z2374,Z3864,Z676⟩,⟨Z1100,(R u84 Z2692 84),Z4063,Z1100⟩,⟨Z1594,(R u59 (R u57 Z3000 57) 59),Z1594,Z1594⟩⟩,⟨⟨Z267,(R Z2168 u122 122),Z3545,Z267⟩,⟨(R u71 Z740 71),(R (R Z2460 u44 44) u64 64),(R Z3952 u76 76),(R u71 Z740 71)⟩,⟨Z1184,Z2771,(R Z4126 u124 124),Z1184⟩,⟨Z1752,(R u121 Z3150 121),Z1752,Z1752⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z2278 37),Z3675,(R u7 Z344 7)⟩,⟨Z778,(R (R Z2565 u49 49) u58 58),Z3979,Z778⟩,⟨Z1476,Z2803,(R Z4166 u124 124),Z1476⟩,⟨(R u37 Z1879 37),Z3252,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z499,Z2346,Z3776,Z499⟩,⟨(R Z942 u20 20),Z2649,(R Z4038 u91 91),(R Z942 u20 20)⟩,⟨(R u90 Z1532 90),Z2878,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3325,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 (R u73 Z2100 73) 121),Z3434,(R u1 Z41 1)⟩,⟨Z702,Z2382,Z3874,Z702⟩,⟨Z1128,(R u101 Z2736 101),(R Z4077 u96 96),Z1128⟩,⟨Z1609,(R u59 (R u57 Z3012 57) 59),Z1609,Z1609⟩⟩,⟨⟨Z293,(R Z2219 u123 123),Z3610,Z293⟩,⟨(R u71 Z749 71),Z2472,(R Z3963 u91 91),(R u71 Z749 71)⟩,⟨Z1202,Z2781,(R Z4137 u124 124),Z1202⟩,⟨Z1799,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1799,Z1799⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),(R u101 Z2307 101),Z3713,(R u73 (R u65 Z415 65) 73)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2591 u122 122),Z4005,(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1499 u89 89),Z2810,(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u101 Z1892 101),(R Z3260 u123 123),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z2359,Z3820,(R (R Z569 u28 28) u44 44)⟩,⟨Z1023,Z2659,(R Z4042 u91 91),Z1023⟩,⟨Z1536,(R Z2885 u64 64),Z1536,Z1536⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3333,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2117,Z3454,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z716 7),Z2414,Z3879,(R u7 Z716 7)⟩,⟨(R u71 Z1163 71),Z2754,(R Z4097 u124 124),(R u71 Z1163 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R u121 Z3132 121),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z2250,Z3616,(R u7 Z316 7)⟩,⟨Z765,Z2485,Z3969,Z765⟩,⟨(R u84 Z1227 84),Z2790,Z4145,(R u84 Z1227 84)⟩,⟨Z1831,(R Z3206 u122 122),Z1831,Z1831⟩⟩,⟨⟨Z440,Z2329,Z3754,Z440⟩,⟨Z871,Z2621,Z4011,Z871⟩,⟨Z1504,Z2833,Z1504,Z1504⟩,⟨(R u37 Z1910 37),Z3293,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u73 Z631 73),Z2366,Z3829,(R u73 Z631 73)⟩,⟨(R Z1046 u5 5),Z2676,(R Z4046 u91 91),(R Z1046 u5 5)⟩,⟨Z1546,Z2907,Z1546,Z1546⟩,⟨Z2022,Z3351,Z2022,Z2022⟩⟩⟩,⟨⟨⟨Z159,(R (R Z2143 u44 44) u58 58),Z3506,Z159⟩,⟨(R u7 Z725 7),Z2430,(R Z3933 u124 124),(R u7 Z725 7)⟩,⟨(R u71 Z1172 71),Z2764,Z4112,(R u71 Z1172 71)⟩,⟨Z1726,(R u121 Z3142 121),Z1726,Z1726⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z2272 u76 76) u124 124),Z3620,(R u71 Z331 71)⟩,⟨Z774,(R u121 Z2525 121),Z3975,Z774⟩,⟨Z1447,Z2797,(R Z4159 u124 124),Z1447⟩,⟨Z1852,Z3211,Z1852,Z1852⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z2341,Z3760,(R u90 (R u73 Z472 73) 90)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z2644 u123 123),Z4016,(R u90 (R u84 Z905 84) 90)⟩,⟨Z1515,Z2841,Z1515,Z1515⟩,⟨(R u101 Z1934 101),Z3318,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u73 Z644 73),Z2370,Z3860,(R u73 Z644 73)⟩,⟨Z1079,(R u84 Z2683 84),(R Z4050 u96 96),Z1079⟩,⟨Z1556,(R u121 Z2939 121),Z1556,Z1556⟩,⟨Z2034,Z3382,Z2034,Z2034⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2060,Z3427,(R u1 Z36 1)⟩,⟨Z678,Z2375,Z3866,Z678⟩,⟨Z1101,(R (R Z2722 u49 49) u61 61),Z4064,Z1101⟩,⟨Z1595,(R u59 (R u57 Z3001 57) 59),Z1595,Z1595⟩⟩,⟨⟨(R Z269 u5 5),(R Z2169 u122 122),Z3572,(R Z269 u5 5)⟩,⟨(R u71 Z742 71),(R (R Z2461 u44 44) u64 64),(R (R Z3957 u76 76) u124 124),(R u71 Z742 71)⟩,⟨Z1191,Z2772,(R Z4127 u124 124),Z1191⟩,⟨Z1755,Z3158,Z1755,Z1755⟩⟩,⟨⟨(R u71 Z362 71),(R u37 Z2291 37),Z3689,(R u71 Z362 71)⟩,⟨Z788,Z2573,(R Z4000 u91 91),Z788⟩,⟨(R Z1495 u89 89),Z2804,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u37 Z1880 37),Z3253,(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨Z503,Z2348,Z3778,Z503⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2650,(R Z4039 u91 91),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u90 Z1533 90),(R Z2881 u64 64),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z3327,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z2102 121),Z3437,(R u1 Z42 1)⟩,⟨Z703,Z2408,Z3875,Z703⟩,⟨(R u7 Z1137 7),(R u101 Z2742 101),Z4087,(R u7 Z1137 7)⟩,⟨(R (R Z1628 u28 28) u64 64),(R u59 (R u57 Z3014 57) 59),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z2220 u123 123),Z3613,(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z751 71),Z2479,Z3964,(R u71 Z751 71)⟩,⟨(R Z1205 u20 20),Z2784,Z4138,(R Z1205 u20 20)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z3184 u58 58) u64 64),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),(R u101 Z2310 101),Z3739,(R u73 (R u65 Z418 65) 73)⟩,⟨(R u1 Z823 1),(R Z2592 u122 122),Z4006,(R u1 Z823 1)⟩,⟨Z1500,Z2813,Z1500,Z1500⟩,⟨(R u101 Z1901 101),(R Z3262 u123 123),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z2361,Z3823,(R (R Z571 u28 28) u44 44)⟩,⟨Z1028,Z2661,(R Z4043 u91 91),Z1028⟩,⟨(R u90 Z1543 90),Z2887,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3337,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3456,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z719 7),Z2418,Z3881,(R u7 Z719 7)⟩,⟨(R u71 Z1167 71),Z2755,Z4099,(R u71 Z1167 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z3136 121),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2251,Z3617,(R u7 (R Z317 u5 5) 7)⟩,⟨Z768,Z2487,Z3972,Z768⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2793,Z4149,(R u92 (R u90 Z1328 90) 92)⟩,⟨Z1845,(R Z3207 u122 122),Z1845,Z1845⟩⟩,⟨⟨Z451,Z2330,Z3756,Z451⟩,⟨Z883,Z2633,Z4012,Z883⟩,⟨Z1509,Z2834,Z1509,Z1509⟩,⟨(R u37 Z1912 37),Z3298,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨(R u73 Z632 73),Z2367,Z3830,(R u73 Z632 73)⟩,⟨Z1058,(R u84 Z2677 84),(R (R Z4047 u91 91) u124 124),Z1058⟩,⟨Z1553,Z2908,Z1553,Z1553⟩,⟨Z2025,Z3353,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z2164 u122 122),Z3524,(R Z164 u20 20)⟩,⟨(R u71 Z733 71),Z2435,Z3935,(R u71 Z733 71)⟩,⟨(R u71 Z1174 71),Z2766,Z4116,(R u71 Z1174 71)⟩,⟨Z1728,(R u121 Z3143 121),Z1728,Z1728⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z2273 u76 76) u124 124),Z3661,(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z775,(R (R Z2537 u81 81) u97 97),Z3976,Z775⟩,⟨(R (R Z1469 u25 25) u61 61),Z2798,(R Z4162 u124 124),(R (R Z1469 u25 25) u61 61)⟩,⟨Z1867,Z3245,Z1867,Z1867⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z2342,Z3762,(R u90 (R u73 Z476 73) 90)⟩,⟨(R u90 Z908 90),(R Z2645 u123 123),(R Z4034 u91 91),(R u90 Z908 90)⟩,⟨Z1516,Z2843,Z1516,Z1516⟩,⟨(R u101 Z1935 101),Z3319,(R u101 Z1935 101),(R u101 Z1935 101)⟩⟩,⟨⟨Z652,Z2371,Z3861,Z652⟩,⟨Z1089,Z2685,Z4057,Z1089⟩,⟨Z1558,(R u121 Z2940 121),Z1558,Z1558⟩,⟨Z2051,Z3384,Z2051,Z2051⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u121 Z2093 121),Z3430,(R u1 Z37 1)⟩,⟨Z681,Z2376,Z3868,Z681⟩,⟨Z1124,(R u101 Z2729 101),(R Z4069 u96 96),Z1124⟩,⟨(R (R Z1600 u91 91) u96 96),(R u59 (R u57 Z3002 57) 59),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨(R Z270 u5 5),Z2170,Z3589,(R Z270 u5 5)⟩,⟨(R u71 Z745 71),Z2462,(R Z3958 u76 76),(R u71 Z745 71)⟩,⟨Z1196,Z2773,Z4129,Z1196⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2299 u41 41) u61 61),Z3708,(R u71 Z368 71)⟩,⟨Z799,(R Z2588 u122 122),Z4001,Z799⟩,⟨(R Z1496 u89 89),Z2806,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3258 u123 123),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R Z519 u9 9),Z2356,Z3783,(R Z519 u9 9)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2652,(R Z4040 u91 91),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1534,(R Z2883 u64 64),Z1534,Z1534⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3328,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨Z61,(R u121 (R u73 Z2106 73) 121),Z3439,Z61⟩,⟨Z705,Z2409,Z3876,Z705⟩,⟨(R u7 Z1141 7),(R u101 Z2745 101),Z4089,(R u7 Z1141 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u59 (R u57 Z3015 57) 59),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z2221 u123 123),Z3614,(R u7 Z306 7)⟩,⟨Z758,Z2482,(R Z3965 u96 96),Z758⟩,⟨(R u84 Z1215 84),Z2786,Z4143,(R u84 Z1215 84)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3198,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),(R u101 Z2311 101),Z3752,(R u73 (R u65 Z424 65) 73)⟩,⟨(R (R Z833 u25 25) u49 49),(R Z2593 u122 122),Z4009,(R (R Z833 u25 25) u49 49)⟩,⟨Z1502,Z2831,Z1502,Z1502⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3263 u123 123),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z2362,Z3825,(R (R Z572 u28 28) u44 44)⟩,⟨Z1030,Z2664,(R Z4044 u91 91),Z1030⟩,⟨(R u90 Z1544 90),Z2888,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3338,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3458,Z141⟩,⟨(R u7 Z722 7),Z2420,Z3901,(R u7 Z722 7)⟩,⟨(R u71 Z1169 71),Z2760,Z4101,(R u71 Z1169 71)⟩,⟨Z1712,(R u121 Z3137 121),Z1712,Z1712⟩⟩,⟨⟨(R u71 Z320 71),Z2254,Z3618,(R u71 Z320 71)⟩,⟨Z770,(R u121 Z2516 121),Z3973,Z770⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2794,(R Z4150 u124 124),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z1846,(R Z3209 u122 122),Z1846,Z1846⟩⟩,⟨⟨Z453,Z2333,Z3757,Z453⟩,⟨(R u90 (R u84 Z901 84) 90),(R Z2641 u123 123),(R Z4014 u124 124),(R u90 (R u84 Z901 84) 90)⟩,⟨Z1510,Z2837,Z1510,Z1510⟩,⟨Z1931,Z3304,Z1931,Z1931⟩⟩,⟨⟨Z635,Z2368,Z3854,Z635⟩,⟨(R (R Z1072 u69 69) u81 81),Z2679,(R Z4048 u91 91),(R (R Z1072 u69 69) u81 81)⟩,⟨Z1554,Z2909,Z1554,Z1554⟩,⟨Z2028,Z3372,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z2166 u122 122),Z3534,(R u84 Z186 84)⟩,⟨(R u71 Z736 71),(R (R Z2458 u44 44) u64 64),(R (R Z3943 u76 76) u91 91),(R u71 Z736 71)⟩,⟨(R u71 Z1175 71),Z2767,Z4118,(R u71 Z1175 71)⟩,⟨Z1749,(R u121 Z3144 121),Z1749,Z1749⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2274 u76 76) u124 124),Z3663,(R u7 Z340 7)⟩,⟨Z776,(R (R Z2562 u49 49) u58 58),(R Z3977 u124 124),Z776⟩,⟨(R (R Z1470 u25 25) u61 61),Z2799,Z4163,(R (R Z1470 u25 25) u61 61)⟩,⟨Z1870,Z3246,Z1870,Z1870⟩⟩,⟨⟨(R u90 Z485 90),Z2344,Z3763,(R u90 Z485 90)⟩,⟨Z917,Z2647,(R (R Z4035 u91 91) u96 96),Z917⟩,⟨(R Z1525 u26 26),Z2855,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u101 Z1937 101),Z3321,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z659,Z2372,Z3862,Z659⟩,⟨Z1092,(R u84 Z2686 84),Z4061,Z1092⟩,⟨Z1559,(R u121 Z2942 121),Z1559,Z1559⟩,⟨Z2054,Z3385,Z2054,Z2054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u121 Z2096 121),Z3433,(R u1 Z39 1)⟩,⟨Z701,Z2377,Z3873,Z701⟩,⟨Z1127,(R u101 Z2732 101),(R (R Z4076 u96 96) u124 124),Z1127⟩,⟨Z1608,(R u59 (R u57 Z3003 57) 59),Z1608,Z1608⟩⟩,⟨⟨Z287,(R Z2217 u123 123),Z3599,Z287⟩,⟨(R u71 Z748 71),Z2463,Z3961,(R u71 Z748 71)⟩,⟨Z1197,Z2780,Z4130,Z1197⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z2304 101),Z3710,(R u71 Z369 71)⟩,⟨(R (R Z805 u76 76) u96 96),(R Z2589 u122 122),Z4003,(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1498 u89 89),Z2807,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u101 Z1891 101),(R Z3259 u123 123),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R Z567 u28 28),Z2358,Z3801,(R Z567 u28 28)⟩,⟨(R u84 Z1019 84),Z2658,(R Z4041 u91 91),(R u84 Z1019 84)⟩,⟨Z1535,(R Z2884 u64 64),Z1535,Z1535⟩,⟨(R u101 (R u71 Z1988 71) 101),Z3331,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 (R u73 Z2109 73) 121),Z3452,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z710 7),Z2411,Z3878,(R u7 Z710 7)⟩,⟨Z1151,Z2753,Z4095,Z1151⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z2222 u123 123),Z3615,(R u7 Z315 7)⟩,⟨Z764,Z2484,Z3968,Z764⟩,⟨(R u84 Z1220 84),Z2788,(R Z4144 u124 124),(R u84 Z1220 84)⟩,⟨Z1830,(R Z3205 u122 122),Z1830,Z1830⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z2325,Z3753,(R (R u73 Z436 73) u89 89)⟩,⟨Z864,Z2594,Z4010,Z864⟩,⟨Z1503,Z2832,Z1503,Z1503⟩,⟨Z1905,Z3292,Z1905,Z1905⟩⟩,⟨⟨Z599,Z2365,Z3827,Z599⟩,⟨Z1032,Z2674,(R Z4045 u91 91),Z1032⟩,⟨(R u90 Z1545 90),Z2906,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2011,Z3339,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z156,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3481,Z156⟩,⟨(R u7 Z723 7),Z2427,(R Z3905 u91 91),(R u7 Z723 7)⟩,⟨(R u71 Z1171 71),Z2762,(R Z4111 u124 124),(R u71 Z1171 71)⟩,⟨Z1724,(R u121 Z3138 121),Z1724,Z1724⟩⟩,⟨⟨(R u71 Z321 71),Z2260,Z3619,(R u71 Z321 71)⟩,⟨Z771,(R u121 Z2519 121),Z3974,Z771⟩,⟨(R (R Z1362 u25 25) u28 28),Z2796,(R Z4155 u124 124),(R (R Z1362 u25 25) u28 28)⟩,⟨Z1849,(R Z3210 u122 122),Z1849,Z1849⟩⟩,⟨⟨Z455,Z2335,Z3759,Z455⟩,⟨(R u84 Z903 84),(R Z2642 u123 123),Z4015,(R u84 Z903 84)⟩,⟨Z1514,Z2839,Z1514,Z1514⟩,⟨(R u101 Z1933 101),(R (R Z3316 u96 96) u124 124),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u73 Z638 73),Z2369,Z3859,(R u73 Z638 73)⟩,⟨Z1076,(R u84 Z2680 84),(R Z4049 u91 91),Z1076⟩,⟨Z1555,Z2910,Z1555,Z1555⟩,⟨Z2031,Z3373,Z2031,Z2031⟩⟩⟩,⟨⟨⟨Z264,(R Z2167 u122 122),Z3540,Z264⟩,⟨(R u71 Z739 71),(R Z2459 u64 64),(R Z3948 u76 76),(R u71 Z739 71)⟩,⟨Z1182,Z2768,Z4124,Z1182⟩,⟨Z1750,(R u121 Z3149 121),Z1750,Z1750⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2275 u76 76) u124 124),Z3670,(R u7 Z341 7)⟩,⟨Z777,(R (R Z2563 u49 49) u58 58),Z3978,Z777⟩,⟨(R (R Z1472 u25 25) u61 61),Z2802,(R Z4165 u124 124),(R (R Z1472 u25 25) u61 61)⟩,⟨(R u37 Z1873 37),Z3247,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨Z493,Z2345,Z3764,Z493⟩,⟨Z928,Z2648,(R Z4036 u91 91),Z928⟩,⟨(R u90 Z1531 90),Z2859,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u101 Z1939 101),Z3322,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z675,Z2373,Z3863,Z675⟩,⟨Z1098,(R u84 Z2689 84),(R Z4062 u124 124),Z1098⟩,⟨Z1579,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z1579,Z1579⟩,⟨Z2056,Z3386,Z2056,Z2056⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2460461 ok2460461)
