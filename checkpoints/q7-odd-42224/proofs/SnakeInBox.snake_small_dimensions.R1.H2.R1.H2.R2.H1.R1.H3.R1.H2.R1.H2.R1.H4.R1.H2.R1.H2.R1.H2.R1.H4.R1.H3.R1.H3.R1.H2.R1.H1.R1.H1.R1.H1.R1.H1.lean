import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2484682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 6107603027) (lf 1925227)) (node (node (lf 14295441555) (lf 123155503644696) (lf 14295441555) (lf 14295441555)) (lf 97318390276241) (lf 123709622509721) (lf 140203907735783)) (node (node (lf 51129505521691) (lf 117660227125306) (lf 51129505521691) (lf 51129505521691)) (lf 12819325099) (lf 1826911) (lf 16443547861)) (node (lf 123708011454609) (lf 12953575585) (lf 1876069) (lf 68727664902236))) (node (node (node (lf 10201727113) (lf 3227975) (lf 10201727113) (lf 10201727113)) (lf 59376849494028) (lf 51132995625029) (lf 62129722712109)) (node (node (lf 47832447049751) (lf 125354795368476) (lf 47832447049751) (lf 47832447049751)) (lf 3959840787) (lf 8255135771) (lf 508967238281003056)) (node (node (lf 2080595991) (lf 138551351017536) (lf 2080595991) (lf 2080595991)) (lf 138551351525532) (lf 140202833862815) (lf 16712130775)) (node (lf 15235113123) (lf 1630279) (lf 61029942616103) (lf 572024230268092478))) (node (node (node (lf 1302673) (lf 3342685) (lf 1302673) (lf 1302673)) (lf 11879702699) (lf 52232641470487) (lf 132507057873125)) (node (node (lf 48930482233367) (lf 131952670539816) (lf 48930482233367) (lf 48930482233367)) (lf 105015777091751) (lf 51133398294557) (lf 1007735)) (node (node (lf 8191210140627843104918) (lf 138552693194836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 436900847076180000) (lf 136905641238745)) (node (lf 10847144907794660253730) (lf 7315529805) (lf 9076870068535266394310) (lf 3227907))) (node (node (node (lf 11879587985) (lf 3342703) (lf 11879587985) (lf 11879587985)) (lf 35737416605737) (lf 9076798001593970114710) (lf 9298226494919463764140)) (node (node (lf 119307817394313) (lf 139649520484396) (lf 119307817394313) (lf 119307817394313)) (lf 136901614297257) (lf 123709890977949) (lf 2056439)) (node (node (lf 53330676293649) (lf 131956697071716) (lf 53330676293649) (lf 53330676293649)) (lf 140200551866551) (lf 1013431976446263456) (lf 8523833435)) (node (lf 57727649128457) (lf 15906480269) (lf 66528037642281) (lf 3244303)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (lf 32438747488291) (lf 6107586579) (lf 7449960547)) (node (node (lf 14228324498) (lf 136349643374616) (lf 14228324498) (lf 14228324498)) (lf 132503030833297) (lf 136903762026649) (lf 140203773485231)) (node (node (lf 50579682598924) (lf 131953878499386) (lf 50579682598924) (lf 50579682598924)) (lf 12953542829) (lf 53332690001951) (lf 8121147495)) (node (lf 2886000675) (lf 869299194036617376) (lf 57181383442500) (lf 8389492828))) (node (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (lf 1941677) (lf 48384216547396) (lf 68727060930661)) (node (node (lf 118207768879251) (lf 138548935098396) (lf 118207768879251) (lf 118207768879251)) (lf 12550824099) (lf 16846135515) (lf 508966138500743216)) (node (node (lf 6375596055) (lf 1867876) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 1008928926708973726) (lf 17114783927)) (node (lf 15369347241) (lf 1884359) (lf 61029808136231) (lf 140204578824383))) (node (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 4353827965996922093590) (lf 139104127639725)) (node (node (lf 48380189523976) (lf 100067101294636) (lf 48380189523976) (lf 48380189523976)) (lf 105015642742935) (lf 53332555767837) (lf 1007715)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 96114251527134608856825886) (lf 123710025212121) (lf 1121531563521933528)) (node (lf 100617059377319) (lf 5167947789) (lf 9076870068535266164902) (lf 3326211))) (node (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (lf 62126769446957) (lf 48934106603545) (lf 69826572574827)) (node (node (lf 32437539397651) (lf 116560447045686) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184537) (lf 139103322218709) (lf 2056419)) (node (node (lf 123705863954589) (lf 131956831289446) (lf 123705863954589) (lf 123705863954589)) (lf 140200551833759) (lf 7181475939) (lf 114248139091603012690067514)) (node (lf 57177826205704) (lf 62128917192721) (lf 136904835916005) (lf 3211543)))) (node (node (node (node (lf 4630618117) (lf 3326271) (lf 4630618117) (lf 4630618117)) (lf 129204227498147) (lf 14295916691) (lf 16040960235)) (node (node (lf 17044108140563) (lf 94568469331996) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607889) (lf 1117015867454570648) (lf 1144045712696983726)) (node (node (lf 14832378013) (lf 1572928) (lf 14832378013) (lf 14832378013)) (lf 16980074669) (lf 12913153249393756520478) (lf 8523800663)) (node (lf 1368227) (lf 55530505150469) (lf 128108474425541) (lf 16980549853))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228259887) (lf 14832804051) (lf 68727060930605)) (node (node (lf 100615985488019) (lf 102265856147496) (lf 100615985488019) (lf 100615985488019)) (lf 34638307581975) (lf 14967070875) (lf 132507057856721)) (node (node (lf 10805829783) (lf 2064508) (lf 10805829783) (lf 10805829783)) (lf 35738356211759) (lf 53332690051161) (lf 2039929)) (node (lf 15302230184) (lf 181426532859980) (lf 4353927054535982366758) (lf 1148555360443678910))) (node (node (node (lf 3288473609) (lf 3228009) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 122610110881943) (lf 139104396091597)) (node (node (lf 10268893321) (lf 116559775957036) (lf 10268893321) (lf 10268893321)) (lf 9076653869361651925142) (lf 68725718556749) (lf 811059)) (node (node (lf 35736342732825) (lf 139652339056726) (lf 35736342732825) (lf 35736342732825)) (lf 106115691405471) (lf 123710025113761) (lf 1121531562716496056)) (node (lf 127005875364007) (lf 3984911095072614285324) (lf 66527500755045) (lf 3227913))) (node (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (lf 62125695639569) (lf 66526963769429) (lf 69826438324327)) (node (node (lf 10404368998033204142098) (lf 126456051843126) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120780440) (lf 139103322218653) (lf 1859763)) (node (node (lf 106113677893785) (lf 136355548954736) (lf 106113677893785) (lf 106113677893785)) (lf 1581121) (lf 13060772241828668530722) (lf 16980598971)) (node (lf 15637749927) (lf 123709085556881) (lf 136904835915945) (lf 3244315)))) (node (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 981902380739747986) (lf 9224444023324234498218)) (node (node (lf 47830836387863) (lf 1277980) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 6241869851) (lf 62129856913457)) (node (node (lf 2214846491) (lf 125357211287616) (lf 2214846491) (lf 2214846491)) (lf 16980123805) (lf 140202833862875) (lf 7986667575)) (node (lf 11476983971) (lf 125908377247941) (lf 9003074085041039229124) (lf 69826975096895))) (node (node (node (lf 112161730035853) (lf 3260753) (lf 112161730035853) (lf 112161730035853)) (lf 4228243495) (lf 9003002018649834406084) (lf 59930162339885)) (node (node (lf 963857191877664914) (lf 117659019165736) (lf 963857191877664914) (lf 963857191877664914)) (lf 531458844581576742) (lf 53332555817045) (lf 8892402629997261095088)) (node (node (lf 14966579355) (lf 125358553464916) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 53332555735073) (lf 66528373178456)) (node (lf 30239724216359) (lf 15705260236) (lf 128108608413863) (lf 9408965512754617893054))) (node (node (node (lf 5436219409) (lf 3211631) (lf 5436219409) (lf 5436219409)) (lf 35737416622125) (lf 8191327264458147414166) (lf 139104127590573)) (node (node (lf 119307280507017) (lf 126455380754476) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 105180088500219139439820828) (lf 2056437)) (node (node (lf 53330676293661) (lf 136354475212896) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117047) (lf 123709622460577) (lf 8389615723)) (node (lf 1384489) (lf 14832738501) (lf 66527500754985) (lf 3244301))) (node (node (node (lf 12013723795) (lf 105563317338136) (lf 12013723795) (lf 12013723795)) (lf 132503030849709) (lf 123709622509781) (lf 13503584176538450182190)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 279255615845777434) (lf 8265136760400524181660) (lf 16712114405)) (node (node (lf 123708011454621) (lf 139654620758136) (lf 123708011454621) (lf 123708011454621)) (lf 4362584096) (lf 15772475619) (lf 16846250171)) (node (lf 15637881001) (lf 123159329734800) (lf 136905372803241) (lf 3277089))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (lf 32438613270563) (lf 5704933395) (lf 7449976939)) (node (node (lf 14295474323) (lf 125354526933016) (lf 14295474323) (lf 14295474323)) (lf 132503030833321) (lf 136903762043033) (lf 132507192058031)) (node (node (lf 51129505521677) (lf 123157785346106) (lf 51129505521677) (lf 51129505521677)) (lf 12819325083) (lf 53332690034775) (lf 1135043461982748884)) (node (lf 7084274890716363292816) (lf 12953526449) (lf 59930162520133) (lf 8389607532))) (node (node (node (lf 11275468937) (lf 3260743) (lf 11275468937) (lf 11275468937)) (lf 11879686315) (lf 51133264076869) (lf 68726792478821)) (node (node (lf 10256777031044749778962) (lf 126454307012636) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 12550856883) (lf 4501428942933745877018) (lf 4169459615997977296944)) (node (node (lf 4228112411) (lf 1736788) (lf 4228112411) (lf 4228112411)) (lf 138550948757660) (lf 140202699612375) (lf 16712130743)) (node (lf 11611218083) (lf 21878194247) (lf 57731273252903) (lf 572022031244836926))) (node (node (node (lf 1433745) (lf 3211615) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 52232641372183) (lf 139104396091627)) (node (node (lf 48930482233353) (lf 136350717116456) (lf 48930482233353) (lf 48930482233353)) (lf 105015777091735) (lf 68725718605853) (lf 974947)) (node (node (lf 1318945) (lf 139652204838996) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 436900847076114464) (lf 136905641238713)) (node (lf 10847144912193109418018) (lf 5436448781) (lf 9076870068535266394278) (lf 3252619))) (node (node (node (lf 14027071633) (lf 3228023) (lf 14027071633) (lf 14027071633)) (lf 26941055115281) (lf 1777753) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576584) (lf 102266795671606) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297241) (lf 139103053766869) (lf 2023651)) (node (node (lf 87046200935750735069642768) (lf 136354743648356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551866543) (lf 1013430876934635680) (lf 8523833403)) (node (lf 26391030841352) (lf 8707854109071898083468) (lf 13282196226605860044900) (lf 3260687)))) (node (node (node (node (lf 1327250) (lf 3260721) (lf 1327250) (lf 1327250)) (lf 58827831861283) (lf 12470404365078758055954) (lf 7449960491)) (node (node (lf 14228357266) (lf 138548666662936) (lf 14228357266) (lf 14228357266)) (lf 106114751733905) (lf 136904298930329) (lf 140203773452463)) (node (node (lf 10805813403) (lf 136351925076026) (lf 10805813403) (lf 10805813403)) (lf 12953542813) (lf 69825498701855) (lf 8121147479)) (node (lf 6644097059) (lf 1613893) (lf 59380406698052) (lf 16980599021))) (node (node (node (lf 42333143932933) (lf 3244363) (lf 42333143932933) (lf 42333143932933)) (lf 1433647) (lf 50583239802948) (lf 62129722662989)) (node (node (lf 100615985504407) (lf 139648446742556) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 14832853147) (lf 132507192107241)) (node (node (lf 6375858207) (lf 1884262) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 1144037465621479582) (lf 16577781975)) (node (lf 11544101026) (lf 15436792007) (lf 4353927054535982596166) (lf 140204578693311))) (node (node (node (lf 1140957193) (lf 3342687) (lf 1140957193) (lf 1140957193)) (lf 16040452267) (lf 4353854988144777674774) (lf 139104396091621)) (node (node (lf 396334361072549896) (lf 102266124582956) (lf 396334361072549896) (lf 396334361072549896)) (lf 135802505322663) (lf 68725987057741) (lf 1007699)) (node (node (lf 53328528793625) (lf 131955757547606) (lf 53328528793625) (lf 53328528793625)) (lf 96114251522628260181950494) (lf 123710025212113) (lf 1121531563521933496)) (node (lf 127005338443943) (lf 7315628109) (lf 9076870067985174806694) (lf 3350935))) (node (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (lf 62125695672337) (lf 66526963769431) (lf 69826572574823)) (node (node (lf 50031738724379) (lf 117659958689846) (lf 50031738724379) (lf 50031738724379)) (lf 136901614182553) (lf 123709890928797) (lf 2056403)) (node (node (lf 106113677910169) (lf 136354877866086) (lf 106113677910169) (lf 106113677910169)) (lf 7084410014100092207262) (lf 6778806307) (lf 17114833147)) (node (lf 11879653543) (lf 1513262256791060496) (lf 128108608659625) (lf 3227927)))) (node (node (node (node (lf 37384200716293) (lf 3350935) (lf 37384200716293) (lf 37384200716293)) (lf 129205167038635) (lf 14698602707) (lf 15906726059)) (node (node (lf 30238247673875) (lf 100066027552796) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 1794139) (lf 1974385)) (node (node (lf 1286285) (lf 116561118134336) (lf 1286285) (lf 1286285)) (lf 16980074653) (lf 12913288357932669026334) (lf 8523800631)) (node (lf 1400995) (lf 55531042021381) (lf 15906676963) (lf 1139548161054703836))) (node (node (node (lf 9887797121270329483268) (lf 3178833) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 121510599237829) (lf 62129722466349)) (node (node (lf 118209782145171) (lf 105564391079976) (lf 118209782145171) (lf 118209782145171)) (lf 65425170161703) (lf 14698569883) (lf 132506789224625)) (node (node (lf 12819112095) (lf 2080894) (lf 12819112095) (lf 12819112095)) (lf 35738356211743) (lf 53332690051105) (lf 66528373178456)) (node (lf 1368103) (lf 1794253) (lf 4353927053985891008550) (lf 1148555360443547838))) (node (node (node (lf 5435957257) (lf 3309933) (lf 5435957257) (lf 5435957257)) (lf 8781505959783715651750) (lf 119311441649815) (lf 139104396091565)) (node (node (lf 12416393367) (lf 117659287601196) (lf 12416393367) (lf 12416393367)) (lf 9076626847213796245654) (lf 51132995575837) (lf 679987)) (node (node (lf 53328528777241) (lf 125359358771296) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117051) (lf 123709890961617) (lf 1121530463204868280)) (node (lf 819750800968704162) (lf 14027432133) (lf 57731273498665) (lf 3293449))) (node (node (node (lf 1466515) (lf 94568200896536) (lf 1466515) (lf 1466515)) (lf 62126769446929) (lf 53332287332377) (lf 69826438291503)) (node (node (lf 10404369013426501148690) (lf 131953610063926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1116994424628641944) (lf 139103053717709) (lf 1728691)) (node (node (lf 123705863938201) (lf 138554572243056) (lf 123705863938201) (lf 123705863938201)) (lf 35738356162593) (lf 15504023779) (lf 17114816747)) (node (lf 128104984289447) (lf 132505178579089) (lf 136905372803301) (lf 3277083)))) (node (node (node (node (lf 1188963496839159812) (lf 3342661) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 26391299309580) (lf 1744981) (lf 1941613)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (lf 417811) (lf 8255168603) (lf 62129856716849)) (node (node (lf 2214846487) (lf 126456722931776) (lf 2214846487) (lf 2214846487)) (lf 16979959965) (lf 123710025195679) (lf 113039213253971785714155574)) (node (lf 12013854883) (lf 14228750533) (lf 1892455) (lf 572024230805094494))) (node (node (node (lf 253969) (lf 3342673) (lf 253969) (lf 253969)) (lf 7449468967) (lf 1761367) (lf 68726792233005)) (node (node (lf 963870386419851410) (lf 123156577386536) (lf 963870386419851410) (lf 963870386419851410)) (lf 531458844581576726) (lf 68725987057755) (lf 1085498367919390896)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 53332287299617) (lf 66528373178456)) (node (lf 56628003282983) (lf 1679437) (lf 131407143526599) (lf 3162371))) (node (node (node (lf 10805715081) (lf 3260783) (lf 10805715081) (lf 10805715081)) (lf 35737416622121) (lf 9076798002144061571222) (lf 139104127393965)) (node (node (lf 12416458905) (lf 131952938975276) (lf 12416458905) (lf 12416458905)) (lf 106115288719513) (lf 105181121531399715726917660) (lf 2007267)) (node (node (lf 35736342700049) (lf 138553498501216) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117039) (lf 1013431976714764496) (lf 8389615707)) (node (lf 26940786663433) (lf 15906480325) (lf 66528037642341) (lf 3326221))) (node (node (node (lf 12013756563) (lf 1245208) (lf 12013756563) (lf 12013756563)) (lf 106114751783081) (lf 136903762043093) (lf 132507192090855)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 549473243359494186) (lf 9298167940976811344028) (lf 16712114389)) (node (node (lf 106113677861009) (lf 139654889193596) (lf 106113677861009) (lf 106113677861009)) (lf 4362469408) (lf 15504007331) (lf 16846119099)) (node (lf 15637749897) (lf 131955422757008) (lf 1117024664621465828) (lf 3211559))))) (node (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (lf 58826892337187) (lf 6107619411) (lf 7315742819)) (node (node (lf 14295474329) (lf 126454038577176) (lf 14295474329) (lf 14295474329)) (lf 106114751766673) (lf 136904298930389) (lf 140203907735727)) (node (node (lf 17594132414476) (lf 125356808634426) (lf 17594132414476) (lf 17594132414476)) (lf 12550824107) (lf 69825498701915) (lf 2023543)) (node (lf 8264866511433774596240) (lf 12953526433) (lf 59930430971973) (lf 8389607516))) (node (node (node (lf 11275534473) (lf 3342663) (lf 11275534473) (lf 11275534473)) (lf 1450157) (lf 414379549934633028) (lf 59930565189677)) (node (node (lf 10256777044239291965458) (lf 131951865233436) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12282388643) (lf 14967087323) (lf 508967238280806448)) (node (node (lf 6375596059) (lf 1753174) (lf 6375596059) (lf 6375596059)) (lf 138551351410844) (lf 140202699612319) (lf 17114783975)) (node (lf 15369314467) (lf 21878325319) (lf 61029808365607) (lf 4686022498755334094910))) (node (node (node (lf 1433759) (lf 3277151) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 4353854988144777773126) (lf 132507057873069)) (node (node (lf 17593863946248) (lf 138549740404776) (lf 17593863946248) (lf 17593863946248)) (lf 105015642841255) (lf 53332555767885) (lf 974931)) (node (node (lf 18144022470681) (lf 123159664394326) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672815) (lf 436900846807679008) (lf 136905641107641)) (node (lf 100616656707747) (lf 6241755205) (lf 8781695141208057757862) (lf 3285391))) (node (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (lf 62125695672361) (lf 53332287348821) (lf 1957999)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 139103053766813) (lf 2023635)) (node (node (lf 87046201075363972919820304) (lf 138553766936676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866527) (lf 1859683) (lf 8255266875)) (node (lf 57177826205734) (lf 1712209) (lf 13282160193960349040680) (lf 3293455)))) (node (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (lf 10994736874783114616866) (lf 14430150867) (lf 7181459499)) (node (node (lf 14228357272) (lf 139648178307096) (lf 14228357272) (lf 14228357272)) (lf 132504104607913) (lf 1008925627905638552) (lf 1080995317913796782)) (node (node (lf 1286299) (lf 138550948364346) (lf 1286299) (lf 1286299)) (lf 16980123835) (lf 69825364451415) (lf 8121147447)) (node (lf 6644129827) (lf 55531042086981) (lf 59380608049220) (lf 16980599005))) (node (node (node (lf 42334217674757) (lf 3260747) (lf 42334217674757) (lf 42334217674757)) (lf 3288719403) (lf 50583441154116) (lf 62129722662957)) (node (node (lf 118208171548823) (lf 94569274638376) (lf 118208171548823) (lf 118208171548823)) (lf 837769598262853778) (lf 14967070931) (lf 132507192107217)) (node (node (lf 3468267126628559306774) (lf 1966192) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 35738356244511) (lf 1144036915530088606) (lf 16577781943)) (node (lf 15302197410) (lf 876621) (lf 4353927054535982596134) (lf 140203773386943))) (node (node (node (lf 2214731789) (lf 3195235) (lf 2214731789) (lf 2214731789)) (lf 12819226791) (lf 119311441748167) (lf 132507057823949)) (node (node (lf 48380659310600) (lf 105564659515436) (lf 48380659310600) (lf 48380659310600)) (lf 7010591510958326464662) (lf 53332555702301) (lf 1007667)) (node (node (lf 53330676293663) (lf 136353804124246) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405495) (lf 123710025212065) (lf 1121531563521802424)) (node (lf 127005875314855) (lf 6241755149) (lf 1908841) (lf 3178761))) (node (node (node (lf 369322658980085779) (lf 3277179) (lf 369322658980085779) (lf 369322658980085779)) (lf 35737416572945) (lf 53332287348761) (lf 62129856897071)) (node (node (lf 32437673615379) (lf 123157516910646) (lf 32437673615379) (lf 32437673615379)) (lf 864792845495894168) (lf 139103322218701) (lf 2056371)) (node (node (lf 123705863954585) (lf 138553901154406) (lf 123705863954585) (lf 123705863954585)) (lf 9371810785588751483038) (lf 7181492323) (lf 16980599019)) (node (lf 12416524455) (lf 1513271052884082704) (lf 136905372803303) (lf 3277079)))) (node (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 14430134419) (lf 16846282987)) (node (node (lf 47830433718291) (lf 102265050841116) (lf 47830433718291) (lf 47830433718291)) (lf 450611) (lf 6376104027) (lf 62129856946281)) (node (node (lf 1810589) (lf 117660629778496) (lf 1810589) (lf 1810589)) (lf 12953428125) (lf 12913288357382577635358) (lf 7986798679)) (node (lf 1466531) (lf 1459212463857246212) (lf 130307766132933) (lf 2089087))) (node (node (node (lf 9887797121271134814221) (lf 3211601) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228243499) (lf 14564368581) (lf 68726792429645)) (node (node (lf 118209782210711) (lf 1376296) (lf 118209782210711) (lf 118209782210711)) (lf 65425170161687) (lf 9224371956933029675162) (lf 1085498367919587536)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 69823350956087) (lf 53332690018337) (lf 8121139304)) (node (lf 30239321546787) (lf 1925325) (lf 131407277777095) (lf 1148555359906676926))) (node (node (node (lf 3288604689) (lf 3342701) (lf 3288604689) (lf 3288604689)) (lf 1450033) (lf 122609976533143) (lf 132507057627309)) (node (node (lf 14563877015) (lf 123156845821996) (lf 14563877015) (lf 14563877015)) (lf 9076653869361651826838) (lf 68725718556701) (lf 549504032302579762)) (node (node (lf 35736342732817) (lf 126458870415456) (lf 35736342732817) (lf 35736342732817)) (lf 106115691372719) (lf 123709890961569) (lf 2056315)) (node (lf 1035923583082487970) (lf 14832771277) (lf 66528037642343) (lf 3178765))) (node (node (node (lf 1728659) (lf 100065759117336) (lf 1728659) (lf 1728659)) (lf 91882494582086001678942224) (lf 66526426865689) (lf 13503521126143666995246)) (node (node (lf 120407194837147) (lf 136351656640566) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 139103053717661) (lf 9224480056518695862450)) (node (node (lf 106113677893777) (lf 139654083887216) (lf 106113677893777) (lf 106113677893777)) (lf 35738289045536) (lf 15772459235) (lf 17114816731)) (node (lf 128105521160359) (lf 132506252353681) (lf 132506789388457) (lf 3326235)))) (node (node (node (node (lf 1188972292932182020) (lf 3162439) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 59376849494058) (lf 51133264076883) (lf 62129722712165)) (node (node (lf 30238650327059) (lf 117658213859356) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 6376087579) (lf 62129722695729)) (node (node (lf 4228128799) (lf 131954281152576) (lf 4228128799) (lf 4228128799)) (lf 105565599924380) (lf 140202833862871) (lf 17114800375)) (node (lf 15235080355) (lf 15302492357) (lf 61029942616163) (lf 572024230805094462))) (node (node (node (lf 385041) (lf 3227987) (lf 385041) (lf 385041)) (lf 7449600047) (lf 48934106587159) (lf 110016382146554406048989228)) (node (node (lf 1253401) (lf 125355600674856) (lf 1253401) (lf 1253401)) (lf 531454995955236886) (lf 53332555816989) (lf 1085498367650955440)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 34638576148511) (lf 436900847076180048) (lf 8121024600)) (node (lf 56628540153895) (lf 5436448837) (lf 131407143526567) (lf 3187075))) (node (node (node (lf 11879456905) (lf 3285391) (lf 11879456905) (lf 11879456905)) (lf 62125695688745) (lf 9076770979996205891734) (lf 9298240007368016167084)) (node (node (lf 14563877001) (lf 136350985551916) (lf 14563877001) (lf 14563877001)) (lf 136902151184567) (lf 123709890978005) (lf 2007251)) (node (node (lf 53328528744465) (lf 139653010145376) (lf 53328528744465) (lf 53328528744465)) (lf 140200686117023) (lf 1013431976714764448) (lf 8389615675)) (node (lf 57727649128487) (lf 15906611405) (lf 62129454227497) (lf 3162383))) (node (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (lf 132503030849705) (lf 119311441764505) (lf 140203907735787)) (node (node (lf 1286173) (lf 1523770) (lf 1286173) (lf 1286173)) (lf 549473243359494170) (lf 9298154428528259072156) (lf 16980549861)) (node (lf 123705863905425) (lf 12953575609) (lf 15772442787) (lf 2072701)) (node (lf 8560118009301034123400) (lf 1728595) (lf 1080992019110461608) (lf 3227943))))) (node (node (node (node (node (lf 141839281831940) (lf 3326251) (lf 141839281831940) (lf 141839281831940)) (lf 58827831877675) (lf 5839151123) (lf 7315742763)) (node (node (lf 10470228114) (lf 131951596797976) (lf 10470228114) (lf 10470228114)) (lf 132504104607917) (lf 123709622493337) (lf 140203773485287)) (node (node (lf 50579682598938) (lf 126456320278586) (lf 50579682598938) (lf 50579682598938)) (lf 9224227823600260169882) (lf 69825498701911) (lf 8523817079)) (node (lf 1335331) (lf 12953460897) (lf 59380608049250) (lf 68727664902236))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (lf 1417357) (lf 50583441154130) (lf 68726792478765)) (node (node (lf 100615582834835) (lf 136349911810076) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 14832853203) (lf 508967238012370992)) (node (node (lf 4228112407) (lf 1835104) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 140202699579551) (lf 17114783959)) (node (lf 15369347235) (lf 1753287) (lf 56631493189671) (lf 140204578824415))) (node (node (node (lf 11678236816) (lf 3293535) (lf 11678236816) (lf 11678236816)) (lf 11745452199) (lf 4353854988144777773078) (lf 139104127639781)) (node (node (lf 48380659310614) (lf 139649252048936) (lf 48380659310614) (lf 48380659310614)) (lf 105015642841239) (lf 68725987057749) (lf 974899)) (node (node (lf 35736342749213) (lf 125358687682646) (lf 35736342749213) (lf 35736342749213)) (lf 69823216672799) (lf 436899747296051232) (lf 136904835801273)) (node (lf 127004935774371) (lf 7315497029) (lf 9076843046387410583718) (lf 3293443))) (node (node (node (lf 7674638256168252833928) (lf 3342711) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605713) (lf 66526426882133) (lf 62129856929895)) (node (node (lf 32437673631771) (lf 1490998) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184553) (lf 123709890928845) (lf 2023603)) (node (node (lf 106113677910173) (lf 139653278580836) (lf 106113677910173) (lf 106113677910173)) (lf 140200551833775) (lf 6913040483) (lf 8255135803)) (node (lf 57177356419080) (lf 62128917192781) (lf 132506789404901) (lf 3326223)))) (node (node (node (node (lf 4630585349) (lf 3277119) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318601250) (lf 14698586323) (lf 4501501009324950700074)) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (lf 132503030800529) (lf 1117012018962530456) (lf 1144046262788374702)) (node (node (lf 1319069) (lf 139650460008506) (lf 1319069) (lf 1319069)) (lf 12550774941) (lf 52232909938719) (lf 8523800679)) (node (lf 441380254091886627) (lf 46734412128261) (lf 130307766132963) (lf 16980549869))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 42334217805837) (lf 42334217805837)) (lf 3288719399) (lf 119311307530437) (lf 68727060930637)) (node (node (lf 118209782161559) (lf 100066832859176) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 16846151899) (lf 132507192074417)) (node (node (lf 10805829787) (lf 2031736) (lf 10805829787) (lf 10805829787)) (lf 69823350956091) (lf 1843297) (lf 16577650871)) (node (lf 15302230178) (lf 876635) (lf 4353900032388126785574) (lf 1148555360443678942))) (node (node (node (lf 2214731785) (lf 3178857) (lf 2214731785) (lf 2214731785)) (lf 16040452263) (lf 122610110881991) (lf 132507057823917)) (node (node (lf 10805780631) (lf 1409068) (lf 10805780631) (lf 10805780631)) (lf 9076653869361651925158) (lf 68725987057693) (lf 811091)) (node (node (lf 18143888220177) (lf 138552827412566) (lf 18143888220177) (lf 18143888220177)) (lf 106115691405487) (lf 123710025179297) (lf 9187586568371679461560)) (node (lf 127005875298467) (lf 7315496973) (lf 62129454243941) (lf 3211529))) (node (node (node (lf 1237139) (lf 85772107743256) (lf 1237139) (lf 1237139)) (lf 62126769446953) (lf 66526426882073) (lf 69826572574767)) (node (node (lf 50029859659795) (lf 125356540198966) (lf 50029859659795) (lf 50029859659795)) (lf 1116998273120780456) (lf 123709890863261) (lf 1859795)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 9371806279240076607646) (lf 6913024035) (lf 16980599003)) (node (lf 11342766217) (lf 132506252353741) (lf 132506789404841) (lf 3195163)))) (node (node (node (node (lf 22541666164741) (lf 3195205) (lf 22541666164741) (lf 22541666164741)) (lf 1053937981860438178) (lf 14698569875) (lf 16040943787)) (node (node (lf 30238650343447) (lf 105563585773596) (lf 30238650343447) (lf 30238650343447)) (lf 483379) (lf 6241869907) (lf 62129856946225)) (node (node (lf 14832345229) (lf 123158187999296) (lf 14832345229) (lf 14832345229)) (lf 16980123821) (lf 123710025195735) (lf 7986798647)) (node (lf 1859747) (lf 1459221259950268420) (lf 15906676933) (lf 69827243532351))) (node (node (node (lf 112710479126669) (lf 3244369) (lf 112710479126669) (lf 112710479126669)) (lf 7449468971) (lf 14832804037) (lf 68726792429613)) (node (node (lf 819742003801809042) (lf 116559507521576) (lf 819742003801809042) (lf 819742003801809042)) (lf 279253416822489110) (lf 1810525) (lf 1085498367919587504)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 69823350956079) (lf 53332555800609) (lf 8121139288)) (node (lf 56627600613411) (lf 1925339) (lf 131407277777063) (lf 1148553160883421374))) (node (node (node (lf 5436088337) (lf 3162479) (lf 5436088337) (lf 5436088337)) (lf 26941189365801) (lf 9076798002144061571270) (lf 139104127590605)) (node (node (lf 119307817394327) (lf 125355869110316) (lf 119307817394327) (lf 119307817394327)) (lf 9076653868811560468630) (lf 68725718491165) (lf 2023669)) (node (node (lf 53328528777233) (lf 131956428636256) (lf 53328528777233) (lf 53328528777233)) (lf 106115691372703) (lf 123709890896033) (lf 8523849851)) (node (lf 1035927981531652258) (lf 15906513101) (lf 62129454243881) (lf 3195149))) (node (node (node (lf 10403111059) (lf 102264782405656) (lf 10403111059) (lf 10403111059)) (lf 106114751783085) (lf 66526963769369) (lf 13503584177088541573166)) (node (node (lf 120409073885339) (lf 138550679928886) (lf 120409073885339) (lf 120409073885339)) (lf 34638576050203) (lf 139103053652125) (lf 16980582645)) (node (node (lf 123705863938193) (lf 138555109113976) (lf 123705863938193) (lf 123705863938193)) (lf 4362584112) (lf 15369789603) (lf 17114816699)) (node (lf 12416589993) (lf 131956429430988) (lf 136904835899561) (lf 3178785)))) (node (node (node (node (lf 92919001391241) (lf 3211591) (lf 92919001391241) (lf 92919001391241)) (lf 59376648142860) (lf 48933972369477) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 123155772080156) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 6107586587) (lf 62129722499121)) (node (node (lf 6375612447) (lf 136352327729216) (lf 6375612447) (lf 6375612447)) (lf 138551351525548) (lf 123710025162911) (lf 16712130791)) (node (lf 12013887651) (lf 15302557893) (lf 57731273482279) (lf 572024230804963390))) (node (node (node (lf 148437157003280) (lf 3277149) (lf 148437157003280) (lf 148437157003280)) (lf 4058562945784431853606) (lf 52232775720983) (lf 110016824881924623630434348)) (node (node (lf 18143619768329) (lf 126455112319016) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581478422) (lf 68725718605909) (lf 1085497268139327664)) (node (node (lf 14966841503) (lf 136353669906516) (lf 14966841503) (lf 14966841503)) (lf 69823216705591) (lf 3579091739248066953248) (lf 136905775456473)) (node (lf 56628540203047) (lf 6241787981) (lf 131407143297191) (lf 3195139))) (node (node (node (lf 14026940553) (lf 3309935) (lf 14026940553) (lf 14026940553)) (lf 62126769446959) (lf 9076798002144061472918) (lf 8855504637150434525356)) (node (node (lf 14564139161) (lf 138550008840236) (lf 14564139161) (lf 14564139161)) (lf 101717107875993) (lf 139103322218715) (lf 2007219)) (node (node (lf 53330676293657) (lf 126459138850916) (lf 53330676293657) (lf 53330676293657)) (lf 105015911309487) (lf 1013431976714698912) (lf 8523833451)) (node (lf 57727112241161) (lf 14832738445) (lf 66527500738601) (lf 3211535))) (node (node (node (lf 10537345171) (lf 117657945423896) (lf 10537345171) (lf 10537345171)) (lf 132504104607919) (lf 136904298930391) (lf 132507192090799)) (node (node (lf 18143888236557) (lf 116560715481146) (lf 18143888236557) (lf 18143888236557)) (lf 549471593488007194) (lf 9298167940976408625308) (lf 16980549845)) (node (lf 123708011454617) (lf 12953575601) (lf 1053968771944571042) (lf 68727732019293)) (node (lf 1400875) (lf 5839167571) (lf 1117020816129425576) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p2484682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27ce0a8837a93e306544f6c2a700151b4620786f48b2f11bc492443d881a115a0fbc6d10b9a07dc498843d0b2e24bc38e874b0ea2274c37c84630906122c4918929124a249c1ff84c70f12161421245978b2e1a0449587090e6e1b442cb86811256174449489ed116a0ea423181a5001627c449284670102248a4f8c7270152117a4f7c4671249167e26a8784887b27b445a85970d0224ac33e82df05d6239c4978717087a1c9c39b892508c625fc233892313ba036c2ae443d83ee24c42cb86850d021b444f688b505be239c14a82eb125e24ac38b83a90cfa1ecc39b89ef08c60c9c38b82bb0572023c2cf845f124a10f423386d512461d744ee88fd0aba0d940be804693df249c231897f08e2115c206892293db165c34086d10b9a24ac2ec85d3125e24a438e86f90f661d2c19382e313d7239c4f4c29513c926861ac89a08f9b0ff436a401d807e00743ee88690f991f9e41287cb807e1f2c3f349b5899e1502368c9b511ce1b4449785970d0224ac38b873493cf05bc0c0804693430b941ae828d1342011a368c9b511ce07dc49885970d0224ac1d486850cca1c743d983270da224441ae8353008e23f4148829d13ca22d42fc82e713961b744f349a1803e26824f3c29d12561c5c1d482b9057606cc04781fd08c2007c492809b10f5279638b89e48da30c9c38e87170da221ec14a82bb011e026c492845f08fe278e4ec89268da30c9c38b89e30da20bac45a829513cb06f415c46d1864e1c7438b89d30e961d4449186f9090624a44928567052a0ffc15c86d10daa06cc45a875d11fa0d94023828f003e07f24f1c7170be617e449488b513af159c0de85ac936b07dc49885970d0224ac34287290f660c9c1ac836106d2244447e80470eba26d449789d70f092786241892493bf118c23f842707fe24924eec4dd13b7139c1dc49d982be0de24ebc379096e050c4e8892702be131c43d892313ab0b8c4e9c4890df61d324e8c3f50abd26d63848734934f1c244cf41f783ee1b5c37b892f0dfa24a42cb86811256174438486ff12461b741d489a7124a115c4d9c4630e71269e2e88709134d07de2cb8681125619f40fb89b30e0a1c744da892e939f105c37a49cd84c20dd24e5c5f90e95272608481070052270e07480e7137f001c01f87bf10d61f7a4d9c7b303ee165c340892b0cfa1a1433289bf125e26cc35585f30bf21e4c49488b5096e262439d89bd124e270c49149c7852e0a5447e836111cd270e2b385870b120f1c1c989c30b5a1b1438b842711ce118c239874d138b0b8c43d49c3913206f40db88e706b20d841b489b1122223f4023821902b201240848107006603a43ec87c3800e1f063e187c0936b270c4da879293871cec4de8927124627062388738937f165c340892b0e1207dc39a49b38f660c9c0fb85970d0224ac1d4867d0d0a1d2c3a48463136a1e4c25b89890e7626f449189bf11ce1c5c14a82bb084e023c1fe89b2937f0da417182c31362011c246828908c21afc25383d5077126d630d864b135a24a20fbc5970d0224ac1d4867d0b9a26d4497871d0e961ecc19381f70c96194449483b90ba622d417582e110f6239c38b82950576023c04d89251373104c23041f78b9a1d24193874b0f260df448889bd1246262444c873b124e056425b85cd03ee26e445a49bd89c626ee27983b89373118c1ba842703c20ffc0668925136f120c43d41f78e760bac17081f711ce1afc38b829507aa0ee425384e3091a118404782ba936b17342cb8681125619f434285d10bb224a445a864b0f2626244da83d907aa166435f86e303520a3c14687b3008e0d9418e49b58b2e19f432587930e76249c4c484b70d0224ac38483a90772129c271892308e2265437187b3064e06a44d888e7052a0aec213808f13670ffc230892493630d641b0831c932b0e6c2cc473b89be13b41dc45978f5e1b5c371871d0e4a24bc495859712621cec2e685d10bb224a445a864b0b321e4c35b86b507a60a3c1cd84e907f11cee3d7871d125e1c9c382899512fe1cea4d7c04100860daa4d6c5670b0d26563d7871d125e165c4988727124a1c1437286d7132a192c32186510772137c4d389230e72118c4d5c39d0871269e23387389337001c1d887c110ca20aa4cac7af0dae165c49889a713361ed43c984f109be13b41dc899506020c724d4c4e90f25269e3d787270e3a24bc3da870506ba0d6c4d38046934b0edc27e45978f5e1c7449787b50e4e1c142cb891106ba0d6c1a9804711fa0a443ae89a5134f1ccc231897f07ea06042b049a58b9a1adc30d8782934307f40c881d68b2f1ebc38e892f0e4a24ac39387b50e0a1b9436b899f125226842e68925064e1cdc231897f08ce248c2cb825506ed165e35b864d0c820ee426e85970871268e1fa828f0d7926863d787050e3a1cd4497499b8f5e266c32789290e0a1c7449787251256267e2e88734933b1d743c1499b8f5e1c7449787251256266c3828734933717342ec86b7050622d24ccc03f04ea1f744348808932f021444c49958cfa186437187ae93271dcc3ba83b8932305dc0b48046931f17442ef892b039a22d24c6c5ef039a07f24c5c19300151b460de85ad0da20ae24c4c4e509ee0ee24c3c3e7099a151a4c2c4bd0a0615024c1c46b08ee21fa4c0c93508d624da4bfc92708d624924bec26906ed) (ReplayFast.packedGroup 6 0xfea0fac1f5096e1ede255892c8dcf1a1c1dc46618ac214840234557923a12ae318878883eb13fc5d082190efa244414681f502fe2eb2129c01f00cd07d610c8557051a12dc20d877d10ea1c343db81f506a60d6c43b89e70eba158423182530d7e186c3c341f590ea1c3414682190e6207d402181810f6a158433e846304a61afc1ee8993077219843d984e109561b9c1918307034a085a3dbc51d094a21fc23382530d7e1af41ee86138cfa0ee2129c5cd0e7107d614687b70a9a12942908389008e1a1455886bb03ea184c12947b7976e1ed63db86e10f692ede3428bb717731ddc4c984ef06452ede4f385610f661c9c2474557851a1df42ab887b175b0b941c48353175926961da89a4976b0ffc2244bb38c6e18c44b04bb183961a2c2e14baf8bc21cd227fc77d0836045427dc4ff076613ea5d6c11506452eae05781cd160d2ea63628426974f1d5c3c24ba58ae62e2a5d1c28d07112e8623a84b7173f109c3628736973b1cdc36087849737023c280845a973314043cd4b978ae615d43484b958c2e085a565c6d70db62b2a5c9c4050a0611125c8c7570f3d1eee43487bb000d20664328818971f176c3994b8d88d61c2c39b47d190ca1f425c5c7250d0217025c4c7250af61bd25c3c6e10dae2e16328879294830b645204b8388ba117c209852a970325bc38b88f896ff254438c88f896fb11fc22d4b7b8bf21d425bcc75d16ef133c3c2483190620ec25bac3ff16c12dce2ee81e896e311cc0664b6f83660b5a5b6c2ed0ea12dae14a82bc96d31b9421c4b6789c612d25b2c32705ad2d8e37082ce96c3131c2134b5f812e2d7604989be96b711fc3a64b598dc21b644e54a0b838a282a13bc28504ee011a5abc6290f052d5619483788fbf1f7c01f4b53853a0ca45a8c09b0e320aea5a7c3d30d7d2d362b385aa968305fc5a04b4b85d2274a5a4c2eb13a52d1e231873c968b057c4ae4b438bb61cf259fc6eb0db22cfa5a0c6eb0db2121c59fc56307a610e259ec1cd059d2cee3858738967302cc169482b90560ec259bc15106f12cd62648426966702bc22e4b318a66031a597c1b303c92cb62398b2b82be031a594c4830e9d2c9e130837a964b16243678428964709a41bd4b21815e0b4258fc327059d2c76241874c963709bc1bd4b198dc21b6458bc2e309161d3258ac0af05be0b42589c76b12652c460e282ce905b20fc3e2c3b10f8a20b2587c1b906760ae239dc6fd0dd215d439d8792961b1e1c585c6c90b0d2c2637c848314292c1e4f882d2960b02bc1694b038c622672580c5cd0b192bfe021828506de0e2257ec72d0e5e24ec233894895f7161c57cc6c90f052bde2e98af5837a0792579c6f5060e103c09b80fa95e31be42f9874a8c270f7430983b895df12ac07d4aed82f60a2c172838895d7015c0f282390f7b00fc3ee87bd10660faa574c03f0696203e3f1885d101d2b9e09a8061008d2b8e3758ae295cb0e6421c4ae388721db43b78ae187320ee256fc6810e4a264c2e087af0a3a0e9a56ec6810e4a1af4561835d0a421eda56dc67d0c861ad256cc7070e6d2b5e33d85790b812b56055804695a705fc2b14ad182860de2567c40f087109f613e8046959b19042ba8598959707342e34ac98dd21ec2563c3590f612b163b58a6095870a4413f804695831c1c39a4abf8f022af63658426904f1ef441383b0957721ac3df4ab987d21aa255bc7570f051e8e1ff84468f431e8c36087a0956b1d8c17d4ab38d8e1b343cf4ab18d0a09f435e4a4f898e293a557c24f048a07f2556c713067e0aea555c3fd08b52aa641483b0954f1ca41684aa586c60d940234aa39232192c48e4aa18a3a1c9c3d94a9f88e21cda1a8c7710eee25ea1a7c34f06a12a76283879e9537232454188cc9533159c4954a97862625da54ac36105a12a4e10d82210c0e083a548c76d0ede0ee2547c897010a244a546c70d0e6d2a2e4cb892295130d6c1ae8046950f06440fe4a85863224c2541c34d05a12a060e282d294ff07240234a7d898e29ee314878894f31bdc53bc71d0e9129d6391874e94e709f40fe4a71810a229a3a9c61b04411d463a886d70ea529be28e845e944f289c4564a6d8e1a1cd2535c5730b3129a6394836905a1299e1ed83d90f2529962458a4494c71dac3c94a618d021ec252fc6f90e9d297637b83ab0e9d208e42e882294b70ca41ba4a598eee0c1a52bc75714ab18dc3c14a53838a002a528c75d0f09293e21586cb0f090eae38f87210755293631882209497071415282d2949305fc24580e2948f0d6439487b086a30d440234a458dee1d4a520c1c914820d54521c6e705a929061aa82cc947f09ec0e481fc947b09ec0234a3b83fa06440d74a3987fe10a251bc51d146b1c9c22d4a338bb61cd2518c4c908e210b2517c7e9145b21ac3f74a2b810228a60d3800a944f0c5c4624a258346286a511c1a9119d28864358800943f119c39b4a1d8baa1cd250dc0810015286614686b6942f254c4b389470a3a1dac39387ae8b4b16943ce4a158e3e17a43a44a13827203ea508c72108f61d32507c33f0f3d283601f83b10fbe21ac4144a0b859e0b4c09d80b8941317cc3a44a078e3a1d2a502c71f0bd21d2a501c33506ed2806244874e93ff103422e49fd899205642a049fb81ca0bf24fcc09b124927de2b985eb0b8527d609b8077016d)) (q (ReplayFast.packedGroup 6 0x2124480480f863622540a8837906f60cd4199880f162624243298792988b0a541948c4518920ca45a889e518660de41bb88d311b2057c13788d5188e236a624cc3310e53116157837105da0a54622831b06522d444f28b3706f20ddc44e88a302be09bc44f88a5188f11fc60c4c4586521bdc14a89e506ee2214137871f1872221a621c6e90f5d31063058c3f807e217c33a4c3d87ce2832003c007100a083261dc5cd0c36158c2ae83e50d621aa44ba851d129530e62f6874a986f17b42e14c3581e228bc0514c3384c20dda618c33f0e260a745568c21057130be06680c7002e006461784c918422ea415c4c2f92ba30846094c2d8aca1b52610c1b9184130ae422851098532d444248c27864e14043d94c25867630423e0c29d0e261d8c55a82fd0f3e080c24e87c0984708044df4c21836a2d7a60fc2650d510be65af833b05f1307630d85869837105400544a18e3e1c844a442f981260a743e48b5f04020be417d84a10d961d9421384d31061306638f86f7182f17b43a44c1580820a4a609c7130571304614e81b904020ae436082fa981f133c0ac8106981b254c2ef88ba98170fd42b14c0984be187c5064c0787ea1afa5fdc7cb10952d9e34385790c31260e4c1894508de2202575c77b09692aa62cb887a94b3249c23b887a9343116422d872b075121b6380886b8aea1bd2434c2a306c22962433c2ab0552002a14cc29905361f0a432c1cf0015218e45e86291181217614a82ba90b70a5415c45c58b8a1b8c2e44857823a2baa428c35b1341212638c8bfa90271dbc5b347c990261f22408c81310212036409880c900f204c40347f590261fd23edc8130fb50ec642483b0807f212401f40079092001a3e9c8490fa5211e4248846909b217442d483990ba20e238dc8650e35102e432840a907b219442847fd90ca1ff23f5c8650fd5208643288208ae321ac2b8482f90d62aa23dfc86b0f7d205e43588168faf21ac3eb47dd90d21f7240ec86910ad1f96434881c8ed321b43b4471b90c61c6a3f0c8670e3515c64268570881720f420543b1905e0ec201fc7e5007d1f763ee803e8f8f1f8401f40078f8e001a3e4c7c9000d203e137880e97870b7c5e14c018ba626b25fdc46917f52fd61b48bf49683139c5a04b3f89ce2cfa5fec70914392ec63928bb096fb1c845be4b67881e2d9a5cac5d113592ab614e8aac947f0b6451f4a4985d229225acc2e716b1285637c8a1494231bec5084981979e2602502c6f91409092e1258b9497b72f6c5fe8c00980b19ac2b385ac98070d641c44c01913213545ef4bff8a3a15725fec30912212fee1ff809b088d1f8e3f1803e9577001c55d87e88f7f1efc0034be5898e1e025e0c6e90b852e8605982d09053131c5f2480b88ea2a32400c28904f2011a3f8c0f105fd1f0607880070f821fc23fcc3b10cea20a4435885889f7202c42e87f883eb07d45e08ba110e607d427d8bc1022a1df4191880111a62a6e3858a1e90030a8c46682db055e1cbc0578a9a8fdf21ac3f7880101e200141064bc189f62f044884bf988ce11d443f4bf78e5e02d41684bc1844a2f025fac7290a4229a437687b297832f0425b830914a22f5443b4bc18efa106c5e082db071212dc1a68bde97e71a1435d4bf1815e11625f7c5e115812fb633e87b097d7178439e43dd87aa0f7435d4be98e122f9e2ea873297cb11c45ce44fb83ea13ec4674be385220fd435d4be183361bd25eac475173913ee25b891109f60c2452888e289f7244427d84b7151a2f545efca5111f92f562338925096e1e143aa875717aa24ca5eec61b0d7513ee0fa8bd909f62a3446444fb8efa106c27d8bdb862a24423fbc7f7007d2f6623889268fef1f7443487f697af199435b4bd586a62a825e9c04300820dba22fc6870f61116622c86e508bd203e12e827106930d24407803e8fc721743f14ac98d022b245c54bd188e211d44404bcf88e2119c4a24bcd8e161c344754bcb8caa1aea57fc04103020c2457f4bc9896e2eb20fac1f5096e2f1e5d38932978b2af43c24bc385a20b3c0558a7e978305c40bf84fa8cc3175449544a7894e129422b454d87fe119c21344ff86ae0d5402341f5896e07d42a684ff0cc22f0425588c097831c345dfcbaf1259198625588f289ff13fc488854d03ea198259dc8eb14df119c59d46618cc212dc5378adf12522eee31b8b0c95bf179c2b98add07de2b7a537c661116a239c495870d052a06f41d48739057a118c233808f124a1c9c5374bb98616224a330c6610d0223ee45a85d91255198633083f50a962a243da46618b9a1af41488ac30aaf2a2429087b48a9b13fc5dd8661096e15341b08a5111f5153627f81f5177619845dc88b30e5212dc3d987b10a3a24542ab84670d02153448d4bb9896e1d543c246618836198410c877d177119861ac82db02fe0e2439487b30f62152c2a482450cc20174071811500de022a5ddc72903ea13fc5d082190efa21e44388359177e086425b877d0a3a21fc23384ab110e2ee43d88681110a15362ec8b3a83eb13fc5d082190efa07d43948bbb10f20d6416c854d177f2ee43d9454d8a9a14845dec389147b0a2c51e4bbb85be24440bf835915da0e24146827b1776152c2a4866097771ca43da87b30dda185416781cd0d19294e0538a52976f0d9c1b48046975b0ffc2134ab187aa) (ReplayFast.packedGroup 6 0x326e33285c298b70cbc62d4c99911e09a418d88ac992f0c644474089811224c264ac7fd03850226044892e992719ac387879a8c3b1874648c5690b0d323e04780c6991b100425c842699170d0c3cf40898112248a644c32f166d215e4f9889a820709bc6394089820621ec42b8088990f0a940054089912a0222642c0e905fd02466288221043a00bc01480909907088410e8031040e320641387d4811306ac004808881230a5c1018201040e20ac41887c30f96100c074809100d931ee48888e718971c8c16e874a912b0c5c488485790ae22546258c7b04c2233a63dc5cd06f607a40f2837702be05240ad815101860c9c11c8c7b18fb0cbc47e4c7b8dee2c4c3c9861b1266249c5508c7a98971bdc63e8c4b0f262c4c63fcc4911f931f60a8831b113130ee2f9892c912b30ec12a8261119e1bdc44a88fd0dee0de41978b130f26312e329892c98930cbc1bc489582a22d143c9831b0eda1dbc44a4c3b86f6057c0a4815b02a223f437b8377065e0cac5898793168a312c30d892718763122625c71d0e4623e2624c74908c631ea61dc43b0e4231225a2c31b0ca62292580c8db0c961afc3c986e90eda1dbc2cc83d30771225663388a507720fbc35f485784de31fc2e68c3b06f6057c0a4815b02a22d1448288950636232c316822116021aa41bb83c910ad2d1613786f706ee0c9c1978b130f26186c625831b0b9a09bc30d86a10cca0ddc195832f064e1a4c2fe8c7d0e3e10ec5a24c3b91fa173413786f706f605240ad815106ee0c9c197832b16261e4c30d86590d4231f4332843b0e422d163d88b4508fe30ea63fc26f19020dec0af814902b6054447e826f0dee0ddc193832f06562c4c3c9861b18960c6c63f4c4b9126228445587230bba312a640c26f06f6057c0a4815b02a223f413786f706ee0cbc1958b130f26186c32c8c7f98ee31f663d8469124931ee49288cf0fbe0ffc11087d718f310a400883c9006131de390874918eb11fc4934c6398c61172639c15f06f531c619b83390f8d2d161bb837b065e2d12637c763065e2a72636cc1d0f2531ae04780c898d301bc05c4c4988fe3122633c15f18cb054444f4c63816a14ac22b4c6188e62cd262fc24d03a931763b18a9c98b71d8c5984c598b82171c127868e98af1704127819103a53156122868c98a712e4262883098971ec433286a0985f0cbc1bb4c11865e2d7e137837696bb19a44174a9d8e222a72598c70f0cd61e72081c103126129861ff809b0e320a745a882bd0892032419e833b037a00644e1c7c710420e92487c717037a174c48748e181360ffc23988e0921f159c2d748e190922cc4213480f8aba14043cf410391fa040c49747c18dfa258a204c31711b90be6282850b1419076e00c815d0199040e40786f710f61f04193833f16261e4c30d81031226250c18b88d106321c743d8889b18a2076c132893d0c961a0449c8c011275076e19e833b0f961f1c14e8221043a00bc01482f70406081c41887c316be10240364103867e1bdc58987930c360cec19e8327053a244418b831911c2243c60882f90206270c37b8b130f2630445308c2e82071c64234809b02060af406481db0441298637b8b130f26186c628829d14c21c5c0de82bd16ba311e101856f031d2d76627874916ba173400b81e694c32c4c625847f12a2252c5308948985f186c589895712ba192c3d889530d0230044aa42f9853a11cc0a984c916e2031c0838427002e006415882f905ee1b3c0c74c118632186c58986f7114a22ac325871d11423004623490f8c360cec19e829d04ca088410e82f7040622640138029121e26fa4e1c71d0e422542081c46907fe026c2138103018d243e201809300d9238647088910e3a1ecc280884911a62a8446a847302a6242e26485408f831bdc14e89110f822c4c3c983170632186c487894311a2226c38e89e5127630444e18265121624f24e1c29d0442087401380290406270a487c6f716261e4c18c8317053a2d444f284a1119e30446178c47121e313c6254c5184c6009c1104c4f924e313623f89249897128437b8b130f261d2462585630d62252c5ff89749897255c60c8954921f054c264890e988f2294455890b114530be14e8c1116a2186c1328221043a080c6178c47004e00a44e1c9c305fa1b045af885c989330ec3a44c47913e22ac426889c985f099410e820304422264013802902a611cc17c80c6909b11fc5ff47c192461d8c38983170f3e1e743e088cf0e26216c0dc8aad012e024c14e89e516a21d8c3ca8ab505fa081c33a884d093a21143f98511185e03c2622c8db139319441dc47c18ec61c4c14e83170f3e216c0da8aad012e024c3ce8b51139219a418c8ab505fa12743e08511108621145168a210fc603c410682630032009c0f4869504411f063b187130f3e0a7417e849d155a025c0498795185e224407887c10fe6005c3f1815d16e130be239852f02a630ba5b6c403084d272638981b90571243e083810901ce03ac013802f0f96272441882030eca0bea485c5ed0d021d2c480c37d0f61203e40789771112242c1948b371866229c18d88dc901f0dc41578295101e222c486832916a227941bb8379129e25b4137815f12e6256c2f6847f16d9203e37b8c4511fe21dc40788cb04c20dec0af837712060c9c19a890f16261c743d98aa10a02))) (q (q (ReplayFast.packedGroup 6 0x357a6fac4c708e62f126f1c4691bc537ce19a87131be3026c42e4def8bf2281a6f6c273181318bc6044deb8be237a61d48dd89bcf12ec265882e9bcb06e40da89be9bc7026c0644de1871610e26efc71d0bda17226eec51d08ae11643758415016e04ec3d94ddb881a36222e4c68115922e2c2e4857b049a074a6ecc40d08f61c846c44dd78dd61eca6eac4bf1419374e38985c70366216a6c6c71d1b1a2e2a6e8c6fb1401373e2fb8a5e9b9b12ec6e5c75b0f0937263c28783079612ec4154c178e3e305a6e3c37706f635441988dc582c22832691c71f0bd2348a6e1c71f0bd2297a6bfc26d1afd37062f987509b7f1c744e94ac786b22b1c2db82ce9b7b057c6ddc32706f136e639189d49b6f1c8c17089ca9b6b0d6456186af158e1ed4376813d14d136ce63482d49b631be439182e11b5f17dc3a54dad85c217c45658d6c9b571ecc22882d099eb177467a4da9898e2e9a4d6c5cf1359369e2ee81e49b4b18a455b4da393e21bd26d0c337067228326cec61f1b39367e12f8c09141a36763ac87828cdf19bc3348a0c9b37054c4da4d998be2172267dc4bf19f50db622d82d3049a04fc1b64b4d8b9e1c3c3358b4c980b173c6024d97896e1e126cac5070a122ba26c9c4c70f113646152872d039e0b5a6c7c71f0b86363636d87489b171d2436c87b09b13117422b813d00de02da5fbcb310d9216aa5c1c45908ba2e0c379813f17ed361e3ee87d58faa00c26c2c27306f535ee3af8d7a9b0709bc0f24d8187fe11126bfc16106f535f620684389af71d845064d798af21bd26bbc7610f3530f61f48c3c9aeb0cd44ec4d73813208d45744d718be616641e986bf0d6a09143484d6f852a0cd44f24d238ae6171c0c88d229adb1c7c2f8874a9ad7021418e43db8b2a0f6c1ce4d698d9610a26b3c1350a59359604d8d3c9ac709bc5014d6194ce0e6a6afc4850e9935760ac837a9ab7054c0634d598cca1ec26abc5730b8d355604785011341354e5898cd69aa30ccc6a7c14d06f12dc60af8b709a9b1c8423d843c9a97093412787b09a93147464e86dd08ad207e40f83a2842f091c10b4d47819a351600784289a871c4c69e46d18df61b4210bc199042d09f6147827c9a831d242f683a89a7f1c8c16e874c9a7b0a5419a82ba95070a8c5414d3b8b3617f269cc1070212048c01987d70fbd2c7e0d98b1e9a6f0e8c410882a8fcf16b42d581bb0fce0e8a69ac4e707de158a0cdc19b03a534ce26e85190ab934c600b80cc9a5f0b6c27f8ad5859e0b440e88ad499231894648450f9056143c3e34d2d813202544df4bcb8d0a14744f3856085130a241f98bca9a571a243d84cf58c5233d2694c7110a0e1e6a693c72305ba312c36f82d09a4b18dc2c34d238e3e171c2e08d21849e074a68fc72108fe1d2268ec6310f052d6e16e872316b528e62348a389a3709bc4f94d1988d22eb268bc0e7028a041a68ac33f18b9344e2398b609a170a74679c33f13c92f566798089124621ec2f0892d17aa11d4685873697ab131c5ea4d0b9a16343a688c6dd0b3132960758ca49a1f1c1c4994d0d89aa2e9a685c70b1a12249c47d868119b62492684c70d11cd341e19387b49a0b131c3c24cf584de33d43504cfb905a33ea681c50117210466196811906f1340611d823303c9046608c82fc99ff15b436a4b0f853a2c3a64fc29d012e327a67ec67d0ee61eba3f8c82b0ad61f0a369c6d308061fc267dccf9141a052419c837899f3096c19b837699ef1cb42bd81cf0b8533d641687830f120dec1bb87590eb613440a4823d141933ce43d8ccf999e248a678c29d13c9214e19f879c8c7b18f41d88852905b09b4673414b8296025c06544d9905a1362553c359154d33be268862f0f0133b62b585868113022445a4ceb8cb222b2674c3591541339e0ad837a99cb057c1bd82691159338e20986f4811302244984ce1836a079266fc2b918420aea66ec51d0abd16be1d185ae99b714744e88bb70f69332e36587650ece32dc418463f871a18fa64fc33d0575285e30e8c9f0c5620ba044c0891245241640c87c6811321ec0448475142e241456c8b12920b11d4665890919ae241466cc5df0e79335e37e864b0f25285e23a8ad9142d2a8e5808aa299ab098c0f44cd38772194448e4cd18032053c0664cb18cb60ee2580c65707712a8e4e48960942f332c66785df142e1bf44944a178bb2177c58984750f261cdc362870b0e1a10a465b8b0115460c6444c8c61142e192c4964a1792c2259c4af8681142d2c065898793197a1734580837b0292056c6578cb0997b194c65e4ccf88ea1cf2666c8db0c96235a580c25504c22c0446b4ccb88ea2faa664c08f05a10d161a383450fbd331e0f28b6f864e2dba0abc1570a8d2d763548b5d07d21f7a662cbd10e6d330e0ac8378998332dc41f4cbf865e30ca65ec65912c132ee00b81e899730f9c262853c996f109c1e28428907f1f1441f84da994f100407584c1194e128a65ac01902b60332659c149065a0de2658c7dd0fc620543f683970002005c05280c8995f096c1958376995b07841bd4cab90861442654c47515b1329e2008495084d329620084b90a0a128a55dcabb0149328e08e811f0f3d05963fb816499171d8c2858c8a96bb1aa435083e716b932863b183410cde1e7264fc61d0b1a0e344174089811222d264ec72116b5) (ReplayFast.packedGroup 6 0x3cb64d688ce9e57121475e444d889a0e9a794c47f074d3c9e09380c6857f24f44438df512ad0ade15f86c7056d3c9639681cf1b22034c1674f238e460b747524f219a862e6e5cd879e9e3f1c8c1718b049e3b026c2884f1b92c625c431489769e3322f446288c11cae22fa78bc9691e2b35bc4794f13917609bc4ab4f118eae2a72787c29516a13c361d385ca9e1719241dc4f0991de257c6b789189e0f3c1c784895f0bae2582784c5d30bba25a2783c8bd1182173c45f4f05925a17744944f0389060e9a780c6c10f053bfe19f8c129dfb131c5284efb8dda396277cc6bd07ae1ada77bc3a908c13bd62f985989de7131c7734ef1898e10b2777c79f047a1e6a065c0190195217e01f885e9ddb1ba43d94eeb85d2122c3a84bed8ee62fb2774c5cd0d6d065e0cb81aa9dcf18dc772c75d0f0d3b8e23b8ad89dc31f8c3f680a49dbf259c19a88ee9db3000400b80a501893b5e76b815f0eba1d643ad88ff18e620b412d826111a23b645068edd8c6a3b6e26587889db3048c76c830f11353b6626781069daf31cc416825b04c2234471587830f0a18d426784bb11362834196830f11fd3b563ab8e2b156e1e1431a84bb14193b4e39285c50b821ba42bd8a471c46074a768c64d0c820ee2767c2db05a11fde3fb81629d9b0c9c19487b30eee23f2765cab313c93b2618788fc993706cc64d4ec78caa19141dc42138426191433d86189d8b13241ff8465084d3b0e24582eb16f53b063a4874d0bf20bb275fc0f715d534463778d109d7b30f43a44e77962636d637f84e30f25316638f8c589ae31ca46da4d418c9a35c2369c4010da50eae1d58d409a9311fc6a446638e5a2b2a32ec65d076a198a6cfc2731b3d39ce3928e7698b31be462c4d718df235c2369c6cb0da5329e3b38ca696eb11945ba45c98e4a1722631c72f18c504de38e813695931c945644d498e423522652c7671949311e14f8c4694870b845214e118e5239ca565c2e1159538263938e0896671cbc5994d998e3e36626c6c5ed1b1931166588c4496731cbc59c4dbf8c963842666c2e91b7d32c63248cb0997b32f46664b678ee62d9a75dc19903a9360e2eb8d829d7313542134eb780de038a75ac32910b9020e0418e3a9d67026c2368d5a9d6309940f24cf1865233c2757c041003e3ab605d80e2987b1c74499469f8d3e30f2755c93f081a2532754c083114d3a9e0e6872d1aad3a961a682a3059d102620489769d47068c0054d378a0e141469b4d578bd6355a64bcc9711893a86189808c9d3f25b418c88a29d3b0c5c4694c598ae6170462c83b50c222652010c043004228fa1afc2a303920d7c1674e9b854623f274cc06f00153a5e18b88ce9d2b18a42c34e938c5223bc31881a911913a4618c8892838f15ec0e385c29d1f09647254dfd8e4237f2505c009141537f637d8dfc9d1b020c0054dc99c563722745c7231c6f38dc6d64bd78c362f5a744c7570f353a1e3bb83610f61199e33382070c1d3a1618d88cc9d07106437a4e81827a31a24d6c62d135939fe15380b89cfb224c18a88c89cf716d43d74e79913a0c544694e7797161a041d3844f0f5d39d627084b49b5f1be46d74e7383920d9c1674a0b854a282a588c2a5162139c6105860e826f1d2c36c87b280ef01dc09b4e6f8cd618a42e786a08ce71c3c19b86730f3939b618688fc9cd70c4c47e4e37839a38da734c7571661399e4d689529ccb245413488d29cc7244c13488d09cc30c2c47e4e5f8c6e267272ec2970da9396e18788729cb30d6c34287b09caf18a44d64e558e260d143ef850b0f3d02c6058800a9ca71bdc3a54e4d854e13fc72680469ca3011c5448389026a1eca727c5670b9e16b2726c0b105a130f661e869b0c1d392e3f187f3141a03c43b282fc826f04dc05c4e498a321dd43d94e478af219ec2e54e45854a073c1694e438046038a720c5b9075138fe26a8d18835b00240d64acb9ada1b7c2f881cd15961d4471bc2d308a60e9a643cc87059d2eb62648bac8b7716ec71b4e3d8eae2dda59cc2a7167138ee0d2800a9c73321c1694e37839a17c42e3857b001538d666b8e33896e109a718c2a30e3e15cc2f486f90b8e31642e081cf0ef2185c37a830700fa002a521c71f0be22b2c3a742cd94860b324d5c40d08f21bfc27489aa9c5f191c5804e2d8ca2190c1dc4ce38eea1c9c6714071882e01c425a4e2b8eb2188c3c147f18ba21ce216ac5690fe109ee172828b04f613fc02380ab05a938a6057872f08fa27fa713c4cf08ee2e72712c4770e6d388e3928e229b97130c6e54d2f8e5a34ba3ddc7bb102a0e52711c68b06b61ec2710c5890b0e0f1c1ca4e1f88720e2c2c440598462151c2a0805902561f1a70ec7fd0f8d26a637f89a89c3708cc11785ac9c330de40478b649c2f073439682df059d385616986f314692b163928ac49c27177c39a4e118bce383e2b981758dfa16620b3c17502cd383633d85790b85059e0b380469c17014402986a8974b179c5d24e098a3a1eba703c6810e4a1ebc09f87b09c0b014c02785449c071c24700c5d90e69155e1488ac30d5e155a6ffc70d0e7102fe05f83789bfb11ec3a74dfb85061ada604c631156d202619883330f961f744048c090976132c6cf883104ea37e63ac86270f0530263ee88090f0a1e243ac875b1812283431d82749bef17c41d44d5f8df6)) (q (ReplayFast.packedGroup 6 0x1c544af4ceb881e0ee2632c3711f9e1e6405e8c651e260b84760874708f60e9c7ef8e211fce2b2419389d919d5388638b8e209fcf23c438c89489fbf23cc38c894a9d831c1475e8ec10be223cc38b89689e2731941b88fcf017a0bb44988fdf1e261d1c23d8485074e255c4a287151fd22552789cfcf0f321dac75e8feb0b9a0dc405e82ed0e0a3fbc60c8fe707521ec419382c306f20ddc4ff81431e261ac43218653137a3fb42b1826111753fbe361895712c230744d44feb8be628544ab896909d226a438a85951afa252a7f4cac90d020b042e24c999932253a7efc15f18ca3f3c7ef84630e8e11ec7f483a70ed61c141bd8379064e1ecc2808541096e1e4c30d8feb1592194c7f6826111693fb6469871511b13fae36188c112c23c142c34fe988c6057c7e787990e0a16043b5837b06f20c9c3d985010a8212dc6a987931182098465e4fdf8f323af42e68fcf0ed6057c632870506f60de419382310f6230ec7f388c104c220b47ef4fe79d7a1dac33e86ab0f2639dc4dd4fdf8ed61b0c4b088db0b0e162418d861b078e22943c984b71a7200440844c659f9e1e6405e87051fbe31941708fe599d63af42f883a91fae1c5c38c8dda9faf23b44788ddd1c431c544754ceb88f612144a2871911d9326638a896c98cb3f7c349841b1f9e1e643828c651fc23af42e68c99118a25947eb826f105a2d7c65d8da70292388411c890499331dac67581511e26186c6ac826f193135663b583770d420c9c6ac4f138f2626a427a8c6699d71dac349837b06f23c4c1378269064e26a44568e49196131967ef8fcf18ca23144ad826f1a3612141bd88a9142a050c275896d109a1c544a74c658e0a1dac7f285cd19d60dec1bb83270f621994350861b0f2626a427a8c6499d71a4c789826f04d233ac4d44fe58e0a3f8e3a48fe1890a249a7efc3710f3202f43828fdf055e1c5c38c82ed1bb611ec4924ddb9d7a17c41d48ddb12913f7e0af837b04de22d417088e69fbb16543c94fdb8d8231cc3c187850c5218bc25d88ef1aa2367a7eccfd9118a37d445b4fd9817a057c7eb8b1b057d3f5e58d89729fab057c1bd826f12593f4e0af8b2296ef1b045bb4fd192ce3dec4ba4fcf8f3224ca7e6c8e50e2e246a7e5c8930e2e228a7d3c8af1f4e23ca7e4c8f70e32253a7a3cf4711b93f1e18888dc8f331c1c3cc892e9f8b10e4533839c9f873d1c46447998e261e644734fc1865e278a7dfc6f71a3d3ef637b874c8f331c3c3cc892a9f772dec4964fb988e6249a3ccc7990cc622d27dbcba712613ed602f806503f93ece2f8875094870e9c5214fb19f5e29d445a4faf8be222d27d6c5f114e93e0e25786f48f331e647c14fab896e2e9a109c5790ef2084a7d4c47b081a1bec3618e1e9f4f3e4c4774fa58d823e8e5ab89289f433dec4a34b5b9f2624623ccc7130e221e645ad891111ce249416e8a109d533aa40054b5b8e1e2d6c4954f9b863225b25adc92316b63e0c2f48f830df21e643898c7a96b73e845ad4f938d86177474a4b5b9f363e4c3498f830e221c4c36189251e0a24a4473892716b61bdc2c3862912613e862978f9b0d8a3e7e6308f951f3b0c6444c4f9b8f322442742c9211d0a225a7c9c7991f2624427cbc4731f313e4e387892b0e1e1c4c7c18f9311ce24b47c182dd0e2217b43a8892508fe3e5a7ccc4c717513e5e4918f958d8a24c468989269f2724ac47386f718963e462f6892c9f1f1b0c3168f8d8bba161a517c06b01e228bc05247998e0e1e644974ed992a63dec4ab4c4f8df217cc68f47998e1e24ac38889250f32313c493847f142a24a267dc30f119d313e62787991ef62adc7158635124e1c444928ba7125a17b468f86fb19f6248a627c9311f061c443cc8c4f0e1e3b647c5cd1b113230447354f898e2224927c3c10f010d3e161378da7163f2c7c5af4f838e0e24ba7bccd1b11313b664958835983224b23cccf7908e6248c7c18f85096e1e6444c84f512611e664ec87990672057c388871306f60984137826d0212150c1e183ed106e20d43f587d71db200ca7c2c7050e0e1c3c3898f7908c63e0c49786fb02be1b0c7c288e7125624c46248c1911fa0a8c3b886f50ae624a47828e1e9f0b1c1c38787111ef2118c7c1892f02be10344a4894f18322c6c4a54f8382be0dec1308c49174e23f42678f81919e3dfe18788989ef71b045ab4f7982be0dec7bd8f789efb24fc45384f512ed3dee0af89d90f320efe2a083bf0a893de6136826f04b6057c4ec83390f321f742a2883307d938863618e209eef0a8c1694e8b85c235b43a886df1d153dd623a8738940317c438f82eb140129d61708a749ee70ca41bb4b158e5e0a8c58a4f7182c236120abc3e902ad3dbe3e488249edb176c5604f6b8d3a0dda7b4c5db14d93d9e24c8dec9ecb17545604f638baa29b27b0c62f0f113d7e10682fe9ebb18bc26b87889eb706f46024e1d9c3a070a7acc38f05f13d5e3658c929eab06440ea4f538bba3d463148afa9e9f056458d4f4d8a0e27f27a5cc6905a13d260cc81d29e8f0c4447e4f458bb229b27a1c0a705a52c863978b209e830ca46614f3f80361f443e34f3d8b9a1cd279dc1610f950ade0de82b69dff0a7477f4ddd8e4e377279cc3590f693cde1338a0c98270a5419a8c129e6b118c39b4f33905e096413387de9e630ba4797c7211639) (q (ReplayFast.packedGroup 6 0x344c5b042b583c20b847e780bd056a206c3a3c7470be20ea47eb8c3b8e2e24aa40dc1e105c22d8415ac1e105c20b9c7ed881b200a3f343628c611f960c6c2398c8d196e2cb40af82b49373148c4dc481b83c20b9c488859b017a1e6461d81e105c214bc7e78fdb0d8a31842398427096e206c21d8c8d196e1cc4596815f192a24c45318b45056b1b1c4738899119e025c15a809306260dd447e825904ce392a64ac15f18e63dc41bc825f056a049c38d87c698db01ec25a481b891a388475e85f11fcd078640d81e118da1d1c5b0cc771fed206e7ed86c5017a0784176852f1f3d1f6e7ce893083c322d40f087db18da2d843628fdb08c6109c25b8fcf12563e544948c010fc3186c53141e1916a0b74488881b18da118c36284270fb61d1c7e781e1098e1f844968fe919073ca449349b18f5e1ed437482c10b851f863628463084e12fc65b86931f2609bc6ce8f051fdd07862cd87db055e31b43a38c3b1f9e1cc40f08f291fd21f820f0c59b0d8a206c6368463084e12dc64a8cb5085232dc3ed87471f9e1c140f0895312b6255c1c9876b14c631d456286530d02381c3d7861b06c223544d8852911fa098407e8493190507862318cb50d8a32dc21384b70e0a057c5b88c61191a351c0f08fe90d020e9c7ca844f19cb1dac3d741e18d8625844b988a514c6186c18d83130b0e236c47e81e1190532563ed82af18763f3c39886930fc33c143f0481b8fb60b74636874718763f3c489893910363dec49e8fe91e52400c49b481b9876166c63687471f9e02f438289410ed6206c49e8fe90d023ca43d7844f0919206e3ed8c3b12720b7448982af1f9e1cc434985dd0fc11f6e16e8c6d0e8e118c61d87990d8a1f6c40d88b3116e3c4c2138d1f096e22ec6fa8c61118a223c6a9831b19ca230240dc7db18da325423186c51fb6109c40d84c71ae72d84493481b9fb6118c40d8fce992b31b43ed8fe51ff62d8623f8ff88fb731b43a3846318763f3c36285730fb622dc214838b0b3232544608fe91b7e3ca44628b611175325630d8705192a3c044624c9585ba22cc2b987470cb2191c32b88ad077209a463988bb1e52392416085c68fb715cc636874708c61b147ed8429071616643ed861b1e011f6e16e82af122215cc3a386c508c610a41c585991f9e1f6c40d4c79992a1f6240dc6c5126224b43b58e348fb7186c2c0846304de3fec498847f0cb224944678cb50d8a32dc21484270f3208741108011072e206c3ed8c7902a213041ba80c7012235ca7d1c6810b8531b63cc8ebd18da3e8c45787171f5e22fa7d1c0bd18da0bb41b88fe518da02f41768fa30f323af42f6892d200e3e4c494500786e236f27d1c3711f4540164b6871711ed31b616e8c6d12213e8e50a8fe498db31b445a4ec18d8a057c2398b71165a351c1bc8f7106f632660938231003931b615787991d7a30ec7e7870518da32643be8ec11f460ea47fc8ddb1f293e8e49c83a91f46400e0af8ed79dae0de2760c5cd0be624b41d485810efa1b041378ec11f460dec3c28d9d19de050c25b84bf1fde11a4492884d124d3fbe36284291976209c40a83969f471c1449d89370e2a24d46edc51d08ae356622c86eb05862a8264cc7991d7a0abc63685cd1f9e1b146ac8fa31fb63fbc49883a90ed6326425b8d19084e24942398dda99331dac2e686c30e0a3264531861b0d56190c3d785230b0e2a8a7f7c6c50d861c147f7896912e62584600876b0b12186c1c68a63096e109c23989570a3a2a8427887af064e0d841b388a511fa1a340a88375020e345c300826d04b603ac5064fdb9876248a7d1c7991d7a0abc6368d590f323af434985fc9d831a4c2978fd899331b0c76085870c36298c64c4d598f323af42f9892d07521e6475e85cd18763f3c4918ff912621dac6ac8b711bb7249c28e8aa1058611626accc3b12463f3c3b5826f0d8a1c146ed8427096e1e4c30d8d589bb711cc061892706ea0c9c5504c6d8b9a30ec7e787310d82166c2f485ed125a3e8c3f0c92d0f32319463687db0fc131b613786c50d86248c49489310ed607a400c80170b12161c7c7838d0c36233c0198793096e0c6c213889901860422632c6c50d86248c494893108d21dac21384b718d930ee3cc80bd0e0a30ec63282e105ce239438b8719122a11ec6ed4c6598763f6c23d8c649fff23dc18b88c89fb73f6c61d8fe49ffb38847f34fe5922224ac16e871711cd3f6e3cc8ebd0bda24b43cc8ebd0bd21b047d188b50f323af42f48c3b1b793ea64ad831711a93e462748fc49b7b24c448889291f1e3a5a632c91105ba3fda61dcfcf0f3202f47ed8c3b0e8e11ec1d38c6505c23f947ef8e211fce36f45644c659f9e3f6c61d874708f63fe41b880bd05da0e9c7f4892c98773e4461d87991d7a17346328ff91252365e3608d971f513e463cc8ebd1fb63e4261dc7991d7a30ec7edcc651f9e1e6405e8ffd05c23f947ed8fff08f60e9c7fe82e11c423f9c382900183da355a7ffc0bd0f323f3c7fe82e11fca319475e85f71fb53ff67fe88b5090a3fea7fecffd1f4a31927fecfcf0e0a28541d48ff9081a115c28e88b51ff7040c4934ff992561c544924ff791ce1c644924ff591de1c644a34fe58e0a3f927f9c8b51fe3174c4954fef92d21c544a54fed8a3a115a7f5c51d15420b0c5be4f13917e1c5445c4ec1928e) (ReplayFast.packedGroup 6 0x3f9c4d483590c8e39241dc419b8d8a07b40cd84751a4a2cd46898eb9113d2cd60f6819b166a11d47604b359f9e07b40cd84750e1a1c2c3848ad10e0a2cd44aa894511da256c1ac876b0dfa291c3d986870a460ee432b8a63096e2ea259acd2503da066c23a86c5166a2262692c19b1a4a3e5c4934d259a4a389c3b589309c4f07b45688e270e123e6a713cd2503da066c23a870d15a20c6447b8fed1c6d34965688799063225ea0cdc92303da34940cd88991c4e249a7d4cfa912d934967f581ed15a21b0c0cd8ff512a63034692831511a93fd623b8ec09f9b177c494419b9fd63f3c0cd876b1f9a07b27f5c1ed0e123fac4aa847711f61cf27f5cfcf03361dcc3ba8ae10db21ba40f6870d017a3fd44768feb14b21cf27fac70d11ce11dc3b9877515c21b64374873d1fd717345ad85990d02193c67b81aa83373f3c0f6870d0e122b440cd8937127623a423b8fed17d624f27d4c9551c4e228a0cdc19b1f523f3c0f6870d0e122b443608feb12aa23b44a98fed16ae255a7f5c19b03da1c2423b8feb19b2257a7f5c1ed08ee066c7e7870d1fd63fd466c88ee9feb11dc5688fed19b225827f7c70b179a3fb44a54feb9fd607b27d4cfcf03da066c7d48fcd9f9a256a7f6c681148d3f367e689649f5307b4386870915a23fb44aa88ed12a60d6456289571f1e3ea27f6c70d0e123fac4958ad1125a1a0452388e69fd711dc5f5419b83363f3a71bcbeb12e5066e0f6870d0e161c243828e3708ee066a71bc70112aa251471b88ec83371c04385870917d63f64206892b15a21c140cd892c9fcf1c042798fcb8cae298a7e4c687148d38de2b98e369d2b1b0c74a4cdb8aee1bd20cdce590ae61a042f386f50b86291c0cd4b9d8d023822568c8b5122207b45ce847508c61c3438587091f963f3c66d8923124a24ac473851d1f9224b434087b5064e2edc1fa8ad09f9310343828f7b1a3624a444c85730e0213ac6be8fc907321bd467187730771336e23a870b017a248c4988cad9f0e24925cecb9d12212a561518a94973b07b4386870b1f963f3c7f38b9d0e7a12dc6568143124a2d6c47d88e70d02336a7f3cfcb03da2fac38587091f9e1c14492851d126224b43b58fe58f5e3f7e340892a9fb71c2c4924f878a3a103423c84e9146a15740378f869fb30e9c4a48ba512953f5e03780869fab137c1dc4fd1864e2b127e5cfcb11693f3623b8cd89f9707b44938fcb12213e963bb8fa49f97057c23b873d195b32b40664fc993e2239a7d2c2a30de93e660f68f138e1224aa669c91d0c86334a760ccd9125138de2068da29ae71cf45adc5e1125907b649781e19f9e07b40f086dd0e0a0ea46b98dad16b536ae36c86df1b5536f66fa89229b5b11fc7f64d7383da3fe25d8cbb70f661ec42938b618d0a011a480c47f0a3a1d061d4845683db2d843a081ed05ce17c43a8847f08c6078437d86f70db21b6c3cc89011ce63b044ae490196c21d040f682e70be21d4423f846312022ec47cc89269763078437c86fb12021b0449c8b7f96ae24f20f6c1ed16c211fc5ad41ed83da3ecc3a041ed8e8217c40f087451f9e2dfc34081ed1b1d2dfe0f086db0dba2d843a085f11f9e2ec436c8b5b154214741938b7d0276011c02489111202078437d8923125a1b041bc837719de1e146ce814904be3752568cad10ac12d6e49389011bea0784563c6fb124524060f087438dee24c23a0c1e10db21b6c7e787430e8239cc6de47438e86078437c86f70ea217b478947478db21b7c563474383c21b643cc87050e8624cc6de868112011d0e0f087430e8a2d8437d86f70dba1b643cc80bd0e0a0bb449987471fd61a045ad8fd91ae52d6e0f086f90dee2d6a5b0cfa516c2078437c86f70dbe1b6c3828b7f1f2a36b471b8ff51ef63f7a71bc5f11c6e1d426d6c5f10ea21c1471b8fc896ff2d842f88fa50ea2078437d86f70f3225ec4a18b7f1bea36b4794895c9f4b2d841708ff696c322d40f08fcf0db61bdc37c8f9516c13e7e7bd893916ea251a7cac5ed074e2e2a5adcb5b116536f60f086f90dee1b046de88c510c61e0a6dec1e10df21bdc5b04d7383c21bec37b8f95126d2d6e5ad891c8e8f363c16087b083c31c140f0874d0e8e36f46b94f13916a2d865b0892c96b72d6c4904b6192523e4c49847478e8e36f438281e116c21d3276bc9211f32244a760c79912f63e644a14b6188c62d844988f99124513e630884f914c538d61ac87b308a20b4416682a51a9607523a3c7471b7a1c140f0874d08c62d844918ba909923e723a3c747122136f638281e10e9628142f687470d823ebc496892916ae36f24a8cfd112f51d1e38281e10e9a1d1c6b989510e0a07843a58e21940a17b464ac93118cb3e9449649518efa1d1c0f0879912a20ea47fc89271a9224ca4a8c7470e0a07843a585cd0e9a1e6450289271266357c23f8c6512491d1e38281e10e8e07644e58c950fc3248c760892c8e8f25440af870503c21d3423187471f9e32543f08df5116e3b5c49c47e18d8a22d44918929125624c42138c01096e1f8264ac9510e0a07843a68b6188f63fe23a3c70503c22bc43a3496f963622d24a8c70503c21d2c2f6892d0e0a07843a5815f16363eba40dc1a911b10ad615a896e8e8f3f5445a42b58e2a25420f0c0bd0d8a3f3c0f082e11fb60ad4689874703c20b847ed86c5056a))))) (q (q (q (ReplayFast.packedGroup 6 0x66e7e781ed0cc23f6c49184750e0a00ec28e876b0f5e1a040cd86fd100d066e23a8705016a00ec28e876b0f5e1a0440385731c7627c40cd46618e1600ec05e8cac83c30c6c4c8865f07ae157a01dc03b03da1c240f086611276255423a8ba9098e132474f4661924e07840f6870d007611dc33088e91752131c26487e19d2223da330c1ed08ee07847e780b50e0a07341ac82d9059e1bb41538fed1c76201a0f0c92703da1c2401d81e11276198448d41e183da11dc01d81e11dae198449141e183da1f840f083270076276448941e183da07843f0c9110cc31b1423b80b503b2057c5b88b2d06f6351c1bc80511931078605a8fcf158a00ec0ec87e1122500ee7e786c1007607840f6870912aa19844af8a2f12da3ea418a8a5511b128be05a870d0e1223c416c870506b22c4423b8a2e8cc307b40f0870912aa11dc05a803b0e1a23c416c8fcf017a29647d4866112d20a3460185f50042059a330c1e103da1c244aa84770cc21cf252cc0b505b21c141ac8b11145f0c644518153018e023c4f682d08e2b1c54384870b12911c564a6871512d507860f6870d11ce1c1405a8fcf007607840e6835905b22c444c1cb390015204603982ac901b06a446e41e180763f3c05a80bd0e0a07843858bcd130607341ac82d9059e1b7c37686f30dce3fbc5a1894683c302d40f08705129a1c6447a81cd06b20b64147c9f1059d00ee48881ed0e1224ac0f6870d11ce3f3c01d8681016a17bc0f680bd0e0a07342e18a590de22034493403b83da1c3447381ed017a296401d8701100d00ee05e81ed00762964493815f100e02d40e6840d0e0a1b9c3768ad080770a3c0f6870d0e1602d405e8bcd130625140e68799128e2d0c01d47998e0a0e9c6ab428f83da1c3438587091f9e02d43828799123624544728921081a1dac37f86e7102224742f7868119ee0a3a408c7990e0a07b4384891b0e1a23943858915081a3f3c490876b0dfe1b9c48c891708ee2d0a406c15f15a10a3e5d8828f0d6e194c0d747418bde1a043a08bcc8f3307b4384892b124e1c34473815f08ee1e62403c73d06970d2c4964799816a07344f88ad08d8f0d8415182d68697176c494403b82be02d40ec87990d821b1c63983790f061e145bb8dc91c5608c41e5863709761fac4188807101a204413a803b00a20d2c06280a5145e00147af4ad18e0a38640634741839a0e9c2e246e78ae6368a0cdc4150de902d645a8ad106e21c140cd8b35016a3f3c3a086e70e121c340fa8add06b22f3447888e90a3a13745bfc9db0ee61a1c3d74add86e21b9c0fa87090d821c147248add0a3a2a843da877313b624e449d868116fd1b9e25b877d03c21b044b186e706b22a2447a871712d61e1c30d8f1b0d022f8a373c1e1096e1c1472486e7129a147455087b50ee60ee427383d5127e2ea47c98463179625c23a0cad103363f3c05a8b350e820d641ad81ed0e1a2f3428e89e7151227447d34741817a2b440cd8b35016a3f3c0f687090e822b7428e87b515421ddc5ee8f931256066c5688fcf166a02d40f68add0a3a1ed4340892c97bb38cc4af47418e0a392456e851d15421ed43b9874107712b7638589470e161c14724870912922f3456f83b90bbe1b0c7c9894b0d020fbc56e85870aae2f723a0c6eb0a3a11e471387410d16279a373c1e10dcd2b7e3b98fc88dcf1c6447a871512d61c1472486c31f2625c43408fed0f6a1dcc29083b915860fbc77c86bb0b9a307205acb3503362b441b88fcf03da1c3437387730eea02d43d5835906ba0d6c5e683b9008e279c71383f111d207d42af40b59f9e1b9c3ba87730db21bb40f6870d0e122cd40cd8ad106e21c1456f8e9d03ea276c1dc893b11d214743da868b0d02279c49e80b50bc22d1c2b04e9d95a2066c7e78adf0a3a1ed437387750ee61ddc36c81ed0e1202f46b9892b1c671a2c7cd4d7388f22b846be4adf9f9e1b9c3ba877303da1c2c59a819b15a20dc41dc8adf03ea3e5a56fcb3503da1c2c7e786e70eee1dd43b987090dd61b64568819b017a2b7c49a84751c6622740bc8bd495bf2524570843908c62b7c6b946e783da1c34568819b1f9e2cd41b880bd0e0a3e3c0fa86e715420d6474e46e78e161b9c7cbc4e712693e3e0f68ad103363f3c05e8f8f08363e5c1a9835b1f37279c5ea4f9795a2066c7e781ed1f1e11d43858709154225245f58fee9f1f1c3405e87051f1e0d645e68e9d91d2103474e4f8f8e163e1e55089249d3b11e428e8a3515420d641ae835b016e279c03c8bff1a6621b44ed4e3789ce158c1f880469c671b1475c4ce9871629aa59ac19b15a22cd47e781ed19d224c2713c479167d33a6386876b19d22a841ac88e699d31dac38587091292251c7f78cdd9f1e3a7259ac0bd0d8a1c140f687090e161c347e78b3508ea33a437686d90ed61dcc3ba88f712da253c1dc83590a3a1ed434589e7016a38cc66e40b587e20f5c1e9804714d602d42db82d699d31c343858ce900f71c3438487050dfa0c6469286e70a3a2a843d7835906ba0d4c47885730d0e0ee426f841319c612d403d80f88dcf1c2c3848705179a25241ac8a471c921b9a692c6fd09da3f2a59ac70b166a1b64375876b0ee61dd44a0894f07722b8423c84e708712cd6386870b166a33a647b8ce9129d2cd63868b351f0e2a841ac88e8966b1c2c3828935179a) (ReplayFast.packedGroup 6 0x1984174803b0b720a3c382874d0ea21b7c36c82b306b23b3c52382cf0f6602bc055824f0a52011c1db817b0d1a35c41c4428f8e0a161414782b516ca120c5b7874c8b73198417485b909061d443a388c70bda173474a892c918f231c49447478cc20ba42dc84830e0a3ef449845b98b72198438289b70e8e3fdc24582e906b2259c376877515aa0b3c02085b70a521ed23a3c5b90e0a1d1c7fb49b78cc216e47fb82e90ea20d6406a8d2692cf291c2db80d505991d1e16e874d0e8e1d42463c03b140a0ba443d45b9807630ec4db8c3b0076161450287050e9a1d4436f86dd0dee17342f885ed183a16e446388f30e2625d2463c705007616143a686f7192a2fe44b38f93118d2fe63a885cd0e262fe264ac97b0e2623da60ec03b110e30744454c6592ea1c444a54c3b9f1224ca60ec03b1d2a220a5fcce9511dd161617482dd0b092f8e2f78dfa97bb1dd429187ae94e3179c6df86b50d6e299c03283f88337066c49741ed94e224fa0cdc1ed0566066c2f881ed1fee1984594c2eb16512f06198825f06ed066e0f6819b056520d637c85f31d790ace61d88e6833724440cd81ed056619847fb84830e0a20d449686810bda1d2436c8bab9c12249a41ac661106a24c45e082550d821e0c5d5861b0d0217b435b4bc18cc23fdc241870506ee2eac19386810bda362a5d5c6c117550ace0f682b2906b19847fb8483106a0ace45a866105663fda599c311119d0ace584826f11ce24a41bb82b316652eae5bb8785114a131c042893c966709bc6d34b1d8ed61ec258cc6ed0dd60b443d5845a960f073416f8b0695971dac34085e70c962ec44edc6b5138b019435b41ed83da24ba4bcc1cf0b8d07b638281ed05c225e4330848313b637dc3a8497992f23fe24d8cbb7178525e63828aca83db066c0f689791362271452cc3a91a91271623f87050752376a4d8c47f0a3a1c1450a89c51362296423f851d05c6276c58c8e7b0ea126c634085ed13621d424e2c47f0a3a3efc7de8ce50b6a376a4bccff903da25e433082e3091638843a849798e0a1984171871b89163ef20f6c1ed1ff21c1438d8979138a0ea44edc48305c62ccc36e874c938b00ec36088711102221444588830ba6365c4e249799ff21c1437c89788e371c144ed8ff88d8b21b457041ed8d8a1c1438d85e90bda2c7452c82e309061d3436f86dd03d92c7638289db8dee25e6330896f85c62c7238dc2af03361e542cd86c508761c6c4b7897913b60b8c594c4830ea1276e01d86c11102222c6e4888292df1b1438286f90cc20b8c59446c592222eac2f685e90d8a1bdc5e046c5975617b42f485cd0e0a19841718db90e9a118c49388b5125a09bc01d86c5124624a44ed896e974b0e9c5d24bc18df62f025e5c92308ca249256acbb715a92f064988ed9125a3e7c4984bab92f21c1433082e31ba22e025d4c61b19d12e063608927124634144984a598076296444549c59a0a21f24bcc70500761bdc4e2874a8337066c4bc4b6597021c3c38988f092f325e44994b358bba2cba4bcc71311cd1bc618d88c88b0b22343898874833700ec382819b0b0a25e4444870f0e220b7c4b58bab1299161638285850cc2122c3788b3516ca2dbe36e8ad096cb122c170874c966b07347d686df1e3d1bc62458a4305691616170803b0e0a16143308483015e2e0c6fb8a750dbe3c7c0e683a88b7736a4445458585c21c1415a85f1039a16145218f030b8e171437882d3014e16ea2dfc6650b7e2d943d041e386ee2dbc0f14add80fe002a0cdc19b125d28be5d384cf14e125760ac8c4892a305641bd8c4904c23d1a48dc313063623f465f88dc83db3c7c7208b32833707b40cd891b12ba122c3a887050e9a1b7456e86f90dbe28bc4a84add891617b456e4a2f89161c445178add856a2b461d48b32945f17b451785b99e3e16e45994a2f856a252c4a78dc31f41257601d888d051e222c388887f08fe370c4418f7b110e17b43a84585911a1c4443f41ed9236066c0f6895d0e0a16124aecdb90d821c14568895d0e2228ba568c48315a21b7c3a64ad1890602bc78f87510b722e0a0f6c03b051e222c50281ed14b3220c7bd888692371c1437b819b0e961d343308483056a17b4502891b126525764a1895d1a0a25ea52acba7098e248a517c94f128a36a449a41ed8bda00ec440888d11161c4443f8dfd03d9276e0f4814d02c235146d38b5f04723cfa48dc7050e2222e448a894b128e304474d8f84900f0dec0ac86e7810a2272330c03b10f5161615a8483015e0ea45c142b5856a1c3c3888948851f2234387888483db36a443e419b8076271205ac1cd051d00ee7cc803b1a1207b201dc19b1f9e07b433080b5039a1e6401d86811262201c49680b51e0218c4511403b8e0a00ec2c287990dce1cf23ccc47512451b9e2e6891a8b0b1c2c05a80bd0d8a1c144a7893517f21cf42148f010b0a251c4fb81a90d02234c318894a8cc319843808fcf03361b9c3408c948dcf02d47e781cd033607b433086db0e021b9c01d86d91c111b9e3858705129e251c78686811ef6252a330c1ed1f9e066c05a81cd007602f438287990a3a11e42068a351262276c343868118ca103433086e693b702d40e6870513ee276c2f78c6493b733dc74c47998e161e644a38aa9074e2d0c4a585ef0d02171248dcbc11c1119863ba89db1ae5)) (q (ReplayFast.packedGroup 6 0x2f5467c8757174e1e0c26584bb19b218f2069c53301a62aae70188b1116e31240428159111d034e15185331c0622dc06980850102223c0058b8d11721cbc6878d568a6b1dc437f86f48a6714cc48f8e01116514ce06982c9153e352447e8763065e31bc624894d0e5e1e7c29a85010a662aac2134d49953e230c54b88a702b213245938d4911b92a5e6d48a969aaf064416b4d4986222e9c4bb4d0f82b236ea29ac32f0ec61e7c29a8c489683259c45348c7918e230a164c2c91265245e2fc8e528593249c5a08723122e0b7c06a8a4b12221224241846315ba317a140c2c903fa090c13e8047050238ec5bb4c5f96de248a5bbc9471e5a252a5a0cf35125d29fe5258adc945f29fc1664585815e0b7c03f89f10e5e161248bc911124e3cd448b8a2f126529c61518f7718be0b42517ca71145e2a3e2448922945f24fc517897694e3106c5a08979090629c447e8da9151d29c623184830e460b8c20d8da914e22dda5b2cda9129d25e66d48976922f24cc45a8f35122e35246ab8d7309061224687897911a20c445b24d73927e11f44a689791f8e2d926abc8a70912226a6a4c4630e82120c5b74d3386262d92687c94d091224d248bc9171a130c4c47e8cbf18de0c6c4694d05848e3aea48bcf35090611f448b4ce99c0a07a266ec30f11a133666e28b26998f013c3fb4cad8ec60a5c6248caf02321fdc197805506ed32662318ad8992b22c463788b898b332dc6bd4c1d9062051c0aa87ca96832d044624c0d85be07340578b391712002a5ffc26d18e12fe60a381550f8d2fae18788d497b315041df84b9105d2f5619c8d4e979f141c6c04ba587b22e025c4c72d1c892e061cd8dbe96ff36a44984b77929e25047a688a896df24947a6889896cb31bc47e4b419b5222da538c2a306260c3c4a78a7111bd2c6667c87f895bf3bbc3fc879a95ab08640d54acb8bd23162547cc6f129d2a0637b8c3894e32504130850706ee0c9c1688a59811e1e8a4f3c6c3035526de4538e3d12a225da4aec95d11f925e60ac8b2692cf27f449f491b8c6e2bea48bc93f0e831d04463c8a702b2312447e8d0d12ee201e1888b2711b91d066d4891b12ed1bce3b18297065e0bf2373c76d1af11b0e2bd89788337250c3888934807700ec789819a8cc302042dcc9f10b0b2a04005403b83361c3401d88e68aaf1bfc7c8403b8aae1614382803b039a1b9c28e8661015e0b7c2408e148aaf066c386855711cd0ad615a87b28aaf19843828557015e16e401dc03b1169155e330803b0b0a066c385870511721d044a58557128e176c37945579c76029c583407b814e002a01dc55700f61b0c2c2880706e2066c386803b0e0a2f3443a88f70a3a12040bf8bff03ea23a46998b7e8aaf01ec3618585100e066c385803b0e0a0d6472488c705b6155c0578aa109022c622abc6c30b0a0d6401d819b0e16201c03d87051c92231c16d817f0712155c56f86c1129e0ee44a58917126a167c68e8e78922f05fc1ac84871682388c3d985211c6d231e56f835906e2076443f888b0772147455087b50eee1a2c4f38e2710fa07d45ea407b8d861614403819b0e1a00ec382807b179a21d428e848102fe33942b0855d0d0e0f547ea407b8d86201c0cd85850ed601ec38583591fda2a844a58cdd128d201e46386610d8616143828359100e02bc7678d9113d9201e2c286c306b2198416d8705100e1bb47678865859e029c432480783361b0c2c28fef0bc21bce4bf873c8d8700ec36186e70de6120443d46f38d861bcc33086e708fa2e02379c6f30d86118c760819a8de7231c2c286e70d86118c0cd870514b11b0e48886610d86231c2c286e70a3a02bc51a86f30dd62e740cd870516b624b41378cc716bd1b9e7ed819a8d87198436086c3122e1b9c4908785098e133c54746e7900e1b0c48c819b0bbe245c38688e50e16245433085850dce244c238873c8dcf1dac20686ff0102002c4f88b888d871b0c4038927033611c476046c38cc21b0c4938923010a22645bb89308d871b9c40386610336161438686c311d223b404288991aba056413783791fa223ca361c5850ed6066c0ec86c30e0a02bc4b38c0d12a624dc20686ff08b6387c29184f3077215e46d1496792ce22640ac8b1b0b0a24b46dd8ac492cf03f454546e7900e19840cd870b128e1b9c4c08cd88dcf066c385894512ce253c5bb86e692cf066c2c2870b010a22740ac8d5d06f209bc1938ac51295201e40388c79a12066a403c80712ce231c20d8b80918f16140cd876b0dfa29c45ec88c712ae1a044db4a718b0a066c382847114b31cf45658b5a92cf066c5e7858503361c2c4638ba51295201e330858503361c343858705100e245447289671225201e40389230cc2066c38687050b0a259c47349b78c9629c24b3c40d0e0215cc057845b13e21bd43d58d911435201e0cd85850e161c2449a8fd90cc2066c137870b128a066c3858806918f2fac0cd4747803e13fa2dcc2df039a2ce471c45859a1e066a2abcfed15861bb40558a6884f7073413d445f8ee6117a15ac527008d00be319802f0441066e0cd892e8567073413d81fc851f27c416841f382f605ac023419b833600ec38285b9051e198417482b303e629647fe41f385d2122c3a686f90dbe05fc775835918060b3c0f985570bf90ace0cd82b30b7219842418ff88567) (q (ReplayFast.packedGroup 6 0xb244a085bf1e2224d22dfc0d3130223a448982c90b7e297449f82eb09061c846e789390e42244c4a087571aae1f3436e85671b2224ea52ec9410eae0cd456c87850a622e423fac7f518a526065bf82c98592248a2d4cdf714b90b264888da3066a0b246618bcf11310b266d183351986368c16480bd130239ac5b742c98b7e0b241758da30b523ecc17587211b9e2dec61a83130622229445188a1135a224261ac43b017a322a2d4c0bd09063c0c4c088fd062616a444e4bcf88ca02f46e2498198de30d22d4c3350a0e304c5e787a1036619942d48d9912550b264c08d810592244c6d180bd1a12226c1898c3511fd36066c08981930224ba6e2c313191723f461ac763052a0cd46a182fd19161e7c035849d186936ee1c984288f9b0a543e68d569b47034c4734d978a0e11944fe45bf8b7e249a379c3350de52e6e5cd885c9aab35543cf45bf8b7e24426c8c71f0e99355e19a8f20985b15ec6164cbf99b6002a616c2a90a692eb62718ae08b7f16fc4c2c0d3010a239c19a8984850319ac14045bf8b7e2442540c66f1af61e722dfc5bf11691d061ff8403014516fe2df8d090b7e034c3a089cf9c7a23da3a0c15918922c9c7e145bf8b7e2262379cb310d9a2792378c311112116fe49185bf16fd19d605684588c130aac4e745bf8de20cd42df87410c120c4c47e8c11127a30644f4893a8c132a04283850b0a0a1bc419a80bd052a0c4c47e87630f3a30445568b0f13ca182436a8403186a1bca304c6090cea21846998c4895031bc419a8313116623f24b3c3a71a451bc606988e91126034c4b3831311fa32fc3784951861e2322459c7630f3d16fe2df88b302b22a0419a8378916722cc44d8981114d245611d82b8916724544598c2d0e6d24566c88915066a2eb4616831b12a130b62388922975b245419a831b0e6e254661988dc922b034c474898111e91d0623187410912225e39b892e8e83249c3a08463185a225c4a88483122a2eb44894c2d8e82034c616848308c62264661833511d23d344754d33829a3cea684c335198530b63a08a81066a3cd46ab4a8181a623d454f88e88e8302143a0892694ff17b461649798e3e2a023a0c8b50e82034c48884831a6634244bc8b7f14fd34262418d089a6723a44b384831a6623aa3a0c7411b23230c4c088b68e831d044a8c46312a1362e7b783a48e83118c3a08d818e6e24fa3a0cf350e8135e647d892e985b0a5419a8757185a374a62fc31b11a9315e1e5858c981b315c2e34b7780ae1fda53fc3351e222502521c3930b1126de3e883930035259e6d488f68cc30cd419788e28b0b379c3ef40d381a624ca1afc75d1cb90b262358465127d0a062d686c91925034e48882c901a6259c1af8281124d0d7e6068a428503034c16f89670e460b246e7828106be26dc5e5428181a60b7c4b387230592373c140835f9ba217e4494835f014e24ac4968ea31e590d7e16f86608503259c1648281136e317a140c0d30502007c069858505be259c3918a7f0156011c1af88fd18de2492140c0d30b0a0a040428bca8503021416480d312ce0b7c391858514fe023c03f8dcf0502141c3d18922850302ac39182df12922b7458881a3050217e45bb4a7f85be1c8c53f4d739eae111a5b2c1cd0e5a0b7c5c489ed05a525e65b2893492cf25e449780d3181a259a674c3ff08ca111a64ac0af18832ce42dc4b3580fe2cd24bfc94b062239924bcc92f12f21cbc4b3428f85be02bc147497981a60b7c16483a912f224bc4bf8736966b0b7c05785b881a7034c4934a71966a0b3a432c86505a1034e0698db914e12ffe6ae8898970724b4555cf4f11312a5e189889c94e329c45bf892294e30b24069872305c63ef24dbc3a90e460b8c4bcc0af1705259e4bf8ad881a7249c069891092a31cdc48f4807824e111a2dfc91f153e244a259c4b30831034e2df88c301a602144db40d38b7e24fc4bc85bf1186034c4b58951114e01fc4f8800b1e4a0c9c61988dd061e23f43b18297189205340b0879d05f633e46088c408b7f16fc06988bf130222dc0428081111e002c0ac82a51b763c922dfc0d30592201c4c08b8d0e6a17344918085113227c44b3892501021cbc05789ff081a002c22d85010b7e33da4b3ce3d12d9201e40388c7971a2492403c0d30e5e201c0428081081a27c400588c712ce2616661889892cf0c9c1978f25120d231e29a857b0aee384c4af48079302248a069c0d312b2380c45d453399f22fe41bc8bff06f5034e06985328ce72614506436d84c633a2069c673100e35cc403867301a60b241b68e0319290db639780af081a27c41b682d0900f19cc04288c7100e230a463c673010a166c164896714e22e344634a718e5e02bc1d489fe92cf19cc040808501a6259c5c688b9113a0564593831111a5259e151872f015e10347bb800b033a14d2463c94f1c7a2272339c96714e223f449f832f0ec6230c14b8cbf1892231c0a6816100fe1e74339803f00162ad43388805030e0832538caab130311c456c496781a6166c5388981129a24fc232850712ce2a5c4534d498bb21cf24c0c59b01a629c44c08ad894e31cbc0578a7103223dda459c979127d034e06985339166380c48f40d38a66034c49f8d491ae723f419780851aaf330c4534d498a66034c49f88c3010a201e4538159100e343e71e897699b3) (ReplayFast.packedGroup 6 0x16641cd83b509da0fbc6a08b870d7e259c11289e6987f016461f80b08de71bcc50a4c8b8c361a8261fc6f710f62c5c4968ba99ac6239a53fcc1303720cd41bb879f0f3a09b40948c3e816302c449842b787360a661da8d40816322d4058805914fe0a642f682b712521be4627892514722ea455b42b799160cdc19c8ba7105a38ac2688dd4853324ac14c8ff30ace32b45d384230b110a6615b829911cd32b65e284bf09a23fcc6458afb066e0ce43118cb5141929fe02c80b10a5e29fc37c89291a1a226452b8cad1d92233a6e4c30f11b129fe02c8a7f1a3e17b443d892b162e35bc4734a7f80b20e9c43d8925162e0ffc4738d6f12561c7c53f4b178e462c5a6c8c4d11419047e08f87f68a1b0b8c3a640b1816224c226dc3ff08d2111465b850d09b502c6058892c985f23044b08a571b9102c63ab80b1165e2adc3ce869706ed2c7e17d8189038121966e186f39e522b2a058c7570de60164058887110ca2adc4318d9105c622bc3ce86971405219638f8327065e0cd447e88af05c60746151886481632d7c19a88e70de6016405882e31a1a21bc19788fd1812396a058c32f11fa0a8c193871f059e07440e780b094bf13447b040b1864e0cbc47e82a305a214bc52f80490162011a52fcd0d163d1bce52f8c2f118a25cc4b686f311ee0b8c6e2888a89b7136c68c85109b8b09bc1bb866b0bae09bc35086a707820164297826f0bae19ac19b83391bcd30be52f8757185e230445f8dc516622cbe3ab8339165e326c6f68ab69b8b1d5c43882e31bf622ba638c75719de0cd45018bc106f21e146ce827302923752617ca5f1b8a25a46b788f305c6221c61785810533322c39180590a5e0cbc19b833911fa0a8c5d384d1097e0a64136837318e236843e588190ce2212c3ab879b0a2211a451c8d31072d0a665d384bf09a20ce419b8ddb06f6056c6388da10f9615b4425875700b214bc3cd851107fe11a436a8299002e31ac0f14ddb974e1344338875706f6056c64d8da0856f0cd43ab80590a5e33e41bc882d02921f2c4258c9b1d963c7415b4dc594be376c1718dc5110a322c700c26f165d379e0f486a700321ef252fca5f1bce23144b9896d0de623da6f3ca5f0eae379c45788c1117e37ee19a8b309bcf297c78b8ddb9b8a374e6b188f09b8b09bc5af83370672220433585d704de343402c852f06f62c7c02b86a694bf22d452f892c985f1d5c783896115f6322c3118635066e0ce44168dd50f09297e52f893104de2d7c597c3370672220252fc8b514be24c258fc26f19f22d7c1bd83390fed297e58f872300b230bc443848b14be173468688a5110e1c8c02c852f00fe002c1528dc904c230cc1938b2f059d30be1378c2f11fa2adc31888cf1a1a3dfa58fcf190e4637144b9896d12ca304447e82a3163e30126e2cf071b8a25a47a8895e9b8b3c1c02c852f1b8a2584686891b1b93236c452830f195a23f26e2c26f185e23f47378ab70c62235c686830f1141368e35e86bf0c861a426b0c6e10dae35846cbc6fd0bea192c39d85989b23122c6e14cdd8e46122c6e74cc98dc61862660c3a917e2249264dc4bf0f0931fe71d81a900fe0c9259ec72d167901663ca841b06e201625f5c15b0fbd215e77f8c9b0f3902ce20a80b308b516ee6608abc8b5b00346c34533847216b202cc91101a6215c02c887d126e25044ec832f11fa0cdc19c8c731c7a2e9c44d84cb09763374205cdf91e6d031620586d480b3215c02c85bb0a66256c63f833511da0cbc47e82a30e460c9c5f5815b105a0dec45d805105c233240624beb974e135444f84bf156e0f2c19788fd066e0ce45068df917d531fe3ab879d06f20ddc55b8ba70466056c63f4c8b8eae1e741bc8cf9105a2adc5d38c7f82921f7c1e58603097e20ba299c05910ae16ec6fa815f189223f44ec8327066a23dc39182a30a66231417082d1011e2cb2299c339066a37d42398c7f115214cc6c88b2c98ff37d40af8b2711be312476448818eae0dec0ad8ba719de36746ea45bb81a616ec440485780b2034c645887d126e057c42b893d18fe24dc0af86f70622234459388b71b6e35d44744857991624dc069887d02be31fc18883131cc6215a645cc8b124d2e9666b8ba51b7d34263e587e310821fcc6c18d09084d360e200840301e1342665b849909b5322e02c86f7191611cc0af8c4911fa360c19a833906220c4c6cb837b165a03340288c710fd63424452889311222c9c6db888e9b2f0ce419a84731ee23f4c5968c71112236463f58d099b2e13246844d8393b2322a662c38d0859139627283b89917034c43d405981a6016443e89371dc624fa02cc05901a6322c6628958991716ec6fa84730e6e25da02cc0d3191622244ac893f02be312447e80590992360618988a680b3034c645888912b224fc239815f17aa27641bd8b2d0a820cd402c85070fd634265b680a49917034c6458cc5126d322e0698bd10e6d315e1e28c5697a311dc5e8887c986b0bac6e74bf79aa23ccc6e34bcf8c6e1e225b7c25b141916960de8d8281a7034c49944418eae0cd42d2885d08822e4252ec7570b4b0a5419a86d50b4a304a4c2c66b17ed26060d4831c8f9b069450d40d381a6249a2dfc269185d034e488898501a516a62d486ff0e4235344ff8dcf027a14ac1d984e305930e746be40d39302244c06988e9066a)))) (q (q (ReplayFast.packedGroup 6 0x1d04609818b0d321e843ce87610fe610fc288418b91861a5c0e081a90316258c50b87610da91a5e3358781166103fe40d80590a5e03fc62c837704be1a5a080c10111951a5e08088fc823f0c4c3784101823e22ca07fc8650d26206c1bb826901fe2b04511834a81ff1a4c439881b06ee0de40a3805510ca02c447e8763052e316c4b5872d039a0bf43ce810101d603fc33286970d3619bc4fb83d1071a258a432c69310e6206c432837704de22c43b1879d0d321cd2432c81b0162219208fc37906ee015408f4c598d2621ca205c2590815275e01d835e85671cb415946678c42199a38bc71713ad26c639489b0973700ec5cd41e189e20782627c03b0da92fae3948e3497bb00ec72e428f8e5e0a3a159c2d905652f4637f8fc485031c3c14045a988f616a22d6c04b0b591106388844097631b5c6d54baf8e522ec2333c7650ccd2dae01d873693af174c4eb427b8e5a09ea597c70f1eb52c7601d8eb4960b00ec5b54a958e523e9252ec03b153d217601d885c90b700ec42d4a4d80762eba059c72f016528762978bd0940307646bc49858e4e2f72483c71d1639221638e8fbc8d8f1ca436348818e522a5222fc72508bd1b0e39686c290eb1bec50043ab9e520eaa123c2471e9121ce40d86f312fa2cca432cb5f1185206e19a88e7065e23f440d887b064e0a8c4328b15064e21ec16f8b3d0e6a2a6c2ea894890cb1cd42f088b490ab1a8435383c107d5206e058892e901b09cc0aac15506f51fce3658c588de71bcc49847818f42261436687610576110c28846f3925a1d5c3c087f30162302446e88550de51e06406874f101a0cd419787570de61e04471859f181225444494781865e0c9c50e878110ee241c16f80b58e5a02d23c0c327143a1e0439b480d8de602c440688891036237442acab703523c6a40dc339066e09a4440480d865e23f4058833511ea0a8c19382df167a25ac72b8963181220323f9c7351ed61e0a3c0c46708360a8c57e887b05be2c5416781cd12911bce3798973118a02c45d789768b771b2c2dd46f381621bcc4608bbf12e11bce3798757174e33bc25f837706f2328c6cf474f88ea1cda379c8b51c022ebc1378339066e0cbc05880590a5e23f468688a716361fdc026830f149a2372250c4d10c6a1e0215bc72f160902c602c80b10fe61bcc3a780b100b212843f986f91b6e313c15b8cac8e9f016405887f309423b0c15b88850de71c7c5028a151e524002250c2b701621fcc2fb80590f2a106c2508fbf165e36c43a786f319591d3e37988848943128405887f3056e25b433188f7066a21544b944a18e9e0adc3f980b10eae206c43283351be21284609879d18e206cc33289f712d121964798e93156d206e15b8c0501611d3e15b87f3016201643ca841b1036222c3a7896c9037106c3ca805901621fcc15b881b10ca0bac4438c09035221ca40dc9691812206a3a7c2eb10c90ade3f980b100b21e5420d859b0e9e21d432582b690eb02c402c874f1d861fcc62786f91b6e376c445887f14ba21d23a7c0b10fe617dc02c874f1f7e36c45978beb035231fc19a8df1129625f44694c7f80b202c43f985f70e9e06a46d88b2f17d623cc46485bf04d223f418989f311252fae443887518b60cd447e831112fa21ca597c2eb14c91d3e3a7892d165e24c23a7c0b117d602c43f985f70df201643a78c7f12e61cec52e894a98ff016405887f318fe39a44984c7f99ba0dc419a8c7f10e9337666e887a97d70bac1708887111621d419a8e6894bb0ffc52e485592fa06a446f473b91e6337444342b79b2e1cec15b474f8e4211fc3a747f3925201645f580b10fe617e47df86f71b6e3b0c69e47f397d602c402c8855180a1fcc7df8d418be224aa3f9c05901621fcc69ecddb10f532b64a48d6511e11fce37b848b05d61fcc4954c058cc624aa42acbeb180a24b4473833518b621546564c058ace016437b80b10e460b8464e8925125a0ffc60288fd0ec63972602c2a30626301442a889897d724a449880b117d617e402c87571a7a37146a0872108fe347c36e8d5711cd35060588d411bb637166e2892a9a7b02c42fc80591baa379c390847f1a3e1b742cd83a908ba023c69e88e69bcf37546a08ddb924a35944734dd58ace295c3ab80b100b20b845bd847f1a1a24941ff8899119e0c3c72e88fc9b8b17e47454d4180b202c4761887a965f2cbc7344d318cca1e72602c327059e06cc6024c4d9cae24c25f5c92d13be24a24f3c14917d5277e6d2893090ab2cc4365875f0ec20ddc1bc827304be051c506838d09a610aa420c8d910e6122c3f9c71f0be21d3a26dc26913e502c605888b4841725f445640b180b202c43ca841b13ce082c11286f3125a3714495420b8162279c6a088fd0416226426d863f8636233a26dc05912521d8c197829705f60bf47c5892d0efa14bc4e682010292056c3e587e3109621043f98d831cba159c49589c31832136c626420b80b202c44f389291a8223f43b1832f052e0bec17e8f8b125a1df40a880e901d6039c593837504b609b43e587df10aa18fc60c846313be34c426987bf0416283231fc92b1fe6159c60085890c0e18fa6a0c0b113ce0c4c44c8151164e2cca656c8fd187f0c4c44c4b179e16233a4f3c05901621bdc61f887b09162c5c60c88e71ade24aa112c6f70be6192c627873b074e) (ReplayFast.packedGroup 6 0xdc41924781866a239a30fc6f3090a125c2c880bd06e2187c47e887305da37046e1878110c921ce644832f007612143ab86f90e46282443985e9111e22fc452488f8bd20cbc01d87571822223c45fce8d1a6233da439c6f9090a2824496878198b6304445f461f8de6121424b8591017a0dc43c082ed1b82370c30f88659e2e230230fc6f3090a125c1b88591017a1e041768dc30c3e39a46e988be8c3f1bcc242849706e2164405e878105da370c19a861f11e11e0624286f90f2a1c8c1518a090f0217a42b98dc310ca0e9c2e382c11c61219620686f50ef2277410547818df212143918a09125a16044328c090f0239a46e447819cd222fc3c088a290cb164443288731195258e2eb88b49197302446748658c3e22fc68d88a28c3f22d43ab882d156e18bc30f8da1174e125464948578e26215a24bc497126116fe2b38864892f24a4379849708f616fc47386f3092e258c23d86fb0f2a232c4208fb10751232e39088ca92c716444b189e30b222cdc6d2840d08f61bec4968899109613ac7f888b31255258e2c88339066e258c493882d1da9258e6d2892d1096258a24bc591092e24946f988e6892f125c2c88723140622d4492892705c211b47888327065e23f415182d1011e2caa501c723092e1bcc465c8b505c2357a24bc9290b22125c493882d19f22f5476a44979b4a1644379841b0a5e24b44258ff11256246c2b38ab7119e18d44b18b371132125c4654963956e188c31a8ff11236233c2c8832f11fa3dfc4f9826d1b963682465c9d71d9122ce2b38e1e91631d8c6aa8aac90e70cbc764484b8df6121460b48418df611ec2068d4d18c60ecc25282c8892f2bec5d38623092e13620cdc795033603fc63247f384da05523f7c72f015e2c1c1d447818eae00ec55b87851b961e741e5860316be30cc31e46c38bce1b0c005469b8076280c1bc885b00aa08bc34d473b852e23f22c8c0db125d11063b18bdc81b71e541b8887b0de21bcc37d80db0b220bac43a85f71b9e1c140698ec314ca11044b4896d181206a442044418bee37f43c0873b129611044b94781926217dc37d8a750eae37ec473459181b621ec2c8878083a313a40e8478186e21e54378871b942a24aa34cc5bf11cd164643d86f301b600ec3ca837101a61bec378859109d236e40e888b51e2a19ac13785d7182223f43b88c8b135116463f78930888710e42c886f484171bac3bc877b15c210e20e8ca090dc2335a06dc6f306e21e5443d86f10076034c0e880db12ca082c45e82eb0cc1082e06d887b0de61e541b881d112ca36e476f86f10416257c60c8b5f12c1082e43d86f30fe6036e0e8887b0de600ec3ca837101a61bc406d82eb10ea19844b6820b11ee00ec3ca837101a63b0c4b9866b066a2d343d083a10a0235344a7844310b9198627487811f79082e01d879506e2034c761887505d61c8c38d896d12e626b451288de81b721ec37981d100761e541b880d30de219846dc884b118a22bc45f84e9066a1c7c60c871b1182082c18888fd0ec6021406d8c49111e157434c85011ddd203e3b18335007631240a1880e90970dc43ca86f1175224b437d881b982e24aa330c1d110f61bcc01d879506e2034c37d86f10ace36e440d86611182231442588731352194c6b548738dc21db43b78d5f0772036c69a486597ba0ff470f484b89d21dc44d4861b0ca2190c1dc840f1bc2162a330c3710ace00ec3ca80d30df61bc42e9866110ca174c2b389e911ee212c27488fd1c3e1d8c1fe8bdc90cb27a447946618df60cd433088f3109723dc3b884e91352387c328864319d5206e43d86f303a236e44d6881b118a22b41888c5b11f9206e4d68d6318223f0c47b41d190f61bcc0e8881b00761e541b880d31d8625846048a2511ad206e43d86f300761e541b880d303a23b0c43a881b1b4a25a240dc03b0f2a0dc40698ec30ec3395c49641d190f61bcc3ca83710df61bc43b088bd1036257c0e88c1712c1074613781d1140623ba0e8c71f05c62d7c193832f03a223f240dc8bd0fe71bec1b887950de2166c78487230a191d8643d86f30f2a0dc437d86f10fde1fcc60b8db9117e1d8447847f38fe6218c55b47f380761e541b880d31b4a25a43b0871f11e60b8c3f9881b1b4a1d5c01d8ab71b961e7431a8e2b1631206e2978c2e8fe70c9c19781d112111fbe43d86f30f2a0dc43788db90fde22bc2df844111711fbe6b7887b0de636e447347818dca1b845e847618eae0cd401d8d631c5629fc42e46f3807602c449146f1891600ec0694669881a1c847df8df71b1116fe3908757007610346ab458f8b1e195c32386d1077113862e88928896713841dc4101929e02bc44540ff807612cc08080ff11fa31243b185bf052e05440a48ab505fa32843ce879f093a279c33487ee896731f4080c4b300761bc408080b11b011bc607f841b017a023607e808c89671c1c3a780fe80fb01f425941018d2600ec37940ff8076316407f80590a5e1a4c40d81010de51a6e34d87f6820322644be831b06ee097c080469b8236328c36682ba8d332fe43fe8c5b0d2f0a743b18b1f1dfd062e1c7842c81ff206c4be837706f22d7c0a380ff04be09cc02c852f10362b0434c87a10f3a1d845b5846717f6144207fc14704be09cc07f80590a5e206c05888f511ba0a546a18bf90fbe1f2c3f587fd1096)) (q (ReplayFast.packedGroup 6 0x2bf61dd83b8956723d43348a6588d2285604d80c68a2709f42fc86be883b107419888e6883b23f43bb8327083a11a47c3441d91fa1ddc19385130e0a2a843d987b10a021a047fe8a150666049c3d1841c942b23f43bb85130e0a0c9c0f18a150f661404550884912491c1619388f315423b344a585011091144e29783270e0a1c7439288f50cd225ac5e2829507fe326c26886d50ada144a50acae9142701244d54a0190021aea277c51d07de13bc5004a0388fe3772500c7b50abe1a144c849e3932213bc4e849ab8f661ec42908b60933f0cbc4c7cd9d14be26065068d9f19cd25a62588a12873713441cd4841846a08723fec617042d1a6e01e823d07d61a92289c1e306662124289882f108519a6550894c883b2a84475439b8c761e2219cc8d51542234a19bc32f1c56283426886350f110cbe3ad8c9a83c732a40cb41d1853e080c55a419b80a2266202cc1970e0e01645df816303c6192c0cd81970e0e23f419787630f3a0ddc39a866504aa3ba20cdc16303c601640cb87070e621dc45d28a010e6901660cd81d101fa078c0b1805906e20cdc4c088b4866f1dc466b84ed066e22d20e8c1e3119622640e8826103c60c4c63e837683a3078c43d819702c60164334846308ce24940cd88b511320c4c6b084f111fa2cd40e843378736365a0f1c9311a1a078c3ab81970e0e03fc0b185810cd22adc5d384bf09a210747c0863d11fa181472e41e39a1a1a6c45a8c3300b221ec34d88b50a5e0cdc19c8335065e1ff447e88e7124a0a8c057872f03c51ff60cb8707143d078e1308b27198e078a34dc9310ffa0164297869b10f6065c383866908c6119c49280af16ca340c660469b91ce1d5c2cf869a8ffb0cd4197832710f6065c334846711fa239c58a89248cd32b640cb41c1897e1bca0b1c923125207040b1896910f6065c38380590cd222d439a8737113217342e8846308ce05cc278892b0aba158c49285170a3e0fd41f7872b008e072c70683b88cd3065c383827586961cd20e0c2750cd225a442081970e0e0a541bc8d4316d6051c23382b906ee08bc5fc87eb0ffa028c00281c09083065c383899e82c719a44b48059108224c429781970e0e1d5c07f837706f2295c02a879d194608cc0b1427584ea239a4b4c1970e0e384a465c63f113113ee6b4879c84eb24a443d81970e0e1cd439b85d10bbe119c57e88b505be263c64a892482c709d427d81629083343449840d39eda065a02cc1970e0e1e541b880d300b221f2334c66912511bce4178cab15bd19a619a832f064e065c43d86f311fa239c15186688de72b040cb46698ba2177c4958e17116916a66fa89588b2309a446041ad93ae23f20cbc083125d02c63b180e70a162acc17e40838b2202f404180b10de606b4334847b0f2a16a41708721032e280c47e876313b200ec2068d5711d919a623d86f7193a0b8433441ad8162065c0418591035a2104330484b9e1e239a420c72305c2245c0d488cf101f25f449641ad832e16440d689e28cc3239c112cf0f124906b637980b101061644242866105c206b411288fc835b121437b8771035a155c2fc86e50e9117c638f85f10e910896274848503a3203c47341ad86260c442c7892c816306b405881970106164437989e308f61bdc7df84e91afa2b8c7ee41ad8162020c2c880bd0f2a0dc40e881ad0de611ec5088c1905da0ea442041ad810602c42c880bd08fe06b437941d18b22065c04181d11406232a0e8c0b10106164405e847f033606b620689ab09d22f4459f810f035a021a0cdc92301fe24b2058c197010616440588a0311fa22d44f186f70f2a07440cd8c110dee12142748ae31352191c50a858112d22a8c78a840f0e4610e42ca8748833730440cd41d1844a12140e845bf8626319a058c19701061bdc2c88a0311fa1d8c01d80b1116a24a4492892318de3044493892d090a13a4425892b1fe616fa0cdc19b016224f2501c313166e22622c7c89909b7136c467419781061644193832f066a23f4532858f032d14d6616853505570aac005458f91ce00ec0588a030bee1dc437b872305c20a8c1898a7505a2163c6338463191d280e6d888e8832f1644041832f11fa0cd44738a650076280c3b886f70e460c4c58385f31412192c66b83110866065c2cc4b07925a3de445a458f8dee12144d4858f0e91280e05888b706260c4444d8a0311a1299653283351252239c39182e10cc6245c495892d135a2cca53fc8e91b6e24f2532cb33116a098418989f31131280e13089f28f0311844fa84b48d3312ec30f4627956e2e9c6fc83cb09b1187e31d86271061020e041892e892f00ec05840839262125c2c886f30106187c6d8878108f61a623c0cdb114061e047888d7511d5280e4a28df311d922fe57083b90ce319342cc461f81061bcc24b85910c3e232c45f87950ce22854391840d05461be41d489ff18c601bc3bd8cbe8ce3285433849dd924e11b4492461f81061bcc24b85910c3e232e7e088fc8c3f187c45fc78113c5187e30f89e290e722ec78888b88c3f11ec30f86710e4611ec1d385e90ae61e541938e310b8219ec33287570df221cc447cd29124921ce01d8757113e2adc5d3879b0c3612dc2808a6b085e3afc5704671916a1d5c2c08927124a141c4958d29192619c466c461f9c7a249a041c4970de6187c0d4808310cb) (q (ReplayFast.packedGroup 6 0x117c4ab800108c629e42e68854800300041dc861107da1e4c06484b716da109c21686d3001e080c4df400187760f8c27b80c914c63b8430d80010b07361c110445f8cfa263c1dc421f8536047c47e832d06560efc15781e3187a0c9c57e8b130f66140437b841b017a117c297847316e22cb42c184b709921314531861b0b662d1410f88d312a216b445c82610441087e19389070c2223f428086f70a46087c1dc45b388e6185a10fc21f1889160e5b6853f00a63b8210fc3bb065a0cac1b88219063a03f427b8a630b5a186c1f1821f00a2081c2c1445f88be249227cc4ed0cb6298a22fc1e316261076550892687db18443448793008e12dc0248b6d1dc10f8e07e83bb09ee16b43a98a62823f0efc57e829b03c62c4c193841b017a16cc1888f87023e234c4a88b271171047e20d81e3064e2bf4589829b0b663e1c37b8c3d06261ecc28089070a461074239811f07c60eec27c83b8823f242c08f43e395fa0c9c0f18b130b662c8c1938afd05360efc20e845f08e6078c5898c3d062616cc15787b30a0222942648b6d07c62cb4066853f014a014c3f6883907d9117e0f18c3d16261ecc29385230dee0c441898907158a117c342867d077219443c98b2d011e1b1c3fe81d510d20024577441d83c60c9c57e8b131f0e249a1dfc3bf083a23f21dfcafd03c60c9c58985b3077e239a2d9c1510b7e2a8454b43bf86e22bf414d85b3077d25fe53386571c1d16ce05e846308e6221453c82ed1bee24945018926877f0dec199833103c60a6c61e832715fa2c4c3d985010dee033402885b3191a27f42a083bf141a12dc3008a630626047c44e82690a46272445245b392fe0dec066805106660cc41938afd0536241c33281e3162616cc4aa8ac512ae2c8c188833892ff0dec1938afd0536241c37b81e3187a2c4c1b88aa112fe225e33e86cc853700ec14d8469112d25ae60389aa8537078c57e8b13064e2a7c14d8aa112d50a6e1938afd03c62c4c54f829b02be2c1a54fc47508e62534550895885370a6c4b5cb6b12990a6e58a8b1900762a7c01d8afd064e078c1f180c7019a0dec11880510c2e1f2c7708ae912e20a6c2018b6d158a314c4b5876519fd185e06680c707c600ec58f829706f62c8c02887df0f963b8430b8ccb14420014201820d0c1a1b5258fc1e31ee22ba258ccb1515fa0ca41988333018e024c64680cd00761cdc1bd88fd00a21f7c51680f30c0a360258ac32703c62bf45898aa1160f2dac4ac4afd806e24c2559c295187a30a230bc15f03c609bc30b4a2f87d2151a509c32911ed263e32884f714c52546170848d1109210639487b310820b5a422c66312a21a3234fc8f30cfa1a7a420cd4b03aa0676004819d0dea12b420c4745833a002474146cd9c921a7e1dc865109da298a34dc1b7188d185e3f18845191a033428a8545003a003c21486cb0d9e1a7a302c4c9020d160e5ec87de806f00dc0f1893289df37d449340379bea00dc493445f8bf20b846db839f97621d4219bc00d003900de01d874f066e0c9c01b877711fa0cac196899f04571d543bb88fd0f061e14268803b0b3e08ac1ff8a391cba18142c1832f141a18f40ad840b06f508ae37586d90e5208ac366892484571dcc3ba8971129a229c27783b8806f0cdc3948327006e284c21d88411c921ecc3d885210d3608ac118832b11fa011c30b845f0cc6106c234837b02862f1425b843b116a33d44948a050ae60ee41f885630e8a0e7c54a46178d2602f4346861710d201dc363888105c23d5234dc03b07fe11a4517869a908300ec50983ff08d228bc5e284d5097e00dc453898f04620cac47e830f11ba18c44204a2f8256201a509c3271f0d2606434807d1529254602182e11c2239fc51743e3823a3c9a01bc03712590e7e03a8418806f0cdc39483271c921ec433e8f8708d22f1426a83b911320c9c19b8469178a12dc26a89510e521ec434080bd0e0a106c1f788b5135600dc4c0839f12520f8c7f8861b15f5260632683e3071628e24a8c7290f621a14550841b017a229c4d589910eff123c60547058e521ecc2908aa105c236dc36f8f4a8d9b147468f8dad0f6a16d41d446c18bda2e2a19bc3370cd311d45b54337866e107619488e6866f10742898333066216a447e8777064e0cdc3ad87590d9a106c05e866913020afa334c1e3187a1ecc3d8867d0d0a37d461489450a46149c1dc8047077601245064337883a144c1998331133e107419b85128b671f2c412803b018e0ac404985b30d9e15bc6a389be8b670e8c2d945139bea23b219bc1e3083a16a461e88fd0eee0c9c1988333017a0dc420d82bf1bea0a544ac87b30f6230a43c1867d0d0a251430d85230a4e0ee402383f30092144c19b82ed15e2254a20ec41d0cd21c9c38e88f5129a0cc419984690d372f1426889510e0919a620e88fd0eee19a43ad87590d961b04297832714262a843d988eb0a0211a468c8a5f100e1dfc4a888271b3e20cc34d4a1386620ccc4c0ca5f12a31d6c3ac8981141919a620e88fd0cd2167c44987830c6225424c0c15b1b0919a619883330cd11c166ce8bc5193613444c046699b3a297c1978783141a37b4673441d91fa1ddc0f1841d0eb21d6c3348c3d14261c12334c32711ea19a45598331066611a40ad8d911789284e19387b11c9219f44738afd064e0cc41998a131419) (ReplayFast.packedGroup 6 0x1dc36b8cfd0db2229c1df81111322278c25989d0833b17b42d98c170a4e1a04503844f05821ed20adc29b12910526473811f93d222d208bc8cf0cb62c5a088c729176e26aa061c64316cd01de03b81510c2d02260ce85210efe011a03bc001018601dc4ec889e80ef030c125877d00020c4c03b88fd13b2317c00089d904d20dd40a4815b1f720d9a03bc24b07da030c03b831b125a00046db892702be233c4e688b480ef030c01d80890e6e000412581e3162600ec1f680c3011201dc088831b03c239aa088c737096e1ca44b8895913122ebc0af8111022e33f406683750a02005412a853f07ca019a03bc0c3011200ec1258313063601dc08f873703c3022414b800111ba25644a6815f16e22cb464683ff06ea014404a8099196e3a3a08fc0c30112092c53183ed00761cdc394897112b238b459689850826148c04786811ded01de03b89028187226429783ed0076078c1258b130efa000427883130636298c0f088fd052e1d3c08f84f70a9a14bc394824b0efa00041b888d31cca0dd40a4815b06ce118c0618fbd14ee0b842e681e911710d9e14b858305f60bf41008d08823f14bc0f18b130efa000446e826906ea050c0a4815b023e25341ff84691a3232dc2c182fb05fa081c10084991419047e278852f0e521df4550851d176e33942ae855f0c22118c1f883b90b0627ec08f41e18496078c189852f07da00ec589877d0002078447e829709ee0d9c4a5854d87fe11a42dd8d1889ef13c455084f710990786189852f00761df40f08367121225c44a5829708ea15341ff85bb996e160c36a82fb05fa183424c883e8b071d943b385ba86cf13c45318643131e1ca41dc86cd176e14640bb89d083c313c4531872916262a8428e836719ca184434481e109e2160c531468989e2298c394851d19ca18445898aa106ce354c717868d0ae627c467143ed849622641f681e3162600041b884f10626298c34486608ea7131466246d38e4e0c4c531898f0c860ee44c284130a4612d434287b301ea0daa344c72715421474344813319ca09441b5469f852a0a5c471432f865e2532344c727154214744d78ce50abe1ab42de461780020de211fc201047d16fe20985230f0116f61eb83fa8b071a1435689910abd0f8e7178aa30c8625821d5c13306d5092e49884ef04960f8c1d58583000224b45af88b48b071ca4170874d08c600041bc8377178a052425f84d11b3e24b21d5c3e3075616cc6db8583045711a45e284d1097e00ec1ff86930e621ca4000837906ee05240ad8255125622d412d8a0d0eb238ac2b686d50f0624a44e3861b0be608ac4b5458387c60eac2c189248b6717b47f48a068b071ca464e847f0a3a35646d6403780020de401b837689ef05dc5db4037829200dc4b843e38cd224ba125c3bf07c613dc0f18c3d0002106c05e851310ba3c3c04b824b10b606cc2938339057d149e60b85ed0d0217142e1844f188513de1b880bd0972117c64e847f0be20bb225cc3ab1bbe17e434086c1159236644d186e903962a94703836a88bf239c000885d1e1e025c19c894a87c70f8c1f6c077124d0f8e1d48001017a280c33043bf925e202c47343399782267a197cf0f11e90a6e78788f0843f1c6410f424b80ee251211ac361059d087e04d829d0575003e000837906ee05240ad800f13310676247855c823f104c73a408988ea11cc4ac40778002276201bca5f065e367a007c39b065e102a000c1e312660c9c0f1841b017a00ec57e8b13053630f437b89070f661994280800108760ffc2348807001e14bc0af8b2d006e01dc4a888fd0656109c6a380cd1d8a12dc26284b9088a298c30d821f011200647b88b451159022623487cb1a5a28344e18ccb0ade39c201bc00103c60a6c61e832715fa2c4c3d985010076003c596809b02be11a41ff88070dee00dc47e832b084e351c0668ec5096e13144498a630636186c10f88c8806f000457e800f165a026c1898ec51125003e000846907fe10ec0f1829b187a0c9c57e8b130f66140448386f7007600dc20d80bd001e050c08f8077084e12dc3d18a630112023c30882e112a236dc5fa884480ef1ecc483819d00ee04f4188886901720024125411f83c60a6c57e8b130002003c559837302b605441ff8c3d064e1ecc28084690076201c37b88ed1126392408f831309e20c6c1dc88fd14c623241dd8d250656186c4778dbb0b05003e05e841b000211a40f1829b187a0c9c57e8b130f6614041ff803b100e10ec37b8447011e003c0ce88fd0656109c6a380cd096e111465b8a630c36087c11a89511176235465a86530cb2270c7338956846b241c30886f71c92233c27c83b8843f0dc410c831d01fa16b4110805104c200720cec7b3120e1bdc15188810d8e0b840ce83111082092c2de8980801f00041ff803b08d2078c14d8c3d064e2bf458987b30a02111c04d8807120e1bdc4768e490d3e047c1dc84ed1a4a13e453188ef1192186c13480cd001e08d42228221135a012c4e1411f920e1bdc3088bc90f25003e2768a630c360872000c1e3053630f41938afd16261ecc48386f7006e106c05e83bf023e23f4195832d043e050c0a8815f06e600044a28897113a14842788a6301121844422400182be056c0a882af120e19940f18c3d16261ecc37b8aa10a46149c63389e70fba0c6c51688330672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c4ee80bd141623f403b821903f2057c1bd8a51099612ec65983791b3e066a0fcc92f0df60b846f781e311fa3a340fc4225925e0efc05f82e1142107e6633889f08fe255a088c92f017e1e5461e82e106c22c4474c8880817f12e405f88fd03f20894088830f11d908960fc80bf11fa12e403b821913ba089447b88ed11d6057c17f4225925e0efc37d81f906ce02fc47e800116aa057c5a9822483f302fc47e84b9125e0efc37d848514ee0d9c2e685f7022223dc4798f5111dd04461948b1d0136025c4a78413129502fe08883bf125e02fc2428c6708c61ddc25c8795187a07e444988f711da23ac1af8c2706f107e66338a15124902fe49783bf0df60d9c08884b900ee07e4633824b035202fc44988f711e623bc2678a7a817f0de405f846d113a253c14d894a817f02fc063809b129d092e63388ed128a277450a41f9877e24bc37d8a7703f2078a05fc15f018e033404d80bf0496252a25cc92f077e02f425c447f88fe0de2187c15f06f232cc19488f7061e23ca14dc4cf06f608c47b88333021236743c48dcb053512e623d86fb0be237a2259c2a717410bfe1bc82ff0335126628a854288ff0cb4528837b09ae130c6cf445f8eba2d5a19cc09b0671104e14b875d14a20bf41bb8f670f050d7e267846d0a810bfe195832d052e1d7401d8a5106f609cc01f8d9d0f0620146f6840509320d7c17f818d04190c3e528837b099612ec6cf419b865a0cac1bd819b019904461878077916a24bc1df811100ee163c37d82c39b6e24b20cec76b1422103423d86fb0e521e540ce883507522f444ff84f309c60b0c1dc867d120d0fee57086708247048c6074111822222d21e7c6fb04cf11ec60b8de88223044426d8111125e01dc00088911fa60f3a088c111125e01dc44c88e707f602240f0ceb31249022637b84130f2a02240f0826712ad104e0a88001127a24d41b3809b08c6031a1fdc0bd077e0fb623d8deb14f10f3e3ca889b1122227c37d848503c217c42fb88a3135a2282133c29502a21e5461e8001017a0f3c133809b16a22c74063832711fa118c3bb83670f621bec340893a84cf0dc413383ed126e089437d836687db1e540f084b9126a1b645ce43cf82a2000405e859b04ce026c0638463158e0d9a189c08f10b9099e1d48267126e37644a242678f2a07845018934844b24dc23d89448223219403bc077125e044445a86f7055e0b846d88db7119e1bdc6b68001044a078c4968fd312a626b44aa4225927229fc4d6893a8223233c45a892f00ee000417081111b62089437d8def176625cc3168964844b250431b8938822301dc49783bf05c21bec6f7879504ce3f4c17082af044a04446fe426780ee24bc1df82e103c6249a112c97312962674112422b896e1e22112cc7308da057c01d826704b20de43c18d9515d21b2c4034077800208ac3b58077044a234446488ad09ea0c4c47e8329079e0fb45a988d2879f000446887950bee07844ec88d4844b239c1158077077e13d418988fd079e0ca43b584f5044a0fb623d840d17a10f3e3b586f70f263f9c1ba864707720f3c0af83ed118209a452d43ed865217dc53c847b04490f3e207876b0dee1e4c1e785f70b2a22ec2428438879f1e5453c81e108f62d4c4a243bf8002248a1d2c9af07f501de11588dd00ee2564000893f0dfe03f43be8f7d11ea1dac1b88fd312e20c4c36988fd16a625321bac76b19ad01de47a831311fa000403b8b1c8457239c11588ce849731cc7b88808845708ac498815f04950d9e3ca8c3d0bf21d2219cc46d018d092e639837904ce2022115c00106e202f4497822b0f2a000419c894111be256c37d824a8673233c49387950002248c37d848503c217c42e685f90bee2ecc19c8afb12bd0ce62fb8111065f26b4494424b890a07842f885f90bee25b44b989ad12c908ae45b88bb05da078e3ca8c3d1abd078637d8f2a822317342fc85f712e625845d98afa811317e44964077927e023c04d894d1d5611e451b40379962311432188da8003078c499803b0e9e0004125400f933a23f2000c001001e00dc088808900ed056e04a8821074a2ed2044c66302b501de08881e1124a01dc36c86d70dbe02240adc8b519ea24b2044c3ff0076056c170846900761ecc168850114b100de00081e108bd003e01b80019bea249c01d81e100ee1b6c044800102223e5449283ff001e056e1b088fd15320d7a007c1e100ee1b6c36c8f95001e08aa088c0770df224a2007c0bd0e09000604480011096078403b86d70db60004475885b0366003c3408c36801f0784475800102b600044f48693001d02260f080770db2000420d80bd065e253408883ff08d2010c21384b709aa229c0bb808883c319a40f042c185821bdc3e042c192ee1be44b242bf807611d43f841e183c2092e03b8743125d078633480770002106c05e81e1058216a415f86f904960ce46fa8b5f1176198c72b895486730004289885d012e0ce2160c0770dba1b6436b80010a3a0b045508dad08fe2df43d7808f075216d43a882c310ba239a160c03703c30784277400f90b606fc007424b9bea254a0f0c0770dba1b6436b851d173a382455086850496023c09d8901000207840a884d510ba011c47a804906c223f43ae829705fa0bec0848d1706ea1e1c075822d0c0e0a6e1e78a0c84971b7436b8ef683c3) (ReplayFast.packedGroup 6 0x1f2a4a4c28b04a5197610c865c928b103439586f4927725c42d98886926f06440ea492b8a021e92485c68506b61ed2483c4d5157d240e1328af48e871c1c0cb459b8b361d0a366c59b0d9924062cd8c548a2b145449546078c0e24aa139c27312550f261e4892a8827166c20940b5816a24aa2ddc5bb12550cde19b892a91f7166c77b45278a4e24aa061c0c3125523c64bf892a8a6b14d449546c18d8224aa42bc857125523b656b892a91c7166c6d146c38d8624aa0e3c1c71255237e59e892a91bb3a9c49548d9974a24aa46bcc0d125523564b3892a91a72b2c49548d19a4624aa464cb81125523064bc892a91772e2449546e78dce24aa13dc27b12551c562cd8714917327dc49548ad8b363fca453cbe31255228e2cd8bea914329ac495489f9fd224aa159c2b3125522765b2892a912f3c3449548919f5e24aa43ac875125522362cd8d0490e7166c7834213842624aa432ce471255217e739892a8b9317244954853959224aa428ce0d12552136562892a909736fc49548459ada24aa420ce07125520e66ef892a906f370c49548339b1a24aa410cd8f12550a662cd8298903b34bc495481799ee24aa40acc191255202e2cd88fa90132c2449541cb839624aa0e7c1cf12551a0e341892a8d171a2c49546878d0e24aa33dc67b125515ee2bd892a839b073449545b58b6a24aa2f4c5e912551c96392892a8e571cac495471f8e3e24aa3f2c59b10a117be2f7892a8bd717ac49545ff8b3617fa396c72d125507562cd81d48d1b166c34641d78b36075a2e5c5cb125517162e2892a8b87170c49545c78b8e24aa2e0c5c1125515fe2cd857e8af315e449545738ae624aa348c59b0d2117ee2cd85fa8753166c1d447c1931a24aa2f3c5e7125517b62f6892a8f7728144954781851a17d435f477f8b4e1b522dfc7270b7d1d9e09e8e428ecb17dc3a8474f881e2f423a1c2510d2116161758dae86570cb4195858514a11c4619f8f0e856b1c9c54482b48e0b0b641468c030e522bb40f98efb13611b4e37c85f318951b36146864b0bea1adc37e80a7148207cc6018691172e0ed404089948d3b0ba424487508d330c9c15d468984ca32ea340c763141d032e0a780ca8cef025c0a280c68ce7077c06446718dc63bb2336c72115e114de020805d1d59046e39387b081630d0c05840c18e6a1cdc194829d0e1a0ae415d875d0f061e141e58f7306f208bc34e81dd00aa030408d853713321fdc6e5840a8cd330f43d9405980020162331c7850d321e0a2fec5df06bd16de2db85fc888b111c22280951b1519660a980cc8c2f099411040a9882a02a422e4613899e12aa307c359014e3b3a306c76305fa2ad407380e9184516ce2d9892d086e248a303c71f187117c617487511a4e035c0558ac3071116ee2f686811da510de6dc88e705d21bec2448a111b72274c37287510be630f43708c17199a10dc21c84b7023e217404785bb062e06c22ddc95f05d225b42dd875714921e1c011863715fe236221bc39d086e299c1e98ad30b7624c44f488728b7725244aa8f1112d916ce491848905d23eea2d8c2bd0572049c05145a9861223f20aacd9d1b963d745068d9f02a9164636b8b688a1f1dcc69543c983223c321e3c63904420f242c640ed84c2000401d85670ba630044d6858903d2324465d81e5078e00640dd81b70f760e5440a881710321f9440e86770b560e8c3ee89e71a5a143c19680ed0259163e3888d728b0719b40dd85b08aaf0cfc458454d8ec6214a2a1c2e3015e2202124c7b10492186229fc75d0da914563408e868a27113c1d344f983661ec4193885a84e31c8c17184830e9a1d4436e85ed15a10976138825d141913de40c883689df1de437a44db8012021a11ac729046912e608e8cc6824b0d0c17e81250f3d121635086a90cda2dda23fcdcb06ee0de40a38d9e885f1bec6db441390d2341436343ed832e250c000888c86cf0c04124821486bf00ec39a43418912221219cc4770e710c3e314830e846f0d0417d82370f390cde3928fa2863711ec1d34311807628ca187c5db15f50bfe1d983b70cbd0bde23d8d7c8587111c22280a113850a6e1328da684e71c94606425f84c2164212cce2b1bf2235a098c1310171092e3ba84b484530d841a6897b032e2482094c12910b9089623a8b8e83f3217c33b41e386f2030442e41a1801206844b4830682a30cc412c8376820b11dc5b540bf87e6022632686be80ef22d449780bf00ee0efc18d8089020a0b840f18a1118ce277418888fd1132054425b80cd06f6014412f81091a2e0cda0a8c6f70452298a082c077125e02fc04483bf0f2a0c6c37b80bd07da0c4447e815118ce092c0828a631cee12dc27983b90c0207e4112846d06f6097c1398d17130e19ca082c089125e02fc03b83bf063602f41f6831102a2092c63388fd0c36196432d86490772124c0fc822508da3acc477837b019a097c139898713b232cc1938a0d120e1d942b486650c1e0bdc00e800d020908966338b55112507e647581f91139054637b876b090a13e44d486590c9233ac2ab4089817e01dc49786f705860efc18d80bd07da089447988a5129602240a88338844b1bdc3ca86530bf20a0c5318e770d6e13cc30941f986522cda0cdc42f1a2102fe05f88b48223133c3c440bf877e02fc088822512621e544978c3d05c2)) (q (ReplayFast.packedGroup 6 0x143a1eac55d07aa1582423c4ed0f25046e08d85288d2f0a743b1869705fa1ffc24e88470a2103a607480eb13350cb61968d4e9547147422b47438e862e42550c16f0302011a1aac35519ad2a7e0b1879915b12a6619a81e2952f0fd42b0492b811e0ac4495845a94ff0b3415281d492bf0fd42ac895e94f335c46014a77864e27a2535c37d0cd118f657c858a8c070f2c301863c926b11bc49a4a6789be262e27683b891b3020c46c42138ae619ec32087790c32084c46e898a932301044c84a65810a0c8a521c62716d5279e0c0816f13cd189e3cc8a4308ea11dc23180bd1c0624cc5548bef017a07647d5872b081a24b456085cd0e0216046be862715c21804428819103563a3410c8213113223f4528899d09ae130c31e46278926145c4d0806f010e002c07e8627034f069c4674a4392663f3456048e18df230f437a48cd8e4a3f92435c7270ee621aa41fc395103220aa404c4e709ba0ee2019c00d078600ca3facc731fc11e2e28c83b8885300ec14b8c9f11c22d445328de306760596027816482eb202446a40838dfa1df437486e10eaa1dc43b6876f1626020c3c583550e62065c47e8a430352079c2fb83b9122623340ba8e53052e0eec1c582e105d61d24472887908c60c7419f885d01fa025c17d82fd085210b410384011b061fd441f4a439486020c4914a4386aa1cc4589819712220c5c5214a5f89161d32521c8dd001622d452188ce94b71c6c63a88d4948706440c3835516261dc447e829700761db43b783b907761d5437086ed0dfa296c18c8899148621ec52f82dd11ce342c19f8b0f193e1c6c17d82fd08c6081c0758cd11419297e3dd8af10e9a1d2c685892d08c61734473826519a20b3c65d8a5e94870ba43dd8af11a16290a52fc3270c19290e398819705d23cc4521848b11ce22641678ec5064e2cc44a54a5b86aa1cc45898949832e24421aac94906aa24424a4cb1301061e3602c892286ab24bc1aa876d0ede0ee45898bef125a020c49180830f1a2dac231879908e2252443d495387de158a1aac3551169237600481aa86ab2a4449783550f161ba42fa828d169e05d21aacb130ee21d5437086e906aa239c47e892d14da254c2e687c086ab06940058355125912ce46e81cd16720e9a1aacb130ed61db43aa86e10dda0b64259832706aa1a3c59881cd117112ce46f84b305a217540538aa90e7929661c28562948714343a682e911c9223e0228c148107296c5898731010624443b6876f15c2290c58987710eaa29642f988fd0bee17a452f892d116a19ac68588e705ba28444474a5f8dfa13a47f08ae292930fbc4a44a5b8eda1dbc5708a4314b3173437e878d15c6118c524c73d125d290e3b7876d0dd22c040ba4a37895a3e0a507c16f008d282e1f784e70ab528261fa8a8880c71574031855a940b1c9c28e8cfc940731d43a649fd89d2156c32586ad17a21b943d749fb8bd21d2a4fbc55b0ac604d40c089e7808e2b0c34186bc929305fc2b143a38ba60e8a458c71311611a5e19f869685871c6416146cd85ca1b3211bc763046d04963b18124924f0dc45ed43fb87660fea05ac2e50169160e2eb85828d0305ec4a446698f2a19a2297c7130d0106162978184892314bc248448d8a5e12321fcc52f07f10fde29783f68a5714bc29545298a5e14a22b0c561124d157e2af89268abb1574493455b8ab6249a2b1c563124d05f60be892683030604493416982d2249a0b6c16d124d05be0b789268a2f145c49344df89be249a26ec4dd124d15562aa892682ff05fc493454f8a9e249a23cc479124d120624089268aa7154c49345598ab2249a1f8c3f1124d0fd61fa89268aa31544493454b8a96249a28fc51f124d148629089268a37146c49345198a32249a28ec51d124d0fbe1f7892689cf139c49344ed89da249a275c4eb124d05ce0b9892682ef05dc49344f189e2249a2a4c549124d121e243892689d313a4493448b8916249a0bcc179124d208637481cb1082011a360c5ed0d823c0c3a844f98e3e17b440d8fdf0db213e4410431b8df60c6c3a449e39222227e0cb893290af30f437d8a091aa617cc27984e308662b341dc45c9913e17223e0c33f10ad01462b385d300a102d605a87c093bb029c44049db854e3d0a4ecc72d1d4913de0ea82ce87d70ef41ca84f707d514fe14e853e8d83181c36d86c092df1be4391896e93a30a8c11a48d38df2282241bc8371e06234a4e6ce59008d271e31b8b94937f179c2b983368ff300ec3ab8b910f3a37e45d38ab7092a0f2c3fc49ab8db63c0c2e349a9987a079a4d1c5730de9267e26a8788932302ac72148fb9bae23ea4c6c1d900ed26262f785c4930b1db42bc867b0c3126062f7828d0c8619ec35b497f83a218324bcc1f301c525b62bd872d054a1bd24b5c7291d0d02a6054800a828f0cb40a3837892cf1ec43d786b713b604fc5528243176e0daa3a3c1cd0e5a27c43e082d3002a31aa05ac7470169257e27f83888e0b0d64382495b8152022a4acc6fd0c8e298a4abc01b00621f5c3e7495581560b324a9c66b0a9b00ec2a6495185be237a139c5730e361eec2f48f0305c60bac139484593d2209619f8e6c857b0b9c42241e785ce36ba028ca43037a0a5401d82bd13d2049c57b81e70462014479f43a3837a159c01d8b05121e079404d80970746209470d81e70032) (ReplayFast.packedGroup 6 0x16a24afc64515990b5e63482d68487090c3d84165868e059218ac315119d255618b8f2c92a31c8463a8fbc922b1bec7f0874c8aaf10342ab450595222ba221ec479087905862828d76829b05340b087de8a6708f4299490b8e521c9c475468f8cfa1a3c67e411b82361ed2484c8410e4a3f7c35b8ac312cd155e23c855691ff05a456548db938a0fe246bc57b039e1cb444b426b84d62ae2452c8b5180224a244dc31912211fbe397860e89631d8c3e04139896204e429447a78e562e6a3cfc33112291e4619982ba8e9f058451747338cfa186418087b082c700040b147058d0e1ee2381c57705521bd2366c40f08f2145c4d089f515d51a3e3d8813f0a5105ee0bd829100cd19de28e83a68b27020c2c9460f854a336a306c03b136610e22fdc90b1542157a2dcc7a70a422b0c35d459d8e5a13ba2c9c6fd134513be2bc84ee8a7b3454730450f837a2c1218dc31b11ad11863908a1108f6103416e8d88880b181c2f6831b0b910f8604d8b0487bf0b9c5bd43c98df63f8a1abcfe11a7d0b7e16e8359180635c45618521026d0b2e271876f0e9d0b162718ace8533192c57885f30dc60a644ca40278052009c15bc29d12fd0a3e1ac8a470f6a089e3ba852883f711e44ff41f183e2283c1c441f183020e220f7c555071107ae35e86bf0c22166a0e2c38902f20c8a0d4c51909be157a0c3c48b125d039e33285c2815303ac0738a0c80ff0b7c49280af0e5e292c03f83a9039a260a03fc1c5124a02a423e848308c606a40c3872f015e118428081eb00fe2d040f5892505be2ce403a81cc83d72494057872f05be16e20e2c92505be1cbc0578a4b183502a616f89250e5e02bc52580a90fde24920d4c1a9124a02bc16f848113e20adc0e481cd035e011c09f83a917e106be00f817d01c506a61478924830f01a44884113843206ba06cc72901a3122c28640b58f5a07da03ac07506bd01ee4d3892880eb174449481a50016175449685d112520b7c2e681a900d2244415380a70102248c3c6893314d226c413e807f14ba05f41f0406980d203440f7406985be01d403480af0e5e3102034c07505be09ec51e81fd016a0364034807b0b9a1c244e0407b822601d416f827b147a07f406c8731016a05fc03d81a50bf61c140fd8b010a5a129427f83f50ac501ee089807b044d044e231807505be09ec51e81fd0b9a036405a80c58e121cca03aca53018a0b7c0e481f301c6118c06c8069016a1c24089807503520c5c3f8896480eb01a420d81c505be07240f980e3018a2b74045807509fe012416582c5069a0d64193846303d607c406c80b514760c8c04186fd0d9a1bd42c985750f260d5c0c38a6686af2fa44ba41878e12061c5f38908830f1c2414b87631662229446d897f156a08dc3cf8a31040e3d62089c34d038a1df44938add0645031616f81c903e607ac1c4406985be061c51f81f306ae0f240058069054e029c0718aa700fe226c06283df059903164a18463016a0364384832709fe0d3402488ff052e1d8c598893d05fa03ac073811318ba1e7411b87330b3a03143e341138902044a1efc1eb05be0e221e4ca1b06af0b7c0c88a87147a09ee1ab8954844f0b7c1e441fb82fe2c0454b84fe830f248c040800b034a036405a83a91c5224942e68731125217ec3828933030e1b8438480810016068c4678a5712622e5430d8ae908d61cca0c3c0b501b21cc42fd8705126624a42b383a91c5224940f885cd05be3a9447e82970ec6276c005818703462c44467832709fe295c0248931063222642c48441156a0bf43068405040e0804073850e81b324bc06c827b1b72248a06cc01f03f607bc27f80d9044d09ee49782df04f602bc24183c9948225e213dc92f04f636c4494428b926236a4499427b925e24941ff8723016a0b7c2b3828b001606445888f2306b209ea145c0b50ace0ffc497872305be0a9c053860f150609ee4998253888223f2113c72314ea1b7c5e1411389fe0a2c52081f305be257c1298227022609ea0f7c2df03de007c27f82cc85a736a44b242b393c224ba13dc03907be14f205ac0b5003e2c8a05acb2302f6010402182b31a82173444e827b016a073439682df13e2254415b82d306b2029c59581a30af60f2434783b70c22185429687030f2219dc53247918e5a1bfc37384310f251c0e20c896d0e0629243c8846317961572595c1cd05be27c4396807b05a52c8e4f8881c963f00ec2c08274954711e42068727154503ce51680f2963b05f40b6804696330d2c1af4b178822002a192c21906492c56087818296131b5c3d787b3176e2a941d5c25107552be60d985cd0cca16843958af8960f123c2ae453d87660fbc2af813f0a59111e1f7839c813f101c04f844680af015c1ff82c280af150402b853c960305fc1c44165818e05940644aff8f8a30aa4ecc48b0ea119de16c81cd13b10d2615882390cee0324063804f06910f861fa801f00ce1afc1f080388d4719e43514abd88e6131c3148abd17c92bf62f48af98ae6170a539c1cb14e52bbe2f781cd10a12ba637f84e90f252b8e3dd817505d92b5e28e8ad398ea115a1f5c58d07d61aa244ec89d014e38ea568c3ef07712b3633e8cfd0a42280218ec21906392b2e0bb8046959316641e986b4958f17cc63a8ebc958b187c76d4ab38a322332287c3911419090612182411992))) (q (q (ReplayFast.packedGroup 6 0xb744e5842f07be01a41ac8bb1091915f63b9868e851f0d641478a470f6a1bb409e8aa683d707ac1c442118afa084430c46f39a52153447546738ce624e2368c7750da10e8628e871d0e2e243c33283a10f5e1bac56b4673941e246217fc895119d086610c82fe838b08640e246699402233a32fc95f119d196e51588ce8cab0864447465384322372327c8a7119d0d9e10c836684b3086412c464984321ff2322cec7119d085e10c82168bc728a4467427784ee233a2d5cbdb119d162e40088ce8b07086451d42238446233a13cc279119d00e610c80388423084446745718c92233a2b6c2190cbd0a4e10c8292842b086410a45478cb6233a0d8c21903610c8e10c83228a83191446745338caa233a298c653119d0a0e14188ce850b0a14467431f84320c7a12bc01919a908fe6808257037614cc11f450b944a233a284c40d08fa1e9a27dc4810ab90cee2388a8c829f0ffc50a8f0f1bc6053c0a2833b1a8a00721c7c6d90dae1b7c16c8359071d127e23c8a34893b11e428e855c880f249c467423d880e112211dc48b0ac22ac42ae412b847608f442d4129825604a20d1c1a3119d07e613281f884c724843b58cd315d107e613181f888a72c744a9441f83e60e221f4c24f03a90f2e58b82a70de90f0e3168c1e830b010c0228184875f145c2ae438f9c2216ba1bac3f10ac508b6367841f0b1104662fa899480ab0a74194875d06f23dcc02a82fb023208b44cc434794ce0dd219bc64d15910a2614488ce8613147446642f984aa098435f82bb8c9e233a140c9650bee23120efca0d097a03ac083403382a6033408481070a82151c02580330786127464041ab98a632340c58a0c82c31bfc2798a628297175c33583e907ce05840a582810f421e6c0dd86c90d961d7c6bd85ab105e142440f414b8bae19ac1f483e70a0e142c3f3856d05f234dc2c14035806a3f3401a8b5b037a15cc0d985cd066e06ac0a5843b006a0e9c49985c5171a199434181df12220ac655087570e1a2e645d384b715b2118c2ae41df8eae1c3419a879c835706f40a5843b006a1cc42e681b316b624c41d385c50cf605020a5c0350bc21cc42e681bd03663f34496814b124a1cac42881411261052e01a81b3037a177c2f089bf12661c340a589d31249052e4928911006a06f40d985e10b9a15cc3958af90bbe26fc49987570e1a1f043ce879b11fa0d1c39b870d0612233c3ab8df9174e2adc24a853107961bca0a0c35510962eb446c40879bea24c201ac92f037a00d438d846303661c7c57e86650b02050404383af0356077c0dc80c90296076c15880931bca248c3ee884f0076323415d838f1502178a15dc03b09f500d60a08929075e06ac0ef81b9124611cc64680cd01921d4c0a581db02a6024c50687df1bca15a43eb83930b16004c31280348283076415781bd125e296c49481ab125e077c0a0846318ea27e40644141925e0aec1d78923037a021c01d81ab0e3e17340d987490db61b7437b85c7074220e449289310eae039c47e830b11320c2426a8141119d0ebe0de892f0b9a1c7c37d83af08f61d221d7c92f0df606ac0de871f0b9a1d242318925013619ca15dc949010f021c49941ab810e278c0d981bd0b9a24bc43d81678e3e0ba43a889ab0e9505063ab86370f0d03c64f386bf0abe146c56140e58e023b444508ae110a219ec39583a70b89021e072892e80e701cc04340e581ca0dc40de8a2f055e076457140e5837a173439281b3145e15cc2e1868b0b8e160415781d9125e1be45188911140e1c6c1748463190623542898453147e23f43ae81ab0f5221ec14a803b03be06f40da81b90cb2327c44c81670ce60ac404982fd01ca050402380490fbe28b407883af093e15c436a41ab837a1c940d985cd0ae6171c38d8513147e23f40ec82af11aa10ec22682950076320c23185c30d161e540ef81b50372238415a866900920c9c15d82fd05f601ac09087df0fc628b451087ed014619640ca80f103560ebc10c820c947f1ddc1a986689463244437c81bd0b9a1c940d985730b861a1c15781d912621dac47883b90e4a15cc3ba86f9140e171c38d88d5089e29aa517c92f125217740de85cd03660abc0ec85269073026c2348bb48a4f1c94496833710720e9c36d8526941f000444149d38eae0cd457c879c937f24a44df892c8cc737e4331875b158a371a4c3ceb71d5d0c5e49184c7126102c618c8317061a226446788fd08c61cc4058887b0566274c762892281630994335803b02a619640f280190376199c0588161130e28324f0c9310be624b42f485cd135306f418b8eb1119d25e607f89310dfa31ec0de828092570b9c3a88489124624ac4948da9135124ae1738751091229f449148238d7a3be4403c3f91f6a010c02f81d7950e075a3b2c07710e1199e2b686668b5f07c44bc87b28a131424403440b86f20dec199840a8adf0a7419f8ab4814b029455d87ed0ade06dc41185ae8e270b9c3b244b3896638ea073c7131a162ab477f81b301ce24aa3ddc5850f760b8c0ba49c586b2011409e89b194fe2a9a42fc77706a61ec2113c7b5044e1ec22d4c5a9119d20ce30385ed0db61b6442f4287850e233a33bc71d10363f7c41986d90cee1eba4d1c51909ba018c4c1cbb70f6525fe2798b8492f3148451e49758612233a3b3c04102d61d9a4b3c8cf067e) (ReplayFast.packedGroup 6 0x24c20d0c19b0d8217b417585c8833b02d405f8efd1261037e0cd8795106a1c7406f8af0823f066c38e82eb139502d60cd87951246122441a89290e3a066c49186fb0912206c6dc8b49016a2444473811f1169066e05a891103fa02d438e86fb033606741e783a703423f7c2f68853080a17042e289af104106860ce83cf03de21ea0cec87b0df636dc05a89110e621d9438e80bf0f2a067441a85f308c611ec09b815f18e60de417c832707ca151428087b30ce21dd445f419d833a24c405f871d016a2444398819b11fa1bec6db84050eca057c49488a50c4620b4195837883371bec05f80b512221c743bb81ad1b6e0d8428a82a317da1ecc43d819b044e33ec0d08a950da21034208852912d204f4209422782be1cc45938076833702fc05a891110f6057c38e81ad0df636dc3ca8731106a17cc23d8077164e0d8428a87770f6625ac34282bb0336183c0ea8e810d8d07be05a89110e6226343b281bd8292239a0d6c3cf0df602fc05a89110e3a1cc443d815f131a0bb43a68463018e27e4473419d90f602d448886f7035a1e5442b819d1cee186c38e8731131a2294202419d835a06744e48160833b067447e81ad0ed602fc38e867d0d1e3a1c1e741ad833a3a8447e419d816a24440fe81ad033a1bdc0d68db70e3a02fc09b81610dee1c74202879510ae06f20b0c7951cee05841dc41bd8c3622920d6c2f50dee1dac05a89110e3a1cc40d683cf074e06f47ef85ed109a210420285c503960daa0dec8e7065227a403b887a835b02d4098c1fd1221046e4458001128102fe3ca8227106a02fc49440ed8ed614c457440bf817e02d408d81d902620bb40f781ad06c223f44888795037a03b443d41bd816a244408d813103de06b405f81d905da0da45db83f5044e07f4600861b0e3a197c33481bd0f5a268c50583b8844f02d44888131044d07be08d81d9017e17b433b8c830b9106b60d68131016a24440f782279fc207f61df887a83df1e5441a8928835b1c745f68131023602d448881bd083a1ec43d985190a4206b20d0c1a10afd06b6342804707ea046c2e98567017e02d40ec813105da24443ca887b0772000449186fb1fc2139c75e85631c3e1aac47f83fd0822058407d80b91262104c0d641bd8ba6159c36c86eb0eea21ec1dc800112463f842738e1e8263122c33b8795106a02fc171811b016a244438e88e71252047e678871711fa19943bb8a770f61046e05f80b512221cc403b88b505d621ea05fc0bf0ea217e445a80b50e3a2bc448a80bf110a19dc3a885f907521d3436e8ad712220efc4948923124a24c42b383ff13ae014447e88e712d627443428936817f1c7448a80b512220efc245887a816b0dc43ca80bf023602d43ba87730db20dc41dc88e718f60fbc16e83591a7e35c40f78512817f02fc15780b50eea1dcc5ac88b50772047c43d81fd1252089c2f681bd074204c2113c0b516b222d43bb88fd055e047c43d86d90e3a1e5475e8c770792118c4928a61124507f61f780b50db21ba42f9864d0b3216e41ec85fa817f0abc05a877711fa1dd43b98b590ed61b64374871d116a0ee449883bb023e21ec05f8923080a0f3c0a4c1bd02630f84492411f816a1dac4988b590e3a0ba4360814915e2229411389290c6e0a1a05fc4c7007611cc6898ee50802186c5878c9f03b63bc4506838b0c463bd449440b5816a0e0c1cf80b50d5e0a445448ac30e3a1ecc09e8d2711ce0a3445a82551fbe2bc449488ad15e902d638e8e59017e02d445a887b05ce272c1ef811f0b5e0e3c63a832706a6239c492821f11f9047e05f88b505ce1c744e586fb122e24c472c8e510bf20e7c7ef870d062e075c02f805b0d7e0e2430d83531dca23f205fc1d9073e3f7c332871d05be02fc5788929023e04c438b88e6816b0e7c05a822682631c741ac82270261047e38e8af1073e3f7c72c811f03fa239a05fc39f1fbe0ea40ec867d0e3a396416e88e7037a13dc15a811f0be62c1404789b9017e0ee227bc39f1fbe0b7447381bd09ed0b7e1cf8fdf0e3a39643ca8aa105be239c0de85270df22bc456384f785d213dc4924527873e3f7c38e8e5915420b7c47386650e2e24a227bc3e110f50e7e38e885f148e1ec447e832706ba2a2456188e7073e0a741fa86bd0bf217b44f288b4873f1c743d8835d1586291c1cf88b505ce17e441185f0873f291c38e87b106ba2b0c47381d909ee0e7c08f44f78e3a291c3d8832713d5052619382e90d8213dc0a445138bf61eac2a78388873f1e5441a871d0b763f7c2be851313261eba0fec39f0ebd075e0eb81fc823f149c17486c1044e0c9c08f452790f624a41578693116a0e8c2dd8fdf0bda149c0d984f910b6144c68345f18bda20cc3a8457d9fbe17b477c44f785d21b042fc87e4844f0ba438e841f1602011472c86850db23cc4113441f85d2107a147c87b074622d209bc3b70af9046e61e891111ce0b743a9893306b2046c14781310d0a17c40f98a78823704dc2f6835905ba0ea41cf88fb154e26e4166875f138a1bb4127811a873f13dc342839e89ef0b7479c8a4708a21b643a6439f86b20b7427b88a30e9a1b7c1cf44f78dda0e7e49b82ce826f0d6416e839f189504c61ac82dd074e0a3c2dd868509ee1d7c09880b9180627146b881368ebf0d644d844f780120a9c27b47539222239c61e89330e1b)) (q (ReplayFast.packedGroup 6 0x5240d0801d05ba239a04cc0cb116a24a40648c750e42029404c81a1003a0b7405a893311ce0e8c2f6881b02b61b6c36e875701ce16a2064c0cb116a02d40528099003a068416e80e1124600ec492893307fe11a41b8892911ce3a5c14a809b019224c46dd8b0500323ae40dc816519bd038606580e11169013e027843881c302fc00e81a105ba038437d826702cd026605a873113c6047c00e82dd013202940c289290746239a0c2c0cb1169059e0de80a4823f047c05a815b18ea24cc1d3892501c2248c00e871f0bda0b7408f83ff12620c3447e84410aca171c0d98eff11cd056e40a8930823f02d44998a57013224a2070c6fb1fc2206a065c01d017e02d439885f905ce24440cb83ed187a0f2204cc01d0196244416e82e714b60074065891105ce026445a40cb817e02d4398819707da3f8441a40998be61be463b80a5003a0b740de404f873a0ecc1f78a0b1ace158a00ec0e112220264494866d124a1be42f98c7b016a24cc00e804f1c7a14f444c4099816a24cc00e804f01c2244471e889914ae0c52027c01d016a24cc3ab80bf10f60384488804f0e42284463a866d12460f7c3a8874d125222d42e685ed0dba0ea42b3845d011e047c44c84d517762c344ba80990c4618d447e8589189e08b41c984030802032c68b899b141a06dc104818e823f0384488804f18ea0f7c3a885ed0cda24a400e811f0c6e2292027c0b5126602fc43d80e112222494027830b11fa056c49486f90be61c4463d415b81c224440278179124a16040ad83ff124624547f084eb0ac6111c2c8415b82b6159c02780e112220c2c47e80b51876007449987571cb9056e027811f01c2244418588fd124a02d461d801d126602fc43d85ed0e3e1d441e4846312460ffc77384d1097e11042b4856b147220c4415839302b61f22027c925003a02fc43d8899009e1bec09bce3f1245013e44c8925017e21ec0278fe1124638fc00e409981c224444ba873a809f03844888607003a02d449983df0ea234fc45a85f311ce24a452b896713d1007604c893112a224940b388e71262230405f813701c2244400e83df051d007604c816711ce02fc43d809b1262230409b84631fc2248c1ff828f03b2031c5828dbb1e1e378c08e804f037e00720b3c137013224c446085670dee02d449980e112221c8c69f891518ea248c492830d07fe094a09bc099016a1cc41608607125217cc3a88fe1053224c204cc73101320b040b381371252181c05a8298826f03844888167124604dc39880990582181c38780bf1116259423986d30cda23dc4a7809b0a0e1e8a0b3c9310132059c3a885f31251059e04c8167030a07ae3258928830b1cc41608793010624a20b3c0990e620b0434984e308660f8c0b38af11251059e371873f0b3224a204cc09902ce24c449188b501c2244437d8607017e02d42fc828d16b210bc18c897f100e07ac0c288e282cf24c404c88c10dee038448881670e42245c45a4167883602fc24683df1a7e0a3c45740a5817e21ea04cc0bf10f604dc0708911013210ec50889311f3a230438789230992054c2e9847307462c941c98b6d1ab602940908604813304dc01d80990dee1bec4a7894108da141c0b38ec51151059e1ff80e112220c2c47e82970ec636ec36a85670ad6111204cc0e11222181c01d89311d2e3e74492846d0ba6159c32c801700320c346ad8ec51802162447e80990c720e5411f8904823f038418a891081c302d4398889e817f1cc405f8911032e04da05fc0bf0be61be405a82e90d3a181c14c8931017e17cc17486f90ea2122c3a5869d14aa30f205fc0bf0bf20bac08f82af016a1cc409b819712220f7c146869d1246122c6d480e1083e059c460893082cf07cc14681d703d6007c1fc83b50b363be2070c0bf07be122c14685f905d6047c1578167071203845398aaf1045059e05f83df09160a342fc82eb023e0abc12682511046059a050c0a10f2106b66998662817f07bc47e80bf034206b408f80b50d2624c4499833f1dfa16ca0f7c0bf034206b405a897503de248c49982d3044f295c49841ef83420ba44ba80bf0df61a7430385cd1252159c2c38637126102fe0d0811f017e2d2c21b8825187902fe0d089230dee3cc417488c1035a047c05a8295116a24cc4928cf311fa0c2c05f41ad816a1cc44f1848b023e0abc05a82e902fe1d442f681ad16020c9c21b81ef07ea2f4c2b0856306160c3425289a509fa166c1ee41ef85d2122c3a881ad16020c9c0bf811f0626390a08fc11f0916068417483df0ea206b45808227023e122c0d082e902fe0f7c3a881ad160207bc05a83f50ac2158c252852d04e2239a113c4ff11cd07be020813b1c8506b60bf8ac30d661d9c2b041a1816a067639889e2833734e46614137816a24ca08fc11f0e46239a08fc11f016a1cc409b8911032e23e46dc8942826f2d2c491411f816a24cc473849704e22444492828b01bf0c6405fcec5113102d60ce86f7023e22d40ce80df1252068405a819b017a01440ce86f703361c7405f850d11cd02fe0ce86f7023e22d40cd81a101be24a405a80bf0e3a1cc424182b3026e3b1460088990c36263c2728a628343066c40a8f030341067606f8929016a066c05e8731033a23f40d681ef0566249445a854311ce014427c41ef833606b42fc8b29124906b605a80bf16ea) (q (ReplayFast.packedGroup 6 0xfd42ac801d160e2ba407688130d5a1ed4552810d0639016e061876b02161ecc3da86e50d0a016c02381330aaa04bc5c384b5077104ce061818280b7030c0c1876b02161ecc3da86850e521b5c466801d0aaa2c74030805b14c61aac17881d7116a239c7a2892e8217030c3be86930216010c0b08a670abe05f447f8167122603b413181330639059e43d801d123e1dac4668167057e24620b0c76b0446042c061816102fa060e533855e82c3030c0c181611245060e08580430ed62334061801d0c36192c3288531077206a447f831d026624fc5ca867282670c0c409410b81861dac120892309d22ba4243855f0ca204cc0c1810b10260ee2120c76b1222088e000819383ee21ea0b3c34701871dac33e864301861ebc36b8a6302ce154c11141678cfa030c3da819302ce2a220c9c76b018607dc3b5864315d204c2061c76b0c8619f400e852104922b6c35d827d0326030c30c85750bfd064e18085490cfa190c12486bb0a421dac120804700ba2b9c13e8ac3140a00740c9872905de02c4290867d0c86092435d8ac30ed62ba456d85cd10f60be449141938a4219f432182490ed619a43d8819306cd0be600e82f9000229bc48f43018cfa190c12486bb0a421dac120827d158619a456d8a05003a335c53186db0dae18643d8873306ce0dac2ff88d684931484321876b0a960fd453180470db61b5c12442238ed6190c35d82410f5e1ed437186190602088c0c9821485f31dac5d5892485c3013411042d3883607f2162c6311b25074625b801d0f6d06be0f488c4824324b44628e571179044e0cb891e81470a64461406b95862c02013cab31265005604580090225004e05e846308e2119c0bf88b500d20b9414688e716020a54193885d011e06bc071834f002a23f43b18e5f05fa0744498806b02420c6405188990fd2009c3df8393002509c62c08933083606760b1891081bf07640d8402380460a62058ceb70a6d008e499802304e202c416286f7033a3cc406f8924858b1c7c37b8731032e122c3a682e912210a2e1d88804816324cc0588271135a3a5c16241a38346002a138c93313be02c211dc173113102c600e892d04e2008c11d84830de2122c14580b101be251a058c6f1091624cc01182e90836007439888370566175c3be850712f21cfc058428b804608ec145848a84e308ec494848b1266007449680230de20ba4241841b106e19ac45a80690bee09c418688fd0ec61bca138c48b125624c211dc9330e62065c488823b0046106c00e82e904e108ee11d82d312510b7e00f898685a71be401189330e62065c48887131a7e22d447387570b3e342c160ce6111310ad671e823084e320dc494423b8e620b04498819d05d2291469f88e712521c4c4f088b48047248c11d8023126609c40ce893105d212243988197003a29146dc82b50b9a0b4c4f088e685a725844d488ee84e3248c49982710e62065c15ac71f16962442138c9230476008c49980bd04e20ad400e8db911e50ad64998731032e008c05e823b124609c415a8db911c90ad64918489004601044aa8d3f11ed032606488fc84e32cbc3988197003a247449d882512e508ee49189330e62065c488801d125a08ec74b88b505d212247de871f0e260cba11dc0231261010637b86fb1281008e547819d126609c414c8757003a0ba40bf89231b722d2c50880230e3e020475782b50475008e1748a111b7205fc00e80810046038c05d80410ece08ea011c0230082017c2b1856109ba14b2162c731129109c61388922856b140464942af9c7a226214cc01d12590a3e12c878884e324cc133cba704b3133c4cb42538e921654162423f913205565e08f5d02aa0ccc23f4231862a22620aec629031503360ae8e0b019908b626f83ae844f0ccc2424209861622620f7c2e10bee394a0f0c2d90965034661e86f701a1076e2758898837f00743b041b785ba24520d5cc3d09163ef20d0c97517bd062e26a8b0c805f0994017418582f22262095c12b0d4208bc118885a82cf060454b4165833e0d9a0adc4790165052655b87570f3a1d0c24a8602823f1c1c3ab86650d061e7419381f081cf0fbc33440e18e3a297a065c251163903263b18d28817f0edc20c859c816b0a3416c8746814b158c2af8517091d026633d8a18811b1a0c0e588b881130fbc0444021851a17d416c802103e100760d080b51266032c18a8693016a02fc00e809905ba023406580a501c21bec13380c90076039c3ab8a571106251c5d3809b0a0e132c25d850f04b22b7a073ca850195038607e88f911de39f418c8226814b007416e80cb011a026405a85f3014a0c6407088f911d623dc1c1830b0eae23f46948bd71339038605a8933011a029449280cb0a7a0262065c899003a0b74473808d0df602fc00e82dd04ce026405f81e110f5023604680e1017e21bc065809912460c346fa88a881c30c2c065c8fd016a02fc00e809905ba0324491808d0196038401d80e710de22ac239833f10ba024c04b8b0f1dfe076c6468e4b184213140c540e786320c540738efd1115039e612803b08e6327c0ed87cb01ce25ec618856f040e06aa073cc8d098e187c55f40e191260c2c18c88fd1dfa23da065c29517721a7a046c0bf0119032600e82e711690296390847b11a502660c2801d03420b7406580990be6296c37c8c77014a) (ReplayFast.packedGroup 6 0x58c47e8c89122101be23b8799017a2aa4231801309d21bfc1648167010610340bb800b00de268428b81a99c5e2ba20bbc0bd09b5059e04187990dfe02f4554840d08ee3a3444d87ef11ce2a640f18933064e1072009c0bd15521e64206847708c60ecc0b381771262004c58c417782ee118c3cc80bd1552103423b816712520c3c505892c82ef11dc05e8aa908c61e64206816712520ecc0bb8477017a2aa428e89330a3e14042318799081a059c494830f14ae24b42c583ef14ae14cc3ab87070f36199479e86b882cf1c040b341a39252145c0ad8a570345067643681938f2a189c56088b509c22bbc1a541798dc21e642068463017a05e41d48d8882f31b843cc840d08c602f40b18d8882cf139c57241638db21e64206847708c6058c1d984e708720e641e9892902ce05de4988013163d059e23b879909ce118c2b18929023624cc3838f3d0eaa279c5ab892c82c7046c49987070db21e6423b846302c60b24105808311fa24c40b3889902f23a342ae851707720d7c30a85cd0aae205c47341678752059c1dc847708c6145c3958799081a116c07e80bd1fad059e07e811b12661d5c1d48799017a15e40b38ab70c3601cc380892916ae295c496867b0c9e290c45a407380e625120b3c0bd0f320ea45d384d70986180407e8757081a1c1c231877911fa26747eb89a106be14043cd869515bd058e23b879909d212dc08d8fb7126504ee19f88b080f304ec1638079016d04d61888928823711dc23185970a3a1e6455183a902362024031855d15122a8434587b482371dcc3438baa821f046c49040ed85ce2ef2075c77d0b02247c08589711e36267447e80eb12fa09a45e78d1d0c7a0ccc198837b0eb61d641e282e1141903ae48f810b12e2033e67d823e81870bec17e820d01d60a2a05ac3f502ee158a02dc51709f5016623a8934802b007400984df06aa016474b805b0632005202dc01d0026137c1aa80c3016a007402d892e816b1bfc00e801309be0d541d984790591016e43d80cf08c6007400984df06aa016402d89330e0e0c3439c84e102ce02d447e88e70e222492067c01d0026137c1aa82ca8187121c165406182c6248a02cc05b1266016423180c280b3007400984df06aa0b2c02d8933003a004c26f8355033a248a027c78d1221004e02d8933003a004c08987071c5a0164274850507de013c067806101da3cd42ad8135162903b6067804f002638b402c8ae90ee2021458e831d04f1033e02d80131c5a0164274850507de158c23189330187007456c8112809f016c49980131c5a01642748505170e0fbc027801d02261c1c35f86bb0b9a16d434180c3019e2aa439c40c3890e114a02cc05b126600740098059018606a202cc04f003a0d5437e864b0ae6179c27684e91329013e02d8933003a004c089804f06aa13a4533891100b2380c07688b6818724cc13880c2809f016c499801d0026044c1d481930772299c3288b8703d606a437f8ae90dd6033c64c804e819f11e44ff8953021e033c7eb41eb8026016c499841b03d6030a0c9c05b126600741da86430a0a064c0d441eb80b609c20d4c113153e244a0c9c05b1266190c1da85050339030e48c81631271004e00e892f0026030c40580130186059c46c80c30026064c7e688bc8327030c00981838bbe22d20b3c01d09d20d547e688b48187004c00e80c309d20d54270828d002617344c089c902cd030e06189811392030c4c0828d002617340b3cad10d7d030e14680130b9a1a4c2e883e30d7e24a41f780ed0771004e061810b002621ec02d89330e0e190c3b68ae902671e6439c40138186004c4c08e970c861db41da8ae9119206c2009c0c30632042c74b830d0c861db4574805b126604cc24083a902ce248c473870711fa0cfc4f48739116a004c076892882cf1cbc4ad41338186042c02d89330e0e04cc0b0c9ef0e7104ce321876d15d2248a097cb3b11d104663218985048e2192076c643076a15d437e81188187042c0618e2d00b624cc383801d077213b41f783551d2e0c34076887b04ae1ce4231846f12a6156c4948aa1070e140447e86bb0ec6199434187a50ace0d0c3f340a985f60bf410080a881db13b40bf8b4712a5030e1dc84ed1c5a0fbc45a801d06aa016c499828d0d7e1aec2f7859b01860b9458040c38e0e21ec39c84630f322aa449486ff081a22ca02dc0c301da19443c5805a821b11bc39e405b82c2016c2fd8a09021903b606181330186299c02d80ed025e1dac00e8cd70bf6148456180470d761afc7ef87ad15da17fa0b0c0c314cd04ce533805b07ea2a243b58132825f016c3b580c3025e0fd45448a670267298c08686d70a422732097c05b0ed62ba406180ed1542299c00e85fb0ac6147424740ed84fe2fca02dc76b00b603b4574812f09da0fbc5c3895302662c7409841338d0a090c35d412f81860ee4076805b0ed6146426f855d00c62c2453140ed81da042e00e892e81db03b432880c30f16016c3b589fd0f32064a076c0ed03d6174406240ed8ed6233428c8e2c80b7016c28c8e2d08c61dac07689090b9a007452440ed80b615243b58cd71252007402d851d0e2a118c3f8892e80b71dac02d83f5021607dc076410d8ed61ecc3da86d70d5a298a085c729130503b63b588cd00b60ea42a983ef01860ee42df805b07de030c1dc876b0aa6))))) (q (q (q (ReplayFast.packedGroup 6 0x169447b411d80ee036c4998c3d01b2122c3a485cd0eee05cc7c0826f00ee036c4998c3d16be20341bd8327023a1ec433286a10d4e18bc4738bc10f7905ce1b881730649033e03b80db187a24cc37c818d09161d242e6871b01c20bac06c8175003a1604140892d115e081406741738c6209a403b80db187a122c3a485cd02e607442b183e50d510816318826900ee0dec0aa822712f9033e0c6807701b624cc37c80e105d60364457801d125a30f424587490b0205d414080cf032507fe0aa88ae83271be403b80db1266063424580d901c20bac38d88b5032623f20efcb0311f9063603b887a82eb01dc43d807701b630f42c288b500ee036c499827302ea03440ef829882eb00745c1807701b624cc61e827302ea0b8c00e811b0b0a18fc12f81e50366276c6198327190d05d603b80db126605d4139801d031a18fc0ef800311e5063644c8f4f053105d603b80db12661dac61e818d00662ccc6dc858502ea23f40ff819399e2239a0c6c07701b630f437c819300ee036c499818d1fce25641dc418d80ee036c4998c3d031a0074496826909ea2ffa0ffc5851169077e2d288e6832739dc129848910f506363b586f915d23f8412981a882bf0a6449741079c563544083407782be007403b892c82bf082c03b89710416042a03bc20b125e082c0cb893300ee09bc00089230fea0dc405e820b032e24cc03b81d9187a000449186fb0e9a0bb43a485cd04de27cc1bd88990286057c2758e8d093a15740f28b5f054a14840d9832705ad062628c89328207004c56c403390f600cc0098b6b006700cc0cb8e7710f6065c4998077020632f431f8f78820714c430d8197126601dc20d892d105a09bc08185dd19760faa019c0330772151c27986ff0f2500ce599863f031200cc47e4147911200744434033913221ec2b88ae9032e24cc03b81590c0227cc137826d04b6330c7a08147064e00cc236890b17da24b2019c033099a077a0c4c57100762ba4712887a8213041443d41079dba37340c94057820e042401480e8805b03f419140118e020ed41fd40058bce15d433d85c2800700141948002800b00744074003803a24b41348923046e0dec19883331ee206b43e5824111fa065c499871d10ce000c19883331ee209a46ae837b0f961f7c1208a21152600140168011085a10ac29d8401047e2fda002c7df14422a4c10d8d87075a083a001c33106661f1c3f58819052a09a46ae832712661ddc01d80010006001410d81ff031208140c68307160a16c43a0843b08ca1b5409c8425045e32e43dc80570cca393c1cb421b843a086c3198d868483314c29c823f8c421a94305821c846f2974491422f89361da43f187c5098a1d3a111c3290571053615c822f029905263ab81970e0e0cd43c281490eae065c38383350f3a0a5442d879f0b421fe210bc015101d08361de83c10b19082e0098b6a83f7147449941f78dda2d8a0f5c31908e222642648b9e83bb3b14159418f8ad6080c14f8ced031e077410e41e38f8e28343e18207054232120e0c7d70061068e46d86b4833b274410b886883272dbc6e341798d0609342e2417789fe0dfc1fa86be81e703cc1a240b3946e10d405940f18e022284341867b15422b8426e80f107ea011c28d84350ab9059e123861882c7065456a415b82163c1208dc1d912c624b205ac207015102665ad8079802a24c2039c2db015e22ec50d4035958201cc01a88b5002621ec52b8929158217343ab8ba7156e01e430d8631125a1f3414684b7002621ec172877d08c6248c18b859f08ce28645808899124a157405a825100df147c0234035852a295c49485cd0eae1df401d801310f607645ad85d90bc200d45d384b71dfe2c1415c8ab71bf223f4093861b0c7601bc491831708ce0702037c5730076118c38080811142084c105800b07320ee41548493128a01bc56f40739582004c43d8407124601cc32d8fcc80f305fc0b882ae80e72b0415a8295007616a419f8aad1dfe049411b854d0a5e10fc2d0869680df10fc492401388ee1e64039801309ba0ee425b806f126202f45548079125202640b38932813301bc4988fab00e501e605e8bc70e021034393851d1546127c3b9886b075201e4382407380de24c408d8933017a056c473801315521e6423b84631532244404c88fd0d9a0ee4039807b14da17342ea880b125a190450c86650cfe0ac2039c0130f3211dc0ad80bd1552118c473811b12662a64488809911fa1b341dc830b00e50266206813a80e715e43cc806f126202f40ad88e7023624cc54c8911155205e4039870114da2adc49485cd0bbe0d2c30d80991169046e05e815b11ce004c5548799081a11dc08d87270a3a2a8c24f8911075227d412583b90ee61c1419381e282b701bc4988013017a2aa43cc840d08ee056c0b189331546264c1d4896d06121c04496830f1251058e03789310f2a056c0b189290c4e069445a416380de24c43ca815b054a02f4554872f00261e64206847708c6160416486d90c4e067445a81a30771056e0ad816282cf01bc49880bd155211dc502830f1259056e05e8799155211dc0b3815b0015059e05e87990e022aa4397806f1262004c23b851d0a2e24cc0c983b882c702f4554872f00261e64206847708c60b2421c8e8d13e2002c7eb889902b607ec28e8517075224cc1dc86c50b3a) (ReplayFast.packedGroup 6 0x8e446288c316260ac437b8c3d091603442b18793187e0f5c2b68611074a0a0211cc911125208e40af42cf82de0b3c46588c4859f05bc0858911125208e416742d18466089c168435b919624c211cc5dd017a08e216bc92f01a224c211cc26f03d207945af837b047212e2167c8cb12e505be45a832f02dd074e10d81d2854f1a64140426381ee22d20b7c10b02dd09467a8892c83ef0944131804683930c9c16b416f925a24a47a988b48173091c16c8069044605bc55081c914820b3c0fb82a700ce07ec05c42c7987a0b1a035c2db00d600b40558a8282d30b740fd81690db2019a1acc01d05d23cc44ec86d90dba34ec12985b5057d0bb605782ec86ab05c413a830b0caa09140238065022a158a1a9c22313a90d3e14685ef06110d1e61e82e7122905260cb814914d90d064cb8236866b2a6c03f432f81ee0d7a134c2691ab90cae0c483b886530924140432589be05fc02d432384920a2a164c24905910c863b78db4863b06240334319847a157a184c23f0d7a3be41fa8308862f2c7454b8046862b192416742b789020ada185c24704460a020d3c575034e0f2c2f143098466037401282ca860b120413d8674860707ec1454301942624320b3c23304f2089c0b385ca85fb170412983a685ef0a441c4429385960a041c4824b05250b2e11f828084eb091c1c4415b926224a413a80d3125a0bf4030877100ee21ec37f819705ee0b2c3c984f309c60ee449289a7081a1cac0ad830509dd0b2e71682cb08fa249217ec27512ba018403b82f9932e21ea13ac1970e0e005413a42f7971a065a10bccc3042d026604c873482ef05dc1c442b783f61582054c33f056e0e440544035806a239a170cb01005a00e41a783f50d010a7e4928a6f1245094e0fd82250539075e00a81d7126108ae0fd82250879075e30d822a83a7088c170419f9dca16a20bdc79910f504661198280803f094414f81d7003e037612f8253008d022e01280270771019e1118247051500961178227077100260d1823f04662c4c140825f1586094c0238025048e092414e80151d2e0df41c082f70b9a17bc004852900ce1bfc20683b902b6067c3734067804a005400e83b90c86046435d844f08aa017c071892f0076287439c40258ca20fcc35d400985ee17bc2e681a304662c4c11f828107023e7474b825f1586094c0238141053a091c00a801d07661294256824d074e022c004803903a6172c36d87930d62019c012808117962922045c3b31626005400e808b17a239dc24886b101ba00e40bd42f7834608cc589823f05020df474b825f1586094c0238141048e0a7435b8ef90d7a190c3c7805f077212b412683a70b8a08542c181d2842b15ec5f041a3803a24bc01d8141034603dc39a41a3842a005445a8ee310f60c3403488fd11ce1d8c5c6833f0a1224920a0c0150106050432585e7035619ec0d14215802a1a4c0af81eb1245067e0cf821485e3247400a892085df08fc4c442ed881a11e40fd89a085c308d414042a185c604e209ec45d027a0a8216bc66505010b462bc8279053a172c0fd83a68593140414542c798ea07ec0b486dd0ea237dc22b42c585a2114414542bf987a07ec5694169987a280a031c55d00c605a402342b98a8219a207ec0fd06490ace07e831c811703f4045403981fa00e207dc0fd01f503e607e80f882d305a444c42b189e2226208ac115113105c60b88898855f13d444c40f581ea2262154c79506dd0a863ca852a853f1e54348429d8f5e24ca145c7b312650a063d8893284fb1ed4499427b8a4224ca13cc687126509ce292893284e30d8c499426386ca24ca12fc35d1265094e1ad8932849b148c499424b8d1624ca124c3531265091e1ac893284871a1449942418cfa24ca11fcfdf126508f63d68932846b0d8449942338e4a24ca117c7751265089e3b98932844b1c9c49942238e5224ca10dc7771265053e234814e82971c3c0a540b3854e02ca102c00108510146000805083ff1c04221402180d2008204ac095047907e611981f883df0a7411141a9810606a2050c719014107462ee83c2828300740a041ad8e3e27ea0d5c6fd11e10676383822483331dec30441938e4607ba067c6ff12fd027e38c809e8047033c01140e181c2008a0bac71f0f7505ce16d827a81b30364011415b8c86261209cc3410045047637d82f681ef3f340ad40db999a008a06ac98b0f25033e17580e0817f0ba40d54085922a3f8452c404d978201dc134897d04420dec199804d035a1fda03ec07701b630f40ba818d019e021444c807d0bee0bac61a8dd108c6248c2648bc5126101f603e808511320a6405f80cf010a22640ac829902ea2c6c46240bf83fe033c14c8085155501f60ba8371010a01dc06d8933187a063419082e312de1be43bb82a306c2274444089dd001615dc381819915e601f41834085831a01dc06d8c3d1266047404282e3110202fc06a8c34817f01dc06d8933187a0634067811d010a33ec17189dd10ce08d41b085430df205cc24480f70ae602fc54a807d033903de3bb888d060e03dc09c874507d21ee20b9c07701b630f40c680850df21432042c18d010a047414c8175019e33ec001c923058a000c47b411d82ea24c447e811d019e3bf4491411d810a0632067c01d125a033c03b80db1266064c0c6848b0e361be406c8175023a)) (q (ReplayFast.packedGroup 6 0x3b61be800080e308bc26e840f00e203e425a40b9851626b4119402380020034076892f003a0b9c01182470172019c602827d0712089c480402385ce0b1c1a38c3d003a05bc13e828b0db2089c15e80230e9a240423183890286061443d89251c7e2854474416f82de0b9c1638187124905be17380dd03020b1c0c1887a81db0034000827b147a03b416c80b904e903b64948001001a05bc497827b05320d1c17380ed030a153c3a88d4102e623f44d6897482e718a477284d5124505be000816f02e6061e12488fd064e087c473417383f624920b7c27b001a00040b98001001a07ec13d816f01ba21ec0c0818703170b9416f416f848e02e40b74183830e0b7a0b9c16f02fe21ea0b7ca3d01da0e24172888882bb17342e8830882a304344a54121857214cc1dc40fb85120ae41dc40d180261ce205ac4630aba07ec55440ab815605cc0ea82a51d9d02c640e827b0dda019a056c62d16160bec01780b4814f265c4a0408b8466089c13c8280801b22d4197800c80bb08fc0e9802c80a705fc16d82470712088c035802d0caa086c1518a8300a60c7405380fa80a308cc06e8292801b24bc4988051001a30f402e801d07920484448405d925230f41e485cd123630f400081b711ce24a4000808b00ba0a62045c00101b621ea028c00d00a225dc49f88c3125202c40af40519262003404589290c6e0144056408b801a022c49840b18bba0572045c01d0002014445b88630115027e10d8322811713540cf405d807617743148b0d0c3a315c4ba84c311fa20bc5878c9f0fbe097400c8b7280a3007449689290bba18a40c58922801b0144494800d118625dc07b891a804f18dc2ee8265161a2dcc00c801704420f3401887d910320e542c6400f8412003a006c001001a30f41e48051003a1974494802701a224b2013c931030a076c7f0855d031207ec13d8c3d079217342b186fb036e18dc2c68c01071610e41d386ef0dd6059c1dc83f101ba011c1258280801b24bc00680511262007402e400d804e0144494809f0162054404585dd0019022e00e800110e2022c4574151803a000443e808b11d102c600e800110f6022c47b409f803a00040a388f301170b6c24580d90db20d52006c2650c6e2dcc58584a10442012c0068956804f24bc4988027003a014402ec92904c624b44918637161a315c648858d097e0e4c45a882704ae1f5430b402780a224c44948001030a098c43d848b06b2082447e89230c6e00ec586858d096e12fc26883930842108c29f855d124a009c16a405580ba02c2028c231000324a402a816f122201dc000887a804f140404f400180aa00040288929004e0c4449688e705da039a013c9110002106c0138931125218dc0a88e2b0f121e0c31e875b078a136460e840a804f0154000848700a224a47b4892d004e07ec115835d14160ea40454027925a0a0c1d389a701aa060c1eb8025004e08cc11f85ef11da3be41dc4055859e0004028892f0df6008a000c92900aa0054496831100a201544888001124505f60fb892c80030004075c87b125e1bdc01140559222248c1698055124603ac49889290c6e00ec31e873708462f3a075c92300aa05f4028843b00fe0944075892881cf0e9c03a80e682fb05f402881c900fe1c2c0df41c9979a06fe50f892482fb014449481bf125205f414c80ea830708fc2f786bc82fb24a402880eb039a26b46a04055922201540fe40a1807605ec39b40559252014448881c9087601fc12880eb00aa12040fd8183125a02840be8243047e011c1d48304830710ec03f8f6911ed01560e4843b00fe0944075843b00fe12040fd81d9062224b40be818311ce015447e417d82fa2a5a128c023039a1b746fb82be839307f449181c9066a06fe16b892f037e30120e4c1c903ee24b412885d101aa1504299808a84a32f3439a41f7979a28ca0e4c0eb003a0a640e685cd039224c426a8a7a81d703ac4bb41cd85d627620e4c25106b503ae07588f4830707ec112821b04a607dc14541618bb6246a073c1cd05dd035611f864e81a326b444840ad924602b426a88c303062c32028c051116902b600e8863133d01464888051031902662fe82b080a3014406a809880a3057c48889290bba014406a80ad01a1032e37f86fb12ed02b613780ad01ce088c1a980cb12ed039e13788f511ee30f4065cb1315d2186c5af81c90d4102b613785a506ee0cc4199861d0fe61f2c41d88610cf22152028c91112460004028887a81430d7424081fb044a094c375822f08b619141dc80ad01cd014649180a101aa0264488892901ee057c16b826f1b4e06cc24082251262014406589ad09da137c16883b881ab24a42fe8307125102864918929062a028401d85df02c2248a050c1871222034449480f7124a035416b80a0822f1f4c00d40a184c207a40f2800102be239c3168295014206e42c68c51136e1f1a06ac911125203dc16b8051926224bc0af88e716261bdc61e826f00a207940d982d101aa137c0c48b33053a0a2c1d5855c81ab045c06a43158bfa0c1e7a9815e80a7088c10d81d3046a0c54183403d8f9e216400d803d00a61a8a1aec2270482094a065cb1303f6094c2ae80cb0515034606882cf831a2442158c0771ea6051a0b7c015163d03460b780791632034204cc03b013108e603c892c81a305bc11d82cf0216) (q (ReplayFast.packedGroup 6 0x244449182d305d624a402f82a3046a237c2e7891b1261017e3168d9311ed014649489110c5a01344984037800624a401b8051125a14c406a89a702bd01464888037000600044948051062201dc43d892f0dee30f4175805f0e9a0774491405f85d604e202cc0f509690156175805480a3232c01bc91100ee24c44888003000224a401b805900be057c43d892d0506265c024803b099e24b42e8823f0b9a0a54088861b0c4618d435c83e50e6e11ac6a88dcd105e371c4218051093101265c6804880bf0d7c0af4059846e057a028c373029900de494830f006d012603f88e6806f21ec49480370b9e000c0008a7d124621d449740379ea224a2001c003116900ce11982ca800706c400180491246244458989290066232c2fe800312461bfc58980011e9e00dc190879309e601441dc82410422286a028c6ff162600dc3c984f306422ccc47e803b12e20ee461e82a111e633c40f7857904f206cc02886f50422204201bc5310ae200dc4b889bd081e12245e8404988362444000823700923d3c0af40499196000e001800d80ee2442001c8b51222000c006804880a31bbc2068896809324a401d8e130002222c4bb801d12e63d3c4cb400d9222000c4948099125200044cb80f715f618d43118dcd1afe330c6ae825b02462832001c9230002000c0068237125d003600088c5098e007443187888007000411b80031222248c0008929007600340878977003a0b8c4b985dd04de012447e81e516be3dc4657832d03660c9c3ef82cd142e023c080850319d101264bb801d12e60b8c1118229054629c2006c4c7179e131c52888fd1f020564527837b071a0e4c12d826d0335000e4948001122208dc028800112460074006801d00022444494800312e6012447940038002248c488800316bd01464bb88c311ea01266bf81068007012400e800d04de000c6ae8f80809323f477e8300801b23144318d92800300040068059009201444948015125a017c0098b4280bf3a5c00a892d135a08cc49780559a82394a028c0010092003443d805912520054496817f1d2e2c4c0288389147a09ec05c4051800224a40068049002a03ac1a580dd01d621ec0bf8e97002a24b45898051064a07ec240825307aa03b41dc405182fe01a40c584631bfe239a024c00d002a01541a5803b0092034443d4049800205fc494800d0002016402882751626019c13d830b048a011c032801500aa0d2c024873d08c6158c533808501150156000800d16260144033827b0616088c024802300b204846d981b3049e07c412a8055118603dc0f24055802a16dc7294051800200345898049004624a474b801500be0d2c028805515d213a410c810d016a252c55089ad0177092c08c40b59626008c00a814f02a101560288001001a017c00a873116260124011830d1f3a23f40998e9680a300040068b130092008c02c801510f605fc1c48051090e2ba427480550b7a158a028c00100b20124006887b02fe0e2402f801512522c4c74b811500a202164aa892c80bf003402c80151626017c574861b010a02d41198fbd125d02d6494856710e6161a042cfe1125d017e000800d028621ec4948b130092008c1868f9d11fa3a5c00a80fb187a02141454049801a000402c8015064e091c12f80dd070201241a5803b01a221ec05a81fb0902158402f80e30626239a05ac87b053e121c27480810ac602ec02f80e28093000406e8049048e0c9c006830d1f3a3a5c00a80b50002091c1938059001a254405f866110f504560328001030221ec15b800d10f600541a5800103020164097805508c637fa05ac92911fa230c4b880f70d3e02b202cc00d002a2c4c0008929016a24b4173811506fa0e1402c8ae909d20864497814f935a2d0c045846307720f5c2b1405980020034589837d00460c3405a81d91f3a23f4172887b05b20b9c00a8059129a23d40a7893e81db26b413c40b5801a00545898001016a091c16e82db0616008c43d81151f3a0c341c288fd01da04cc57486110ada0f5c2b1846304c62922099c92901f601661a5803b00b21ce207dc8c312e2253449f82650c5a11a4048cca7012103b600684e90002003412380ed0116299a076c001001a2c4c1238023002a21cc38a8133125d02d60068b1301da03ec05a815d051502d607d80b502bb30f417940b5822a03b407d887b05e602164738001001a24a45898281031209ec2808023002a02d4045824b0772011c27683f1010a2494424892281f700340768115162624a407d815d051503ee07d823282bb24a4006800101da2c4c140818904f6050c01d8015069605fc08a80fb0116092c533804707720fc44d98562828700040068121817e24ba08ac00d1d2e000207dc015016b26b4496400d801a24c2011c2250605003607d8023001a00044948115125a0a340a180b503e20e24022824304fa15440e2828d0d7609f40c48120816b008c0068115125a00041c28001051a24a41a7870902ba1ce4172834f06e202d40fa83a91552004c115887c82870d3c4e38974822b04d401140fb81f6000406e8181001a097c51e8023125204541a7815d07ea1c244d98560822b2c6401140638902045403140fb800209240a1802d047a06240fd80230002091c494817d04be03741fa80fa828700040068231004624a40a1892d138e0d3a0a1c1610461) (ReplayFast.packedGroup 6 0x6c19f8aad1dfe15bc5878093036a001c061862b0722315c106802b07a101fe197806480db006c4ba406580ca000449480d3003601b4488807b9d2e24c2036c06500023694494406580ca22d2035c10310f50196032801b0a15019614c892f00bf21ec02bc1030001012e2538049827a115a01bc0370092248a01bc037126101262638ba7000100de00d8001005f018417f4029803608c2013c6550711006e01b8135006e0004604801b0002065c488892f005e009c37d8fe11a7e239a013c929003600040cb8911125e00bc01b802704ca18b4498892311ce1bdc01480d910f634fc231830d012223f201fc2e901c1006e0138931003600a2017c92f0002065c488803f0df600dc0138929135a00ec01785dd0c5a24c447382dd1a7e28442318b0b124a0c342838d29153a23f40e8826b1dde0d0c1f3866f13862e4a01fc931124600040cb89111cda00040cb8911006e009c13289290bba18b40328f9c805f00bc0138929000200dc2ee892f032e2444316893100360abc2c6830d071623f408e8d15124900be0138037125200044d685dd125e065c488893112461bdc02f887b1e622f2c02b8924804f009c4978001032e244449888b50dee012c15e40298002065c7ce8910803724a401b862d04ca0884014821d18a200bc2ee8001052a0794585858d037206d45b98c910092083c401880514421f443e1803f07620d1400d809d01de0514094812c80cb00ec14b8ca5024a32845ae405f88e624a400080370c5a32342c380cd0256285c3648e5480af0ffc0008507006e09940f281b906da0b0a025c929135a00da024c001015224a201bc0270472012401b804a80ab3b8c445404b80ae057c02a804a80af2c640af405580021c1c39a80011252174402b4049804e037c4968079009201540af4057834624c202ac0011dc621ea024c92d00f2057c03d892d0002012c02481a30fc20cec053404b8002056c488404980d2325a022c72d00d60d3401640379c7a0002013c92914ae0002007c225045e0934145400380a20154022830b009609f2000c027006e0004001800f0083133c0d0403d841221da01bc931001e3a5c0014027801e08c4001400f801e009c0008037125100c6119823f006200b201bc065126100c610d8328801f00c40078109000100ce376881c806302140074027801e012400180091631003e000800f004e00f401880370c2624c2018cb13004e003c4948049046600040af862d04ca17740178c5104420874014803311fa0a5c101820704020a6c7c686cf006202b40748e1d0386049c3fd806d0f7d00f60078027007a25dc00084cf125218dc07b8b0c807b009c00789290092000c000800912e218b42ee803d1112054c017868919da3e342c68c910d9e00cc63088fd107e12f402b403d817a003c4948049000600244b882650c5a2c4c013823300023144110821d005200cc47e8203040200c414d8b730386045c3ff4033861a000a018c62d1f1a1b3c14d81b90bba32441328ce1052a0884014802f18a22c2c05680e9064e0cf414581e30a0212f4251402780060b040018929000201240078033007a009c01b845f0bba099431681d90076222c0c78221043a0f1c0d7829b0d12095c10085ad0062327c63c4037925203dc01b4027846625dc4448e5f11fa086c12482cb12e22af4013403d8066003c49480490006010406d820911fa057c316899d017a00f44a0404b8dda08bc59085288083000c160803312ee24a40008ef303d900f62ee82650c5a16341c68393044207a4648804b038200f2007c92900be003c05188c50c5a01fa007c00f00be24a402482330006000404780ab125e0a6415e8d410ea218b436c86fb08c60264020887d099e3b940a989b5059223f204cc463013102ae0248003125224bc14c8d4101b61d443168463124602664838930811f000c173892e80cb133c5e7400f80be24a4001806501462314316800e80ff24a41318afa80cb017c4948049000600040328299057a082447e807f1606010203fcef31261019602f892900ca000a02fc92f0006012437b82bd1169012602f89290092000438485d1067221ea01bc01d006d01964bb8637001d0126494805f0092271c4984049925226b403f81d9000601244968b1300c901fe494805f000224b458987090ba20ea445a807f1bfe0a545ca846308e211ac30d8923124a0c84067822513fe0ee40478241054d01de13f838880cb0154185405f80be24a202ac24300a1012647380491251014616d8247044607cc17b80ab008d012638b89e9180218942878af7024e07e201bc91b12e500ce7ce8003922200dc000892900aa0c4400180650319000e0c68003125a000402a892900a200dc0248b1314da17440198327042d01560288037000201dc02a8269028d015601b89290006014407e805f04660154497405f935a057a028c91100be000404c892900a22c7c11b82af0dfe2c4c3c986510c860ee403b89a7046608fc5c6829d049a21fa04cc05f010b0d04000405f922201dc43d810b006e000c496892900a224bc61e89ad00a9014602f818d00a2000401b8065125101fe47380e7087601fa032c237126209645e7405f80a2000402f810510f1017e0288921151620a4000405182be2444001892900ee24bc028887b189a21d2028c037063e000c0008051125e)))) (q (q (ReplayFast.packedGroup 6 0xb940c280cb051a0e2403183a702f20aa409f8f350ab9018e395808d055204fc0314071800a05ec56c4011802224ba02bc4b105810156526893c807308fc05c807b050e1ada01bc233049602ca018c005124500460028236801f29744a040079c7a0152002c0a7000a036c03e4005925e001c4f88007000a1cb4007843101c5003e0028007001e015c04180a30f25003e396808300ae103c4b689ed01c5001e00280a7017e001c119800f090e03ec077818901ce05b4038823a800f00140078015000e00dc08281030e69003e46380050022029c00380d90566265a003c005014e01cc003848702fe03bc07d4007800a00240398233001e00c40418057017e04141d38039011e024c1dc840f09c618341ed85c7042a001a01cc0050106015c05f87931cee059c4dd4031800a08cc00480d90106029c05f80cb1f3a0e9c05e85c7007217041fb824f0d0209e406e8047077209cc145400f800a01cc04180a700ae02fc4a28031010a023c04983b9049a003c04089971026097c07c408581b200140418057017e1e4c73b84f3077209e404581650c3101ce01b80050012041a01bc091001602040534031861a0012008c40d0021000600080ba802302fc3958534800b00c400280a701fa265a002c0730222001400880bb125d00461198057017e08fc05c801100f6205c2e0802502020214005403180e6044400280a705b6091c018848702fe0e244cb8053014e0b6c0888036817704141af40b38396030a039c07301b2029c016899680e7044c06c800500e602ec48880b312ee23d44b8863102aa0132059c073016602ec488892d1262029c52688af02aa265a05dc0bf014e08cc24380e7043605fc124808b051602ec13d83b9008e139c1ba411381b200144988113022a077c49641158466029c02b80bf047e02e400885c10b8600941d3840d128a085404082ac8227029c039892d0c620a3a059c21b0466015c05f8091162e0aac37a4073843608cc05f823f017201cc07380b280e702fc2e08057038e01cc1d34031926203640028031125a184c4cb80a68063029c018899681cf015c207819901ce002a077c18909ba1572039c2ab1289001e05f85c71a421702002c00700e6044c06c8005126102ce05f80b9002202ca002c10b0222326407780b9017e0044088872d014e015c057840d08b627c451b83b915aa073c002411181aa029a087c0d501e101ce039892e81df0e9c0774073800e0364053807300d20e9c08380ef8ca602b206cc0ef014f039403e80a7016a015c62540a781ca1c7c05a80bf063601f402b82bc810b1cb402b80bf010a029c1d340b381b20ee2053c0b3014d01b6036892c82071c1c4a4407d80fa2442078c1050e690396497803d80761cdc00dc01310f5001e498803d0036239c0778c09000e244201ec2cf003724c400d803d021603ba00dc03d04ce02e4243817f0036027408183a715aa064407285c509ba03c43568562820702e405f805715aa06540c8894501ca12a402d409d8102027201ec03d1116082c4bb406f817227dc2ae83f500dd00f6081803d125d04360488ea8807b00f408588e70d261d5c01d8e3d174e135c2618df915b220bc56f8aa9108604a421d851082171d5c084cd1d125900d601a8ad8807b2b6423180131552239c206813b0079040e081892e81cf1dec0734103820600a4083cac1020b2d6c45a410392620ad400d400182820002080c1a70001001e00381488023004400040fb83520002078c0f100010016002800080fb01f400040f78326000207ac78100010236046800081130224000402180420002077c65b00010396072800081db1c4c00040eb94b60002074c1750001039e381800081c7164c00040838106000206fc33700010366109800081ab227400040d383ce0002068c1ad000103364688000819717ac00040c39172000205fc573000102f60d580008173179c00040b58bd20002056c6c3000102ae4ca8000815307fc00040a795c20002051ce2f0001027671d8000813336c400040938c8e0002048c1a50001023e32b8000810b1664000407f800e179203dc2bb000101b62fa800080cb192c00040618dfa000202fc6f90001015e3808000806f264413b402f845e0c72015c1e1000100a65118000803700042f382bb050e03c435b40078b020006000802b1292006c03d8001005238f4003402b8056001c00080291c7a056a015c02b1222017c01789290bfa01a445a402f9222006c02f8e970052001c00089cf1252269c0008007171a006c4ba88fd0ec60cfc2848029000e2de44a74029800200a44a4802f1246015c17c402f883600ae01b8007800e248c000800700c2244400d82310002001c0308911003625d447e8929005600bc26a8ee50c52057a017c93100360004003802e8057001c49180010056001c030801b0b5500ae000800700c20194015801b1d090196014802b8056001c491402b80563434000402b847200ac43d8929033a0002015c32f0056019400d840680cb24a403285db0471019600d802b00ca29b47ff406580d2289a015c001000e018449189291a1a3db417840078002001c03f8948800f001c06d807f125d001e03f815f125201947a9801b00fe102400e802b01960d5c003823080573a5c4b9400790f6019407b801b1ffe0a5403688fd1252187400087630076) (ReplayFast.packedGroup 6 0x4001873102be3a5c498805f06ae3f8447380ed116a08c40158004801300040128009000621ec49184730016004c6fa893101ee258c01988b48027002443d80131245002e49188e71bea002c3ed40139d2e021a004c001004a19ac1d4800300120b7400989250a0e00a4498830d019100a6000866b00763a22012c2990005004e3918d4d081a11ec6fe8049009612bc4f880a880130004001801d0752376449688e710f62494283809b08da163a001c003125d001e4818000800b00043ab8c93025200f2001c003000e004c002817f001201a405d401583f6089424084570dd6008a002c0030026001c01c8015000a239a010c481060a0c5a00ac8b502fe01b4172892d002a2e8a00fc08306a200b2009c0010006001c012870917ce000c11c8001002617540018007004a0312009c003000e00940098d490001004e45a892d000e000c00982470041004e496806d0026007a012c00107522aa4115817a802b0a34014401380020a34001800701120ea41b8887b11ce0094009801500622494115802306ba248c06e83b903ea06041fa80a480631df41b8809b1e1e2c1401682f5069100560008013051a02243848185041223f439c8015005303741fa80f50d7a075c18c40158002004c01287090046249404d82051246076c00080250046249458285a30892112c1fe850104fa157c120824307ea0ee402c8046800f000400385d91581001e0018007005208e445a80690069001e003843b15522b62003c015000e22d40348030807b372c6ce8f5d15fd001e0008007002900a67b28000803f00a445a40158006007c0358925125a00f445a801500da013a01ec48102fe24b400a8371007a23144cb88b703ea00d42b182db015e0fd4721403d80d200d403c401f80021c24014804c8007000c497401b859a0a941f4400780362fa2001c00117fa24bc003803d003e24b4000824705b601a4001401f925a001c01e804300020b94036828d003e208c12181f2803f0004172806d051a0e244118241003d001e497800703d62dfc0034043802222d2003c92f00020144003806901c9001e0008007008a014c02a804311e901560008007008a0144029c053013a24fa029c92305ca014c018c03111cd014e0008083125a01b4032828d019e201c07a404580d624ba003c007008a343c0288000808b01140f68001000e0146387804d90161cd2022c007125e000400d880b0e79001e0038a551281001e04e8045000e343a022c03d0219010e42288c2804f05ac013403997fa0002019c0010cd600ca01bc1bb1a5900ce0a582650d4d002e00084c902a611cc3358b6d084e031c3658401012e055c2a6800b166100c67b180008057026c28740119c060002007c4cf14a223f46cd821b0a02019a005c0f30c090026000824705b601a403b8050800b3d14000c00100fa0004002871f016a017c06980d105ba1d2474b80cd089a058c0714005800201f4000805f016a312c000805f001600c400284c91262000438f80b500be1d242318bc4800b001400080b500be312c03e40058002017c03e8009000a002e15e80ea801303a40004005800201f438f80b500be00140058749057a1234066844f013e23f4004803112621cc46fa875d1a3a051a005c009001636a447b800100fa1c7c05a80bf00ad002e000801d000a2504604893c80130004118807c800324bc007800b001203540004009800a04c4005800f10f600140158009020a333a007c00f001601fc002823700c600ec087400f80e201fc0058011001e24c403480050066014c02e8036806700ec16d8069000a00e402a8105138205fc13a8285016209da007c01100fe002c007893100d200cc02280ba806701a41b88005006616ac02a403382fe0b6c05c807b050e05da007c0051c7a003a008c00b00fe01a40b88011006602ea01bc82900a900ce12382db0e5a0b2c17b8032802301fc0058037126201a4083817105b60dc43968005017e02e449181f500220e9c2e0811f01721cb405f85c70b82093c16d82911c9a02b2008c2db00d202bc24080110086390a01bc931105200c2008caa1090201ba005c92f00220134039800b006e005405d4037806e032c002808b00c202fc05580931246022c09883b915362c7426f805b1249002e008804d00e6239c0458081064e00540058105007600c442d8f750e7206cc43d846705a20214492408b810601840478846810b0c941dc400b8466020c0308005017e032c05e80910156024c1dc84df0312002c20b8c6d01c5020611980830516022c1954073802201340408005002a01ca040c011009a020400a81068103004402680050106018405f80cb017a01fc055809302fe00c45b5846308ce0ee4116892480ff00140504073924624b407f8910809b004401d8073009a018c078404d809a24c447381d9006200a426a8a6d1bf2372c255839b00fe20f44154073926201340028d0d1245013e172828d01120b82026c04f009a004403180ba80ab015445b406381720202027c005009e00d4498404d8022032c0318073005201344984081810a0202026c04d0eaa0424042c6d9017e08fc06f8024809b0204496891111ce18c40264081846602fc11f82fc80e700440318209069e24b411881df1261018e0318071800a013a031c011041201c449880290076042c1b8803103ea)) (q (ReplayFast.packedGroup 4 0xc2c29483b70d1a2404127838901ae0b3200bc0030026003c06d800b000e3a5c4a08ec5129d003e000800300be002469f800b0056118c62585cd000e004c398815f10f624c44928e97061a23f432c869b002e00646ad80371d61002e00480070016020c498400b8002000c002805f1a7e091c16e8c3d01a6019c18582c508a2006a004c007005600040128003003a046c49889a911cd001e001800701b600240058012800f21ec001800500be001c69f8463001e004a015c003000a30f406988b4800f000c0098005187a034c00e892d000e0102004c00300be3cc40048dbd10f500a602f803e8027004c3ed40078002258c45a800711cd004e11880250412077a004c00100060ea423040058006017c00282e901c2036c0048f2f0017248c762892480131f6c001805f000a0ba407080db14a900160008003001200ec02f873102be21ec00280131246002c62580991a7e173445a846318ea0994604892512620ffc7ce830d11fa1a6c33384270882079426084d30b4e1a2404a899a80170004001800910f6001400989230e62057c473800b0002000c14a803b01a603b43908463124a026c787884907fe2ed458287970efd004e00080030e62057c02f83571fc2239c076800b92c6240c45a400590f6002474b8931000a248c6868230800b) (q (ReplayFast.packedGroup 3 0x2002c00b000e08dc0218239125a002c000800d000a0ea43c68709037e002406081fb002a008413888fc801b248c005c003125e004445a809d0009000e001807c80130014000807511cd001e0018910800b21ec0068003801e000c002805f001234fc003802f001624c2007c0030026001402f8009000e00a41ab816910f604dc492400b8106022c03383b90a92024c3c940098006001461e80d3000e00a400488b5000206f443d40098002000c0038029000a0ea463a81fb057e116437584150046097c05b4007802600140038017003e00040028009048e000c16e8c3d01a6003c00e8017004e002c02f8d3f00ce) (ReplayFast.packedGroup 0 0x2000c497400180020014003873480031c2400040078baa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2484682 : (runProg 6 (evenMask 217) (s2484682,get4 s2484682 0) p2484682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h36 h58 h64 h74 h82 h94 h100 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u26 := (R (R (R Z4022 u36 36) u90 90) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u212 := (R u154 Z3568 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u130 := (R Z3334 u211 211)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2484682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1025,(R u57 Z2070 57),Z2700⟩,⟨⟨(R u74 Z470 74),Z3953,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1220,Z2256,Z2837⟩,⟨⟨Z656,Z4057,Z656,Z656⟩,(R u94 Z1475 94),Z2382,(R u121 Z2980 121)⟩,⟨Z804,(R u94 Z1635 94),Z2541,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3645,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R (R (R Z1102 u18 18) u30 30) u150 150),Z2122,Z2757⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,(R u57 Z1254 57),(R u37 Z2296 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u7 Z716 7),Z4077,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 (R Z1549 u90 90) 94),Z2418,(R u121 Z3028 121)⟩,⟨(R u65 Z856 65),Z1765,Z2601,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3749,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1158 71),Z2183,Z2780⟩,⟨⟨Z553,Z3995,Z553,Z553⟩,Z1372,Z2336,(R u57 Z2919 57)⟩,⟨⟨Z754,Z4138,Z754,Z754⟩,Z1568,(R (R Z2458 u64 64) u176 176),Z3092⟩,⟨(R Z940 u3 3),(R u37 Z1908 37),Z2641,Z3321⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3825,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1193,Z2222,Z2804⟩,⟨⟨Z590,Z4016,Z590,Z590⟩,Z1429,Z2359,(R u121 Z2935 121)⟩,⟨⟨Z778,Z4154,Z778,Z778⟩,Z1592,(R Z2486 u128 128),(R u57 Z3117 57)⟩,⟨Z989,(R u101 Z1941 101),Z2665,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R u57 Z2083 57),(R u37 Z2712 37)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z3957,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,Z1224,Z2265,Z2847⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z4061,(R (R (R Z678 u10 10) u30 30) u142 142),(R (R (R Z678 u10 10) u30 30) u142 142)⟩,(R u94 Z1528 94),Z2389,(R u57 Z3001 57)⟩,⟨(R u1 Z823 1),(R Z1657 u128 128),(R (R (R Z2565 u18 18) u58 58) u178 178),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z264,Z3663,Z264,Z264⟩,(R u94 (R u82 Z1120 82) 94),(R (R (R Z2141 u10 10) u58 58) u170 170),Z2764⟩,⟨⟨Z523,Z3978,Z523,Z523⟩,(R u121 Z1279 121),(R u101 Z2310 101),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u7 Z723 7),(R (R Z4108 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1554,(R Z2430 u103 103),(R u121 Z3038 121)⟩,⟨(R u82 Z903 82),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2613,Z3252⟩⟩,⟨⟨⟨Z334,Z3756,Z334,Z334⟩,(R u71 Z1169 71),(R Z2194 u171 171),Z2788⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4000,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,Z1384,Z2342,(R u57 Z2923 57)⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,Z1577,Z2462,(R Z3099 u128 128)⟩,⟨Z948,(R u37 Z1912 37),Z2645,Z3327⟩⟩,⟨⟨⟨Z387,Z3866,Z387,Z387⟩,Z1197,Z2227,Z2808⟩,⟨⟨Z605,Z4041,Z605,Z605⟩,Z1439,Z2367,(R u121 Z2939 121)⟩,⟨⟨Z788,Z4158,Z788,Z788⟩,Z1598,(R u57 Z2493 57),Z3129⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),Z2031,Z2675,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3612,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1056,(R u121 Z2100 121),(R u101 Z2729 101)⟩,⟨⟨Z494,Z3961,Z494,Z494⟩,Z1228,(R Z2274 u100 100),(R Z2858 u103 103)⟩,⟨⟨(R u94 Z694 94),(R (R Z4067 u36 36) u100 100),(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1535 94),(R Z2404 u39 39),(R u57 Z3011 57)⟩,⟨(R u82 (R u65 Z840 65) 82),Z1731,Z2570,(R u94 Z3203 94)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1137 7),(R u74 Z2150 74),Z2768⟩,⟨⟨Z531,Z3983,Z531,Z531⟩,Z1358,(R u101 Z2317 101),Z2897⟩,⟨⟨(R u71 Z736 71),(R (R Z4112 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1558,Z2436,Z3052⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2619 u179 179),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3795,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),Z2203,Z2793⟩,⟨⟨(R u74 Z574 74),Z4008,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1390,Z2346,(R u57 Z2927 57)⟩,⟨⟨Z770,Z4146,Z770,Z770⟩,Z1582,Z2470,(R Z3103 u128 128)⟩,⟨Z961,(R Z1931 u166 166),Z2649,Z3353⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z3940,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1201,Z2235,Z2817⟩,⟨⟨(R Z621 u5 5),Z4045,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1443 u90 90),Z2371,(R u121 Z2943 121)⟩,⟨⟨Z796,Z4162,Z796,Z796⟩,Z1606,(R Z2511 u33 33),(R u121 Z3138 121)⟩,⟨(R u82 Z1000 82),Z2052,Z2682,Z3445⟩⟩⟩,⟨⟨⟨⟨Z158,Z3635,Z158,Z158⟩,Z1076,(R Z2112 u97 97),Z2748⟩,⟨⟨Z500,(R (R Z3968 u36 36) u100 100),Z500,Z500⟩,(R u57 (R u26 Z1244 26) 57),(R u37 Z2285 37),Z2866⟩,⟨⟨(R u7 Z707 7),Z4073,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1542 94),Z2411,(R u57 Z3015 57)⟩,⟨(R u65 Z849 65),Z1755,Z2588,Z3230⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3692,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1146 7),Z2164,Z2772⟩,⟨⟨(R Z541 u67 67),Z3991,(R Z541 u67 67),(R Z541 u67 67)⟩,(R (R Z1363 u28 28) u155 155),Z2330,Z2908⟩,⟨⟨(R u71 Z746 71),Z4134,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1563,Z2450,(R (R (R Z3076 u28 28) u58 58) u188 188)⟩,⟨Z922,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2630,Z3263⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3820,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1184,Z2218,Z2797⟩,⟨⟨Z581,Z4012,Z581,Z581⟩,Z1425,Z2351,(R u121 Z2931 121)⟩,⟨⟨Z774,Z4150,Z774,Z774⟩,Z1586,Z2479,(R u57 Z3110 57)⟩,⟨Z970,(R u101 Z1936 101),Z2656,Z3375⟩⟩,⟨⟨⟨(R u65 Z427 65),Z3945,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1212,Z2250,(R Z2832 u39 39)⟩,⟨⟨(R Z646 u69 69),Z4049,(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1468 u30 30) u157 157),Z2377,(R u121 Z2974 121)⟩,⟨⟨Z800,Z4166,Z800,Z800⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),(R u121 Z3149 121)⟩,⟨(R u82 Z1011 82),(R (R Z2059 u100 100) u103 103),Z2691,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1028,(R u57 Z2074 57),(R u37 Z2703 37)⟩,⟨⟨(R u74 Z473 74),Z3954,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1221,Z2259,Z2839⟩,⟨⟨Z667,Z4058,Z667,Z667⟩,(R u94 Z1476 94),Z2383,(R Z2998 u90 90)⟩,⟨Z805,(R u94 Z1643 94),Z2547,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3647,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u94 Z1104 94),Z2128,Z2758⟩,⟨⟨(R Z515 u3 3),Z3975,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u121 Z1274 121),(R Z2299 u173 173),(R Z2882 u184 184)⟩,⟨⟨(R u7 Z719 7),(R (R Z4105 u36 36) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 (R Z1551 u90 90) 94),Z2420,(R u121 Z3029 121)⟩,⟨(R u82 Z891 82),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2604,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3752,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),Z2188,Z2781⟩,⟨⟨Z564,Z3996,Z564,Z564⟩,Z1373,Z2339,(R u57 Z2920 57)⟩,⟨⟨Z758,Z4139,Z758,Z758⟩,Z1569,(R (R Z2459 u64 64) u176 176),Z3093⟩,⟨(R Z943 u3 3),(R u37 Z1909 37),Z2642,Z3322⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3853,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1194,Z2223,Z2805⟩,⟨⟨Z597,Z4034,Z597,Z597⟩,Z1430,Z2361,(R u121 Z2936 121)⟩,⟨⟨Z780,Z4155,Z780,Z780⟩,Z1594,(R Z2487 u128 128),(R u57 Z3118 57)⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),Z1957,(R Z2668 u36 36),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3548,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1041,(R Z2086 u33 33),(R u37 Z2716 37)⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z3958,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,Z1225,Z2268,Z2850⟩,⟨⟨(R u94 Z681 94),Z4062,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1529 94),Z2392,(R u57 Z3002 57)⟩,⟨(R u1 Z827 1),Z1712,(R (R (R Z2566 u18 18) u58 58) u178 178),(R u94 Z3193 94)⟩⟩,⟨⟨⟨Z265,Z3665,Z265,Z265⟩,Z1129,(R (R (R Z2142 u10 10) u58 58) u170 170),Z2765⟩,⟨⟨Z525,Z3979,Z525,Z525⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z2886⟩,⟨⟨(R u7 Z725 7),(R (R Z4109 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1555,(R Z2432 u103 103),(R u121 Z3039 121)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2615 u179 179),Z3253⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3757,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1171 71),(R Z2195 u171 171),Z2790⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4001,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1385,Z2343,(R u57 Z2924 57)⟩,⟨⟨Z765,Z4143,Z765,Z765⟩,Z1579,Z2463,(R Z3100 u128 128)⟩,⟨Z950,(R u37 Z1913 37),Z2646,Z3328⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3868,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1198,Z2229,Z2811⟩,⟨⟨Z609,Z4042,Z609,Z609⟩,Z1440,Z2368,(R u121 Z2940 121)⟩,⟨⟨Z790,Z4159,Z790,Z790⟩,Z1600,(R u57 Z2497 57),(R u121 Z3132 121)⟩,⟨(R u82 Z997 82),(R (R Z2033 u36 36) u39 39),Z2677,Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z61 u10 10) u18 18) u130 130),Z3613,(R (R (R Z61 u10 10) u18 18) u130 130),(R (R (R Z61 u10 10) u18 18) u130 130)⟩,Z1058,(R u121 Z2102 121),(R u101 Z2736 101)⟩,⟨⟨Z496,Z3963,Z496,Z496⟩,Z1231,Z2276,Z2859⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z4070,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,(R u94 Z1536 94),(R Z2406 u39 39),(R u57 Z3012 57)⟩,⟨(R u82 (R u65 Z843 65) 82),Z1732,(R u82 Z2574 82),(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3689,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1139 7),Z2154,Z2769⟩,⟨⟨Z535,Z3984,Z535,Z535⟩,Z1359,(R u101 Z2320 101),Z2904⟩,⟨⟨(R u71 Z739 71),(R (R Z4113 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1559,Z2439,(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨Z917,(R u101 Z1891 101),(R Z2620 u179 179),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3816,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1177,Z2205,Z2794⟩,⟨⟨(R u74 Z575 74),Z4009,(R u74 Z575 74),(R u74 Z575 74)⟩,Z1391,Z2347,(R u57 Z2928 57)⟩,⟨⟨Z771,Z4147,Z771,Z771⟩,Z1583,Z2472,(R Z3104 u128 128)⟩,⟨(R Z964 u67 67),(R u101 Z1932 101),Z2651,Z3357⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z3941,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,Z1202,Z2236,Z2824⟩,⟨⟨(R Z625 u5 5),Z4046,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1444 u90 90),Z2372,(R u121 Z2944 121)⟩,⟨⟨Z797,Z4163,Z797,Z797⟩,Z1614,(R u121 Z2516 121),(R u121 Z3142 121)⟩,⟨Z1003,Z2053,Z2684,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3641,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R (R (R Z1097 u18 18) u30 30) u150 150),Z2117,Z2753⟩,⟨⟨Z503,Z3971,Z503,Z503⟩,(R u57 (R u26 Z1245 26) 57),(R u37 Z2290 37),Z2869⟩,⟨⟨(R u7 Z710 7),Z4074,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u94 Z1546 94),Z2412,Z3024⟩,⟨(R u65 Z851 65),(R (R (R Z1760 u66 66) u97 97) u100 100),Z2594,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3696,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1148 7),Z2170,Z2773⟩,⟨⟨(R Z545 u67 67),Z3992,(R Z545 u67 67),(R Z545 u67 67)⟩,(R (R Z1364 u28 28) u155 155),Z2332,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z748 71),Z4135,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1564,Z2453,(R (R (R Z3077 u28 28) u64 64) u188 188)⟩,⟨Z924,Z1905,Z2632,Z3317⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3822,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1187,Z2219,Z2799⟩,⟨⟨(R u74 Z584 74),Z4013,(R u74 Z584 74),(R u74 Z584 74)⟩,Z1426,Z2353,(R u121 Z2932 121)⟩,⟨⟨Z775,Z4151,Z775,Z775⟩,Z1588,(R Z2482 u128 128),(R u57 Z3111 57)⟩,⟨Z976,(R u101 Z1937 101),Z2658,Z3380⟩⟩,⟨⟨⟨(R u65 Z430 65),(R (R Z3948 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1213,Z2252,Z2833⟩,⟨⟨(R Z647 u69 69),Z4050,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1469 u30 30) u157 157),Z2378,(R u121 Z2975 121)⟩,⟨⟨Z801,Z4167,Z801,Z801⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2529 121),(R u121 Z3150 121)⟩,⟨(R u82 Z1012 82),(R (R Z2060 u100 100) u103 103),(R Z2694 u100 100),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1030,(R u57 Z2076 57),(R u37 Z2706 37)⟩,⟨⟨(R u74 Z479 74),Z3955,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1222,Z2261,Z2841⟩,⟨⟨(R (R (R Z673 u10 10) u30 30) u142 142),Z4059,(R (R (R Z673 u10 10) u30 30) u142 142),(R (R (R Z673 u10 10) u30 30) u142 142)⟩,(R u94 Z1478 94),Z2385,Z2999⟩,⟨Z806,(R u94 Z1644 94),Z2553,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3651,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,(R u94 (R u82 Z1113 82) 94),(R (R Z2138 u58 58) u170 170),Z2760⟩,⟨⟨(R Z519 u3 3),Z3976,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u121 Z1276 121),(R u101 Z2304 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z720 7),(R (R Z4106 u36 36) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 (R Z1552 u90 90) 94),Z2424,(R u121 Z3036 121)⟩,⟨(R u82 Z894 82),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2607,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3754,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R Z2191 u171 171),Z2783⟩,⟨⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z3997,(R (R (R Z567 u10 10) u28 28) u140 140),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,Z1378,Z2340,(R u57 Z2921 57)⟩,⟨⟨Z759,Z4140,Z759,Z759⟩,Z1571,(R (R Z2460 u64 64) u176 176),Z3094⟩,⟨Z945,(R u37 Z1910 37),Z2643,Z3324⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3854,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1195,Z2224,Z2806⟩,⟨⟨Z599,Z4035,Z599,Z599⟩,Z1437,Z2365,(R u121 Z2937 121)⟩,⟨⟨Z782,Z4156,Z782,Z782⟩,Z1595,Z2488,(R u57 Z3123 57)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2011,(R Z2670 u36 36),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1046 u5 5),(R u121 Z2093 121),(R u37 Z2719 37)⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z3959,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,Z1226,(R Z2271 u100 100),(R Z2855 u103 103)⟩,⟨⟨(R u94 (R u74 Z684 74) 94),Z4063,(R u94 (R u74 Z684 74) 94),(R u94 (R u74 Z684 74) 94)⟩,(R u94 Z1530 94),Z2394,(R u57 Z3003 57)⟩,⟨(R u1 Z830 1),Z1729,(R (R (R Z2567 u18 18) u58 58) u178 178),(R u94 Z3194 94)⟩⟩,⟨⟨⟨Z266,Z3666,Z266,Z266⟩,(R u7 Z1132 7),(R (R (R Z2143 u10 10) u58 58) u170 170),Z2766⟩,⟨⟨Z526,Z3980,Z526,Z526⟩,(R Z1282 u90 90),(R u101 Z2313 101),Z2888⟩,⟨⟨(R Z728 u143 143),(R (R Z4110 u36 36) u100 100),(R Z728 u143 143),(R Z728 u143 143)⟩,Z1556,(R Z2434 u103 103),(R u121 Z3040 121)⟩,⟨(R (R u82 (R Z914 u66 66) 82) u90 90),(R u37 Z1876 37),(R Z2616 u179 179),Z3257⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3767,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1172 71),Z2198,Z2791⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4002,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,Z1388,Z2344,(R u57 Z2925 57)⟩,⟨⟨Z768,Z4144,Z768,Z768⟩,Z1580,Z2465,(R Z3101 u128 128)⟩,⟨Z952,(R u37 Z1914 37),Z2647,Z3351⟩⟩,⟨⟨⟨(R (R Z410 u10 10) u137 137),Z3870,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,Z1199,Z2230,Z2813⟩,⟨⟨Z611,Z4043,Z611,Z611⟩,(R Z1441 u90 90),Z2369,(R u121 Z2941 121)⟩,⟨⟨Z791,Z4160,Z791,Z791⟩,Z1603,(R u57 Z2499 57),(R u121 Z3136 121)⟩,⟨(R u82 Z998 82),(R (R Z2034 u36 36) u39 39),Z2678,Z3427⟩⟩⟩,⟨⟨⟨⟨Z141,Z3632,Z141,Z141⟩,(R Z1070 u69 69),(R u121 Z2106 121),(R u101 Z2740 101)⟩,⟨⟨Z497,Z3964,Z497,Z497⟩,(R u57 (R u26 Z1239 26) 57),(R u37 Z2278 37),Z2860⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z4071,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,(R u94 Z1540 94),(R Z2408 u39 39),(R u57 Z3013 57)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z1734 u33 33) u36 36),Z2579,Z3211⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3690,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u7 Z1143 7),(R u74 Z2158 74),Z2770⟩,⟨⟨Z538,(R (R Z3987 u36 36) u100 100),Z538,Z538⟩,Z1360,Z2325,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z740 71),Z4132,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1560,Z2442,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z919,(R u101 Z1892 101),Z2626,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3817,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1182,Z2214,Z2795⟩,⟨⟨(R u74 Z576 74),Z4010,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1392,Z2348,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z772,Z4148,Z772,Z772⟩,Z1584,Z2474,Z3105⟩,⟨(R Z966 u67 67),(R u101 Z1933 101),Z2652,Z3372⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z3943,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1205,Z2239,(R Z2829 u39 39)⟩,⟨⟨Z629,Z4047,Z629,Z629⟩,Z1447,Z2374,(R u121 Z2945 121)⟩,⟨⟨Z798,Z4164,Z798,Z798⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2519 121),(R u121 Z3143 121)⟩,⟨Z1005,Z2057,Z2686,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3642,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R (R (R Z1098 u18 18) u30 30) u150 150),Z2118,Z2754⟩,⟨⟨Z505,Z3972,Z505,Z505⟩,(R u57 Z1248 57),(R u37 Z2291 37),Z2872⟩,⟨⟨(R u7 Z713 7),Z4075,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 (R Z1547 u90 90) 94),Z2414,(R u121 Z3026 121)⟩,⟨(R u65 Z853 65),(R (R (R Z1761 u66 66) u97 97) u100 100),Z2595,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3701,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1149 7),Z2174,Z2776⟩,⟨⟨Z546,Z3993,Z546,Z546⟩,(R (R Z1365 u28 28) u155 155),Z2333,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z749 71),Z4136,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1565,(R (R Z2456 u64 64) u176 176),(R (R (R (R Z3078 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z926,(R u37 Z1906 37),Z2633,Z3318⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3823,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1189,Z2220,Z2801⟩,⟨⟨(R u74 Z587 74),Z4014,(R u74 Z587 74),(R u74 Z587 74)⟩,Z1427,Z2356,(R u121 Z2933 121)⟩,⟨⟨Z776,Z4152,Z776,Z776⟩,Z1589,(R Z2484 u128 128),(R u57 Z3112 57)⟩,⟨Z977,(R u101 Z1939 101),Z2660,Z3382⟩⟩,⟨⟨⟨(R u65 Z431 65),Z3951,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1215,Z2253,Z2834⟩,⟨⟨Z652,(R (R Z4053 u36 36) u100 100),Z652,Z652⟩,(R (R Z1470 u30 30) u157 157),Z2380,(R u121 Z2977 121)⟩,⟨Z802,(R u94 Z1633 94),(R u121 Z2532 121),Z3158⟩,⟨Z1021,Z2064,(R Z2696 u100 100),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3525,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1032,(R u57 Z2080 57),(R u37 Z2710 37)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z3956,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,Z1223,Z2262,Z2843⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z4060,(R (R (R Z675 u10 10) u30 30) u142 142),(R (R (R Z675 u10 10) u30 30) u142 142)⟩,Z1499,Z2388,(R u57 Z3000 57)⟩,⟨Z811,(R u94 Z1646 94),(R (R (R Z2563 u18 18) u58 58) u178 178),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩⟩,⟨⟨⟨Z261,Z3661,Z261,Z261⟩,(R u94 (R u82 Z1119 82) 94),(R (R (R Z2140 u10 10) u58 58) u170 170),Z2762⟩,⟨⟨Z522,Z3977,Z522,Z522⟩,(R u121 Z1277 121),(R u101 Z2307 101),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u7 Z722 7),(R (R Z4107 u36 36) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1553,Z2427,(R u121 Z3037 121)⟩,⟨(R u82 Z897 82),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2610,Z3251⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3755,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1167 71),(R Z2193 u171 171),Z2784⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z3998,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,Z1379,Z2341,(R u57 Z2922 57)⟩,⟨⟨Z761,Z4141,Z761,Z761⟩,Z1572,(R (R Z2461 u64 64) u176 176),Z3098⟩,⟨Z947,(R u37 Z1911 37),Z2644,Z3325⟩⟩,⟨⟨⟨Z386,Z3857,Z386,Z386⟩,Z1196,Z2226,Z2807⟩,⟨⟨Z602,(R (R Z4038 u36 36) u100 100),Z602,Z602⟩,Z1438,Z2366,(R u121 Z2938 121)⟩,⟨⟨Z787,Z4157,Z787,Z787⟩,Z1597,(R u57 Z2490 57),(R u57 Z3124 57)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),Z2025,Z2674,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3610,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1049 u5 5),(R u121 Z2096 121),(R Z2722 u181 181)⟩,⟨⟨Z493,Z3960,Z493,Z493⟩,Z1227,(R Z2273 u100 100),(R Z2856 u103 103)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z4064,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,(R u94 Z1534 94),Z2395,(R u57 Z3010 57)⟩,⟨(R (R Z833 u18 18) u145 145),Z1730,Z2568,(R u94 Z3202 94)⟩⟩,⟨⟨⟨Z267,Z3668,Z267,Z267⟩,(R u7 Z1135 7),Z2145,Z2767⟩,⟨⟨Z529,Z3982,Z529,Z529⟩,Z1341,(R u101 Z2316 101),Z2892⟩,⟨⟨(R u71 Z733 71),(R (R Z4111 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1557,Z2435,(R u121 Z3041 121)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),(R u37 Z1885 37),(R Z2618 u179 179),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3793,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1174 71),Z2201,Z2792⟩,⟨⟨(R u74 Z573 74),(R (R Z4005 u36 36) u100 100),(R u74 Z573 74),(R u74 Z573 74)⟩,Z1389,Z2345,(R u57 Z2926 57)⟩,⟨⟨Z769,Z4145,Z769,Z769⟩,Z1581,Z2468,Z3102⟩,⟨Z958,(R u37 Z1915 37),Z2648,Z3352⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z3939,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1200,Z2233,Z2815⟩,⟨⟨Z612,Z4044,Z612,Z612⟩,(R Z1442 u90 90),Z2370,(R u121 Z2942 121)⟩,⟨⟨Z794,Z4161,Z794,Z794⟩,Z1605,(R u57 Z2503 57),(R u121 Z3137 121)⟩,⟨(R u82 Z999 82),Z2051,Z2680,Z3443⟩⟩⟩,⟨⟨⟨⟨Z155,Z3633,Z155,Z155⟩,(R Z1072 u69 69),(R u121 Z2109 121),(R u101 Z2742 101)⟩,⟨⟨Z499,Z3965,Z499,Z499⟩,(R u57 (R u26 Z1242 26) 57),(R u37 Z2281 37),Z2863⟩,⟨⟨(R u94 Z698 94),Z4072,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1541 94),Z2409,(R u57 Z3014 57)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z1735 u33 33) u36 36),(R u82 Z2586 82),Z3227⟩⟩,⟨⟨⟨Z288,Z3691,Z288,Z288⟩,(R u7 Z1145 7),(R u74 Z2161 74),Z2771⟩,⟨⟨(R Z540 u67 67),Z3990,(R Z540 u67 67),(R Z540 u67 67)⟩,(R (R Z1362 u28 28) u155 155),Z2329,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z742 71),Z4133,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1562,Z2448,(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188)⟩,⟨Z921,(R u101 Z1901 101),Z2627,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3818,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1183,Z2217,Z2796⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,Z1393,Z2349,(R u121 Z2930 121)⟩,⟨⟨Z773,Z4149,Z773,Z773⟩,Z1585,Z2476,(R u57 Z3106 57)⟩,⟨(R Z969 u67 67),(R u101 Z1934 101),Z2654,Z3373⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3944,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1210,Z2242,(R Z2830 u39 39)⟩,⟨⟨Z635,Z4048,Z635,Z635⟩,Z1461,Z2375,(R u121 Z2973 121)⟩,⟨⟨Z799,Z4165,Z799,Z799⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),(R u121 Z3144 121)⟩,⟨(R u82 Z1007 82),(R (R Z2058 u100 100) u103 103),Z2688,Z3469⟩⟩⟩,⟨⟨⟨⟨Z184,Z3644,Z184,Z184⟩,(R (R (R Z1101 u18 18) u30 30) u150 150),Z2119,Z2755⟩,⟨⟨Z509,Z3973,Z509,Z509⟩,(R u57 Z1253 57),(R u37 Z2294 37),Z2875⟩,⟨⟨(R u7 Z714 7),Z4076,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 (R Z1548 u90 90) 94),Z2415,(R u121 Z3027 121)⟩,⟨(R u65 Z854 65),(R (R (R Z1762 u66 66) u97 97) u100 100),Z2598,(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3746,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1151 u151 151),Z2177,Z2777⟩,⟨⟨Z551,Z3994,Z551,Z551⟩,(R (R Z1366 u28 28) u155 155),Z2335,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z751 71),Z4137,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1566,(R Z2457 u176 176),Z3086⟩,⟨Z935,(R u37 Z1907 37),Z2639,Z3319⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3824,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1191,Z2221,Z2802⟩,⟨⟨(R u74 Z588 74),Z4015,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1428,Z2358,(R u121 Z2934 121)⟩,⟨⟨Z777,Z4153,Z777,Z777⟩,Z1590,(R Z2485 u128 128),(R u57 Z3116 57)⟩,⟨Z980,(R u101 Z1940 101),Z2662,Z3384⟩⟩,⟨⟨⟨(R u74 Z467 74),Z3952,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1217,Z2255,Z2836⟩,⟨⟨Z654,Z4056,Z654,Z654⟩,(R (R Z1472 u30 30) u157 157),Z2381,(R u121 Z2978 121)⟩,⟨Z803,(R u94 Z1634 94),(R Z2537 u97 97),Z3166⟩,⟨Z1023,(R u57 Z2067 57),(R Z2697 u100 100),Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2484682 ok2484682)
