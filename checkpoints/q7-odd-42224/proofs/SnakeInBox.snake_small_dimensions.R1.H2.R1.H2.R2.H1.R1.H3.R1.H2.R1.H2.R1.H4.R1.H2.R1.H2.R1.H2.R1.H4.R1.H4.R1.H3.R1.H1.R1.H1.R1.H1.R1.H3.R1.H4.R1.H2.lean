import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452263) (lf 14832853203) (lf 3350935)) (node (lf 1187857) (lf 68723570745373) (lf 9445746397716005191840) (lf 3244363)) (node (lf 50029725442067) (lf 48933166948361) (lf 1049465172316979368) (lf 3441023)) (node (lf 125905424130211) (lf 14430134419) (lf 2056419) (lf 1695936))) (node (node (lf 78582687194285503361908741) (lf 3557187603) (lf 53332555767837) (lf 3277079)) (node (lf 7674638256168252833928) (lf 9298023808193998979228) (lf 1876069) (lf 3539291)) (node (lf 121506840682651) (lf 1925325) (lf 8389501029) (lf 16912449543)) (node (lf 56627600613411) (lf 121510330671253) (lf 16712016089) (lf 117661166649416))) (node (node (lf 1122439) (lf 99517816152213) (lf 139103322218701) (lf 3440941)) (node (lf 10182981046450943836164) (lf 55531042054213) (lf 13208364209916567371846) (lf 3359079)) (node (lf 88521357631641) (lf 14832738445) (lf 1067481769849749676) (lf 15436284006)) (node (lf 1400875) (lf 9076770979996205891734) (lf 1711436586065559612) (lf 16913465468))) (node (node (lf 24740957921293) (lf 105565197238424) (lf 123710025195735) (lf 3522871)) (node (lf 1252047976952643590) (lf 8412634141899923931268) (lf 57731273498665) (lf 3424627)) (node (lf 8338730055520019054755) (lf 53331750363153) (lf 7315529777) (lf 12886310956)) (node (lf 97318390292621) (lf 123709622493385) (lf 909407) (lf 97318390292621)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 16846151899) (lf 3514795)) (node (lf 3288473609) (lf 139101174472891) (lf 6913040483) (lf 3391829)) (node (lf 120409073885339) (lf 99135754527527676485861384) (lf 7449960547) (lf 1245319)) (node (lf 95119098552453) (lf 46734814781461) (lf 1859763) (lf 15302393956))) (node (node (lf 13221568645) (lf 12148170915) (lf 68725718556749) (lf 3522845)) (node (lf 10134659219) (lf 141300197630113) (lf 13134568224772871192612) (lf 3440993)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 8389500973) (lf 12080840756)) (node (lf 127005338427555) (lf 990909030104334484) (lf 8389615723) (lf 14228774996))) (node (node (lf 1122313) (lf 319511) (lf 121510330736797) (lf 3211569)) (node (lf 117110136283283) (lf 97926090784102505085681668) (lf 135805726957799) (lf 3506535)) (node (lf 106113677893777) (lf 647239) (lf 909419) (lf 116558702215196)) (node (lf 129204227498147) (lf 53332287348821) (lf 139105067180221) (lf 129204227498147))) (node (node (lf 86321394720901) (lf 102816351084699) (lf 53332690051153) (lf 3547567)) (node (lf 711652314142883974) (lf 56630687899719) (lf 7047258185) (lf 3187075)) (node (lf 55528088969251) (lf 1008921229322191048) (lf 1657384043480219696) (lf 109963242962996)) (node (lf 130304007577765) (lf 119311307448473) (lf 141304224555201) (lf 130304007577765)))) (node (node (node (lf 1597587) (lf 106114751783085) (lf 1810525) (lf 3178765)) (node (lf 9731940489) (lf 139100906021021) (lf 6913024035) (lf 3539285)) (node (lf 1286173) (lf 8560262142083443769540) (lf 15906726059) (lf 1597575)) (node (lf 125905692565637) (lf 12544200349672429731860) (lf 16712130775) (lf 13423370312))) (node (node (lf 11074183301) (lf 837768498751226002) (lf 139103322218715) (lf 3375401)) (node (lf 7748434236364146507923) (lf 680003) (lf 130307497435301) (lf 3539297)) (node (lf 10671579287) (lf 14027432133) (lf 139104127639781) (lf 1597592)) (node (lf 1035923583015338118) (lf 52232641372183) (lf 16980599019) (lf 125358553464916))) (node (node (lf 84122371432581) (lf 16711688373) (lf 8265136760400524181660) (lf 3473717)) (node (lf 117108257235077) (lf 125908377215173) (lf 9076870068535266394278) (lf 3408241)) (node (lf 2617548835) (lf 1695943) (lf 131407344877774) (lf 109962437656616)) (node (lf 129205167022243) (lf 123709622509781) (lf 1153060609606910172) (lf 129205167022243))) (node (node (lf 112710479093893) (lf 1126003273486450842) (lf 12986944728738600517664) (lf 3227975)) (node (lf 10268893321) (lf 127008023060679) (lf 136904835916005) (lf 3416479)) (node (lf 55528357437477) (lf 5839167571) (lf 811091) (lf 1573050)) (node (lf 8707709976289488486564) (lf 136904298930329) (lf 141303889002688) (lf 8707709976289488486564)))) (node (node (node (lf 1409359877) (lf 864788446912512144) (lf 68725718605909) (lf 3260687)) (node (lf 14026940553) (lf 139101174472861) (lf 15369789603) (lf 3473751)) (node (lf 85837127537679366701088780) (lf 8560262142083443753096) (lf 7315742821) (lf 14228185172)) (node (lf 8412526037914533249156) (lf 119311307530437) (lf 16712130777) (lf 2031683))) (node (node (lf 73735) (lf 1387141674136125460) (lf 139103053766813) (lf 3506473)) (node (lf 29139004465157) (lf 1728707) (lf 1062975421309026468) (lf 3424613)) (node (lf 1318945) (lf 14832738501) (lf 139104127590573) (lf 14228324436)) (node (lf 89464347790445215167578120) (lf 122610110881991) (lf 16846119099) (lf 16644833376))) (node (node (lf 110512261243017) (lf 12953395353) (lf 6510338139) (lf 3408183)) (node (lf 6641530511650192507012) (lf 117111747289221) (lf 9076870067985174806694) (lf 3506545)) (node (lf 15235063971) (lf 53331750395977) (lf 7449976913) (lf 126455112319016)) (node (lf 90673421238059478307651620) (lf 136904298930391) (lf 1153060608667254972) (lf 90673421238059478307651620))) (node (node (lf 1302673) (lf 1548349) (lf 141302345490653) (lf 3457353)) (node (lf 10805780617) (lf 1646665) (lf 136904835915945) (lf 3539325)) (node (lf 29140078338053) (lf 14430150867) (lf 2056439) (lf 1572931)) (node (lf 11879702695) (lf 6376087635) (lf 3252619) (lf 11879702695))))) (node (node (node (node (lf 1106053) (lf 1071953480082866342) (lf 16846135515) (lf 3449251)) (node (lf 2214731789) (lf 1423205656064000028) (lf 9445746397716005126304) (lf 3260747)) (node (lf 155037179535378) (lf 99135754527527676485877828) (lf 1117020816129196200) (lf 3473791)) (node (lf 99517413499043) (lf 14698569875) (lf 2056403) (lf 14228652116))) (node (node (lf 9463472261) (lf 417827) (lf 68725987057741) (lf 3244315)) (node (lf 1204243) (lf 17248559293) (lf 13134568226422340206660) (lf 3277151)) (node (lf 121506572230797) (lf 1794243) (lf 7315693645) (lf 10470227996)) (node (lf 6912548903) (lf 990910679573217476) (lf 1153058410315186392) (lf 125357748158536))) (node (node (lf 1237127) (lf 12685058197) (lf 123709890863261) (lf 3457325)) (node (lf 86321931657363) (lf 46734143692805) (lf 13208364209916567371814) (lf 3408231)) (node (lf 106113677910173) (lf 15906480269) (lf 1135037413930401964) (lf 2031768)) (node (lf 163834346430498) (lf 9076798002144061472918) (lf 14020088513050138345532) (lf 163834346430498))) (node (node (lf 24740957888517) (lf 136352328220840) (lf 1008928926708973774) (lf 3244349)) (node (lf 87421443301523) (lf 8412670170696942895236) (lf 7047274569) (lf 3473779)) (node (lf 1351717) (lf 5436416017) (lf 1657385143260479568) (lf 116559775957036)) (node (lf 103915460059301) (lf 136904298930389) (lf 210014909087838) (lf 103915460059301)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 14967070875) (lf 3547567)) (node (lf 5435957257) (lf 139100906021045) (lf 7181475939) (lf 3424597)) (node (lf 102815008776339) (lf 119310502125765) (lf 16040960235) (lf 1523847)) (node (lf 125905692598437) (lf 48933972254741) (lf 1728691) (lf 15436611686))) (node (node (lf 10000375941) (lf 12148170899) (lf 68725718556701) (lf 3178785)) (node (lf 10403094675) (lf 1153027620096835744) (lf 13134568226422339960868) (lf 3473761)) (node (lf 8117414155484147122316) (lf 1679437) (lf 7315497005) (lf 1523864)) (node (lf 783718705347707014) (lf 990910679573102740) (lf 8389615707) (lf 2031695))) (node (node (lf 40134925950981) (lf 170427658059798) (lf 139103053717661) (lf 3375413)) (node (lf 86321931657349) (lf 117111747322053) (lf 131407277777095) (lf 3539303)) (node (lf 123708011454621) (lf 778319) (lf 909415) (lf 16644276252)) (node (lf 129205167038635) (lf 48934106603593) (lf 141304224653533) (lf 129205167038635))) (node (node (lf 95117487743109) (lf 138001260044443) (lf 53332690018385) (lf 3178821)) (node (lf 963853893275631750) (lf 98530627489893313900199942) (lf 7047258153) (lf 3219847)) (node (lf 29140078338083) (lf 941365585509941392) (lf 1007715) (lf 125356405981236)) (node (lf 130304812884133) (lf 136903762026649) (lf 141303956119745) (lf 130304812884133)))) (node (node (node (lf 1597603) (lf 106114751766697) (lf 53332555817045) (lf 3162383)) (node (lf 10805715085) (lf 139101174472885) (lf 106993846205060452603936802) (lf 3359063)) (node (lf 33537319477269) (lf 7969930299079227113608) (lf 16040943787) (lf 13422362631)) (node (lf 125906229436549) (lf 12544182333624451366932) (lf 16577781975) (lf 14228676692))) (node (node (lf 13221666949) (lf 1482805) (lf 123709890977949) (lf 3408169)) (node (lf 1220629) (lf 811075) (lf 1062977070778040516) (lf 3342691)) (node (lf 14966579355) (lf 14832771277) (lf 130307900350637) (lf 13423018056)) (node (lf 1384489) (lf 12617996333166656897094) (lf 16980599003) (lf 16644735060))) (node (node (lf 110511187370117) (lf 12148088985) (lf 9298167940976811278492) (lf 3506485)) (node (lf 117110136316053) (lf 117111478853765) (lf 8781695141208057757862) (lf 3441009)) (node (lf 11208532131) (lf 1827023) (lf 131407344681134) (lf 116559507521576)) (node (lf 1053937981860438178) (lf 119311441764553) (lf 1153060609606910140) (lf 1053937981860438178))) (node (node (lf 112711552966797) (lf 1126003273486385306) (lf 12986944728738600452128) (lf 3342663)) (node (lf 10805780629) (lf 7896134315035445444742) (lf 128108608659657) (lf 3441021)) (node (lf 29139809902597) (lf 6107603027) (lf 811059) (lf 1597626)) (node (lf 8707709976289488486540) (lf 136903761928345) (lf 3162371) (lf 8707709976289488486540)))) (node (node (node (lf 4630618117) (lf 1466419) (lf 68725718605853) (lf 3326223)) (node (lf 11879587985) (lf 103915996946589) (lf 15772475619) (lf 3490135)) (node (lf 85837127663781805736280084) (lf 12175328519692063703106) (lf 8389501035) (lf 15033491552)) (node (lf 8412526040113757855876) (lf 121510330785941) (lf 141303956185305) (lf 2031811))) (node (node (lf 188423) (lf 1387137825643986964) (lf 123709890928845) (lf 3522857)) (node (lf 46731190509573) (lf 1859779) (lf 1062977070777794724) (lf 3457381)) (node (lf 53328528777233) (lf 15906480325) (lf 130307497500845) (lf 14362542166)) (node (lf 10920940888539839889416) (lf 9076798002144061571270) (lf 2072701) (lf 126459138850916))) (node (node (lf 6198790635083801870468) (lf 16711688361) (lf 6510338135) (lf 3424567)) (node (lf 7822230218758660702340) (lf 125907840311429) (lf 1908841) (lf 3539313)) (node (lf 11476983971) (lf 5436448841) (lf 7449976881) (lf 16644374568)) (node (lf 90673421184014633310388236) (lf 136903762043081) (lf 8255299679) (lf 90673421184014633310388236))) (node (node (lf 1433745) (lf 33538661785629) (lf 141302345474265) (lf 3490121)) (node (lf 14563942553) (lf 44535120453701) (lf 136904835899593) (lf 3359103)) (node (lf 55528894341157) (lf 14698586323) (lf 2023651) (lf 1597632)) (node (lf 16040468655) (lf 6376087579) (lf 3260675) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 14832853147) (lf 3482023)) (node (lf 5435957261) (lf 106115557187757) (lf 9445746396616225063072) (lf 3342667)) (node (lf 102815008792731) (lf 99135754491495030974873608) (lf 1117020815994978472) (lf 3506559)) (node (lf 125905692565667) (lf 1744981) (lf 2056371) (lf 14362869846))) (node (node (lf 10000343173) (lf 417811) (lf 53332555702301) (lf 3391773)) (node (lf 1543675923) (lf 17248559281) (lf 13134568226422340206628) (lf 3375457)) (node (lf 6936696433977169445004) (lf 1925315) (lf 7315693613) (lf 11275534376)) (node (lf 127004935774371) (lf 990910679573217428) (lf 2056315) (lf 16644636744))) (node (node (lf 1368199) (lf 12148056213) (lf 139103322218653) (lf 3522861)) (node (lf 117108257235091) (lf 55531042086981) (lf 13208337187768711561254) (lf 3424615)) (node (lf 106113677893785) (lf 8707854109071898083468) (lf 1957999) (lf 16912679036)) (node (lf 102816082665643) (lf 9076798001593970114710) (lf 1711436585126035516) (lf 102816082665643))) (node (node (lf 42334217805837) (lf 136351522816152) (lf 1008928926708908190) (lf 3326269)) (node (lf 118207768879251) (lf 8412670172895966150788) (lf 7047274537) (lf 3252619)) (node (lf 24741763391523) (lf 6510223377) (lf 1657385143260479536) (lf 16644407340)) (node (lf 130303739125925) (lf 123709622493337) (lf 141304224751841) (lf 130303739125925)))) (node (node (node (lf 1335431) (lf 1369121227708629008) (lf 14698569883) (lf 3211529)) (node (lf 5436088337) (lf 103916399599773) (lf 6778806307) (lf 3473749)) (node (lf 981871590655615122) (lf 128106595147973) (lf 15906726115) (lf 1572871)) (node (lf 125906229469349) (lf 51132995510293) (lf 1126035161941164210) (lf 2031808))) (node (node (lf 11074117765) (lf 12550824099) (lf 68725718491165) (lf 3211553)) (node (lf 12013707411) (lf 565315) (lf 130307766132933) (lf 3490145)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 68726792429613) (lf 1573016)) (node (lf 1035920284480454790) (lf 1761367) (lf 1007723) (lf 2031823))) (node (node (lf 40134926016521) (lf 12953493673) (lf 139103053652125) (lf 3391797)) (node (lf 99516339658901) (lf 125907840344261) (lf 128108608413863) (lf 3285391)) (node (lf 123708011454617) (lf 909391) (lf 7449960551) (lf 98967321215016)) (node (lf 102816082649251) (lf 53332287348809) (lf 141304224522429) (lf 102816082649251))) (node (node (lf 95118293082253) (lf 846779546229620890) (lf 53332689952801) (lf 3195205)) (node (lf 963857191810515078) (lf 98531217785703672605851654) (lf 57731139051561) (lf 3375485)) (node (lf 55528894275619) (lf 1008921229322190992) (lf 1007699) (lf 126455917625396)) (node (lf 130303739076749) (lf 136904298930377) (lf 141304157634784) (lf 130303739076749)))) (node (node (node (lf 873787397950718084) (lf 97318390276241) (lf 68725987057755) (lf 3211535)) (node (lf 14026940557) (lf 106115557073053) (lf 15504023779) (lf 3408215)) (node (lf 51131384602653) (lf 8560262138234951729288) (lf 9224444023324234498218) (lf 13422878792)) (node (lf 6641602578041397330052) (lf 12544200348022960848916) (lf 17249018103) (lf 15033983072))) (node (node (lf 13221798021) (lf 33538661720085) (lf 139103053766869) (lf 3424553)) (node (lf 29139004465171) (lf 1614019) (lf 1062977070778040484) (lf 3375461)) (node (lf 14966579351) (lf 15906513101) (lf 139104127639725) (lf 1245263)) (node (lf 22542605918217) (lf 12617996333166656897046) (lf 16980598971) (lf 138552693194836))) (node (node (lf 110511187435657) (lf 16711590057) (lf 1826911) (lf 3522869)) (node (lf 117108525670533) (lf 125907571875973) (lf 9076843046387410583718) (lf 3457393)) (node (lf 11476967587) (lf 1958095) (lf 131407076245678) (lf 117659019165736)) (node (lf 1417261) (lf 136903762043093) (lf 1153060609606779068) (lf 1417261))) (node (node (lf 918828891648401540) (lf 9224218816401005428890) (lf 12986944728738332016672) (lf 3408201)) (node (lf 10268876937) (lf 8486430125394151096454) (lf 128108608659625) (lf 3473789)) (node (lf 55528894308389) (lf 5704933395) (lf 679987) (lf 1695930)) (node (lf 8707709974640019669132) (lf 9150593986187843141784) (lf 3195139) (lf 8707709974640019669132)))) (node (node (node (lf 2483200005) (lf 434227) (lf 53332555767885) (lf 3490067)) (node (lf 14027071633) (lf 139100905971869) (lf 15504007331) (lf 3539287)) (node (lf 88521223397525) (lf 1679555) (lf 68726792478821) (lf 2031623)) (node (lf 1368103) (lf 117112149942421) (lf 17249018089) (lf 16912449603))) (node (node (lf 319495) (lf 11363464594523139899412) (lf 139103322218709) (lf 3195179)) (node (lf 46732801187861) (lf 1613893) (lf 1892455) (lf 3506533)) (node (lf 158331889221648) (lf 13758931085) (lf 139104127393965) (lf 15033630816)) (node (lf 10920940892388331929608) (lf 8191327264458147414166) (lf 1711436586065690716) (lf 16644866148))) (node (node (lf 7379454313395251101828) (lf 16711688345) (lf 6376087639) (lf 3473719)) (node (lf 1237015) (lf 125908377182341) (lf 7047274597) (lf 3359091)) (node (lf 12013854883) (lf 6510223437) (lf 7449747505) (lf 138549740404776)) (node (lf 90673421238059478307602444) (lf 119311441666201) (lf 1007727) (lf 90673421238059478307602444))) (node (node (lf 1433759) (lf 68723570810925) (lf 141302345474257) (lf 3539273)) (node (lf 7969714099905612644488) (lf 40136939708425) (lf 136904835899561) (lf 3383707)) (node (lf 55528894275589) (lf 14295916691) (lf 2023635) (lf 13423345736)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 3285391) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 26941055115281) (lf 14967070931) (lf 3490053)) (node (lf 2214731785) (lf 106115557187741) (lf 1859683) (lf 3375445)) (node (lf 102814874558611) (lf 99135754527527676485877768) (lf 1925227) (lf 1245191)) (node (lf 125906229436579) (lf 51132995625029) (lf 1859795) (lf 15033958496))) (node (node (lf 11074084997) (lf 12550840499) (lf 68725987057693) (lf 3473693)) (node (lf 82814444134824463330082835) (lf 17248559265) (lf 13134550210374361710628) (lf 3408225)) (node (lf 8117414157133615939732) (lf 1925339) (lf 8389501005) (lf 11543969836)) (node (lf 127005338443943) (lf 972894631594852500) (lf 1024123) (lf 138551887888456))) (node (node (lf 1630343) (lf 846776247694688404) (lf 139103053717709) (lf 3178801)) (node (lf 117108525670547) (lf 55531042021381) (lf 13208364209916567142438) (lf 3457383)) (node (lf 123705863938201) (lf 663631) (lf 7449960551) (lf 12886179868)) (node (lf 102815948431523) (lf 1777753) (lf 141304224768237) (lf 102815948431523))) (node (node (lf 9887797112474236461060) (lf 136352328122520) (lf 1843297) (lf 3350935)) (node (lf 118208171548823) (lf 1630279) (lf 57731273269289) (lf 3449251)) (node (lf 29139809902627) (lf 123709085556937) (lf 1657385142991847472) (lf 12886376500)) (node (lf 130303739125901) (lf 136903762026697) (lf 141304224751809) (lf 130303739125901)))) (node (node (node (lf 1335443) (lf 97318524526761) (lf 9224371956933029675162) (lf 3227913)) (node (lf 5436219409) (lf 139100906021037) (lf 7181492323) (lf 3490133)) (node (lf 981886983952621714) (lf 128107668906183) (lf 16846266603) (lf 1572999)) (node (lf 125905424130181) (lf 12544200349672429731908) (lf 16712130791) (lf 16913006716))) (node (node (lf 13221601413) (lf 12550824083) (lf 123709890978005) (lf 3277089)) (node (lf 10403111059) (lf 581699) (lf 130307766132901) (lf 3514795)) (node (lf 14966595743) (lf 5167947789) (lf 59930162339885) (lf 1245251)) (node (lf 1035923583082487942) (lf 47834326425623) (lf 1007707) (lf 123159530176596))) (node (node (lf 9740205138888510980100) (lf 12953493657) (lf 9298167940976811344076) (lf 3424565)) (node (lf 117108525703317) (lf 112713432342661) (lf 9076870068535266394310) (lf 3375473)) (node (lf 1335331) (lf 1712335) (lf 131407411994799) (lf 12886278184)) (node (lf 129205167055019) (lf 53332287332425) (lf 139104127525053) (lf 129205167055019))) (node (node (lf 95118293049477) (lf 1126003273486450858) (lf 12986944728738600517712) (lf 3211591)) (node (lf 10268893333) (lf 98531217821735768159698950) (lf 7047028777) (lf 3391869)) (node (lf 29140078370853) (lf 1728595) (lf 1007667) (lf 16644472884)) (node (lf 6936768500368374268044) (lf 123709622395033) (lf 141304157438144) (lf 6936768500368374268044)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 53332555816989) (lf 3244303)) (node (lf 11879456905) (lf 139101174472877) (lf 15772459235) (lf 3424599)) (node (lf 51131384569877) (lf 8560262142083443769480) (lf 1941613) (lf 1695879)) (node (lf 8412526040113757855906) (lf 12544200349672429617172) (lf 16712130793) (lf 15301640259))) (node (node (lf 7231862348606289805445) (lf 1387141674136125476) (lf 121510733455517) (lf 3457321)) (node (lf 46732801122323) (lf 1630403) (lf 1044961022799544484) (lf 3391845)) (node (lf 999887088878043286) (lf 14027432077) (lf 139104127590605) (lf 1695896)) (node (lf 10920940892388331929636) (lf 119311441748167) (lf 16846250171) (lf 16644751446))) (node (node (lf 110512261177481) (lf 16711590041) (lf 53332690034775) (lf 3359031)) (node (lf 117110136348821) (lf 125908377247941) (lf 9076870068535266164902) (lf 3482023)) (node (lf 12013838499) (lf 1712209) (lf 7449976937) (lf 125355600674856)) (node (lf 59927477755949) (lf 119311441764505) (lf 1139548160517701820) (lf 59927477755949))) (node (node (lf 148439304372230) (lf 1126002723126591642) (lf 12986944727638820388896) (lf 3424585)) (node (lf 14563877013) (lf 8486466157489704943750) (lf 136904835915977) (lf 3506557)) (node (lf 55528088969221) (lf 5839151123) (lf 1666398938913718322) (lf 2031802)) (node (lf 8707709976289488437388) (lf 1794139) (lf 3227907) (lf 8707709976289488437388)))) (node (node (node (lf 4630683653) (lf 3557187619) (lf 68725987057749) (lf 3178773)) (node (lf 14027202705) (lf 139100905906333) (lf 15772442787) (lf 3359067)) (node (lf 88521223397517) (lf 1794253) (lf 59930565189677) (lf 2031751)) (node (lf 2751782947) (lf 121510599237829) (lf 17249018073) (lf 116561655005256))) (node (node (lf 581639) (lf 1387141674136010772) (lf 123709890928797) (lf 3244331)) (node (lf 46732801122309) (lf 55530505183301) (lf 61029808365639) (lf 3539301)) (node (lf 158336117121040) (lf 15906611405) (lf 1135037413930598604) (lf 15302066276)) (node (lf 10920940892388331913224) (lf 9076798002144061571222) (lf 1711436586065690684) (lf 16644882534))) (node (node (lf 1155085) (lf 16711491737) (lf 12913153249393756520526) (lf 3506487)) (node (lf 5838659603) (lf 7822338331541218279556) (lf 57731273498697) (lf 3391859)) (node (lf 15235113123) (lf 6510223433) (lf 7315726417) (lf 12483657772)) (node (lf 97318390292645) (lf 136903762043033) (lf 1007711) (lf 97318390292645))) (node (node (lf 927837191354318982) (lf 68723570810909) (lf 8302034753247350751392) (lf 3195211)) (node (lf 1269787) (lf 44535120453641) (lf 128108474212521) (lf 3408255)) (node (lf 95119098552483) (lf 14698602707) (lf 2023603) (lf 1572943)) (node (lf 16040452267) (lf 14967087323) (lf 3326211) (lf 16040452267))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb61a5845e85930ab4164404f8072013a177c03f05dd0bb601f82ec85d700fc17540e1807603821b5c2b710750b7e15a82de80bb010402e405b8082016a1a7c34f06d50da61a7836c81db0d3c1b44043808603b2074c04301d106c60fe81b0835f01140d741ab808a06aa1a9c35308c90b8615a82e085c70ad4171455186aa15422a9c3550aa515561aa855488c70d4c23142f7856e0bda179c2b705e506b602281ac85eb0adc17a40eb808603aa0ffc1ff11a521be1a9886e8ff7010c3fd49178a96245624484c29227164c17884ce84e709cc03b4875885621d2488c221043e05cc2fb490f8af612e20d3c1a7040517d62fa8000921b158c2b485491217082c40749098f9e12aa36ec57309491ace37e86dc8927000424985ff0cce1aca483c1c704dd24162db826e920707240b04901867e0d040f948ff8b6e072c13748fd8e4a05d439f415d82ba163247dc45d101d23e6471838e91ef013447a42fb88de0bec1d948f580ee04f430986e90c5521d613f80bd10e923ce2a285668787068c2a584c6877b0ef42be83c291e3169c2e048ef8b260bc41e1461981ba012407e42738d9a1862136c2730b0a09b2476c5170b79212e20288eb024a01bc42548eb8806101413848e98b4e239e10e887485cb0ad417246c18dfa1b02472c0dd049518a611d8629036d238e2b88389094d238607283be91bf0dc41c8464f8b4e193a46ec40107fe0eea46dc33906660c4246cc21d0fc5235e1af856891ab01240dd48758472193e32788750b81234e28981d291a305fc0e381ee919f071c0b048cd820e049a2f9c6e90be60002413c0bd0279183e372860e8d2f209c34b468584721fac1c8431b8d0a0c6a465c17509d606fa452c48909c2223445284a49193145c2eb48c7843a092a462c361060d170e2b785730b86230e35d84a49183123c24887c8917f087430f48bd82ea213a451c2c1114518de11d8575072118a63148636917716fc401856889fb13f425b48b9842e084403f4647841a191c03b483989461aee41c86ba916f14842df46158c2a01da45ac489098122ce3e8823c915f160c45748b18b060e8c07b83a8915f121419883a2915b04cc08748ab89ee168a302c6050c6d22a607280b0914f0cd419985d88c6b1b9c31a46818d020c6a452c6b70c65228e24484a291430b0427484aa913f02f4210889c8727129c2b88392913b0f3c44e48258582209244ec2c1072d226e27d85a291330a5c2f385d8912f13d425a4683868604b22fec31b0bfa1a0a301c64f0ca2180c30286f30d76170c2b584a4912b0f7c40a4893851e072c0fa4891892a164c17884f309a921c62c784f710e1223e252856b0b7d223627081a3036d222e0d184e703751a4e21a888a83371bf43494197832e001c0cd461f84fa08da060c001018217cc374861e91170dec1d4429385261752444c49505a213cc25b4887831e0b7425b488588c20dfc1dd48838d1e21e2440c37b074521fe24b84b290fb03441d3487b8912129243cc5a70b7d21de34785be90eb1b9c37948738a16154c0ff826e90e30bc4420858709a921be099840b08c921b61b883b490d71f4411b48698ede05d43de4147828a051c3c348678de61a2e373868a90cb15bc2e0486385a212ca430c54b0ac519fe33f831a90bf071c13a485d819e112c1bc83a490b7083c03f48598522175242bc3e9019e03f242ac2d10755214e20f847690a31fac1c9484f843a08ea426c58b04e1212e117822d002921262a584c2908f1aec3028651047d211624a84b28c4b1bc4312484386760ce42e8484185e2164c1e0483f8b4e14b42df483d82b609da41dc58f0b220bda41cc6d70de920de16884b6906b0054419c2b5056e0c52418c6bb0dae1a32314c6050ca1182e30586288c871b5c321482f8ad212ac416c6d10d6f1bc435b482b86f60e92414c317062a0cc417248278c061aa23b9c58709321dcc1d3482586e20e4a403c81b10461cb2344c8070d11208e12d8742904309743ad481f8a72174a31ec6eb0c791e4e3c9801487df0fcc1f787b8903b206c3ad825d0e9d206e12f82590f1920661f983e90f651dce06280148d731b9c35c470b8ee61c2c00a425384ae094c3ad481787e60f743db48158b1e13c42d148138bc61bec35248118a8e203e03b831b0c2a1bac33f43998b0e0e6425b480987c62022406c5b51017112c2ea4809887a0e92356c6af0d591bbe37788078de21a9a402c3790781200e3ed86d090031bec36746c58dce1b12330c60b0cc11bee37e86fa8fff1b1437387008ffb16d42c646c18d82130a3fdc131015e03a23fcc4550bc51fde22585d68cb71b9c32d47f58e021fce37386968fe30dec2c647ef8346130a32ac60b0ca91fb61bc83ba8fd7182432947e9818a0df41d246dd8dba15da123c0d7048d1f9e261857304951f9620885bc8c3719cc300c0770c02186a3f1c16f046d1f8613e87df82f608da0d8c15b03611f760ba82368f430f7c3d0468f8f8a1bca304c6090d1d1f6e37886ee87070e0c2c647d9891205c40d184a509861f5e35a87d58dfa1b0232bc6fd0cad17e600080770bea1bac30a45f7800217e42fb47d3894a1f4632887cf8dae1aea3e6c21d04711f2e37886888f93000418d85f70dca1a023e3c43d0ba11f16301864e8c9b1bc432646478c261ba43234325864a00523e1c2d10745) (ReplayFast.packedGroup 6 0x109c47849e386be11d24f0c3c1077604d4074c0a901d11a26344847093bf12541908531139b24dc308c9cd0965019e03b861100cd2776344838e93af16b44eb49db86e20eca4ecc3790745275e2d7880e93ab126c2c649d3886a0e924e8c5af0bc5273e169887c90e70d94439493d82ea24f2497c413083a24ba4e6c03505bd272e1af84ef0acd272629285648fbb08743ee48ab8b6610d42ea475f8b1e0f9c455470b8e161d7a34dc4c10d921b1434d8701076615b44c949c78d721b4c43049c588420dc41c883b30f961a524e1c21d1383068c31449bf8ee2097439549bd82f608fa4ddc4e50346152c12589a309851dd62f2877493730ce425d49b7887a17942ea4945928a264a4dac18503220c924d9c7d5098926c62c583a48c430fa41d340e184ee09bc143810c8003092c000862101c126be2c883d50fd926b616084ed113a20c425541d383fa074a4d5c17d0475241e1168906935308bc083827083a7056c0e949a78faa21224d2c21d0c51186e260861b05d5268e33c865c93430e944cfc03305c1260636a83390e11147e28f8980933b07440b04223844608942fa499b85a212dc2c383a69003178c4008562933321e44018564932f0a541554995931214b43e786f50b7d264e22d85e2932316fc4018562931f14840ba898d8b7e262e34782369283066c37d83b31282178a4c4c52d1275261e2c784d5099e261610081aa8eeb16443ba48bb8a52082445d4813902611ba408c5690aca0d941ae8810930719dc3794981891624ea4bfc571098925f6340848d0bed25ee21489798a4e16f2158c2b1055a0e3a4bbc347069a158a0b4c48d02d125d624a84f30969151e2a384c082cb05940cf81b692e7126425c495b80de00da0a8c1bf02a206f23d4c95112b6148c336436b8f520daa3cac5b30b621cdc004879492e316c42d988fe92df08243b0416982d212923cac7370b6216cc3ca496d827611da494c56912520d9430a496b882611c24b4c347069a159a4b3c2b9057616324b2c347069611d24b1c35d083a11ba498c59309e624c24b0c5390bad257e1b9841308b20ff24aec34d0696178a494c5690aca0d74494495b92a212ac162866c92b3185c38049578d3e19424aac45512a7152c2f149518a32122c252494f86e6104c1c8494d8a9214642b2494b859a13cc259494986ae0d124a3c4a5036e121c0ce84d0928b20042b249438b6214c42eb436b80120daa47fc78111fd25061738545099d24fe33c8650927b122427084a4927705c425248af8b2222ba49cc6ad0db124de24a84f1096924d626784d5126708042a9493185e2125444884cf0402154c0d5850b02a612d2497c0b7017e1f22496c29902591fd62f187f5076520be104852506be20ba495c413083a0c6a1acc36106b2246a494c5490cd9249e2fd867105d9249633b86d29247068c24484c492430f6c44d491f89da0b041c9491d805a04b2425c4f709a11e4e00487928f371eb4425879a923711644074061840e01840ee46a38f520a5c42586a292330dd41c848ff80260044004866691a700b433f477587b2168a385c7750e15230629288a0915f13dc1ed85a29127119c2f7470b90961c2a439c35d101d21c622a82e70779212e2ea85d90b6216cc29e80088fb3163c455479b8baa17642d885b30a7a1e4a3cac01300221a82385c5d50bb216c42d9853d0026004438546a38baa17642d885b30a7a0dae009836a86db1a8c1b647938026004433f47918bce17943c3477b8a9614943ec4731841215a238dc6350da50bbe1a4861b05dd1c6627884950e2f12dc25a833b05bd1c560b881be815f04c405780428e230a3403681ee8e13160c1d2453f85ba00d429f81f68dfb071c48280128de308bc47f80108dd708bc4758449020e00442db8270881f16e420746e9877a0efc2c982f48dcf08bc11683228dcb087c11085f68dc71b8448081f3067a0ea2370c33f06760ea236fc2850422085c36b40e3845e0df4071810b01611b5e03f810504d91b562c183a689af162c1d444d389a615ec26b436b80220daa366c2b507511b1e3c081cb00121e040e381cb0022199a357c28d1095005638d80148d431c24357467f8e3e1a82333c70f0cfd0dae38c879286a31c5433343298e2e0ca215bc047056d06c61a8836a808b01140d842f786a20bda179c35105e50bd61a882f485df0d2417742ed86920bb2175c34905d50bbe15782ee85db0abc17642eb855e0baa194c7110651004e009832880130024194401180220ca200ac79500291abe39880148d431e6c00a467f8ef60052333c79100290c8e1918014856f0adc00a42b98572005218ec31d00290ad615a801485770aec00a45ff8cce17fa332c6670cc9000636680008ce31b94338466d8dd619fa2fac6eb0be919a6375866c80ef1ba403b463b8cd218ea322c6690c89185e37386168cef1b9c33b46138de2184a053c6af014d008635780208d371abc34d467b8d5e19ea34fc6d70da919e636b86c68c3b1b5c33c43fd8dfa0ff22bbc6e30aed185e37085768c271b7c2bb43fd8d3e0ff2303c6a107f9029e30e80a680ef184c03b45fb8c2e01da010c607004100062fd80008bff17fc00042fb879a0bea425c323109520ce15988c086ab0d54439477385761dca414c83310511f6627087d8907710ec457446587b621c222fc5351125)) (q (ReplayFast.packedGroup 6 0x1cfc39c872f09d6107c40185bd0dda1bcc37d86b912a229442f140f9919e0a6c0ac818302fe0a34006800710be071c53182e303d228ac53884f709a2135428582f10026240419a826107e6299c07c80f5025929c6467829b14de058c0c182e30a2e1d9c396828d0f061df42d388a10d7e1ae432a86f3117a16f40598411083e051c0964949851a0034003885f0df90b8e0e3800d119e0a340f986df040a0a6c003885f14c605640b18a6f120e1bf42d385b714e2134427b82e309b614843c1877d11421ae437986d30b7a15a4208894894df0034003885f14de296c3e08a7704ba1d1253bc00d000e217c5378a5b0f1d29be146800d038e233c0f986df14de1e3a53ac7eb117929ce2db855294e307ec2a94a6f851a071c2da822d04dd29b6067874291a3112409648cf801a001c42f828d00e61bf242dc1a5119d0a6e4c081c7001a001c42f828d0dfa09b4039810505361d6c371c00d11a2085442d429b838e0a34483800d000e217c37e858313020a6c37186df0f190a6e4c0822d0536033c535c1b304c929a63de85210f81299e18c831309ee0bda531c1850f7607d24c0c22d038e0a3453183eb130229962c1826e94c70a34006800710be1bf448381c704da160c08289810e5a22e4371811d14c3167c15547578f4613a43ab47bb8a661eea52fc58d06aa13641bc82f294bb1e1c3be869b0f15296e29e853500250a6e0c1829a8f7714ec00947598eb213ac27287ba8eb31d5c26e87589303071c006800710be0a3448386fd04da26042248073020a033c1d1833b03e622e439647a389d613bc3d1471182a6056c0d487110dad29661ef83f305e5295e2e9833f0ba9231602688c48127049c095809300e9295605c86e4825f0d4c03c812f00ba03f242fc28d021216e4373885e94a70f9c3e14a518416246a527c2c10a7d262e4c58878907f1f1441f4a4d910608fa50bc5b7141b073c1374a078c7606fa4fec7cb0c6d27a62dc810904e12736288890480d30524034812c91c30e04470499d82e6059c2fb48cf845a12740bf88ce8e2b13b438a482f82ea122410e81a30496196432e86b70c0a19e441784a692ef138424481a3117a24fc2624969884202f41b883c90d09103e084840e92bb161c259494b8b1e2732183c20b060d14fe0b8853e86b30b641ac434d893e252a17dc41f0b4e170437686fb13260f240cd837108b60ecc379868b071e1bdc35682fb10da0d3401d847108de02342fd86710a960bb2407c95d101d24364bb890c902325a4408496592ca285a417c4e713f90c1e27783068a7f13bc4174359805e14fa1a5c34b06b121ce1a689e8868f0d1c43944578696115a4afc03d140d23ee1a588fa92370d2c48d487b89ca21ea2f9c2ad0be51b5e14386d68dfb08b437e48a389e6283226fc4df1145252e116899c924316bc4af4793892a252a177c03f05dd19ce2c8892083631eb43c940e3818a038a023c04703610bde02382f685eb011c17a454786e60dd42ff867306360bac2a34a4b8c7606da524c57b09f620da523c1cb04e9291604c805a8bf30b441d343458a6a174a0f2c04d009617e20f1c331069d04c63d983790f6d04360358005006a009c0f181df03ca09c4050834502420432070c27702620382521c53903ed290606a867e861f0f1418783be8ec716c429885d28d831b0435246a38d461d8a4e3c525138e28ea4e6c495099e24d4190850b13990bce02382f282731ab409c845b13c528fe14c844d0bb128f62c583ba947705ec29287048d37138c2a5869a947312740d284d086c30d8423a4a37851a041c0954a3580660b7a519c5a70bc528c61d383a506720b82517c52910f1200e290841f0aca200c2de494589ba152c4a24a2d866a0da22acc3c9083e116c2d386f30d521c042de846f0ab2264a515c33b05c928a63c185e70f6920fe379883e8e0b122426e84a48abb169c22d8705132615742ad86ee8e0b1bfc38287db0d5a16f42b0846e944f14842d385bd0a961bb43ea848909ba130a512c4d1061e1362511c0cf07d20eaa510c6f50d3e1bb437d84dd0a96218423585e28dbb1ae436e823c943f00140078198943b02f439c49dd84fe1e3a3fac9dd08dd1a6e17483cd08b61a6c2b585710fe9286e3d685310a6e1e4a4ffc01300220024194823112cd0a6e14d824692fb15c4251486586be11ba28ec48b12f9106e20d89fe843f09fc11f8237016a02e42b7821f10ca17dc2df841b085a147250cc113022e11da335c41708b211ba2f9c5f30cd60b2250bc477011e17ea50ac0b50471284e05a85f4942305d42554a0f8292283a3bbc9bf0eed283e0a1807e941b125444889851225022e045808708e925fe4bf83b294170de41ea83a49413148443c4a07833e17e24fbc23913ee1702502c3ff06a5088e111824a940705d44524a018afa0e9a4ffc5ab0b8127f60d1888b05fa13124fdc521095527e62d385bd100621824d9c6ed0ae226ca4f3c9e708dd115e22b880e93ef02cc20883a493eb1b7411b487b8a4205d443d49f38ad616f228ec51d0d0127c61ab831093df13ac0ba81b693db08842fa49eb857a0ea22d4c51b0b5216fa4f4c549101d24961af84e310c1244611c8911047d0c1e0268363060e24942b347ff8ffe131a183c4e305d20c1a377c5bd0dde11ba4f3c697076522d626e854b1169245e26e891693cb) (ReplayFast.packedGroup 6 0x131c47a86150a9a0cb2447c68d0ad6223a38cc495130e135400381530e312abe29c892686970d2c1814aad858e129a058c38101612aae5188035074d256e16a819112b52aa61e487b289871f5437d84c30ad6254a553c0d10ccd2a5602c82d109fe0c52515c0d10cfd27ee38489fa8fa715bc2b587d293ff125c28a49958f1e1d844c689948ac3145c2b089ff105928564ea83a50dfb10d45154055820a0152103c6fd04422852045c2070115276e24484e1131125ae22c896a938b02f44e246cd85721b32497c35f13cd249e2da8a948283023447a408b811606fa02ac141024901060208054923f10e409348df884202f446f436182760d8237ec99d0df90cb6238832d082619b247cc45b13b50d261a489268dfb1bf411b448b85821adc3e581750915227622680710259122e253889d123e122c246892e913b0b0435b87cb11f22272552c5b50ba5252e278894a81f703ec09649d58b622752058c10701612a8e2238a98903f0a5c40f4a998012004c54c48c38a2e14e44b7856890fb0b7443e452b8a5601940ee45bf918616fa550c2dd153f064425c4a9d8a7a1e52543ca870e95256e065895a953714ec29981b090bb0f5c42e4a9980221a8254bc411084e282c0678746952b0a3c2e94a9381962a46061867e951b0eb420f87b302620f5c546405580aa01fa232c3df05e2119426984d501ca03c424d849d106a0c5c18a8553059e2a3e03d8368951b104421383a5019e1d2a545c0c30ccd296e52d86f89483031c5204a898a6a06c2438c0dd10e12a1e21c844d03612a1629884b8802b111c00a4a8394f612da540c29104e129fe15e8844802b00440048013002929f6004819494f70b7416b8a798652004400982b485b3112416c4a778baa295c21a81b094e3027c11b4a6f85a60eaa3d7c01306a11d263d784450e91283e05982bd141d298e0a981aa94b719543f14a558a6e23fa515c44711fd283e20883aa900b037440249ff882211ca4fdc3ab12bb12b42e8418385a2257452940978306025a4fcc18314b51eee0c187ba9303060c4c049dd8306298a14dc1830535269e0c189fe933f060c507400983060022008c18300211bae0c186ea8de3060c37848b9830622e236fc1830dbd1b5e0c186d68027060c009407f830601fa3e9c7d3046d266603981ef120200c4096498d8f1e09f43b042db8a760b6a16cc0d505b20eaa16dc19105b612ea4b6c9dd0e8d2036148880c92930e8c01983a4919f10d422381b0914b0e8c1d28843133d223e3e784a290cf0a3c416485f88121632327c64f046d216e2d885b30361212e27584a4865b11c41968474905b16d42eb47e589be1eb641685628f031adc51d476d86ca25b23b5c27b0f99199633282828e9b0d7c271841f13f1171629385c48307060c3d6473780de04aa216c527085a171208bc1a3122d044e08b811308e11c4613d87e28dfb295411f46e3830e064c1be82b88d1f152c27282090a5226622ffc2c10a420e3c43385bc8b4b056c0d5438782de08fa19ac04f0c1e17ea195c16f04fa08744c6421982ea06ea052c0a5049506be0ba886b1279060e3c0825d0e6d056651d817b10d503d645084e90d721b4c1af8562814f13dc489409b84a61c9204bc0f5012e029c3b380f50136029c066c2570e59026e07a80a710b612744a488cf038e0a3411681af030607bc0fa8159067e026c09680cd04cd06be07a80970edd05fe003800f01de036a07ac949064205fc2a881c7051a233c00686df03de060c0a9894903e60cd4480829b000e003c10186d7141e028409680f501b505fe0bf828d038e233c13681050dc61d3a0bfc1b3051a071c467822d02fe060c0f781af02c2160413741af83f206ba0bfc28d001a001c42f81c7119e298c0bf828d001a001c42f81c7119e298c10c81f30a2e06cc3ac87890f161c1424481a3134e1ad210cc28d001a001c42f81c7119e298c537820504321e243c58521140508663b5876d0a4222920bfc28d02c607bc36f878902ea1d9a0acc1ef02c207e410c4097814e0a34006800710be071c4678a6302b2025c0ba878881f3220c3ee409f8ca21f143e786f3111d025e0ac80a7051a0034003885f038e233c5318789012e08140f780f90f19025e146800d000e217c0e388cf14c6029c3c4815909d629bc290821d05361e0c42d849d0b7608b43c680f903de07d40b08a2b033a07e44f78629043218cc059809b012e027c35b812d11420cfc227877d07da13dc18c40f982a6029c2c780f882b3029c42d874e814f071c467828d001a001c14d8a6f10b61b7c0f781830b4e05640b181f30a2e003c19580a70e9a1d6c12e884f01b61f1409686f30fc9029e19581c7119e0a34006800710be298c14d8a6f0dbe07bc0c185a702b2058c0f9851702fe1dbc0a7884f043a1ef43d987990e3a1eac32586530ca21f1427586fb0c0a1f3c379897b12a227ec2de8387058e104420c8129063603fc2ff80a7101e082c12489ee82ff0cac0e388cf051a0034003829b14de1b7c0f781830b4e05640b181f30a2e003c12e80db025a10440bf884f0e510cae0e388cf051a0034003885f0dbe0564059812d12021bf2171c58f109505fe34785bc82b30a34006800710be071c36f885b119e298c14d871114de052c0a28a0f0406241c37e85450b4a0cac39e872503de058c0f985170e0e))) (q (q (ReplayFast.packedGroup 6 0x26ba071c59106f21d3c50583a7086a111c47f834d025e1e24206866701c60d4c470440d857a273c01a802f0efa117c29f8760825f0de443e82d10cce039409788e0869b127c04e429b84f20a3c2a640b18f1e169c10e877106f21e3c06783a5074e27dc2088449086e09e44c685bd0d8e02c428b834c816302c414d8666869b01bc01a81f485b317bc40a42cf85360a342c5858306f60df415c826f05b2072c004424985c6297a11ac33b0a81050624e809d845a1ff203bc78f0ec2263452d85c0808b01143c787830f1a0bfc2f78ab1083e169c3a7870d0ef21dfc10e887500ee1e1422d83c906e20bec2ac855d0c6e050431a868b0fe61bec353839110da28cc3ed8235049216f42ab81b680ef169c10e8875083e1c343bc877f00ee115422c85e1013a1e240ba84eb0a42200c2de820b0de6185435c87a8813b164410e841f0b4e1c343bf88150ce61e2c17a877d03460ef41dd83cf01ba0dbc12589bb0cb21f2c3ed8391123225ec05f883280ef107c2d3870d0efe01dc3c4817509d614842de86f90de61bdc32a86b90d5a22f4255838b028101de2c888150ce6168c3c5877d09b6068c36040458f0601143c283c908b61e343b882570ece1d3c17f80770f1602743c482cf05f20d3405e8a7511bd0d3627581750ee201dc1e485b50e1a1de43bf874705220d34208841d0826175c28b86850d2a1b4447c892904160d221a6c3c908b618dc0a0819b0d6221b447c863b04920d2410581b6859f1d3c27587830f0a0f2438687790efe1df4179835f0582122c34886750d4e0c2447b89e2813b163c3c1878506e20f243a782570ece16d438687790efe125418b811905ce27141d9874703360a444d48637013a104415b89430bae08b429b858d1502103447f411989e212542c78153126a14c449b40778792116c2da870d0ef21dfc0d184e50986192c34386a50d6a1b3c31b88df12c61044209874714b20a443c485d712c2145c4b78928808b1e0c3c6877104ae1d9c10e874f0e1e0bfc2c8807708aa11642f085df11c20b3c3be81190f161394022878902ea045c24486cb0d8619e42bb86550d6e238c45e40458f1613940d184550b221dc412b8767043a1c343bc877f09f601143a380bd08d6108426382e7069911ae05e8455043a1b2c36186c90faa1954330860b0f961ab4367884f049602140b180dd08d60efc461858709690d361de83bb01ba03c41b7824b062a196415e87cb072901163c581a311c216d438782910ac20ef41dd8a3d01e20dfc1378315008a0b3416a82b511fe05541a6456189ca0b9c4148465898e1d844b78a4b0d950b3e22c84550f061dc43a7870d0ef21dfc17c83cf09de0d7c167878b08ca1e24278871905ce187435586270ca21a34042874710521d844b7816f1396213c36d86d3017e02dc31d8677036e23144af42cf89de0f3c17c821d0ee21c343bc877f097a068c17a83bd01ba20bc12587890cb2197432f86250c9a1f2c34f86ad139602144b78747012e188c3334077875a1e0c3c6877104ae1d9c3a7870f0e1a1de43bf82ff00ee1e2c08c877d079e13bc2b08411084210742098747052220b428b890d0da21b4c36c848b0cee1ab43c489e30b321c6208cc5b509ee24c408c82f1059e03c402988ef108221bc2c58381107a0ae22b0c7830e9e1c343bc877f05f20f3c277835f145a1a9c355848b123a1e2203bc5b50e1a1de43bf81a30a9613943f2877d0986192c35286cf0ffe21842b3851712de082c14789070bf601dc3158a67104e1582533c70d0ef2213c45e8163133a1e2405184fb0cce0b5425d47ff8a960d941ae85fb13ae19c44a982eb0ffd18de35286870c9611bc0a083650c6e17ea261c54b09851f96272854b0b6a0d7c360841108421d1c148882d0a2e299c3f2878894cf2584461876112de1b6c525c16f14951b061af83cf0a96204c516856b0d8128b61e78864923b13c438c82e70c3b13bc30e869f0606230c53f446586be13bc1e7845b09160b0423286750606082c1774919816e24621c1c22f0705122e1e7848a88cb0f3c2324829812e188c15b409d89e2125440a80cb05aa014c4228a67096e172c516809d12390c5e1798718859f20a418b8315000e0b3c54781aa951708bc0838a4700211a1632686b714b1188e2da829112c210e4226806f0322117c004446589d6122c160835f0cea1b441848567060601342a582ee8233164427b846482070dd43424085884202f431b83910c4617ec1ba813b020611dc0428118922b068c48a4a5982ea22f405b80bf071a1474253430d861a00da0bbc17715591cde065873692b7014c4ad4a3d8afe28f2058c0c30161005621a801485ff2a2c3c382ff078e1d1c3c683df07e629643c2845b0d222ac612b87668d231df43c1874f11be02f44e2869105d219543c588bd0e321e2231bc0bd0c6e0e441ba899c85ff0bfc545c3eb0f1924361af890c923f00bc17047198b1e13c438c414188e20504237469981962a2a058c22f01ca02c22ccc2e7118a23d22a6c7e30ec10bfe17f8786865b042448f415389aa133c0a9898485ff04441e3878d07be0fcc52c82570b3216843bf87790e1a1d3c3b387830f0a1df422d832d0f161c643c4817509da122c34a86330d4e21b447c82490376013417f88f508e90cb622d81a305d2139c47c86990336187433c86a5118a) (ReplayFast.packedGroup 6 0x263406381850ccd166e2c085b10b6629ec47f84470a6e1ea425985d90b361e32486c23d0d7224262b9884a91f3148404f48f78f1e148453848e98b1e045c3c548df863e0c9c2a048d58b6a1752418c3d513b1188e4188622919315f421e83a286930d241d947e78faa195c2a584e503461f9a461c21d10e921fe4eb85e286b31be432a88be830f22240c38193056d00de146806f006e0d640e581ee865b14cc196486f8316060a42cc53d151110761a28a76882702cc4f5438d883a104c1c68858894b27cc25248658b7a15ac425484386ae158a375c8430a6e21122e2c32900221baa2d5ca9b0ec910a621485c48b3316ac2cc48598a3a129a428c5b7148d20fe51b80730bdd15de19e85768c23184425a483d8016000c350482d87ce13ec416483387da10f44db85830b6216cc417c94907460b2c53c482d85a20c54188809900b6009c012899a8ffb05043fe44f98b1e13e42d1477587aa17943ba843d13b21ea44ae439f873e21fa3d4c5830b6216cc3d448298a620daa3fec7fd045e0ada413c5b914f5040622d81008ea3138c27287509007200c1d2482581aa04b2401c3a31292031c15a47ff818a28aa10fc2d109fe20dc10f899a8fd71f943f4867e81a3034453747e585ba03441d547e1806a0ad23d7c5830b6e16e43d4ca7b0745073e02581ce8f2f0fc40a74757818e03543504737889210dc2f747118d361cea387c8fb07651c2e01f803d09891bae004801312cd189e54986268bc30b1429185e08dcb0dc41ca454786e2151a086c31f02191b8e1e488de8d830f2447c410d80f20432245c4ed09151476159851c8d7713744e34119851a0462348c4e112291a16273882e8cc313c44ef42ff853e0bfa1aac28f06a90d2601f83488cbf0fa44e745ef851a17ba00ac43d0029197617c87568b4b0cf448f41fd83fa169231bc571072918ae05b82210471189e096806f0cfd189625a87170a7614cc00446238796209230ec01100121eba028c0510141181e15682b3094517be54585b7002117864be83948bbf2a443a545cd89ce1d6a157c2af056613022ccc4190b8115de01782de88d7113423545618baa16d438544a985660ab425487968aaf053c396454d8a7a23fa235c5370bad1036226843911fd0ebe2da8858873b02a406d43558a6a072c0f8434d889a10e454c432d892e12d217fc44d05b314f42eb429b8c9a27f204ec221013909de372823684930b4444486e3074d087e0688772839f01344af4183892e2a120afc83f0fc1056e1bd89d2829f011412f878c825f26844ec4119821210e439b4103817e0b1c428807681c702fc16380770fd60e5a04ec0b7020501de05f89aa80cb0a4419640458f0e0bfc022874f0f1a01943c785a7013a095c3b3811900ee0e941d38411057a0b643c480b18a4213ac2de86bb142101de12b87670f1e08742d3870f05b21e240ba877100ee109c3a382cf131a263a03bc78f0b4e1c3c03b82cf12da193a04ec78d15621d3c3c581a300ca01143c682ff043a027405887850ee204641d382bd029e1e2443e80e282331e3c0678119084e1d1a071c78908b61e3c2d383a5074e104416880770efa0f3427382e901c625b447889b3125d038e4c0828d0dd6199a058c09d0f1e08743c58a9702320e9c07182bd0f1205d42708489094e1afc35c86550de608dc058896c823302cc067896d11d1038e2c88a0b074e0b4417a89af078204d4502409d8f1615f41bc878501c602743c440e38ee20dbc3c7821d0b4e1c3c38687790efe05d4270848902be265432586ed059e087c3a3409d8bde226c52e40658f1a2ac4032878d0e9e011417f8771013a163c0a080e3018a2a9a071c5b50b1e05040718789074a0e9c50a8435088e046447f40e390fa1254333822f0b19027617f80450f1a038c0328771043a1e143a7878b05ee068c09780b3018a0344333809d117a25dc325865702be0ebc125409d8f12126404e878b08b6139452e84c305a213ec5248631062a058c46a412f8e9e1e2c0d182ff008a038c032821d0f0a0e9c15e812f0f12053e0ba84e10912129c35a86570faa057c12583af124504be1d382d114b904661a6822f081a199a080c3cd09ce0ba44bf40658f1a2ac4022837d06f6160c2be836f0b16161c071878508b61e343a7838505fe1dc408c80b3019e03441cd839d0e8e199c0a7812f04ee1e2445e86510caa190c3e7869f00ca09bc2eb835502b60922032c4eb02ea1c343bc877f04f20a3c3b0896f0a4a0774494856909561f4c0328063082e181c080835f0be504be3c2878b05ee068c235878909ca130c52e86cf09f6060c4f888c282331dc410e837b0b06162c3c2874f02321e240ba846b0f1613ac09783ab057a073c147829b0ec219442928908839f175c19d89cd11fd04be10e837b0b0615f42c585870e9e1044223812f11fe194c35684c70efa1d7c27b85cd04de144c0e785a509a1131e22d83cd10c911ae3b8821d0b060dbc0af864b0d6a0a6c09788c91279057e27084890faa1acc2ee891482331e140af82f3023229720afc57d0b0e226c16884fb02be218a13bc4f1108a14c452a415f8b960eaa097c29b06f6160c2c5844b088e1d1c38887610d8e09ba071c0450f1a1d3c17f83790b22095c3b387710b6a038c05980c501a2199c116809d028212640af878b0f1209dc4bb886f05ce)) (q (ReplayFast.packedGroup 6 0x1b324b3c003133d252e00189b4928f000c4b346e780061b9a45cc00311710ad600182b48577000c15d432380060c8a41ac00310690c9600183248573000c15c46df80061b7a18ec00306391b5e00186d68dd3000c37446af80061aba3b9c0030ee501fe001807e83f307e40d544d3869e13c425b438784f60e1a0d2c1a509a5024e1488092821b000c1468333067e01bc0828121117226640fb81c504d609a4086807e92830f9c1d3474187a60eea145c28b11a90a8613f87cc8017107c27482c10a42002c2b68571054115ce2b98740830f061c3a046eb8dd61d023fec7fd0e8113e627c8740926f28e43a047d98fb21d02124c2490e8105060a0874082a7054c3a04317862e1d0249ac94b0e811c6638c874091df27543a040a7814e1d023acc8ef0e810b8e1718740897b12f43ac4931944a1d02489c9130e8122be49a8740908b21143a048a391461d02330c6610e811d7e3af8740912b25043a04891930e1d023c9c7930e81223e4ba8740911324dc3a04841928e1d0241ec9310e8120564578740834f069c3a047bf912a1d0238fc8890e8117fe44887408b2721043a0458f902a1d020d4c1a90e8113362668740834b06943a042f185e21d022a7c54f0e81127624e87408997132c3a044f189e21d022aac5930e8115462c7874089eb13d43a044f789ee1d02279c4f30e81136626c874089a7134c3a044d189a21d0226ac4d50e81133e26787408a0712f42a844c989921d0224dc4bd0aa9125624d8740869f12543a042f7897a0bda0d6c4bd03590bd625e82f4801b12f4281400b85820f3c20f85ff111e0e3a001c00d0006002c333800d107a097438f4337866e0d3a055c0ab06791e2e13e8a2e8e831efc3c58740806716243738033153d25fe1b2820b0ad1219637b86bd10c90d1614b83448cd71b8c34586a9098d0d861af866b098e116c212836110e621fa4bec3e91529258614b896081270424049492d8512235208ec11d02a9248e2d388c2922b16d414485e70ba923de0ea828f1072158236ec27f0db90986130823691d319543ee48c98e6e049a456c37907ae0e923c5c25d0f15225e2948730910b009c05046238c462302412c06f104920ee1468155025120e62f3897e8f8f250c16e869300111ea6067892c8eeb1eec4b946998a4213a425145e58f1e173e294832b8b4e0caa165c4490596288a073c0e701f916fe3b8898d012e1a641468097025a049c03781070ccd15ce24a8896829f22140a7455781ee03bc1e0433d881622b2172c02f067a0b92297c38101ca0f02075c0a901d514062c585c4898b087c27f8a95110e060415b44ad898a1d82194c3290026002400882b505720e8a232c57d0b890cbe29781dd065e12aa1cdca710fa615cc2df41bd809a082c0de42438486155c21e85e50f52174428085370a6212b42e7888111fd090e2ab88390efa24bc3a784ef08ce0e6c21e87750bca248c3d48785102a090c3e3878b0ece14e42a581a305d2119241cc8390b0e125c37e8a5290730b4443188370a62011437e83aa906714ec29988fe904f1d844b7854d82de06da273caaf0ec10ede1db82f282bf087413e815e898b14d42a641e585d2139c0d1821d046e192c32886570faa181412584c51116037c24881e4901322f432887cf0c0a13b40ba848912ee222c17e84a68dbb1f34130c7c504c1166e0558270895f16dc413439b8bca202421e857d13f6168a150c8390b79098637989e4848b025c39341eb83d6175211fc289154907ae21a8aa28333072c36f81f282ab0a344cf81c504d9027e0e8826e808b1e3404f878902aa091401880450e5a03140678667030a0a82022c72d03d6027c3c4819907d6011411f84b1095e23242d141eb813e1e240cc8155048a00c439680c5019e199c0c282a10bca01120d7c3e7105a011c44d409f83321d3c0aa8279048a1d9c01880b302c612840cb8a1f03d606bc0a7823f0f1e13ac04f423f87c6119c21e87910ba216c42d980f3107623fa04fc5a70a4222dc04f86dd0de506be13c87670166036411f829f0f8a1e3c3798a0882ab0e6c3be8155035e13ec3c641af82aa06bc0ab849907361df4431851704c2166c29885370a0223fc3c685950fe1098612287670166058c3c78915149906be0d7876102aa0e6c3be82450ece00c40ca8667018e1d1c13d878d131e1e3c4198556835f055412280310316061433380c504c105560aa819990361cb20aac78907361df41228767006202cc0b1874f0332287c275815502ae23dc11f864b0ca21f54302899b0f1a23a427b821d0f1606bc348855b111923de0ab8155048a23dc4be876687371e341cd89810f1e24544ca499b819e1cb24cac2450ece02cc0b1823f0f8a1bcc01888790a521d840c28667018a1cb24c7c0b3048a1d9c0b1823f0f8a1bcc0c58a2f0ec126061cd859b0a0223e64bf872c8a0317542e98a57086a14c447f439b85f209143b380310166058c3c484e9125e1d3c0cb8199143e05540ab89810b2e14042ce88f7117a25f447c878f131e0e6c223843513aa23fa4c7c5d90baa16cc4fc49818e9e13a447488f7819e0982474c7670166036407b821d117a192c3ea88e90b4625f447b897f8bca053a4bec96d0ee225762da826e925f097c39649238f2226dc1f185790b45247e1ea82f2923b02ac0568850922b09143b3803112da) (q (ReplayFast.packedGroup 6 0x104c508406580ca032c373422582660f7a0ddc499045a163200ec8650bb2160c2d882350745006600c801d0375029611280a4918f101c2ea4603880e180a2c9c37907a6164a047c5650ac6023c32348a58bd22192103c42d04fe106c10385a90d010c1615e830485a70b4c1d5489b88b225ac04688f48b270bc42c988490fd90f0e27283c291030d3c26788af02a6142c44447d7834621ec3eb8916909304d41a948278b4e15744a241a1834221223e1c1a3118d1efe47681528f4313c4422476587c6168a3b0c445075d1d5e21a85b306f622923a0c43511011c9e393876504ba1d82332c43d114918de1b883c908b6225230cc3ed0fb10936126875a8bfb0a5c52145ed892a14522eec8170f421e92284c45b0985078e3ff87b281330eac0f18079013203f43f488ad00850ed61be82b885a70df416982b886ef16d42f685d48637199418d40df86ee037c1da4471811a23d4238439b8df60e6c17689930cde16b4336439b8bba1acc1cd8508848b1cac39182450ead142628482ed0ce21a022cdc3e90f8515c6093802b025114b6056859a84a7094c396824d0e49023604684708227213c0898236897f0d3c25a439b8df6066c22d8571076615ac25f8992811b0234237436d8bfa0db20bbc52d0735042e1178271021601fa05dc0bb058e18dc0bb4121824205522e8c6e704e10e6e0bd839a8b4313c41a784d08433087410c86190495075e2b381d70ac515d621e85d089cf0fcc1f68718881b0f642d1426184fe09821f9c3ed07b20bca1efc40b06a50e7e1bd842f0f850e56203894308d600421c8c55506f21d021c3c3ed11350a7e14f878304860fac396429f8ece0a7c29c8761070a26541c8872d10360e1c3a784e5034625bc0b789a48723265414f8531017a1d1c20683af137d0e1e3c087bf062d0a7e203892f0e9e0e7c3c189950ba609e41ef858f09ca0e1c05e8747053e1d8446c81a30ca218144134387932a101c2e983870e8e0a444df4387873e26541ef858f080e17442088783125e1d3c08883870c96194c32886570c1218141f984fb0b2e1df417a84e70f0a23742d0844111fe15d41ca8391057a0c040c18163111515d61b785750ae20f04372c0dd137516862738785079e0e441b785750782068c47244e786e20f2c1c843f3880e174420885a30af616442598785057a1b921efc407073e26542e884110f0624bc3a783c70b420fcc2068747017a0e1c329860907220dc43c283df0e590e1e3a3838709ce1dc21f9c321092e18441f9872c873f101c121859f0b4217441cf86fc936b096c49749b38f06097439c49998882266239ac25d0e65022639a808886c31cd41b041e58e6a0792485c735121521fe39a887e871b1cd41c647c98e6a1f220e7c735039d26ae39a89d68a3b1cd428e48f58e6a23d2042c7350109151e39a85468c8f1cd4323492b8e6a24aa4afc73512bd019e39a80668c371cd430d49298e6a24a22fec7350bf919b639a866c86371cd418d46018e6a1802139c73504e5185639a86148d031cd434045fb8e6a17ea4d0c99f0edd003e002800f0329267e1278742933309743ca49958bce23e24c7c16f041227024c6c74f130f097439249818ece1dbc42fc25d0e51101e2da877684ab09743d94249802629f20c9c40710bd063612a878c825f0de409740d389e60f8406482d10e3e092418a8311031a064c0698a4492fb13cc1a788628e830bc43a04015802a219621e85d48f730fbc0a684848f531484432448b8e6a122a049c31f012501661f480588e9305143d441bd89de06f239ec3dd0f7100561f0801481a30fa406845ed887a1d22233c4670bd9114e233845288a3119c228444f88ce113a1fac46707e917c623385f086d3119c1b440ed88ce03b21a9c46706a5118e233846288ff11fc39e448389061cf2240c4810e791216242873c88c3118439e443388661cf2218c4310e7910be217873c829b053439e43d187a21cf223ec47d0e7911e623c873c887710ec39e444388861cf2220c4410e790d9e1b3873c887f10fc39e4445888a1cf223dc47b0e790f961f2873c887b10f439e43f187e21cf22f5c5eb0e790f661ec873c87c70f8c39e414b82961cf22f4c5e90e790f861f0873c927f01f403c86d6923f0cfc4dc491d8a62218a488c5370f2500562c185b10b6600523d5c55505e2135239ac7350f551dfe0c585728e6b1dfc39a43ed87da1cf247dc7dd127e1a423bfc25d0efd21de13e88768fbf09ec3ef48ed8ebe247c2d148c9843616342dc8776859f025c1678802918323ec2f1477385a20fa43b946df882223b207cc52101f1170e48e894b065909de488899d017e09da10fc2850dbe07ba10ac1df0dbd061e2e18186841f0854107807e831f041c464418186720ccc18c405985a2016410f897d0302063c17b883506f203141d3488d89320aea301c34f0b19061e301823c8193061c0648248905f05c446047b985e214ba39ec73d0f71005600a882e898b0fa4262478784f626f22a6c2090a991e061f987d88e7b1e1c12e873c81b31e0436140318062036219ac27f13c902260d1888d0432022419a497586f215542c6403389ae2732001c00300650476001811c9077000c41d4199800606620aac00302a91f8600187e0898b000c26248038006200a10fc003043d0b3e00182ce8493000c12446cd8006) (ReplayFast.packedGroup 6 0x7540ff46af8d5e1c9a22fc45f0e4d1ca644c872680db01b4393406b80d61c9a0f3c1e70e4d077e0ef872683c30784393421184221c9a0e5c1cb0e4d07260e487268a8707542a141ed83da1c9a0f4c1e90e4d14d629a87268a6714cc393454183aa1502037c06f0e4d071e0e387268427084c393419583aa06520fac1f50e4d07ce0f9872680e701cc393453b8a761c9a29ec53d0e4d065e0ea819683e307c439341f783ee1c9a29cc5390e4d0a3e147872683130624393419183221c9a10bc2170e4d0a5614a8726851b0a34393468d893e240a038c0d500e22342341c407103d036606c89168c5f0f5c31741c5838a1c9a317c37913b21fa44a482b4839b0a242da822d039a09ba2fdc42108b617ea02cc4ff00b107be0f7872682e705cc39341679172265a000c21d0002059c11b4173887e0b3a000c21d046e1f340b9800088eb161c32f87728033068c34881750d96195431d88bd00320222103c7750e4d04562378475022a23d2052c7db040d00060528000852f16d439541eb852e0d140f546238bce1cb230dc2091391110629287308527258439342478e861cb43c882470e7e186c31742478f2211041238727052e226454e85d4848f110412383e30e720f6439d83ed0e661e44149879510be05ec31180b3017a1c8c51f814b05321a0a149c73905261754394829902f61c8c50e86228883091c1f1873907da1ccc16083d90e760dc41e38791082211044cc838f068a1a3439387cf105e1f4612d8724848f1e4430d862f0e7e215c30c84f90e66094439488fd10c6111421e844113321c8c39c8345048e287445087270fa21e1a42bc85710c7245439548578f22186c317873f088a10f422089990e460d14393885710bf09443944857843a28740bd8a3b04f622ca317c8c70ec6110230dc2890e5511062188441153109ce2bc857f0af615444ba87b6827f09cc317813e82ab13942a5835f06ca0d7422d861b091e246a090c191097200bc2fe411d812e04844b38155023a0714083811f043e1f8426b8a65075120de2d8850b0ba520a612883d089cf139c2c747658bd61d922f7c1470ee216fc04b8433088617bc333434d869a1c8a412c4eb0f79063e04b8a41104a063c33f4827849e1e32406c431088206c2405c15f0f791fde10e82608fdb17a421887c7925a1dda3d8c8cf0b361d0a3cfc99f0f19187e29488770c3d06160c287268e9313bc3d346e189de1cca36fc0130012004415b46cd8e761ce409c84390e461a2613d896883c70c7c1a787b3103225f441b837b0a8617e40c281e28577127415d467d8b221e1232ec71b139517ee34486e28b9b12244ac89528317062c393456f8a42209a1d9c31d0646113a1cdc45b0df6066c4c980910ade15b41cd83b28b8f108c4bc4015851200522d9c08d0c29068624881a0881b16442064593953e1c9a2a3c55109e22202258c41f0b79088e30a895f044511ae29088d6850b0a1439343f584ba224a1e8c85f0ecd0e5628b852506ef249c39343758ce217ea194c58b0b060dfc1c0826f120e251c0e582db00110b86361811685970f241c742a98b361b7c4314267847e1dda123c5170a4a174c114c2970e4d069e24482c1058a151a06bc9710ae903461e887ec812311644e84075871e0dd41b987c88067069c3a181a70f1a0a6401987a501ae112c42e80cf0e92051416580d100ea024409380af10ad069e06b844b027223e44068770831b26843c6412b8056036a06bc0330e4e063406b879f0f661e0439c40d78f060a6406b87b102561dec3a9418d831a1e0a019c0330f6600cc4d9418d8bce1eca095c7b304b61e0a06bc407118e11ac2e98439105100ce06b8032821f13a4292822a81af0a64148877081270a7c3c4403381ae00cc4d085e7045100ce06b8329031a00cc20387f68067112c17c82290bce043c01987c7128604ac53d80930eed04ae22587c712861a4c1d4839500260ae2087c44b06760d0c37083ab0e92164a019c2f90452237c2f3844b0e4e150409583a9075615f41bc837d076e0fd43a48145024e00cc192807500f2027c0874033828a049c286850b11be145c0038033021e01f412c81ab09b21734393835f0eb608242b486db0c76068c2a6412b8a16144417c82290b8e179c22582bd0b4a0b84096812b0e9200140a18967055208940878a0d040615fc2c589b1033a1fec1af83c707ea0f1417382f5034e1974181867d0c7615343ad42298896231a0c6c0d7089629b409cc915137d03ee34f892481af266c06b87670652112c11480fb074a04e40c6422b82f612aa09cc971067617642cf85f081f70af422582f90e4e160c1bc837b0fee03ec3c285170f1216941e684e902f612ac09681390d7908a6225822881f711ac4a188fe81af112c06b80fb04530ea41d58583031b202c2cf878c81f7035c22582f9031a0ddc1238585136208a4115880b0d9a167c01780fb04cd0dde01a84070fee0cec25882e086530ca4203880b0f221e32194c44b022217a40a588a506ee160c2d885b310ca004c008832900120f8c33f48658896176445386e10686120c063833d0251164e1bc83f4813f16dc116809e893315541dd8a3d0b0e160c26c81fd04dd11a62348562802b17a400a44578aaa164a209c34f0e3e218c0b1851713150f861bc83d107490e7e1f0839e87bf115c1a44235917a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c079825d0ef21c3412b867d0ece0344174854b060e03ba079c25d04be16ec00382570e9e1d9c2f280f281af230c2cc80d70ee103be1b8854b0b4e087407740f384ae1d9c12f874f0e1a1de42a585a7043a230c2cc877101ae1e141b882e9060e03be1e186c30d8a1f6c309870112f6123c46040d7812e0a340a3814f0a5e20cc33380cb032201bc0fa812d019f110c36340938052169c2dd8007083e09743bc870d04ae1df43c488930ece0d7c1e7858f05ea152c34d825f10261e143a78455077a037432d40298076097412b8092800f01140148007007709743c7401d8d5a0d82003c0cf00760804276817509420be423483eb04ba1de438680070f2210f43ab80d70a2e12b401987750c56236400e85990c9619442e4819b0c0a190c3e786650e2a14ac030810f12a20dbc1bc82fd06021c3c3c240d7887a15d406b870911620cc4079400784ba033c0d9846900760be410084a1055a13b41f5835f0762001c179878508b60f3407781c9117a02cc0ad84ad0ee20ddc0b9859d0b1208b444841c984ba194c356877108de104443340ef8c5607242204007819e11a41f5803b04020be425082ad04ba0ec41af821d09da08cc42e83790b32001c374877101de1f7c4ab844081df08942348867051e111c21a86c704d9001e1bc825d09420be41f580ef01ca2aac5058a31074e1bf4003802f057a23bc29f845f04610ec617c82f50d36130434242ad87d615f42bc85510b2a09742368664840311a41f58029040100ee23483eb005200ec100c25d04010aa60d1862b0a9a18cc32688d884031e3c1218788807711a4014803b040209743af877c8403097441c878e8393255c46c417390ce0a3c22384350dfa1b1c4824115815e09b201dc0cf091208742a589bb00760062067c25d01a1011612b83d0805300a41f58468805316ec014825d04ae1e0c3b38045087e033c0a387e90b7e0e941d5882b13621c2415e81150f121f9453d825f076a1d3c2f288330f2a1a340e488890402126a08ac2570ece148450486f30d7203442758a10808b095c3b385bb12da01143c480f901a1011602280d184be1d3a022c77104ae1d9c2dd85e5036625b42cc81150e1a1de42d380a50cb21b0c37f80d10aa213c41a78547043a104c179817308f211841f0862f008a0e8a0b9c37910fa0efc47080ef056e0e9c25781ba81a3095c3b3895308aa03443e183b10785034633e87851102034208ac2570ece1c343bc85a70b76097c3a785e5022a03e43c4858f0ee205cc2cc80a50cb21b0c37f87c30786254c17383b108aa26bc3c241158ee205cc4b6402987ea00a4234403784fa05bc32740298b4e16ec12f82a90aa2163c3af825704ba168c3be87670e1a1e243a784db06be179410e852102ea03e43fc877112da1a9c36880cf08d6081410581150f0a0de41d38a31155600a401b411588b60f3408a42a984be169c156825704ba1d9c3c4874f09ca068c2b785a30af615f433e846d0552142628486ec8adf1c343bc859709f60bd43be869b0cb61306402878488db1df434d867c88d309743c143f58b760fd2156c54b0b4e148424484dd055a128c35a86b90df61bcc36985e308d216f2156c69909ba1224290854b0b4e0af4156874b0b7a289c37686f50dee288401e87d50df61a7c356856f0982178c048856310220bac236867112c91a6624485210b4e249436886b70fb61a642de82bd0e97104421383ab0e47033c2cc46218b320ed4401403781aa00da262c2950b31000637686f90cae195400040c585a21314062837d0c4118ae13d80330b31120e21f8598815702ac24142778fb609da0c3c27f085602f40c340a584fe1934052452b841205bc295414b82961666391874a84df0a144b981c7045a12bc1374429876a188213bc62b0b3210a42d482770d01196e2a585a7043a068c3f387c3137618c436786ed0cb6123c0de89cb0b8e1c04528887e8e8f1c6c0db47238e4609743a3488185ce0f0a43bc5eb0c311fe632686b70fb608ec5088a0f0b791eee155825d08cd1c9e0e581f28d5f169c3fc4683845e041c428812500e61abc0d84627812e2a4c4668626840f0614103449f883e193a00cc4e1003103ce07984848393127c0e4851487271df42f387a680eb25442558393094e148c1c6848d00e912d650583d508a60ce41d342d385a60e921a2c5b10689033612880cc88bb117444a43a38f7612d219dc33b067e0e8a2f7c6830e4d059e0b3872683d707ac393412182421c9a08ec11d0e4d07562f78726831f063c393401d83aa0072019c1d500650ca619487268bfb17f439342d985b21c9a437caa10e4d20fe41f8726859f0b3c39345c38b861c9a10fc21f0e4d083e1078726842b0854393424983aa0922007c1d5001d1dfe3bf8726868b0d14393486791ee1c9a001c0030e4d04360868726907720ec393419983321c9a419c8330e4d1a363468726883b10743934037806e1c9a42cc8590e4d1cde39b872690cb21bc393432d865a1c9a428c8510e4d218e55787268c4b189439346278c4e1c9a42fc8670e4d0bfe17f872686ab0d54393411982321c9a42bc95b0e4d025e04b872685b70b6c39347bb8f761c9a40fc9070e4d1e6e4ee872683a707540e9479592961c9a3bac1d512dd1b1e36387268de31bc4393477391721c9a398c79b0e4d1cae480872683ff) (ReplayFast.packedGroup 6 0x13ac4f786310c6a248436989288047001c3c68259005e014c003807d0522036403280cb113a00243c682270ede00140198385004616142bf85890eb605bc04385cb0412030c07e80dd01de045405787b70382049422d8aa900be034443687bd0d3a149432281da81df28f417382f10786268c3e140c38eb61e6440b845b01a21ef43bd80c30a8a14540fe893081a30b5425984db09e6068c26186310a99030e3bd80c2810f1d6c148822d044e16142bf85890ba61d8c41b82ab0a221ef40cb81f904da1dec09184d9061a1342017c0070f1a0964002807d0066001c3d283cf019603640328291113a00243c682270ede04443ad802f04d203bc35580870ec603d2043c16f08221c7406886db06be0824277863b08ee021c0df402f8196036403e8065052222740048007000a00cc2c4812504da00b40178511097203d652787bc81df1a7c3e78605044e1dbc3ad816f0f4a0a442c2857f04d203442e98763106e0aac28b87bd0a0a1e8c1028925108103462c285890b9614541af820909de23ca043c08711e901f600387c10b4e1e3400282590f82089c3b7821b0eb601c60b7861e8047001c00282270436034412c802300fa01c42f483ae80fb0344003822700460964002821b082211143b7875b006e1f02038c76f0eb61f0402ac16f004f169c30f402381a209640038005004e0154011821b0eb61f040b7827d093d008e00380cb01b2034412c8287000a08b42bf858900ca2274004822506a6118c092807d127e04d4011802d005e06ac28980fd03060ee426c875b0ef61ef202ac007044e1dba013c007044e1dbc002803301b2034412c8287000e086c3ad87c102de09f4112864f082215c2002c007051a01bc06580d9000a03bc07a853503320ddc09685f10889001614680cb00de0154002807f0232009c0c880d9025a04941348227021e162c21f865f00e22aac07683eb04c6085405040ef851a01bc065805501b20494002807f023204b4003802700de03bc3c6821502ce11f405040ef880a113c086878c800b0a3403780cb01b204b40928405000a002408680d0800b0364065828d00de049413480ef0a6a0012077c5850b1203bc28a4005844e0a34065806f00aa036409681250232001c0138269021e104410d851703d2142c101819d029e00140b3847b01fa03743e085a70b7a1bb432b824a829f001c3dd826282330a3403780cb01b20494134821f01a10016002878c821f083c0c481ee81eb161408c82ff001103ce29086510f8a1f3c379884b0ad612c2077c1fb03e50396501875c81b30514068c0070f1901161bc83d30bf100f6168839f040d00ee3c88618805309643ad400780762654022825d007600f43c08007005203443bc870d0f2e1df427c80930e9d03461f887910fb2095c27c83d104ba08743a7877d01ae03443bb40d782ea20bc35f87770caa08dc3ef82790b32111446a403d8eee00ec01e8791000e00a41ca80d101ae1afc32a825707a203941d780d881cb00a412b83d1000e111406cc599017a1e1a06bc4dd09121c140bd893b04a60f42068c79110ce0ddc218825d095900f62a5802909ba122401d800701a216b42d7877704ae0f444ca8395007a03640ba80d70d861f5435b86cf0c0e128c4308565058a0d9433686490419035e014854b01ad03662a584dd09121c1435a86b90faa1b4c38582af068e218201ec54b09ba28ec06c86bb0d6a00f43ea82af068d0346022854b01a21c0c33c80d784ba097c348874e81a3034412e870c81a3265406883950eed03462a5899301ae24f406840d789ba1ad435c87d50da622d4492886105d60d941ba40d18a96137424484df14761c1430384a302fa05b406886cf011d034626e84890faa22d40d382eb0d6627b4337403b8052001c12b83d1000a00ec2d3852109621bb437986f50faa1ae434f80d1091213742a58a3b10f61c2c430856506ca191a068c0070052001401d800b04ba1e5c44987d90ef9033e2f2874e81870f2422d84eb149e186c36786d907361ab44b14093891619d427583cf05820d7c184804d06061a9c04985490c020bbc49584c68127122c37f86d102ea03d44e580910a32010e291890a800b00ec0498007005214842d383f104ae0f4412f825d0e9e230c27587d701f2166413c8771028e075403785bf000a032c02a84110866110c2de80b111fe1bb437c82c1092a195c31d877d043213dc029819d01fa1eac02140938052095c1e8817b007609f41ac8a08805300a412e879680f724e42374029805209743c48093000e01ec449878f0b4e095c3b3825f0e9e230c2f2859910ae1dc41468097019e199c2db85b9018623fc221883e819f051c04b86670186041c117812704ea10cc0674093800e01ec3c785a709f6095c3b385a304be15e43a788c30bca16643b88857051a025c4d4866680f7095c14f405d88b60f242a586e30bf604ec343868b0df61aa44c98963135500a604980070052169c2dd838501a2097412b87890ece13c412f8935069e1d3c17985e5118616640a380ef1066189406b87a1030a064403d87e100ba039406180fc81df0dfc2308433081e1dc206bc34f09e2154441986250c22298c19085530b410346014809301a209743c440d185ea16ec00380ef01a20f2c12e82570cfa1e143b3825f0e9e17942d380d681df09743be40d185ea)) (q (ReplayFast.packedGroup 6 0x1d6a14ec457053a0e420afc28d02be260214ec0690816049a10bc11f04d908463ed86b70949042e26282170ee60844082810b053a0492179c2cf10461c9205dc1a3091208742758175117a18a432586510faa1f3c348855b109500fe21080bd09c222f440489770ca6194401f86090c0a1f3c05d808885b301f41b5426f828609ba167c25910410b2e0f685d485771a4c26b846507510ace19282ad845e081a14fc0cb0bbd039e1ee80e6853b01bc33f40a18d3e065a020c07f00820282055c1fb012e02ac094429994ae269a14ac14b03d20aaa149c14b098a0aaa0c3c17509d614840c34291819a1e7a123c2470e890a3e039812883c7078c2ea40d3815a1e32036c0d3024a09c41a0806f0dce113a035c06d012e04940848107089e1cac03581c70765078608281e083cf14342858912839f042409481e704d906fe0e781be848707ec121428d8f7a001c39f428783a201cc04b4279820e049213bc271020a01fa137c14900fd098e069810504e1097e3de84e90f4901ae035833f066622140fb4257800e1f020c9c3790cbe115c1c881470aaa1b9c15d819284a70e8451a41ff8f8a1ae44fa41d383a607fc268415d893a0572125c8ad0f6d090e0ea85d883c304a40f0826c848305d44358a10844f01a44154057862a0c4402b8368811f152c37a869f011d0896069881e843f18143e7884084370e9c55585a508bd085642483c0841f1eb425541bd86be0f3c20f81a30e9a152c2d385270a36204c48d8a510cba06f2106c3d9077a152c3574207820e2142102c371059508064ca87d88223044422841fd8222114a092c1250b3104a60948598824f049c2cc41fb888a16620fcc4430b3107be21985988287050c2cc406d80da1662037c06f0b31032e065859881ab03542cc4149829216620a2c1450b3107b6225859883d30a1c2cc41e3853a16620eac2990b31031e063859880e701cc2cc41d1889216620e4c44d0b31042608485988247048c2cc4105820a166208fc11f0b31041e0838598835705d43fc4113843a044a044c1750111069e1598492824314e409041a5830a09ba0ccc27b0a55065e2758440831f13ac30d4189830a0e8a0bbc27d02ed05f6351878282e716e41c140d18b6e03420b6c04711d9059e24b891c823b16c408e414f880e0a4a0a3c5550e7904d60668826825b025419b411d8a6227fa077c4e50f66260405e80ee818b11d40624119831613f208ac64d04ed043e0e5826c821b111c16c40ef843a263a069c28d0b3103460e585ec81871b8c44f85dc815f0dec1f2842f074900be20f8411085600bc2cc4097825a1662002c005104a0014003803189d61cfa002c0050062001c37040878bd61032018c10d000b021c3a1808700621ecc3c684e5069e06cc05780ef1302030c2cc809712220a6400285e9088a231a002c29908b61ddc0028407135227a44ae81b1143607440e580d10cfd030e1b882f9018624443bb8289021e1a5435380d30792116c210876d0691034e06180d30bd21d8c21881b0812f051410e87c100aa0a5442b8777012e189c54986830cfd043e05e864d0f961dac37185e910c503be043882681a7030c067c5e90f8d030e49187c0815f20f43db4087810e02b6003872c810f021c01889b2810f06cc272883d10ee1544003834f006209444c0873b010e1d144ca85ef1222163c2a3830b043a1e8436685310dbd021e20f85a709b60f2422d86370d4a1bb4237855f096100c62728030806723a437c4031815e00c404384db09d61ef44be80330b06143c3a1897d070a0fa40f1833b036100ce057808709d61ef4061897d0a2e00c43e0878d006616ac3a1824f01dd00ce4be871f069e0c7c193837b0a8616340c886e70eed00c606180af010e0e1426d84eb0f7a0b441a7871f12fa101c48e85391436233c019837b0d26166c2c680ad048200c2061c0af010e136c27280c3104903262cc8295130221a407a811d0eed030e38f897d02c6145c06480d3073e286c2d580c30f8103262be857b0f1a03243e0891d0f6103264be871f133e145c0b1898101861fdc2d581ed0b321ddc21b8109107502be04381b3000e02bc0238551105a12f2057c4db010e0f9c2d180070366139427580af04a2179c4c0873f0192173c3a240c985a220b41a7871f12fa06140c8853b0a660ed415b86df14a6250405684030fe102be00383e70f12090c41680c912fa224c3b3839f019e20ca043c4db015e04342a880870eca13bc3be40878f46021c057810d0aa20d3c2d385bb09b606cc277877d04a2151c3b4821d11da0bcc151859f06f201c40878777022a166425a82610b86058c5414115859e025c39b844906a21874299886e821f0de43bb85b90b1a1b9c16e8191096d043627787a481eb1fdc2cc8295031e1dda077c32b1301036632a88d88187260413e8883117d021e05780870e9102be0d98750810f136c1a78087097e14c427787a50726154447688ae810f0d3c26d81b309de1e941c985510f7d01f621c859880d310dc2cc406585aa164a017c28d028e189a011c937034a15541794005845e08b400280070cfd001603e80070f1a00142f48760800b032c06c807d00ca0a4444e8009000e1e3438e8799044e1dbc00280330b0a008c1d789430bae01a409387bd0a2e142c28886d701fe09643ad8209005e06741528202805f) (q (ReplayFast.packedGroup 6 0x20320bbc0d30bd2006c142873082e3207407ec2470e86034c2f5801b01fa096c3bb816508221c940f781f9019a0f4410e828d02ea169c29080b102be1f5c2de82c5058e0b0405b838b0712154437687330e0e2a64359881509ee125428e845d0e7505960a581590525057e2d3828d0a4216f437c86f30caa1ae4484823a82b313140f087728273025c093807300de041c08481b101ae19fa081c2ad0cfd03f612385a70e86033446183d081f3041409440e5851a1f242fa894d04161852055c0d3003603941f2814d0156120c2628723016a1dda055c0e5000e022c00d80ab049e260413f80f9051903c613f87dc81cb0394073c29113010396045877701ca08cc0d9801b048a052c2628483016a0f8c13240e5848e09fc146808b01f2091a055c7c1045217a405540d78b6e207a05ac709044a025c1d5812700de041c15a40ab887a1cc2050c1c50405026e46e8095842a0eea030c01b0b5a0c6a027c1c905b1012603f81c504d9006e00d828d012a13ac02480d302ee20a200dc01b0136012200dc0d3009220a4146809509d605c4024852501420e14003801b06be065c0308744803702841c280950092006c06987a70e26013c0f681388143025414684eb02e21494050835f149e065c3da806180c21b4a050c04900361cd4069409b800e091a04ac0d30092096c4c34049831a202c02440638a9e080a024c0d300921f04031843d019d019e144877680c7034c4d0828d0a4a006c3d2835f04be025410485690da605c402487c1070a018631581fe8093006c3d2825f0e3a1e6414685250f6601242d38095105e1ae437986d312f616f444b818f08320d8c4394049831a1ecc04a87c1051a006c3d28a4f01a617a410e80d680771d6c01cc2590e85006e069828d00c6006c2d380e6803700ec050803b00720e14031801b05f2034c3af85e704a21c8402789808077018c01c80d30076096c3ae8015802a1dda01dc0d30072018c0338251051a1374244854b00360be4292898102f609ec51d86bb0d6a0d943ea86fb0e1622d41ba82eb0fa6264a01cc06300360a34292803b0b4e0a0445b86f90de61bd437b86450c761ae434f86ad013613dc2a880ab02e2082427588bb00c226240b4851f031e0764254832f09560d5c2438545057a0b8c267819d037200e4024831903860f1c1f9863d084e246c2d940ab8076169c03180d3051a096c055409b8b4e0a3400d8281116e1bcc35c806301a6276c51d898104b6026a01dc063000e1ce403180d31052006c031803b051a1dec292820909d613dc2a8827b02e202f407886d30aca15140b888d9043e194201dc0630036034c14680b504b61d7404d8753007626040bd827b147602f442340b580c6034c128806301a602d4003801b051a26040bd827b043a287411e865300f61824371825b0eba1d541ed8200816b006c05a8981019a018a05ac27b01c9018e3cf808b0e3a006c17c898100c60e14027c27b051a13ac10481710a4a236410e804f03fe090432880b9016a1904302819902ca17ca031c01b1302022c17c87b3017a013e146852502e209ec10480f10c82077403181d900c213ac46c821d0c5219440cf86050f9e232c28f81c30c7e183c02740f18f8a2432072c21d02b20a32055c09b01ca260200dc01b0b4e0a3406980ab01cf20a4072c17b04fa0d6445b40ab80360a3406980ab134209f407c40ab8036034c126815e8037034c00d80ab01ce20a4069825b10ee0a343ae82090a4a0392073c3ed0bd6052c0ea81fb048612142ea83670b621502055c0d30036052c3e081d50bd207ec121809501ce078c145885b06ce0d0c05540e781a607ec0ea8a6b01a617a43dc836710b61752050c77b051902563ad808d90361d0a029c91303ce24cc3d5401b81a6006c12880d3133e006e02980d3051a006c003808d0ef61d7c2f38744811b014c069801b13020be414680670d76152c24484dd14760d941ae86b50faa1bec38588b5055e0dd4175845b10fd019e3af825b0bce1d7200dc28d130205ec02983850a4a1c743e0862b0116082427581ff0da619040cb897f03ba0d74146821d0482006c033408b85e6034a029c0d300a60944069899f00a501ee12d875280a7260417c828d100e0c1c18482ff00a61d0c383872f0e8a1ce44ca8201102a0f1c03d873a80a7201c17c828d060e0c2417f8981000e1e6438e87c10f66014c3db8aa900f70dc422d8209051a05ec10e810300f602dc04688cb02ca17d4337860d05da013c3608697011502361b8845b051a18c4319863903361adc3568349071a023203dc17b117a192c329865103361ab4302808b0691014e146898105e20f740698007028a1ddc2da821d028e15540ea87b30e3a1e640bd817f012a104403e8a870a0e014c07380fd01420d4c06e80e3147a285c13b808100f61ad435e86570c122464111407b851a149425582bd058a0c4c48d835700f6065a029c3dd01e2014c1e0809f0571028610e83dd028a0a3429280e701fa0d4c06e8a3d142e09dc04080a104561ad435f86570caa22f403b80b70445028615e838b062622f41ab80a10ca102562da83dd05e2049c04b810502120b941a9875901e2175c1898343012a0da20bfc5b507ba155417880d303aa001c14f817f0aae08b40e6875906fe09dc03c83528613034c146877b05e50c1e27582ff931a) (ReplayFast.packedGroup 6 0x138405d81170a961b2c36186c911f6006431d86b70d5a0d7c44584a70602286200ec2911302034c00d8089003a001c2a880330bce08a4455834500860a5c14c40438036034c2f380070b6a07aa00ec7770e86022c1468291130202243e0802f0e3a05d400f80930f6e116c05387a5079a013437d8043016622f400e8652809b007c017864b0d4a044a021c02f0036034c04487c104520d7c2da841d051a13ac38e81750df6013426386a70d56018435b869f119e172c4a880d10a8a02442b180430acd018635386b70d62195400d828d10be145c42c837b00c10136017835f0036034c11485b5021a0a342758175003e1044212841710be145c29a804d05760af4439820e814f002c40c801b01a608a42da810d083a0a9440f87ff05a6056c46785cb0de2072c1aa88d303e5024e00d80d3045216d4086802f06f20f5c2aa8193028204bc3ff821b119d022614680d3003e00bc19a86f90caa03c4179401f81a6007c03bc799000e1cba03ac139050e01a40d8404f898a050c0a4877300fe071410b81f2803f013c00f807500ee1d1401785a7051a1c1c00d829113021d0c10e87d70a42137404785bd08220914505873b08b61a6c2e6873306de0f9c1d24077803e001c1488063005226043eb828c80eb002c3da828d052226043eb808a803f007c027c01b098a013c03a87430c460a5c1654075809e07b400d84c5028a1c8c00381390eed01862758234809f16ec005801b0f6628a40be8345009d007e179801f007f1c740038706803f006c14889810016018c1468175098a00bc3bb801f00ea051401f83c700c2001c3918273026203d43db8287013601a403b86de80eb169c00d82911302002c14687390e861cec12283d506f2282c1d38411057a02c201fc03f028a169c14681750036131401784eb0a420d7c0268061000e1c8c07a8287082201a405882110dde06c415f86ff08b2141c407403f828a006c262800b005e010400387230f4a0a743db401f8036002c031802f0522260414681750eee08742d384c508b600fc1e383cd00ea1ce43a18733048a1d7c275852103560a9c35386d1016a25fc208861511ea057c058866908e6007c1ae82c880eb006c262802f028a018403a80070e46074403481b100ef16dc06b846702fd00fe031802f05222604146845b0b4e13ac01f852106be1bbc4008415084615243368615009b0a34275802f041625fc02686db0c76232a03ac02f0036018400380c880c3002c12a403f851a13ac00d8291130208743bb84c5001600bc2d3852100c21ce43a18733048a1d7c1f382a7007e02d2030c061000e1e92030c5a700360a444c0821d001600bc1468819000e1ecc064803f8356104435384708063088405b823a80171ddc06980310016179c06683d100c202f40178421051a022c0ba825d072a26b401f88bd0e662054329873b0c121b8a031c2570e89018600d803101a6002c2f38345098a158412e834c801700c40058033800e1d12018c291130200c405e802f0842022c434871d0f320a3445e86530ca2182435687cf0d3e13ac4a885e1006616bc14684eb005e26ac48583470276159c2ed84728067002c3e0801b05222604017808b00621e6414680bd117a192c329860901a600fc27584210ca21f3c2f0886912a21ddc2da871d00661e9437187b705e215543a180c30d3e1ab437d822900c20a3427581b3005e203c48583470276159c239854508aa1262030c02f07ee11641b983fd012a03fc426403180361d0c069814500161f04114803108221ddc2da8225053e04e2018c02f070a002c04587990e3a006c148898100660a34275821d10d21f04069803115521edc030864d0d6e01dc45e8237016e0e2c03184a680c31e943a18145003608a414686c3022e051c3bb85b5044a0a7c33f8139021601bc54385350e4d00ce017828d09160b8404940318522260410e828d01c600bc005808b09d621a438e87c101a600cc11b86530ca21ab4302803080670a444c0821d051a038c017800b011613ac434871d0f3200cc3e586b70536246403a88e3058a02242d780608113002c146801b0c26018e24685f70cc60a0a019c2911302087414680e3005e002c04584eb0e3a1f0406986330d4e00c604484710f4a006c3a1802f08aa116c3db85dd028e15541788759077628f42c1837f10b21ddc42f80e103962a1a005c28d011600cc06683d102ea00bc20f85a700c600c4005852101621ccc2588211057a1bb437986d10d7221ec425855109ee121c31b873b07b6029c178854510860c42031c00700671d0c045802f083e169c2dd828d0f321c7409a8869130200cc13f8a6901e613ac05887a90962084416282c70d5a1bcc42786d10d7202dc1c5816911360392019c135130200bc20f85a7051a00cc2e0402f815600bc39c80ab005e010600387b2805f00bc00380fc805f006c07e81351302034c0a6828d0eee0a140b8886902ee05ec3e085a7005e061c0588a6909d61f5c0af82c1042202cc3d286590c6604e41f781f903de11f410c81b1033a16dc0e580d7021609b4082812300c601020c3c777003603f4069814d02ee05ec3e0802f026a05c443482851302057c059813903f207bc0d885b701ae05fe08582aa82f70a142f481fb0486073c42c417781fa04d40b88981051a061c00d80d30eee1f042f48177068a)))) (q (q (ReplayFast.packedGroup 6 0x1a1c1b2819b0691006600c878c806f260c2de4019852200e43ad8981043a006c3d987c1083e030401b87c100721d6c00d87b30b4e230c10e871d0eee02bc3d280c5003202543db401986be13bc1e785a7083e0dc422d85590aba185c3fa86ef13ce18d434582c30a360bf448c81510031025604a818503220a7c33f8381020e08bc45440958aaa051400d817b01960a7c07b8225045a071c0b085830b72133404a40cb898a04e403681e1089e01cc0fa81f7024a09ac0e3810a818b051400d817b018a032c14f80cd830a03c2062c4c5027201b4013844f030a06440398279063901b62dc810900d901de2aa83ad06be13bc1e785a71186107c4788115000219d4353819d00ee214a057c01b0f66107c3bb85a7118605ec17c8169015e1edc1b883c908b6156434587f3069208141b282bd0dde145c03040c180720992057c17b02d2056c4898141044a06a45394027831a113a009c18702d2101c0ea81970baa01f436f8013004d02ae0458116814700fc021407782f6135417388c511e900d61c0822f0331008e01a802280e3101c2eb8411056207241298507080e175c208801b02f60af42bb838f024a0dbc2b68105033209a428a85450a9e178c03f834b01020bba033c4070ba6006c0bd804d0aee0a940cf406383ba008a029c109039e01260a48143009100d60bd816900a5008e2aa817b02d20bc40a981708037008c003801b00c600d421e80cf0f19018e4138022806b01c43d2801b130201dc1c2862b080e1e3403380c300c61d6c01a87b70eee0a242eb8411098e03643584067803601c44c0878d0f4a0d7c3cc8077080e10d401a87b700c61d6c0028209014615a428b80670bad028e104816f079a116c36786db033618ec06f81bf0a99018e031878c806b006c01a877680e3008c06280770036008c01983e902d2057c0c381670e82092201ac02302f60f5c2aa8379006a038403840778f1a1ddc00d814f088e10d40f3822902f607640d286f10cfd01c6011817b07ae15543fe809480c70964011403586f605cc0d780e10645009e0bd84d5130a133a00dc7990035008e0698023080e1d0c2a8812f02f6096c2f385a302da054c44884d501c60572011c743019a0f44056821d0e8a169c013825b0e4a01c404580a70eee2a642dc8022804f1d0c066874507a2087409d8163004e1d0c0e18077027600d40b1812f0aa2033405687650e8a0f440bd825b030a054c350816d0fee167c15180c70eee089c37840238046096c2a8812f02f60a1440f8891056e05cc36f402380c60644091401d809a0e9c36a80a70a01006e06987c10e86008c073821d00360154014401b87ca087400d827f003a058c0c2864f082203d200ec27f003a02cc3ff82a10f8a1bcc43c8517034a1dda00ec17b015e078408681d9009a03443bb828501ae0074117867e80370f943918483028e006a011c74301ce087401181630fee009c3918145098a06140c88777020601d2011c0e7043a1c740bd838502be1e940da827d0a52015401388790eb605ac0bc86f90dee05fc055817d0caa1ab404987cd00ee02cc2a183270a16008c33f80a30182109c0fe84c7049506d60af87a506be087438e8385040609fc13089e5084e1be437986f70caa19dc35687cd098e02cc09887b704e60b3c1eb88ad0136001400083a705ce06d418242038e460514262877700ea072c2db80a7044a080608581f0821b024c08680d083ff07a40848128835f16e40d7400b911a002a032c0650015047608e800a8233046400541a7870e002a0d2c1a500150316062800a803300640d34045808a002a01ec03d001506460c8800a83e72194005418b8316002a0f6c475001507ae3ca800a83cf14e400541e38bde002a0f0c5ab001507763bf800a8243048400541d990de002a0e6c79b001506260c4800a830b061400541c38f42002a0a7c14f001506ee2fc800a8373139c00541af8376002a0d5c3290015067e2fe800a8333180c00541978ec6002a0c9c39f0015063e2e1800a82cf059c005405980b2002a0c6c91f0015061e488800a83071c64005417f89ea002a0bec573001505ee1a7800a82ef211400541758dd6002a001c003001505c6447800a82d313cc005415f8e3e002a0adc8a30015051e42a800a828317fc005413b9112002a09ac317001504be278800a8247134c00541178f26002a089c1af00150436196800a81ff184400540fd905a002a07ac7eb001503ce3d7800a81e31c5c00540e58306002a071c3990015038643e800a81a329ec00540c985b6002a061ca1b001502ee330800a816f250c00540b58ce6002a058c90f001502ae443800a814f14cc00540998a62002a049c4b70015023e16a800a811714ec00540898a6e002a03bc2d70015018e16e800a80c312cc005404d8972002a021c4bb0015010624b800a807f0b34005403385a2002a017c4ff0015007e27d800a803b002c1a7886f034a034425783b50992163200dc14d07ca1c8c2628483024e1fa405a833d013211fa00cc4a1001701dc00580190e72002c0204019803a0a444c080d3003600640038033007e007c017828d02ea1fdc3a2403381a6001c00d8033007f179c11488ab068a2a64069801b0a7a111c3944033851a1374017801f0036018c01f83350a42023a00cc28d003a12241488981003e00bc38e808b02ea) (ReplayFast.packedGroup 6 0xc4c080390eb6003c13f87990e3a0eb40d180010669000e00e8007003a000c3a2800f04a20f4401785eb034e15e42bf8777052a098c3b94003803a094400e83d100060024007854b0f3a1c8412d875d001708740d1816f041213940db86310c6618d43ea84c30c9a1b4c0aa81d70fc50026001801d001e0f4413e825b0d1e1c92001c003001e007413784c504b61ddc027801b038a029c084811f039a140c0d68016800701243bb81b300a2003c00e8011098a007c00182f7004e002446d844f11d6162400c86e68013007400884c5003e002c0c780130012036c3788107051d004e01185b90a59002e0358127012e041c084806f0016062402d88348007007400884c5003e16440d580530006011c00983bf07fe113c1a98181019201e402d4013803e0092001c4c504da071c0d58013077e000c1e040538ff604140848353077d000e2628053031e000c36f835300e603e2001c4c5039e102c204800280a7049c04b810700de0ada028c01d0022131400f83db14c226fc013c4c50ee60564082804704da03ac0ef813707fe009a024c7d10039009605480e901b601e4047802501920da418c4047898a04940368073089d004e094812700de0e72008c01f00660f9c00880fd0026015a008c00f0066007c17b8047106201140e8806901aa031c0088189056d00763a1824f003a1d0c3e08981006b003c01784c502961ddc01a81f903de06c40f086f10b6e027c0e581eb053e080201ac4c5006a014c0f0401d8e86093c3e08981003a003c017c27d0d1e0bca00ec743003a13140a284670eee0aac3b9810504da071c0ef829f019500760a284c500660fa439181ed03761b545008287044e162c1be85c503d60072011c10903d207fc0958126803707a40244017828609bc3b980a08027062c017808b014500462c0858900821712007c017015a006c00b8011000e101c2a8812f02f6096c2f382510b4606e40f1817507a20f1c00980bb03060edc36f805503322324011827b143a108411c86530c120e5c15e8123001e055c11881d3122a0a24202826c8047004400b812f080e179c0ba801b002602ec12d81830dbe075403e85d48027005c2a880110bce09441e881e30036096c0dc800700262054011873b043a1a22011c017003626ca008c017015a005c12880510046004402a8745002e04bc00d825b026a021c01183d104fe1c94397870700ee1cca028c01707a200440118745002e21dc00d8023006f287436e402b8df2195415040118022034c12880168023005c00d80ad004600442f5825b0371008e0038016802300ac00880510e8a005c05683d1025e09f417d872f0e0e096c39d873300ee1c92008c02b002e006c056825b03060b9c02a87450e4a1b84399841f0b4e0f3c1af877700220644091813b057a145c01b83028023131400b812f0022008c0458073063a070c0278107067204a202ac01b0e7100ae00b83d1005601543a285cf0e4901564da801680a3005c05683d100361ed410e805500f500ae00b80ad025e05ec0558019098a26fc008c017025e05ec008822f045a0ad415b80508023005c2a8817b0056081c0b980108057005c097817b005616dc2dc81890dbe0ad4028c119112100ae00b8551044a251a00cc08f0322024a004c0c90011005e00b878d003217a401580c304cd00ae00b878d0fda00663c6899f0f8202343bb801913021d6c10e85a70f1a006c3d9801700aa21d414281e10296099401a81f90362072c2db80d7053e042c01581f0806b0a1409c8159053e071c0c281f080331ddc4c0875b043a169c3c6801b0f66005c2dc805510ea0a1400c814b03de04240938003800609c2018c5e9080e07ec0ea85d4805b17a40f1402b855a07aa011c01b02f6033200cc1e903de014a00bc78d133e1ddc00d87b300461e941e780351302087400c878d0f321d0c12c875b02de08242778017084202f413d86290536027431981be802f1e943c682590eb613bc104898102de0a241af801b0f660f3c20387990e3a051401585d708222a1c0e48063053e019c00b87b706e2116c26389e70fea1ac417e8a06802f005c14484070bae0724076807d00be08fc0a284ef06be155403880e5005a049402881050b1609a41a9811d0a8a132c2a78567078a01fc36786db01ba020432b86550062088a038c555002e0a2420385d7039203b403e805f047e0514277835f003615dc092810506a601c401880510b1609a408e85450996153c2b383c500fe1b3c06e80810cae088a028c1450512101c50b8277054a0142038c555075a0f3c32586530df619ec304807080cf0b7c0ca80e480c70a2404f402b8112030c03e802a80bf101c05785d680471ddc00c818702d20be401a8981043a006c3c687b30f321c74046875b02de082401187b706e20f2422d86890e8605140158411150e141c04c8177057a08143fa868706ba0d940cd83de80570a2420380b70bae06c428b810903fe049c02f802b01661b9c42782750ca2070432181da806b1ddc00d89810032018c3d2878d029e10443d98095006a19ac3db40358452079c2aa8067030a064401a867e815f006c0bd8177067203fa04ac0190f1a08a40a781e7080e05ec5438225009e1d0c14f810b02420aca031c78d0032053c20881e700361ecc17c816900c605dc3db82bd06e20f2422d82050fea)) (q (ReplayFast.packedGroup 5 0x27841d24001801e00243a1814d00061e944c0801109c6000400287c100760aa41c280ee800b003c4c084e30a961c742d3800506c60d6c09f8019001e1c742d3878b0dda1bec30a854b0bc61be430586f304f608743cc83e50016104421d842f0362141c40783f907f6185c08d84910172284a000c00f0a96004400187a50f321c7401687c10b4e09fc16781a3014a1b0c37f83c30bc60ba4000800c802300c401a87c0801b106c2d4842d06d9002e007854b0b4e14a413e800510f20d5c376847f0df62552004c009001626043a1800f00061e94006835f09c6152c167800f0412068c2b3871b0a9900360078385002202f40a781e700061e94271854b079e1e6438e82cf0366003400984870fde1b2c36186c90caa182c3e586ad129e0212009c0ff06720182008c00f029e079c0018a870392010407f800d0426062c0f98577033d002e00487c10e86003c00187a50f321c7412c81bd0eb500263d9800f00121d0c4c0825900060bd43a887a50eb61a6c15487b702621ddc114814f07ae026c467857f0396285c24d811c8013003c001803900121c743cc87c113021e943ad827f066a068c376800103361f540804009801e030401c8003028a1f044c087a50f661d6c3918009098a1a6c3db81310eee0f5c03a80e1055a035c1924009801e08743cc871d04fa05bc0f2864f151a1eda002c52904fa2642001c00504a2003c00283d10006179c05a82f704ba00440f180090e4a05bc10484e5001628744e1800e8017001400185e704ba101c0ea85d5032e295c03e8a988013096c002c743049e003c0018005002a00c4016803901de1d6a002c743049e003c4c087990e3a152c002803900161d6a002c00f130200143d9821d0f321c743a18003080e079c12c8229029e1d6c3bb800900ba02f43db88170026192c42781630036044401f8341009a067c2c385890ee6005c099827080370874200840507fe005c04785d0802f003c02180b1009a0c3c24386e4800b003c3a18003070a00cc02c83e903da1d6c3a08005018601341548191030a006a00ac0150005002600181d5080e079c0a78225150e010403281028007000c00480170bd6096c12e811304a20f443a285a711861ce200bc7c10e86093c00b401b8ffe10a200bc0090e86000c2d3898104fe005c00cc8c30f65005e007803300b2064c0f6875b0d1e00f40f087ff00ca10a2009c00f034613943ea87e7098621c41e140098012001c3a280091052000c0048037001e09fc213801105ee0114059802b11e1004612d80fc80131f04004874300061edc127800f130200a4002827f084e068c007850911e100263e08743049e) (q (ReplayFast.packedGroup 3 0xf8c12d800b048e1cbc3838725014a196436186ff0f860f0c06e82e9041a1cea005c003029613142418481090a04b404b8129018e035419e862101e60892002c00f00020f442a5800909c6001412d8725041205bc0d1874713950016007800909c60d7c2a5800500020f44008872f0e0e1d1439c85a7001a0f3c20f874d04b6204c28d872508b229443368681139618b436786d10db21f2c3ed86ad12320cd4429800b133a04f402582c3017e020c01040118bce078a002c00f0006000417a80050e220022006c00f0b4e171c29380fb0de9002e007854b0faa1bec0d080910f9100260018732800b16441bc83d50136) (ReplayFast.packedGroup 2 0x1a60a4400180070001000e00083d1000a000c12385cf0fa1000e000800507a2000c0048a1d048e1ce42d3827f0856239a004c001000a17ac26289bf052605943b981f903de04140878a988007003c0048001000a17ac1e8800305ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h27 h31 h56 h58 h60 h63 h64 h92 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u27 Z1560 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1174 71),(R u101 Z2307 101),Z3328⟩,⟨Z334,Z1520,Z2484,Z3665⟩,⟨Z606,Z1833,(R Z2696 u120 120),Z3883⟩,⟨Z894,(R u121 Z2106 121),(R u121 Z2939 121),(R Z4069 u32 32)⟩⟩,⟨⟨Z61,(R u57 Z1245 57),Z2342,Z3427⟩,⟨Z386,Z1552,Z2541,Z3741⟩,⟨Z682,(R u101 Z1892 101),(R u56 Z2764 56),Z3935⟩,⟨Z921,Z2161,(R u92 Z3098 92),Z4106⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1322,Z2369,Z3530⟩,⟨(R Z462 u12 12),Z1726,(R Z2615 u59 59),Z3784⟩,⟨Z785,(R u101 Z1940 101),(R Z2802 u120 120),(R Z3955 u12 12)⟩,⟨Z1023,Z2220,(R (R Z3181 u58 58) u64 64),(R Z4165 u60 60)⟩⟩,⟨⟨Z261,(R u92 (R Z1441 u91 91) 92),Z2409,Z3579⟩,⟨(R (R Z515 u12 12) u15 15),Z1761,Z2651,Z3837⟩,⟨Z859,Z2029,(R u56 Z2875 56),(R Z4002 u32 32)⟩,⟨Z1105,Z2260,(R u63 (R u31 Z3231 31) 63),Z1105⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1195 56),(R u101 Z2316 101),Z3337⟩,⟨(R u7 Z340 7),Z1530,(R u57 Z2490 57),Z3708⟩,⟨Z635,Z1844,(R u37 Z2712 37),(R Z3896 u12 12)⟩,⟨Z902,Z2126,(R u121 Z2943 121),(R Z4073 u32 32)⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1270 121),Z2346,Z3458⟩,⟨(R u65 Z415 65),Z1652,(R Z2566 u58 58),Z3760⟩,⟨Z702,(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),(R Z3942 u12 12)⟩,⟨Z956,(R Z2168 u122 122),(R u57 Z3110 57),Z4115⟩⟩,⟨⟨Z141,(R u31 (R u27 Z1358 27) 31),Z2373,Z3546⟩,⟨Z476,Z1734,Z2625,Z3791⟩,⟨Z798,(R u37 (R u7 Z1971 7) 37),(R u63 (R u56 Z2808 56) 63),Z3971⟩,⟨Z1056,Z2224,Z3193,Z1056⟩⟩,⟨⟨Z284,Z1490,Z2437,Z3620⟩,⟨(R Z540 u91 91),Z1773,(R u56 Z2659 56),Z3866⟩,⟨Z868,(R Z2058 u120 120),(R (R u56 Z2885 56) u64 64),Z4022⟩,⟨Z1115,Z2264,Z3306,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1210,Z2329,Z3372⟩,⟨(R u71 Z361 71),Z1536,(R u57 Z2503 57),Z3715⟩,⟨Z652,Z1865,(R u101 Z2736 101),Z3914⟩,⟨Z909,(R Z2140 u58 58),(R u121 Z3028 121),Z4080⟩⟩,⟨⟨(R u65 Z69 65),(R Z1282 u91 91),Z2358,Z3508⟩,⟨Z436,(R u37 (R u1 Z1677 1) 37),Z2586,Z3764⟩,⟨(R u71 Z742 71),(R u101 Z1932 101),Z2784,(R Z3947 u12 12)⟩,⟨(R Z969 u91 91),Z2188,(R u121 Z3136 121),Z4134⟩⟩,⟨⟨Z178,(R u92 Z1433 92),Z2377,Z3568⟩,⟨Z481,Z1752,Z2642,Z3827⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1997 71) 101),(R (R Z2853 u120 120) u127 127),Z3987⟩,⟨Z1067,Z2250,(R Z3205 u122 122),Z1067⟩⟩,⟨⟨Z291,(R Z1496 u95 95),(R Z2458 u64 64),Z3645⟩,⟨(R u92 Z580 92),Z1799,Z2675,Z3875⟩,⟨Z877,(R u57 Z2067 57),(R u57 Z2926 57),(R (R Z4050 u29 29) u32 32)⟩,⟨Z1124,Z2268,(R (R Z3315 u120 120) u127 127),Z1124⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1233 u120 120),Z2335,Z3386⟩,⟨(R u71 Z367 71),Z1542,(R u121 Z2523 121),Z3721⟩,⟨Z674,Z1870,(R u56 Z2754 56),Z3922⟩,⟨Z914,Z2145,(R u92 Z3088 92),(R Z4097 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1311 u28 28) u58 58),Z2365,Z3514⟩,⟨Z457,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3778⟩,⟨Z758,(R u101 Z1936 101),Z2797,(R Z3951 u12 12)⟩,⟨Z993,Z2201,(R u121 Z3150 121),(R Z4150 u60 60)⟩⟩,⟨⟨Z187,(R u92 Z1437 92),(R u63 Z2385 63),Z3574⟩,⟨Z487,Z1756,Z2646,Z3831⟩,⟨(R u65 Z847 65),Z2022,(R u56 Z2862 56),Z3994⟩,⟨Z1098,Z2255,(R Z3210 u122 122),Z1098⟩⟩,⟨⟨(R u71 Z320 71),Z1500,Z2464,Z3656⟩,⟨(R u92 Z589 92),Z1818,Z2682,Z3879⟩,⟨Z881,(R u121 Z2093 121),(R u121 Z2935 121),(R Z4065 u32 32)⟩,⟨(R u71 Z1161 71),(R u37 Z2287 37),Z3322,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1177 u95 95),(R u101 Z2310 101),Z3333⟩,⟨(R u7 Z336 7),(R (R Z1524 u29 29) u32 32),Z2485,Z3666⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1839,(R Z2698 u120 120),Z3884⟩,⟨Z895,(R u121 Z2109 121),(R u121 Z2940 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u27 Z1250 27) 57),Z2343,Z3445⟩,⟨Z387,(R u92 Z1645 92),(R Z2562 u58 58),Z3754⟩,⟨Z687,(R u101 Z1898 101),(R u56 Z2765 56),(R Z3939 u12 12)⟩,⟨(R u27 Z926 27),(R Z2164 u122 122),(R Z3099 u122 122),Z4108⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u92 Z1326 92),Z2370,Z3531⟩,⟨Z467,Z1727,(R Z2616 u59 59),Z3786⟩,⟨Z787,(R u101 Z1941 101),(R Z2803 u120 120),(R (R Z3957 u12 12) u60 60)⟩,⟨(R (R (R Z1049 u5 5) u23 23) u29 29),Z2221,(R Z3183 u58 58),(R (R (R Z1049 u5 5) u23 23) u29 29)⟩⟩,⟨⟨Z264,(R u92 (R Z1442 u91 91) 92),(R Z2429 u127 127),Z3601⟩,⟨Z520,Z1762,(R u56 Z2653 56),Z3839⟩,⟨Z864,(R u56 Z2030 56),(R (R u56 Z2880 56) u64 64),Z4008⟩,⟨Z1107,Z2261,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1107⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u56 Z1201 56),(R u101 Z2317 101),Z3339⟩,⟨(R u7 Z341 7),Z1533,(R u57 Z2493 57),Z3710⟩,⟨Z637,Z1846,(R u101 Z2729 101),(R Z3908 u29 29)⟩,⟨Z903,Z2132,(R u121 Z2944 121),(R Z4074 u32 32)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1271 121),Z2348,Z3469⟩,⟨(R u65 Z418 65),(R Z1656 u95 95),(R Z2567 u58 58),Z3761⟩,⟨Z703,Z1905,(R u56 Z2769 56),(R (R Z3944 u12 12) u29 29)⟩,⟨(R Z964 u91 91),(R Z2169 u122 122),(R u57 Z3111 57),(R Z4126 u60 60)⟩⟩,⟨⟨Z157,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2374,Z3563⟩,⟨Z477,Z1749,Z2626,Z3792⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),(R u63 (R u56 Z2811 56) 63),(R Z3977 u60 60)⟩,⟨Z1058,Z2225,Z3198,Z1058⟩⟩,⟨⟨Z285,Z1493,Z2440,Z3632⟩,⟨(R Z543 u91 91),Z1787,(R u56 Z2660 56),Z3868⟩,⟨Z869,(R Z2060 u120 120),(R u57 Z2923 57),Z4028⟩,⟨Z1120,Z2265,Z3309,Z1120⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1219,Z2330,Z3382⟩,⟨(R u71 Z362 71),Z1539,Z2511,Z3716⟩,⟨Z664,Z1866,(R u101 Z2742 101),Z3915⟩,⟨Z910,(R Z2141 u58 58),(R u121 Z3039 121),Z4086⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2359,Z3509⟩,⟨Z440,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122),Z3774⟩,⟨(R u71 Z746 71),(R u101 Z1933 101),Z2786,(R Z3948 u12 12)⟩,⟨Z970,(R Z2191 u59 59),(R u121 Z3137 121),(R Z4137 u60 60)⟩⟩,⟨⟨Z182,(R u92 Z1434 92),Z2379,Z3569⟩,⟨Z482,Z1753,Z2643,Z3828⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R (R Z2856 u120 120) u127 127),Z3990⟩,⟨(R Z1072 u69 69),Z2251,(R Z3206 u122 122),(R Z1072 u69 69)⟩⟩,⟨⟨Z293,(R Z1497 u95 95),(R Z2459 u64 64),Z3651⟩,⟨(R u92 Z584 92),Z1813,Z2676,Z3876⟩,⟨Z878,(R u57 Z2070 57),(R u57 Z2927 57),(R Z4052 u29 29)⟩,⟨Z1126,Z2269,Z3317,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1235,Z2339,Z3390⟩,⟨(R u71 Z368 71),Z1543,(R u121 Z2525 121),Z3722⟩,⟨Z675,(R u37 (R Z1888 u5 5) 37),(R u56 Z2755 56),Z3926⟩,⟨Z916,Z2150,Z3095,(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1312 u28 28) u58 58),Z2366,Z3515⟩,⟨Z458,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122),Z3780⟩,⟨Z773,(R u101 Z1937 101),Z2798,(R Z3952 u12 12)⟩,⟨(R Z994 u28 28),Z2217,Z3158,Z4153⟩⟩,⟨⟨Z188,(R u92 Z1438 92),(R u63 Z2388 63),Z3575⟩,⟨Z490,Z1757,Z2647,Z3832⟩,⟨(R u65 Z849 65),(R u56 Z2023 56),(R u56 Z2863 56),(R Z3996 u60 60)⟩,⟨Z1099,Z2257,(R u63 Z3225 63),Z1099⟩⟩,⟨⟨(R u71 Z321 71),Z1517,Z2473,Z3658⟩,⟨(R u92 Z591 92),Z1819,Z2687,Z3880⟩,⟨Z882,(R u121 Z2096 121),(R u121 Z2936 121),(R Z4066 u32 32)⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),Z3323,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1182,(R u101 Z2311 101),Z3335⟩,⟨(R u7 Z338 7),Z1528,Z2487,Z3670⟩,⟨Z628,Z1841,(R Z2699 u120 120),Z3885⟩,⟨Z897,Z2117,(R u121 Z2941 121),(R Z4071 u32 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1251 27) 57),Z2344,Z3452⟩,⟨(R u1 Z389 1),(R u92 Z1650 92),(R Z2563 u58 58),Z3758⟩,⟨Z699,(R u101 Z1899 101),(R u56 Z2766 56),(R Z3940 u12 12)⟩,⟨Z947,(R Z2166 u122 122),Z3105,(R Z4111 u60 60)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u92 Z1328 92),Z2371,Z3534⟩,⟨Z470,Z1729,(R Z2618 u59 59),Z3787⟩,⟨Z796,Z1957,Z2806,(R Z3958 u12 12)⟩,⟨Z1051,Z2222,(R (R Z3184 u58 58) u64 64),Z1051⟩⟩,⟨⟨Z267,(R u92 (R Z1444 u91 91) 92),(R Z2432 u127 127),Z3604⟩,⟨Z523,Z1763,(R u56 Z2654 56),Z3854⟩,⟨Z865,(R u56 Z2031 56),(R (R u56 Z2881 56) u64 64),(R Z4014 u60 60)⟩,⟨Z1109,Z2262,Z3302,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1203 u23 23) u32 32),(R u101 Z2320 101),Z3352⟩,⟨(R u7 Z343 7),Z1534,(R u57 Z2497 57),Z3712⟩,⟨(R Z647 u69 69),Z1847,(R u101 Z2732 101),(R Z3909 u32 32)⟩,⟨Z905,Z2135,(R (R u121 Z2945 121) u122 122),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1279 121),Z2349,Z3470⟩,⟨(R u65 Z421 65),(R u37 (R u1 Z1666 1) 37),Z2579,Z3762⟩,⟨Z704,(R u37 Z1907 37),Z2771,(R (R Z3945 u12 12) u32 32)⟩,⟨(R Z967 u91 91),Z2170,(R u63 (R u57 Z3116 57) 63),(R Z4127 u60 60)⟩⟩,⟨⟨Z160,(R u92 Z1431 92),Z2375,Z3564⟩,⟨Z478,Z1750,Z2630,Z3823⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),(R u63 Z2817 63),Z3981⟩,⟨Z1060,Z2228,Z3200,Z1060⟩⟩,⟨⟨Z287,(R Z1494 u95 95),Z2444,Z3633⟩,⟨(R Z545 u91 91),Z1788,Z2663,Z3873⟩,⟨Z873,(R Z2061 u120 120),(R u57 Z2924 57),Z4029⟩,⟨Z1121,Z2266,(R (R Z3311 u120 120) u127 127),Z1121⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1220,Z2332,Z3384⟩,⟨(R u71 Z364 71),Z1540,(R u121 Z2516 121),Z3718⟩,⟨Z668,Z1868,Z2748,Z3916⟩,⟨Z911,(R Z2142 u58 58),(R u92 Z3085 92),Z4090⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2361,Z3510⟩,⟨Z446,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122),Z3775⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),Z2788,(R Z3949 u12 12)⟩,⟨Z973,(R Z2193 u59 59),(R u121 Z3138 121),Z4138⟩⟩,⟨⟨Z185,(R u92 Z1435 92),Z2382,Z3570⟩,⟨Z484,Z1754,Z2644,Z3829⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),(R (R Z2857 u120 120) u127 127),Z3991⟩,⟨Z1076,Z2252,(R Z3207 u122 122),Z1076⟩⟩,⟨⟨(R Z296 u69 69),Z1498,(R Z2460 u64 64),Z3653⟩,⟨(R u92 Z586 92),Z1814,Z2677,Z3877⟩,⟨Z879,(R u57 Z2074 57),(R u57 Z2928 57),(R Z4055 u29 29)⟩,⟨Z1127,Z2274,Z3319,Z1127⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1239 27) 57),Z2340,Z3408⟩,⟨(R u71 Z369 71),Z1545,(R u121 Z2529 121),Z3724⟩,⟨Z679,(R u101 Z1890 101),Z2758,(R Z3933 u60 60)⟩,⟨Z917,Z2152,(R u92 Z3096 92),Z4099⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1313 u58 58),Z2367,Z3519⟩,⟨Z459,Z1712,Z2594,Z3782⟩,⟨(R (R (R Z779 u12 12) u15 15) u32 32),(R u101 Z1938 101),Z2799,(R Z3953 u12 12)⟩,⟨(R Z995 u28 28),Z2218,(R (R Z3179 u58 58) u64 64),(R Z4155 u60 60)⟩⟩,⟨⟨Z190,(R u92 Z1439 92),(R u63 Z2394 63),Z3577⟩,⟨Z493,Z1758,(R u56 Z2648 56),Z3833⟩,⟨(R u65 Z851 65),(R u56 Z2025 56),(R u56 Z2869 56),Z3997⟩,⟨Z1102,Z2258,(R u63 (R u31 Z3226 31) 63),Z1102⟩⟩,⟨⟨(R u71 Z330 71),Z1518,Z2475,Z3660⟩,⟨Z594,Z1822,Z2688,Z3881⟩,⟨Z884,(R u121 Z2100 121),(R u121 Z2937 121),(R Z4067 u32 32)⟩,⟨(R u71 Z1167 71),Z2299,Z3324,(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1194,(R u101 Z2313 101),Z3336⟩,⟨(R u7 Z339 7),Z1529,Z2488,Z3707⟩,⟨Z631,Z1843,Z2700,(R Z3895 u12 12)⟩,⟨Z899,Z2122,(R u121 Z2942 121),(R Z4072 u32 32)⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1268 121),Z2345,Z3455⟩,⟨Z410,(R u92 Z1651 92),(R Z2565 u58 58),Z3759⟩,⟨Z701,(R u101 Z1901 101),(R u56 Z2767 56),(R Z3941 u12 12)⟩,⟨Z950,(R Z2167 u122 122),(R u63 (R u57 Z3106 57) 63),Z4112⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1339 u122 122),Z2372,Z3545⟩,⟨Z473,Z1732,(R Z2619 u59 59),Z3789⟩,⟨Z797,(R u37 (R u7 Z1962 7) 37),(R u56 Z2807 56),(R Z3965 u32 32)⟩,⟨Z1054,Z2223,Z3186,Z1054⟩⟩,⟨⟨(R Z269 u5 5),(R u92 (R Z1445 u91 91) 92),Z2435,Z3613⟩,⟨Z526,Z1765,Z2657,Z3861⟩,⟨Z866,Z2048,(R (R u56 Z2884 56) u64 64),(R Z4019 u32 32)⟩,⟨Z1112,Z2263,Z3303,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1209,Z2325,Z3353⟩,⟨(R u7 Z344 7),Z1535,(R u57 Z2499 57),Z3713⟩,⟨(R Z651 u69 69),Z1852,(R u101 Z2734 101),(R Z3910 u32 32)⟩,⟨Z906,(R Z2138 u58 58),(R u121 Z3027 121),(R Z4077 u32 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2356,Z3472⟩,⟨(R u65 Z424 65),(R u37 (R u1 Z1672 1) 37),Z2580,Z3763⟩,⟨(R u71 Z740 71),(R u37 Z1912 37),Z2772,(R Z3946 u12 12)⟩,⟨(R Z968 u91 91),Z2185,(R u63 (R u57 Z3117 57) 63),Z4133⟩⟩,⟨⟨(R Z163 u12 12),(R u92 Z1432 92),Z2376,Z3566⟩,⟨Z479,Z1751,Z2641,Z3826⟩,⟨Z811,(R u101 (R u71 Z1988 71) 101),Z2845,(R Z3984 u32 32)⟩,⟨Z1064,Z2234,Z3204,Z1064⟩⟩,⟨⟨Z290,(R Z1495 u95 95),(R Z2456 u64 64),Z3644⟩,⟨(R u92 Z575 92),Z1791,(R u56 Z2666 56),Z3874⟩,⟨Z875,Z2064,(R u57 Z2925 57),(R Z4031 u60 60)⟩,⟨Z1123,Z2267,(R (R Z3314 u120 120) u127 127),Z1123⟩⟩⟩,⟨⟨⟨Z35,Z1222,Z2333,Z3385⟩,⟨(R u71 Z366 71),Z1541,(R u121 Z2519 121),Z3719⟩,⟨Z671,Z1869,Z2753,Z3920⟩,⟨Z912,(R Z2143 u58 58),(R u92 Z3087 92),Z4091⟩⟩,⟨⟨Z87,(R (R Z1310 u28 28) u58 58),Z2362,Z3512⟩,⟨Z450,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122),Z3776⟩,⟨(R Z754 u95 95),(R u101 Z1935 101),Z2796,(R Z3950 u12 12)⟩,⟨(R Z992 u28 28),Z2198,(R u121 Z3149 121),(R Z4144 u60 60)⟩⟩,⟨⟨Z186,(R u92 Z1436 92),Z2383,Z3572⟩,⟨Z485,Z1755,Z2645,Z3830⟩,⟨(R u65 Z845 65),Z2011,(R u56 Z2860 56),Z3993⟩,⟨Z1091,Z2253,(R Z3209 u122 122),Z1091⟩⟩,⟨⟨(R (R (R u7 (R Z317 u5 5) 7) u15 15) u23 23),(R Z1499 u95 95),(R Z2461 u64 64),Z3654⟩,⟨(R u92 Z588 92),Z1817,Z2681,Z3878⟩,⟨Z880,(R u57 Z2080 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4062 u29 29) u60 60)⟩,⟨Z1128,Z2276,Z3321,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1244 57),Z2341,Z3412⟩,⟨(R u71 Z370 71),Z1546,(R u121 Z2532 121),Z3733⟩,⟨Z680,(R u101 Z1891 101),Z2760,(R Z3934 u60 60)⟩,⟨(R u27 Z919 27),Z2154,(R u92 Z3097 92),Z4105⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1314 u28 28) u58 58),Z2368,Z3521⟩,⟨Z460,Z1724,Z2606,Z3783⟩,⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R u101 Z1939 101),(R Z2800 u120 120),(R Z3954 u12 12)⟩,⟨(R Z996 u28 28),Z2219,(R (R Z3180 u58 58) u64 64),(R Z4159 u60 60)⟩⟩,⟨⟨Z247,(R u92 Z1440 92),(R Z2404 u15 15),Z3578⟩,⟨(R u27 Z509 27),Z1760,Z2650,Z3835⟩,⟨(R u65 Z856 65),(R u56 Z2028 56),(R u56 Z2871 56),(R Z4001 u29 29)⟩,⟨Z1103,Z2259,(R u63 (R u31 Z3227 31) 63),Z1103⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1519,Z2483,Z3663⟩,⟨Z599,Z1825,Z2689,Z3882⟩,⟨Z891,(R u121 Z2102 121),(R u121 Z2938 121),(R Z4068 u32 32)⟩,⟨(R u71 Z1171 71),(R u101 Z2304 101),Z3327,(R u71 Z1171 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
