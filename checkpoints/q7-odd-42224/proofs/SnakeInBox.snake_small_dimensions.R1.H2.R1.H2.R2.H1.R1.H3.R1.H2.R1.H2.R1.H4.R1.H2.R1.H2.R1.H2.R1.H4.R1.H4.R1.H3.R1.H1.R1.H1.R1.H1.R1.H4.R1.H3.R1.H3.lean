import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102265856147496) (lf 286725) (lf 286725)) (lf 1384489) (lf 132506252353681) (lf 1794235)) (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446957) (lf 1827035) (lf 3490073)) (node (node (lf 6715326495144419672198) (lf 16644751446) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4228341815) (lf 59930162274341) (lf 3211601)) (node (lf 35736342749209) (lf 119310502125765) (lf 68727060930637) (lf 11274616839))) (node (node (node (lf 2483101701) (lf 102266124582956) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 1761367) (lf 141304224751809)) (node (node (lf 10805715085) (lf 15033983072) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497287824) (lf 123709890978005) (lf 3457321)) (node (node (lf 14563877015) (lf 16913465468) (lf 14563877015) (lf 14563877015)) (lf 11806208975238779502624) (lf 130857454854310) (lf 3342687)) (node (lf 123705863938201) (lf 1794255) (lf 139104127590605) (lf 15033491552))) (node (node (node (lf 581639) (lf 12214362166) (lf 581639) (lf 581639)) (lf 90673421238059478307651596) (lf 53332287348809) (lf 3293443)) (node (node (lf 46730922074131) (lf 125357748158536) (lf 46730922074131) (lf 46730922074131)) (lf 1581225) (lf 9298167940976811344076) (lf 3391803)) (node (lf 18143888236565) (lf 55530236715013) (lf 132506789404901) (lf 3211631)) (node (lf 1351717) (lf 14832738501) (lf 132507192090855) (lf 10201096216))) (node (node (node (lf 24740152582149) (lf 109963645616186) (lf 24740152582149) (lf 24740152582149)) (lf 12819243183) (lf 123709622493385) (lf 3211535)) (node (node (lf 14295474325) (lf 16107823216) (lf 14295474325) (lf 14295474325)) (lf 68723570860077) (lf 1843297) (lf 3227975)) (node (lf 2214846491) (lf 56630687899719) (lf 136905372803241) (lf 3375485)) (node (lf 8412490009117514285188) (lf 53331750395977) (lf 9445818464107210014896) (lf 102265050841116)))) (node (node (node (node (lf 9518817198302440767492) (lf 109962437656616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 1744981) (lf 17249050861)) (node (node (lf 1433759) (lf 126456722931776) (lf 1433759) (lf 1433759)) (lf 62126769446929) (lf 53332555817045) (lf 3277083)) (node (node (lf 18143619768329) (lf 131956428636256) (lf 18143619768329) (lf 18143619768329)) (lf 4228309023) (lf 130307497435301) (lf 3539285)) (node (lf 35736342732825) (lf 7969930299079227113608) (lf 132507057873125) (lf 12214919222))) (node (node (node (lf 4630814725) (lf 109962706092076) (lf 4630814725) (lf 4630814725)) (lf 102816082665643) (lf 1540279456911376406) (lf 141303956250849)) (node (node (lf 14026940553) (lf 15436636262) (lf 14026940553) (lf 14026940553)) (lf 1499191) (lf 121510733455517) (lf 3309867)) (node (lf 1269787) (lf 17248559281) (lf 1908841) (lf 3473761)) (node (lf 123708011454609) (lf 1925339) (lf 9298240007368016167116) (lf 16107044871))) (node (node (node (lf 1630343) (lf 13893025846) (lf 1630343) (lf 1630343)) (lf 1062946280693907620) (lf 53332287332377) (lf 3424517)) (node (node (lf 46731190509573) (lf 138551887888456) (lf 46731190509573) (lf 46731190509573)) (lf 2039977) (lf 53332690034775) (lf 3244349)) (node (lf 51129505521685) (lf 117111747322053) (lf 136905372803303) (lf 3342703)) (node (lf 55528088969221) (lf 14832738445) (lf 1974385) (lf 13892780056))) (node (node (node (lf 42334217674757) (lf 117660227125306) (lf 42334217674757) (lf 42334217674757)) (lf 16040452267) (lf 119311307448473) (lf 3326223)) (node (node (lf 30238247673875) (lf 16913129596) (lf 30238247673875) (lf 30238247673875)) (lf 68723839311901) (lf 12986944728738600517664) (lf 3424585)) (node (lf 6375596059) (lf 7896134315035445444742) (lf 7315742763) (lf 3539325)) (node (lf 56628540153895) (lf 53331750395921) (lf 9445818463007429755056) (lf 109961632350236)))) (node (node (node (node (lf 1597573) (lf 117659019165736) (lf 1597573) (lf 1597573)) (lf 10920688686960707141640) (lf 121510599237781) (lf 140754468831452)) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 132504104607919) (lf 53332555767885) (lf 3211559)) (node (node (lf 48930482233353) (lf 131956697071716) (lf 48930482233353) (lf 48930482233353)) (lf 864796144299327662) (lf 129757741613220) (lf 3473751)) (node (lf 35736342700049) (lf 630851) (lf 130307900350637) (lf 1597575))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430763) (lf 999917878962077846) (lf 1157563659344281792)) (node (node (lf 1543675923) (lf 2031811) (lf 1543675923) (lf 1543675923)) (lf 170427993604118) (lf 123709890928797) (lf 3309873)) (node (lf 10404368998033204142098) (lf 581699) (lf 62129454243913) (lf 3391845)) (node (lf 1335331) (lf 6241787981) (lf 1957999) (lf 16912449543))) (node (node (node (lf 40133852209157) (lf 125356540198966) (lf 40133852209157) (lf 40133852209157)) (lf 1433647) (lf 119311441764553) (lf 3522821)) (node (node (lf 117108525670547) (lf 14362992726) (lf 117108525670547) (lf 117108525670547)) (lf 1414164371881812010) (lf 6376087639) (lf 3408193)) (node (lf 88521223348365) (lf 125907571875973) (lf 128108608430249) (lf 3457393)) (node (lf 15369281699) (lf 647239) (lf 13577312605488510992432) (lf 125354526933016))) (node (node (node (lf 95118293049477) (lf 131953878499386) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 9150593986187843141784) (lf 3490065)) (node (node (lf 47832447000599) (lf 126458065109076) (lf 47832447000599) (lf 47832447000599)) (lf 1564735) (lf 141302345474257) (lf 3162443)) (node (lf 14966595743) (lf 57729796874309) (lf 1941739) (lf 3441023)) (node (lf 88859811084653856798556166) (lf 62127843385361) (lf 17249018089) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 131952670539816) (lf 1597587) (lf 1597587)) (lf 10920940892388331913224) (lf 120960776315028) (lf 25636356158)) (node (node (lf 3288473609) (lf 14228676692) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 53332555702301) (lf 3326247)) (node (node (lf 10330573011789929414664) (lf 16644882534) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 35738356260897) (lf 1612349146718330950) (lf 3211615)) (node (lf 123705863954589) (lf 1695949) (lf 132507057823917) (lf 14227767303))) (node (node (node (lf 13221798021) (lf 16644407340) (lf 13221798021) (lf 13221798021)) (lf 33538393350181) (lf 122060220711062) (lf 3195139)) (node (node (lf 10403111059) (lf 13893173320) (lf 10403111059) (lf 10403111059)) (lf 1499305) (lf 139103053717709) (lf 3473719)) (node (lf 120407060603027) (lf 46734412161093) (lf 62129454227497) (lf 3506535)) (node (lf 11208532131) (lf 100344827939109294114897932) (lf 7449960551) (lf 94568200896536))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 7449468971) (lf 136904298930391) (lf 3227913)) (node (node (lf 117108525703317) (lf 15302516836) (lf 117108525703317) (lf 117108525703317)) (lf 35738222026797) (lf 123710025195679) (lf 3522881)) (node (lf 990879889489084556) (lf 8412634141899923931268) (lf 136904835899593) (lf 3252619)) (node (lf 11611185285) (lf 1695943) (lf 132507192107217) (lf 138548666662936))) (node (node (node (lf 918828891648401540) (lf 13087801408) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 6376087579) (lf 3375385)) (node (node (lf 118207768879251) (lf 123159664394326) (lf 118207768879251) (lf 118207768879251)) (lf 4362592303) (lf 9445746397716005126304) (lf 3293515)) (node (lf 14966579351) (lf 99135754491495030974873608) (lf 62129722712109) (lf 10200743943)) (node (lf 127005875298467) (lf 132505178579145) (lf 2072811) (lf 16644276252))))) (node (node (node (node (node (lf 286739) (lf 105564391079976) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 8265082710607389065360) (lf 138554170359994)) (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 14967070875) (lf 3522841)) (node (node (lf 1253401) (lf 138552827412566) (lf 1253401) (lf 1253401)) (lf 4228341807) (lf 13134568226422339960868) (lf 3342673)) (node (lf 53328528793625) (lf 128106595147973) (lf 68727060930605) (lf 11275395112))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 52232775720983) (lf 141304224686305)) (node (node (lf 11879456909) (lf 15301640259) (lf 11879456909) (lf 11879456909)) (lf 8855301943827363070096) (lf 139103322218715) (lf 3506473)) (node (lf 14563877013) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3375457)) (node (lf 123705863938193) (lf 1925327) (lf 139104127590573) (lf 15301640199))) (node (node (node (lf 1122439) (lf 13087719478) (lf 1122439) (lf 1122439)) (lf 90673421238059478307602444) (lf 53332287348761) (lf 3326211)) (node (node (lf 15944596496389) (lf 126457259802696) (lf 15944596496389) (lf 15944596496389)) (lf 1581209) (lf 8265136760400524181660) (lf 3440955)) (node (lf 51129505521691) (lf 46734412128261) (lf 136904835916005) (lf 3260783)) (node (lf 24741763391523) (lf 15906480325) (lf 132507192058031) (lf 13087473688))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 16040468655) (lf 136904298930389) (lf 3244303)) (node (node (lf 14295408773) (lf 2031695) (lf 14295408773) (lf 14295408773)) (lf 68723570860061) (lf 53332690051105) (lf 3342663)) (node (lf 4228128799) (lf 98531217785703672605851654) (lf 136904835670185) (lf 3391869)) (node (lf 1368103) (lf 62127843418185) (lf 8892402629997261095088) (lf 105563585773596)))) (node (node (node (node (lf 1106053) (lf 11274936360) (lf 1106053) (lf 1106053)) (lf 57727649128487) (lf 51132995510293) (lf 17249050845)) (node (node (lf 1695903) (lf 131954281152576) (lf 1695903) (lf 1695903)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3326235)) (node (node (lf 48930482233367) (lf 16644833376) (lf 48930482233367) (lf 48930482233367)) (lf 106115691405487) (lf 129757943210180) (lf 3359063)) (node (lf 53328528777241) (lf 8560262138234951729288) (lf 139104396091627) (lf 12483354682))) (node (node (node (lf 78582687194285503361908741) (lf 13892943916) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 102815948431523) (lf 12617996333166656798742) (lf 141303956250817)) (node (node (lf 11879587985) (lf 16107044931) (lf 11879587985) (lf 11879587985)) (lf 34638307581975) (lf 139103053766813) (lf 3326251)) (node (lf 32437673631771) (lf 17248559265) (lf 62129454243941) (lf 3490145)) (node (lf 8265006124671624773784) (lf 1053962173398220994) (lf 8855504637150434525356) (lf 16107233392))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 48933972287513) (lf 3449251)) (node (node (lf 86321931657363) (lf 14227767375) (lf 86321931657363) (lf 86321931657363)) (lf 2039961) (lf 6510338139) (lf 3277117)) (node (lf 51129237020685) (lf 125907840344261) (lf 132506789404873) (lf 3375473)) (node (lf 95119098552483) (lf 15906480269) (lf 62129856946257) (lf 116558433779736))) (node (node (node (lf 42334217805837) (lf 123157785346106) (lf 42334217805837) (lf 42334217805837)) (lf 16040452263) (lf 136903762026649) (lf 3375377)) (node (node (lf 47830433718291) (lf 117661971955796) (lf 47830433718291) (lf 47830433718291)) (lf 68723570745373) (lf 12986944728738332016672) (lf 3457353)) (node (lf 6375596055) (lf 8486430125394151096454) (lf 7449960491) (lf 3359103)) (node (lf 30239724199971) (lf 62127843418129) (lf 1024101) (lf 13892812828)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (lf 10920940892388331929636) (lf 119311307415701) (lf 7449862207)) (node (node (lf 1140957193) (lf 13423370312) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 68725987057749) (lf 3227943)) (node (node (lf 10330320810210796666888) (lf 16644866148) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 864796144299327646) (lf 1062977070777794724) (lf 3490135)) (node (lf 53328528744465) (lf 745549) (lf 139104127639725) (lf 13422362631))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (lf 1053944579064422562) (lf 122060287959190) (lf 1157563658807279808)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 1396149973036613654) (lf 139103322218701) (lf 3359031)) (node (lf 87421711769747) (lf 1614019) (lf 62129454243881) (lf 3359079)) (node (lf 2617548835) (lf 7315529805) (lf 7584211051) (lf 16912539772))) (node (node (node (lf 40134925950981) (lf 126456051843126) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 136903762043093) (lf 3547567)) (node (node (lf 14295408787) (lf 15033172047) (lf 14295408787) (lf 14295408787)) (lf 1414164371881811994) (lf 6376054815) (lf 3440961)) (node (lf 121506572181645) (lf 125908377247941) (lf 136905372803301) (lf 3482023)) (node (lf 11611218085) (lf 778319) (lf 13577312605488242360368) (lf 126454038577176))) (node (node (node (lf 112710479093893) (lf 16644522042) (lf 112710479093893) (lf 112710479093893)) (lf 26941189365801) (lf 9150593986187708924056) (lf 3211543)) (node (node (lf 47832446984211) (lf 131955623329876) (lf 47832446984211) (lf 47832446984211)) (lf 35738356244535) (lf 9445746397716005191888) (lf 3195211)) (node (lf 10671579287) (lf 44535120437257) (lf 1958123) (lf 3473791)) (node (lf 88859811120685952352403462) (lf 62128917192721) (lf 17249018073) (lf 125354795368476)))) (node (node (node (node (lf 1597603) (lf 16644374568) (lf 1597603) (lf 1597603)) (lf 15637815465) (lf 118761551593620) (lf 210014103650366)) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 132504104607889) (lf 68725987057693) (lf 3375401)) (node (node (lf 10330573015638421454856) (lf 138553901154406) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11806208975238779502624) (lf 1612349146718330918) (lf 3277151)) (node (lf 123705863954585) (lf 1679555) (lf 139104396091597) (lf 14228185172))) (node (node (node (lf 73735) (lf 138550008840236) (lf 73735) (lf 73735)) (lf 59926672416805) (lf 1777753) (lf 3227907)) (node (node (lf 84672462880915) (lf 116561655005256) (lf 84672462880915) (lf 84672462880915)) (lf 1499289) (lf 121510330736797) (lf 3506487)) (node (lf 120407194820755) (lf 55530505183301) (lf 57731139051561) (lf 3539303)) (node (lf 11476967587) (lf 14027432133) (lf 7449960495) (lf 100065759117336))) (node (node (node (lf 79791760605864921497911300) (lf 105565599039546) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468967) (lf 136903762043081) (lf 3326217)) (node (node (lf 14295441557) (lf 15435874383) (lf 14295441557) (lf 14295441557)) (lf 35738222026781) (lf 123710025162911) (lf 3547567)) (node (lf 990878240020267148) (lf 8412670170696942895236) (lf 136904835899561) (lf 3449251)) (node (lf 15369347237) (lf 1827023) (lf 132507057660081) (lf 92369446043676))) (node (node (node (lf 139271) (lf 109964048269376) (lf 139271) (lf 139271)) (lf 26941055115281) (lf 1558297154291458074) (lf 3408153)) (node (node (lf 100615985488019) (lf 125358687682646) (lf 100615985488019) (lf 100615985488019)) (lf 4362592287) (lf 9445746397715736690848) (lf 3342667)) (node (lf 8191210140627843104918) (lf 99135754527523827993837576) (lf 68726792478765) (lf 10201653272)) (node (lf 127005875364007) (lf 132506252353741) (lf 2072795) (lf 138548935098396))))) (node (node (node (node (node (lf 548883) (lf 11274838056) (lf 548883) (lf 548883)) (lf 22542605918217) (lf 8855378520966094717072) (lf 2072701)) (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 1794203) (lf 3195163)) (node (node (lf 18143619768341) (lf 125359358771296) (lf 18143619768341) (lf 18143619768341)) (lf 4228341791) (lf 130307766132901) (lf 3375445)) (node (lf 53330676293663) (lf 119311039013063) (lf 62129722466349) (lf 11543830572))) (node (node (node (lf 1409392645) (lf 11543273516) (lf 1409392645) (lf 1409392645)) (lf 58827831861283) (lf 1540282755513507910) (lf 141304224686273)) (node (node (lf 10805715081) (lf 15302418532) (lf 10805715081) (lf 10805715081)) (lf 1351829) (lf 123709890977949) (lf 3522857)) (node (lf 10805780617) (lf 1441187618913386528) (lf 127558852591782) (lf 3408225)) (node (lf 123708011454621) (lf 1794243) (lf 130307497500845) (lf 15301927012))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 97318390243469) (lf 48934106505241) (lf 3350935)) (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 2040001) (lf 9298167940976811278492) (lf 3522875)) (node (lf 15944730714125) (lf 97926681079912863791333380) (lf 128108608659657) (lf 3285391)) (node (lf 24741763391493) (lf 13758931085) (lf 1080995317913600174) (lf 109961363914776))) (node (node (node (lf 42334217707533) (lf 13893058618) (lf 42334217707533) (lf 42334217707533)) (lf 11745452199) (lf 123709622493337) (lf 3260687)) (node (node (lf 7822122132367603810436) (lf 2031823) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35738221912093) (lf 53332690018337) (lf 3375433)) (node (lf 6375612447) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 3416479)) (node (lf 30239321546787) (lf 44535388905489) (lf 9445818464107209818288) (lf 10469531676)))) (node (node (node (node (lf 1204357) (lf 13892911144) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 6241820693) (lf 16980484317)) (node (node (lf 1695919) (lf 16644571200) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 53332555816989) (lf 3375389)) (node (node (lf 48929945346057) (lf 138553498501216) (lf 48929945346057) (lf 48929945346057)) (lf 106115691405471) (lf 129757943210148) (lf 3408215)) (node (lf 53328528777233) (lf 8560262142083443769480) (lf 132507057873069) (lf 12885426183))) (node (node (node (lf 10000343173) (lf 116559775957036) (lf 10000343173) (lf 10000343173)) (lf 129204227498147) (lf 119311441649815) (lf 141303956119745)) (node (node (lf 14027071633) (lf 16107724912) (lf 14027071633) (lf 14027071633)) (lf 170428463505446) (lf 123709890928845) (lf 3391789)) (node (lf 32437539397651) (lf 1153027620231053472) (lf 57731273498697) (lf 3514795)) (node (lf 8265006124671624741008) (lf 1679437) (lf 9298240007368015970476) (lf 2031623))) (node (node (node (lf 13745036271621) (lf 117659958689846) (lf 13745036271621) (lf 13745036271621)) (lf 1062944631225090188) (lf 53332287234073) (lf 3482023)) (node (node (lf 117108257235091) (lf 14228774996) (lf 117108257235091) (lf 117108257235091)) (lf 1116998272919339160) (lf 6510338135) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 125908377215173) (lf 136904835915977) (lf 3408241)) (node (lf 11611185315) (lf 8707854109071898083468) (lf 62129856716849) (lf 117657945423896))) (node (node (node (lf 9887797112474236461060) (lf 125356808634426) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040583343) (lf 136904298930377) (lf 3408145)) (node (node (lf 30238650343447) (lf 123159530176596) (lf 30238650343447) (lf 30238650343447)) (lf 11658900734477227884572) (lf 12986944727638820388896) (lf 3490121)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 1630363545496281130) (lf 3383707)) (node (lf 56628540137507) (lf 62128917192777) (lf 1024085) (lf 116558702215196)))) (node (node (node (node (lf 1335431) (lf 125355600674856) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 121510330671253) (lf 25636487262)) (node (node (lf 5435957261) (lf 1695939) (lf 5435957261) (lf 5435957261)) (lf 132503030833321) (lf 53332555767837) (lf 3260711)) (node (node (lf 84628054144109948558278664) (lf 138553766936676) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 860289795624386718) (lf 1892455) (lf 3539287)) (node (lf 53330676293657) (lf 876611) (lf 139104396091621) (lf 13422878792))) (node (node (node (lf 11074183301) (lf 126455380754476) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 118761685827734) (lf 1157561459784024256)) (node (node (lf 1812127763) (lf 16913031292) (lf 1812127763) (lf 1812127763)) (lf 104465886920854) (lf 123709890863261) (lf 3408183)) (node (lf 102815008792731) (lf 1630403) (lf 57731273269289) (lf 3424615)) (node (lf 2885984291) (lf 5436448781) (lf 7584211047) (lf 85772107743256))) (node (node (node (lf 22541666230281) (lf 131953610063926) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 119311441764505) (lf 3383707)) (node (node (lf 86321931657349) (lf 15034081376) (lf 86321931657349) (lf 86321931657349)) (lf 1414164371814563866) (lf 105784551419033653416149022) (lf 3473729)) (node (lf 720662262378037388) (lf 125908377182341) (lf 132506789388489) (lf 3506545)) (node (lf 125905692598437) (lf 909391) (lf 13577312604388730732592) (lf 131951596797976))) (node (node (node (lf 112711552966797) (lf 138550948364346) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 1794139) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 16644735060) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4362592315) (lf 8302034753247350751392) (lf 3244363)) (node (lf 12819095707) (lf 99135754527527676485877828) (lf 1941613) (lf 3506559)) (node (lf 127004935774371) (lf 101553901283135817486237712) (lf 16712016089) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 138549740404776) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 120960574849172) (lf 141304224751857)) (node (node (lf 5436219409) (lf 14362894422) (lf 5436219409) (lf 5436219409)) (lf 7084346957107568115856) (lf 51132995575837) (lf 3408169)) (node (node (lf 10330573015638421438472) (lf 16644964464) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1441187619047702576) (lf 1612345848116068390) (lf 3293535)) (node (lf 123708011454623) (lf 1794253) (lf 139104396091565) (lf 14362402902))) (node (node (node (lf 188423) (lf 102266795671606) (lf 188423) (lf 188423)) (lf 59926403915789) (lf 53332287348821) (lf 3252619)) (node (node (lf 1220629) (lf 117661166649416) (lf 1220629) (lf 1220629)) (lf 2039991) (lf 139103053717661) (lf 3522871)) (node (lf 981886983952621714) (lf 55531042054213) (lf 62129453998121) (lf 3211625)) (node (lf 11476983971) (lf 14832771277) (lf 7449927727) (lf 102264782405656))) (node (node (node (lf 6198790635083801870468) (lf 12482797626) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702699) (lf 119311441666201) (lf 3178765)) (node (node (lf 10537312389) (lf 15436734566) (lf 10537312389) (lf 10537312389)) (lf 68723839311931) (lf 1008928926708908190) (lf 3178821)) (node (lf 990879889489035404) (lf 8412670172895966150788) (lf 128108474212521) (lf 3187075)) (node (lf 125905692565637) (lf 1958095) (lf 141303419314385) (lf 94568469331996))) (node (node (node (lf 253969) (lf 12885549120) (lf 253969) (lf 253969)) (lf 62125695672361) (lf 14967087323) (lf 3424537)) (node (node (lf 118209782145171) (lf 126458199326806) (lf 118209782145171) (lf 118209782145171)) (lf 34638576148527) (lf 9445746396616225063072) (lf 3440973)) (node (lf 1318945) (lf 99135754527527676485877768) (lf 68727060930661) (lf 10469212167)) (node (lf 6715398561535624495238) (lf 132506252353737) (lf 2072763) (lf 94569274638376))))) (node (node (node (node (node (lf 548899) (lf 13087604776) (lf 548899) (lf 548899)) (lf 57727112241189) (lf 8855446076609906966672) (lf 1711436585126035516)) (node (node (lf 1695889) (lf 125357211287616) (lf 1695889) (lf 1695889)) (lf 62125695639569) (lf 1810525) (lf 3244315)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 4228309039) (lf 128108474179749) (lf 3391829)) (node (lf 18143888220177) (lf 8560262142083443769540) (lf 68726792233005) (lf 12214255623))) (node (node (node (lf 2483200005) (lf 13087637548) (lf 2483200005) (lf 2483200005)) (lf 10994736874783114616866) (lf 1540282755513507862) (lf 141304224555201)) (node (node (lf 11879456905) (lf 15435874371) (lf 11879456905) (lf 11879456905)) (lf 1343636) (lf 139103053766869) (lf 3195179)) (node (lf 14563942553) (lf 12953460897) (lf 130857387475110) (lf 3440993)) (node (lf 123705863905425) (lf 1925315) (lf 139104127393965) (lf 15436144742))) (node (node (node (lf 1368199) (lf 12214460470) (lf 1368199) (lf 1368199)) (lf 792728653582860428) (lf 53332287332425) (lf 3391749)) (node (node (lf 46730922074117) (lf 16644636744) (lf 46730922074117) (lf 46730922074117)) (lf 1384601) (lf 1826911) (lf 3195197)) (node (lf 51129237069845) (lf 97926681115943859833552900) (lf 128108608659625) (lf 3309935)) (node (lf 55528357437477) (lf 15906611405) (lf 1076488969238724782) (lf 10201194520))) (node (node (node (lf 24740957888517) (lf 116560715481146) (lf 24740957888517) (lf 24740957888517)) (lf 12819226795) (lf 136903762026697) (lf 3293455)) (node (node (lf 1237015) (lf 16912449615) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 53332689952801) (lf 3408201)) (node (lf 2080595991) (lf 127008023060679) (lf 1925227) (lf 3506557)) (node (lf 30239724216359) (lf 62128917192781) (lf 9445818464106941382832) (lf 13087506460)))) (node (node (node (node (lf 1335429) (lf 116559507521576) (lf 1335429) (lf 1335429)) (lf 57727112224777) (lf 12544200349672429617172) (lf 141304224653533)) (node (node (lf 927837191354318982) (lf 138551351017536) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849709) (lf 51133398294557) (lf 3391773)) (node (node (lf 18143619751945) (lf 126459138850916) (lf 18143619751945) (lf 18143619751945)) (lf 105015911309471) (lf 127558718357668) (lf 3424599)) (node (lf 53330676293661) (lf 8560262142083443753096) (lf 139104127639781) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 129205167038635) (lf 122060287959238) (lf 141303419248833)) (node (node (lf 14027202705) (lf 2031683) (lf 14027202705) (lf 14027202705)) (lf 170428463505430) (lf 139103322218709) (lf 3178801)) (node (lf 50031738724379) (lf 565315) (lf 57731273498665) (lf 3539297)) (node (lf 8265006124671490523280) (lf 5436448837) (lf 9298226494919463764140) (lf 2031751))) (node (node (node (lf 22541666164741) (lf 123157516910646) (lf 22541666164741) (lf 22541666164741)) (lf 1062946280693858444) (lf 123709622509781) (lf 3514795)) (node (node (lf 10537312403) (lf 14362001487) (lf 10537312403) (lf 10537312403)) (lf 1531963) (lf 6510338079) (lf 3375425)) (node (lf 85837127663781805736230924) (lf 117111478853765) (lf 136904835915945) (lf 3441009)) (node (lf 125905692565667) (lf 663631) (lf 62129722499121) (lf 123155503644696))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715651750) (lf 8265118743802991411352) (lf 3457297)) (node (node (lf 47830836387863) (lf 125358553464916) (lf 47830836387863) (lf 47830836387863)) (lf 11658900736126696652828) (lf 141302345490653) (lf 3539273)) (node (lf 12819112095) (lf 1646665) (lf 16040960235) (lf 3408255)) (node (lf 56628540203047) (lf 53331750363153) (lf 827477) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 126455112319016) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 120960776315076) (lf 25636487230)) (node (node (lf 2214731785) (lf 14227767363) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 68725987057741) (lf 3309863)) (node (node (lf 10330573015638421454868) (lf 131956831289446) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1581121) (lf 61029808136231) (lf 3359067)) (node (lf 53330676293649) (lf 12175328519692063703106) (lf 132507057823949) (lf 1695879))) (node (node (node (lf 13221666949) (lf 131952938975276) (lf 13221666949) (lf 13221666949)) (lf 26941055131685) (lf 999917878962077846) (lf 3187075)) (node (node (lf 10134659219) (lf 13422420040) (lf 10134659219) (lf 10134659219)) (lf 1581239) (lf 139103322218653) (lf 3424567)) (node (lf 102814874558611) (lf 1613893) (lf 62129454227529) (lf 3457383)) (node (lf 2886000675) (lf 5167947789) (lf 7584210991) (lf 92369177608216))) (node (node (node (lf 40133852274697) (lf 16644489270) (lf 40133852274697) (lf 40133852274697)) (lf 3154468903) (lf 123709622509769) (lf 3178761)) (node (node (lf 10537345173) (lf 15301640271) (lf 10537345173) (lf 10537345173)) (lf 104466155389082) (lf 123710025195735) (lf 3506497)) (node (lf 990879889489084564) (lf 7822338331541218279556) (lf 132506789388457) (lf 3539313)) (node (lf 15369314469) (lf 1712335) (lf 141303419363565) (lf 16644243480))) (node (node (node (lf 918820095555379332) (lf 12885450816) (lf 918820095555379332) (lf 918820095555379332)) (lf 62126769446959) (lf 6376104027) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362592311) (lf 9445746397716005191840) (lf 3260747)) (node (lf 14966579355) (lf 99135164195684672269221896) (lf 62129722712165) (lf 3539327)) (node (lf 127005338427555) (lf 123709085556937) (lf 140754200363224) (lf 131951865233436)))) (node (node (node (node (lf 1089541) (lf 100067101294636) (lf 1089541) (lf 1089541)) (lf 32438747504683) (lf 990910679573102740) (lf 141304224751841)) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8855301943827497320616) (lf 68725718491165) (lf 3424553)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (lf 1441187619047702560) (lf 130857454854342) (lf 3318163)) (node (lf 88521223381137) (lf 1925325) (lf 132507057627309) (lf 15033171975))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (lf 90673421238059478307651620) (lf 48934106603545) (lf 3285391)) (node (node (lf 15944596496403) (lf 123158724870216) (lf 15944596496403) (lf 15944596496403)) (lf 16711688375) (lf 139103053652125) (lf 3359035)) (node (lf 1286173) (lf 46734143692805) (lf 13282160193960349040712) (lf 3391851)) (node (lf 93469629776035) (lf 15906513101) (lf 110620845065368920025317422) (lf 105563317338136))) (node (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 136903762043033) (lf 3162383)) (node (node (lf 117108525670533) (lf 16107044943) (lf 117108525670533) (lf 117108525670533)) (lf 33539064438813) (lf 1004422578034032798) (lf 3227973)) (node (lf 1302559) (lf 1630279) (lf 136905372803273) (lf 3219847)) (node (lf 15369281669) (lf 1712209) (lf 9445818464107210014928) (lf 100066027552796))) (node (node (node (lf 385041) (lf 13893107776) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 1810651) (lf 3473689)) (node (node (lf 118209782210711) (lf 131955757547606) (lf 118209782210711) (lf 118209782210711)) (lf 34638576148511) (lf 1876069) (lf 3178833)) (node (lf 18144022470681) (lf 99135754527527676485861384) (lf 62129722662957) (lf 10470088732)) (node (lf 8486322024707362447494) (lf 132505178546321) (lf 1925307) (lf 100066832859176))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7a50cc3ed032a0dfc1918a1792721ba250ac3ed09d9284e16d8a128deb1bd41cb4a1383120c7a508c195050a016410c811d0d421d4c33f4a0f8892065408b4173817205ca506c447067a103a502c18b1409282e2368a098ab217da503c44b140b016408e4a038c421842500c5a10a1927fe1a9851093fb071410c46f785b20c7231fc3970c7e1bda4fdc075049d27e60f382fd055927de1a48451082d05ce0b9813c93eb1cb434041a7927219f20cdc19b034d27ce29e83ed06f927c61b385450a4927be0f482ac93db00f401f82b093d714bc0f48212936f07a429a8214835f06bc1e089b693d3129c20e49e7895e118c20f470b8eda1c2a4f2c353082d278e1a685450a1d27862c585de93bf170428f49dd89ae10ba4edc2f70639276649e876093af162428549d58692105a378c29b0522023a31bc6370de20e5a4e9c5b5099a186a4e8c75f0c71267614483f30ba906be308858b0b3626720d5c5b50a66249a04cc1ab010606ba04bc099012e0c8a241c177090613724e7c8f30c4623b24e6c301055d272e1a6850a93930d9c21c49c78de60e5a4e2c90d05ce20c24e1c8870b2a222a4e0c1e3037d26fe06c8645897a1062186c6450df50c2e185830c937b133430c428d851a023a4ddc55f0bed26e61a6841e87ef0fdc27e49b78bf226762fd83aa8e67267439949b58b6a146a4d9c1cd054d26c60ed89af8b461432347c7650d1d26b61b3843493570d34287476786660cd41c5430d861a023a130c72d0ecd05be130816f011d1cc63b2873093530e341c583bb06b9192e3258726934f19cc342c75f0d091ab63b286ac934b034c05d46a78ce61d7c35348999132007242fc85f0f1600724d1c2cb058e206a34ac7450d2926864be831c928307a44a0497f8a8617da4b6c76b064124b617989428a0f141c45d85ef118217b4464895d1172224c49685f50bf217ec1d585a10c22258e1e0850a926325d4391492d92ba141c45d85ef118224b444988b90bda23242fc85fb07560a942d0851107821842496c507117617bc46085ed1192257445c8893054e076c0eb882910120b1416582bd10f61f1442285f90bfa17dc43085430a0a0bdc16c88c30c22250c4968195117d141e4b689310a0e258a4b6c2bd108a0b2440482cb0f8a1e5445c8893087617d42318453117e22f41b480f112da0ac4327c6bb0c9e1c4c266842692db078c0f485251185254e49e869a92630af442282cb0f8a03843f4893108a622f4078896c9263224c15288b912a610544bf88c10bd623242fc893092ff25fc288495385961f14162887b01c21fa40c482bd108a25742fb88b91126105c4a988c90c2217e42fd83c30755254e2f588c10aa6231417b895292c71e5444982a70832106c4b183c100720d624b6c0bd0876118c45f818b022e25b433c46bd8d7a109c3298714933f09e4414499d8eda1d2a4cdc3010c311ace359876d0cf1266604083970cc21d7c3794997858a21ea1d4c3a90989265615e884493270cdc20d450781a6141c15349918d9e0c7a4c7c4b10831263617b831a9313154c2fb450781a6257445c88930a0e23042f588c90bf217ec49883ab083a25ce1e186108a0f0af442282c910120b2c3e282c510f6034c4ae81db105209e44c48973117e118c2834973832a25ca283c5070bed262e231898693130b9c16c88c90bfa21824b9c3250d9e19544b94987895e10624c2c1e912d30bdc4a0c9410639257e36b872b8e5a1caa283c5070835257646382cb0f8a25a446485eb1182257c0ed882903ae20244638985058a0af443d884505ce09e44ae82f70caa1b3c18e49858be6231a4afc969119217b445d88c7058a21ec4c282bd108a0b2440482cb0f8a17c417b895f0caa1b3c18e831f050a06544628629117d261617482a701c21fa23a6c7630e99260e2e88615130325d43a5497f882e15c41e3847f075525f63b5861692c313344ad49538a86156c46188090b6a0a1430b83230ed7254c3b546d98db2258430c497b8ca61af24bcc495031e13a24bbc12905a525d63b6876a92e70bdc359895d055e114c07888bc8e6b1cd43ad877092bb1dac35982f712b925a64b488c692e3151c290496992d2211430e861f0c4217c416582c9118a22fc43d87c510120bdc0ca82850646254c4af496f82e602e4080496d899a25ae32a870b084d25a615e88c692cf1334274496583120c924b1c1d103be00724b0c6530eed257e359876b055a185c0f181e90b621484461495d855e186407380f1098e10cc45e495b85ee03c430c82af12b31dc435bc75b0d6d255e3b8875b0e1d25560ca832292a71db436740cd819a10620d3c1a7011d2546040805b0cbe1d7432b494f81c20a9a4a6c6e30cd3020432286689297126c27449478aa6251a4a4c59903b614324a3c5990a1906ee127824b037608ca3b1c7650ec525163b68732928709e40f4831b12830ab449fc6cf127b1db4359493b801a005c0f049398eb61b4a49bc14f029a019c096812b126b002404086390ebe198231ec0090c7718f431d49338ca61b62498c4a709720eaa497c0e7055d1c1e3b28706925b128c25983aa925702f4153492980120e5c31d87590de91abe35982ae8347197c3ae86ae8333068c0cc808e874f0e9c00e492783d2146a24cc3e7093213b2492c34d082d248e4398839123a0b6417982810639) (q (ReplayFast.packedGroup 6 0xb6c1728820939f273c3fe88011016201440487b705e6284c06281890d9e1b4c14c867d022e0474028805714b728dc52cc22105a128de4d48a11843e0b424e7c9c70fb222a43eb49c7818a062445ac8b505e62084430827900b20c9445bc1a7023922d618f86cf0da624f433e8117023a013c02c8055112222dc458c7ab135222b60f282ac91531ee43de87c504f20bcc18e86cf0daa1b5c49e866f0e5627bc3e9889d0f9e1254452818f09da0fb43ea48a58c3a22862a485f6913b187c27e85f712fe0f7c29485490fa21f5444cc57f0ba91f0e43387cb101e23dc47a884b0fda20b43e188070f6710ec16f88cb112e0bcc509818904f21b3c36986d7147624f433e869f11d61eac22d8459117623b402c86810236030c44a87b31351225603183ef0cc51f0e41687ed101e1f2c3e1880710870b7c1798a13031209e436786d3128628ec49e869f11e223ac42188bb1127273443cc0e7080d210e02c844d11da187c2fb897f0a5223bc413c1c704311f0e41687ed101e1f2c3e18807858a22023e1c2df05e6284c0c482790d9e1b4c36b8943147624f433e869f11e223ac3d587c3117626b43f3c0e713991f0e02c87a70f6707940e182108f4f232c44b8059023a046c3d380c313511eae0f382ac8f4f018c33183df07e20fbc47689cf09f91e96405880512691e8644f88d30f3e24d23cdc6690e411e562ff801a8f2311fc25d85ff00311e261e383c308390c3e09a830f05ad1db600c875a8ecb08a411586cd011d01de01980768ebf006439f475d889a284200ec7ab00391d663d087588ea71ecc3a947518ef61d423a2c7af0e891d0e3c487428e7f1e3c39f475b8f36226239bc79d0e6d1cb63d3872c8e3f1dfc38f471d8f4a1c7238bc7830e2d1c4e3c287128dfb1e5437e43ab8f2e0eaa19ac04906690db61ec836c86d30f641b4436b87b20daa366c7970d9901061e8804086af0f441ab4041866201021abc33106ad0eae3c883aa8037006c1d5401180220eaa00cc01907550076456801c8eb3228400e4753916a00723a8c7c300391d16458801c8e87210c00e473f90f2007239bc89d00391cb6454801c8e3f1f9c00e471d914a007238bc80700391c4e413801c8dfb224c00e46cd912a00721d2c3a500390cd619a801c87370e6c00e433386660072321c6cd0c851a6636686988d171b3434546778d9a19da32dc6cd0cb50e5e38f839681031c7c04040098e3e002237cc71f0e391bb63a287428d271d6434946e18eb21b8236dc75f138d18e63af86388d8f1d7c36346518eba1942015c6db00551a9636d86a48c8f1d6c32346e98eb61ba22b6c7650ad919063b286408d831d9436046638e5a198a375c72d0e2519c639686ec8ccf1d4c333466f8ea61d42336c7530e6d19ae3a986ea88f71db423d456d8e7e15b223dc71708f50ee637e83b8872f1be41cb409f8cda027a333c66f013d198e338809e8cbf19ac04f40818cce0202328c65f0101192633180808057194401546478c9200aa320c6470055002632080088c87190c004493785be24da510ca5914b5284629e8a10935300f451b46ab87aa1aaa4a8c447144106be19981ae925b0b6449647678ece26a22dfc03b12a1135621f8a72880f116c4d641f3807e07ca0f8c03f03e10fd61e783f4868b0cbc1a2436587aa16fa1b1c3d309a90d1e197834680b700ec02d404180820d921abc04106c503de01e80f681eb00f407a405d86660d5a021c04300b910161eb840488070f5c20141ff87ae101a080c0450201011e02381fe83fb011c0fe44dd87b613721acc33306b10d6e199835a8b8b0f742e244df87b6137a1b6c33506d90da619a83688b8f0f742e3436b866a0daa241c3db090525be022896e8e830f6c1eb874094ef10e44684a7586ce147a539c0f1084d1996332808093a303d400489d10ce529c609481588c7318e40044a6f817a055a3a0c4f511a91bce19e837a8d8b07a410a46bf8a82147a31dc6db0d890a663b686be82df02ac0b7428f85320a3c04743138262002431d868686230c4c04483108d570e5c2df86f30ebe1d02186c227072e0c343554a6d898e10ba001c1310006089a535c3c70792092a1dec3bd078e1792534c5990a25299e26984d1133129961ed83d709f5298e0f182ac886f0d9c21b46658e8a1992530c86b099a21a252dca5b14c10d76199835c94c3179c2f483c70ade0eaa52fc5b10c2d29761e083bd070d296e1998335070d29661ee83d70bcd295e1f685d494ab15542854a5381ce29462638432949f072c1158246949b08ac0df44c9899210920cfc06f033e057236fc7590dbd292e07881188cb31d6432c470f81e2062c213864b89d2192c3874a498d66046a523c459086529164a2869a8df71bec1cb4a43823629060d38324947f114420c4a3d8e4e13b251dc2f3063628e649f8a04946f03b40748934946b131c21c4a3383c6085a502c0f1055d068e0d180808d07113450a4681889a2812130c2610d0119f63ad867c8ca7194c34146618cc20202518c3610a311abe20b81230839195632a80f10d5d28be36986b713dd28b62a685f68d4301d4126464d8c9a1a82515c085037528a61df83bd0c21289e2f8850c927324e410c469f8eb61a7a512c1db054d288e2a0850c944303145024a1f92be13b250ec2f303d227bc4a982169437086419189399272) (ReplayFast.packedGroup 6 0x238c43987f905e603140c4831d0d9e1b4c33e88cf823a2a8408b477d84f209fc21d877d08da116c46787e10fe21fbc0ca8a3a919f09e40628189064a1b3c369867d023a045c07888691136233c1798aa08efb09e413f843b138e1f843be87e50fd20bcc02c831d0d9e1b4c49e829912ea19f450287ef08b21fc40ca88b50236030406380ed15570b441698619044211e418941438f8607ac5558aad1562050c55bc85715670b1441f41438286112c21f84491566223449088c71202242c31383f709ee135c2fc8ab5803600643a24ab3932e2a6c447862d12192a6e310861f1109265e54d89969563200c557c2c510352ab641c8aa5858a208a0a1caa502852aae3df82c50fad2a96552887305be1fe2552ca9302c30b7c54a414382862a9443987f9018a0582553c6790cf624f434782ad0f56053c0f28063126d058647187ad115e0c045538a8d139a013c02a86b50d761b044fa82d305a2045c0b0812d04422aa610f8934954f039c0788901086626b426389190c3225644f74aa595262a6c54886210c3e21dc43e87e3110a031424a818b153a2a942ac8a98953b2a3454e80f111052a96180804b154624f455089cc95471c14391840f09da0cdc1ef838e95430154027893d11612a7e0f289a8953b0c04546811d01ce19e449e89ef080e222254dca09058a2a662f78886913315d4308417f8a52085c0f48898828705fc43987f9018a231c02c88e3115e2a3407889010602031402c80e70866131c30c87770ede25ec31d86530e0e0ab43d582d3023a07940a1818713522a5e19f840e82ff2a4c0bf8a95858a1f8a549c2c510b505fe0bf8a91858a223a547c6bb0dd610a20bfc0c505fa05fc51ec0f1147a19e408c8059132d28f60788a8885fb0314310861f0c3a21ec442888b092a062c34082ab87da19f451e417f818a17dc4cb80590556062c0bf8187150e13f417e8a8d823219e4544c93d13990cc613e85d485fb0f7c294833106020bf253fc5d50d3e1d3a51bc2c511150cc602c869b0dca2a141be837f06620f4419f89a903ce09cc10b42fd807a0164062893d05321eac4f7894d06fa1bbc3528a8505fa019c19f81c500550bf6162887710fa28da155c99700b217dc29480c5023a19e433d867f0cfa24f414c87070c9a1c9c1558a87092a13b420783ef067e2a144e680c5092a103c19784ed079e29fc17e8a36950b07940e182148557031402c811d0cfe19ac33c893d0a5213f41ef837f067e2734335805906fa0f44198864d007a03b454282fd0556085c10a827b038626a2542c7ab13de2a12543c2c511092a16335837d129a09ec0318666929b0f444a6804083d71f0c13f81eb103e215c42c87ff0f7620f43ef8a8708961124422884f0c3e2a12543c27903120c9436b872b0da619f43678975018a045c08e8059108a2a1c54682f515112a3630f884f151712544b34a898c32131c26684f7109d2a1e073884d150a187c427849514a213a2542ca09150717bc42841eb84fe07ac54187dd0fc21fe43da87db0ff609e4179844b08920c743f487f10d9e187c49e85f713de15343fa4a8390c61ff440087b7103a206c1798a130896112436a8809102619bc30f85f7141213f4294855f102a0f7c40c857f139f0a042ea486390c620e441d88210f720bcc509844b08921b3c4148831127a187c496c9ef0bee153441a486384f2218c3ec87bd0fae0bcc18e86cf0daa24f433789ef0fa622743e78447087a1f1444987cc90c709e40c4844b08920c94369869f0fce21cc43a886110d6187c2fb8a090a9a21b443781c713d51f9e13c8189064a1b5433786d30d3e1b3c4ba893d089210fc22582f3125a218c4e7890112320d9c54087e708612a062638618939f10fc4e789031126246a4e7c43f08922734073810d113217dc30f88f9135a241a44cc5290a9a156410c81c7121d218e46388c9117e230c30f84fd114a17dc4bf83df118a14a444c88c084ff29e43ee82d90fc107ae4e781eb0fba1f843fc87b50fb609e4179831d0d9e24f450289ef0fde224c3fa41eb86de218c3fe8801101620143db881d10360bcc50980c503121b3c36886d30daa24f414c868f0cfa19bc08b811d01da09fc5408a370b7e07ac1564a8180ce053c24a88130c3e2824456c5ef102909fe13f80630136053c24a88130c3e13f42fb8a0907fa14a440a88991031218e43187b90fb21ef43e087790f8e1f5c13c82f3063a1b3c36a86d7127a0a644ba866f0e5627bc3d587d3113a22943e787d5092a063c24c84ed09d20b4426784cb0c2e0fcc2b5899890c703140c4886310420bcc50986cf0da624f433e8a0513de045c417883501ce26b2431c189018a09e419286d30cfa045c07380f110ba21cc480892d135a246242ec2f70312031413c83250da619f408e8055009e045c3678299127a217445988e710ea22b451b485d818a062413c83250da619f408b811d00aa013c367893d0f4222b4431885d0f5626a23d0c189018a09e419286d30cfa047402a804f022e1b5c39586d10e0e1b3c49e892d0f5622b407680e914fe1e8430f85f70a9a236c45389a894ff031424a84ed081e0f3c19789a8939f273c3ee87e10ff21ed43ed87e90ff609e416c82f300b20c7436786d3127a1a7c4f787f5114a1fdc29e82190382071c3f98a7d8a8629ee287850d078601724e7c9cf14f3))) (q (ReplayFast.packedGroup 6 0x6ae19186cf0da61b5c49e89450cfa1ba439581ab10de2b644308879940a0abc43c886895b3112402c853d07da281c1bf840b09d908c6179897d0d9e1b5449e829912ea08c456bc2f313de28144e689ed055a185c30c80e701d203b40f386ed105e101c41a46ed87aa04fc13c82d90efe0b44094847904460564098805f0d121a1437686650e320d9402a81910cce0fcc1b1423185e625f4367893d04620e22537c53d0aea17524bec6f7106220dc3d0c195050a0c8a118c2f3139a281415680e703c608c445e882f11f2112c16c877f032a04a453788b4846317e42fd8433098e120c26e861902ae056404480830eee02f4067823100f224cc1cd81bf03821bdc3d047c384f20b643bf831d02521b440ac86ad00be090a3d0c82910621d7441b477f84f20b6418e82d30d821b421c4c2f3105a23b445d827905b20654226831d116a1b3c05e829912ee055a0f5c38903d50fde49e89ee87130aa430885f90bf617dc17b852907121dfc410886104f2016422583f710d203c450286b90d7619344fa821902321dee0e0892a87ef1dec3d0896f02f2055c0678100871328242af854d0b560f0c1df83f7079605740ac80cf02e604f4241843301060db402183888eff0bdc154877f127a1adc36787710c32131c27b87a10f86133441886f784f21bda3e1c82f11f209e44aa47a18c2210cc217896f06d60564452897f079616aa3bfc2f7140a27bc4e682ad01ce078c3bd882f06d223f413c82d90a4e0c742d8897c8ef7184421a843306d622944bf85ab077e0f2c27e848302b107ae433882d05b20bcc13c831d0d9e24f44ba8a05139a186452988ea82870aa43e1877b028607ac3e4877d10551dee13f87850f161dfc3bd82f3155a1f9c3d089c68e1f188454d849508760bf422d870e8557062c24a84490556254255fc6110bf217ec2d38ab4916327bc4a982128d4f0c0445889cc861b0c5c35382cd061a1f642f98ad4861b10ec1868abf0ff621d406282db03120bcc18f86cf0da624f433e8a05140e240c22d88c8957f2afc2f98ad0957f17cc55f4acd85e606245098acb8d9e1b4436986d7127a1c1c33e872b15892afe56682f30312284c36786d10da61b5c49e87070cfa1cac0628a07087618442fc85fb0b4e2b1400d801908da1bf2186c23510ce225c46588f70fda0bcc16d818914261db436786d70c3e187449e829912ea1cac47688f309320b4415682d30c2e09642b581e5025e0c32353c317157e0b3411a8acb0fb21ef43da82f305b62b5430f861d0f9e1f5414289db0d9e24f414c8975139a0ab416982d10c2e18640f381e5025a04ac2b58227099a1a9c07a4ad58c2217e42fd85a715a7006c00c875095972b2c3f08875018a0624568861f0c3a21ac4388449092a0bdc14283230d9e1b4436986d7128a1c1c33e872b0356103c340811d09da13a4437833710c2012c1ef8a6106ce0e22568c6110bf217ec2d38acf8036006442f4acb85e62b2c3fd8acd0c3e18743f887f7032a112414283230d9e1b4c49e89750dd228144f789cd0c321fbc3fa80e7098e101c21887e906be01644f94acd8c2217e42fd85a70e3f006c00c871e95970bcc062818914261b3c369893d0cfa28144f78a0715862b1c449c9031236224c4644ac9823a045c027805511612b1e062818905e6284c369867d140e1b3c49e8a0513de1b5c39586d10e0e187c4ae8ac5089223e44498906958b031408e8117009e0154562849509da103c1e7832f11612b1644f88d311612b0e2fb8ac1123615344644ac18c2217e42fd85a7139a006c00c80e70e6e0cd421a4abf90ce1f2c47b88f50fda0bcc50986cf0da624f44ba86e9140a27bc47588f1114a23cc3b6861f11da273430c80e7098e101c21888bb06be2af602c844d13e51db630885f90bf6169c0b0c01b0ed9050e3e1814302c220043ff87db10362acc55dc2c510052ace3db80c508760bcc0c48a130d9e1b4436986d7127a1c1c33e872b140a0474408845b08b22024409849509da0dcc207416182861f0c0b088390f72207c5528a8b8fba0314410843b04fe0bcc4e38a1308da116c3698831105e19f40788a0e82c3050c3e1816110ae1eec41e87df15660b7c062843b04f2062419286d30dae19f4395811d00b22114236845b109e2a2c426416182861f0c0b087bd0f6a1f5c3208a5b858a1efa320c2f305be09e418e86d70e5610ec320846d08b61f3c3e68495031e259a320c2f305be09e418e86cf127a27bc3e982990f561b5c395897508761f1452d87cf08b20da415681e31575019e0648067067e014c0e28640957725d430b85b10a4d2ae62f787d094b70bcc16f87c1092a063c27684e907c20fb416886170996088c355416188761f0c5568161111a22bc49087ad11c621cc3fc80c505be2ae4313890b060212540c58aa7023a045c0278055153e0ab435a86c114b52a7e0f38a9e957318442fc85fb156a2ac62d08a3d8bde244a1b8c8c708e6016427c853d15020864352877682c32a4c0b083708e1f1c3c4414371952610ec54a837108da116c5588a87092a1c3e266870e86e3031421d8a3d06e124de0788a8c86e310ec5588459150e0b140c58495018a1e3443b887d10f6016434086790cf619fc33e893d0d1e1c1c3268727029e103c276806306e22a144fc893695630b144414aad887609fc13c877d115e) (q (ReplayFast.packedGroup 6 0x18743ea82850c3e1f3c3e387790f820bcc11a89ef139a0ab43e980e703ce079421887770eea1dcc499863b0ce21bac3378323032e061404086650cd2192435486750dc603d4079843d099a18f421283570a7a0fb4029833f06fd03d607387cd01ea101c05a87c505aa14f41f682270ad21752218c61f0f9e186426384cd08661f320bfc38915a904460bf8111061b01c406e815c822317cc30e861f046a0c3417986b50d721aec49e86b70d821c1c326866b13ea1bac367877108620bcc09f82a90c2e18641ea84c70222065422484cd099e132c191828304ea0a1447f87a9010219943548689068a0b542b582270362007423bc0cf02ae0e4e4b78432868b04c405980e9022d04461ea82f30f3e227c48482850b6e16d42d983230302064432880810cca19a436e86a90e361b8c00083630df610fc078842906ae016429e833907c60dfa000c39308ee11e416a8227000207940da821104260164088810f0a720d14207443191da1e84479430d85e627bc502861d0c3e273415689ed01ce03b40f181e7061a10c43c2819508920c8c1418285041608244a688df115623fc48b8a9f080e031c46287a7823a0cfc33f866b06f51e1617982ad03ce273407680e713da27bc502889f11a623e44838909080e0a1445f832300b2112c29e877d832204143538665129a0cfc38d837b0dca1b9c4ba87070c32103c23b83628863187436786d30dae25d433e86e90e56185c30c85b1098e10c40ca843311fe23f456c85210a9a22f23aec3e713311d0629d86f28863187c21988f8861b23b447988eb11e206541428407064622ec36786d300b211344ba86e90c3227cc263835f086105fe30885f90bf615d42d3859d0b461d041c4830d02fd1d0617983db07ae0f6447084f9050a23540ca83230d9e24f44e68a0501ce29da186c2f30032006c00e871d050a14e41868335139a28144f782ad01ce1cdc39681e308b210e429384dd011217120bfc2f30bee14a40bf83db07b21d04470842f032a0a14468864194720c8a0bfc2f30032006c00e828502fe0c3635c893d0d6e19bc36787710baa0c8c30c83df032a131c27c875882ff2814560407f82860aa403f87e110ca219c3de8189061a0e2430f861d10d621c422482f7050a2b2c191407f82860aa4179807f0f821de43e487b5061a0b6c00f83890c3e18743e787d5050a276c367893d053225d44e682ad05a618640b580b503ca13344e8407f828605fc30e861f05e608d41548641061a007c03f8ac70fe21fdc0ca828506461b3c36986d7127a19f4374872b140a27bc4e68ad90fde1fd407384070fd101fe1798799112e232c3f682db14261b3c49e829912ea273435382ad05a2185c074807f03ca15ac376c0090d52089a320c8cd158e1faa0bfc143055205fc21d864107b60f5c46687eb09f22b320bfc143055205fc320c30d071318442fc85fb0b4e00420bfc8cd0fd6299446a84491599050e0a1817f01ba057401882a684631ba43958ad882ff09fc0bf87e11042219c3de8189155a031443181eb90ba22d20bfc27f0286007c00582f302fe187c30e81eb0f721f2c3e087790f8e1ed43e787d50c821bdc431818f0d9e1b5c3bf893d05321cac096812f055a0b4424c81e5044624a20f5c61f04fe07ac3ee882d159a2a2c43141eb84620bcc30e861f12fa1b3c49e89ef140a25d414c827f05a227344f6822101ce03a40768389158e07ac475840711e105fe179827f0286007c005817f0f721f2c3da86410dee218c45486cf127a27bc51687d282ff0bcc13f817f0fba20b40c48a131516031443186cf116a24f449642318efa1ecc3f6417f85e61bdc3678975053224f413f82d1139a27b430b8619044203a407683d5098e0e240bf877d0f6505fe17986f70d9e24f44f786d30d3e09e427b85f703d615340bf88a7154107ae0c482f30dee1b3c13f893d0f561b4c33e86d703d608c422489c687131f94555423184f21fb445d88430f4d07ae13f88ed0fe21f9c4e34143828607ac1cc808701160e8403c815d02b2033c09e41eb83d608c441088670f7a0bdc13c83890c3e18744358871032a06aa1c4c2790c2217e42fd8acf0b3616841df83cb10e221b40ae8159038e02f4067813d02ee13e443581950eba0c8c43086cf08b625d45308618846304fc17983890f721f043bc86f70d9e24f44ba86ed0c3e08c2376c2f30dee1b3c4ba8299127a0b6409f86110aea1dfc4e687c3016a059c0e28aaa871307ac17987850c3e18744be86cf0da61b5436b893d053225d433e86e90e562b5c3768829071220c441b879d832a2b62376c2f30f5627bc50289cd13da185c30c80e901da1bb23c2c2f30c2217e42fd8785127a1adc36787710dee186426387130b360efc27c897c8e27006400d87128f0b0bcc50289ef139a27b415680e901da078c0f38785105a20bc41a84591062065444e845b12fa1e74414489d8a92166c292801900360cd23cec6cf0da61b5c4ba867d0dd21cac30b8ad90b6220dc2a485208f0b1bdc36786d5053225d430b86ed0c3107ae44e81eb008a01243c2878b04f20b64179831d0d9e24f450284350f39227609f87b90f7a09e416c82f3063a1b3c36a893d12ea19bc4f787d3113a08c63e789cd0c321dfc0b584cd099602d409889a701e907ae0f5861f0c3a08c4410886710d621c413c819505ee) (ReplayFast.packedGroup 6 0xc52d430d84f6018c12142fd919a0e243b642ef905620dc2cd80f284171124270818b158903ce00887128097006438e400386020b14001804b110a220410580f3111618442ca8a9881e7208c13e80f3140a220c17784590a7a13f427b889907be131c2ea89810c3103ce411827d0d721adc33787710c32131c27b84f908da0f7c43d8a6f0c21012e105882311021124025887f01e6222c17e89ef055a22240f186110b16166c2fd801111390bf643f88810d761adc4fa87710c3213341778951140e1f8c05e815d0c220f2c2c585950bf60a9c00d801103c10bbe4418881132e116c43d40f390fa21dc3c6827d03fe03ca025c87f0c2217e42fd804b1116166c11ec01b0032004439f420b8c422a6c30e88810f1a21dc43e88231116112413e81ff009603ce1058a0513de273415688831112039c07481e5080e21ec02c853d07da03cc177864d0cde199c10c823d0ba90bbe1f684490e5219fc3b984ed140e185c2448491018e16cc494420b8d721aec35b866b13ea1cac3b88ad90c32185c43d84cd0b6216d4441888906ce153428f404b83fe09f443e88770f1a060c0c98669009628144f789cd0d4e220c4a6888901ce04240e2840710f614f44f98219013f1a94377404b84fa21f443b86b90d6e19bc3b886190c2e132c26684e70b6216d42d9888311121bec2c285d50a5214f453a887a80070c0411a804b0c42000c440404b858a01062fd86110b4e164c43f838900361d7a001c6211536187443b887d0892222c1058003009607fc43e88770f1a1f8c0208a0513de2734441888901ce101c43d805907da03cc14382ef140e02f40ab815d0252017c16986c1013d0bbe33c867f0532199c169805f14e103ce02c89cd01da1124353894d018e03ca020c4490d6a1aec35b830d0d8227d43b8868905a618640b484790689000e0ff887d0f1a062c0c181930cca020433486890d521b8c0018a0513de273444180411112039c0748109080e21ec4f986e5053225d4169861908f204c2001c6b50d6e1b043b882d305a2186430b84790ad6000a105c6210c3a222c0ff8a9b089221f443b878d04160cfc177804b85fa03143878495153a012c02780550d4e24f435b8aa30ee2153430b85b511110cfe0ff844910fa21dc3c686c90d961b841868a0513de273415688830082222407380e903ca18f4203804f018e21ec079c11d01e627ca186c6bb0d6e1cac3b886190c2e133c26585b30cca18fc1f9849109d9082e0c5818303260bbc363866083ff079c2db82ad12b2185a000c001055207ae18b82cc81eb0374067874480df11642fb405390ca03d2000c05311ee1f6443a800110760b6403787fb155a062406287e703d501be09f806f0fb101f62f7891480df0bcc37b86cf127a28144ba806f139a1dfc30c80e901da11e409883630d161c82037c2f30dee1b3c49e86d30cfa25d414c82d911ee065422488e711661ec447b8ac90182031c555807d0d4d000617987d911ee000403787fb0312031450986cf0da624f433e8a0513de281c4818111923623242a6807f88b617da037c30d11ee000417987d911ce22cc3d8807f087601bc502890308b611644648111121906ae02c82850a7a2862088c19500b20bcc4e68111055a0c8c0f381e50da61b5433e811d017a031c0ae89a900be050e1f7866680df10ec17987d911ce1ec447b86b50d761adc36089f50dd61dc40a1890d08b211b448188c901e2135402c84290232131c08d8361017a13e40c0819102ae0574094806f00ea10142e4817f8c2e0b5412c856b01021d1c1b24143927a1b3c09f82f30fb223dc0ca8323050609d414286b70ee21aec4fa86b90c9a1ad4360843b11ce22cc3d886190c2e133426784cb12060204332845b0e8e1a24464834500b2281c16a811b018e15ac4d48365036a26da03fc001046a0bcc3ec88e911ce22cc3d8807f140a27bc561891b00b2112c2fb897f0a9214a448a891f067a0a1450c890d09ee131c17989ef140a273415681e703561b64191407f8d6e1dc4179807f0c32243426384f680030bcc3ec80010ff606240628a130d9e1b4c49e867d140a27bc503889280030c342f982350fb2000417989ef1236281448188e711661ec44e682ad01ce079c20388c902fe2434314891f050a14f40a181ab8896016407682f30ef905fe17989cd01ce0654088814386461b3c4ba8a510c310446225805905e60ab40f389cd01da27bc502828304161a9c4a680c70f4d03ce335867e80031adc3b8893d0d9e1aec37586b90cd6193435a87070d820bcc3ec88e711661ec430b8619098e01fc486862909ea247c1ef82850b6e16d42d983230302064432880810cca19a436e86a90e361b8c00083630df610fc078842906ae016429e833906fd01fe35b877105e618642638617127a1b3c35d89f50d6a1b0409f87d911ce1ec415481950892133426784cb0646240c1418275010219943548689068a0b542b58227036211dc3a94053828601fc029886510ce1ef407980f587122b42079c61f0c3a21ac438819505ee0a140d5405382221f2c18687c902fe17cc30e87d5050a187c3e787c70ef21f0417982a900a61ad449e86b70e0e1b3c3b883230c2e18640cb81850b6e16cc26384cd0996139427186690df61f341c985f1075a055c0ac80bd00de103c02181ff066e0ce41c787c480a7)))) (q (q (ReplayFast.packedGroup 6 0x284c36786d10dae24f414c89750d1e1cac15682d10c32185c0a7849909da096c2b58095041d1a56179831f0d9e24f414c8975139a0ab416882d30062186430b80e901da096c0db8479026207c434a86889087004400d80190e2d00c617a8002800300040188859057a2482350c53d14ad15de34981f2806300044218030860b16d430a41e189d6173430d41758b6615dc2e8413d860a1862072c34b14a900c647a80310bf223942fd834515621842018c85700620adc446406b8a6616d44c1403190ae21cc47288e30f5a1f5c47a88af01ca2474311890b05ea04f441c82790f861b3c36886d30dae25d4347867d0d3e1cac3bf890100d61fe42fc85fb0c120d141d681751226071c01881e1123214bc30b8619043216e42de8055041d07860fc885d0a52152c10c8059118d00c607a82a702ba00c40f041758f5e05d42a0855506d611cc07f41758a1a142c0e883c501ea0572035c2d908920654062849512a2283c105814d029e13b4095812d00d60fd407b86770e0504f6224819510e623942ce85f90bf60d1409e87f905b6031424a8a130da21b5c34787070e56053c20784ed00be0cdc1ef83cc827b17e447285fb068a01d40ae8159054a03d40678173027a1a840ba81bd0569039642b88f501ca28f242eca5f0a4109b60448083054108ce4c085d081cb17243eb831710e6039441c82d90f8608cc0e0885d0a521f5c14286d30dd21a7c33e85c911ca23d415380bd0bf218242fd8511068a15e419b834b1232231c02c844b06f6085c08c835f03c6039c15a852704da171242ec7d704660704304850c84670a1416c87c30da61a7c1ab88c710ba1514119485d850a1f0c369869f06ae231c47286090bf217ec285834b068908ce2bc891881cb23940ed85a3054e17e42fd8511068a00dc1e2824d049e097411982a1002e020c09e815901c9210e00086dd0fcf0af442547c385ea1bda0b0c01102c11ece17a8a128c6f090c11f806d044618dc32e47a983c6039c15a423d90fe08f238fc0110e3d03fe07f84348f4f0d7c3d0c5b10a3d1e7629485590a86218443782318b6a08c23c6c2f905f619223c2c6cf12ea1dfa3b9c0c5092a254433d870714191b7636e8001057a1dca3bfc2f513791df60ca81890fe11dce30885f90bf61db42d08a828edb212400d801100321d0a371c285032a1b8c19146dd8002187436e875f857a215236ec0010dba1d5615e883c8e9f109c38586788e8f1c1c207423187da174c3ab874f0eaa194c11846dd8c42000436e8721857a20fa07fc0ff09ba10ba36ec4e3057a1b72389c8fb038e20ba387c5430a191b8e36b872b0da61ba433e879c8dbb0a1430f884f032a0bd419186cf0da61b5c4ba867d0dd21cac0018ad910a6211436e86e1937a213236ec54d0c3a197c54146c98a3e149413585c48cbf0d9c4f8851f04d617140fe856f03721432323c48909221bea31fc5750b6217422bcc2f509cf0c74272c76b0005138e15e87ba88ef0fbc1f0820e886319ac33785d50ba615d42d8850b0a3e0cdc1af8374800716d430b40018002000c548892087731ba43a7432988b62822001c00100062a4c439406580222b3a001c00100060c041948065123a0e4e47286110b16166c2fd834486e31674308406591ea1f5c034883904fa019448588e50c2217e42fd83450b420efc48984f909fa071c26383710c32115c3b889010d6e28121a2c011156901a6472834480cb238c3d688af071e01a43fc889900c90e3e4728839068b0e2455f433f810219943548689044e04c416a432991ea1f5c446862712161124312891d11c61eb4457832904fa01a43fc80650afe15e42c28913067e24f44ba8a0513de273415686191202246407381e3098e27c42398432867f19e4372833f00aa064c1f9820b0cbe02f402f815c867f07fc47187ad115e083c30c877712f628144f789cd055a1a9c480891901da078c027894d13e227cc463420f8996133c4cc420b80aa064c08e406988920b7c062818b092a082c55388ce80cb09f40ff844911c61eb4457820f127a25d44e682ad0c32185c07481e5099616cc03280bd018e0414083815d0d4e190c02f83f30df6199c248872909d901964e680e90892019435381c500d1019613e805503260fcc08e867f0cce0194030892880d3273407686a70cd2013c37d83e7092201a41a186470771083e13e81ff11c61eb4457820f017a0304063815d02ae017c09483450d6a1b0416a82210446190c31e833e868b27343538105020e0fcc32f433f8d721adc3b886190996133c37d864907ce01540c98666841f1d2c33c827d03fe112447188af068a07140e1833f03261a9c4d486b7151a1dc4107861909ce17521a2c69b03fe11242f78913068a1ddc4bd8a0513de0ab4480891903c627c4463835780b214f410c43458e961a6c33c88e3115e186430b84cd0b6216d44808919068a084c10c85d503ca013c273833e868b14a429e851f06ce231a194c88d0c4a2474313890b11c61eb44578839068a0ca43fc82ab118e082c49e8975140a27bc4e686191202246407384c71391082e24a818b03fe112433c87050e46082c24c84e909da1adc26587710c2e16cc26783f313310ca62fd85f911ca0ca41ab82a503b2057403a8ab486af239415389fb003603d21a2c8390b4628f219fc11d022e01544d440038002) (q (ReplayFast.packedGroup 6 0x219c579887115ef21cc2a785f70c3a21d42f582a5135621b2579caf110ce2b9c430854f01c22bcc3f04af583a226aa579c2bd107a0b1442d81890e232b8c40082f70e212bc62f68449087e21d4435886915df187c0374ae795c620042a7844b089a1114439886710d621a4037861f0c5a18a443a885b10e217ac142886d01c2074415e87e1107a1434174857105ee276c30186cf09ae24f44978a4695c70b24439406590ca17ec2fc8ae913fe019243cc865094e2b8a394c18b022d153e439872910e60b2c2a7479d92ea26f22a7c79d0a9e219c2f6887510e617bc436886510f221c430e81af8b2a06bc28548798f7a21cc162885b057a20f417b8aef10de153c4338873058a216c1428ae710d60654371832310c21b3c49e887895df21cc162885b15ce21ac0ca866c927f27bc49f83228cdb14cc14285b50cd908c62998285032a08c23cec54f10ce21cc2f7886d058a216c573886b0aa621c457687bd050a06543ce4aed859621ca573c54f10ce17b443a85ef10da21cc572c61f14c129065208ab4959f1b4c18d4a6190ca17ec2fc8ae900ca263625986108f1708cc562454f90e6153c394c2c91001153e439875510e6153c20d846b0f7a119c4308059131a21b42f58875083a262c43584bd0fc2062c229886908762b922a7c873131a21b42f5887510ca153c23383490832129c5734711850a0c8c367893d12ea1c44001886e8e2321e43aa454f866e21cc4c6886d0bd621d44c5886b10c21c443c58419114a121c4388537057a20f42a7862110b60b2417b82cb10021ef40d5c44d0355153e1f685f70a9e0b14165880110b61ef402c8195089a0dfc276866b8cd61ca24adc28506ad1e2e439845310d211ac3de898d10da17ac43a898b058a298442d895b0ea91c46430833710e6263443685eb10ea262c43588650f1621bc1b5852d15da2bbc434844106c217e45308065084a2b3c388846b0cd61ef41bd82c900b22002577c98b08a610bc21a817909b92bb64c6886d0bd62bae2fd887495d321942c785a100c92a3e1b08a8e931b26341534ad9823619e449e8ad895cb03c408d86790e1629ca4ecc9d905612636439878b0382075c0ed81d1100220845728875058a0af4165885b107a1ef41738279131a21ac0ca83250d9e1b4c36b870b0cfa1cac57584670bea114c5748369158621ba575c86b083610641a6848710c2113402c811b09d2294c539498d8382118c20d898f069a1f84430818915d61a7c369898c95d701641ab89b710e221bc314897e95d311ac23387bd10c2065402c8535127324e41924ae590ca2b9425384b915cf17e40324ae590ca17e420e85fb06a60192571c4b900c929ce4348a6114e5250e43782f712852b8633786d495bf114c21743cd87f20f3256ec67d02392ace5028ab309a92b6e31485f70a92157c1b54ad985ee0aba336c1e905ee0c8c28d866d0da92b5e15e885895ab05b40804ad38cda1ae2568c417083200dc1ac4acf88360f0420c4acd809e030c08e473b838e27ac1fb869a8a3b147439d897b13dd2b2e06d82a695931d342e84ac78cfa1c9a562c4cd0c291e9e3858975084a1e9c30a4ac38a4a147c560c26b03f929a60ed8a68957f18a41fe846d09f915a616980b505a20b4c2b481310d161bea55ac0c50312281a547ca8f05612ace37586ba95371fd406e8a9a95631f7c06e8742955b03f44d648a9819e0a9a1e8c3cf07a222a41dc837c92cb0a144b24aab86022a9e4de8aa392b22812550c301153b27bc4ac800282cb04bc0b24a9b8fea033c3964a91817a2892546c0dd019e1d6a17fc0ed05fd2a2e1808616950716ec30b4183830603b408d4a778b66185a538c16705a5235e3f880cf01ba1d623d1c8d711461e8c4cc4a6f86020ab450281e313e2240a52fca5f0c7a27f602789fc94cb04c41694a5f838607941094a5b855a2a7c1574a57832219223d4c7a90235072602781c9043106ce10c81b3042d07ce0f982168f531ea410b42ff85fe0aba528c0c1125128a6474801b002200643a94a198bf60582507c195063d05864668160941b17ec4b7c5f90f9200444b749f38bf217ec11e404b93a2012a4f6c23d0b36222a0c3c055030e04724e4c59d0b4e27224e8c5950b422726470801b0022006400e404b922223642cd801b0022012a449c59d1125271e41b8595106501060208822932f09f414288229307033c06e885e92fb01540c8811c92df1f242fc85fb15a5253616d818f063d24b60e689fb00351d4606780dd0ea1237e24484e8919f00f401d811a91530f3c1ea85d2913b0ec41d7840e9127168c488465f879e0f4c27544df93de05fa23dc5450cbd0f2e31c871906c50bce0c982f282cb1224265847a827b05ac09e416382c6059430c430387aa0f4c30a42f380aa0a1c1f9866282ef133c09e4095860616dc30b400180022004407881d10360af455d87ff05e6224c3db88050f02202c0bb83cb1566284c36789750c32131c27b85f71026025440c85ef0aa620521e5c6110bf217ec421859b0b4e20643fe82d90d2905de0ca818910261f6c30885f90bf6210c51483cb09fa13e40ac845902ee137a421c80d1085224e3db88050f02202c310861f0c3a200c4098819032a025434a82d90ffa224c45648998b621482449c1db0b46289a431c9cd0d66283a04ac19508920bcc16d80c5092a) (ReplayFast.packedGroup 6 0x245416582bd02022b8e2f788f6820310bc4c28179168200340804a41937610d444cc8a106d516360f188988547167c2c68a28853f0a7c04282a290cf13344334341865e0d0223bc3d308ed0d6e520835a8ebb0f5457143cf879e1d7249ac03f1269299e1e98a66841f0f4c1074895840200020c6c18d11291e963c087a4946314ac51842958b3e0a52587c545161d02962af80a495b7012456d40e58b2e0392177c9c905dd09865988260951b165458949d181c22a323a8c0d70ea127262c989c8938f163c4e848939126271a5b0c62506e103ce41580f2868b23941a24b178bfe2c5a03bc3c500ed0db6024836c86d701241b5487983be21e42854993817a264a5afc0a900852d761a6841a8e5303c4221872896b7069c08b4b5983d22a3a5abc5750c0d2d5625084ad00352d4e369832296a3164c3084ab3899a2aca5a7c07503750bf617e882c8cbb147c364839f0ade19721b4c04906d12d3625f8610969714c42da854e83eb07d42904b4987de065c2764b47826e056a1a0c33b068224a21dfc5e10bce0efc0568402965317a459485e696731fcc06e8b38968b04dc05d4b43897612a40084b41883610641e08358967f02dc20e4b3d8e6617423c5c52b0b6a1e2a59dc2f90b7a185a584c3c30bd115f62be8b0896731c7406787f2966f243430e8908966b23dc30e88f296672ccc3158621123d2cce445861d111d2cc6314862d11152cbe440862111ed2cb620c841701a60cca595c4cd09a90986442862b121104561308114965315bc2e3451b8a56146a593cb27165223b422188ea9653112421f88f8964f1f2c3e7843d0f990d760ca8b18805f00bc1ae4b258bde24123f5c5730b891c7e3f5871e964717cc3084b218a8617fc364454f86c21104266854e963f113c2578ad0963b23942c785a106892c6e472859b0b160d1258cc059089a047258bc5fd0c0228a258ac2df05a5123624684cb09d12c4e2a0850a962315044a449fb8b82148214ac29513f52c3e4f88ac114e921e602e839f10f12c362298418961706541924b098a562ba2540c97515012c1e2dc8998960b1dac507493583ce079449a46bd8d7a0ac2581c17902012be60e0850e951f03c42228a8e94432614277841888fb07a457c8002814b11b431483fd070e0e340178043014a029c55f84fb08fa2882580c195137a046c329877695ff186449884e895fb114c56f8435130a05e420c8afb88fa137257cc95905652bde314806e95e7039c21942338466185a578c0c1018e18e21dcc5d507720dfa576c0e1131d2bae05e811295d3000c2da823295cf15d43874ae588ce26ea571c5b70b66266256ec31f034e046a56cc18b12952a4e0e0895a94f314ac2da8518936b14ac4da4a318b6a28c24abc4e10c6510ae30c8957085529ce2a9850e94c30b9c18e4a41940201724e9c3ed09d5261621a842f02f202dc08049818c3626043f0498392ea000a4afc5cd0c2d21864af84ea8cbb1c3c430850a80db194432e806c92d70be413b83229287198436382ec916b129c20c475d87e61d7243cc5530a160eec439c5e90bbe098c2e348698abe01fa433c443141e25ac36748658ed62552430c03900b9217e4af832290030c8c3b589d28fc30fb429e85d28eab0fb433647398afe174236ec467145919b622384ec8a9f146439c86eb084910c62a1806e85571a941ab4231850a2612032c28503122902029c87300ca219c2f685ef10ea21b45728873058a10c4435866d00ca219c2f7886d0bda21d42a7805313061f84118887115da1ef44398ae31002026436e82ab098621841e087118ab2142a336c06510ce17bc43685ed10ea2ba4218c06510ce17b4575423190e6219403288670bda17bc43a886d0c3a154c0d7406580a6153c06980e310bd014e439843100a621d42f5886d0a86154c4378871152617b4433854f01b61ef407087e115c620040c4866d0ea9014e21885f108622b8c400886910e2014c43385ef10da150c2ac886f10c2298443582cb058a1ef4118885a80a721a4438843100a622d443681d100c9014e38880530b2621e245aca9315c6200441081c704fa153c06d87bd01c21f840c48a79057a20f445a88610a9a250a45acae310020d5c34f86d313b521a6218855310da17bc43388650e22166c2c585fb00351c4630885f910f110c62188aed0f7910c64398ae715c620042a780bd116a21c421888750bda17ac433886d054a038416287e10a1e216c1748189069a259443086d300b22b72218c8b510e22b9c57188010a9e02f443482c510b610c430f886b032a29cc43082bd0e2220f2539c195050a01641f6853d023a19fc33e866f0da61c9c2e983230c2613aa218cae310020a142a780bd0bee01bc229845b10d6219c43081950bde0fb4118853d140e21b443784310cfd21a63aa886901e22b9c53986bb055e0bdc5494a7390d203c457188010a9e02f44fa86eb023229cc02c861f10c211b42fb4ad38a6607a42da82b115a6146a45ac8b515e221d430e886515b2219c2f781af10d92b6645a8ae715c62004229846308ce21a443080590a9e0af416280e1107a216c3be80f115b12bc62a785ed0bd6219c436841303a2143a45acae715c620042a780bd057a20f42fb861d0c5218ac43a886b10b617b42f5819510ce21b457b80e1129209fc45a4ae788762b9c430887315e2))) (q (q (ReplayFast.packedGroup 6 0x163c2d089c0949f269c28749f182ae056c0b680a1035927b62288b78917312b422788b90022006419a842e9383004400c801b0e6d26d600c801100361d624d3c35506a625b61d5801900360cca4b4c0e5068924b61a783328b1712a425d83448093222c2c589ec808b0114024843491d30dac21748e591da12dc3f648e1837207f246ec8c3088a23f246cc9c1042d21860ca8861063d0406080843482df2c0c2174047808e05ba3c6c0470f1904d6023813491ab011c5a148d1808e2e0a466c04716fd22e60238b548aef011c2bb41af808e06ba449c0471259004602380108033011c00c4389808e0e223c8c0470f21006e023801a8de3011c378419b808e066a185c0470615023e023808e8333011c0cc4483890610ca016c02d083d21fe1a985ff109318041a2482b882e00dc20c480d894e12e41a247c986be10d23cbc45112491e562fc85fb06891d9625984a30e6717e41a246cd816a04c44d380f68c57154c57b45d39242243422c89028b8b18a452045bf912620ec2cc891e8b03246448088c713e2244a2b0c8f50ff212f449043b189d20ec4275451b88b610da27dc5fd1241117e2e2832287af008c2df43a380720d621d0c0210b7d011e53c804711c90e662c0849f0c0d0a8e0f489b4851b25b40014087850a15e2023c08711d2011c46e85610519011e023808711d220ac15e884908be0a8a043c2bd010d011e15e804711d2021e1518849010e2374046caa1011717f4029408787ae17c4527404785460b1443f8201011a0af4424828d0ac22374023823103b61e5c1d0808b010e0e8c1cc82e905ba1c7c02988a9144a03743668765037d117e2da853304fa160c1ecc5d10e66249a1ebc2bd07ae23541ec88d105460b1443f828510920bdc28d83db947225521ecc2a3058a21fc1ec83db15be233427d845b08be22e43e486e305ee1e5227dc3d907b610ba1ebc3d907b60f5c4688459085d0f5e16587c9058a0af4424887f07ae11b42fa88b9149e2d6446e43d785460bdc14283d707b613ec0be86408b8b2b842e945618a86293a151c8e50546146a1eec79d12a90a8e47288e105461874474862b05190a8e47282a311c20f5c1ee85df0ac215242af880d11ba22e42e288d116b21e5615e88488b8b239431588d907b20f6c56f85c48c57021c15188e107ae0f7447285530bc602342ef862b0f2a252414e479d8f3a1b3a39dc1e905650a8e4728a7911c20e841d182a311b2012c2cc8b6510560af44248553149e23740f48ae30b5f09e41738968854729e447082a30b5e0af439d4ae3858a21fa39dc54911ba20ac39d82c504f221fa39dc84910560b1439d887e8b5f13fc1d183990b5e1874100808d010e0f5c1ee85e7058a0a72151c8e1074227242f582a294f31e544064a4f87b20f7428f4a3b831228ea39dc2f70e751e5616488e48b8b17bc466451b85961f22187c0e905610a362f588d883971b0435a416f897e12ac00d415988da11641b44135802a18041158b8517261e5409a830f051a0564295816f04e2073412682bd037e15d40f1891d0b8a072c3a589451232146c48945c58396174216bc5ed051f17ac47741cb8b6a24620b7cb85045617120acc28f0b3e092a09ac7950aee0054300822b170a2e4c57182d7149e05bc53c81cb051a093409a8158949f293c5c642d795c615dc302860104562e145c982d7026a0a345be4ae3840229e61158b85039a091c0df825f008d1e5630087948f1b15dc2f58577170218041158b85172617b447745c5839a091a214c43f085115de300822b170a2e4c5c08577170617120acc3c702b117165718914885303c4214457784562e140e6824c860b25144ba8a79060a0d7c536426384c61712149c5770f190a3600a8a4f05260a325ccc913172f17ac4904b958bd6221a5c9c1cf16fe09324ffc5eb121d16960e785a513fd2db65b382f716d92e46409828512112e3e2f58910971b17ac40a4b8b86ae0fb453f4b898bd624125c3c5c916f614dc40a4b7f8b222dfa5c2c60100ea1e52400c28510012e0e2d38593003510ae409880910221ffc40b87b7099a0d84078842a970307344a74b7f8b4a006a5bbc813101220445bb88168dc31b844274b7d902a17ac40e452b8a562df4487853312212df62978539122d14ae40a88190a56205a5bdcb7b0a7214f44604b7b922214ec4624b79869212ec20b40df869e037c20d4b77969620625bac30105590ea61cf83a896e7076c4a74b718b361db25b7c1d1054d2dae2c5861096d3064c02a811a93ef1624286483d8bd621423d3c2c510ad124e17b82f5107a17f442c84930bd62d9a249cb6b099a27dc0ca82f705ea20f42fe88590bfe18043b680e510aa124c274872312ea0c145b485450f4d124e243849310962494233885696d70bdc17a883d0bfa17fc300876d062e13845b58b6f10a20394319832910ad2dbe17b82f5107a17f45b6c5eb10b127de17b82f5107a17f442c85ff0c021db4221844d0892215c5b5884510960d244fb83c70bd61c4442846758cca19d407b4b6b85ee21325b4c2f710a52d9e17b8850966b1b6450749bb91e62cd44dd44418936063c266844115fd180e1d383a50c052d962cb858914512d8e17b8858959f1a7c567451d83d214bc28e4b4388322d0c5a048278a76209a589c11b0d660aca520ca410bee157c2a9854906d6) (ReplayFast.packedGroup 6 0x2f4c07c87d50ac610f455c44e38c3a283425f835b8b361842109c59503ae155c28640f997a61f3c2b182c90f6e084c593844701f21f12109cbd30f9e158c271835b092a1ed4109875115722f7e0e882bd0f7626fc3e9870f0b422832109cbd30f9e158c27182131571138e17b84e286b7158c5e987cf06b62c9c22387c5059203e655c87b7057a1eec07c8821937e1f4a1adc56317a62f845ef856317a62ae45e987cf054a080405e85c9057a1eec4df87d30a862f341af850f066e00dc207835b0e0a11ec38588210f992f7e5e98ab90ac62f4c5ef8be185921eda5efc56317a61f3c109c2a7050a08042e481db0f720af43dd89bf0fa6150c5e6835f0e060c7436786d50e16084c41087c501f21f32381c2d90115158e5e987d680ff158c03f402b809e00aa32dc449081e13b408e809b113a0dcc1fa805b0cb61c0a5eec4bf095608f25edc61717b618625dbc04f02390a2e0788bb68347068c14543e789220f9c27641e186462e4c26781e097b7133c3ae4bd9927a25d415686170b7207c2040c0810c2d0c6626583190c312f5e2ac850c97a70b1c0394bc782e213724e7c85310aa21345a58844832f14dc2bf83ed139d0616267818481030c8c2768255010102760cb8323013a13b2571c5f915c5186e1ea83d30c352bee0c782e5063d01ce1658072953b17b448649bf85ee2a72039c90b059601ca2d5cb0d08360d341b58adf086a05e457d407380e622321f4c3c30b5501ce1658072819715644e5407381960aec5e980731036215c490890105ee26f43bb893307d11e760c782e9063d0fa617b8a611072036c5e3407382420bdc5e980cb00e624044df879d0ff10f3e1e783650d561d241f4866897a7206c5e980cb00e60aec42b82f7124217ac06d891317aa1b3c5308bac97ab24f44ba82af125f294c30c45df925e26b2057c5df015e178243aca610f8621d25e9c0cb00e6036c20c8bd18bf220325e7c5ed11012f362a18ac10d92163c3874bcb86a2144a5e1c2ad10bb078c42e4bb78c9e0aba272c4e512992e4e3ae861692bf18744c446d98db22dd2358c0b50dd911a61b48bbc81970b2c065443d8c3a2f0a065c0cb11190c860f48b748197032c40d4081813a02044af86b10515032e5da80cb02420bdc47a85ed124213fc5e586cf0dae24f44ba872b087a185c15689ef0b62078c48c8581088e0c842a08520887b133421e40cb8ff2206c06580d7024224045da82f7137a1ddc49982a703b620e413c8bb70639032e40d88f5173e04845da82f701ae01cc23484c70196014c51288390dee1b3c49e8b8395e62732065c0d7019629e65d882a688d30bdc23446d98d6e1dc430c446981ae17f4512805310721b6437b4437927a24bc21b4123813613b207cc3670a8a11ec5608b828197032c07c4073824611ac039890a8883129c53c4073824611ac44682bb00e6048c204845508d211ac5c9885705ee2f3448088c7088224825e6c2bb024611ac22a807308122e4c42b890105ee1e763ce8bcb929a022a42fc28510be274a091c2cb02452f263028909166e2f0e2a981ae8247048c4854bc18a8a26c2091c12305962232091c1230596206a091c2cb024511765cf88f4824701cc21d812105ee23d43fc8495031e048c48084cd15fd048e03987f9031e23d409082f7087611744638321176a2f0441c812314492f0617b827905ca0c8c49f89a10d9e24642d8893d0a82298e531852082430aec42b4073824211ac485812108d601cc44640d98a160eec2014073824211ac15d8073103611ac06c8bc305ee2f0449089bd0eee24cc5308839178f28945e2c5eb12252f0e235885680e701cc0904bc188aa11ac48041278bf217ec4d3841c80e711a40938072977f00cc1ac4bbd8a86003a07cc0f916892eee48c8ac38a6a231a530c27914c12b06292851f03722b02090c2cb0241003e5618525001e06e453e4121911a048440d4bb983b20a9a5d9c5b10a47078c291412185762ecc0908123176a2894153883903be074413c8745176e0c745a286cf0176014c14c8976976f20e417382d916f12dfe5bf82a6976b28f447a4bb385ee215a5d8c1df03a21d125d7c279175b289441c49798022017221ec43d12f12eae47e808711fd06fe10e81be9753133447e4ba78b62186a4f4c54513d12e961a68555070d237e26588de974716741274ba18bda23d25cfc5ed12412e7630b8b3b0b72083a5cdc61d0b3a17e42fd8611097e26d25c9c7f908d61fb25c2c5f913810c6618c84e8970716542aa850c96ff07440ef873e8e6f240c39b82e703b220ba1d8c4e90762122436d4821899a1092357c82f0efe2082039c4bd01b205742fc85fb00e61abc4d383c506b101ce2fd85f9002212fc039815c830b0614274432192161254446818f123a0a1450a872f12660c8417482db16f3022c4904b558bda223a32ec5430cb929c617a87858f0a25322b4ca710ad119160708644968700dc2874b038b2214424d7c29b0bd107761aa81dd0a211f862cb8589068902be057840283ab07544d7458d8022006400d871c84270a1429e864d0cde084c2c687e081ab0354065874495ef12b41a241f983f214923f0c2850fc122e625088b88aa315441b385248d9b12ac25f876c82cf059c3664ae3895612fc1a24ae1930a106a123c2d5043a091a53cc4b9136927a61a689cb13d2)) (q (ReplayFast.packedGroup 6 0x122404b808b000e01461678605057a0b240728001155601ea003c1950892014400381950c0a0c8c4b58271050a0af416482cf00021e043ff87db0ffa2014405815110c603b407480cf01ba2f6c33287170eee1a240e6863b0262091a028c19508920af41648051000f1b3c369829912ea19f430d81770c2e02544678b930b6600140034051832a1124191896b050a1e043ff87fd100a202c555886301da03a44d98bdb1022039c4cc86650c921ddc34486530c7604c408e82d5044a18f400f80510e2e202405d845b090502e606e801c813b1f6c3fe878d019e037438b409781f2024c206802280f702642fd85f9054e2f1c17786110c3a17cc41b88ff085e26cc0ec8433066a02e44f84023832a1124011807b0246025c132809c82471b4c36b867d0e56048c08e407b88920654040807b017a031415e82c902fe015414183230da61b5c34f872b169203940b9820e82ff1f6c3fe88190c3a167430885fb0bf212fc421408185120fcc50f832280470654224802300760af43c340238bfa014c0ca82670f660c8c2248aff099e132c1e9825101021c8c3978725127a25d432987070c2e0474207825500460cbc3248659057a016c0d186a701cb17ec2fc82ef0529016e1978023050a1d7419c805a81030b2422481950bfa0944029826706462bfc26783d3057a020407287ff03460954129861712b22dd2072c19504ce1ecc191844915fe133426784cb07a6131c13a86650d1217ec2fc82ef052a218c07380e9026205fc13b80e482ff10f411f850d11fe17d421940e58892065457f80e502fd09de027811d0cf224f414c897509bd02060ca832308922bfc1e982850ffe020443187770ede03a4329870704ee0474011840e84a3014c0ca82670f660c8c2248aff099e132c1e980bd018e030415e82c904a21c8c49e829912ea185c12a833f0cca0a1434487ff0f4a04c45ba81b705a909462248195017a0af406080c700a6099c19182710f662bfc26783d304ee17ec2fc82a705de08fc14a83ad03461f6c3fe884304a22d3a1d6c0c1018e02f4224819515fe133c26583d304ea1994344813102e605fe26783d30d4e1ad435b86c10ee205fc5ce83ad0bde163213bc4ed06462bfc26784cb07a609dc14283e70b9a173c33487a5100a020437d876f044a15b2133c44915fe133c1e986cf0da61b5c49e829912ea19f439588cf044202f406280c70182099c164833f857a17ec2fc817305de0a5435387db1032210c30e8b4c852b1f7c42a86cd0c3a1842133c61715fe133c26583d30b6e0f9c2d98bdb000f001c19f4265958e0472015c89d075e0ed438287090056092e49e8a5a847f10f40ed88368443112427688df0d9e1b4436989750e0e19f404d403b807a00ec01f8b12842706545f0420f843208440f481e515e21cf42f7853e81371124467861b023a103c44e832f0135041e0f38211020e0aca0b9c825144a03962f788a28127024c050c2f50115026e1b98bdb02b5024e04987f9092a03e406288e3032a1124050891d01361ddc3b787751266194c383872b064625ac08e840f030a02743aa828507ad026e050891d01261fe424a80f9018a1eb445781950892039436986d70cfa1cac08e88df030a13b41f3861701361d72072c0e50ff1028604987f9092a03e406287ad11c6065422485c901421ddc3b787751266194c383872b06460474207818509da0274011889d06e60fd432d86ff04ea1942050c5c901261fe424a80f9018a1eb445788e3032a11240b986d10da61b5c383867d0e56103c08e88df030a13b404d889d014105ce04987f901f203963d9808a81430dcc0ad409381f2024c31a88e3115e1eb448e806910720a040ca844906461b3c36886d30dae25d4356867d0e56237c1f380a1090e17f430880530aea2f6c16c8060814311240ca86d70e560f9c46f86cf12ea061427683f3172501a65718068812702841098bb480c3090c11f80610126088c1108a51023903660e982950f290286050881a8103061404040a181f2065405087230e5e25d4499832304f203645e98619098e133407240d981f20654050872f12660c8c329835d017a2ebc5da40a181f2028436786d312ea19f406c88c702e62ed20afc8c70c32133448088af0c2e2e742d8815f123105ce2fc85fb12d103960728bb482b70fd438086ff0db62a0c32840d9832a11245e9836f00b211cc08d80e70c32131c26684331201028607c81950892197c3d6813f0c0a2f4c507832304e209e413a828317ca121c24880d90142133c33286cb05da0b3c4578839041e16742b385fb11260d1407a807502b606ec1258173059a099413382b482bf152c53a40e58bf217ec0af855501ca2524079415f88e620a445e8b1111d1028632f85c90c0a13ac1fa87010dfe1b1c32882ed02be0b3c44a81ad010a02844578839076216742b381ba81b303e45f28491090e2ed45e9836f00b2065419186050b2a2f9c30885fd0c322f8c44a85dd015a03625f2c19506460a0c13a84490cbe1eb42e4818509d213b432883df0dfe2fa41fa83af176a09c42ca88c70aaa178c2d886170ede1c1c5f2840e97d30f7c02c83e1176a2f8e0ca8323050609c42ca8be317cf065422487770ca604745f2c0bd175d2f8e3d686170b62178c2a088af173a24625f0c4cf15fd0786191828903c1155e305889481f3) (ReplayFast.packedGroup 6 0x1406085ed05920af45b1800e805700f433a400f8182001415e825117a622cc40e885900c22acc481802b00a2003c48f86e3137e0442007c4950ff6121c15e88591566240c40e8869148217d40078279050620ec07c805304960002007c81d1192016442c8449032a22cc47383230da6083c34f86e902e60fbc4db821908160ddc48d853b06be003c48a4051903a0af442c809b123e0a14028409b91660af442c80611566240c52085f5013501860ca84490e461cbc49e89751266194c4aa8255012500ae06085f10be6001431982bd10b2207447387b1116609440ca844917a6237c0158053020e026c2438491000201841258091035a05c40b684328497041c3fd883b0b92239c4598195041e255413885ef122a16fc0ed8a2502a2093a109c2ff12b205da107c4490d9e1b4c125867d04a9018613c887505b21b3c36886d3127a0a64356867d139a15a412a80610c6d026e2e487b11166026c13c883b0bde252448a402b8892065400286330b9203042f882bd10b2239c3d888b317a600ac50786cf0da624f44ba867d04aa024c04d8487092a1fec1258173041e02f41324093850601ea015c449032a001431985c9018217c415e885911ce1ec44598bd30426031424a809317c205cc276809b107609d432886ff129224543b9802b07e9084e16785c911ce1ec445987fb0426121c10780f98f1a03e4132c78d054e07643a98253826e27c45a2420f8b92239c3d888b3032a112441d827906461b3c369867d0d3e0954125817300aa086410780bd0a76094c48a4255818e2eda109c4490426026c13c828304ea250a04dc4490426065427688df06461b3c369893d12ea1a7c04d80c700f601545a4820e81371b4c33e86d10e0e1b3c4ba8195089205cc04d4253854e077c0e88753026e18045a289f116ca258c260425197a600142f687d8848f03f4219423f8f1a03d20bfc2b910ad03e606780dd0ea503060028b9e809f0b74029400597a603e4002817f009e043c16480c084430d8c37c86968183204c0c482bd109e088441882e504f20c6c0c480c50da619f450386cf127a227c46980c112fa2b3452d4221902603140c4813f044208961388b910c3a16742fe85fb0bf2184426181bb94d60f241de82690375088630283230da619f450388bf0182082c11080f112122cdc43488f881830304593404f82fe001408782c9009d043e17b810d857a213a027c00502fe03e45e9810f057a213c4098279009e2c9c22580c10dee022a060c8bf0d9e1b4c34f818501ce043410881e9080e241a027c84f102609e43f8879f113e234c302804f02fa06440c080c10bfa21ac00082d90dee121c25584bf0d9e1b444da893d053225d4383856713f21a9c1698619081e19a423c83430df5013e44f88d306461b3c369893d0cfa1a7c1128055009e296a112c11b0432084407380f103d223e44838407117e0d5c29d8bc91209082e5ad8322830b24f4157410f90261fc44188b9b12120af442789bf120e2e44110817d03220604087818504160c720c2c7f110622e6c484879f11a6181430b85b70cca1b2c17682cf000212ac25f85f91369043e3bb86a50309030606380c1021e041449a82b312a60842110c9bf120e0c8c105c6d30d3e06161ab88bf17822c920bfc0051215048e3cd8362820f125406282f5032a112401d8a128127125406281950892041a011c04706b6006a002c09301f2008c0508195089200140628495020f2bec01dc123011100162fe8053057a065422482d9063e1b5c39588df0da619f446786cf12ea185c0bb861b053224f4002806d139a2dd416882d304b6088c01d80e902621a243458665024605cc08386468077065416c831f0d9e0a64002806d05a224f45ba81b712ea0b4c22486d70e56237c369867d119e05dc06380c102621034343803b0c7a041e164880480db21542fd85f916e20a52002c19508920b6418f86d70e56237c369867d119e1b3c4ba861702ee186c14c809507ce01b400281730d2a0b243ff40058eba1994002868914c901b6224819505b20c7c36b872b07ce0a04369867d119e1b4435680c7081a0204276806d0b96090a044c6d70e5606542248be1044101ee30d8a5a80770654224827906461b5c39586d30d3e19f401d807b00aa2da41088b4901ce03c40f4820f1136224420388a680f711241098195018e09e419186cf0da61b5c49e89750d3e1cac30d810711be296c1c88395115610f42f787a280a311240ca83230dae1cac1f388df0da619f446786cf12ea02040c284e90eaa131c2668051100a2f6a028c975137e2e4c44d88910112229a011c0a1012603e42248bd30046121c24a807b0116025c02880bd02e60b240bf40b9819e02e20b9c19504160a0c055c67d16a5025e0ca844905120c8c36786d312ea19f44de80310c32131c206811d022e082c02b80e70592202440b851b1021022622d843680f72f4c07c8093004612242488495090e112404b808b000e01ec16482cf032a18145e980010132033c06e81a30d9e1b4c4ba867d119e05cc05581ad011209b414e861d06e1068e5e9809902fe0b3c0ca832304e20af4072803b02e61ddc329897b023a08245ba417382e617ec2fc89c90c22224c30e801c82e7185c2d88619104a20dc3578b9d0c3a20d44348549077d01ee5e980f90126008c24384950922))))) (q (q (q (ReplayFast.packedGroup 6 0x1db449c85a7038e207a112c2bd10a1057e165815f000a01f430f84091572084e2a985950c560af423488790a1905ce0b9897e82bf001403e861f08120af40af820d0596083a028c6cf12ea185c2d986d10a7a014403385851251083e3ea88210f750836218846882bf0b2c55c407d800a057c2f6812508420b2c3ec881d0812029446482bd10b22d6448d846900f9049627085d30b8a240a017cadb07fa11b42af8387071a04940178a5d157d081e533842681f3180407c40a588da2b6c05241f3929220ba08bc949103d03e63ef881f0f1a03e40ec82a50e86045c5a38075020d04d63fa8135106907c60c08a5683c306cc0f9415f83c217b40af800509c210240f882bd10b217bc48a8543041a1b3c369893d0e1625d434f820f040e014c5378619140a11a426385d31705083e42c891f103a0704560895b06be232423d84291205083648a8103123e2074142832302fa06243fd820d10ea000441d84a5096a076c51485910e1d08363fd8915040e0a940ef81d10ea604dc0aa815707922c5a103c9150a861c3c28783c3162d080e51c831c83e30bdc56b41e18bda0b2c3ec41a38e1e18fc290401d8f1a00720bbc2d1036e07c204ec09d054d05463f988330f1a2ce415381d902a21c720b9c1590cb90596519852082bf17b40adc81d123e246c4df8ad68173016410b401d81720a9c0ec81510039054e127824d04520a8209ac13515360a9c0ec872d02a3045c5a380750c02041a08bc4a5096a041e2ff801881f31f7c4548ab1054d03664df885881330bdc51740578322015c5214093850a139a044c2f505b60a32040c0fb026602ea02dc7650725014611986cf0daa0a644ba866f162a18642ea812f02d20fc41f1875c808f07640e68744807b1344480403b86c216d42988518800b001c4858007000a0b24409400f83221982002c0071216001c002800f038e24140e082bd109e17b44868bc9137e241c387858f0b4217ec4da40298dee1b3c011c93d12ea21745ba400f800a07041538023017a001c2f6890d10620c5c204800503820af4427800f17a61f3c1008053007604fc5cd88d712122e444df8907008e22540be83230d9e1b4c49e867d139a281450380e7005223e201dc20108121fc43be822505b6284c51d893f0d9e1b4c47c8907127a19f44e68ab501ce00a620388be8047001c2f685fd1219001618b8409000e001454e402183a21432007c00705ee213c15e890a800f003c0e082a7007a02f418b800f0bda05b40038023005224840ca87ad089222bc471881b0ff203d40d882b910ae014441c805b0d9e1b4c01d89750cfa12242488117023a03a401086390c7a1a4437a86170b762f6201dc449032a00ea02dc195141e08e4191405180d2036431a403d804617b4003810716f100a618b8409001e17b40b6800700462f4c49081950f5a11240e082a7017a05cc01484870912124401e88950132054402886cf0da625d433e8b19115e057c5ed891c80a30704507895504e208e414288391746247201ec0070bda13ea014c44902e606543d6805117c2022408e8a0f12aa19e433d867d04720a144ba87070e4e186c18c840f09da13a4197889d02b620e448e8b9d067a24645888912804700f4003c00f03820a9c01482c902a6020402981070fb60af43ff8213101620143c085ed103a06540b6800f062e2f4c20480bd019e037438b80230d2a016c16c800680471f6c40c85f90bf618740114081859200a42f685fd1039016e2248195010202244b586510cae0c8c57f84cb01261c8c397872512ea194c3838617023a016c2074093832a1124040808912d61d541f381e10eee194c1d0811c8053003c0e082a702a603e40298107012611240ca82bd059205b42f6800f062e2f4c20480bd02ca00a42438491112a026406780dd02ee1b3c369893d0cfa2dd4102811c82ef05cc18b89550dee0a140d14165889205cc3c3884100da0a144aa86cf011225d4244849117b503e62fe8092805311240ca80510052047419787470cf5024e0a982bd02da17b400781c11166239c42c809300a624ac0ca844902e6083c4aa820d040604743598b74812717b40a9816d057a21640ca84491166239c00781c1062e2f4c15380bd02e600a424384950ff6083c07c8a0f12aa08e441d4029889205cc0ca8051011204744aa86790cf624f44ba8707012600a42074153862e2f4c15e87bb05921edc2f6816d001e07040b287b504960a9c02987d909c61f5414281c108121d440bb83230dee05f43dc8895008f054c255804711a208b4126417783fe26fc3e987c70f821de436786d3127a25d437489cd16ea1dfc0bb86170c32039c0f18207040a1f342d885b30996101c29383cf0f8a0d7c223837c84970c5c5e982c90f6e17b43ec81650f6a138c3ea800f03820a9c3a885770f72071c5ef87d082cb0c5c5e982bd0f760b243db87c70f821de40b6818f092a092c02982db129a1e1436786d70f9a24f414c897502ca1cac4e689f913de0b440bb861701ce1f4c2b58407079e19b43e2424b862e2f4c2f685fd0fb1025e49889d2800f121c04b84890922001a0b6c2f500a617b40b684fa847f1cac32f416d85ee0bd402982bd0bfa2162019c03300b9044607a87f88183215c04dc2b91035018641c823f0ff101462248173041a02244aa403d862e158a007c3170812) (q (ReplayFast.packedGroup 6 0xbc051881b10ae001405a803101aa1fe42fe805305ee02543bb8775126625ec3388923064627345ba81d50212039c08581e3122603bc2c985a7068a135c2a88439118e0d7c29b86f281df074c15380ef0bf217ec07a8263112502560048181013600bc051881b10ae00c406a85fd00a61454204809502420326064883881df074c15385f90bf603d407781f48243014c17b88e30f5a172411a82d912461a5436781f1127a0a64349805081ab00c428a80b50842026c0178857000a138417b800901460ce40298a1305b61b3c49e829912ea0bfc16980950c3204bc110805080630604051809b005e03543fc885712320bdc004881b11c622bc2e484090672014c0188777126625ec0c88923139a2dd40e988a903da07bc4d4801f0e8a2ed40e985f90b4617ec28680ef8436224a06ac09b005e246442b82f700120ce402980310ed6284a05ac09b005e215c00480a3103606042e48409120203c405a85fd00a6273449e86cf124603260ea8bb4816b00bc480809b005e215c00482f712322a8c001409b81460af404d40a3814600241008103062e00bc16640a382da001415e8009050a0604302810308121ebc0518339016a03243fc84b7112a05f40cc832303f61b3c36989750cfa1a7c30b85b101aa231c503877b06ad035e0e082a681ab0d9c29340c9857a05b40518339016a014c00280091426069c36788c712ea0d9c22b8a6d0c3102d602988af0f5e1eb40028009050a060430281030812240405a87f9096e22540be8199064607ec36789750c2e16c451e852704ea148205ac009087e0a140c48a1305b6031410586cf0da21b4c07789750d1e1c1c33e86190c2e061c268833d0eba103c1db814e814705b400282bd00120a140c086050206102448c833900a600c42bc877705b624cc3fc8323096e05f444a407d85521ea40f0869303e101de1538b4314f501c607e8b44801301dc18b807d06720c440048121030200bc00280530fae1ebc3fc81a1096e028c367893d053225d45ba861703c616c406b815d02ae04a416982d505b2087441c819f136601c44548133048a09bc04740a38b92248c06b815d02ae26cc03a807102721cca038c0d500e101de03e802f10ad01460bb8b7480130024017826c80130ce402982db005e01f442b88e3115e1eb4090828503fe0c7436786d10daa24f414c89750d5a2dd44e682d105a6185c0f2813d016a15ac0978051019205140a089350c86002437d86a907d6089c3338585040a0c32028c02f00fa215c19c805302420b6c142831d0d9e25d430b829905a604bc09482d10ad6087449e89cd016a2dd40ff89bf0fae0c5c1888181000a17bc09f891300a220e40ed85a30a22093412480a300ed014636789750c2e16c430c84c7027a039c0f281e30da21c1c10088e3115e1ebc3d685c9046a014414f858104de108c0cd817b011e024449a8a67067a0d0c207433f927a1eaa19ec48f093a2e4a19cc5fd030109b6136881a83ab151c0ea431b88862c0218cc3d5079d07fe18381fe85df0c0436c405b8c46016a176c52f124d0b9616d8a3a853b11642e24295895e1102146c36f170d0a262ca8b6482b3056456d4277878a2efa13ac54506d1048601787d705ee04820c8c19105120c8a136c2c70fad0076174801d0fed09a6530831d05ba0952133c13510dd0996174825480e305740388744803b0b9c16e8837003a21c204ec1db0139095641c805300c22892128c2dd010d06062f6802f124103b640889bf109901f601782bb0fad012e3ae80ed055d003e0c0800e805f0b24002840900fa012c01782cb014a084a017c02f000a01f402584091032187c16587b70bfa014c17a825108da28b419482bd102e20443ff8aa30061094630f85fd00a620640798173102e15e414082510ff9057e00187351461012e456802f800a01f430f804b141601f4002861f009611b4516802f0206029429585fd00a60bd40af82db05b2092c25b86110bf217ec2ba82ef050a2ba441a82390712234400c872c82bf001430f846d145a17bc4878087122100be03e80050c3e012c5058005009611b4204815f005e02920afc07d000a012c236861f059617dc2a682bd041d012e0af800500fa012c032c61f081203cc109817300ca230c46282311329084e30f821281e7187c12885fd00a609fc16c84b70bf218442fd85a101e50196204861f02e617f402981a700ca12dc2fc86110bf616844e380190022006c14285790e5909462d181db047214442fc85fb12f101963fb80870fe9012e032800500fa187c2e485ef0bf217ec025898d0b190196002807d0c3e019412885fd00a60b6c16c87e9105212dc11c83890c222d442fd88d100321bf2128c8c5050a23043c9889116f6057c002807d09c20af442282f713b61b3c369893d053225d434f81c90bfa014c17f8b75139a186450282d303ca03a423c83ca80cb057c03e800500ca001403e861f0bde244412885fd00a60b6c16c87f3106612dc11c8b510bf61632128c28505ee00144ed86cf0bfa24f44ba8053139a186407380f1098e291c47d424b84fe08e42fc85fb0e3d08e625985a70c21069e55a81a70f6501961128b7b0c3e0af442a80650bfa014c16d82d90fbe207c25b8b510c2217ec116c5a70ed9019614280590206187c302840900ca1f7c25b85fd000218442fc85fb02fa) (ReplayFast.packedGroup 6 0x276c07180d30da61cb434f822b11b101ae4df881f144a038c06987430b4a17fc300876c80770a142c1803b1186236c45388530a7a0bdc4ed86cf0da61b5449e869f0cde27f42ea83f114b500ee2c1828506d626fc29985b500d621142e884c70e962b7c4a2803b01d909162638ade83ab0b241228125007a094c02982f505ba00bc476880f032a0c7c367893d12ea0af442581d516ea185c4f788f303c616c447885530a41094e129802f117623b440782bd109608fc2a9826f05ce2524416426f80b211340ca88971196283c56e86cf0da61b5c073893d0cfa0d7405e8a25105a09bc3f68b45054e07440ef875a84df09e4226819500b22b340c68a5a84a70bdc01787e6848b049401e825300a60b7416482bd005e22ec407884b03aa23cc314862b041a0912129c2c9057a094c136c02f101d094e11f86290c56083401788bb109609164758b5911e108fe017884b11e6075417382e9105a1fb43c689d1144907561428231019a23c20cdc1d50831061619b8416829f0c0c4698775032a08fa09cc139084904960cd8253007a040c0a7824503360af40c7835f10b20bdc22988c9122a14ec092890d0412247c13486d30e4e25541388279107606142438b0d082e20ac152827706b2167c1274185889a065402c82f709d2131c21980e70236061433c4269889a016433e86e906ba264c1bd4125919214ec01e805905ee114c210812515da247c3fd828503120c8c36786d301361a7c41d895b042e07040f1825b00a60a9c07180d3149a1d4a12dc975127a24bc4e6424583360914129c2c9103909160cd88c9007a240c0a78059057a2164122816d12190916464890316b2246c07882f700b211142318073123e0a14055817d03121fec07084b102ba09dc20f40ab8156046a112c53b063a015c36786d3127a1a7c0e48a5a841709e449c419b8bd609140a7822508a6230401e810300b20af44288b67031e082c482844d03360b7417480530fe617fc07088d4841700f42298aed02b21fcc48882e904162592112c14f044a09161648814844b23ec460803d00b2091416e82e705d2014c0a88224848b230401e805911f60914112c90502da0892122c8c1007a016447d844508c609143f980e10962107c13b82bd10a22d9c0788add02fa0572122c189057a21445b380f115b908863278a04841f20ac596420b97aa1b3a104c285157a285c4aa420582da193c1ed8209056507ee4a780e1062e27143c681d901921d620fac7df0fd21fc402c816c83e30c5c41787ef0f1a253c07080c90e6d07be57687e883cf2bb43f741e58992122c32541e189d619ac1be41d5882e20ac0688332834f204c40887ff03430bdc0788866833f11340cdc195166a294c56e419995da1fda0c8c89b108205b444f407388c601ca0c7c453020105ee2668b3482ef113422288f882db0bdc078831a829f00bc14788f6827b128457b403980720cca09cc6130a3104ce17c829282431b2428f8ac10ade1c3a084c28511fa033442640f58bfe1804077c9a7082d0356300801a819b0bdc2a1809993b61b3c49e8975178501ce31488a080a316244e5403d862e014404c88f50fae036c15d82c7134601cc5e98987124217ac489803d0ff212c406680a39762253a01ec8f501b60c5c039885717a6028c4c3892105d2035424384a1095a0d142b38bad05ee22bc53086cf0da224f44ba87630c32185c3038587055a27bc0f386ab17aa00f206ac8f501b61062051c31710ae2f4c06d80d51226028c06d8b5d118e14f414285c9062e2f4c17b86050c6203bc3fc8269034212c43678a8109ed03be18b85c90c0a18c414282f705d2276c36786d10daa25d43b1866f0c32131c0778583175903be30385d5090e0f7c27940d5862e2f4c06d85eb0147261c490409985961f2c16580ef0f9e028c3ec82bd0f760bdc16487b701aa1f5408480f5114a02643e9410989c61ed44a685fd0f79035616580a30fb2035407787cf021222d420c84b912dd042616582bd05921edc2e4820f050a1eec17b85f508a6119c3e687c506d213343d0898081ab0b2c07787cf01461f6416487b7057a03843da81090faa187409080d509722832090c4111646166c5064109831e1eec17b828506461b3c49e897501ea0bdc2fe87bd14e2273430c8a530f9903d609086ce81df0b2c05187d908c6187c25780d58c2228341e1841681470af416587bb05ee0b243db80a30f9e17ac3e880ef021204cc3ea80d516221ee453086cf12ea26f43e6845317a903563e980d501e904ce3e786050f760bdc18b85c9050a276c10786330d9e25fc090c97508a626f43e640ef857a0b2c3dd82f705921edc07082a50f6a0ba424d879d0d9e1b4449e876313de181c57387d281931e4412940a3857a0b2c16487b708c6028c077810901921f54085c6291311042617380f5944a1ee2077c46305960b243db82bd0f76038415287b505d203243ea8629128e25fc3dc87d301ab07a42d740c98f760bdc2e4828513b6083c36789a10a8624f42d88a6281470b2c2f587d0813715fc0e386d10da61b54398869f0cde140c10c83730ba9025611882850afa2142039c46500e501460178009123a00142f6805b124100c649e829912ea2dd4168861704b615ac02883650d321d22004c0a303021024017881b0062002414080c88013172400481810136))) (q (q (ReplayFast.packedGroup 6 0x1d144ad821506aa24742948a68801f0b7417a82790f861b3c36886d3053225d435687630cfa1a7c30c861709a613442d880ff034e0b4c168821f004a003c342813101d602cc08c402595ba0474075813106261a2c013802502ca090a038c03b103601f40cc82cf007a053c01d8921118e070c09c819f121601c450788390da6289433e80bd06b901c601e803b118e053c49082cf038604e40cf890b089a0aa453086d30cfa0d7405880bd0ff201c405140b1807a062401d892114c21b5c39586d30cfa1b443b186cf12ea1084463805911c622bc56e811d01ce02c430c84c702d610cc07b844f0cee242c24d848d02ca181a0e1c2e704c904e601d88c7007a240422282cf00b2053c09c883904aa28940c480bd116e0c7a09cc03b118e00f4480844506d201640a7892111c61eb4457827914c21b3c36886d312ea1ab43b1867d0d3e26f430c8617121613442d880ff034e04e43fc41a784f206245668a43023a03ac32181650c0e127c0a586fb0ad609020b2c5870af61bea07fc1c3036608442948523177501f601d881b0332053c17c82fb0076231c01e80590552248447180d5107209e403e82e7121606542268b0b14861b3c36986d712ea19f4395835d017a02c407f842100562d24243887f083903fe46388e30f5a22bc4808369099a059456289d3123216c435f891c80fb00ec0a780d51072248407f81390ff201f40cfc19f0bfe04f20cfc44f01e9035651280e301a617fc3a285a501a904e625880e1129e18045d88b45167e17fc4d3407d84f200ec463803d120211140a782f905e2016447187ad0312290c19280e70d9e1b4c38589450cfa1a7c09c851500fa0ad429481e3042221fc57c4139918e24645dd83610271066601d845c829f00ec5cc411782fa06243fc84b101c2045c0ae4133820607aa092c1c7041503fe17382e910721fe403085ff01fd045e13b841c81ff18041a282a7096a01d45a3804680770b2401d8117121a2324092803d0206207409980ff00a60bd415e8859005e23dc2298afd04b60d7c1b586cf041221d448f8b11107503fe40e890d1192040c07f8859005e0bdc47b8afd06be0dac1048543029e247a07fc31701fe150c01788f708a617dc0a7863281ff00bc47b845301fd04ce01e803b022e243409289030266014c5558ad6826700bc47b83690266246c2a18b21029f053c28586010511053e1a98b168267240c4648b5915ad045e164803b005e23dc2318125007a207415e885905ee045c315891f137e246c4bf813315da014c3fd812184b6066208bc859103a23241b4890316b2246c2a18073024100ee164803a81db0bdc14540998b2e142a01dc03b03aa049401e8103062e03b404c805305ea0b7415e811715fa0dac2a1897f0c662c440148a0f0d9e008c3ff884500b2067a014c2f5109e204c0148830822f0b7418b8369034e045c0f2409982060af404c8afd06d6150c2ff8601134e106c152850e81330af418b83690132045e2a1897f0a3e2b0431985d70e1d02660bb8103029e10ac0f78099099a26f459a877705ce25ec50289cf0aa6045a04cc1770206053c04c842a829f05dc0a782f705f60be43ff884510821e1c426884f10a601640ca816481ff0dac30080fe82ef05dc45f8177088622f2076c03b03aa049401e845306d203b402982dd057a069c0f285431582091628781f388260a9a0f2c2dd05ea07bc5078b350d9e133449e884d13de23f2076c45306d20af40f0843b0206079421582bd03ca114c0f780ed099a26f459a877705ce0ba44bd81f5140a2dcc40f40ed88a60af40818099909a23f407688ff0aa6026417382e903e1026647e809903e507be45f88f9109e2d6448341e58876114c0a7836905ee0bec17c87ff108a21043c3884d109e01640ca816510a607862a1851f15821c3c287856f034718044d34165899a0d8429a81e503c2153c1f083ef160d01be2318adf144201ba099c5ff01ea13bc45c41098a6214cc404403b85920754092803d0076014c15e82f508c604243ff810b1032059440b854300461b3c09941998d9e284a0b2c2f500061ddc49981338f662bb43ed410985ba0bd423181090a8601cc099885500461b3c3d9819882670a1418e86d30daa1a7c337809d019a211204ec2850a86016429e809d12b5042616e82f508c60dac085813310a6245c14289db0d9e24f44e68a0501ce10d4084413385ba0944099410b88c6042a099c36b10aa23140f48b5905de09145d5409d842e07040f181a280770754092803d057a00ec17382e908c603e40f78165026a04cc04e416588c6150c0b28aed0fb904ce23189bf16b2079c31581988077118c085803a81330bdc13c89408077118c01d854302ca04cc3fe88190ffe0a0417b80988267118c2a181650266215441b82f704f20c74367893d12ea186430b84c70b62147c290836903c62bcc159413388c6150c0b2897f050a04cc066881e82cb076c512850f082a03d2099c2850a2a160c099831d0da625744d0869f00b214f42d8816482670a1417b8845108e1e1c02c853d15da1f7c0c4896512721b4c36a81c30d3e19bc10b85d507e204ca01dc03b1032205c3ff85b505ee185c3bb893313b60c7c1408189013b02743fe403b88c600ec035c91710aa0bdc0cc83f70312264201dc285007601ac461883510a6016429e81db144a) (ReplayFast.packedGroup 6 0x218436986d7098e1ba4395842f142a0d7c243818506e900fe22c861f015a09b201dc0a1001e00fc013803d0206028c22988a5057a00ea051c0a1007e01c4007803d0bfa014c08c80590c3a00bc47788cb112e23b40ca844d014620b41b8848708fe17e40b084bf0fda253436786d30dae24f433e872b159a2d2435387e681470b6407f40a1801e009c5778529007e1164452861d007a02b415e802f022622ec2fe88f1109620b402c805304f2287201fc03d004e01c400780a30bfa014c5bd80e508a6191401f88bf0fd2253436782bd04b6211201fc4530c8a1df402c803f12121fdc22682db129a2b7436980e70f9209a201fc4530c8a040c01f8209057a0d7c57e403f850a01643be83230da61a7c10b803f120a227c3f882db01420432072cb7b010e03dc02c8009050a23bc3cc889711da25540ca844d07da06ac36a8a1b10be117c19d85010cde133c265899d0eb9028e0138071001e00f42fe805308b2187c15e80a3015b2c7c2578973082d028e017861f09c22dec043884b11de23cc3cc889701420b6c16c88e5105a2d4411c8a18814307fc142805913b61b3c36986d5013624f414c869f0cde273416882d3039206cc0ba86b0810f22ec00488c4804f01c4007803d004e17f4029843d010e02844088809088a204c0ca80ea814300bc40782bd026604e204bc553151a277c2fd89a6811317e42fd80ee810f10f404380890146028404b88bc814723fc4848aab0ebd02860438369057a2f3405080e4811305dc0518118810f021c0858212810f01941b48087057a04cc5e68089108a230c4df88c4811301640a28147050a062404488dd0159021e1b480f70cba03cc04388f081d7204440984cd10120da440c8b7713a6150c28f872312ea2e9a072c9cf109d009e038800f007a17f4013805280db2c143bf402781d6009c40488bd012e231403688bf15562652036c61d095e01b41b8899e812f0a1403688bf10ca1dfa036c2bd0266211417287e8804f03ac0918177004e1874036881110260654266877f15fe1ddc243893306e21ff416c831e80db016404b861d0b9204fc25e8b6b0c220af42fd859b00da26d40b689c0812f01640bb877d057a025c0fa82db14e22b74078884e812f18743f782db029e0dc425c84a71709009e0918177004e204440c8813099a1dfc0ca8096804f048c0bb80eb00b22dec013813f057a253c0e080e5143608640ca869b11f2195442740e584f20a145c880e5155623fa055c5f30831009e02c877d02ca286c19180ab0d9e1b4c36b89750cfa1a7c395861b023a0af410b8027032205143708a9f01e20fc433188f90fde052c2764165850a2e4447f8a710fed053e47d80ff105d051640c88ff10aa1fdc02c844501e2062452489cc824703ac09982bd0bfa04e402c812300e6051c0c487b3028a1b3c22288dd127a27bc42641478fde1f7c5ac87f4828b187c0a2831f1426092a0a2c4af08c61b4c33e811d017a106209cc8110fb61ffc3d980f115121b3a099c46315d9048e5bd8059057a187c09184450fde23fc0c4828514361c4c2fc85fb04722702091c059024623fc42a87f701e2062416d8adc82472dec02c861f050a0f4405681890fde1fcc3f2824b0fbe03c411240ad895e118c30f83230d9e1b4c4ba867d0c32047426380bd09ee13cc4f383bb015a1012075c11901d6048a098c02f11d9048e01788eb11da2aac3f340a381ee00bc40788eb014623b208cc02f1175044e30f82390bf2286207fc279159e209a07bc02f11e503ae30f80eb005e203c4758059088a03dc25b85f90bf618442cd816081ef1fb40c482db15ba03c43f340eb8c3e13842fe8605020600bc40788ef11d623cc5bd828501d6239444a86110bf217ec0be81610646169c04d882c81d70a1417287e6814713340ca885e814305dc5bb81ef137e06545d4885e80e30284007403b86d62bf2007c14f0076003c42b80a300e2060447a82f71242009405886cf127a25d430c8617098e16c415782ad01ce078c4b8836b087102c601e8a0f063e242c0c480b08167165c28940718076003c03840b18ff2113c57640a38076003c42b82f7007a24840a78025120201c40eb8b9f11ea281449e86cf063e062403ec94f0ff101c6099803c80af038c0698744804b0b740e1400f85720aa40a7803b103601c40298199001e009441c807d084200ec49082dd05ea231c01e805911c61eb4457818914261b3c36886d30dae0a644ba87630cfa186430b82d305a2131c096812b025e09642b5805708761134219836301ce1c6438d81130db619940a283e50506198a02bc18915ba047401580f7028e051414186630ce6181c1d986da804b0664007842100762484038805305ba0bd4463803d1036016415488e30f5a09e43e186cf053225d401287f90c320b4c168847902ce05a410f805708761134576890a80af2b7402b81950245009601d803d124201c4029881b0f861b4c33e86cf12ea066400782dd05ea231c02c82a9029e0624058843b0c32131c12384331762039c57582a6801f066401d892100e2014c463803d103601640a788e30f5a22bc4808369088a003c41c802500fb2dcc3fc4025907200f422282dd05ea01643d688af0312284c56e86cf0da6039c075829912ea19f434f8617159a047405e82d305a204a412c856b01761bb40d881b5036e)) (q (ReplayFast.packedGroup 6 0x3f4496401d8006003c22d803d0206001c01482dd05ce0ba400e805300562bb43ed82bd01f226fc09a854d06ce01ba015c03d0206000c0038029003a002416e8053101e0af411f82d68053000c007803d020600a4015854d06ce0af4037402b807a040c0018007001e00a4016845b057a00aa016c45b0ab22d7415289aa80572e34026806a805300bc01e81030006001c007880f11e600a447882bd08f60b5a014c2310fcd009e1c583870152010c278802c801f000c01e802708ce003c15e8047009e00a4015890d1206258442c40478006009c233800f057a00f4081836d008e00ac0388028808f243440e89031236216422181e905ee03c432782b2805700f408182dd05ce0ba402981f100560bdc078804708860882023c1fb0fe100ae0818317103e1f7c070894f170207640648742805300f4014802b1219003e001802708ce003c023804f93c60a945ae40478006009c2338047009e207417382e900c9013e0238003007a040c15e8007004e119c0278903123e216414282f714720c8c0c48aed0ff5013e16e82e705d2014c2f58150808f0af45be803d0206000c003804f1206247c42c8285008d013e01e81030006001c5c78285007a20f417b85eb13b628e447d400f807a040c00182bd000e009c233836d001e013c038c55900db0d341c5838701522d740718042801f003c01e82dd05ce0ba402980f904ce079c17b80f1003a11f4032c7830ffa1f6c2588b810335013e007804f1719003e007891e809f2e3c026cb6d012a27fa013c03d0206009c15e802f11d6203c42582f701e20134593820502610136017884b101e00f40018103000e03dc14289bf11e20b5c066823f009d012e30e8ae4807f00bc01f404785ee080a018c84b05ee283c59a86cf098e10dc1fb88f08057240c0d08858805300f45c485eb16ce05ec47d4027805e23da007c81d01b2246a003c2c90149000e0038027001e00f401580310572215c17b8003122601b40eb85fd00a61ecc367825b0bf62c7415384130a21000e013802b00620ae442b82010006242c46388e30f5a22bc01e806500a6011c41c81d300fa0bdc226819505b61ecc36786d30dae24f414c89750dd21cac4e68b7505a2186430b848d01d206dc12b856b00520d0423b86ed093214dc025804d06fd011e0328053004e00ac01882b910ae0bdc00382010006242c46388e30f5a22bc01e82d901621b3c36986d512ea1ba43378619032e132c014402b804e000c485803d032a001c21088c711c622bc007881b0062011c2fe805305ea01b450982db0da600ac33e883915222c62036c4090c0a0272023c0310812009c463803d10360164001890b032a003c3028103062e244c29d806d107217f402982f500e21fe42b080e100d2107415385f90c1209dc0e08047059a057450d8081035a09c45154071807a003c01380031216065440d88c700b214ec03688390bfa014c17a844d05b61ecc56e86cf0da6039c14c867d163202f4153804712ee02ea036c703024900ae57d86cf053201b4369867d127a1b5c226819500b209e458c8acd031a290c05f86a7005501b60958b14805728440154031804e000c00288f4805325d430b8619127a11340188b75139a14b459d85170b7207b407480288007003c003802700b6247400488f5095e113c044803d004e003c02d891d001223d4003844f15da1fe425784170f5e083c58f8277073e0f0c2fe805305ea284c3678975000624640368839039a093412781bd04c6148410d856480db009c003800f00b6247400488f5089e2bb43fc85fd00a60bd401e8a130d9e231c48985370502026c40d82b904b6215a01dc2f500d9001e03280530076009c480800f0c0a01c4485800714e223d404ec7f90ac203840934071801e00ec013805b123a02d447a84af00e220e42d181db054e1444209808880e3009c007805b123a02d447a806500a60bd448088c7007a0b64140831d0d9e1b4c34f80710ff2038404e865502fd027640d8a93054d01c6013800f00b62474140806500a60b64480803d00e20b94060407180ca014c17a8027007a062418f86d30cfa003c01d88c71202111402c8ab5023a23d405e84af024d00ee0388027118e00f448084450076242c01e82b901da215a01dc00f004e016c01d806500a60bd40388027120200f415c8857140a24f43678a1312461fe40e9894e80e300f401380711216040c238800f00761024480860500ca014c53887f90ac2038420c408784f2071c50d4071801e009c02d806500a60bd4013803b1226231c40d853b007a01641b48901123a1594142815f123201c408b832280e31b3c36989750d3e185c5d9821680cb17f4007403b804e2ed2014c47706820dd2013c2c9004e003c014802f101e114c038803d0c8a17f415e87db00a604843ff4029804e00ec007806508a6257c01e80710206191404385fd00a60af457e836b0a8626c4014827f141e1b3c36986d500461a7c3378845013a2152043c453095e0222032c03b001e10f401e800f004e00ec0328071010e00bc47988ed050a14f41f68209032a117c1af85b50cba23c2032c61f0c5605cc03280a1857a00fe47888f3137e212a01dc03b007a003c0388027007e040c017880f08a617f402980a1114a0dac15e81008143114c32287db05b62024409844d032a206414683ed1426) (ReplayFast.packedGroup 6 0x167c12683c50792105a012cbd3004a1e3c39f80d30be62cb420d83a90782180411e402597020094026873e80b72ccc411805b05d61f8c5e7809d172901a65bf82a500ed016e5998b951662222c5e987bf04c22ccc2a98099013a1f8c04d80bd054a01a43b482c90ca6200c4d5805a813b038404dc5f300d502665e78b3280d3038407180d30fc61cfc24d8b57004100c65e987bf10b6024c441883f060217ac2298afd110e00c4035887b17aa02f4070867900d10256164880281272aac41f40918bfe068a040c2a5082629ca035c06b0122223c305841880d70b24401808105961efc03582bd12fe21ec1b5883f11122d6457e88828123181404086330122106c4d3847f083102462a982c910060af441f8081110a0b2c3df89f70b120744065850b10f60cdc2ff857300b2113442d8aab0602220c57e85ab17aa0d7c4fd86e506ee07f41ef825f0bc5020615e82c9107e200c040898b111e024459885f10832263c20d848709421f8c4d385ff0ae2216c2868aa10602076c444882300461d8403d409181020b2440182bd107e0b2c3df806b12fe21ec444836b16b2220c3158b0d13ba28dc2568aa1047a17fc42d408990061efc31480a5114221ec043cb59111102064c5807d972a223a03dc58305d6181a03ac63b12f60ab416881e3037d01c6062872880df11ac22987bf16b2220a035c467141101a634087e280cb17ac447405f88a60da202dc68110f5014630885fb0091013e2d88614809b0344064404b81a60a9a022c8871046071c401403f93c607440ef8334807b1644286403b934e0262019ca3513a500ae372837a804b03745dc401d898e1352004c3c5006500161a580b28007007400284090c0a003c001831700121fe42b08025005620e403486350c121e541a48075079900ae00780090ff20094485801d000a000c01e85fd00a60b6401d890108a21912004c025001e242c00e8005000600ac5e88008805f110c4b3402b803a0014007800308a22404538808a804b003c001801d000a1184257800993aa1e52002c00f11ea001400e800f11ea002402d891c803b0074001803f069a003c4908025005e242c01e804d0056283c36786d112ea1d8c4de89010f2e106c24380d30c0e2ec42ba8510805700f40078003003a00fc026804510362484012802f12160bd402980d5107209e458586d10ec6012c015891c809b007401f800f1242009401e802f1216000c2288901099a2cd400e8003007e0d3400782f500a6035441c804d0ff203844a78bb10f221072026c00f005e242c00e800308a22404266843b007e0d344908025007a065424d894b0e4a1d8c30385750b06295448e402f801e248401f8025000600742308045005e206c026891d012624644f18b5d01a62ec2026c461009900be017801c809b155449280510279012e2c18607090e2492022c34d0aba075c287403f801e2e62017c00308c2003c17a80530bfe04f4300841706920d12016c02117622f2c3a2402b8c0217fc4b4401d88ba003e1648003007a040c007801d005a119c0158045057a2bf41b3802f10261ffc40b881905ee19143ed84e5011500be001802b007a040c00e802d057a2bf41b38467001e00bc19487970b560a943078bd6805f00f400e800f005a000c233802b0c8a1df402282bd02062bf41b3803f06be00bc02682850096255402986cf127a25d44c1861910a6131c5c1404d9222215428e8916809714ac18b828512aa1b3c36986d50dae24f44ba89830d3e19bc4538853121e072403d809100aa0bcc4ce80871436017c2ba88350382054a01fc03f121100ae001802d08ce0074007803d057a012c01588a5005e01340278aa711fe01944f182a513d1019614283db050a255436a866f0da61a7c3678975127a1b5c47d889b050a065418b8539039201ec048805505e626740438a1b00be15d441781c1049a093c12e82a0809f00f44268855050a0f72026c03d000600b423382bd003a012c015802f001e229447c8b91109e28e419186450ef9012e409881112c21ffa015c02d001e000c0258003005a119c0078645007a0af400e877d009a00ac027806511fe245c22180f10c9e1cea032c285137e255451c88fc809f213442a880110a5013647c810f17221904427404788ce01c201fc907137e213a017c01d000600f4249810e805b0af400e8003001e00b4022845b007a09b4302802f007e23b442589bb05ee0a144aa86cf127a177a022c61d10d100b601e800f003a04c415e802f11d6212c014caab011500760078003003a11b425785f90bf6009e4158417069225b200ec00f000611b430f8a2d005e00f408180a5014209b2007c03d003a2074001800f02060c5c01382bd10b20bdc01788f715fa0d7c1b380311236147448a4027803a000c007803d02060a7401788f7004e056a00ec01d0006003c01e8103062e0af40148afd006200b416e82e705d2014c001845b008a03844f680df161a12a42f588330f1a041c38e40458bd61fca018c36708b60ca41a685ab0c660a94539402d8006003c22d801d057a00f45c4819500560c7c59a86cf098e24f421980e70bd60abc428402b8006124c01e402980520b7402982e905ce00bc41687ed0f1a274451282d6805300f4001800f08b6007415e802f101e00c4476402788b601142a686dd06ce26b4013806f03f2)))) (q (q (ReplayFast.packedGroup 6 0x10740cfc1d101a603e20cec5f90bf6269c0cd819d0a0a006400d80030e7e067c30882c51019067e3108794833b17e42fd89a70a16143c30682a50839066e2fd85f9006a004425c841c8333000c11e4197857a223206dc0a9026600fc1a680c116ba0e2c1c381d703be036c5af41958152272a0c0c1530c2104ae09582c511c505c60c0817f02e205ec0c9c08f01ee02c42f3405185be014204ac535012900ee1ce803a822f04cc08b419189c213120c7c4e10805063627084dc823313d408c418989f204620c2c4f702310606279811882ff13f408c417b835204620bbc19d023105d626b811882e7128c08c416f894204620b6c44f023105ae22b811882d3100408c416787fa04620b2c4db0231058e26c811882bf0fec08c415b895a04620acc4b50231054e259811882a312c408c414f8c5e04620a5c465023105262578118828f18b408c414588b204620a1c463023104f60d281188273187c08c41358c4e0462099c4610231045e2fc85fb022d04c623681188257000c43e405f8196017c2fb4127814603642b7850a824b0f8424b84ec80eb0c0403a40238602008a091c0b31309046608c890a80ab297c10b80550c91048612f88e0823f14cc2c1827d15d104762e4800304c104660018a86807f00fc0698b5c822f0a54013405194b20142089c34b0e21043e341866b1579021e06d808680730b1448e400b801600e2086c00b041d042e00586028203002c19940ff80160e9207ec00b074d03e6005839a81ef002c37840f380160c2a047c00b011d014616f805080d302b42874015899e058c274401382de10d2005c00b002a004c001873f058a1eba01fc03f00d1008e011806881df28b403440ed958201a2075c65d00d103965de806881bf07e403440dd962201a206cc6c900d10356587806881a327ec03440cd944601a2065c6dd00d103265568068818f1c3c03440c588f601a2060c9e300d102e64d68068816f25fc03440b583ee01a2059c36700d102c62e18068815f170403440ad8a8601a2054c54500d1029e2908068814b149403440a38a3e01a2050c51506d9027628a85c6813714541b540998a8201a204bc1490235025602c86c48127076c5814089832613b2043c455083101a603482c5123102062c1833080e709f44fe4071860e0cfa037c3650e92132c26783190d56125c27681930cd101ae302855680d3000c4444063800e223202dcbd10725014616982d1025604b45544049823e02dc56a40318756006c00880190666105a012c30104b5001e012800680572d2c43d400791160b2440182cb057a1efc41f805110f6001c015888100d6220c1b48b59111215240398885100620fc5ac888900621f8c560894e80631334078844500b2062c3a7811a80572a64003c2bd0592200c16587bf00a221ec44585530056012444480311102083400388848063200c2318453110a0da404b81e10062223a028c88b107e00942af802b0092116c233846d1112220c440888500d21c54329807116aa222c02889df0b820e144f0400785961efc15e883f09c200ac1b780070e0e0124444843b004a222c040805b0bfa2d5202dc059111621f443b885b00de12544a8818b0ee6016c33c867f110e24f458886a7104609ec031814281030e7c2e08571015d01be0288b54800f0124444802b000e1ad4386867b0dce1dbc15e883f00d2220c22d887b00b225443f1806f10b62dd4180885c80df080421d82a715820d7c2168741168a2dfc4434069965620fa024c02b057a20fc024887b00de220444585ef0bda221c21e888e80a31f8c5ee805080b7031c54b404980b6009401584671102145444585ed111e27cc2fd804907f221ca02dc025057a20fc0f482cb0f7e00ac44585ff0ae215cc42d85e106022dd413886b90d6e19343b8804f10f611b422d8885137a220a027c535017101365bf8a9880872a2442d402b804a17da003c025111600ac026887b0abe013c1658007057a0b2445088690f7e221441f888306da016c02180a7010a0ffc594405b817a222c1c5805b01c210543f1805103161ca4447867d09361c9c017405b9102016c3b3404f809a21ec23388811116157c012804f110e016e2f681af111d013e026887b08ce016a026c0251116013c4438553009a17dc4438081111501360268bd3012a222c026804f110e1efc4428881088e154c1b7802b004a0a940348a7d087a033c05b836b0bee223c3f1846f12a210e433e84c70e4e2b62027c2bd009a22141b780bd107e0b2c3df808711060da42f7888101c21f8c394867912ea025416587bf107e0134442888b16b222242a4851f099a013a043c2cb09fe0dbc012888b00b601ae0c7845311310136165806b1102013454c406b857a0134445846302b20dbc41f818f00d6220a026c88b009a042c440406b85920222026c2c90812222c315888302b20dbc40182cb057a1efc41f8bbd010d00ae01b80350056223c02680e300b717bc440404d9116221c4e185530a2500ae2f680e3110100965998bcf1662222c5e987bf057a20fc02d82611666009442d80930602220c57e82c906be200c015804d054a251c5ca404d86be114c0358b41110e0d9c28e88888057114c18080e300d6106c4438337069e21ec12d844d00b214ec01540258c3a0134012807781c62ee2026c22b039a17cc30085ff047a) (q (ReplayFast.packedGroup 6 0x244288418d80062a520a9c3050e9504762da853307b1043e00185f9009222340c687948217012402d40e3831e178a05bc0d3044101f6102820c8093172416281ec804f0b140018049111e009c0f240498006009c0bd800b15310106001883e807b21ec31088c880631a0c5638b18804f0b14018800300fa01042f9810d007a000c16281e1006201f402080490fc6062c2f882bd107e0b2c164800f042a02f42fd85f9000e17f4013805310f62a840118679163101f61628031000612e44f94031858a00c40ed800300f900c6001803d016e0b244a78acb054e00c41628803057a1f8c05e800703c2223c41f818b0b92126c4ab810b005e220c2fb8417130a0d7c1c180e2805f062c0178ac70e51042e00385c908a6119c2fa888306d221ec5a585ff01b102de1628003007a02dc4a787e281c7043c43d40b783c2062c447849b000e17244ab805305960af441f82c9001e2aac55088830196114c43d80250e461a0a055c0e301a6042a024c0e1015500f600182c5007a02dc4478049179d02de02085f902a50126162803d0092223c0a4804080930b1401e814304520b1415e883f0592200c0f08007059602dc5048aa103d221ec04d8053151e02440ec8882807b04e408e814703da000c447803d0272051c0018b54807b051c0018881037608a400181430592200c0f080db015a076c034887b057a00f419b8091134e016429e883f018e014c240847f0832008c1af83690dca0de421983df009106ee0a18147000607841648803037615c4115823d0b52066c240809b10f62b7c4418b590e4108ae1e183c7082d06ee0dd82298bd607c20ddc1db144d06360dd818c83eb07d40c64031806206320dac235036903ae075818c83bb07740c640dd81ba0632112c2351275011611a8044807b00f40c64221944a063210dc8cd0319086611a8996842b26cc0c64213845e0632108c2350b59083e115818c80f308d403c420d84920632105c24f0319061e5b4818684131adc4e64205845206320ddc5a70c4a0a5c0dd8b60840709f439c40e5857a03920fdc5750b0614440edc1db031907e609989248127024c0c641f78b3206320fac2970659039607280b683e3000c44341ef808e119c01f41ed8006001a0f5c003058622320e5c30105c227340e582d283cf189402d8bb483cb17b40bd41938c02014a0b1c14f032617a40c4816301ed073e47a85ed039b002c490411f85861f5a068c7e10a1603444d3401b839e063200cc53d1191004600d801100320cd2040c539023d01de0e3853b04fa0fb40e6404b8b0602043a6860680630a9c03b804b082200c4115860103220f1c1e4824c83c30b2c3df411986020b42024c049023107662298ae0830f061c15841d5852e063208fcb3d05d901562da853303d2160c13e811f0ba20c1c184874b0eae24f4352830f00a901ae197806b068d009e233802683a711343eb41cd8afe29fc1ab41c98bfa002c43641c387e217520dfc123116a02e20dec16d0831066e099819a836f10743c483a3054d06d630885f907d2105a05cc451017105e60b3813301b602845d240b9816602e40bc842e831b06d441c40c781460364076856f018d05e60bc818c836b000c55241b3857e017c0764131826203ba07ec2c1103503e62d880a6806303f407f80f9032200c20d7c14f123906b60c981888357034c07180f8835302b405341458aba26aa072c14502620392096c12d025e068a0bdc003035222020bbc17702f6023a0d4c2c511e90696001888080cf07a402c8095009e2a140e2827304f6019a0d0c4cd01e21af20c7c085031d06660b485e482e707a404a895305590516098814506d1054e0b981530331064e0a7817b02ee064a0cec9f7149d066e0b78924829b04b405f814c813f0d5c04f8abc822705ec14d832c801f0b34007880280d71b7c03540eb8b2608b2005c1a103ae00040078abb0342074400581db0002003c0ce81c10336044c0d48007059621ec2e489970a7a1efc02c844b034a02b4075850b06be0cdc1bd82ab0ddd0696000800f0342074400581a910f6001c29e81db132e17f402981c1034a1c820d4c2c50001044e000800f0336201a005c001033a06842fd85f90ab2044c28580190015044e000819d02250006000812b8006223202ac12b00a901be095806e834704ac4944187825624d20c0c12b133104460958396815304ac54f406b82561bd2033c12b1351014609a8180800302a40d180010a5206840ed81d103ae06740e0819b1762206c41c82c30fae016415b885700a2025410c809904fa2472028c2c30fae17f402983010f2a1a6c49e8299055e039c02880bb02522c543fc806b1699014609586a313ea1a6c14c869d08961eb445780bd0222061c03380508153000429481a103b6075c0e085fd00a6206c41c88c70152155448e827d034a069e15b8856834b0c040f488b08347066c47a4001834207440eb819d033617ec2fc85fd0c0a142c005801905860f04308832b000106762fc85fb0339068600185fb0bf20684160888d047a156c50041a1832e066c2fd85fd03420b141618b1d0f2a206c28883c10c2201ae195806a834317f402980030bf617e4446823d100620fc00385a11542031a0cbc003056e065a0cdc5fb0bf2269c0cd8511033b1684001823d058a2c720cdc5f90bf6269c0cd819d0972) (ReplayFast.packedGroup 6 0x20fc0138049043200dc44780070b06047200bc2010596005c0d28007009200ac01e8539007d010e2228a4a805708041658017034a00ac0218887015a07bc0138049043200dc44780070b06078443d822d00b20fb4226875707721a9419b8af906ad010e01b8064805700dc44781e1002e0694015805910f6036c5ca402b857a20fc0138049043200dc44780070b0600ac00b81a50bd6221c056812f0086216c01183010d3608cc10b85b103c606a2021c017034a00ac2ff823d08fe03d2015c037111e2e5401580ad002e0694229846706d2028c052826b00921faa015c017034a050c2298883000e119c015404184562b4201bc00b03c200dc09c8041000e221c01382c900ee200a020c037027207841658017034a21ec2338041057a20fc02181bf1105010e55585fd10b5010601b8139110e009c165800700920104007857f04321e2a020c0070b6a005c0d28467004e220c164880302a6036201bc887004e0b2c00b81a5000e012401b887b01960af441f8041110601fc007804504320a8c52289ea80830af441f81e101e2005c0d282bd107e032c165800715a6003a01bc88703c2009c00b81a5000e01241648803006e220c22980770292037a01bc1e10592200c02c80270092086415e8827107e1a6c2fe80f10085005e15e8017054a0b2454c8017022a078420480ad0a1a01a41e1803700ba013406380b3110617b444780410271013601b83c300ba02b4013804901de0e04051856f0016084200bc2a7009a0b240e082bd022a009c2048225015a03b41af8017019204e45aa4017802e009c02488030432078408a8007013e21ec06a81e1017e220a08ac2bd000e20fc16488030bda2a842f781c9111d031e0568049018d044e09f8190821b05540c6410982ae0632080c159031903ee25e818c819f033c0c640f789760632072c4bf0319038e09b818c80cf14d403340df801606d200dc01b031d036629c820281930b240724061804e0182002c5550009003e164800e818b01243f040c380062cba05dc02703d502d60d587888163231c02488c4814f1f5c02487d4811f22bc02488aa804300841aa82311225008609580c306b2023c02b8413082a00843f081710bb202d40ba80a6811f04ac0618359054e2ec409585090bc217a407180b102d205bc04781bd02760da407b80ba8187057c584403b873e00ea060c19b02660d340b38555174a275c01d8010808f053c089401982ba0632000c001008e00645da404780920b140008003111614e444340018006011c0008049058a00f2023c019039e011c294820100920304059845b018a049c06f80c90201030600182c50032220402380c102622d52060c2c50006220c16587bf0032220405fc5ed111e010615e80290081011e299800300c60b14000c001124200645d0403587fe26ba00cc0030a520064023888d006a14bc2998913123a0d344eb82c300022bd43eb892100ae08544808179083a02ac2c5818c815722bc01781a680b71f840ca4035808e016c4908019006a2f141a680c1032a02ac3f04035808e016c00c891d0a72244c06081950ae200d41ce821103b500d61a28789006a067a02dc04700b6247429c800b1225016e0018047111a189402d402f8936133422180f1005e2a9c56c80c3017e0c24391872f127a194c0c340478092000c51b8019000608042998539058a0b2c01fc467110e00fc023403d911614f443d4019803200f40018a37003200f429e8506807b231c29e891c803300f429480491586006428680030b92018c10081d11762015c06c80e302de06f40b1836902d2028c058808f0276269407bc0fb01d9038e0a7850b0a1a01244d380d1015e178405180f702420da40b281ba81b300f40248ac30a52006428681d100ae2ec400185c900c6080406c82b7090a03b423f89a506d210b420c40d9809214342858353134e034405782b700bf048407188e0803300f40248ac3003214a42ba81f70fc2017c09585d701b2091405a80870c0203861708052816b0da40514087918e120423f80870fae074c02c80b481b31424055c1d101b1017e01e80490fc207dc2ba8ac3118e000c2e48063003214a402f83690902180423f805305c202ac28780870fae016405381d303e602d620c8433017a0384073818d0936062c08a8606814f06b40b685d9021a061405380b502ed02ae30285090156107202fc0490fc2029402f85090372012406cc47f00ae107202fc0a3016216c405280490fc207dc15b80490402215c0fe860100a60b8403a8777151500f65bd8049118e14ec4894019839a017c01e8019123d017e10085350212231201ec1cd000614a40d9850d0b1e00f429e891d1666017a01ec8c7007a017e02f80d8836707340018529040208fc29e88c710f600f40d9423f80c6247459981b2839b01240e640ab83a202aa11cc4ab031904061a88100844f12a40c6412f82b62792088c2d105a6089c0978110825701240a7812a846b01240288b9e846301445cb422f81621782028c5fb009204ac2fc8049163601441a2422d90f608b4447421984f20864445422d83b2222a114c0e10319003e15e82c5001d08562288b5c83db2abc0018802826304e4098411182221aa20a8c1510319076613e85830d4104f609e818c821f17f4087418d831a1fe207cc1e301f106ee0b68246831f))) (q (q (ReplayFast.packedGroup 6 0xac00b83c708fe044a006c00f0085000e16282c300461eb445782b712421f5c07e87a700c2000c48e80550001000e01187d700c2000c01e8001056e1e9c030800300a6006407e804111ea04f401f832106021ad435d86c10dd60b4c094801b020200dc016800d019e01ca00dc167025605fc0c4816b0039000e00c812b027a000c00d802b054a0134071810d020200dc01a807880c303f415b87a700c201c4029891d15420002020c13302a208a40204071803201c2011c2c3004501ce03c810c806700040f489d88007006401980031091008e5cf88f500020adc114802300d610ec3eb80fd10ae24040f481a0800301941628000809b033c0264071829e059c0ea80110bd10006005800080c3018400f4001924200045d04049817a007a002c0090415000602488af0016012403282b70001000e002800280df04bc001406d816e000a035c2150005018e0ed800280bf0774001405b8126000a02bc1fb000501460fc80028017002c00140478336000a021c145000501064dc800280770244001403980da000a016c02d000500ce4fb800280572ec4001402396ba000a010c7970005006e0ef80028033155400140178a22000a008c1f70005003e0eb8002800f0d34001400180ca047c490806501fa000c42b80070f5a0004100800f01b6231c02c8017017a015c0d881d100320bac00d858304fa0084480816d0022014c1808075004a08cc3ab87690d3616cc020839900e6085c09680a90395004606981030c020042010c27d0b060bac02c844501e2010c33c867b0cfe1c2c03887630cde0e6402085d10b66081a008c00302da011c09785ff0021006e001805703a2036c48e805d01320674066850f02de104c01085db02e10066001805703a206c406d88c701ba247400c805305c60c0403a808103fe1da43bb89010732266c53b816d098e044421986c301ce082200cc0030036180410d40178006036c463805910ae08045b7801f05d6006400b827d0046035c1ab40238d3a1a8c3b189f500f6121c03b81bd1201005e48e805d002d00660b781bd120202040c940178006026406880c5002e07f2007c00310ae040c204818b093600bc480800f017a015c05181d1118e00c448e809901ba03340ce850f05d615d42098086801f000c3d68857005e240424d818b000208040818215118e01640e9801f05d6003c48e80990032014c180802315fe19e4346869b0e461d842658acd029a2a1409286070af6068a00fc2210005003e13e85830002035c0424007800600a41148857000e054409e81bd0212240409480f10396014c0718a78800f001c42b80290002040c204801f0b0609f4015803d00a62aac18089010466003c2d988c7010a01641f681d3038a012c1dc848b092e01aa015c003005209f42e4822916de000415381c1010a065405a85ff042100a600182290441007e001822916de215c00082010206247404c80dd003200f40298aab1202003c01188c70cf21a6c391805903a6060c542801f0d861b0435b876f16ea03e4545401f80060c0448e80dd0f5a04641698223043e007c35b8771151601bc4cd401f800604a404c87ad16ea27340f180e701d203444d2847501fe007c18940198006026401d82a70c02034402d8345018a02bc02f400f800602e41138796800f13fc001c19700c601940608003004e03f442b800701062484046800e800f000c013885700d200e40418921000e00a448040078072019400180270182003c42b806901fa001c0c580bb0056231c2268059003219e437287230d02046c55e835f006500662fe80530006009c032810f01fa08042b28022800f019415b80b30006001c07d801900a2215a00cc0390166022c0568aab000e03ec001802704520e3c480841d065628fc00c40b38106012449040078c0a030400188f501860bf42fc8006815b000c034403980c600e4032409781e607d2040c30100b211140788937140a1ad435d86c113ea0b4c0a0811a80bb051c0d7403980ba17ac0018027124204d401c4051940617ec0754041850e070a01cc149071d001e07280968007000c00382c501062ed404088c70006001c01c85c9124202cc0288135029217f430880df00a601040db843b0296240405e87d700b224dc0d340518006001c02e80810072172402880b3038e15fc13e82c301090206024805d0bd6000c00381a71242022c154808112422ed408b80bf0fae2aac05640818072000c00380b304fa01742bf85b50102069a060c5ef00b902fe00182c3000d02ce00180fd000d02b60158900814b0b1449040638006001c1628bb48093000c16280068073000c03180390092020e2f5805c80930124001806303ce020a00ec01d1201003e48e800f11e9028e47a890108a2048a04fc2c103d900ce07381050065025e11c8160810b1f5c5c588c681072484024891e80ff215c024885480ef03c40218445012d01a601380bb0fad01960018007800e223202ec91300ba0b14443405d862e07c2028c91d122614dc463404182da010200cc277003101360718108808b014402480c1009900de01b8044809b24840248bc4806f00dc2c4805100922e6201bc3c702de00da023c16d0025011611a817a807f02140418315008d00f60708920806f01241a2402b88a206fa00bc291045d003e312810a800f0b2c0078017057a) (ReplayFast.packedGroup 4 0xbac047807f014e07a40068095009e019c11d80330c0d0036000844d093614d434d86a3128a25d44fa872b002a00344934017800a027c0078003004e018c034808f00fe2474017801103aa2404106820b001201a4031802700da017c3a28017003e083c20980bd00a61a040128678801b00042dc85bd0936062c467800d024a12340c040058002003c04f8535000a16d400d81d90e96251449387a6803717b4014817a800b003c04f8317156e029c22680050c0a0b1400e801b1741007600081e900a600f419083010d6a1ae40b986c10c9a046411b804e803700041148059054e070401589b70c02038c35189a513ea039c08d817d009a03dc08340058006009c031891d005200440ea80048013002400b400f8006003c422401980aa009c463400f8006003c16187c4801f000400182c110121e4c44888c7016201540134005800a005a006c3ef0111000e00582c512420b0c0018ba0800f05dc193807c8007000407e800d0142003c09982c1007214a40228047000e000c00c848702b624742da801a8033003c028400d8002003c0998047000e000c010806f090e00340f680190b6a14cc00dc057003601ec13e8ac88037016c1a24019808a2472007c2c505862484160800f000624043eb80ab1035003e4908ba10006001c010806b01a6)) (q (ReplayFast.packedGroup 3 0x36000800303d214cc2da858304fa17443ab86a5058a013c3eb40038002000c448879300321f12003c2c30002027c0028605000602c403f80a716b2001c1628901003a003415281e502da00ec20d400d8002027c03f80a7000602c41628b591202079400082a7000a0026001809b02da034c0094007800201740138063123a00440ea820d04160874004800700a60c8417186b50d820462003c0010022018c0ea820d000e08141098097013a0662004c063000600a4004400585860004007809f0a6a001424d800d07da0054175804a802b0034002849b013e003c034818b009200c2006c001000a126c04f800f002e) (ReplayFast.packedGroup 1 0x3282b70002002c052400185861e9c000809f000e000c0f48005001a009c0348a8f1202007c5d080090001))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h60 h63 h64 h90 h92 h94 h122 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3983,(R u1 Z6 1),(R u1 Z6 1)⟩,Z970,Z2057,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1197,(R u125 (R u101 Z2316 101) 125),Z3437⟩,⟨⟨Z540,(R Z4144 u60 60),Z540,Z540⟩,(R u63 Z1566 63),Z2560,Z3690⟩,⟨Z764,Z1846,Z2767,Z3899⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4001,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,Z2170,Z3303⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1233,Z2356,Z3512⟩,⟨⟨(R u92 Z582 92),(R Z4165 u60 60),(R u92 Z582 92),(R u92 Z582 92)⟩,(R Z1630 u64 64),(R (R Z2642 u113 113) u123 123),Z3757⟩,⟨Z797,(R u101 Z1895 101),Z2796,Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1100,Z2228,Z3325⟩,⟨⟨Z444,Z4108,Z444,Z444⟩,(R u92 (R u90 Z1431 90) 92),Z2376,Z3591⟩,⟨Z653,Z1728,Z2674,Z3820⟩,⟨Z864,(R u101 Z1936 101),Z2833,Z3946⟩⟩,⟨⟨⟨Z259,Z4053,Z259,Z259⟩,(R u71 Z1163 71),Z2260,Z3384⟩,⟨⟨(R u90 Z485 90),Z4125,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1509,Z2435,Z3645⟩,⟨(R u7 Z707 7),Z1773,Z2691,Z3873⟩,⟨Z913,Z2022,Z2907,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3987,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z976,Z2117,(R u125 Z3186 125)⟩,⟨⟨(R u71 Z330 71),Z4074,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1202,Z2330,Z3446⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,(R u63 Z1572 63),Z2586,Z3715⟩,⟨Z770,Z1866,Z2780,Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4005,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1051,(R (R Z2194 u41 41) u59 59),Z3307⟩,⟨⟨(R u71 Z367 71),Z4094,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1341,Z2362,Z3524⟩,⟨Z599,(R u92 Z1650 92),Z2647,Z3761⟩,⟨Z804,(R u101 Z1901 101),Z2800,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4040,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1124 u94 94),Z2236,Z3332⟩,⟨⟨Z458,Z4112,Z458,Z458⟩,(R u92 (R u90 Z1435 90) 92),Z2383,Z3601⟩,⟨Z665,Z1749,Z2678,Z3825⟩,⟨Z880,(R u101 Z1940 101),Z2859,Z3950⟩⟩,⟨⟨⟨Z266,Z4057,Z266,Z266⟩,(R u71 Z1171 71),Z2264,Z3390⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,Z1516,(R Z2458 u64 64),Z3654⟩,⟨(R u7 Z720 7),Z1813,(R u37 Z2710 37),Z3879⟩,⟨Z926,Z2026,Z2911,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z991 u28 28),Z2156,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z334,Z4079,Z334,Z334⟩,Z1217,Z2340,Z3500⟩,⟨⟨Z564,Z4154,Z564,Z564⟩,(R Z1601 u127 127),(R (R Z2592 u113 113) u122 122),Z3721⟩,⟨Z775,(R u37 Z1874 37),Z2786,Z3914⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4010,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1073 u69 69),(R Z2218 u105 105),(R Z3312 u127 127)⟩,⟨⟨(R u1 Z389 1),(R Z4098 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2368,Z3550⟩,⟨(R Z621 u5 5),(R u37 (R u1 Z1672 1) 37),Z2653,Z3776⟩,⟨Z811,(R u37 Z1907 37),Z2806,Z3935⟩⟩,⟨⟨⟨Z156,Z4044,Z156,Z156⟩,Z1129,Z2251,Z3338⟩,⟨⟨Z473,Z4117,Z473,Z473⟩,(R (R Z1469 u25 25) u61 61),(R u63 Z2394 63),Z3615⟩,⟨Z689,Z1754,Z2683,Z3829⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1971 7) 37),(R Z2881 u64 64),Z3954⟩⟩,⟨⟨⟨Z290,Z4061,Z290,Z290⟩,Z1182,Z2274,Z3397⟩,⟨⟨Z503,Z4135,Z503,Z503⟩,Z1553,Z2475,Z3661⟩,⟨(R u71 Z740 71),Z1830,(R u125 (R u101 Z2734 101) 125),Z3883⟩,⟨Z940,Z2030,(R u92 Z3096 92),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z996 u28 28),(R (R Z2166 u105 105) u122 122),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4086,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2344,Z3506⟩,⟨⟨(R Z570 u28 28),(R Z4159 u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1609,(R (R Z2615 u49 49) u59 59),Z3752⟩,⟨Z788,(R u101 Z1889 101),Z2792,Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4014 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1087,(R (R Z2222 u105 105) u123 123),Z3319⟩,⟨⟨(R u65 Z424 65),Z4104,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u90 Z1422 90) 92),Z2372,Z3577⟩,⟨Z632,Z1723,Z2660,Z3791⟩,⟨(R u65 Z840 65),Z1931,(R u63 Z2817 63),Z3941⟩⟩,⟨⟨⟨Z161,Z4048,Z161,Z161⟩,(R u7 Z1145 7),Z2255,Z3353⟩,⟨⟨Z479,Z4121,Z479,Z479⟩,Z1502,Z2412,Z3619⟩,⟨(R Z702 u94 94),Z1761,Z2687,Z3854⟩,⟨(R u90 Z907 90),(R u101 (R u71 Z1997 71) 101),Z2888,Z3958⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4066,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,(R u37 Z2291 37),Z3432⟩,⟨⟨Z523,Z4140,Z523,Z523⟩,(R u63 Z1562 63),Z2485,Z3668⟩,⟨(R u71 Z749 71),Z1841,Z2757,Z3895⟩,⟨Z958,Z2049,(R u125 (R u121 Z3136 121) 125),(R Z3977 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3984,(R u1 Z15 1),(R u1 Z15 1)⟩,Z971,Z2059,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,(R u101 Z2317 101),Z3439⟩,⟨⟨Z546,Z4145,Z546,Z546⟩,(R u63 Z1568 63),(R Z2564 u49 49),Z3696⟩,⟨Z765,Z1847,Z2768,Z3900⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4002,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,Z2177,Z3304⟩,⟨⟨(R u71 Z363 71),Z4091,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1234,Z2358,Z3514⟩,⟨(R u92 Z588 92),(R (R Z1631 u28 28) u64 64),(R Z2643 u113 113),Z3758⟩,⟨Z799,(R u101 Z1896 101),Z2797,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1102,Z2230,Z3327⟩,⟨⟨Z451,Z4109,Z451,Z451⟩,(R u92 (R u90 Z1432 90) 92),Z2377,Z3593⟩,⟨Z656,Z1730,Z2675,Z3822⟩,⟨Z865,(R u101 Z1937 101),Z2839,Z3947⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,(R u71 Z1165 71),Z2261,Z3385⟩,⟨⟨(R u90 Z486 90),(R Z4126 u60 60),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1510,Z2439,Z3651⟩,⟨(R u7 Z713 7),Z1788,Z2693,Z3874⟩,⟨Z917,Z2023,Z2908,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3988,(R u65 Z19 65),(R u65 Z19 65)⟩,Z977,Z2135,(R u125 Z3187 125)⟩,⟨⟨(R u71 Z331 71),Z4075,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1205,Z2332,Z3449⟩,⟨⟨Z553,(R Z4150 u60 60),Z553,Z553⟩,Z1581,(R (R Z2588 u113 113) u122 122),Z3716⟩,⟨Z771,Z1868,Z2781,Z3908⟩⟩,⟨⟨⟨Z61,Z4007,Z61,Z61⟩,Z1054,(R Z2195 u59 59),Z3308⟩,⟨⟨(R u71 Z368 71),Z4095,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1358,Z2365,Z3525⟩,⟨Z602,(R u92 Z1651 92),Z2648,Z3762⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),Z2802,Z3932⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R Z1126 u94 94),Z2238,Z3333⟩,⟨⟨Z467,Z4114,Z467,Z467⟩,(R u92 (R u90 Z1436 90) 92),(R u63 Z2385 63),Z3602⟩,⟨Z670,Z1750,Z2679,Z3826⟩,⟨Z891,(R u101 Z1941 101),Z2862,Z3951⟩⟩,⟨⟨⟨Z267,Z4058,Z267,Z267⟩,(R u71 Z1174 71),Z2265,Z3392⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,Z1520,(R Z2460 u64 64),Z3656⟩,⟨(R u7 Z723 7),Z1814,(R u37 Z2716 37),Z3880⟩,⟨Z928,Z2027,(R u58 (R u57 Z2951 57) 58),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3992,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z992 u28 28),Z2158,(R u63 Z3231 63)⟩,⟨⟨(R u7 Z335 7),Z4080,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,Z2341,Z3501⟩,⟨⟨(R Z567 u28 28),(R Z4155 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1602 u127 127),(R Z2593 u122 122),Z3722⟩,⟨Z776,(R u37 Z1875 37),Z2788,Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4011,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1075 u69 69),(R (R Z2219 u105 105) u123 123),(R Z3314 u127 127)⟩,⟨⟨(R u1 Z392 1),Z4099,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1366 u28 28) u59 59),Z2369,Z3572⟩,⟨Z626,(R u101 (R u65 Z1692 65) 101),Z2654,Z3784⟩,⟨(R u1 Z814 1),(R u37 Z1908 37),(R u63 Z2808 63),Z3936⟩⟩,⟨⟨⟨Z157,Z4045,Z157,Z157⟩,(R u7 Z1135 7),Z2252,Z3339⟩,⟨⟨(R u90 Z476 90),Z4118,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R Z1470 u25 25) u61 61),(R u63 Z2401 63),Z3616⟩,⟨Z696,Z1755,Z2684,Z3830⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1973 7) 37),(R Z2884 u64 64),Z3955⟩⟩,⟨⟨⟨Z291,(R Z4062 u60 60),Z291,Z291⟩,Z1183,Z2275,Z3424⟩,⟨⟨Z509,Z4136,Z509,Z509⟩,Z1554,Z2482,Z3663⟩,⟨(R u71 Z742 71),Z1831,(R u125 (R u101 Z2740 101) 125),Z3884⟩,⟨Z943,Z2031,(R u92 Z3097 92),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3996 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u92 Z1014 92),(R (R Z2167 u105 105) u122 122),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1228,Z2345,Z3508⟩,⟨⟨(R Z571 u28 28),Z4160,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1627 u28 28),(R (R Z2616 u49 49) u59 59),Z3754⟩,⟨Z791,(R u101 Z1890 101),Z2793,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4015,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1089,Z2223,Z3321⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4105,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u92 (R u90 Z1423 90) 92),Z2373,Z3578⟩,⟨Z638,Z1724,Z2663,Z3792⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R u63 Z2821 63),Z3943⟩⟩,⟨⟨⟨Z164,Z4050,Z164,Z164⟩,(R u7 Z1148 7),Z2257,Z3359⟩,⟨⟨(R u90 Z482 90),Z4122,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1503,Z2415,Z3620⟩,⟨(R Z703 u94 94),Z1762,Z2688,Z3861⟩,⟨(R u90 Z908 90),(R u101 (R u71 Z1999 71) 101),Z2901,Z3960⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4067,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1194,(R (R Z2299 u41 41) u61 61),Z3433⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R u63 Z1563 63),Z2486,Z3670⟩,⟨Z754,Z1842,Z2762,Z3896⟩,⟨Z961,Z2051,(R u125 (R u121 Z3137 121) 125),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3985,(R u1 Z16 1),(R u1 Z16 1)⟩,Z973,Z2060,Z3158⟩,⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,(R u125 (R u101 Z2322 101) 125),Z3443⟩,⟨⟨Z547,Z4147,Z547,Z547⟩,(R u63 Z1569 63),Z2580,Z3707⟩,⟨Z768,Z1849,Z2769,Z3902⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4003,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1041,(R (R Z2191 u41 41) u59 59),Z3305⟩,⟨⟨(R u71 Z365 71),Z4092,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u92 (R u90 Z1328 90) 92),Z2359,Z3515⟩,⟨(R u92 Z589 92),(R (R Z1632 u28 28) u64 64),(R (R Z2644 u113 113) u123 123),Z3759⟩,⟨Z800,(R u101 Z1898 101),Z2798,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1114,Z2232,Z3328⟩,⟨⟨Z453,Z4110,Z453,Z453⟩,(R u92 (R u90 Z1433 90) 92),Z2379,Z3596⟩,⟨Z657,Z1735,Z2676,Z3823⟩,⟨Z876,(R u101 Z1938 101),(R Z2856 u127 127),Z3948⟩⟩,⟨⟨⟨Z263,Z4055,Z263,Z263⟩,(R u71 Z1167 71),Z2262,Z3386⟩,⟨⟨Z488,(R Z4127 u60 60),Z488,Z488⟩,Z1514,Z2442,Z3652⟩,⟨(R u7 Z714 7),Z1791,Z2699,Z3875⟩,⟨Z919,Z2024,Z2909,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3989,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u58 Z2136 58),(R u125 Z3192 125)⟩,⟨⟨(R u71 Z332 71),(R Z4076 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1209,Z2333,Z3451⟩,⟨⟨Z555,Z4151,Z555,Z555⟩,Z1582,(R (R Z2589 u113 113) u122 122),Z3718⟩,⟨Z773,Z1869,Z2783,Z3909⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4008,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1056,Z2205,Z3309⟩,⟨⟨(R u71 Z369 71),Z4096,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2366,Z3528⟩,⟨Z605,(R Z1656 u94 94),Z2650,Z3763⟩,⟨Z809,Z1905,Z2803,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,(R Z1127 u94 94),Z2241,Z3335⟩,⟨⟨Z470,Z4115,Z470,Z470⟩,(R u92 Z1445 92),(R u63 Z2388 63),Z3613⟩,⟨Z675,Z1752,Z2681,Z3827⟩,⟨(R u90 Z895 90),Z1957,Z2869,Z3952⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4059,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1175 71),Z2266,Z3393⟩,⟨⟨Z499,Z4133,Z499,Z499⟩,(R Z1525 u26 26),(R Z2461 u64 64),Z3658⟩,⟨(R u71 Z736 71),Z1817,(R (R Z2722 u49 49) u61 61),Z3881⟩,⟨Z932,Z2028,(R u58 (R u57 Z2952 57) 58),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3993,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z994 u28 28),Z2161,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z338 7),Z4084,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1221,Z2342,Z3503⟩,⟨⟨Z568,Z4156,Z568,Z568⟩,(R Z1605 u127 127),Z2594,Z3724⟩,⟨Z777,(R u37 Z1883 37),Z2790,Z3916⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4012,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R (R Z2220 u105 105) u123 123),(R Z3315 u127 127)⟩,⟨⟨(R u1 Z398 1),Z4100,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1393 u89 89) u123 123),Z2370,Z3574⟩,⟨Z628,(R u101 (R u65 Z1698 65) 101),Z2657,Z3787⟩,⟨(R u1 Z817 1),(R u37 Z1909 37),(R u63 Z2811 63),Z3939⟩⟩,⟨⟨⟨Z158,Z4046,Z158,Z158⟩,(R u7 Z1139 7),Z2253,Z3341⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R (R Z1473 u25 25) u61 61),Z2404,Z3617⟩,⟨(R Z699 u94 94),Z1758,Z2685,Z3831⟩,⟨Z903,(R u37 (R u7 Z1974 7) 37),(R Z2885 u64 64),Z3956⟩⟩,⟨⟨⟨Z293,Z4063,Z293,Z293⟩,Z1187,Z2276,Z3427⟩,⟨⟨Z515,(R Z4137 u60 60),Z515,Z515⟩,(R u63 Z1557 63),Z2483,Z3665⟩,⟨(R u71 Z745 71),Z1839,Z2753,Z3885⟩,⟨Z947,Z2034,(R u92 Z3098 92),Z3975⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3997,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R (R Z2168 u105 105) u122 122),Z3301⟩,⟨⟨(R u7 Z344 7),Z4088,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1229,Z2347,Z3509⟩,⟨⟨(R Z572 u28 28),(R Z4162 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2618 u49 49) u59 59),Z3755⟩,⟨Z794,(R u101 Z1891 101),Z2794,Z3924⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1095,Z2224,Z3322⟩,⟨⟨Z440,Z4106,Z440,Z440⟩,(R u92 (R u90 Z1424 90) 92),Z2374,Z3579⟩,⟨(R Z651 u69 69),Z1726,Z2666,Z3794⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),(R u63 Z2824 63),Z3944⟩⟩,⟨⟨⟨Z188,Z4051,Z188,Z188⟩,(R u71 Z1158 71),Z2258,Z3372⟩,⟨⟨(R u90 Z483 90),Z4123,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1504,(R Z2432 u127 127),Z3632⟩,⟨(R Z704 u94 94),Z1763,Z2689,Z3866⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),Z2902,Z3961⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4068,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1195,(R u101 Z2304 101),Z3434⟩,⟨⟨Z535,Z4142,Z535,Z535⟩,Z1564,Z2487,Z3674⟩,⟨Z758,Z1843,Z2764,Z3897⟩,⟨Z964,Z2054,(R u125 (R u121 Z3138 121) 125),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3986,(R u1 Z17 1),(R u1 Z17 1)⟩,Z974,Z2061,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z322 71),Z4073,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1201,Z2329,Z3445⟩,⟨⟨Z548,Z4148,Z548,Z548⟩,(R u63 Z1571 63),Z2583,Z3708⟩,⟨Z769,Z1865,Z2773,Z3905⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4004,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1046 u5 5),(R (R Z2193 u41 41) u59 59),Z3306⟩,⟨⟨(R u71 Z366 71),Z4093,(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2361,Z3519⟩,⟨(R u92 Z591 92),(R u92 Z1649 92),(R (R Z2646 u113 113) u123 123),Z3760⟩,⟨Z802,(R u101 Z1899 101),Z2799,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4039,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1123 u94 94),Z2234,Z3330⟩,⟨⟨Z455,(R Z4111 u60 60),Z455,Z455⟩,(R u92 (R u90 Z1434 90) 92),Z2382,Z3599⟩,⟨Z659,Z1737,Z2677,Z3824⟩,⟨Z877,(R u101 Z1939 101),(R Z2858 u127 127),Z3949⟩⟩,⟨⟨⟨Z264,Z4056,Z264,Z264⟩,(R u71 Z1169 71),Z2263,Z3388⟩,⟨⟨Z493,Z4128,Z493,Z493⟩,Z1515,Z2444,Z3653⟩,⟨(R u7 Z716 7),Z1799,Z2700,Z3878⟩,⟨Z922,Z2025,Z2910,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R u65 Z22 65),(R u65 Z22 65)⟩,Z986,(R Z2139 u41 41),Z3198⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4077,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1212,Z2336,Z3452⟩,⟨⟨Z557,Z4153,Z557,Z557⟩,Z1591,(R (R Z2591 u113 113) u122 122),Z3719⟩,⟨Z774,Z1870,Z2784,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1058,(R (R Z2217 u105 105) u123 123),Z3310⟩,⟨⟨(R u71 Z370 71),(R Z4097 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2367,Z3545⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z2651,Z3764⟩,⟨Z810,(R u37 Z1906 37),Z2804,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z155,Z4043,Z155,Z155⟩,(R Z1128 u94 94),Z2250,Z3337⟩,⟨⟨(R u90 Z472 90),Z4116,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1447,(R u63 Z2392 63),Z3614⟩,⟨Z678,Z1753,Z2682,Z3828⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z2875,Z3953⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,Z1177,Z2271,Z3395⟩,⟨⟨Z500,Z4134,Z500,Z500⟩,(R Z1526 u26 26),Z2464,Z3660⟩,⟨(R u71 Z739 71),Z1818,(R u101 Z2729 101),Z3882⟩,⟨Z935,Z2029,(R u58 (R u57 Z2954 57) 58),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),(R (R Z2164 u105 105) u122 122),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z339 7),Z4085,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2343,Z3505⟩,⟨⟨(R Z569 u28 28),Z4158,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1606,Z2613,Z3733⟩,⟨Z778,(R u37 (R Z1888 u5 5) 37),Z2791,Z3920⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4013,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1077,(R Z2221 u123 123),Z3318⟩,⟨⟨(R u65 Z415 65),Z4103,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u90 Z1421 90) 92),Z2371,Z3575⟩,⟨Z631,Z1712,Z2659,Z3789⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),(R u63 Z2815 63),Z3940⟩⟩,⟨⟨⟨Z159,(R Z4047 u60 60),Z159,Z159⟩,(R u7 Z1141 7),Z2254,Z3351⟩,⟨⟨(R u90 Z478 90),Z4120,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R Z1494 u89 89) u94 94),Z2409,Z3618⟩,⟨(R Z701 u94 94),Z1760,Z2686,Z3832⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1988 71) 101),Z2887,(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4065,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1191,(R u37 Z2278 37),Z3430⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,(R u63 Z1560 63),Z2484,Z3666⟩,⟨(R u71 Z746 71),Z1840,Z2754,Z3886⟩,⟨Z956,Z2048,(R (R Z3099 u122 122) u123 123),Z3976⟩⟩⟩,⟨⟨⟨⟨Z35,Z4000,Z35,Z35⟩,Z1025,(R Z2169 u122 122),Z3302⟩,⟨⟨Z360,Z4089,Z360,Z360⟩,Z1230,Z2349,Z3510⟩,⟨⟨Z573,Z4163,Z573,Z573⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2641 u113 113) u123 123),Z3756⟩,⟨Z795,(R u101 Z1892 101),Z2795,Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4035,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1098,Z2227,Z3324⟩,⟨⟨Z441,Z4107,Z441,Z441⟩,(R u92 Z1427 92),Z2375,Z3589⟩,⟨Z652,Z1727,(R Z2668 u60 60),Z3803⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1934 101),Z2829,Z3945⟩⟩,⟨⟨⟨Z247,Z4052,Z247,Z247⟩,(R u71 Z1161 71),Z2259,Z3382⟩,⟨⟨Z484,Z4124,Z484,Z484⟩,Z1508,(R Z2434 u127 127),Z3635⟩,⟨Z705,Z1765,Z2690,Z3868⟩,⟨(R u90 Z910 90),Z2011,Z2906,Z3963⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4069,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,(R u125 (R u101 Z2310 101) 125),Z3436⟩,⟨⟨Z538,Z4143,Z538,Z538⟩,Z1565,Z2541,Z3689⟩,⟨Z759,Z1844,Z2766,Z3898⟩,⟨Z968,Z2056,(R u125 (R u121 Z3149 121) 125),Z3982⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
