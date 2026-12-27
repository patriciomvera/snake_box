import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2477551 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117660227125306) (lf 286739) (lf 286739)) (lf 11363464594523139899412) (lf 14832853203) (lf 139105067049149)) (node (node (lf 1204243) (lf 131956697071716) (lf 1204243) (lf 1204243)) (lf 69823216705591) (lf 9445746396616225063072) (lf 3195163)) (node (lf 6936696433977169445004) (lf 8486466157489704943750) (lf 132506789388489) (lf 3408255)) (node (lf 1384489) (lf 5839151123) (lf 16175194345) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 4362526761) (lf 123709890977949) (lf 9445881521099734106334)) (node (lf 117108525703317) (lf 140200551866527) (lf 9003074085041039229124) (lf 3457353)) (node (lf 8191210140627843104918) (lf 1695949) (lf 1941613) (lf 12885426183)) (node (lf 1053944579064422562) (lf 9003002018649834406084) (lf 2056439) (lf 12215222326))) (node (node (node (lf 79790579942186610048679940) (lf 123158724870216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 94905178124558541550665754) (lf 9298167940976811344028) (lf 8658067569)) (node (lf 118209782210711) (lf 12953559201) (lf 131407143297191) (lf 3490145)) (node (lf 123708011454617) (lf 14027432077) (lf 139104396091565) (lf 92369177608216)) (node (lf 16040452267) (lf 9076770979996205891734) (lf 974951) (lf 12482723892))) (node (node (node (lf 1187975) (lf 117661971955796) (lf 1187975) (lf 1187975)) (lf 68723570810909) (lf 1843297) (lf 141304224555201)) (node (lf 10404368998033204142098) (lf 125908377215173) (lf 7584161893) (lf 3482023)) (node (lf 125905424130181) (lf 62128917192777) (lf 140203773452463) (lf 138548666662936)) (node (lf 12953395345) (lf 6510288921) (lf 8523833403) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 138550948364346) (lf 1335429) (lf 1335429)) (lf 105015642742935) (lf 14967070875) (lf 9445872513900345000124)) (node (node (lf 12013707411) (lf 138553901154406) (lf 12013707411) (lf 12013707411)) (lf 106115691405487) (lf 15504023779) (lf 3424565)) (node (lf 6375596059) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3539327)) (node (lf 11342766217) (lf 14698602707) (lf 1007735) (lf 109962437656616))) (node (node (node (lf 13221666949) (lf 1597519) (lf 13221666949) (lf 13221666949)) (lf 450585) (lf 123709890928845) (lf 9445881518900173848766)) (node (lf 954846693886673028) (lf 9371810785588751483038) (lf 9003074083391570215076) (lf 3375445)) (node (lf 106113677910173) (lf 1794255) (lf 13429788193594314408012) (lf 13422878792)) (node (lf 15906218149) (lf 9003002017000365523092) (lf 2056419) (lf 1597612))) (node (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 9224227824150619963546) (lf 1826911) (lf 70926889525313)) (node (lf 88520954929301) (lf 565315) (lf 9076843046387410583718) (lf 3457381)) (node (lf 11208532131) (lf 15906611405) (lf 130307497500845) (lf 102264782405656)) (node (lf 11745468585) (lf 53332287348821) (lf 8523800663) (lf 647220))) (node (node (node (lf 1433735) (lf 131955623329876) (lf 1433735) (lf 1433735)) (lf 103916399599773) (lf 123710025212121) (lf 3195139)) (node (lf 120409073885339) (lf 125907840311429) (lf 7047258153) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 132506252353741) (lf 9372022478413690945710) (lf 10469408796)) (node (lf 864786797510852752) (lf 119311441764505) (lf 16980598971) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 1107989974220161174) (lf 1810525) (lf 2089087)) (node (node (lf 14161240211) (lf 139654889193596) (lf 14161240211) (lf 14161240211)) (lf 106115691372703) (lf 15504007331) (lf 3522875)) (node (lf 12819112095) (lf 7969930299079227113608) (lf 7449960547) (lf 11274616839)) (node (lf 1342130966160039970) (lf 12544200349672429731908) (lf 811091) (lf 117659019165736))) (node (node (node (lf 73735) (lf 15302418532) (lf 73735) (lf 73735)) (lf 3557105689) (lf 123709890863261) (lf 70927023841393)) (node (lf 87421443301523) (lf 4362592289) (lf 61029808365639) (lf 3490133)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 132507057873069) (lf 14362402902)) (node (lf 7449468971) (lf 103367511432038939215151126) (lf 1859763) (lf 14228488276))) (node (node (node (lf 7379382255801213173892) (lf 14362001487) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 35738222026805) (lf 140202833862871) (lf 141304359002353)) (node (lf 88520954912905) (lf 1728707) (lf 62129454243941) (lf 3457383)) (node (lf 55528894275619) (lf 647239) (lf 69826572574823) (lf 10201194520)) (node (lf 16174669993) (lf 6510288983) (lf 17114783927) (lf 15033172020))) (node (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 139101174472877) (lf 123709890961617) (lf 3449251)) (node (lf 981871590655615122) (lf 8412670172895966150788) (lf 62129453998121) (lf 3391869)) (node (lf 100617059377319) (lf 132506252353681) (lf 13577380161132323242088) (lf 13087506460)) (node (lf 3959857203) (lf 123709622493385) (lf 16846250171) (lf 131953610063926)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 4362526773) (lf 68725987057693) (lf 115457138711704186097745982)) (node (lf 86321931657363) (lf 105015911309487) (lf 13134568226422340206628) (lf 3547567)) (node (lf 14966579355) (lf 8560262142083443753096) (lf 15906726059) (lf 1105972)) (node (lf 129204227498147) (lf 121510330785989) (lf 2056437) (lf 131952670539816))) (node (node (node (lf 1122439) (lf 17047249022) (lf 1122439) (lf 1122439)) (lf 532505) (lf 139103053717661) (lf 8658083937)) (node (lf 118208171548823) (lf 106115691421857) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 123705863938193) (lf 7315497029) (lf 139104396091621) (lf 16107233392)) (node (lf 1564847) (lf 122609976533143) (lf 16980549845) (lf 15436447846))) (node (node (node (lf 112711552966797) (lf 16107823216) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860061) (lf 140202699579551) (lf 141304358904001)) (node (lf 972861642219094152) (lf 55530236715013) (lf 7584161895) (lf 3244397)) (node (lf 125905424130211) (lf 1695943) (lf 140203907735783) (lf 123155503644696)) (node (lf 16174653609) (lf 6510288981) (lf 70376663875672) (lf 16912449588))) (node (node (node (lf 1187977) (lf 126458870415456) (lf 1187977) (lf 1187977)) (lf 1135011022429847708) (lf 8302034753247350751392) (lf 3162383)) (node (lf 1286173) (lf 98531217821735768159698950) (lf 128108608659625) (lf 3506557)) (node (lf 127005875364007) (lf 1728595) (lf 141303419363565) (lf 131951865233436)) (node (lf 12282388627) (lf 1008925627905638600) (lf 14020102025499227553852) (lf 13087752250))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123157785346106) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1499191) (lf 16846135515) (lf 139104664395965)) (node (node (lf 1812127763) (lf 138553766936676) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 1859683) (lf 3211559)) (node (lf 8117414157133615939732) (lf 1646665) (lf 132506789388457) (lf 3441023)) (node (lf 2751782949) (lf 14430150867) (lf 16175194321) (lf 102265856147496))) (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 4362526745) (lf 139103053766869) (lf 9445881521099734106302)) (node (lf 117108257235077) (lf 140200551833775) (lf 9003074085041039229092) (lf 3244363)) (node (lf 1318945) (lf 1679555) (lf 62129722712165) (lf 12886007872)) (node (lf 12684992683) (lf 8117540287063797563540) (lf 2023651) (lf 12483657786))) (node (node (node (lf 84122371432581) (lf 125357748158536) (lf 84122371432581) (lf 84122371432581)) (lf 7010609527555859234970) (lf 9298167940976811278492) (lf 8658067553)) (node (lf 6715326495144419672198) (lf 17248559293) (lf 9076870068535266394310) (lf 3514795)) (node (lf 123708011454609) (lf 14832738501) (lf 132507057627309) (lf 11543969816)) (node (lf 12819226791) (lf 9076798002144061472918) (lf 974935) (lf 12885426228))) (node (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (lf 106115557187757) (lf 106390194929471084095537232) (lf 141303419248833)) (node (lf 87421711769747) (lf 117111478853765) (lf 62129454227529) (lf 3359091)) (node (lf 125905692565637) (lf 101553901283135817486237712) (lf 8855513644349823500462) (lf 139648178307096)) (node (lf 16174817449) (lf 5973286937) (lf 17114833147) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 139650460008506) (lf 1597573) (lf 1597573)) (lf 135802505322663) (lf 14698569883) (lf 9445872513899808129212)) (node (node (lf 14161191059) (lf 139653412798566) (lf 14161191059) (lf 14161191059)) (lf 106115691405471) (lf 15772459235) (lf 3506485)) (node (lf 4228112407) (lf 114912455598217) (lf 1080992019110232232) (lf 10200743943)) (node (lf 15637749927) (lf 14430134419) (lf 974931) (lf 11274936360))) (node (node (node (lf 13221798021) (lf 14228676692) (lf 13221798021) (lf 13221798021)) (lf 4362510377) (lf 139103322218709) (lf 9408965512754617893054)) (node (lf 954848892909928580) (lf 9371810785588483047582) (lf 9003074085041038983332) (lf 3391829)) (node (lf 123705863954589) (lf 1794243) (lf 13429788191944845590604) (lf 1105999)) (node (lf 15906349229) (lf 9003002018649834291348) (lf 2056403) (lf 13423181896))) (node (node (node (lf 92919001391241) (lf 139651399532616) (lf 92919001391241) (lf 92919001391241)) (lf 9224218816401005428890) (lf 69825498701911) (lf 8657969249)) (node (lf 119307280507029) (lf 581699) (lf 9076870068535266164902) (lf 3359079)) (node (lf 11476983971) (lf 15906480269) (lf 139104127393965) (lf 105563317338136)) (node (lf 12953444525) (lf 48934106603593) (lf 7986798679) (lf 1695796))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 139100906021037) (lf 123710025212113) (lf 3227907)) (node (lf 102815008776339) (lf 125908377182341) (lf 57731139051561) (lf 3187075)) (node (lf 96218610196643) (lf 132506252353737) (lf 1974385) (lf 100066027552796)) (node (lf 1080959579624636560) (lf 123709622509769) (lf 17114816747) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 12885549120) (lf 1597587) (lf 1597587)) (lf 1107986125593821334) (lf 53332555817045) (lf 115457138711704186634747998)) (node (lf 7748434236364146507923) (lf 140200686117047) (lf 15772442787) (lf 3350935)) (node (lf 14966595743) (lf 8560226109437932765320) (lf 7449960491) (lf 11275395112)) (node (lf 96218878664867) (lf 12544200349672429731860) (lf 679987) (lf 123156577386536))) (node (node (node (lf 188423) (lf 15436636262) (lf 188423) (lf 188423)) (lf 434217) (lf 139103322218653) (lf 70927023841377)) (node (lf 100615582834835) (lf 4362575905) (lf 108203214782563847118798918) (lf 3359063)) (node (lf 88521223381137) (lf 5436448837) (lf 139104127639781) (lf 15033491552)) (node (lf 7449600047) (lf 103367511405016791359471638) (lf 1728691) (lf 14362706006))) (node (node (node (lf 7379454313395251101828) (lf 15301640271) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35738222026781) (lf 123710025162911) (lf 141304359002337)) (node (lf 119307817394325) (lf 1859779) (lf 7047274597) (lf 3506535)) (node (lf 55528894308389) (lf 778319) (lf 69826572574767) (lf 13892780056)) (node (lf 16174817455) (lf 5973401673) (lf 16577781975) (lf 15301640244))) (node (node (node (lf 1187981) (lf 131955757547606) (lf 1187981) (lf 1187981)) (lf 139101174472861) (lf 141302345474265) (lf 3514795)) (node (lf 981886983952629915) (lf 1630279) (lf 7047028777) (lf 3416479)) (node (lf 127005875314855) (lf 8265082710607389065360) (lf 13577380161132323209296) (lf 109961632350236)) (node (lf 3959840787) (lf 123709622493337) (lf 16846119099) (lf 138550679928886)))) (node (node (node (node (lf 4630683653) (lf 123158187999296) (lf 4630683653) (lf 4630683653)) (lf 3691421737) (lf 68725718556701) (lf 115457138711701987074490430)) (node (lf 117108257235091) (lf 105015911309471) (lf 13134550210374361710628) (lf 3227973)) (node (lf 12819095703) (lf 647245) (lf 16846282987) (lf 12214255623)) (node (lf 129204361715875) (lf 117112149942421) (lf 2007267) (lf 138549740404776))) (node (node (node (lf 1237127) (lf 13422420040) (lf 1237127) (lf 1237127)) (lf 335897) (lf 139103053652125) (lf 8658083905)) (node (lf 118209782161559) (lf 141300197744829) (lf 131407277777095) (lf 3375457)) (node (lf 123708011454621) (lf 14027432133) (lf 132507057823949) (lf 16912539772)) (node (lf 1958063) (lf 9076798002144061571270) (lf 16443547861) (lf 16107536496))) (node (node (node (lf 918828892453732493) (lf 16912449615) (lf 918828892453732493) (lf 918828892453732493)) (lf 35738221977629) (lf 8265145767599913156766) (lf 141304358772929)) (node (lf 972865490711134344) (lf 97926681079912863791333380) (lf 62129454243913) (lf 3375473)) (node (lf 125905692565667) (lf 1827023) (lf 140203907735727) (lf 125354526933016)) (node (lf 12953428113) (lf 5973385289) (lf 2056315) (lf 17046683700))) (node (node (node (lf 1319057) (lf 131956428636256) (lf 1319057) (lf 1319057)) (lf 1564735) (lf 9445746397716005191840) (lf 3211535)) (node (lf 103914386186389) (lf 127008023060679) (lf 132506789404873) (lf 3539325)) (node (lf 8486285992611741450374) (lf 5839167571) (lf 132507192107217) (lf 138548935098396)) (node (lf 12550824099) (lf 977398781112287384) (lf 14020102025499227422780) (lf 109963645616186))))) (node (node (node (node (node (lf 1106053) (lf 126456320278586) (lf 1106053) (lf 1106053)) (lf 105015642841255) (lf 14832853147) (lf 9445872513900345131228)) (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 69823216705567) (lf 6913040483) (lf 3195179)) (node (lf 8117414157133615939724) (lf 44535120453701) (lf 128108474212521) (lf 3473791)) (node (lf 11342766245) (lf 14698586323) (lf 16175177937) (lf 105564391079976))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 532535) (lf 121510733455517) (lf 9445881521099733975230)) (node (lf 117108525670533) (lf 140200551833759) (lf 8707908163813707907236) (lf 3178833)) (node (lf 53330676293661) (lf 1794253) (lf 68727060930661) (lf 1105987)) (node (lf 95119232770189) (lf 9003002018649834406036) (lf 2023635) (lf 12886310976))) (node (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 9224227824150620029098) (lf 9298154428528259072156) (lf 8658067521)) (node (lf 7896026205551422750854) (lf 17248559265) (lf 9076870068535266394278) (lf 3391845)) (node (lf 2885984291) (lf 15906480325) (lf 139104127590605) (lf 10200973336)) (node (lf 16040452263) (lf 9076798001593970114710) (lf 974903) (lf 1597492))) (node (node (node (lf 1433745) (lf 125358553464916) (lf 1433745) (lf 1433745)) (lf 106115557187741) (lf 106390194929471084095537184) (lf 1157564759124345056)) (node (lf 102815008792731) (lf 125907571875973) (lf 62129454227497) (lf 3391859)) (node (lf 774711505958748292) (lf 123709085556937) (lf 9372026984762365821102) (lf 92369446043676)) (node (lf 16174620817) (lf 123709622509781) (lf 16980599019) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (lf 855784546461073558) (lf 16846119067) (lf 9335178535360133824700)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 140200686117051) (lf 15369789603) (lf 3522869)) (node (lf 10805829787) (lf 128107668906181) (lf 1080992018976014504) (lf 10201653272)) (node (lf 128104447402121) (lf 14698569875) (lf 1007715) (lf 13892911144))) (node (node (node (lf 7231862348606289805445) (lf 14362894422) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4362510361) (lf 123709890928797) (lf 2105473)) (node (lf 1237015) (lf 1581121) (lf 1892455) (lf 3424597)) (node (lf 106113677910169) (lf 1925315) (lf 132507057873125) (lf 1695879)) (node (lf 130303739076749) (lf 1761367) (lf 2056371) (lf 1409103))) (node (node (node (lf 110511187435657) (lf 14227767375) (lf 110511187435657) (lf 110511187435657)) (lf 9224227823600260169882) (lf 69825498701855) (lf 8657969217)) (node (lf 119307817394327) (lf 1614019) (lf 9076870067985174806694) (lf 3408231)) (node (lf 8338730055520019054755) (lf 8707854109071898083468) (lf 8855504637150434525356) (lf 13087473688)) (node (lf 16174669997) (lf 5973401685) (lf 17114783975) (lf 14227767348))) (node (node (node (lf 927837191354318982) (lf 123159664394326) (lf 927837191354318982) (lf 927837191354318982)) (lf 139100906021021) (lf 141302345490653) (lf 3252619)) (node (lf 120409073901723) (lf 7822338331541218279556) (lf 7584161865) (lf 3219847)) (node (lf 100616656707747) (lf 123709085524113) (lf 62129856913489) (lf 102265050841116)) (node (lf 1080969475363504272) (lf 123709622509721) (lf 17114816731) (lf 125356540198966)))) (node (node (node (node (lf 1597603) (lf 13893107776) (lf 1597603) (lf 1597603)) (lf 1107989974220062870) (lf 68725987057749) (lf 115457138711704186634747966)) (node (lf 1220629) (lf 140200686117039) (lf 1876069) (lf 3375425)) (node (lf 10671579287) (lf 8560262138234951729288) (lf 7181459499) (lf 1409031)) (node (lf 102816082665643) (lf 12544182333624451366932) (lf 13651140118577370775602) (lf 125355600674856))) (node (node (node (lf 319495) (lf 16107724912) (lf 319495) (lf 319495)) (lf 434201) (lf 139103053717709) (lf 70927023841345)) (node (lf 118207768879251) (lf 11806492703664705601568) (lf 108203214782563847118798886) (lf 3408215)) (node (lf 106113677893785) (lf 7315529805) (lf 130307900350637) (lf 15301927012)) (node (lf 1433771) (lf 103367511432038939215052822) (lf 9224480056518695862450) (lf 15033794656))) (node (node (node (lf 95118293082253) (lf 15302516836) (lf 95118293082253) (lf 95118293082253)) (lf 33539064504349) (lf 140202833862815) (lf 141304359002305)) (node (lf 720660063086346376) (lf 1613893) (lf 57731273498697) (lf 3539303)) (node (lf 55528894275589) (lf 909391) (lf 132507192090855) (lf 116558433779736)) (node (lf 12953428137) (lf 5973401625) (lf 16577781943) (lf 15435874356))) (node (node (node (lf 14026940557) (lf 138552827412566) (lf 14026940557) (lf 14026940557)) (lf 139100905906333) (lf 123709890961569) (lf 3547567)) (node (lf 981886983818403986) (lf 56630687899719) (lf 132506789404901) (lf 3441021)) (node (lf 100617059360931) (lf 8855378520966094717072) (lf 13577380161132188991568) (lf 13892812828)) (node (lf 12550856883) (lf 119311307448473) (lf 2072701) (lf 139650191573046)))) (node (node (node (node (lf 4630814725) (lf 125357211287616) (lf 4630814725) (lf 4630814725)) (lf 3691421721) (lf 123709890978005) (lf 141304358887615)) (node (lf 117108525670547) (lf 140200551866551) (lf 130307766132933) (lf 3227975)) (node (lf 14966579351) (lf 876623) (lf 16040943787) (lf 12214919222)) (node (lf 1053937981860438178) (lf 121510599237781) (lf 2007251) (lf 139649252048936))) (node (node (node (lf 1368199) (lf 116561655005256) (lf 1368199) (lf 1368199)) (lf 1531963) (lf 9298167940976811344076) (lf 70927023743073)) (node (lf 100615985488019) (lf 17248559295) (lf 131407277777063) (lf 3408225)) (node (lf 106113677861009) (lf 14832771277) (lf 132507057823917) (lf 17046757502)) (node (lf 11745452199) (lf 8191327264458147414166) (lf 2023543) (lf 17047060606))) (node (node (node (lf 647215) (lf 16913129596) (lf 647215) (lf 647215)) (lf 68723839311925) (lf 9371954918371161129118) (lf 141304224686305)) (node (lf 972865490711117960) (lf 117111747322053) (lf 7047274569) (lf 3408241)) (node (lf 95119098552453) (lf 1958095) (lf 140203773485287) (lf 126454038577176)) (node (lf 16174817453) (lf 5973385241) (lf 8523849851) (lf 102266795671606))) (node (node (node (lf 14027071633) (lf 139653010145376) (lf 14027071633) (lf 14027071633)) (lf 69823350956091) (lf 9445746397716005126304) (lf 3244303)) (node (lf 121506572230805) (lf 7896134315035445444742) (lf 132506789404841) (lf 3359103)) (node (lf 8486322024707362447494) (lf 6107603027) (lf 16175194349) (lf 11544100904)) (node (lf 12550824083) (lf 6376087579) (lf 139105067180253) (lf 13893058618))))) (node (node (node (node (node (lf 1204357) (lf 131953878499386) (lf 1204357) (lf 1204357)) (lf 100617327796375) (lf 16846151899) (lf 9445872513900345131196)) (node (node (lf 10403094675) (lf 131956831289446) (lf 10403094675) (lf 10403094675)) (lf 106115691405495) (lf 6913024035) (lf 3244331)) (node (lf 8117414157133615890572) (lf 99135164195684672269221896) (lf 132506789159081) (lf 3506559)) (node (lf 128104447402149) (lf 14295916691) (lf 9445818464107210014928) (lf 13087604776))) (node (node (node (lf 11074183301) (lf 13423370312) (lf 11074183301) (lf 11074183301)) (lf 450601) (lf 139103053766813) (lf 9445881521099197104318)) (node (lf 702645114753925252) (lf 7084410014100092207262) (lf 9003056068993060733092) (lf 3244369)) (node (lf 88521357631641) (lf 1925325) (lf 62129722662989) (lf 1597575)) (node (lf 12684992677) (lf 9002984002601856041108) (lf 2023603) (lf 1409091))) (node (node (node (lf 110511187370117) (lf 131954818023496) (lf 110511187370117) (lf 110511187370117)) (lf 9224227824150620029082) (lf 9298167940976408625308) (lf 70926889525345)) (node (lf 1253401) (lf 1153027620231151776) (lf 8781695141208057757862) (lf 3424613)) (node (lf 6644080675) (lf 13758931085) (lf 139104127590573) (lf 100065759117336)) (node (lf 16040583343) (lf 1777753) (lf 8523800679) (lf 13422362676))) (node (node (node (lf 1302663) (lf 126458065109076) (lf 1302663) (lf 1302663)) (lf 139101174472891) (lf 106390194929469984315408416) (lf 1157564758318907584)) (node (lf 102814874558611) (lf 125908377247941) (lf 7047258185) (lf 3252619)) (node (lf 1368103) (lf 132505178579145) (lf 9372026984762097385646) (lf 11544002588)) (node (lf 16174817425) (lf 119311441764553) (lf 16980599003) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 9445872510601273245884)) (node (node (lf 14161207443) (lf 139654083887216) (lf 14161207443) (lf 14161207443)) (lf 106115691372719) (lf 15772475619) (lf 3359035)) (node (lf 10805829783) (lf 8560262142083443769540) (lf 7449976939) (lf 10470088732)) (node (lf 1044928033423917192) (lf 1744981) (lf 1007699) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 15033983072) (lf 1105927) (lf 1105927)) (lf 532533) (lf 139103322218701) (lf 8658083965)) (node (lf 84022336846697872777953286) (lf 4362592317) (lf 61029942616135) (lf 3473749)) (node (lf 123705863954585) (lf 1925339) (lf 139104396091627) (lf 14228185172)) (node (lf 8707709974640019669132) (lf 103367511432038939215151174) (lf 1859795) (lf 1695916))) (node (node (node (lf 110512261243017) (lf 14228774996) (lf 110512261243017) (lf 110512261243017)) (lf 1548349) (lf 140202833862875) (lf 8657838145)) (node (lf 119307280507017) (lf 1630403) (lf 1908841) (lf 3424615)) (node (lf 1351717) (lf 663631) (lf 1957999) (lf 109961363914776)) (node (lf 12953444521) (lf 53332287348809) (lf 17114783959) (lf 14362001460))) (node (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 106115557073053) (lf 123710025212065) (lf 3326211)) (node (lf 837756402579759250) (lf 8412634141899923931268) (lf 7584161833) (lf 3375485)) (node (lf 127004935774371) (lf 132505178546321) (lf 111225898279995991999184976) (lf 105563585773596)) (node (lf 1466419) (lf 119311441666201) (lf 17114816699) (lf 126456051843126)))) (node (node (node (node (lf 873787397950718084) (lf 116561118134336) (lf 873787397950718084) (lf 873787397950718084)) (lf 9076653868811560468630) (lf 53332555767837) (lf 115457138711704186634616894)) (node (lf 46732801187861) (lf 140200686117023) (lf 13134568226422340206660) (lf 3522881)) (node (lf 12819095707) (lf 8560262142083443769480) (lf 16040960235) (lf 1409159)) (node (lf 102815948431523) (lf 12544200349672429617172) (lf 2023669) (lf 126455112319016))) (node (node (node (lf 581639) (lf 16913031292) (lf 581639) (lf 581639)) (lf 532521) (lf 121510330736797) (lf 8658083953)) (node (lf 100615985504407) (lf 12953575613) (lf 108203214755541699262988326) (lf 3424599)) (node (lf 123705863938201) (lf 6241755205) (lf 139104127639725) (lf 15436144742)) (node (lf 1433767) (lf 122610110881991) (lf 16980549861) (lf 15302230116))) (node (node (node (lf 95118293049477) (lf 16107044943) (lf 95118293049477) (lf 95118293049477)) (lf 68723570860085) (lf 140202699612375) (lf 141304358904033)) (node (lf 972865490711134356) (lf 55531042054213) (lf 57731273498665) (lf 3195245)) (node (lf 95119098552483) (lf 1712335) (lf 140203907735787) (lf 117657945423896)) (node (lf 11611218065) (lf 53332287332425) (lf 16577650871) (lf 16107044916))) (node (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 864795044787617948) (lf 9445746397716005191888) (lf 3211529)) (node (lf 981886983952621714) (lf 98531217785703672605851654) (lf 128108608659657) (lf 3473789)) (node (lf 127005875298467) (lf 8855446076609906966672) (lf 132507192107241) (lf 125354795368476)) (node (lf 12282388643) (lf 123709622395033) (lf 14020102025499227553884) (lf 105565599039546)))) (node (node (node (node (lf 10000343173) (lf 126456722931776) (lf 10000343173) (lf 10000343173)) (lf 450613) (lf 139103322218715) (lf 140203773386943)) (node (lf 86321931657349) (lf 140200551866543) (lf 130307766132901) (lf 3342663)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 9224444023324234498218) (lf 12483354682)) (node (lf 1053944579064430763) (lf 121510330671253) (lf 2007219) (lf 1409076))) (node (node (node (lf 1630343) (lf 117661166649416) (lf 1630343) (lf 1630343)) (lf 94905178124558541550665770) (lf 8265136760400524181660) (lf 70927023611969)) (node (lf 118209782145171) (lf 141300197744801) (lf 128108608413863) (lf 3440993)) (node (lf 123705863905425) (lf 15906513101) (lf 139104396091597) (lf 85772107743256)) (node (lf 12819226795) (lf 9076798002144061571222) (lf 1040503) (lf 12214255668))) (node (node (node (lf 9961593105864873607174) (lf 17046683727) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723839311901) (lf 9371950412022486253726) (lf 141304224686273)) (node (lf 32437539397651) (lf 125907840344261) (lf 7047274537) (lf 3457393)) (node (lf 125905692598437) (lf 1712209) (lf 140203773485231) (lf 131951596797976)) (node (lf 16174653585) (lf 6510288969) (lf 8389615675) (lf 105565330604086))) (node (node (node (lf 1712273) (lf 126459138850916) (lf 1712273) (lf 1712273)) (lf 69823350956087) (lf 9445746397715736690848) (lf 3227927)) (node (lf 121508719730837) (lf 8486430125394151096454) (lf 128108608430249) (lf 3383707)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 132507192074449) (lf 11274715176)) (node (lf 4094074901) (lf 14967087323) (lf 139105067180221) (lf 116560715481146))))))
set_option maxRecDepth 524288 in
private def p2477551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e406e80db01fe021413c8689133602ac0fa824d0012067247ec1e111f9146e2e886270c4a0d742d6851b041e05cc2b14a1585460a940364a1386da11fa508c0bb01b52266391880f0b86170440c881f02e6267a314c47f06b61154036803b0072036a313c6290b42189a218c5ef113210c413c4689864e1a22255c5970c4109960fa8265048d1296255859b0949283e191832b0879008601080d4888f14042504441888e0c942204a0d89f205cc244820f042a132446080bb05fa26660248998941712244fa4a098e3e01b2503c197029928160f88257040125f62cb859b12f9280e2ee86330c2d28062e189ff8c86176234dc6e70d3527f610f87de93b313b42ec41ff83fe27624fdc2330f8527e605683b293ef0f4449049f58b9a156426149f3878e17624f8c5a10b2e27be29f860493db0f041e1838908b927ae2ef89e9883217ea4f3c8c1042127962d283a093c710e41d249e18846103a480c2130422070c48049df93b225a42fd49dd84ae247a1d5c5b3074d0e8e1d1859d0755276e027831493b310541c949d78b1e0e4a4eac1670425270616b89c093a725a41c945758bf223342ba49d183b6072c0364919892e1b2648c86c8939f0f4c2ec49cd890a12ca4e5c22f0fb52726119879c81ef046407b49c782e6083a4e2c3470951270e27a84a28feb02fc10946a38b8a1fd218fc6a3063d27062428496937f02ec1e04115811a04524ddc097082e26ea4dec49b0b220e524ddc3d7137523d616b88f493770b5c1cb488b8b82222a4dcc5a90b32141425149b7817608424dac4f9094526be2f189af0fb526ce13887bc936308d43b149af8bc626b6117882504661e740ea87bc9357078c44749a9845e20924d3c16d041d269617384a8834306f40a581a0822b045407b49a385ca129a4d0c98f02c2063c25184a7068a008c17648b1825e22c24cfc0bb0426035c06d801f1181250605d821287370e6c17645118a22181c1a189409327108c4c946b38dfe1aca4cec1f5050e091a4cdc087080a03c24ccc161031d265e089807b00d9265617383a093270e141d4499189120b8427b84a6931f16ec0b082eb094d263605c83be9317155c4c4c52f0b0d261e2aa848f098526161c483ba930702dc036498183a201b24bfc52d091612824bec173099125ee05183a692f315640b984c492ef079c0e9806c92eb01ec0dd806c92e702ec17d83c092e3121424c496f860213fc17e496d8bba17e249fc11701dd070628b8565038e070412245118c161824297853f127d143e2878511092d186e1bd83b08c33186c2c4861892d7178411f49698dea183e37486ac8c17182c2cc860e92c70de41df4195832a01b4072829b048d06560ca896292cf0b8425049658b5218324b1c2990489258614d806c92bf1744108495d899e17624adc64b0bb10a7e14f82a100d9256640e85391041255e22885cf0c49255640e84e1104123060fb88c092a7065c12549518bd217bc448428b83ea039414d891a85130a24145494f8896185a4a6c1c900d9252e2cb860892930a74108494782e20a6410649458b5e0e924a1c365090125062f2893f8bce0cc249ec5b9087224ee139860890f7193c326887a84a309443d14939918e1bba46bc295052e01b2365c8d70d9524de1438210926b05c4036493387ee04dc06d493182b2063a497c547094524b629c84a292571744152821092530d141a18604924f05cc0c749258bc61812491c4e10bb1248627085c30bb1247e2ef85fa923b1304315491b8422168412349198dc21bda48bc5bb05c2129a48ac16d03ee084a489c48509a6126a488c2930ba2188a487c017059a0b3c18a490d8b821762145c28b00d9242e0b888ff91fe0a3c484c5a70429241e00b890582da07dc106490383722406088806c91ff0a3c10648fd839e01b247dc6dd0d8b1bcc36248f9870a0e92472c5bb0b5e123447283a691ef0f3447ac37b072923ce2e783be91a30fd406d46ab88ce234435548f191e207540ec882091e31e940f187ba91df16dc2a3860691db0fd404d80d891d7105c1ec839691d307643eb482b9056005a473c36b062d239604d801691c70e1c04946c78dd21b1a470c7f90e3e005a46fc653103523761fb814101b5236e46386ba91b3046407848d78dfe1b6a46ac4390c111b0636186c091a71194378c6f111a31bcc35e48cf87060f02466c8ab0db9232e46386da8d9f1ba436748c9882e049423248c78dfe1bf2462c6cf0dd21c0a461c48909f21312460c1f9002d22fe21c860c917b0ec435bc7030dd21ada210c43108420cc245dc3d5107d19d633a868c91730e0c1dd48b7902222d611787c69167026c1c383a4916304fc036484589be2112371c6e30b29006600c80028d6304c40a1806c8ce719cc35848ab8de61bc244dc89b115522be37f86ca9157189445587c68cdb000c336866a915b1b8436448ab845e087c40882930fc51a5e33a86969153087c3f148a785260a7413b48a58de61aaa451c06300ca0a9a450c003063e19ac37386a2913f10ac3024689865e1112338c6710d1122762ef85f8913717443f1821f0f8d22662f585ed066104ae09c812b00d90cb61968016908321041e883df107d210643683d31081218e43083d110c5225e17083a0912b089411787be9127221c43f84d91101221e27084d3110d088e10c82230e89) (ReplayFast.packedGroup 6 0x262a1b1c4d312e10b6e167896e82d307d44a34035806a05a2057c033015d0b261a7836280830b2416d40318062010217cc03705f10bde01b82f68d330d744ba46918b7626421adc35b132d0dd62dc899285db0b3417640538072014a028c03900a10d5e1ab837486e70d5c1b9437786ae0dda062c03b0189030e01d80c282fb00f40be417b807a05ea2b1c35d0ac505fe01e817e8d1f28dc431445d86b61172177c2cd05dd15961ae85648acf0d742b3445f86b6117a22dc35b08b50c06167830085fb0b3c17e456986ba15a217fc2cf05fd1a161b6806c8d03154424284b48cf7275c2fd46698cb6114423d451385f6276a239c669000511b627484ef110111a6224862a88831a6434844318dfe1a3a202c07b12050ff6246814c872f16a42624279817e08420ccc91d042d064637f86e28233077c0e6806c8213065c12240ff8be2091200cc199029900061c785f5147600643d287a90e2e1ebc0008441032208d43a18a27021218b423982330efa07840e780ff00da230405b804501b5042651d80190f4a00040c885f5071e11043d787a9144e0b1c13c81f5023218bc0844119947600643d28191023203fe3d287af0e2e23c40f080ff126906463d78717143a078408c40ff8baa175c3dc87b301c30f34520400183221ea438b87af082203e400080ff058a04640f081cf01c201b404c809f016e241a0d5c449077503fe07f8191846a1d0a07fc41101f200041c785f5144e0b1c07f87a90e2e1ebc2fa838f144e038408cc2330ef904263de843108d103860f081cf00da02dc06a80450312230410640018f5e1c5c3d6871504f60a4c1438a1d0f7a1e8c03785dd0c5e16fc0f8825713ba1bbc37f868f0dfa25ac12086151466144c0d8810907fa017c33d86ed0d021a1407080010321006651d8119003207540d58a0e86530f341ee87568643175c06082108357076c0e581d50bea0e3c1908441144e1bec504806d016e246c0d5847308da035c0908405010e03d20d5c38f0bea11040ea81cb144e07740ed8a0906421bec036891b016e0b1c0d581a7148a19ac1c786fb0bea0c84344844108220ca44e486f50b7e1ba435682330eca1e1c3cc8097072e0f1c1e680db01ae1e4400f85d713cd0e5e2ec83971246133c16a84a50f2929162e88455125628162d68624923702dc37d826303ea0b1c48d8211041a11cc07585d502f6035c00480aa8807100c1ff862493a700ec01e873d0ba2085a28dc51b0c4a05c44cfc5ad041d25862d68210926708d4386489984661e2237dc00d0076001401c80ab01a91a363fd868787b62762335c6410c5e223a00cc01901bf08d43a540198842104451d81190ede098404b866b00321c8c40785f5071e0c8422088f10392075c45889351132230402280df133d19ae2e885d7104a20642ee862f0aa70dec1e6814593a617ea06fc3c7079a036c05d8818803310840dc827b02321dbc04b82610e46203440787210bea0e3c1908689088228ec47881d70c82285403688250536046c2ee85bf0fee0ca40f886ef0df61bfc34c868f0dfa1a3411f82410c2a281406f85530a2615440a2881f032217540b9868704261b9c460866b003110861198784823328ec08c842104de07540e581db141225844998a0f846a08cc3a0493382760b1c239846d1266283c0364a3d81760ef2507c0b7024203f406b4a09926628744b0c2330f1924ce1198712887b1ff45044421823228ec210823504661d2c3c2813711e224cc44c899e8843046440a880f08421c8c51d841104f606e4095823504661d2c3c288f103ae190450a8961104a1fdc2ee843d12722772506c04f01b922662de85c311320fb440c493387b60f344088819009e02ec499499f8c821c8c40a880f1482248c506443d8e46205440785bf0c2a153c2a8881f0baa05cc24784cd098a25bc1f6899e823328ec1c785f5141e10f451e826f148a15ac0ea81cb03b608d411987130e8201b450e8a270232199416341198ba202dc10a82110b5a16cc0fb88c102f6015c04f80d501ae0404023811907f218ac26083c4948f0a4c10a4a45947a08cc0ee81d50f31290e0a98880947b17d41c7843d141e28ec391881b07b2190c51e823504661d2c3c28a41103e17540b981c903ae01b409380b70426230404f804501a929062e08a3f89b217624b0c26903ea2582506c81f103a17545064961832a168449a829912c128f611988f10f091db629e84a4860b118c18283ae849309243fc444586b60d5c23f43c3807600e446e43bd877a16941e14329882227743b6880b04c217742fd432186420ca42224a3b8ff227f4124c1d51435090e12485ad04851a8e2df86a29473054c3db4a3787b20f34436443d86420ca421e4a358b8617143f54a338bba185a518c21f046a1d1a178c2cd05e1285e50b82f106311fe610f87a08edb1fe4210876c945f03e42224a2d86f60e4a515c4dd0bb124d6108820f016e24d2514c171041d289e09a81410881289601380aa87670ecc05680d4944709ec2a78614944310041ff83ba911716fc4454a1f86860cf41874a1d85220a3c0364a1b843e08cc3c04a1988aa25da422c84509e613743cb4a17859a0b3c1874845908a1e224cdc8d708aa189a314c1410cb60fdc23f845512ee00e401f831688d30a4c32d8141058e1744312862308d611a422a81bb0c52)) (q (ReplayFast.packedGroup 6 0x235c313858303c61e0c314847f071e0eb41fd82270fba02dc37e46298ffa078c3c18629140125b632088070e3e1ff43168643100619143fb862f1016079c4bb85811335236e2688a888d931b244b646178c2e236c23249a193421852544c96f0aa22682543c1350142035a542c5a5074d296e33c86ae940b112452d49df821e044c50248d386f610544ef470391a617ea378c01f004e063a33fc7030d790e062fb86f108c502be1c0867f015d273626885c70aa22732340c4d10d012a0e056812301b528165028210842f07dc2ea8177042d2a061a182f093db0ef41e089ed0b66047c19048bd841e084c13d80ad117a186253bca77094127560f789d48a470dec1d7431f8a460c7a53fc383074129f605183a70046036253dc423074929e6171897a8ad3161c0dd856889af054c26b4a7780560bb2259c4b30ae529d62f384230c111c0e45283928d97112c23144b38d9612ca367c4b30da61b3c3508703075e163c52c4a7386f60e4c1d788a50d690d7629c860706ba16a42504a5b94b61882538c15b02c60cb2537c489099129b62d983a494d726bc527492d8a0624b21b3c3f5074d0d361b3834c833b06f40ce410983f604220fec1fd01ce091a0cec14b033926060f28980926f07d449b40c3821e030a534c3a500520bba342c47b090211543424a67883a113c23d4983943a083c1088179130529962eb80bb119d298e0fb81f9059929862dd82e1094e166c2d783a68adf184c465856e94bf157c3114a5d92da2336466857094b7153c2594a598b92112c3094a578bf223342b744c38b921acc46383af0986184a1bfc449146507ce0f9837f0b2929562ab85eb0c41294e2ea849102ee13121f1c3e31079257e149895e93b7122427b84a29183276c163485d891a12a2427c85d002a002c00987268e9b213c3a647538bce17943a9800b118129465078744949f16dc29c8604949b17942f3890290ab247442a4a4b8a82152c42c491d8a72151442cc859002a002c009801690ab220442a853f002a002c48e4a498fae14e43e94a458b86186a51dc7d70a821e7a51bc5e50bce241a39ac7350f49289e138879e94131e7c2a58537120d280611d874891831d4c2f285e7118121f632a866110f9237e46f882493cf0d3c1aa857293c30b4416985b4866f0e4c19b839493bb151c2db860c889b0d541a98612850b1784226828492cb259425445278f1a277218fc527063d2776005801500261b424cbc271132d276e148897693af15442e3861288270df42098392850b0a1430b444785be111a4e4c2df09ee12824d0c8cb0ae126762f285330c191d36005874c932f0b1c14889d09207205448148bb801622ea261c2f30a9e130a26bc48509ae12624c9c5450a66241a4c8c5e104fa253a483c7cb120d262e28b85628fcf1f9c00a800b00261bca47dc8fb0ae125d62f0894e838b130c26481c50ac925c630986b7075d253e2e4894e92df171c2a8861492c7187434e82f6928f121425b494584e2150430548e58016239248ec0130dbd246e3e5860b0c1214bc29f85e7120f0054009800b0dd5240e00a801300161bb239ac6090bce182c2a58537102a240c00a87349207182430585e50bce152c00548e58026005436148c1802a004c38748bb802a004c37048978892258a3a6c0150e99218e25384a3068a0bb241cc5cd0aba130a41bc5990b560e9241ac59b128902c604d80b3016203540b4804b00d920ce143826303aa072c4e880b7106307d410682110b421754122819702f503fe0cb80ff00290f5638783d50dc920be41788bb0e9d20be1e983e30ead20b61f083df0e9d20ae1de83bf0ba60be2414c5bb091616d2413c1fd03f60caa407c5bb112d03b62f980ed13391f86072829b04851f160fa829d0f5b17bc122478784c6072c0ed87868f5316ec25440b183fa0e1c05880eb01251e1e144806d01ca090a3b8c1fb0495132e2cc85ab074d131e26385a309951d3600986e68e6b004c376472f8c82248a0cac2690329005e39c80168e5b1ccc3d447278e761e1a387c70d0e991bce38e87708ddb1c8c37946eb8e321bb2373c72f10551b9639886ea8dc71cdc37346e18e1e1b9236fc7350dc11b5e39e86de8da31c4c36b46c38e2e1b42349c7290d850e6e2f386e286b300a41cd42db86b20b6a198c72d066115e63958692859f00fc1674301838e15e217fc35906010bf61ac82fc85f30d6417f42cb86a20b2a17bc35105ed0b2e16582f885ef0b2c17b43318e4e0cc200ac0150661002e00583308027004c1984017906a005a3d4c82f002d1e1e41b80168e9b1d3400b47718fc2005a379c80f002d1bb63e280168dd720b400b46e79066005a372c771002d1b8641880168dbf20e400b46d78f0e005a368c7a9002d1b0e41380168d2720a400b432b8656005a167c2cf002d0b46168801686470c8c00b42cd859a005a169c2d3002d000e34980028cff1b9c33f469d8dce1a72239c6ed08e51ae637686d680bf1bac02f45958de61652350c6c30d7119f637086de8cf31b84368466f8dc21a822cac6e50b29017e33c805e8c3b19f402f40038cde000a2bcc61d0a2e15e42b24305879e0c12314c36b0c51144600589a0832b07d40ca435d859a14420e0c35d03811bfe16988e48dfb0a9452246e987a22802132c28704c91b8e1c289e087370b341cd46ad8ca2) (q (ReplayFast.packedGroup 6 0x1eb413481050d3a10dc00a41ad8a6a23ea0cac197001e00243d6826903f6016402a801505120a7c249869d0be2045c0ca82ab037e071c0d6851e93bf045c0364999801e00243d682690bd210e430689738a9614dc00a48fb8a920052278c7930f121e4447d87968933097424c44eb89d61394278884289d72204275884692a7181c1a4860891f71e644f4879c904f108c21a87e68f5b09a407485f3104e254a146c28d0f5922f62a888fa909f134c2ec477187b21762352c4e90bb11a762f887708a8714b4251433383f612440ab8a06860b150c298884e849b17c428c824c85ef26bc0d9c5b90846181209cc065027102c600680b08217175c4b9405f8ba2277a019c4150c6617742fd86ef118e29641e486b306f6172422583af0dea183c1c886f90d820c144a781b30c36042c1aa803308ca118c038861d0d3a0bdc199805f0d4a15441644139807e04e2342c5c911790ede2e683b6888b111434243458c620d12116c00d0459234e1e488d281ff07ec07f4901934e2402288c9990a2125ce1f78972893318c424c46718c6219c236ec4f90db927ae12c89ea93bf0a944ef49658b6e2592103c5a7040d270626a89c08093141402448e18cb2238246dc5d111b525b62e7896c937f175c4df49c38912270a496c5b71259272624489c8888f14ec22349918c7e2642522c3cd14891dd62eb8774938b175c4e24a5b84762a7a525c539151d26762db899c923b14dc52548df8a66247243ec87d11bd251632f89449073123c41c48e58f5e239225fc03d097d0b6e01f82da85ff00fc17f42f9807e0be20a5c14b02f50e56242837b05ea0f2c16b84b714b60e52431c5970b46218a029c07700a52ace17083a6893714dc30342d985b2055424d46898f8e27a43e741398ac60be41b6847f08ee04e43444ab18b46165c2514aa5846a2a92555c1730baa29ba54bc4ff0baa05cc17d84c903c2073c54b4aa584762a7c4fa82390f862a943e383e10c7a15ac3088aab0fa62acc55849998a0a2662559c5050f961c640b985d5091213140f081cf143a1594116820f0a2e1b742cf84a2956329043ea4aaf92421f4a556c50509412aae2df863d12452aa6052809d0dd52a9e31e8a40954b13b42df83e1154318f42ec4a6f89f229ba54fc2350efd081e2d9820707892a5e2d88a5c85fb00fc17e4a5d943a0c840364051900201440c7429983ea05c414c820e948f083c2d983ba93eb08d411487be93d3136c2a8863d0719251e26a8946938b0e2c05f83c48237084c08d820e843b0874111c2230e9526f601482ec876f27d42ac82fd076e18824d3c03b007a084a46dc1710546083a36dc1f7134d012602482e50625164e2c981448d93171c2a8852509a219c42b8827b0db6083c457816712e119fe09284170cfd19c62ee852511b50d162928a5c85e30d1417844998a4a1b2424c45938b2619c2484c1f703f21bb2338c6710401185e208861691c30a542ad86228933149424284d1093119fe33f84648447088c3a346818b8e1a02116c1f9143a242210ec22d043a1f7a116c22d11c12426484806c92e3121426884b4843b1f0c10e874a921302f410848e184461efa45dc44f0bda1892405c1f702ee084a345c05301b519ee1178784803f035c00f80da897f12fc17c423184621e141168740846308ac118874a843319cc3c282190f0119ce115821b0fbd19c634586710ce61bd433d480383ee0b3a400c079031d1c0e20c870284b7098412d88228feb17744f4477583f21fd236ec48902c2056416784c88ae70b5c27185730dba229436289bc8d9f1dd445d420d921208321c6c2f50b920f3c22586cf0b1a16444b841bf837e070c0a6434b86962712043c38d010e103a2c1c0130016029a044c22f0fee2a7c2c180891006192c3fd47fd8196084a10ac1e1039e287403680b704291f7605988ec8e3f02ec2eb83e9119d160e54f822f0fee087c11a87dd0e921c7c2c184e10ff7078c403471f8b7a17042e185bf100a200440581730176291a2c1c22f0fee2a7c0448803043e1f7411a87490bb21ff438f83c707be0f641e887fb0ffe200402780bb0b0520261ef85d88b072a5c06d813d1439022654f822f0fee087c11a87dd0e92050447088090b062a840444aa387b61762550c3c707da0fdc40087fb0b862a6e27385d891c308bc3fb82350e92050410f87dd0ffa1c7c3308a9a81131ff438f81e1039e287403680b7152a241406b804503122384044820c9533173454c4a9f84661e0a4c1c5d513052a762ab89109537265c3d14a998ac20a543114a97809e0fd405d80d911da241405188e0952b02dc06d4a9381ba043c06c489f8b72227a548c2130b6623ca336c1510cd92a3e27a8a64951b025c545c2d711ed29962448a198b6e12821aec5b706b9282e14985d1058e277c34c4a0189ea282a4cdc2fb14c925b622886570c41259e2dd89668d6315642e68621023e188a314c2330f81160e31487ff0c5e202c32287f70c82201c32188030c5a1ff438f896d0ab61ac40f189770b061e0c22a847f04760fcc3a4496d92da189c3fe871f143125b614987dd043e1f02314c62f101619143fb8641100e190c401862d0ffa1c7c0f381e312ee235c3c1813108aa189c2c1847f0c5220041f68a008c53190c4018641100e19143fb862f101625b43fe871f12ee04c4316845503ce) (ReplayFast.packedGroup 6 0x16bc1cc84a8832b0e0c2364105832a0412054c195015120ce0ca8a969063065447e4815832a25ca0d6c195035908560ca82148b0706542c1422d832a08b23f0c19514b91f2e0ca89ec86bb06541ae47c5832a260a3d7c19513011eb60ca88c08f1b06544cb400b832a002a009c195002502c60ca80b08f0f06544e84015832a00523bdc19510651b3e0ca8a1c880b0654202469d832a285214fc195053d19c60ca88d68c6b065449a4119832a04622f8c1951201159e0ca89768a6306544584289832a0a22036c19500d904ae0ca812a89e3122429e896684bb162c2c484150435096e12d877b04ba1dba028c4f900a113ae1d0802907491396456849680a3122436e851100a10716244899d0389126615f821088db0f9c407434580e6041a199c2e505990c16333860a85e30b841d142ab8872108c21a86ce854302b40dfc1f5042506560ca8815037e07543d742998c821762146c641148109fe268834484870bd41d74231879a2482115c3d10bb10886225867e84370b5c292839112d217da10cc0b3042507b62eb89b6837f1e3411987ca832b08bc3e5417d82b2055c2a6415388661822084c9c10f55041608d829900d902a615580a881ff11b43cc40a9851a09a40cb81050f8a003c0ca87e102322afc00487ad151e13ac0be800f032e09a400487ad032a2a3c08287c50fc213ac07f811904622afc0a9827b021216a40fd8011029e06bc0f682f106920cfc032807900f6041c05488310176032c17f845f062211e455d84f082fb17d424c81bf046e05f20dfc305111e18d4410417d903a207c412882102fa1f0a0a9c269032a065c08287e109d61f14146800f00121eb45478abf0bea054c24c8237103a207c41286711041054e52181bf0456054a082c00f032e1e1c07f8269001e065c0ca8219080a2af40ab84eb035e0394082421984420a34134800f00121eb40cb8195151e042412185ef01ca13ac3c287810f3a09fc0dfc119153d05f629282a081ff09a400780090f5a065c00a80ff09261a742f880e5037e147c3c38119037205f415583330acd05f60cb8269001e00243d680150d3a03940ca81190f0e13ac24980ff051a2a3c0be8784837f09a40cb800f00121eb400a869d01ca13ac0df82190f0e1e1210cc1bf0432086c134800f00121eb40cb8195151e139455f881c82a71e1c40e81530f85086e10c81bf0a4209a400780090f5a03fc13d828d032e2afc155881f04360cce3e2822084370c145444219837e003c00487ad002a14c413481970d3a039427580ff10421e6414387f104361f5a0dfc00f00121eb400a853104d206540cb869d01ca13ac07f8493151e0a3411b817d85560ab42fa819702fa053c3bf84990f8a08620bec27b032e07ec0a681bf02fa1f1454f422b866608ac3e986710fb50cce43f81530fa907b60a681b703d90aae199800f032e22f415582331179247612e8032917b2afc1998abb0efd220e3eb887b843e1fc2339c78f00021dfa324c21f0fd1135e2e487ce844319cc11043058c9218c441242a189ca22f426b4105869204120d5c8af118e27344eb82f303550a360cb800f00121eb413481fb051a18b415083051332192c32689730c1610cc3c3881a860b18b4134888d123a182c219878710f62082150c28d032e003c3c38a070bd2254431d8822851b003c00487ad051a0a844b9830511190a861468269001e065c150888d02321f8436442a1832e003c0ca82690f0e06bc0ab85e9140e2ae2146c88303f6065c13485ef048a0a8427587c5051a2af2441cacd046e220c0ab8acd045e1dfa441cacd04d2003c00487ad032e065454781fb035e14844b98883112213842df82370f3613ac19980e51112090c125855104f6176c4d04acd957e09a40cb81fb104617a4122824b022e13ac560cabb0f092afe00781970f0d2ade3ec8ab584661e6a4ccc64d0c6e208c1468890929b089c3df42218f7e08843e146c98fb2087c3f94231832e08c400783330d9225343c38ac0929b08c419982330d91065600780090f5a09a402c819501fd0cce0b783328d93003c0cb877f05571e1c33d42319332065c00780090f5a09a4155810901fe090c2d485990bde2694072823109d61dfc3ca87970f3a1e6c269878702321e143cc825d068b15441a244eb801e075c4a6423185562b3455b8269055604242cc85a9001e00243d680ff134a2b341188abf0fa508c613482ab02122b342f78ab503f609a415581090b3216a400780090f5a03fc4d28999032e090c07284eb01420604566866b0b4218bc10e81190d9208c2566c19704d2090c072800f13a119ae11987d889d710dc2f785ab0b3220dc1d483c705ba1e1c08c84eb0cd6208c446888915971934520466b911619ac2ec49df93be2b261138ac784661efa4efc77f043e1e02155c2ab001e065c56349998b722662155c195001e075c20281b913be0aaa563c787158b2aec561c67b0efd2b0611b87c294871e6452187d695732ae43cc4abf8456207255ecabb0f0a08943c04abb846e27ea55cc7d70456208255bc7d50456207a544ca89156b209411587da846308c43eb4a898bba2a2224cc77f0f2a1e6c3cc879d0f2e12643c24a9f8f2a1e643ce86710f2d2a3e0ad81ad035d281e0fd819704d209141258117001e04624d2c15b0a92269247dc5dd129d0aae0cb800f0012)))) (q (q (ReplayFast.packedGroup 6 0xb6a371c005013e011454b45238896148a351c35112c515ce1a185728ccf182430685410ccd099605082648cf708bc11b877e8bdf11741e245c5845e1baa2c4c5d510150946128879e8ae7292c29c82ed0056270a26bc44b12ea1adc30d43bd82e6175427e84c90b62046c3d7425d8c7e21bc3bb844b04b90e5e3c880330f1d085e066821686c3026404f872684cb026404f86e684bb0dec5794217826617c20f5c425086e241a0ccc491159d04e602884d70fb501462de82350b821714028887111161d743f780bb03d621e422883ed077a00fc17c82170272196c0cc421788a202ec1f683bf0b560ef401f865312da255c0e38a130d3907ae02888710b8217143f782350eba02ec445858b0b1216f40cc8293126e084446b88050b3e16b42d981f903ee1b8c503886707b207ac4858839008a2b64316865501aa222404a841504ae05120f5c5c100a20796119879683331704028822f103d01462e282350b7a1a8c1198051033228d43a387810e3a11441f6826503ca07ac32d81410cd211fc19e81e106ad07961f684510ab2195c4bb839703ca189c2d581c3131a01b20f5c5c501ca066602886a30b7a06640b9886d08a207ac05d83ed152107ae2de86a300a20664436845110fe196c4cf419980a208cc35185c3046a16f43a08791017611441f683bd11e616cc2d58199052619ea028c5c500a208cc3c08a390b8a0144072c22f0fbd01460f582330d4608d443680510bde15cc05d829315c61e6c321879280a321b40f586a30b7e08d42c485bd042e05cc12e8293041a235c10780bb00a220cc2d885ad0eb21d843ad874f15f22604072875f0a4a0d8452b854f15b9097610b817310da07ac35185bd10fe02ec571877504260a942cf85b303ee14440858a07045e206c41186ed103a204440b800504ba26163d7882090ff08d4234c22f0e95085e43681eb04661a8c11a85890b7a1d043cd8793017608bc3c28293126e084410b820d11ae1e0c2d8859f0b5a16cc0fc876304ae26040858a070da21e643c4878f06c20f7c20a825d0bf61e5437a86f90c1e1b040108463097a11a2436c2330d46170c11a85bd0eae1e44578829311ae2b7a0f5c5c503d616f43518a3504661e0438e85e3045e1f7c32a8a9910720a5c418483983c22b84312426587de0bec02784ff0a2620e418b833b0fce115c4c241eb8d46178c11985c5046a07ac132857313320a4c4c080bb15c61e6432587928ae708cc2e185bd0ae602ec436817315c6084c3ba81f715f6193c32586ed1042001427e8a9e90db1e1432787928ae72064327886c84cb1d6456a864f0e9507ae35185e30466170c2de8aed15ea19541498981122225ec54c854f11ae09c456c8adf03d601e43c887930f3202ec1088217041a036c06a85b10b3e07e413286d1097a0f1c1f780950052009c3c78789094e0d843ca887f0ae52bd657686a30b7a2bc405d8af515ee05cc3ba821303ee08bc37680050d3a075c3d24afb8d461cb4002869d03ae1ed257cc4cf117a282a503c0bb07d21c7c53e82ce8a23167c2d881730a22281a57bc2330cf52bd65768af1017608cc571867a95e7025c33f4af18b862bbe117881895db08cc11a8741045e2bae3a581d50e852ba621a88fe8e93027c36145ef8eb2190c3b0426581760fa438f801f10050396149825704c21d2439f87430bde07d413289d301ca1e1a573c029094d26662e189990c9621b256ac7470eb22604325875e91df09c44774a5d84e21d0a4bdc29311ae297247fc00b002a2b523cec5bb12f51d8e56c817911fd1a8e2df82350ec61a8c39e85bd15ce08cc56f879c95cf16fc4d44ae582e62a7c537880304252b8e0b9820c92f70bac4bd4ae188b201b256fc17304292b7626683b90c552b6e17581630f5100862c5839107260b5404a8021094d2b6609e812d00d924de05d893695af17b422b8620925f16dc0af892e95ab004c38748fd826601b236fc00b0026005436f413981760fb422883bd05f20efc1c185ab027223f41b5813f08fd284e2988a1295a701fc2c34ad18a8e12a2567c17709912b364d3869d0c6924c60b68930905320a4173425d87ae09721e7c3cf07920f5c41f43cf90c20f3c41e4abf8086037255ec04d00d92ae609980dc8bf323342fc4a9f808a05cc10686f1152f101406a451189f21442547c405003d2a262f382e680a305cc3ba883309f2014436e81cf1002167c3f0499f82e60a4c4cf862492db178c3298620872f15641cb43e387ba0f8a1cbc4fd072d0b6e26682db0989131e27e8559098d0e5e1cb896c94bb19542f18444948714cc25448718b82170c4384a3983aa1e8250ec5eb1051285627c8489131e281c2da49b7886a26da505ca0b1102139c4234a0b89da13844214a0782e6200c53749ed82e201b2123c26d048d200e0fc880293a310a41f889429383002c00980150dc924ee219893a936f004c00580150e59268600581649333170c51a898110e50b9e17582e7132f0cc44c1c013002a0b324c0c6590ab224424bbc55912d925260fa894892e70b8c1d14969802a1a4a4a8c27513b924d627984ef108d240601d803f078123f634e86250c4611642ad806c888b282c488412b8256111246bc03b007a083246ac5370f7923064d788d4917b15642624139807e11444ab862102721a72458c435120521fe51c877c88db) (q (ReplayFast.packedGroup 6 0x2ec3e583bf04260bcc2248167045e12dc3e687690da60f6415748c9848e16e42cb863f158a033c420868f12c616dc45a484190da02644644247848e18fc42083d112c5210647485d70d2d09760278332848f23a42eb82ff158a033c123825d009e22d4199c2e10a0a0c5212ec5d71081091e19988e90bae0bfc56280cf0d1e09744b6804f0a0a0c5449882e50b8a02cc06d8123048e07f24b6c68f0fdd0cce47485a5019e23f419985d712e9258e117896c879f00e406c433391d2175c17f8ac5019e0f3c02788c1045e1c643e98505062a24c419943cf819e23a42d288fd0bae0f3a47ec0a113c523a631f896311d208bc3ea87cf09a608aa474cac511d2013c4b1863f0176245447e822f0faa1f34269877092eb18fc11787d50d1e213a4b6c84f0fa9258e56281bf019e23a447982ff116a255e027850512620c5c18a82e5121e298c05980db00fa17c2479c0cf11e523f605d838311da281a479c04f0176036c0df8405009e02ec06d8211041a16cc0b8835b077d23a606782f90f96210642087ee919302ec43687cb122a027c16741bf807600f4033806911ae06fc15448c18166026406c48b5845e1f4a1e7c3cf0fdd22c6245851e91430f24464436f86de0c5a3e5c0bb0f95222e21188b090db175c05d87cb00ee036443682f8861f0b84280830e9113225c0a2486d808e200a03bc5d70176036406b80770be1201612d87f48e0716ec55946e38b66200c4df40cf819e1f6c06789a88d7b07240eb806c8ccf193c515425d8fa6097443240838106228230cc9e9002d033e067825184a2206a157c6c1119104162ee8104833b280c1578032819f0674067881f158a18e41e38a41104207643d2428b809e176452084cf09a6208440e893103a21c8c15886ed01320a2a158c045013e0a2e10580d5024e01b20cec19d100a0fd40fe420b809604cc06a41fd845e1f320cec0cf0eba067431f8ac5078e0a2c1f782b1041600ec05b81fc85631a5c433822f0fb2097c019420b958a013c105800d01321862105cac5009e0f1c158820b0c3303540938133080a21e2105c04f0c7e082a257c12711f90ac6002800f0b890a2e1e386e2833b067405b803b158a18fc06783c7042f1d740feca41045e1ebc3eb419d842e20141f780cf078e067434b875d03fa0ac4123c69706f6112c3ae863f045e165c2d18769082e119435e88a50722176452082d5099e134c3e98a49094107f60fe812510cd07f631f837b089612bc30c419d842e2b14402804f048e09ec13e8703041a1684136828b03fa21e409980d5013e0672123c0cf0eba2b14402804f0c7e0f1c43680d50132082e04f88890b8a24c4117884f0fa5067613685a10b4e00f4105816d065a0914123819d01fa199a437ca410fad21b610b8ac5100a0fbc1e381230266049c43c886d0c7e05a4136806d001a001400786e508960dec25784650822199c3614217900a0fbc31f8ac5019e0f1c10b81f510de1a5c3ae844b06f6219c092822f082e11943e0827d095d21be0fb81f9158a013c437880b01a921be5628133024e21bc43c48898c7e257243cc8d713da0832437c1f510db06e4154421787de013c31f83c7042605b410b86970eba112c1bd886d01aa025433f886690db18fc108827b08960dec25781230c33119420b8866895f1aec35988c7075e186425785d890cf08bc3b44217842e035404c880b813e1712402c0cf078e1fbe3ae86e38dc622d23aec22f0fa91c0e11787c08dc718fc51541bd824a1c0a0a5c1f5048a083c0de814a8d2f08bc3e746678b2e1684333469580722af2291c53f120d135e2a3885c84a7071c16d4105824a097c38140cf8baa0f1c5628173019e1f0c412881b0c7204143b7825310320a8435485d9056a0fd440b8345882e025c51642a19032112c0b985d50d66231c309858f0bc20ec415087f684a705cc2ea83c701760fbc10988110a222a6c40e4105819e206c41286390f862b140b985d5078e0d1440c81050fee07c42f086130e021c1c35085d9099e0ad41fa881706f6148c2ca82f309061322082c0cf103620945628639068a20640b985d5078e07d40df89a70236041405987af1042094c27f88010dba248440e434582e602ec3ba8ae30b121b8c37642b590220bf42738a6f1039094e40d8639078e276440840cf819e094611787d0819f2b143278251045e1f6c3b4812504a6033c3e0827d068a1f3c4c887090d2e0ad2067c64f02e617541e381f5037e269c08d80bb019e1ebc3eb82b309fe249c3ae85d885671f3c17e8a6f155d094e0b985d504a61e7c3e081f5134e075c08242518c9e2b140b985d5078e08bc3ed8345056609441a287cf0c9e05cc2ea83c707f21f3402784ff0eee249c34a85d90eba1f0413e84d7056a02b409182130b1203540fc8797813e1baa3aec1730baa07d40df89a7023602cc3d786dd0f2e1f5a1a2c64f02e60f1c05d87750b121bac002895d153d094632781730baa0f1c3ae825105670fd43e382fd14de2a6c3e942518eba1f3c225824f0c9e05cc2ea83c707f21f3402784ff124e1ddc35d85d905661194208834504a2057c474879789c21f4a1a2c1f5037e085c4d3810501960d123bbc44b0d66231c5228991015a06fc3e0475d82e602ec3ba8ae30b121b8c37547598b7209d44604613889605cc2ea894f0c2609ec2a7820f0b62) (ReplayFast.packedGroup 6 0x1f2e2ea87ca868b0f241a2486f8ba22b32289c4ff0a2504160ad810490db175c49b47278b761c9a41cc5cf107121063218770906b18dc52048198b9628aa405c005151d20162ea8a148feb0e0c50347ef800a2a7a3e5c4f915c90ac600282b08c6718cc3fa46bd801e1af2351c5d515bd144e1f78512872b172c1ca40bd83f202f2157c275055d090e2e58242806f00dc351479787ea29e23bbc3e7133514462d3851088db167423644f189ea13c23aec63311f51c9e24689a4837f10ac0df428b8b6e0a2a35bc5cf15ad0d1e2e88948833317540cc4025868e009235ac489125d1a5e01d80c100d91a3e2eb89408d0b152429a89068c7f0dec47a86a905ea1acc4fc863e8a63151447244db8026002c4b443bd889a232c4f340e384720aca05ec0bd01c6024a159c63b05650c1e217860485670acc44a42db89b62a8a159c3070c220e3c28e867b045e1c641598173077a1f1c1fb84ff009e1a1405980b7038214c405d82da8a63013c3d783f70a611a16571840501b50ef60b9822f0e320ef434280bb0eea2b8c2c48a8f0dd51a16181822f05fa2aac2cd87d28797012c06e43bd860608bc38c830707da0bf455583bd14162a8a159c22f0cf6147418387d50566175c34b82ff079a1a143e383f7009e0f2c43742b3845e1c6433d851d060e1a143e383f7009e0acc05d80db025e04fc43c85f1151e1b8a159c04f060e0fdc11787190d2e0bfc1e6895707960aca342c22f09aa1f52298c1bb0aca14c403683270de20db450b42db82e613fc2ea82db14a616c4169820f0de206e4298463f915e12144a389d50321186e04c87968c270f34397453187ee14c406b80dd016e1a522cdc4e7154515ce2d1851e8797141c473424386f60f2c12144d587b628aa1cac4d507291476117874487270dec1e6839289cb17544e34309846e1d02183c611055a08e427242cb860e0c2426e82ca89cb033c199874489af152c4814333845e033c06f4305949e15cc52542af8876152c30642a181461bfa145c48b148509f62dc838514f509b65348a7e84bf09b43ef40e581ca097c136c21f0f85097e11280e4819f097c3e18225019d097e10f80cf819e039607287be848b026c13e41eb848a07ac125425b91ca26743db425388460b9a128c3df0f11085e17284a483ff1aa41c841eb822e03c20dfc423136d009601282ee833b1abc2c684e4826726a43ed412787be28aa067c0cf0fb6033c4d441058b6e135a07eca4110e5033e1288ac5019e03f408287230f86208c31c81270baa05cc157881907a20a8437786e9056a013c09988050edd049e41185dd0c721f0c56280cf103e049c3b7825b0fea106437786f9118e1b040ce82ff1032112c1e880330dd2275c2318a2b102e134c410835f10220c3c40e419d8bae02ec43687cb012a0be4027828b01b6205c09183d9028a225c2324127903e18e43e18723158a033c09382ff10320f441298a2b015a02dc408804f033a097c40b419d87a2112c1bd80330c361ad445281fe824f175c420410581fa2b1406781270baa06fc1578105033a1754050826d015a0c140b985d50c7e1a5c22585d9045e133c3ec85dd0c261c1c35083b1076a0de4179897d09920e9424781ea833b1a3c34b844b042e02b411787cd0fb2186c35b819c842f05cc2ea8ae30b12084c54781f90dce1bac48e8726824f03f40938217020b0c1434b844b045e18fc3b481050fb1085e07e8127042e0c161e8869684bf1ebc19982b2842f2b14182863f158a097c01d80b7042d097e56280cf04be036c007840512090c1602787ee8567224c2ec426d8142036406b820b008a17c42cf85b314c60e9a12fc8c110160362093cac5019e175c05d886d0f96210448a809505f2013c0de8127048f0f640fe41bd91da028c16741278c7e08bc3e687690fb2105412f85dd111206f207ecac5019e03f439187c30c72049c2ea8173055e206422583d10bb20ad402781330ede0acc40b828b0166091a099c5d50e4604cc4608247816e07043d78954824f1f0c31c8ac5019e207c09382ff1032112c1e88a2b1022013c136876f0566205c199824685670f4420b83450d52183c35986bf148a2a0c232428b809e245406c88ed04fb028c376426d8c720f443918253016e29044c242538c720f44515828b1021091e427881c8267230448a80d9013e1bb2093c0cf0bae1f2c17c85d711e503f612380fd026616e4093413381fa04cc12341c182e6175427c86dd124d04ce0678ac50baa06fc157863f024e1a5c22583d1045e1da409281330b6607e40fb81f50dd61f0427585e104fa185a099c1730baa084c08d820f016604cc022804b0dd601b42488252826717540b982130166046c1e887af0fae0acc27f89270dba2aba093c0cf158a17540df82af02e618fc34b844b045e1f343b487770d76228207ec0cf158a091c2ea81bf055e049c2ea81bf055e05cc2cd859f0b320b6c08d820f038e01b4154804b026609b43d780dd03821594182851d01fa092a093c1730baa049c050843911fa20d42d982db0236083c0e3806d00962ae2093c63f0d1e08bc3e787cd08960dec2ec86850fa6248427387d70f8e013c3d7812715291a160b985d50a22230c2a78684855f05cc2ea80bb0f961dd45718915151e0b3a123c2470b6e16e42ce85970b3e18fc06788c9116a25d43ae84d3090a))) (q (ReplayFast.packedGroup 6 0x1c94395802f001e0014006872d05121cc41bd844b129e1c2438087070cea110445285950d4208044b58241082623dc19b8147148a007428a808285131844033803f00760f1422e83ff0c12197c144873881f7003c006800511a9021e0078005001a021c39680fb0c9e1bb207dc00f000a003438e8277001e003400280870c721cb2043c71d010e16b44d34087801e0034002871d04ca18b407d8739010e23540078005001a1b5c48882930aae274c45d859f060e0cc2043c0870c5a099438e803d007618ec39188f30e1a050410986fb0b3e24ea07dc637001e001400686d70e3a193407d8722810f1c740078005001a021c396864f0c721c8c13bc6d701f70a4c46b408784ca16e43168061047a003c002800d085609dc376863b0c9a1b5c4d780870e7224943048a6b060e14bc177833106ea113c45d838512d203ec49f427784ca10ac2dc862d0e3a00f401d82130b5a1824138871684cb1c7439d890b0e46099401e803b041a0a4c317873c84cb018439d890b0e461c6444a871d007a00ec48c85b1041a09ec149873d04ae0144398803f007a00e4007800500760034499892701aa036c132873311ba0fcc39486e71546133c26e84c90e6d09960078005001a00cc13b82650dc1249e0078005001a050409a872d04ee1b8248fc03900760f1c1e880db02821cca48cc9a70e39225639d800f000a003444a88d58b8a1bb244ac00f001a001446a86e700c21c6412b80510e3a00fc01e803b11e61c34109820d0b661b8c13d8293078a0fb439e84490e5a18bc5198939112923ce11a871891ab1c6438e803f001e1c7c21ec23511e5018638e806700c201a421e800f000a003446a82870dda242e0078005001a171246cc0e30dcd235646b871c8513003c002800d07d20fbc37386870e51099e13382c703c20a2245fc04f017621744858ad8915717442f182930caa189244fc1630951126e138849a912b105448f481f80a2256a3eac15f15a1033656c80cd121509761fa825c8f7309c44ee41e58f721f540f287d5045e075440f487d80a2176242ec3ef14211d7616381db05111d6632a89108d1710e429c865f04e6182a334c5b9117d153632889248a2f14044b344eb858e0a4441840f18b760e8442e828b070a03c226bc52d0a76002a0d6c1ad10b912ee32f86068787013c27f818e873712244da41bd809e0fa42eb80bb0e3e24540de80d8842f141410b40f7881203da05ac38b016a0f0216ec01f0d1509de3ae82610e0222ac31940c98b2e2792061c0c9010a030a126c5b311f904ae17182dd130503be2f58a5e818b0a84282825d131e05641674087935e021c07783f1085616e41d285a507460b742d989190ca6227c28b862304fa0e6c304812b112a27d412687c3018a1d12126c21f0fbe0314518412b914e269c151812a826701442e187ce81df26bc23080ef113e272c43e40ef87e216e4043842b074a16cc1d189af05ba235448c4087885626bc2dc808701de04cc33089b30c1104ce4d7808701de04ca078c545132103be21585b907e2194c44f8609073603bc05088b3078609dc07889911252250c1b2897914fe04fc0688311063200fc17f84bb053e188a078c65309ae04bc09f80f10499135e240847b06da2364126c24d0e2e0a7a126c5170c46169c12643c388560fc42dc8653113e05044e889910a2e03161f88141085619a4329847b08aa16e44598911018a12041b683c301b619c418589790c4503be21585b907e203bc27584d7132113ae21585b90ca618241f882c11285135e329889f0736145c48889f50e8503be1f88653113e0e6c077826a8737194c21585b9124e14dc4c8426b89ae1e92077c2390e85021e230808710fa194c4e5408788560fc41c2880f0b7213ac1978325131a26bc44f86090a9a09ac3ac82710266113c533839b010e029c09780ee931b10ac1f889af0b72197444f83070a5e26344c8c331002a002c00982cd05a20e824c6c3f1135e10ac32e836b113e150423b844f0f7924662dc827d074a169447e44d78a6e135a353c9190bed1a6e34d86a6876b112c1da492f8ba224ba18ac9f3062926162db83c707b622843aa461588462ba2141c5d9047f01443a240df8f86009c4fd8785130a037a0d8c283047e06c430a49858136261437648bd8b9a22f24c2c1570f4925f60af87a492f316942cb842b074125de45788c70d0227344b789d702ce0bcc13d8449148d25d62e884fd12f10f3e01d83ce92e71704427496d92da1e1411d874a92db08e418449698bda103a1b7c50106dd258e09f8ad9019d255631b83dd124525262d6862a91970b7c47e427983f209e2336c2e71195131e0b984c682ab055433647af8f5e07640068005001e1b0a4a3c38908ae0efa203c40708bd0c1e29f83069283237c42a852f110124de08882a6925f0a741074927885e152c492491d9252151453248fd8662004c44448d98812236247dca77094523d627389ce91e70034002870e856707f42df82b291d30f4c51548e789d60e8416e8996914316ac2f285e71141232e29d84a08be717cc2da45438916150a150c2e10a0a245c1508a609193028c4b948c185d6028c1d14199891213d44e184a1033200ae01582cc91430b9c1d0489781462afa40ac8150c192226005801513c1038e2df80e28d6b13e435a481987a62062402c5bb1009) (q (ReplayFast.packedGroup 6 0x192c4ec4035806a217c259848510a6120c1198235043e08bc3c587510fca204c0f185d10526215c36d805d0a360784437859f03f215e40b0873110761bf437f84550d390176119878b045e204c11a8751006a217c10f87e503c6215c26c865b0caa1bfc42d86e910a21b74383883b109a0f5c1464035896616340288233045e1e2c409803510b601740f1885680bb18bc26c83bc806b08bc409821f04661e2c2598485090e163418e831b00ba0d4c1aa8351069e01442fa81e310ae136431b856f089a1c1433c84b9006a1a0c35c852a896712cc1178812896712cc119878a896708d425987508dfb192c1ef8a408967014439d88570966087c3f244b389b20d541a8834f0d3a12cc05b862d0c6e192c42f86fd0dfd1cee119878b045e078c409433380a20cca0f5c26303d515a617083f50ad100460088009014d1ce62cb8a8487670dec1d9473783ae072403647338c5e176210cc1f904311cc628289a2879704f41e542a185c216ec02782a104ba05640b0803f0c6a0e0c396c09b074d1cae470806c8aab00ec03085548e530aec03486228e4b01842da42dd816e0b7212bc25711391c8e0968566816b0bec05a471d80d2188237fc6ff0fa106fe2dc81bf11cd1c662ea858e818b0fd406247178cbe27ba389c2710a8e259454487b88e1b0afc12081f70b691c1e0de803d0e3d1c0603482af0e011bfe37f822f10351c06311862115a6047c14f81b90ba60a9a37fc2330f2607543da46fb857a1a74373c0b704190f0e0b983c28d9f02dc036434182ee0d04511820e8c67098431941eb8d9e04b432340a98022065c05481ea8dc30fd401c44eb886a108c42c4005800a13aa133c00504cd1b7600288be819b001406646cf800a1d7235ac00512c504ae002812a895f0014257402b800a00aa062c00501891ac60028888854300141504199800a0662353c00512ad1a8e0028ad889eb001427a4445800a1112350c0051071130e00284c2898300142604491800a124234ec005106108560028214876f00141db4699800a1f82348c00514c51a1e0028a70873b00141ce4671800a1eb2334c0050f19191e0028786859b001416642d3800a0b4a31ac005121d0b4600282d0864700141914617800a20aa2f7c0050ef5175600286ce880b001420245d3800a1a7214fc005053d173600286708b1f001431a4119800a04622c4c0050d31159e002856686b700141ad4569800a1bfa036c00500d9158e10f87d68ac308d43af432d8dc602ec00f432b87ce0eea067c00504721c3c156832306560cb430885bf019e23642dc846107e606fc4c8455d8bae26fc05d83ed0bdd138e2ad82950c4d00be20a864709c60b5c292802f0b1e1644353439b8c821a1a0f2c39b03c90f0e1e181e48ab325d40f24555917a0792256c4ad1315131e26381e48a2b24740f24513930e07920ccc19903c9139627281e48a232aac0f2450b8d6a0792182c30503c90ad615a81e4829712b40a541c183820792284c77703c913fe2c481e489fb12b443844fb9186079227cc51103c913de57181e489eb1d8c0f244f1900a0792266c98103c9132628981e4898b1fbc0f244c38d460792260c7cb03c907160e281e4897b13c40f2449190660792085c10b03c9123e36e81e4876f0edc0f24489895a15a2220ca6503c910f652581e488271ac40f243d5940207921e7c4c303c90e763e281e4870327240f2435793b607921a0ca5303c90cde256884486631a440f2417982f20792183c4c103c905be0b781e482ef05dc0f242fb85f60792180c4bd03c90bfe2b081e485f315740f242ef8aaa079215fc49103c905ce0b981e4857717340f242b98ba60792157c4fd03c90a2627c81e484ef13fc0f24265895a1422120c5d503c908f627b81e4843713ec0f2417b895a05ea0cec4ad0ac505fe256817e82a713340f24147898a079207dc4c903c9021e2568886810712b444940698ab20792033c48f03c9018624481e4807f12b417f403d895a0be201dc4f503c900e6256850a805f0b5c1eb8647082a086c0ce8390803b10641c04005800a087c38c400f86820d5a006c6590c49001638e806900c208f400285d100ce003415488d6801b1c64499871d000a17540f285d10e7a175c398891f106a1ce411981e30e25001638e800f000a003407d827700c203ec38c8051010e099438e803f007a003c002803b001a007412782550d861b8401786e7042616c42cf85ad0072198432f872d0e720f6441a873712ba132201cc2af0c12126c2138330805f10e44a28739005e00fc01e803b042608342d885ad127a020c334402f807e003c002803b001a0f1c4678a8707a9007603085e101f6021c132871d003a1c6401e800f0076084c10685b10b5a00bc32f82bb057e1ce421e85b9007e00f401c803b01aa036c1ce83c70c1a020e41a8301099a1cda017c03b007a083410985ad0e3216e4028803f007208d4386871f0e62247c01780d501b60e7415b8608805f09ec0078005001a048c0a082b90e5a18242258616803b1c7401e800f000a00ec00686e7042616cc00e83c712020f34398401d8e32003c21e871d007600f404380fb00c2083410985b30b5a167c132827b001e003400286e70e3200bc37086fb0156025c0a082b9003a0f3a017c039007609cc09a80d501b6025400e866102a500762f081f100a2) (ReplayFast.packedGroup 6 0x68408d8a1a802f005c560867b002f00444d78017014f038c0fe40178b5224b400889af0bce17942db89030a8a26e40f28817002e2042052c3db1069005e1ed8835104100464d785e70bca16a42db82e70022029425485450026005400580cf1206005c4c940a5802202943bf80171585029605284350b6e17942f382e7014e16ac1d480110196005c06f83230136059611d874481bf17942f382e70022032c00b81050f3d032e2db80a5086a17942f382e70b560ea411b80de814b16dc2f285e705ce029c00889af0026005405240a78bce17942d58027001610d41d440a5819e1bb400b8906813b240c00980150016033a008c5b70bca179c17385a90faa004404e85050f5502762f285e705ce16a41418a18802317942f382e7135e178c2d085ab0b5216dc04e8a19094e263c2a285ff0a7217f40be801307520b3c4c980cf038a037c0528010813b17942f382e7135e16ac2d485b70512140c04e84a90a8a17f4009801500160ea405280cf0dda264c008c0a701f2004204ec503051217942f389af02c205640c3809d018e029421a8a370026032c067888a813b26bc2f2809d07ae13ac5528614813b17942f382e70b4216ac2d685b7075202743758745010a084c4fa409d90fe133c11a8017051217942f382e70b5202743d4816102b2061c065c0170a060a2400880f90bca179c17389af0b4216ac2d685b701960ea405280a7010a087c1098746819717941eb84eb07be20d2052c5e50bce0b9c4d785ab0b6e22841d483f107d2026c30c86e4813b26bc2f385e50b6e12542a288550bfa1d4c2a888a10c6e0fc41f4838d1381005e0088a5b02c900462f285e705ce16a42db82ab002212a438985308023004413985b70bca179c17382ab013a198426788a1078e127c305862d10f900462f285e705ce027433084cf002e16dc15588a1078e26bc0288aa1002102762db85e50bce0b9c2d487d50ece16dc2f285e705ce16ac15583a90b521f5404e85310951027604e80a502b21b0a00bc5b70bca179c17385ab05560ea42d4849510aa1ea42508027002e140c0ac877910b2027419140178bca179c24a885505ce16a42db85ab05560ea43d480270196031c00b868b0be9005e3bc809d002e04143dd40cb8bca179c17385a90b6e125442a84a10b560aac1d4838f019600ec3af80a10ef105962f285e705ce19841c780cb0076096c07c801102ca08cc3cc41658bca179c1738661099e26bc028863d101100462db83d700220fc445040118bca179c17385ab0b5216dc1eb83510752160c00885450f52182c013827102c917d62f285e705ce0e3c2d585a90b6e14e43d4865707522514013801102c9096e2f285e705ce16ac2db825b074e0ea421a8013002a002c349850507ea283a12dc5a90bca179c173825b01f218043d4838f004e17d4053865d018e0564065823d113117d604d85f5046a1d3a32ec5a90bca179c173825b01f218043d48027071e029c34980c7047a141406546018bca179c17385ab0b6e15142fe8013002a002c45083a90d260fd4053425b8bca179c24a82ab0c0215142ff854704b518062db85e50bce0b9c2d582ab075216a43d480270bea1dcc04e8693020a1eaa2fac23d0a0a0e3c52d80ca8507179c2f285450293151c47240cb8bca179c17386610b52197418e85390f52198c06582830bea087c41340cb8bca179c17385a10b5616b42db82710c0222841d480cb004e05940a482131435198e2f285e705ce198c330465d8bca179c17386610cba198e30a8a5d050519762f285e705ce198401c85ab0cba0fd4300880e8cc3179c2f285a90b6e286425385450a8e00544d0465d8bca179c14184350cb708cc29342838bce17942db82830a8a14e43a687530dc22282141c4cf0b6e182c316865f0072194c45083c707ea0a0a32bc657046a1d4a32bc4350ca708cc3c745f58e4619c22bec57d0be9103616382910c8d102e205840d0b69194604185d88c7f0db40a1847e8beb114431345c987be2a6a2bcc14101ad09b61c1826c8adf08f4030896686570bec195407d88f601f423b452b885e182a01ac0350f91146e1fb814108e9138e2e5863e8973171c51541b18bc206c2259c3250cd90a861fa82a0876b17241da40b587de02d20dfc34f037d121e32c84e28907019435a448187ea232218ec65f06391186230866487f311841fc444388c2110a21fc461087d0dce230837286ef11841bb445d88c2117222dc46108b511fe23f86fe88f311e437f447d88fa1bfa23dc47b0dfd11de23b86fe88eb120437f413f827e1bfa0a1c1430dfd04be09786fe826304c437f441f883e1bfa20ec41d0dfd11c623a86fe8283050437f43e587ca1bfa1f6c3ed0dfd0fae1f586fe87ef0fdc37f446f88e21bfa1b8c3710dfd0db61b686fe86d70dac37f446b88de1bfa22ac46b0dfd114e22986fe88a3115437f444f889e1bfa226c4510dfd0da61b486fe885310a437f442f885e1bfa1b2c3650dfd10ce32b86fe885b10b437f4137826e1bfa215c4330dfd0fce33186fe87e30fcc37f43d788561bfa1dec65d0dfd0d5632986fe86a7196c37f413b82761bfa1a8c6610dfd0d3e1f886fe86670bbc4c4431d8ca21974199431b8b6e15141c041bf8b5617942f381be81f70ae417d80fa806b08cc3c58035046a087c11787510fca130c409405d87be))))) (q (q (q (ReplayFast.packedGroup 6 0x21c351816d0c5a00d426e80ed01b6007c02585290dca026c06640ed898613742e080830df605c4043816d0c5a02cc05d86e5014603365518860810f1a8c1e586cf01ad020e04183f107ee0fcc06683c70c5a00d434e81e10df60af405b858f0316062406a85a30b2e021c067cae710c5021e26185c10ca1020e06680350986020c34e81e10df602dc437852902da062406a83f9014600f438f82008107078c26186dd07ea013c16180cd078e18b401a869d03c21bec15e80b7019e21bc2c7818b01aa168c2cb80fd08c2025426185c10c5a0ab40c081ef09b2020c043888f097621a425184a706f603b416a85ff11ee06462f081f10d5212c40c8420181361b9434982e90dad07ce41a886883df18b448641098bbe234a01ac65703ee07e42d685a70b3e16c4261869d042a04b414880b703162a5406a8035039e129c2e08108839f00a4348410983aa1d2408480a30d8504260ea80ab00521e7c0e7869d03aa0ab447887b709a20f1c08486a10c4a00fc228864b062a0fe2084c81f06a500d634e812d0cae02dc06a80950b4e08540c581d50b3e16c4261865d0146027c01484a70f7a171c0ea879f0b4e08540b381d5055a23c43db84c30aa207d40f78971090a1b5436686750d8a1c543d387a30ece1ec42f0825503e61654100837b06fa05543d980350dba042232ec1d503ee07e436146578b4e062410a46498c6e2212272c64b0c72223a0d0c5110382068426084f909ca0bf402581c70d2d097609f812f00d906f602781bd04ba18f601f81c08c3b0e1c168429f8b2e188431285d3053e071c49b458d827e0db423f44a3899e16dc00888df0b1a128c2528ab109ba16c424588cb108d0b8e1c382e305a105be15f816f01f51866192836908fa047c22f461587e20f5c459460187ee283225dc7d7149212ea2c8c1610e6101c603884648b1b018425144b1918e1acc2258591075e16342588a588bff1e0c3fd87f68bfb0f4455345f58f9a1d143bf87c704ba1f4a2aec55d0f8517a602783f501b917261e8863913b116860e786a28b07087c11287c3044e15ce3bf855d83aa1e7a231c1e30fad01c603884628a8b0d4400281310d3914c632185c88a57141448b45298bae17545148698836f13744ff417f836e05fa27dc3d9148112fe283836b063112e642e80bb090617c2255c48300d9127e0598099041602f403644078b720f5c302438d84661f320e0c4c1016607021c0ca5508a204621a5c4a10676161a18fc4dd063d0cf61e889fe866b107c217874c865704c4229847e81df06e40da857301dd0c8e23d833d08fd0c7e226864f10110c5e217860485d30f4c31c84b885bf175c4bb42dd87a221820a1c131028601b2155c011149d0a3e1b58316834309040d04283883e10bc04e428180c60b7212dc0bb0282036c196804d0baa07b211bc40908b907961c2841d101d071619a8528835f0aec38e403985720e0c19540178956181a008c0390022005c0d7897d0f0906be01c8aba82fb038c3e64011935e005c008817d030219ea0bec0e30f1e057c3d84035806a0c7a052c0350c3900e62f385e5014a071411b828302fa00e44d781af0b8e029400887cd0c72137c3b841af82fa02940088283135e16dc0f28039070206bc11bc2330149079605285e70bca07161198906835f1f343e385bf0c72061e2798aa282fb029413882330f3d037e13d8281041e1efa05fc36908e90296052817d017e09c43be40bf814a05f414185a90b6e02fc16f8aac817f078c138879f04e200444d780bf1152037c27687ba81bf16fc43d86371546192205fc01702c2056419180bf046a037c3af40bf935e16fc139824f002e053c00885e30bce17942f485db0b4216ac2d68637017e07c434687fe817f061c13d85d505220a3c0798565017e06860b984fa817f18dc41a896f078e1c2433a8201012a024c1e580bf105d061e31b85bf09ca09e410884d9016620bc2ec40a580220a0c00b89af0bce17942d485b70e9a004c00a800b0a4e00ac2508aad0512140c34980a510b105f60c3801702be00443d88283007226bc31c85bf07b205f44ae8283007226bc31c85bf0b5228641a182df0c161f1c32f89d90fad05f6141803907b226bc31c85bf0b5208d42ec821f099e28641a182df0c1605f418e84ed09ba1d7c26187f0830f0a0c01c8011135e16a42db877f0f1e014431c83d9030e182c1a1895d0941061e4d78283007200443c783d90c7201442db831d0f3229042ec8381029313b43c440cb8baa084201cc3510a55005e2f385e50b5216dc00b80391326241c2548343019618b4513860a8197004401c87cd0bce179448385b70b52264c25482df0f8e128c26789af0b7e2a8a01cc5e70bca16a42db80390026005400582cd029212a201cc0cb0342005c2db85a90a8a12a419d8343046608d410f82df02fa061c17484a3002226bc01c8a0f125a079441a875e8343087c06587a08073133c2df85e30bce17942f485a10b5616b406f878f03420194031813d033e00e410984bf0aba101c551862d0c7211f201cc1a100c616b42d480b3059a00e40a641a18b4216b42ea820f042202dc059806d02ea0b320c3c01107b626143c780df0fd105f63f1874f0f12037e0f080cf8b4216b438c403982ee159c01c40cb8b5216dc2a2834b002e17942f485a10b5a09c40d781d50c8e) (ReplayFast.packedGroup 6 0x164403787d28127000c1d68092821b000c01884f70b96241409186eb03f2026c47182110ba2193c0aa8879021a17a440c87c682ab012c24180d48247000c01884f70b96011405180d9078e0fd433387c6817b0bac0b0802c81631da40c882b1155201b437583870179024e06b80d5009e0fe2018c031012602c40b980030f9a0f241528111959603b63d787d6816300c40b680930ba6012c0b9800301da1bac05180d907ea02c2076c0310126174c025800302e61f74058c7c70c9e2062049c003006205cc2e5820502e200140da80b1000600c40b985cb02da05c43758093008a028c14d84ab01a900c600183ad018e060401880ed00d60a8c0da87db071e18ec1e881110dd613fc01f88190bea1ebc49087d68223000c10c82411032062402787dc81db00c400280ed0dd607e410c85bd0ba206d4058c09b11c6045c03682a9090602c2076c003122a13fc2de85d1036a1f6c049829b00da012c24180db07ea0ba43e340938006193c00282a9022220640c4804f11a100c60aa8045036a028c20280d48007031c0b480bb0bae2454001807701260fbc1f480ed007a05cc3ba82b3059e131426781230fb605a405d85d701260fbc076803d02e624543ba82cf098a000c018807707d2133c09181558ba605460eb879e8247014403240ed82d2024c1f4800303fa05a404983ef000608bc3e38003045e05a407180bb0bae03b41e280310fb6187c091817302a616c434741238b820c7a076c169012616cc347817307de0f1c03b80030b82193c0c285d8812700c4202803102d202ec06d801f009e012c371868f02e205cc049806c80ef00c40b485d701760fb403b86e30d1e05c40b980810be201b40768093823e00f451e4081809604fc06d407782d20fb401880bb101500c60b485d7017607b42d9803107da1b8c1df801f08a604fc43c403182d202ec27b8707000600c42e0806f89a6019632782470bb100c6018816903da167c2d8800307de1b8c2c888b48063000c3278169017613dc2e08189030a2022001c1690bae02ec48a80050f86000c3768065078e0fb40188051000a07ba018c00502d201941f685d70176245400186ed0062204437e88f080cb00140b485d70176245400186ed0062202c05d81ed09ee16cc01e89be806301940148027008a02ec002885d07de00c440e8505042e101403d831910f2161419f8377025d00c6022885d0246019401484c907de00143e180a3102e027c3b780510bae02ec242880b03da08342d9816702e226fc1df82f30892044c26984b700da1ebc369813f10421b0420b83d90c961192001c1690bae09e4001804f080a2172001c00502d21f0c032809b102e02643b7877502e605c40b385d704f20e2c0408051101a1c8405d80c70302204401e89bf078a0f1c1f6811f00da061403788411046000c002881d002216dc3e180510dfa202441089590c5a18e40ec8607114e2092001c05105ae26ec24286a90d5e22bc33788ad096a244c24b82d90dfa143c0a88155000611cc36c869f0cee071401882ca80cb175c05d8915000a019437681f90eea09e403b817102e60fbc01e809280cb02ec0f0806500d606e443c41e1800a02ec02280d907da0f1c3e1805103c207be26284cf055e256c41041e1817607842d9804501b20fbc06a85d7007a0d6c1e241e18176011406a840503d9024e03b83ed01760e2c24f8093138a045c2048237068e03ca0dac17d0fb506463b4861b0415012603f804882d31f3c0028aee81d707e40b480eb00da024c14d85a5042103ae075816900d9062600288b6830b136426e884703b21eaa08dc17100d9033e0fb816d02b20ff40da87af03b202dc08d820d0b2e0a6c2a1819e800b001406740fd8bba164a002c1850009033e34e80cd85221b9a043c45f08f100d61e8864b124100ce0f085d4800b078c0f785a101fa036c1e384c3006600d400286dd106a211a002c0330986078c00285a103de03f406d83c7106a21ca01ac033098617040f1800503de168407e80d5040205b426e803510e618dc06680838136028c3724035898600cc0f185a103de03f406d83c70e0e0fb40f9863909ba17045514033898617040f180050b4207bc07e80db0106021c43b888f0e0e0fb426c886b1082062444840058b4207bc07e80d501b60f1c1008083000a021c01a84c3006603b41f882b7019d062e3eb85030fa5062633487bc819f172c04a81670422078c0ea818b019e06240c8884310ca192416d419183121ec426885cb072a212c0c6c6370bb106264238869072a2202067c5970b46033a07ec189040103b602783f701b500ce26185cb03de08040b680830b420014127808701da063402780db01aa0f1c1fa81e3111e1394434837b0066223407e82670ef21f5c4038191068907be100817103dd080604185a1000a1a7415b86e683df02dc0f0806c831b03b40c684c305d2078c423418d810e26aa07ec27306c103b604185a1000a021c261869d056e02dc1068189152a0f1c26c856b09ca172c2ec4087806a07844374083810602dc34e408381da130c2e080830df605c404386a302da18b401a80db003e013c025818d0baa163c07e8693013620f443183cd109e210a07ec0ed0986170431688e881db03b404186fb02e21a8c01a80fd152a1a7207ec04f009614a441f40ed8986170404186fb02e2)) (q (ReplayFast.packedGroup 6 0x8143af40eb883e099a006c23f0ba2059c26e8303007a0034181826d0bb22a8c1e3882f11721d52006c745001a1d8423480c18ba20a4c07580c111fe100c0ef40c18182077e4a280648183178c0608603088903060c48952801b0c0c0b3803d0ba21914321874b052603ac076800d090e16ac2f6814311fe0da4079847f08520fec1e280c10acd059e11f806904c61d840b385a90b3217ac2f6855911fe08243ad81df06121d2c136864301d9077e31381df0ba5082601d853b0695059e2e882630ec20c0c11f84cd0e5206bc3a5864502ce09b43ad855500760f54030853b0a5a08241db82fd128e23fa136c4e711ea2024226875682cf059c4b6426380d20c0c2f187590e96098c17e84c712d9099e21788fe84c701a435b82670a5e098a133c5e302ce0c22131c53f11fd077e0ef806484a714bc29f809c848f21fc3a242438a96019211bc27500c908864ee80648437142c032409387060e1c30e82fd091e024a10bc53d00c9082e105821580621f0a105c5990b2e18940f385cc806308e40188744840b1504032420182320192018c2250cf600c43df41f38b7210d42a641d983b201920f7c4bd00c9071621e85b70556094c0e241e586d6146a0adc15b00c906ae38182f10b660e1c1c283490d61057e00a800b00260b3a08dc15f00c9032605d85970b3e08444af84b9009a1752061c49507ca0e0c46381ab13ae165c2eb80c90892046c13686170676030c23c41e18472157411d877e83bb0fcc1b5832b0acd075613d8a02839f1db403241c580220c120e1c89f00c906f63348064837710542fb41a78b960bd435988af140a090a0cfc1dd00c906462978522831f10d438b418584c60192069c1b90c4503461e4839080f316840c240638a0216dc00883bd07ee03441b586050b0e107c21781bb120609742a18557066611fc0d3806303d201b40698453007d018e031807908be0dbc1dc80da831708d410f873f000a1daa0c4c27100c9061616382970d3905f64bd87db000a26c20b8c1d500c905be20385e50bce02744d7416980061c7c3c8416788260aec34e870082c30044215895082b31a1c03241558a8e019203fc07f06e5014e06b805301b105463f180050f1104ae2dc85ab0bca179c09583a8827328c44fa8744825f1fa4092c21f0f99048e2c187be823f0fdc0a080dc82370e0c1f283a482270d3c0f241118b3e29b2087c63711e901963cf80650ff102060088080821b1a5442e40e3821e01b2032c79f00ca038a07dc24102e613e410740f38cb2121c0a1847c81db11442b340eb8cb217ac54e40e38f4a08bc3cf40cf85c60e8a05ec177057e086c07d40b184ee05ba049c48d0a550196119823500ca1df2040c5b70e4901be1bd83c908960f3a032c0050e85017e05d83e90e3e175c1c1803d14fa0efc40181ed0d1e12e40e1811f0d29016e1f885788093113c20f847c8063054402480c700b60acc3ed85d1006221bc2e985ad0c46189422881bb00d9012602480c700b60acc3ed87cd0fa600c4001862d086608c43eb405b80b6028c04d86eb00be02dc032405f80be016c051809b0dd600c41f880db025e019202fc05b0146026c37581f700921f4c00183ad009e012c3e3886f02721f6c31d88f480b700c41f8805f0096016c03680b7025e035a02fc03107e22a4c06e813f00da016e0e4879e809300c4040804502c201243e683f101461e7446080dd017a0e142368429085a04fc005853500b5012602f80b10c9a012202fc081008a00c402f83f10146036202fc0b100de1934282800300be1f32037c093010201140b0818f02e202c42b581c10062018c09780d5014600a43e684a501c612b43ed845100dd02c60408161008a125401887d703161ebc05b812f003e03541f88029036a129421982a50af9020604080b701da02c400183ad01c61f340de82fd0f8e033c28840818162125400183ad018e0604260803f0102038c2fa80cf87a62b2a040c0b10102125401887d70316033c37581f902fa0fc42dd809b070e238c06b83a501d604dc097841d01e5034e02783f7051d03461de835c810300c404083f102f902c601887db016205b40b986eb03f202cc495886f01020f1c08840b180621f6c2e8849504321bac0fb891502b2123405888db10de24bc1fe85050316012c09f81d7033e1464326832700921f341f88a1d0f520d6406e40b183ee0564400886e806300c405b80938e6e1e7a037c5d10ba6252443740658d7a1e7a024c0b70166000c1d6805f009e14140e08931007e1bac0b080490236063a02fc5c3075a0bf43e384d50a2100c60188905041a05c402f8769016212bc30d809280bf043402f806500f6024a032c09500be012c08687cd082e000c1e4837b024a00c427b85cb075a00fc32783930cfe183c22586bf0fb6119c03285d106be133c0c28211039e0c4a02fc003021a1f341e4837b0246025402f85d10fb6193c110405f80be0434001803109ee172c48282110b62167c0fc86eb003e01bc1d683f880bf048c04a803110f204343e68417024a03e400183ad09ee00fc106817102ce034c08980d1036a1744437805f0b62167c2d681f9039e18b43158a2502aa1f1c1ca87d3094e12a428184ac82ab1f341e4831106be1aac1c941238062043400184f70b9624141d681b510de16c42cf81f90dd6011406c83f900df) (q (ReplayFast.packedGroup 6 0xb940e1400b802a0b2c0054015840a0ef4005832500f9002e0cf800b043a01cc0e6825c801701cc03d840500160a240cf825300c60f5c1de816f13e2003400a820f042205e4071407380160a240cf8253077a018c1eb816f13e20da4006847508fa0fc41f2845f0c320474108821c80c7002c144819f00e50056005819f077a01e415583d7002a08bc0da40158a720ef4005828905560a0c1eb87c310fe018c00a842080f301e429783bd033e0c9c03ec16f03b202fa03cc07906d6002c144819f077a027429f84890a0e01f405fc00b0512029c560407d837e101a03cc3bd033e002c1448079013a14fc1b4848903b2099203cc00b05120ef4297832702de01ce053804983b22b0200bc32d073900562978327091616dc039400d8b3e16b4302400b840a002c00b800d06d2005422a841f1156241c10f87e6801b002c0068141002e0ef4024807d085e241c32d818900f101f6060800a801b002c006807d017e030607680f2817f003403e83bd0016074c0a18049002e10bc11a890680fb002c00b8369002a115420f88ab04521f9a00ac00b06e217342f183bd0a9a06bc2cb84510e55002e2f183bd0182002c21789f1017e034c12e82008017005c03e89030026005400585c481a7156c069407d840a03042f183bd089e107c23d807d053e1532100c00d047207fe43f87c28183080400b85e3077a03041b4837108de06bc0ff86210af6156c2a6806d0b3a045c105840f045e240a0ffc3bd0b2e07fa0d7c5e30c4a189c2cb857b124903062f180c1077a189431381af0ba2005c112847d00920c12112c5e301820ef4312859708e207fe1028924835f156c2e883bd002e068c3ef847d04ba08a400640c1877a005c06081af034611f409f800d03e708d43e141af8182178c1de81af078e005c2b581f3071e08e407d83f707da04fc44d847d0092104421782f1002a002c00984dd05a6089445185d103fe1b7c4a085b711f6140c33d4225853a08920f9c0c1002e0ef40f983f1027e0cd423e41f3802e0ef410281f303f903062e9801705ee030420f8305885e089611287e681830ef406042f7877a005c06081a3883e10bc48140178bc60ef42ab852f0402188400b85a30346147a0fec1fd102d0806228820085e3107c21789c085c71f5c11787d7111a000443440538166014a16dc38307ce1c0a0d6c2e1022606b20d3c48509a60f3414485d10b82138c54585db0bb21aa431681a685b31cd4217841f149a09ac3034137826e062a15cc78913d21e42050c0a10315088e111818a851326b43ed422180220882062c5bb05c2031404d838706cd02c61f782b90161024e288828902e6018412084f1131e024a157c42d031501de03b83ad07ee013c31e86a68097097406e80d700961b3a0c9ca95055d05d60ba819307f905860b0818a827704ec0c542d784b2227213bc351080d062e13b818b0ed109de433876e816309dc02780b1016a18d20f2c3f303c9062e119818b0ec90b3e1ec88348597107c0ef42c3837a072c35141ad82b606b2131c0030fd507ce30882f703e6098a15fc70b0e361c840028710857b09ec3cc4263802a098a15bc39f00522a02131c013001608e438740cf819e0e920ffc37b090a0b5c0d381fe81d71794075406584c60192159c68500c905860b0806485632b6c03241eb83d60192054c0a900c90abe39b80648553103403242a1902a019200cc01900c90416082806483af075c032429b8e4e0192148c64700c90a3e2f78064834b06940324193832601920d1c1a300c907360e680648397072c03241a983520192143c53500c9015e02b8064832f065c032405980b20192134c54900c9055e0ab806482c7058c03241db83b601920e3c26900c9052e143814a833b071c0ce416b82d6019200cc493003109ee3eb827b0ac1015602a806484f7158c3f880050337208411787d682d70044477414d892605ac0cd814c84e3141415040db80a20f1c1ec83df07a208cc138821f045e09bc02f8a1b0fc6013c3f480db014604b6549869c81b701441e383d907be0f441198271043e08bc137805f0fd61fa43f18a1b01b602e434e826e81b7013c06d88ed025a1bcc13ac6bd00c9017e001878f0f221e241c180bb0a12032453e805f0dc6257a0aec15d00c909c61f0822f15d6283a137c7df00061e12136c5bf147d07860f0874484cf09f4135408581b6021406e42638f9a0b8408986850f5108fe2dd85af0f2e15a20d6c1ad00c9088e137806483d318740fc85b4837306e452841c9839201920dcc51d15d506363dc806482cf019420681310c8d03ee3a28a310e8a21fc50781890a8900ce01980fa823313b4028818c81df14dc03240eb89360192039c50311f500361de85e300e60034075852f0aae1ab4569845501de01b43138297054a088a006c205077a178c527875b0e8a04641b5800c82330ef42f189250e8a165c50787af08a21894060c40508f901ce1de80c100e614bc492859714aa1d1422887af141d01ce060856b00e6165c0b3854c80e70ef42f180c100e618842bb857f124a03cc43f820a80e70ef42f180c1089a113c22888ff0a7e07cc305858100e500363a7800d146101ce1b4862302320adc20281b90f5e11d40f483fb061a01cc1a640c181d60ef411f83bd018208943a540c1818228c43a2423f8e8e17441c0806482cf) (ReplayFast.packedGroup 6 0xc456288f103e6002c0838035038e1d2a086c173043205741e140eb9246041a074c243052d035e0758906815b1f3c28487c6801b02ec00f86e303da0034151810c801702b40058189015a002c06b89af05a20b1c07482f105ee11ac4a540d781ae002a03ac10709c201d2098c22906b1045e04487c0815b02b40b8800a81d30b1c0988588815b296c056800b022e03a407d83550fe504de05b80cd02f607dc108411785a21e043a08067844a0a4c03340e994a2002c08380e9022e0486119819f0fad045e27482d10c82149411989df02ce07ac12787c10522177c16983250bf103be1ce82d30b5a0bba074c29313bd02b610189de810f0b4c090406785220b4c05b896105dd003e14882d308f5002e018800a801b0a94190400b958a0a8441189af02de1f0c1a2887f001607f4203816d07e2099a005c2a1104605bc3e18345044a21fc19789af158a041c006881100160be40e982a50631002e150882302de1f0c43f8107158a0d14197800d10220fdc0058097079a0eb402889af05a606bc135800f0c0a0c7c09f836d010d003e224804f07ee1044235845514e6180417982b7062100360b787c30016025c11289af06062a340d386a902e61acc03381a3001a0bec17c829d054a075c036400d879a0dec112816f0f86014422481af076209ac056800d0425002e005816f135e08dc18a813705b2182c2cf85970b3a09ac07781af081e067417d82f908f611f40748117053a0fdc00782a701da05cc3fe42a18f8621fc3e182a1158a0fc40e4c34502da072402542a1958a041c0fe87c3065e0f3447886411241064e3e1834510fe04dc478832b10220fdc0278192852f03bc29341fb8b361f1a0cbc2bb069103ee07d876081ef0d040f240dd816e0a4206bc2970521023615783f10142065c0fd80dd01ae040c185808d01ee11e20fdc2af07e202841504107820e00c440e40a983f602a2187c29505f106ce2f381b2820f041c3e94115826a03b406a810101a60452154c3cd05310166187805901d904a6154812905210cbe0e3887e836b0e1448340658f9a0b8411f85bb022601940ad82b3056206d4375432782820fcc23f418b8c720f4436540eb865e0c9c0c580f90b7203ac55d435b8526089417b40eb8cbe03aa175c39905d61a4441441e98916056c15881e902b10d660a182f886ab001455b417f80ae027c0764009801205fc37843538c9613ea150c353032d09f62dc80a1046e09f41504353804a03b21a6c39f13790d2e00286c88693089415182f6868f0f8c1ed874e852b0a5c14a806c868b00c44fe434187ee013c30082b7097d0cfe43f81e0866b08d43ec43338b7e1cca177c22505260be216ec94d0efd09d6348839c848b0f6416e420594b606e20e2c5b914e906462dc891b086a108c51b81910c0d01fe0058011038a14e401d820505de01fa0b6c181040609bc05182450f8624240b6833304ea204410984ff07a6089426e811905d20cd419dc8210016208a19ac24502da028c4848051066620441e9827504261ccc1124275816e09d2199c16d07ea013c13a80b7152a1014106432b903a190427383db0bb201443e1424b8076145c03f40bd817a23e20cbc0a1055e0e8a0a3c551119902a60a38197015203a412543058542187208ec3c1023a0c12016c05700590c962a782f081a30dec06842cb808e027c06e406780ce0b2c17d815302860bf20aec15702ba1bb20cec2fb033a0be218fc5970b3e163c18cc2a300d903e607c843e831703e422140ab81f202aa07ac0f901e90406080818a8207040c0c54237846e062a18ac42b031504a6094818a80ab01540c5405780ae062a04fc09f031504d609a818a862710e40c5427384e6062a04cc09903150c3e21b818a861b10ec0c540e981d2062a073c0e703150c263088460860b184422e42ff8c221592144c62b05110bee310828885f3189414442f78c460a22178c62705110b4e228828885a30d4c14442cb85f20a2215dc55f05110a5e14b8288852b0a5414442a385460a22152c2a505110aae22b8288853f1164144429d85fe0a22149c29305110a0e2ad828880d301a414442798cb20a22132c6550511096e15d828884a717b414442398bd60a22114c5cf051108962e88288843b07dc1a04087810e11d20d5c5bb0355014e0038052841f170c05f420b8b861722104c061041108162db8514840316fc4aa41c78062071a0d6c5bb0359063e2dc818e82eb056c0ba40a983f602a20fac3f704b5074e1fb858c838717940e1418d802206320e6c5b90c2903fe2eb827880eb09ec07f400f80ea003a0e3c7c31576087c137410f8b7e043a0e1c533116106fe00587d6818b08fc06240538136014a0dac61d0e5906be227828882df0d5414441518b760c9c2594031845e00c20a3c1c7031501ee2dd8113069e0b841b58501061e25fc0af84b30b5e01ea0a1c44d0511021e1aa8086820f041c10f87ed000a08cc3ca4107846a1d6a03fc07f0b0d03ce1c283f1083a0e92071c3f701c503b6083818a81c7013409f80dc81a7109c0c5405980b2062a060c1f50be502f6212818a816b090417d80bd016a042c168859d0712135c0cc40bf8c7208aa04ec0a3112e03741ce80230b3e0eaa031c7c700c61d3c03ec21f0466054203dc5bb0852265203cc179028d01ce11a87cc80c7031c11a81e0802b)))) (q (q (ReplayFast.packedGroup 6 0xc005863900a627dc3e74017820e00143bf84e90006005c37487ce802f0294002877f0006002c31c85bf004a0eb41c185d707d202ec38f8017077e00f44f5844901921e5c37786e3118e07540f640a58006002c08380050efe13a42df89ff0a620f4405640378016000c2258037014a0ed405783ae80a700141f485090176014c27f87f481c7038c1a280e30006002c31c85bf01b6067c11b40e38f862b242b940df95da1f0c0018745001608ec3bf8aa508c5023632f8190804b0234117808d0016000c31c8107027e00940018ac113f6002c06f82030c7216fc120817301c609bc073c10d075a0f4415a85d881c7009443f808c81bf00941a2808d842a0096012823b004a000c1f0800b0c7216fc083808d124605f415e831303bd00e6001800b0892112c01c8790819f08cc0eb402580b6093c04681b9000a0094053c6530f9902361278003001601ce094819f061100962dc8313044604d405080ed02fe01cc0128375075216ac1824073814216e418983f5025609f4067405b8006002c083838f0b7e18e41ec805b0d4a05f202dc00307b2002c31c85bf01d5015e08b8106805304f42f840178f9e21b431440038006005c1c68003002e07f401481250ea900a60018073002f00a455d8029047608cc3a280290466005c11182270f7e059c1f987d7020e015c316800b0b7e0e6c06f86a480af088c0b383510fb100a600b800b0006029c01487850326002c00180a700521f0c083833b0c6e08c41974029802e002c2df8107044600a4127816707e60af40b8877f00ae283c03e81f50c261e4202bc00b0b7e0e6a014c0170446093c046816701f60d4419a40178006005c1c6801700ae000c3e68235043e075c3aa4017802e0844014801700ae000c02d82bd04d6078c52d405b8836002c31785dd0b7e041c27085250bee1ccc09c86ef078e0f741a3832905be12443a04029802e03ec02d82350051016e00b80fb020e0804005401780ae002c2df8107002e0604274805b0c5e277c11985d90b36037e1e687c703ea1f3a02dc0170302015c4ef82330fb20d441614029837e1f6200bc0570016005c31780c2802f015c0a0800b0b7e041c06f805b0506005c3bf8029057a03dc0fd40298efe002c2ee85bf020e149455185f70e661f1c1e687cf028e00a200bc00b020e09840cf81710666076c15e89df078e0f3413f80170f21016e02b857300b6015a06fc0570836030e2b9805b811a087c02d408d828200143cd83510379016e0b8878080af015c00181fd0016029c02d833b0bba18bc20d87c3038e025c130855280b7002c31b8057000607f40838231038d015e0058003014e07fa001c0031576016c11180e702820abc1f880a100ae023202dc05b0242000a02dc003020e002c07381810c6e016c06185250466043c4ef87c10152096416b86ef0dea22bc46386c701be107421489070206047c07180470dd607dc07483630739040e07381070006030c119805b00160604292810f13be1f0412c863705ae1bbc45788c70dea1b1c06f841d0852241c0bd81f701d20d8c08140e983ee002c083814f03060064340817681bf039c05481070a4a002c31b85bf07e2050400184810dd607dc0748363073a09040bb836d01bd03a60fb800b0bba16fc08385250c6e13a40a081830d0215d4120817706be037e06f837f08f1030e001823303c1016e00586370006041c27485bf01d207842ee8525018610442fb87330dde0594463800b01ce07842ee856b0006060428686370b7e0fc408387c707a61f3c2eb80bb05be016a0b2cac90005030e087810701ce03a40f08525001617742b580030302143431b85bf0f8e1f044ef82d70e5e1bbc1e988c70f9e175c05d80c300b708740bd805a821f039c0018181051e277a074c2330005039e07381650005039e0018181141d000e0018ac300061dfc0ce8107000603a4270800b02820fc4073879b0c62149450d828f0f06095c37b867d0ae2154404e80a90da207dc081c1db073902a604d80b300b5015e41b80a900ad03a6001877f000607ca073c18906a20f5c0e280e90c15000e00181a702e208540b8834f045e072202bc0ed0746040c02b80e70599000e0ce81a702e200c43e18345001600c44088107021e000a0f0c7d903120d441eb81c51412182a0d3c1e102e221fa0cec1a70cf6069c0ce82bc81ef050407b41a783b20af2092c12503ad0476510811d077505f615e800b014e05f40cec19f0f0905f600580a711e104b618681e6816307dc368402989920fbc0588029025900d638f87ce805f08a412982ab05f1002e005823b052d002e0be80350016041c14b818109d208cc3a2819f0fae277c14986e90f9e07b407f859f0b6607dc3fa87cd07b200bc146810b0f8d05ee04d80a30dd501ae0bd819d00d60d6c0d382f0852f05f401a800b020e15cc14b82a3833e0af2150c0db0bb10a5e02880db0e5d0a0e0cf807484d705c43a0417d806a05f410cc7d90432099e3ec823306961e6a0bec267006a062409c81b902fa296a133c03504ca0b0c127c17113bd08de03a85d8843308d43b04129844604a2108c23302c907ce11a874083d7283c3bf41e781a61d32096c04f0259075e3c780050fd10576149815c834f16b412981ed08b50676141817b852608940f3813700d905761328273058d04fe06d8972806b) (q (ReplayFast.packedGroup 6 0xcc00d83f7028204fc04280dd003d006e0168033003a006c0028ab50c72001400185dd04c2106432983d9012e0514119837902160e5a00dc5bf003a00cc00280030f9a1f643bf801b07b213bc14c402d803a01cc0378033005a01cc00e8293026a0014120800303b60a441ce80cd050216b41fc829f05120c1c1034073806600740028093156a000c04f823300e5027e10180ce80e31f6431780030f9a16fc03887c6812716fc01687c700061f343ec862f00660074038c005030e1dfa016c033003a0014038802d156d01be1688128805b00b409a813f055a01bc000822302fe0212039c2ad000204d4111817f00e500b609f8079005900361f7800c805b09040ed839d045a07dc37580b3008e027c0b1802c80e304fc0198135003a01c41fb82cb010b01840ed839d04ea167c05681a901bd01ce00282410396076c1ce822d016101c6039801c80df080c020c003019d006e00187cd082a0f642ee862f027e0c0c12080610fae02d43e7844b00de1aa435d86ef01a20e4c0c5807103760ce400d82c90d360102019c033067d01e61208061053a01e2019c01d0066081203fc2d104a606bc0e9830e80eb00440468243062d01a604280aa80bf0d44008808d062a09cc304405b86a205aa029c13b05a2003a01cc40101f1008e008808d0c1a0234001806102a20d0c092401d849e039200cc1a50341005e008808d0c0e18340018061014a0d0c176834d00460b1414880b901a9000e00b801d0032000c049818d0cf5000e00b815502d2007400c80390482004407d803700c206c4029817d04ee108c21a8003014a06ac27589c10416136a01cc31d00fd007600b8123031a286a00bc039035a03ec00b83f1028203ec02d805f00e9005e00b81ad00b62ad40d6801d002e017c034805b0292190c02882a080bf05a40d4812a80b703ec0628198803b007401cc0fb035a005c01c819915ed00e600b80fb018a2bda00ec1ad002e03ec0028ab50bba18bc0d680170b7e00dc07d8053000a0904030805b00be148405780e3046600e43c885270dde0e14463801d07e202a420e810d0da20e84063821c803b08cc15e85dd0c5e0c2406d86e914b2112c094856d0039017e0d680fb006e014c02d80170b7e0014030816903120bf40a482330f220cf405486d103ee056c02f40938022024c2104069806e018413c80690136060c0d340398a4202bc07182570a4e00e43c140fb827205d40dc82350033004401b81bd01f607dc0bb815b003206d438641bd80c205540c482410c3a1bac0fc808082eb005c09c81bd046a005a02fc24100c20294166817502ee017a0dec2470066283a0d8c26502d5039e01b80e7074e132c071824c835b005c1a28249002d052649a82bd126a0522001c2eb000501fe03f800280cb019400141ab83d2000a0b0c1610005069e125800280f701ec0014015802a000a0d0c1c3000502d605a80028333068400140938126000a062c0c5000501de03b8002832b0b6c0014193835a000a0bac1750005058e0b180028237046c0014191847e000a0acc159000505560aa8002831b086c001416b82d6000a0c4c2b10005060e104800282b7056c001417d831a000a0bdc221000505ce38180028103020400141698ade000a008c0110005044e08980028017002c25d41678382000a0b2c2710005054e18d800280c3018400141518882000a0a3c357000504fe11e800282570cc4001403b8076000a078c0f10005049647d8002822f2304001410f8516000a082c105000504363ce8002820f0b9c00140218042000a081c195000503ee14d800281ef2ac400140ed92ce000a075c447000503a60e7800281cf1ea400140e3850e000a06fc4a70005031e24e80028183140400140b385ca000a020c00b008102be1348002815b128400140a58952000a04ec48b0005026e10b8002811b16dc001408985c2000a02bc505000500de2dd8002802f08540918057000616ec02987cf026600cc3bf87d900b61f5c27780170c8200dc4e787c680eb0a041484017800616ec019877f00a6016c3eb84ef0f9e04cc3ec824100c20cf41f88141002e02a404e82fd0dd6056c0fb817702ea017e00c82ff02a5016e001824100c216ec01d815103de085c25082fd056206643488513013602cc471840b0025015e3a2803314b500e600185bb070a0302019c033000500de001825b0ade0cc41fa82870566056c129817b035500963e3805d0fad005e0018113056615ba005c495000700c402d80df000607f400b81d70466002a00bc003043e002e02d87cc8007037c001800b01c6080c00b87c3004a08cc3c2826f07a22a9c4784025802e037c07187c30406000c00586390b7e0904119878504de05cc073401781c6037c0128017006e00fc08384d30006002c31c85bf045608cc0b44037801616fc02d83ad07d21c7c01e82330606017a012c0df01c6005c0028203018e000c0058233057e00943cd85b9033e014c03a820f0f2100960838025051e02240f882550016000c31c8233000a080c06385bf00b6106431985310dde1be43c484310d66231c36083f5007206c4142805f07a201c401b40178006002c31c80170fb20624147808d00ae1f5c2f080a5015a17f43e740ad8016041c1c185d707d202ec38f83bf05e611244e688c513ad029600b87d9031202343eb85b9020e) (ReplayFast.packedGroup 6 0x2e0b680e4800f000c00087c31046001c19783d3051a0004002878500120fc4072804b03a2066a004c001157600c4001819d0b820174003c001000a000c3c281651021001619f8001800a000400b824f05a2019a000c005000e002c00480070466000c090862f03021704000803d0f8e0b741cd8a410f9a0f4c01a400b80b619aa004c211000f00241518001000e0f4c0314009800a15cc151800b00121e4410f82628013030c00185c1000200f40b8878900120e6c3c7400b82e207aa004c71f13bd001e41a8002800b000c00485c1000a001c02e80011131001e0038002800b000c00580090c960004002882d1481002e004800b0272000c2e0805d000201f2005c0030012001e2e08001000d002600580090361002e004800d001e002c01280030526001413c806a801f002c43d81e313bd002e00087c707be002a006c001105a002c2b081d90409002e00185c100021f640db87c68013000c00482cf000600241ec86390b8e000400c83370bb1002600185c70002002441e8639024d0026004824f001a000c000803d0e3e0014005800f04660ae2007c003000200f438f801305d2003c43940138002211c007c65f0585002e00180010efe1a24008808d001628ec3eb82730cbe077c0c781b301ad002600480a70012093c0068003000200f438f800f10920ba443a400f80060cdc199802b04a100360048a0f0006000419b80030b8e18e400088090f8d002600c80030002093c002882d154d0006000805b000206c40068017049e0024007800102d6055404683ef004602ec2eb84990b620054371400f800609145534009800600040048191011202340aa8105002a18741b385fd0105003600b824f000206c4000800d02d6197c012400d800600142e08001002202343bf800b09be02fc3e782c1004500260448011011a0e0c08181950bae0f9c2118435023a003c0af85b5021e009c40140018432005c00f80030042050400085c1001a004c00d8009000a007200dc02105a205041fb8001028608a423d832300fe28ba009c003002600a2006c02100020e3c089801b02820a4c054828f0019007e00b80030b8e00840a08001005a00bc004800503ea00760538003000a136400e8233003d00763c883cd0039002600183f713be015c0278601001201a2017c0210066047c051802e80670084023802f80060e3c00d80a902ca0fdc032819304661b42016c003004200b40178029807e00a401083f7000207941b580c1143e0c9c1ff8a2e805f00841fb81f503ba220a016c07b00531f5c012c2330579004e01082d107d6050c114863f052a00bc09885ab04720eec0af836500260b8c23b402184320084012800309be1ba4014402b8006137c19983d1005308cc3e740258006005c12780050c86000420c80210f221dfc1e88261004a1e3c1cb837b012e08940a2803b0bb606140a540258006005c127800500421e441e884fd13fe000c0c884cf09b203b404d82bc8043005c13380170042000c32185c107de05c44ef80230bae02ec064813d0be216c437180b3008e036401380df099e1dc4053402187de0e0c08680210046175c05d86e300510086001816513bd00660f1827a800308640108017000200640cf802503ea00ac1198003025218b43eb80e10f9d00ae1fb809f00c9009600b802100022b1c0108017044e00060018025057a19041fb82ad02e200643bf878f0002014c10f878103ea1e441e6826c804b0ab403d81e503c619ca011c5d7017621741f7804d065a032a010c17113be000c00b81710252067c18482250526072c09b8290803b000c0cf828d0579006609a82230031006e4ef80c5025d006601b808907ea02840c8817309961ce402c80bd0b660e1c47e815901cd005e0b88204802716a42cc80ea801f16a42d8809d11f9003614880f5016e021a001c003003a00cc0078ac480070074019800d0006003c0cf80130292080c16181b100b618b42df80170ee2010200bc1b10b7e016c0cf8024800f01743e34003803a00cc007800d033e00640a4813502ba16fc02f8639000e1dc40be815504e6017c0cf8003107a21a4096820b02b2005c4304019827e09cc046806102aa0a3c0a88147002a09d40ad802b00aa013404c81148027054c09f808d0482000c030815500b605f40a8801500721a44040400784e605ec18680d302aa008c0b582410006001c0fc801305da0204087808f0122022c109849902020c0400c400d803a00cc007800d1589003e0cc804f02cd0036019801d000a00b400d8021156a00841308051000a000c0cf8653012e00340a4884105a2076c0778290801b0ab4000828f000a04fc03c86a3001a00ec16883f7001d00ee32182330f2204243c140218fb200143bf803b0f8e13cc00187cd07b6106c149824100c20a3c0cf87c10fae177c12c8641053217ec2c581330dea051405d80ff03da183c04a84f509fe0834375859f0b5a03540bc802100860c04036829f051100ee00187cd000a1dfc09f819f00f21f5c35184ef001a04cc00fc2a90f9d006e0168033003a001400d801f00e22ad42df862f028200140cf81490bb20a441e38280803f007c0028203156a18e42df800304c2106431986f50c1e033c1ec809711d6176407e82d5029e052401d80e8803f16fc00280030f9a1f643bf87c707b213cc4ff401b803a))) (q (ReplayFast.packedGroup 2 0x97435980450765004e002805701ee01da007c00300120d4c005400d80060004004800b104619043e180e1065d002e01880010092066a004c007000207f2003c03100022aec00280010f0a001c0058005000200241f883d7039a045c376815701e200dc0798111020e0534025825e800f00140008785000e) (q (ReplayFast.packedGroup 1 0x1c0028009001a004404687c3001617040aa811b001e058404b832f01ca0f34009881102320bd40b780750c0a10440d18393021e065c35482ed069a) (ReplayFast.packedGroup 0 0x62000456080030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477551 : (runProg 6 (evenMask 217) (s2477551,get4 s2477551 0) p2477551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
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
  intro h22 h28 h58 h60 h88 h90 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477551 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1313 u58 58),(R u101 Z2307 101),Z3194⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,Z1566,Z2487,Z3443⟩,⟨Z699,Z1817,Z2685,Z3882⟩,⟨Z970,(R u57 Z2080 57),(R u88 Z2892 88),Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4075,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1399 28),Z2359,Z3258⟩,⟨Z479,Z1595,Z2588,Z3656⟩,⟨Z754,(R u101 Z1889 101),Z2753,Z3909⟩,⟨(R Z1075 u69 69),Z2164,(R u121 Z2935 121),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z162,Z4107,Z162,Z162⟩,Z1470,Z2378,(R u60 Z3275 60)⟩,⟨Z538,(R u88 Z1646 88),Z2639,Z3762⟩,⟨Z803,(R u101 Z1935 101),Z2794,Z3940⟩,⟨(R u71 Z1171 71),Z2220,(R u60 (R u57 Z3001 57) 60),(R Z4018 u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4132,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1519,Z2435,Z3306⟩,⟨(R Z621 u5 5),Z1752,(R u60 Z2658 60),Z3830⟩,⟨Z906,Z2028,Z2850,Z3958⟩,⟨(R u88 Z1225 88),(R u60 Z2242 60),(R u57 Z3118 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1384,(R u101 Z2317 101),Z3207⟩,⟨⟨(R u65 Z421 65),Z4160,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1581,(R u121 Z2516 121),Z3566⟩,⟨(R u7 Z720 7),Z1844,(R Z2697 u124 124),Z3886⟩,⟨(R u88 Z1002 88),(R u121 Z2102 121),(R u57 Z2919 57),Z3987⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4083,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u60 (R u28 Z1404 28) 60),Z2366,Z3262⟩,⟨(R Z490 u90 90),Z1603,Z2592,Z3707⟩,⟨Z787,(R u101 Z1895 101),(R Z2777 u22 22),Z3916⟩,⟨(R u88 Z1115 88),Z2168,(R u121 Z2939 121),(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z183,Z4112,Z183,Z183⟩,Z1497,Z2382,Z3279⟩,⟨Z573,(R u37 (R u1 Z1666 1) 37),Z2644,Z3780⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),Z2798,Z3944⟩,⟨(R u88 Z1209 88),Z2224,(R u57 Z3011 57),(R Z4023 u90 90)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4136,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1534,Z2462,Z3319⟩,⟨Z635,Z1757,(R u60 Z2662 60),Z3861⟩,⟨Z938,Z2051,Z2858,(R Z3962 u90 90)⟩,⟨(R u88 Z1229 88),Z2253,(R u121 Z3138 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1390 u92 92),Z2329,Z3211⟩,⟨⟨(R u65 Z431 65),Z4167,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1585,(R u121 Z2529 121),Z3596⟩,⟨(R u71 Z739 71),Z1866,(R u37 Z2712 37),Z3899⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2138 u58 58),(R u57 Z2926 57),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4092,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1408 28),Z2370,Z3266⟩,⟨Z520,(R u28 Z1612 28),Z2606,Z3713⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),Z2783,Z3924⟩,⟨(R u7 Z1145 7),Z2193,(R u121 Z2943 121),(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z189,Z4116,Z189,Z189⟩,Z1501,Z2414,Z3292⟩,⟨Z583,(R u101 (R u65 Z1703 65) 101),Z2648,Z3789⟩,⟨Z873,(R u37 (R u7 Z1971 7) 37),Z2811,Z3949⟩,⟨(R u88 Z1215 88),(R u60 Z2229 60),(R u121 Z3038 121),(R Z4027 u90 90)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1541,Z2472,Z3333⟩,⟨(R Z647 u69 69),Z1763,Z2666,Z3874⟩,⟨Z948,Z2057,(R Z2881 u24 24),Z3967⟩,⟨(R u57 Z1242 57),Z2260,(R u121 Z3149 121),Z4046⟩⟩⟩,⟨⟨⟨⟨Z35,Z4071,Z35,Z35⟩,(R u28 Z1395 28),Z2345,Z3235⟩,⟨Z467,Z1590,(R Z2563 u58 58),Z3620⟩,⟨(R u71 Z746 71),Z1870,(R u101 Z2736 101),(R Z3904 u90 90)⟩,⟨Z1056,Z2148,(R u121 Z2931 121),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4102,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2374,(R u60 Z3270 60)⟩,⟨Z526,Z1635,Z2619,Z3722⟩,⟨Z799,(R u37 Z1911 37),Z2790,Z3932⟩,⟨(R u88 (R u71 Z1163 71) 88),Z2214,(R u121 Z2978 121),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z293,Z4125,Z293,Z293⟩,Z1510,Z2427,Z3299⟩,⟨(R Z596 u92 92),Z1728,(R u60 Z2652 60),Z3813⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),Z2837,Z3953⟩,⟨(R u88 Z1221 88),(R u60 Z2235 60),(R (R u60 (R Z3073 u58 58) 60) u188 188),(R Z4032 u90 90)⟩⟩,⟨⟨⟨(R u88 (R u71 Z366 71) 88),Z4148,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,(R Z1551 u90 90),Z2483,Z3382⟩,⟨Z652,Z1791,Z2677,Z3878⟩,⟨Z961,Z2064,Z2887,Z3976⟩,⟨(R u121 Z1277 121),(R Z2270 u124 124),(R Z3180 u58 58),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1341,(R u101 Z2310 101),Z3203⟩,⟨⟨(R u1 Z398 1),Z4156,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1568,Z2488,Z3500⟩,⟨Z701,Z1818,Z2686,Z3883⟩,⟨(R u28 Z972 28),(R u121 Z2093 121),(R u88 Z2895 88),Z3983⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1400 28),Z2361,Z3259⟩,⟨Z481,Z1597,Z2589,Z3665⟩,⟨Z758,(R u101 Z1890 101),Z2754,Z3910⟩,⟨(R u88 Z1104 88),Z2165,(R u121 Z2936 121),(R Z4001 u22 22)⟩⟩,⟨⟨⟨Z178,Z4108,Z178,Z178⟩,Z1494,Z2379,(R u60 Z3276 60)⟩,⟨Z540,(R u88 Z1647 88),Z2641,Z3763⟩,⟨Z804,(R u101 Z1936 101),Z2795,(R Z3941 u22 22)⟩,⟨(R u71 Z1172 71),Z2221,(R u60 (R u57 Z3002 57) 60),(R Z4019 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4133,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1528,Z2456,Z3310⟩,⟨Z626,Z1753,Z2659,Z3833⟩,⟨Z909,Z2034,Z2855,Z3959⟩,⟨(R u88 Z1226 88),(R u60 Z2243 60),(R u121 Z3132 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1385,(R u101 Z2320 101),Z3208⟩,⟨⟨(R u65 Z422 65),Z4161,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1582,(R u121 Z2519 121),Z3569⟩,⟨(R u7 Z722 7),Z1857,(R Z2698 u124 124),Z3895⟩,⟨(R u88 Z1003 88),(R u121 Z2106 121),(R u57 Z2921 57),Z3988⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4086,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1405 28),Z2367,Z3263⟩,⟨(R Z491 u90 90),Z1604,Z2593,Z3708⟩,⟨Z788,(R u101 Z1898 101),(R Z2778 u22 22),Z3919⟩,⟨(R u88 Z1117 88),Z2169,(R u121 Z2940 121),(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z184,Z4113,Z184,Z184⟩,Z1498,Z2388,(R u60 Z3281 60)⟩,⟨Z576,(R u37 (R u1 Z1672 1) 37),Z2645,Z3784⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),Z2799,Z3945⟩,⟨(R u88 Z1210 88),Z2225,(R u57 Z3013 57),(R Z4024 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4139,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1535,Z2463,Z3321⟩,⟨Z637,Z1758,Z2663,Z3866⟩,⟨Z944,Z2054,Z2859,Z3963⟩,⟨(R u88 Z1231 88),Z2254,(R u121 Z3142 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1391 u92 92),Z2330,Z3232⟩,⟨Z436,Z1586,(R u121 Z2532 121),Z3613⟩,⟨(R u71 Z740 71),Z1867,(R u37 Z2716 37),Z3900⟩,⟨Z1050,(R Z2140 u58 58),(R u57 Z2928 57),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4094,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u60 (R u28 Z1409 28) 60),Z2371,Z3267⟩,⟨Z522,(R u28 Z1618 28),Z2615,Z3716⟩,⟨Z795,(R u37 Z1906 37),Z2784,Z3926⟩,⟨(R u7 Z1149 7),Z2194,(R u121 Z2944 121),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z190,Z4120,Z190,Z190⟩,Z1503,Z2415,Z3293⟩,⟨Z585,(R u101 (R u65 Z1704 65) 101),(R u60 Z2649 60),Z3791⟩,⟨Z879,(R u37 (R u7 Z1973 7) 37),Z2815,Z3950⟩,⟨(R u88 Z1217 88),(R u60 Z2231 60),(R u121 Z3039 121),(R Z4028 u90 90)⟩⟩,⟨⟨⟨(R u88 (R u71 Z363 71) 88),Z4143,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1542,Z2473,Z3337⟩,⟨(R Z649 u69 69),Z1765,(R u60 Z2667 60),Z3875⟩,⟨Z952,Z2059,(R Z2884 u24 24),Z3968⟩,⟨(R u57 Z1254 57),Z2262,(R u121 Z3150 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z1396 28),Z2348,Z3236⟩,⟨Z470,Z1591,(R Z2565 u58 58),Z3635⟩,⟨(R u71 Z748 71),(R u37 Z1873 37),(R u101 Z2740 101),Z3905⟩,⟨Z1062,Z2152,(R u121 Z2932 121),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4103,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2375,(R u60 Z3271 60)⟩,⟨Z529,Z1636,Z2626,Z3758⟩,⟨Z800,(R u101 Z1932 101),Z2791,Z3936⟩,⟨(R u88 (R u71 Z1165 71) 88),Z2217,(R u121 Z2980 121),(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4128,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1512,Z2430,Z3300⟩,⟨(R Z597 u92 92),Z1735,Z2653,Z3826⟩,⟨Z897,(R u101 (R u71 Z1999 71) 101),Z2841,Z3954⟩,⟨(R u88 Z1222 88),(R u60 Z2237 60),Z3105,(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R u88 (R u71 Z368 71) 88),Z4149,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,Z1553,Z2484,Z3384⟩,⟨Z684,Z1799,Z2679,Z3879⟩,⟨Z966,(R u57 Z2067 57),Z2888,Z3978⟩,⟨(R u121 Z1279 121),(R Z2273 u124 124),(R Z3181 u58 58),Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1378,(R u101 Z2311 101),Z3205⟩,⟨⟨(R u65 Z415 65),Z4157,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1569,(R u57 Z2490 57),Z3519⟩,⟨Z702,Z1819,Z2689,Z3884⟩,⟨(R u88 Z997 88),(R u121 Z2096 121),(R u88 Z2901 88),Z3984⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u60 (R u28 Z1401 28) 60),Z2362,Z3260⟩,⟨Z484,Z1598,Z2590,Z3689⟩,⟨Z774,(R u101 Z1891 101),Z2764,Z3913⟩,⟨Z1108,Z2166,(R u121 Z2937 121),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z181,Z4109,Z181,Z181⟩,Z1495,Z2380,(R u60 Z3277 60)⟩,⟨Z545,(R u88 Z1652 88),Z2642,Z3776⟩,⟨(R u1 Z817 1),(R u101 Z1937 101),Z2796,(R Z3942 u90 90)⟩,⟨(R u71 Z1174 71),Z2222,(R u60 (R u57 Z3003 57) 60),(R Z4021 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4134,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1529,Z2458,(R Z3311 u124 124)⟩,⟨Z628,Z1754,Z2660,Z3835⟩,⟨(R Z911 u90 90),Z2048,Z2856,Z3960⟩,⟨(R u88 Z1227 88),Z2250,(R u121 Z3136 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4065,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1388 u92 92),(R u101 Z2322 101),Z3209⟩,⟨⟨(R u65 Z424 65),Z4163,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1583,(R u121 Z2523 121),Z3570⟩,⟨(R u71 Z733 71),Z1858,(R Z2699 u124 124),Z3896⟩,⟨Z1006,(R u121 Z2109 121),(R u57 Z2923 57),Z3989⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u28 Z1406 28),Z2368,Z3264⟩,⟨Z493,Z1606,Z2594,Z3710⟩,⟨Z790,(R u101 Z1899 101),Z2780,Z3920⟩,⟨Z1121,Z2170,(R u121 Z2941 121),(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z185,Z4114,Z185,Z185⟩,Z1499,Z2392,(R u60 Z3282 60)⟩,⟨Z579,(R u101 (R u65 Z1692 65) 101),Z2646,Z3786⟩,⟨Z859,Z1957,Z2802,Z3947⟩,⟨(R u88 Z1212 88),(R u60 Z2226 60),(R u121 Z3036 121),(R Z4025 u90 90)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4140,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1536,Z2464,Z3322⟩,⟨Z641,Z1760,(R u60 Z2664 60),Z3868⟩,⟨Z945,Z2055,Z2865,Z3964⟩,⟨(R u88 Z1233 88),Z2256,(R u121 Z3143 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4069,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1392 u92 92),Z2341,Z3233⟩,⟨Z440,Z1588,Z2541,Z3614⟩,⟨(R u71 Z742 71),Z1868,(R u37 Z2719 37),(R Z3901 u22 22)⟩,⟨Z1051,(R Z2141 u58 58),(R (R u57 Z2929 57) u58 58),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4096,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u60 (R u28 Z1410 28) 60),Z2372,Z3268⟩,⟨Z523,(R Z1630 u24 24),Z2616,Z3718⟩,⟨Z796,(R u37 Z1908 37),Z2786,Z3928⟩,⟨(R u88 (R u71 Z1158 71) 88),Z2195,(R u121 Z2945 121),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z287,Z4121,Z287,Z287⟩,Z1506,Z2418,Z3294⟩,⟨(R Z593 u92 92),Z1712,Z2650,Z3792⟩,⟨Z884,(R u37 (R u7 Z1974 7) 37),Z2833,Z3951⟩,⟨(R u88 Z1219 88),(R u60 Z2233 60),(R u121 Z3040 121),(R Z4029 u90 90)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4145,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1546,Z2474,Z3339⟩,⟨(R Z650 u69 69),Z1773,Z2674,Z3876⟩,⟨Z954,Z2060,(R Z2885 u24 24),Z3970⟩,⟨(R u121 Z1274 121),Z2264,Z3158,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4073,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u28 Z1397 28),Z2356,Z3246⟩,⟨Z473,Z1592,Z2579,Z3645⟩,⟨(R u71 Z749 71),(R u37 Z1880 37),(R u101 Z2742 101),Z3906⟩,⟨(R Z1072 u69 69),Z2156,(R u121 Z2933 121),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4105,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1447,Z2376,Z3272⟩,⟨Z531,(R u88 Z1641 88),Z2627,Z3759⟩,⟨Z801,(R u101 Z1933 101),Z2792,Z3938⟩,⟨(R u71 Z1167 71),Z2218,Z2999,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4129,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1513,Z2432,Z3304⟩,⟨(R Z598 u92 92),Z1749,(R u60 Z2655 60),Z3827⟩,⟨Z902,(R u101 (R u71 Z2000 71) 101),Z2843,Z3955⟩,⟨(R u88 Z1223 88),(R u60 Z2239 60),(R u57 Z3106 57),Z4034⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4152,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1557,Z2485,Z3385⟩,⟨Z685,Z1813,Z2680,Z3880⟩,⟨Z968,(R u57 Z2070 57),(R u88 Z2889 88),(R Z3980 u22 22)⟩,⟨(R u121 Z1280 121),(R u37 Z2291 37),Z3192,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4061,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1381,(R u101 Z2316 101),Z3206⟩,⟨⟨(R u65 Z418 65),Z4158,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1580,(R u57 Z2503 57),Z3521⟩,⟨Z704,Z1840,Z2692,Z3885⟩,⟨Z1000,(R u121 Z2100 121),Z2906,Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u60 (R u28 Z1403 28) 60),Z2365,Z3261⟩,⟨(R Z487 u90 90),Z1600,Z2591,Z3691⟩,⟨Z785,(R u101 Z1892 101),Z2765,Z3914⟩,⟨(R u88 Z1113 88),Z2167,(R u121 Z2938 121),(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z182,Z4110,Z182,Z182⟩,Z1496,Z2381,Z3278⟩,⟨Z546,(R Z1655 u92 92),Z2643,Z3778⟩,⟨(R u1 Z821 1),(R u101 Z1938 101),Z2797,Z3943⟩,⟨(R u71 Z1175 71),Z2223,(R u57 Z3010 57),(R Z4022 u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4135,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1530,Z2461,(R Z3315 u124 124)⟩,⟨Z631,Z1755,(R u60 Z2661 60),Z3854⟩,⟨Z917,Z2049,Z2857,(R Z3961 u22 22)⟩,⟨(R u88 Z1228 88),Z2251,(R u121 Z3137 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1389 u92 92),Z2325,Z3210⟩,⟨⟨(R u65 Z428 65),Z4164,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1584,(R u121 Z2525 121),Z3589⟩,⟨(R u71 Z736 71),Z1865,(R u37 Z2703 37),Z3898⟩,⟨(R Z1020 u92 92),Z2117,(R u57 Z2924 57),Z3990⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u60 (R u28 Z1407 28) 60),Z2369,(R u60 Z3265 60)⟩,⟨Z514,(R u28 Z1607 28),Z2600,Z3712⟩,⟨Z791,(R u101 Z1901 101),Z2781,Z3922⟩,⟨Z1127,Z2191,(R u121 Z2942 121),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z187,Z4115,Z187,Z187⟩,Z1500,Z2411,(R u60 Z3283 60)⟩,⟨Z581,(R u101 (R u65 Z1698 65) 101),Z2647,Z3787⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z2806,Z3948⟩,⟨(R u88 Z1213 88),Z2228,(R u121 Z3037 121),(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z334,Z4141,Z334,Z334⟩,Z1540,Z2465,Z3327⟩,⟨(R Z646 u69 69),Z1761,(R u60 Z2665 60),Z3873⟩,⟨Z947,Z2056,Z2880,Z3965⟩,⟨Z1235,Z2258,(R u121 Z3144 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4070,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1393,Z2342,Z3234⟩,⟨Z459,Z1589,(R Z2562 u58 58),Z3619⟩,⟨(R u71 Z745 71),Z1869,(R u101 Z2729 101),(R Z3902 u22 22)⟩,⟨Z1054,(R Z2143 u58 58),(R u121 Z2930 121),Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u60 (R u28 Z1412 28) 60),Z2373,(R u60 Z3269 60)⟩,⟨Z525,(R u88 Z1634 88),Z2618,Z3719⟩,⟨Z797,(R u37 Z1910 37),Z2788,Z3930⟩,⟨(R u88 (R u71 Z1161 71) 88),Z2201,(R u121 Z2977 121),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z290,Z4124,Z290,Z290⟩,Z1507,Z2420,Z3298⟩,⟨(R Z595 u92 92),Z1726,Z2651,Z3811⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),Z2834,Z3952⟩,⟨(R u88 Z1220 88),Z2234,(R u121 Z3041 121),(R Z4030 u90 90)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1547 u90 90),Z2482,Z3352⟩,⟨(R Z651 u69 69),Z1788,Z2676,Z3877⟩,⟨Z958,Z2061,Z2886,Z3974⟩,⟨(R u121 Z1276 121),Z2267,(R Z3179 u58 58),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4074,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u60 (R u28 Z1398 28) 60),Z2358,Z3257⟩,⟨Z477,Z1594,Z2580,Z3651⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),Z2748,Z3908⟩,⟨(R Z1073 u69 69),Z2161,(R u121 Z2934 121),(R (R Z3999 u22 22) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4106,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1469,Z2377,Z3274⟩,⟨Z535,Z1642,Z2630,Z3760⟩,⟨Z802,(R u101 Z1934 101),Z2793,Z3939⟩,⟨(R u71 Z1169 71),Z2219,(R u60 (R u57 Z3000 57) 60),(R Z4017 u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4130,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1516,Z2434,Z3305⟩,⟨Z605,Z1750,(R u60 Z2656 60),Z3829⟩,⟨Z903,Z2011,Z2847,Z3956⟩,⟨(R u88 Z1224 88),(R u60 Z2240 60),(R u57 Z3112 57),Z4035⟩⟩,⟨⟨⟨(R u88 (R u71 Z370 71) 88),Z4153,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,Z1560,Z2486,Z3425⟩,⟨Z697,Z1814,Z2683,Z3881⟩,⟨Z969,(R u57 Z2074 57),Z2891,(R Z3981 u90 90)⟩,⟨(R u28 Z1300 28),(R u101 Z2304 101),Z3193,Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477551 ok2477551)
