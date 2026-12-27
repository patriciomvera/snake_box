import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2480637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 57349) (lf 57349)) (node (lf 55528894308389) (lf 117660629778496) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 1013431976714698912)) (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 1044931881915957384) (lf 139652339056726) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 565315) (lf 132506789404841)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 35737416622125) (lf 1695943) (lf 141303419363561)) (node (node (lf 8117414155484147122316) (lf 100067101294636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 34638307581975) (lf 14832853203) (lf 8523849851))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 15033983072) (lf 125905424130181) (lf 125905424130181)) (lf 35738356211743) (lf 15772442787)) (node (node (lf 2214731785) (lf 3277151) (lf 2214731785) (lf 2214731785)) (lf 1053937981860438178) (lf 125907840311429) (lf 16040943787)) (node (node (lf 87970997764232) (lf 14362001415) (lf 87970997764232) (lf 87970997764232)) (lf 132503030833321) (lf 14698586323) (lf 9445818464106941382832)) (node (node (lf 14966579355) (lf 102266661453876) (lf 14966579355) (lf 14966579355)) (lf 1107989974220062870) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 11074183301) (lf 3309867) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196643) (lf 15301640264) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 8707908163813707907236)) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (lf 103915460010125) (lf 876623) (lf 132507057823949)) (node (node (lf 120409073885339) (lf 102265050841116) (lf 120409073885339) (lf 120409073885339)) (lf 3959873587) (lf 121510330671253) (lf 2023635)) (node (node (lf 12953329823) (lf 105565330604086) (lf 12953329823) (lf 12953329823)) (lf 102816351084699) (lf 995415378645057692) (lf 9445881521099733975230))) (node (node (node (lf 9731907717) (lf 3359031) (lf 9731907717) (lf 9731907717)) (node (lf 57727649128487) (lf 1015887) (lf 57727649128487) (lf 57727649128487)) (lf 11806208975238779502624) (lf 9076870068535266394278)) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (lf 7449468971) (lf 7315628109) (lf 140203907735783)) (node (node (lf 85837127663781805736280076) (lf 102265856147496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1387141674136125460) (lf 6510272597) (lf 974903)) (node (node (lf 2886000675) (lf 12482838586) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 140202699579551) (lf 3227907)))) (node (node (node (node (lf 286739) (lf 3211543) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 16107700288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557073053) (lf 1153045214430625952)) (node (node (lf 647199) (lf 3244363) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 15033401440) (lf 58827831894059) (lf 58827831894059)) (lf 1614019) (lf 131957033566376)) (node (node (lf 12282159251) (lf 12483354682) (lf 12282159251) (lf 12282159251)) (lf 35737416605713) (lf 12396644407632502292552) (lf 132507191877809)) (node (node (lf 4228128799) (lf 11543314476) (lf 4228128799) (lf 4228128799)) (lf 11437512784544503578646) (lf 16846151899) (lf 8523833403))) (node (node (node (lf 4630585349) (lf 3227943) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 15436636262) (lf 125906229436549) (lf 125906229436549)) (lf 34638576148527) (lf 57731139264549)) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055131685) (lf 8412670172895966150788) (lf 68726792478821)) (node (node (lf 10738647176) (lf 15301640199) (lf 10738647176) (lf 10738647176)) (lf 106114751733905) (lf 14698569875) (lf 974899)) (node (node (lf 8191210140627843104918) (lf 12080185396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 67623924883483) (lf 105180088500219139439820828) (lf 14093884496544902398014))) (node (node (node (lf 1105927) (lf 3457325) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 17046683720) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 1892455)) (node (node (lf 10403094675) (lf 3342703) (lf 10403094675) (lf 10403094675)) (lf 6936768500368374268044) (lf 1695949) (lf 1080994218402152652)) (node (node (lf 120409073868947) (lf 13892812828) (lf 120409073868947) (lf 120409073868947)) (lf 12550840499) (lf 1098995421161226388) (lf 2056371)) (node (node (lf 12953329821) (lf 12214460470) (lf 12953329821) (lf 12953329821)) (lf 9224227824150619963546) (lf 69825498701911) (lf 141304358904033))) (node (node (node (lf 756683911430455428) (lf 3522871) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10920940888539839889416) (lf 117661971955796) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1441187618913386528) (lf 9076870067985174806694)) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (lf 11879702699) (lf 14027432077) (lf 131407411994799)) (node (node (lf 86322065875085) (lf 11274879016) (lf 86322065875085) (lf 86322065875085)) (lf 103915996995749) (lf 712777) (lf 7986798679)) (node (node (lf 11476983971) (lf 123157785346106) (lf 11476983971) (lf 11476983971)) (lf 68723839311925) (lf 1843297) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1597512) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 6778806307)) (node (node (lf 1302673) (lf 3195219) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 15301836900) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 7449960547)) (node (node (lf 14429905047) (lf 1105987) (lf 14429905047) (lf 14429905047)) (lf 97318524526761) (lf 132506252353681) (lf 141303419347153)) (node (node (lf 4228112407) (lf 117659287601196) (lf 4228112407) (lf 4228112407)) (lf 105015642841239) (lf 9224371956933029675162) (lf 16846250171))) (node (node (node (lf 4630814725) (lf 3375401) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 1597564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 13134550210374361710628)) (node (node (lf 10805715081) (lf 3391845) (lf 10805715081) (lf 10805715081)) (lf 90671650296583557193433100) (lf 963883583311200390) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 1966087) (lf 32437539397651) (lf 32437539397651)) (lf 8855234388183685070992) (lf 5704933397) (lf 13651140118577370775602)) (node (node (lf 35736342732817) (lf 117659824472116) (lf 35736342732817) (lf 35736342732817)) (lf 105016045559987) (lf 121510733455517) (lf 141304358985919))) (node (node (node (lf 581639) (lf 3260721) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 14362992726) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833775) (lf 108203214782563847118798918)) (node (node (lf 29139004465171) (lf 3424627) (lf 29139004465171) (lf 29139004465171)) (lf 8707709974640019669132) (lf 1794255) (lf 1080994217999302828)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388643) (lf 5839151127) (lf 9224480056518695862450)) (node (node (lf 123708011454621) (lf 123157516910646) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 123710025195735) (lf 141304291786976))) (node (node (node (lf 95118293082253) (lf 3522875) (lf 95118293082253) (lf 95118293082253)) (node (lf 128104447402149) (lf 16107864148) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 57731273498665)) (node (node (lf 12147925125) (lf 3441023) (lf 12147925125) (lf 12147925125)) (lf 11745452199) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 121508719763613) (lf 117659019165736) (lf 121508719763613) (lf 121508719763613)) (lf 1098981675319574692) (lf 794697) (lf 17114783959)) (node (node (lf 1351717) (lf 12483264570) (lf 1351717) (lf 1351717)) (lf 33538661785629) (lf 12986944728738600452128) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 1335443) (lf 1335443)) (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (lf 35738356244527) (lf 15772459235)) (node (node (lf 1433759) (lf 3277145) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 139653412798566) (lf 102816082649251) (lf 102816082649251)) (lf 55531042086981) (lf 16846266603)) (node (node (lf 7896026205551422750854) (lf 1105999) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030849705) (lf 1728595) (lf 9445818464107210014928)) (node (node (lf 12819112095) (lf 16107536428) (lf 12819112095) (lf 12819112095)) (lf 855784546461073558) (lf 68725718605853) (lf 1711436586065690716))) (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 1695816) (lf 56628540153895) (lf 56628540153895)) (lf 106115691405471) (lf 128108474179749)) (node (node (lf 14027071633) (lf 3359079) (lf 14027071633) (lf 14027071633)) (lf 95119232770189) (lf 647245) (lf 13429788191944845393964)) (node (node (lf 10404369013426501148690) (lf 17046757502) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3691421747) (lf 5704818709) (lf 2007251)) (node (node (lf 10625756967207516225552) (lf 16107601972) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 138001394393259) (lf 121510330736797) (lf 140204310388959))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 15435874383) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371806279240076607646) (lf 128108608413863)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (lf 3288719399) (lf 1925339) (lf 13503516619794991923246)) (node (node (lf 51129237069837) (lf 139648446742556) (lf 51129237069837) (lf 51129237069837)) (lf 6863008549520194945170) (lf 1108007568553951382) (lf 2023543)) (node (node (lf 123708011454609) (lf 12214829110) (lf 123708011454609) (lf 123708011454609)) (lf 33539064504365) (lf 123710025162911) (lf 3162371))) (node (node (node (lf 112711552966797) (lf 3440961) (lf 112711552966797) (lf 112711552966797)) (node (lf 792726454291169416) (lf 125358687682646) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602264933595480224) (lf 7047258153)) (node (node (lf 117108525670533) (lf 11275395112) (lf 117108525670533) (lf 117108525670533)) (lf 16040452263) (lf 647239) (lf 132507192107241)) (node (node (lf 6936696433977169445004) (lf 16107503656) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1098981675319459988) (lf 6241869851) (lf 16577650871)) (node (node (lf 55528894275619) (lf 12885491776) (lf 55528894275619) (lf 55528894275619)) (lf 106115557187765) (lf 141302345474257) (lf 3211535))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 155653) (lf 155653)) (node (lf 29140078338053) (lf 123158187999296) (lf 29140078338053) (lf 29140078338053)) (lf 103916399599773) (lf 1153045214564941984)) (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 1044931881915941000) (lf 125359358771296) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 581699) (lf 132506789388457)) (node (node (lf 10256632915856606773254) (lf 12214255623) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 35737416622121) (lf 1827023) (lf 132507192074449)) (node (node (lf 8117414157133615890572) (lf 102266124582956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 65424633159703) (lf 16846135515) (lf 8389615723))) (node (node (node (lf 872488965) (lf 3293473) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 15301640259) (lf 99517413499013) (lf 99517413499013)) (lf 69823350956087) (lf 8634112179769926238370)) (node (node (lf 3288473609) (lf 3293535) (lf 3288473609) (lf 3288473609)) (lf 1053944579064430763) (lf 125908377182341) (lf 15772442795)) (node (node (lf 87970997764232) (lf 14362402902) (lf 87970997764232) (lf 87970997764232)) (lf 106114751766673) (lf 14295916691) (lf 9445818463007429755056)) (node (node (lf 12819095703) (lf 105565196386356) (lf 12819095703) (lf 12819095703)) (lf 9076653868811560468630) (lf 51132995575837) (lf 2089087))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707747) (lf 15435874376) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 9003056068993060733092)) (node (node (lf 1812111379) (lf 3260783) (lf 1812111379) (lf 1812111379)) (lf 130304812884133) (lf 745539) (lf 132507057823917)) (node (node (lf 102815008776339) (lf 105563585773596) (lf 102815008776339) (lf 102815008776339)) (lf 3691405347) (lf 1098999269653364932) (lf 2023603)) (node (node (lf 15100813471) (lf 12214362166) (lf 15100813471) (lf 15100813471)) (lf 7010609527555859234970) (lf 1008927826794610844) (lf 9445881521099197104318))) (node (node (node (lf 92918464454789) (lf 3408183) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 1695868) (lf 57727649128485) (lf 57727649128485)) (lf 1441187619047702576) (lf 8781695141208057757862)) (node (node (lf 14295408787) (lf 3441021) (lf 14295408787) (lf 14295408787)) (lf 4228243495) (lf 14027432133) (lf 132507192058031)) (node (node (lf 85837127663780156267462668) (lf 105564391079976) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1387137825643986964) (lf 5839167561) (lf 8523800679)) (node (node (lf 11208532131) (lf 13893058618) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 8265145767599913156766) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227927) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 12885917760) (lf 95119098552483) (lf 95119098552483)) (lf 103915996946589) (lf 1859683)) (node (node (lf 647215) (lf 3260747) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 139653010145376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1630403) (lf 7449976939)) (node (node (lf 14429642899) (lf 12885426183) (lf 14429642899) (lf 14429642899)) (lf 35737416572945) (lf 132506252353741) (lf 141303419347177)) (node (node (lf 6375612447) (lf 11543371820) (lf 6375612447) (lf 6375612447)) (lf 11437512780695877238806) (lf 14967070875) (lf 17114816747))) (node (node (node (lf 4630618117) (lf 3260711) (lf 4630618117) (lf 4630618117)) (node (lf 6641602578041397330052) (lf 1966147) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 34638576148511) (lf 59930430971941)) (node (node (lf 9731940489) (lf 3514795) (lf 9731940489) (lf 9731940489)) (lf 59926672416811) (lf 1630279) (lf 59930565189677)) (node (node (lf 10738630792) (lf 15301927012) (lf 10738630792) (lf 10738630792)) (lf 132504104607913) (lf 1744981) (lf 1007715)) (node (node (lf 1318945) (lf 12080242740) (lf 1318945) (lf 1318945)) (lf 94905178124558541550665770) (lf 105181121517887267174711324) (lf 14093884496544365527102))) (node (node (node (lf 73735) (lf 3522861) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 14227767375) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 57731273482279)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 8707709976289488486564) (lf 1679555) (lf 1080994218402152620)) (node (node (lf 981871590655615122) (lf 116558702215196) (lf 981871590655615122) (lf 981871590655615122)) (lf 12148170915) (lf 9003002017000365523092) (lf 1859795)) (node (node (lf 15100813469) (lf 13893025846) (lf 15100813469) (lf 15100813469)) (lf 9224218816401005428890) (lf 69825364451415) (lf 141304358904001))) (node (node (node (lf 24740957921293) (lf 3359035) (lf 24740957921293) (lf 24740957921293)) (node (lf 10920940892388331913224) (lf 123159530176596) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 106115691421873) (lf 1908841)) (node (node (lf 10537312389) (lf 3359103) (lf 10537312389) (lf 10537312389)) (lf 11879702695) (lf 14832738501) (lf 140203773485231)) (node (node (lf 121506572230805) (lf 11274936360) (lf 121506572230805) (lf 121506572230805)) (lf 103915996881045) (lf 6510256201) (lf 7986798647)) (node (node (lf 12013854883) (lf 125356808634426) (lf 12013854883) (lf 12013854883)) (lf 35738221912093) (lf 6510338141) (lf 3416479)))) (node (node (node (node (lf 1597573) (lf 3277083) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1597519) (lf 125905692565667) (lf 125905692565667)) (lf 864795044384964764) (lf 7181492323)) (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 55530505183301) (lf 7449960491)) (node (node (lf 100615985488019) (lf 1597575) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783085) (lf 1080987069898670284) (lf 141303419347121)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (lf 100617327796375) (lf 1810525) (lf 16846119099))) (node (node (node (lf 9463472261) (lf 3408169) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 17046683715) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 13134568224772871192612)) (node (node (lf 11879456905) (lf 3424613) (lf 11879456905) (lf 11879456905)) (lf 90673421184014633310388236) (lf 1035941177349128326) (lf 59930162339885)) (node (node (lf 50031738724379) (lf 1966215) (lf 50031738724379) (lf 50031738724379)) (lf 8855301943827497320592) (lf 51132995624981) (lf 2023669)) (node (node (lf 53330676293661) (lf 123157382692916) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559979) (lf 123709890928845) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3309873) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 15033172047) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833759) (lf 108203214782563847118798886)) (node (node (lf 46732801122323) (lf 3539315) (lf 46732801122323) (lf 46732801122323)) (lf 8707709976289488437388) (lf 1925327) (lf 1957999)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 12282388627) (lf 6376054807) (lf 16443547861)) (node (node (lf 12953329809) (lf 125356540198966) (lf 12953329809) (lf 12953329809)) (lf 35738222026797) (lf 140202833862875) (lf 141304291786944))) (node (node (node (lf 112711552868493) (lf 3350935) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318121824393) (lf 14228095060) (lf 97318121824393) (lf 97318121824393)) (lf 869299194305052832) (lf 7047274569)) (node (node (lf 14295408773) (lf 3539327) (lf 14295408773) (lf 14295408773)) (lf 12819226795) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 121506572181645) (lf 123156577386536) (lf 121506572181645) (lf 121506572181645)) (lf 1098981675319574676) (lf 1549291054145634376) (lf 17114783927)) (node (node (lf 29139809902627) (lf 139650460008506) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 123710025212113) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 14362001475) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244511) (lf 15369789603)) (node (node (lf 927837191354318982) (lf 3244381) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 1966204) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 15906726059)) (node (node (lf 10134659209) (lf 1695879) (lf 10134659209) (lf 10134659209)) (lf 132504104607919) (lf 5839167571) (lf 9445818464107210014896)) (node (node (lf 14966595743) (lf 11543740460) (lf 14966595743) (lf 14966595743)) (lf 1107989974220161190) (lf 68725987057749) (lf 1711436586065690684))) (node (node (node (lf 10000375941) (lf 3162411) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 14227767368) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 130307497435301)) (node (node (lf 14027202705) (lf 3424615) (lf 14027202705) (lf 14027202705)) (lf 130303739125925) (lf 745549) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 92369446043676) (lf 102815008792731) (lf 102815008792731)) (lf 3959857203) (lf 12544200348022960848916) (lf 2007219)) (node (node (lf 10805829789) (lf 12080611380) (lf 10805829789) (lf 10805829789)) (lf 105015911276699) (lf 1008927827197329612) (lf 140203773386943))) (node (node (node (lf 1122313) (lf 3473717) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 15436734566) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 131407143297191)) (node (node (lf 46732801122309) (lf 3219847) (lf 46732801122309) (lf 46732801122309)) (lf 4228259887) (lf 1053962173398220994) (lf 132507192090855)) (node (node (lf 51131384569883) (lf 94569274638376) (lf 51131384569883) (lf 51131384569883)) (lf 1482805) (lf 1108003719927611542) (lf 1040503)) (node (node (lf 8265006124671624773776) (lf 139650191573046) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 33539064504349) (lf 140202833862815) (lf 3187075))) (node (node (node (lf 918820095555379332) (lf 3506497) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1044931881915957412) (lf 126458199326806) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1153027620231053472) (lf 7047028777)) (node (node (lf 117110136348821) (lf 11543085063) (lf 117110136348821) (lf 117110136348821)) (lf 16040583343) (lf 778319) (lf 141303419363565)) (node (node (lf 8117288054694580748428) (lf 11275305000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1499191) (lf 6376087579) (lf 974953)) (node (node (lf 29140078370853) (lf 12885549120) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187757) (lf 123709890896033) (lf 3244303))))) (node (node (node (node (node (lf 286725) (lf 3178773) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 125357211287616) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 9445746397716005126304)) (node (node (lf 647185) (lf 3162443) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (lf 680003) (lf 131957033582820)) (node (node (lf 10256777031044682629126) (lf 12214919222) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 35737416605737) (lf 1958095) (lf 141303419363537)) (node (node (lf 2214846491) (lf 105564659515436) (lf 2214846491) (lf 2214846491)) (lf 11437260579116744491030) (lf 14832853147) (lf 8389615707))) (node (node (node (lf 1409359877) (lf 3178789) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 15302418532) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956079) (lf 1876069)) (node (node (lf 3288604689) (lf 3318163) (lf 3288604689) (lf 3288604689)) (lf 1053944579064422562) (lf 954875284410613892) (lf 9224444023324234498218)) (node (node (lf 10738647188) (lf 15033171975) (lf 10738647188) (lf 10738647188)) (lf 132504104607917) (lf 14698602707) (lf 1007735)) (node (node (lf 14966579351) (lf 12080144436) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 68725718556701) (lf 14093884496544902529118))) (node (node (node (lf 13221798021) (lf 3391789) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774371) (lf 1966152) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 9003074083391570215076)) (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 130303739076749) (lf 876635) (lf 132507057627309)) (node (node (lf 120407194820755) (lf 13087506460) (lf 120407194820755) (lf 120407194820755)) (lf 3691405331) (lf 990909030104334484) (lf 2056419)) (node (node (lf 123708011454623) (lf 13087719478) (lf 123708011454623) (lf 123708011454623)) (lf 9224227824150620029098) (lf 1826911) (lf 9445881518900173848766))) (node (node (node (lf 11342520453) (lf 3424567) (lf 11342520453) (lf 11342520453)) (node (lf 10920688686960707141640) (lf 17046683727) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187619047702560) (lf 9076843046387410583718)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 7449468967) (lf 14832771277) (lf 140203907735727)) (node (node (lf 85837127663781805736230924) (lf 11274838056) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 11363464594523139899412) (lf 712789) (lf 8523800663)) (node (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 9371954918371161129118) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3277079) (lf 1106053) (lf 1106053)) (node (lf 99517145063587) (lf 139650862661696) (lf 99517145063587) (lf 99517145063587)) (lf 864795044787683484) (lf 6913040483)) (node (node (lf 9961593105864873607174) (lf 3342667) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 126459138850916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1728707) (lf 7315742819)) (node (node (lf 12282224791) (lf 12886007872) (lf 12282224791) (lf 12282224791)) (lf 11215841098488869093392) (lf 123709085556881) (lf 132507057856721)) (node (node (lf 2080595991) (lf 13892943916) (lf 2080595991) (lf 2080595991)) (lf 11437512784544503480342) (lf 14698569883) (lf 17114816731))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 1966275) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705591) (lf 13134568226422340206660)) (node (node (lf 10805715085) (lf 3539297) (lf 10805715085) (lf 10805715085)) (lf 59926403964965) (lf 56630687899719) (lf 68726792478765)) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (lf 132503030800529) (lf 6241820755) (lf 1007667)) (node (node (lf 35736342749213) (lf 13893009460) (lf 35736342749213) (lf 35736342749213)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 14093884494345342271550))) (node (node (node (lf 188423) (lf 3178801) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 14228774996) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866543) (lf 61029942616103)) (node (node (lf 7748434236364146507923) (lf 3359091) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8707655931444491223180) (lf 1794253) (lf 1080994218401956012)) (node (node (lf 981886983952629915) (lf 117658213859356) (lf 981886983952629915) (lf 981886983952629915)) (lf 12148170899) (lf 1098999269653250196) (lf 1859763)) (node (node (lf 106113677893777) (lf 116560447045686) (lf 106113677893777) (lf 106113677893777)) (lf 9224227823600260169882) (lf 105784551419033653416149022) (lf 141304358772929))) (node (node (node (lf 24740957888517) (lf 3391803) (lf 24740957888517) (lf 24740957888517)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 7047274597)) (node (node (lf 12147990677) (lf 3383707) (lf 12147990677) (lf 12147990677)) (lf 12819243183) (lf 15906480325) (lf 140203773452463)) (node (node (lf 121506572230797) (lf 13892911144) (lf 121506572230797) (lf 121506572230797)) (lf 134702859460773) (lf 794709) (lf 7986667575)) (node (node (lf 15235080355) (lf 126456320278586) (lf 15235080355) (lf 15235080355)) (lf 68723839311917) (lf 6510338081) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3326235) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 1695939) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 6913024035)) (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 16108011622) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 16040960235)) (node (node (lf 118209782145171) (lf 589831) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849709) (lf 1008921229322190992) (lf 132507057660081)) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (lf 105015642742935) (lf 68725987057755) (lf 1144052309766652090))) (node (node (node (lf 10000343173) (lf 3424553) (lf 10000343173) (lf 10000343173)) (node (lf 30239321546787) (lf 17047249022) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 13134568226422339960868)) (node (node (lf 14026940553) (lf 3457381) (lf 14026940553) (lf 14026940553)) (lf 90673421238059478307602444) (lf 4899528773) (lf 68726792233005)) (node (node (lf 10404224882845128286226) (lf 1106044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827497287824) (lf 6241820741) (lf 2056437)) (node (node (lf 53330676293649) (lf 125356405981236) (lf 53330676293649) (lf 53330676293649)) (lf 103916399648939) (lf 123709890928797) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 15034081376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751483038) (lf 108203214755541699262988326)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (lf 1433647) (lf 1794243) (lf 69826438324327)) (node (node (lf 51129505521691) (lf 16107405340) (lf 51129505521691) (lf 51129505521691)) (lf 12550824099) (lf 1108007568553951430) (lf 16443547829)) (node (node (lf 15100813457) (lf 126456051843126) (lf 15100813457) (lf 15100813457)) (lf 35738222026781) (lf 123710025195679) (lf 141304291655872))) (node (node (node (lf 95118293049477) (lf 3375425) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402121) (lf 139652204838996) (lf 128104447402121) (lf 128104447402121)) (lf 1153027620231151792) (lf 7047274537)) (node (node (lf 14295670933) (lf 10470088732) (lf 14295670933) (lf 14295670933)) (lf 16040452267) (lf 15906480269) (lf 9372026984762097385646)) (node (node (lf 121508719730837) (lf 125355600674856) (lf 121508719730837) (lf 121508719730837)) (lf 1098977826827436180) (lf 1794139) (lf 16577781975)) (node (node (lf 55528088969251) (lf 12885450816) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810909) (lf 141302345490653) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3522845) (lf 1597603) (lf 1597603)) (node (lf 99517145063557) (lf 14362894422) (lf 99517145063557) (lf 99517145063557)) (lf 69823350956091) (lf 15772475619)) (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 17047617662) (lf 129205167022243) (lf 129205167022243)) (lf 125908377247941) (lf 16040943843)) (node (node (lf 10805764233) (lf 14227767303) (lf 10805764233) (lf 10805764233)) (lf 106114751766697) (lf 102157552558725185994768402) (lf 8892402629997261095088)) (node (node (lf 10671579287) (lf 139649520484396) (lf 10671579287) (lf 10671579287)) (lf 1107989974220161174) (lf 68725987057741) (lf 1711436586065559612))) (node (node (node (lf 11074117765) (lf 3195179) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 14362001480) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 9003074085041039229124)) (node (node (lf 7674638256168252833928) (lf 3457383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 130303739125901) (lf 876621) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (lf 3557187619) (lf 121510330785989) (lf 2056439)) (node (node (lf 106113677910173) (lf 139650057355316) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 1008927827197329564) (lf 9445881521099734106334))) (node (node (node (lf 22541129293829) (lf 3506485) (lf 22541129293829) (lf 22541129293829)) (node (lf 26940786663461) (lf 1966159) (lf 26940786663461) (lf 26940786663461)) (lf 35738356260913) (lf 135805189808295)) (node (node (lf 10182981046450943836164) (lf 3375485) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 7449485359) (lf 1679437) (lf 140203907735787)) (node (node (lf 85835946946058649289785356) (lf 98967321215016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11363464594523139899412) (lf 1108007568553853078) (lf 974951)) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 140202699612375) (lf 3195139))) (node (node (node (lf 918828891648401540) (lf 3522881) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8560081976655523119240) (lf 16107880534) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153027620096835744) (lf 132506789404901)) (node (node (lf 117110136283269) (lf 11543830572) (lf 117110136283269) (lf 117110136283269)) (lf 8781505959783715651750) (lf 909391) (lf 132507192107217)) (node (node (lf 8117414157133615939732) (lf 139649252048936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638307680295) (lf 6107586587) (lf 966760)) (node (node (lf 55528357437477) (lf 13893107776) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187741) (lf 141302345474209) (lf 3260687))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 548869) (lf 548869)) (node (lf 55528894275589) (lf 126456722931776) (lf 55528894275589) (lf 55528894275589)) (lf 106115557138589) (lf 1153045214564843680)) (node (node (lf 385055) (lf 3195211) (lf 385055) (lf 385055)) (node (lf 58827831877675) (lf 16107962464) (lf 58827831877675) (lf 58827831877675)) (lf 811075) (lf 128108541542568)) (node (node (lf 10671546515) (lf 12482723847) (lf 10671546515) (lf 10671546515)) (lf 26941055115281) (lf 1712209) (lf 141303419363505)) (node (node (lf 2214846487) (lf 13087637548) (lf 2214846487) (lf 2214846487)) (lf 11437512784544503578662) (lf 14967070931) (lf 8389615675))) (node (node (node (lf 2483101701) (lf 3211559) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 15435874371) (lf 125905692565637) (lf 125905692565637)) (lf 69823350956063) (lf 59930430972003)) (node (node (lf 5436219409) (lf 3342687) (lf 5436219409) (lf 5436219409)) (lf 1417261) (lf 1026932878448541828) (lf 1941613)) (node (node (lf 10067542152) (lf 15033491552) (lf 10067542152) (lf 10067542152)) (lf 132503030833297) (lf 14430134419) (lf 974947)) (node (node (lf 14966841503) (lf 13087703092) (lf 14966841503) (lf 14966841503)) (lf 34638576050203) (lf 68725718491165) (lf 14093884496544902529086))) (node (node (node (lf 7231862348606289805445) (lf 3440941) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 1015880) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 9003074085041038983332)) (node (node (lf 10134659219) (lf 3309935) (lf 10134659219) (lf 10134659219)) (lf 130304812884109) (lf 12175328519692063703106) (lf 130307497500845)) (node (node (lf 120409073901723) (lf 10469572636) (lf 120409073901723) (lf 120409073901723)) (lf 12282405043) (lf 1098999269653364884) (lf 2056403)) (node (node (lf 10805813393) (lf 12214403126) (lf 10805813393) (lf 10805813393)) (lf 9224227824150620029082) (lf 69825498701915) (lf 9408965512754617893054))) (node (node (node (lf 11342585993) (lf 3473719) (lf 11342585993) (lf 11342585993)) (node (lf 10920940892388331929636) (lf 17047347326) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 11806208975238779502624) (lf 9076870068535266164902)) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (lf 7449600047) (lf 15906513101) (lf 140203773485287)) (node (node (lf 121506840682651) (lf 13087604776) (lf 121506840682651) (lf 121506840682651)) (lf 1387141674136010772) (lf 794711) (lf 8523800631)) (node (node (lf 12013838499) (lf 117660227125306) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 9371950412022486253726) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 589891) (lf 125905424130211) (lf 125905424130211)) (lf 864795044787617948) (lf 7181475939)) (node (node (lf 1187975) (lf 3211601) (lf 1187975) (lf 1187975)) (node (lf 10994736881380318601250) (lf 16107995236) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 1859779) (lf 7315742763)) (node (node (lf 14429708439) (lf 1597447) (lf 14429708439) (lf 14429708439)) (lf 11215908654132681342992) (lf 132505178579089) (lf 132507057856689)) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (lf 105015642841255) (lf 16846119067) (lf 17114816699))) (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 1015875) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 13134568226422340206628)) (node (node (lf 14026940557) (lf 3375461) (lf 14026940557) (lf 14026940557)) (lf 59926672416805) (lf 98530627489893313900199942) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 15436144742) (lf 32437673631771) (lf 32437673631771)) (lf 132504104607889) (lf 5704933445) (lf 811059)) (node (node (lf 53330676293663) (lf 116560312827956) (lf 53330676293663) (lf 53330676293663)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 141304358985951))) (node (node (node (lf 319495) (lf 3244337) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 14362001487) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866527) (lf 61029808365607)) (node (node (lf 1220629) (lf 3391859) (lf 1220629) (lf 1220629)) (lf 8707709976289488486540) (lf 1925325) (lf 1067481769849749676)) (node (node (lf 981886983818403986) (lf 123155772080156) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550856883) (lf 1761367) (lf 1728691)) (node (node (lf 123705863938193) (lf 117659958689846) (lf 123705863938193) (lf 123705863938193)) (lf 1548349) (lf 105785658223678075989245982) (lf 141303419248833))) (node (node (node (lf 86321394720901) (lf 3440955) (lf 86321394720901) (lf 86321394720901)) (node (lf 92919941079177) (lf 126458065109076) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 57731273498697)) (node (node (lf 14295474325) (lf 3408255) (lf 14295474325) (lf 14295474325)) (lf 16040468655) (lf 13758931085) (lf 9372026984762366017742)) (node (node (lf 88521223348365) (lf 116559507521576) (lf 88521223348365) (lf 88521223348365)) (lf 846776247694688404) (lf 696393) (lf 17114783975)) (node (node (lf 8338730055520019054755) (lf 16107651130) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 6510321697) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 99517413531813) (lf 14227767363) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 15504023779)) (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 15436054630) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715013) (lf 15906726115)) (node (node (lf 118209782210711) (lf 1105992) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 1080978823360118928) (lf 141303419314385)) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (lf 135801968320663) (lf 68725718605909) (lf 68727732019293))) (node (node (node (lf 11074084997) (lf 3457321) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 647240) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405487) (lf 125909316706469)) (node (node (lf 11879587985) (lf 3539301) (lf 11879587985) (lf 11879587985)) (lf 97318390292621) (lf 4899512329) (lf 13429720636300764741676)) (node (node (lf 10404368998033204142098) (lf 17046683655) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1466419) (lf 6241820693) (lf 2007267)) (node (node (lf 10625756950164884652048) (lf 126455917625396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 103916399648923) (lf 123709890863261) (lf 140204578693311))) (node (node (node (lf 1368199) (lf 3391797) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 15301640271) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588483047582) (lf 131407277777063)) (node (node (lf 46731190509573) (lf 3449251) (lf 46731190509573) (lf 46731190509573)) (lf 3288719403) (lf 1925315) (lf 69826438291503)) (node (node (lf 51129237069845) (lf 10469998620) (lf 51129237069845) (lf 51129237069845)) (lf 12550824083) (lf 999917328870719638) (lf 16443416757)) (node (node (lf 15101075617) (lf 16107618358) (lf 15101075617) (lf 15101075617)) (lf 68723839311931) (lf 140202833862871) (lf 141303352131776))) (node (node (node (lf 112710479093893) (lf 3408193) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104447385737) (lf 123159664394326) (lf 128104447385737) (lf 128104447385737)) (lf 1153027620231151776) (lf 7047258185)) (node (node (lf 99516339626117) (lf 11274616839) (lf 99516339626117) (lf 99516339626117)) (lf 12819226791) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 121508719730829) (lf 126455112319016) (lf 121508719730829) (lf 121508719730829)) (lf 9002857884217955877012) (lf 6376104027) (lf 16577781943)) (node (node (lf 29140078338083) (lf 13087801408) (lf 29140078338083) (lf 29140078338083)) (lf 68723570745373) (lf 123710025212065) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 15033172035) (lf 125906229469349) (lf 125906229469349)) (lf 35738356211759) (lf 15504007331)) (node (node (lf 3288473613) (lf 3211615) (lf 3288473613) (lf 3288473613)) (node (lf 837765199746654370) (lf 17046683772) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289221) (lf 16846282987)) (node (node (lf 10805747849) (lf 14228185172) (lf 10805747849) (lf 10805747849)) (lf 97318390276241) (lf 14430150867) (lf 9445818464107209818288)) (node (node (lf 12819095707) (lf 100067638165556) (lf 12819095707) (lf 12819095707)) (lf 1107986125593821334) (lf 68725987057693) (lf 14020088513050138345532))) (node (node (node (lf 13221601413) (lf 3260715) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 15033172040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 9003074085041039229092)) (node (node (lf 1204243) (lf 3178861) (lf 1204243) (lf 1204243)) (lf 130304007577765) (lf 745551) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 100066027552796) (lf 120407060603027) (lf 120407060603027)) (lf 3557187603) (lf 121510330785941) (lf 2023651)) (node (node (lf 123705863954589) (lf 102266795671606) (lf 123705863954589) (lf 123705863954589)) (lf 138001528610971) (lf 1008927827197264028) (lf 9445881521099734106302))) (node (node (node (lf 40133315338245) (lf 3522869) (lf 40133315338245) (lf 40133315338245)) (node (lf 57727112241189) (lf 1966287) (lf 57727112241189) (lf 57727112241189)) (lf 35738356162593) (lf 9076870068535266394310)) (node (node (lf 10537312403) (lf 3391869) (lf 10537312403) (lf 10537312403)) (lf 3154468903) (lf 6241755205) (lf 132507192090799)) (node (node (lf 85837127663781805736280084) (lf 100066832859176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1387141674136125476) (lf 9076798001593970114710) (lf 974935)) (node (node (lf 2617548835) (lf 13087752250) (lf 2617548835) (lf 2617548835)) (lf 33539064438813) (lf 140202699612319) (lf 3219847))) (node (node (node (lf 918828892453707908) (lf 3547567) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1044928033423917192) (lf 14362312790) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1597507) (lf 128108608659625)) (node (node (lf 7822230220957683957892) (lf 12080021511) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 1712335) (lf 132507192107185)) (node (node (lf 8117414157133615939724) (lf 98967589650476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 30239992635415) (lf 14967087323) (lf 2056315)) (node (node (lf 29139809902597) (lf 116561118134336) (lf 29139809902597) (lf 29139809902597)) (lf 103916399665325) (lf 1153045214564942032) (lf 3293455))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a86547866d1529 0x159c551c5711479 0x29dc2b48a3e954b 0x29aa554caa5154f) (w 0x7a555ca690ace 0x135c00f4aad81c2 0x2ac60f282a1155f 0x2ace340824b0501)) (q (w 0x2ad6106821d003d 0x19e4521824b12d1 0x6fc04d4ab78cda 0x1e3426d4ab9839e) (w 0xef41674abb8f16 0x23644264abd8806 0x2afe046830d0fee 0x1df2560c8e110ad))) (q (q (w 0xcb43904ac38cda 0x1e1c3cd4ac58a22 0x2b263f68858958f 0xa0414181e304b1) (w 0x2b3626c85c09597 0x131c3f088d51111 0x4041c44acf8016 0x21f63f9887c95a3)) (q (w 0x22d2569c33906c1 0x2b5e42d8ad59196 0x1f8c3f04ad98c5e 0x236c3fc47e18016) (w 0x2b6e005808d0fba 0x57c0368131025e 0x641164add82ca 0x23b44304adf801e)))) (q (q (q (w 0xe1c571c87515c3 0x22e647688b895cb 0x14a43a848af915e 0x2ba63ae877c95cf) (w 0x21dc46fc8e111bd 0x1192576c79d15d7 0x16cc26d4aef95d6 0x7941524af18b5a)) (q (w 0xd82579c2d3059e 0x2b244714af58676 0x2be6100835e95ef 0x18fa57dc6c30c7d) (w 0x2b2a57ec6c3044a 0x1114195809b00ce 0x2bfe195827a9597 0x2c060e281d90135))) (q (q (w 0xd7a581c1e904b1 0x2c1e1f98b05840a 0x2002584c1fb06bd 0xdda3f4c08d0fd2) (w 0x70423d480181f6 0x23343984b0b8656 0x2c3e33a8a42961b 0x1292588c1d50135)) (q (w 0x16943ce4b1389da 0x190c589863e962b 0x3c4070801f0c36 0x1d5448b8a1101ea) (w 0x38c29185469627 0x2c6647688dc962f 0x2c6e398879d119a 0x155258ec6a70f35))))) (q (q (q (q (w 0x1fcc42f4b1f8a3e 0x16dc2d784da9643 0xb4c05787229647 0x21d2592c6c3064e) (w 0x235c4324b2791da 0x1982595c8f11653 0xd2c00f4b2d8c2e 0x19fc3304b2f869a)) (q (w 0x235c4784b318c2e 0xdcc0748ab49667 0x23b44754b3586e2 0x21a63f98868966f) (w 0x23aa45dc8d71175 0x3a41b94b27964e 0x147c2ad4b39869a 0x22a645588a89677))) (q (q (w 0x11a2572cae508c5 0x16d42a34b3d95d6 0x2d065718388967f 0x131c3fc88db110d) (w 0x10b43d44b43811a 0x3d43a18372968b 0x2d260d0814a968f 0x201a5a5cae11061)) (q (w 0x2314415480791b2 0x4081823b101a 0x131a11dc0050006 0xad427085790d1e) (w 0x1fb440c884702ca 0x2d361f8835d10b2 0xc09c8287098d 0x203c0428081000e)))) (q (q (q (w 0x4cc1474b4f910e 0x192c3be4b51898a 0x87c13f464b8e62 0x2d563ab8a7296a7) (w 0x233432585510a39 0x168c15a88430fea 0x8c003800309c2 0xdfc1c180a3004e)) (q (w 0x204041805d0476 0x25a45a98a408aa3 0x210e19582808c97 0x192c4d1895d1372) (w 0x2d4e3be866b0c97 0x25a452086831489 0x2d66195871a96af 0x192a5a9c23316a5))) (q (q (w 0x1acc5a9464b96ae 0x21dc4248461056a 0x205c40d87eb0fde 0x8c02d855102ca) (w 0x28402f8027004a 0x8ec1c183810146 0xf7c040808300ba 0x2d4409c8b4f0752)) (q (w 0x2244415823d169a 0x1f94407883d110e 0x4404880d0fbe 0x8c00380050006) (w 0x2840428027004a 0x17411d837f0146 0x192a1d4c0810106 0x3d42a645518d66)))))) (q (q (q (q (q (w 0x2d545088a3b094e 0x169c32586251352 0x206c0b285930b46 0x154415a88490fde) (w 0x138415a455189ba 0x205c42286b382ca 0x206442386b2901b 0x15441ae88590fda)) (q (w 0x20343f5887708c2 0x204c462883e8aa3 0x15441ef8139051e 0x1400184bb097a) (w 0x94011805b0042 0x17c0418081004e 0xa3e05180a100ba 0x12ee50281d71505))) (q (q (w 0x192c25ec6b1148d 0x206c3f78849056a 0x242400f455182ca 0x235c459464b93be) (w 0x18cc406c8470d67 0x1694523482b856a 0x17c05080a30aa2 0x16c0118025004e)) (q (w 0x3322a8c05d0466 0x2ad41a6883f8a46 0x291419580f504f2 0x245c4b489f91476) (w 0x1544459c9a91422 0x174096805f00b6 0x7a2a8c1010466 0x19ac3be49df81c6)))) (q (q (q (w 0x29145ab884296a7 0x210e119896913f2 0x210c306866d0c61 0x1f7c45a8827047a) (w 0x2d3442d88870fde 0x1c002855106ba 0x94014802300b6 0x28402f8085004e)) (q (w 0x8ec1bf80010146 0x1546040808300ba 0x210e4d4821f1481 0x2d364b48b5704fe) (w 0x7a5aac51b0e61 0x2b0c5a64a199432 0x2d3c3ef8827047a 0x215c0b2835d0af2))) (q (q (w 0x118443b87eb102e 0x8c02d80050aa2 0x28402f8027004a 0x414783830146) (w 0x17411d838106fe 0xa3e11980810106 0x1441e8b51169d 0x16c45945518106)) (q (w 0x8cc096805d00be 0xa3c1f883eb0aca 0xc00083a9020a 0x190a147c0810202) (w 0x16c5a643a98e96 0x205e02e823300be 0x1182459c8db1079 0x86c13c4b4d87ce))))) (q (q (q (q (w 0x27e45208989063a 0x1fac43b8b4d169f 0x9402d836310ae 0x28c050805f004e) (w 0x8ec1bf83810466 0xa3c040808300ba 0x2b0443b4817902e 0xf9c5a6835d16a3)) (q (w 0x17c40b8968969b 0x704094481780ba 0x2d6e13c83170136 0x49a5aec98d11fa) (w 0x23f45ae8ab501c2 0x2d764c2897f130e 0x15b409481c31405 0xc444fe890d0136))) (q (q (w 0x26ca5afc279063a 0x268c2b6812903ae 0x2d765ae8b5f042e 0x8f414688b3104d) (w 0x14000860d0c1e 0x1e5c2d186b89167 0x41428d8b550a76 0x1f6c3ef88bf1012)) (q (w 0x1a3c146883b107a 0x233445a88970c66 0x21743fa87ef0fe2 0xc000885510b6) (w 0x9c0128029000a 0x20411d837f0706 0xe0e041805d1166 0x168e18e821704f1)))) (q (q (q (w 0x1ae64fc89a91312 0x146c3ef88090209 0x56c145853b107a 0x21dc44a846107aa) (w 0x22c445a87eb0fde 0xa400280030002 0xe0405180a1004a 0x204041805d0476)) (q (w 0x19b411e415b851e 0xa3441e87df104e 0xa2e31886330d1e 0xe0c1b18b5d02b6) (w 0xa402d80050002 0x40404e8027004a 0x20411d837f0466 0x17414788171166))) (q (q (w 0x22d4145415b8106 0x1ae41b1885b0fde 0xa402d80050002 0x8cc02f8027004a) (w 0x16041805d1166 0x85c3ab8b2f06e9 0x245c4d48a3b01ea 0x145a689891422)) (q (w 0x9c012802102b6 0xe0405180a100be 0x205c040823b06fe 0x25a4041805d051e) (w 0x482002c05d00be 0xc5c070809b0382 0x56e13f8281156a 0x245c4fc884316b5))))))) (q (q (q (q (q (q (w 0x235c423428b9472 0x18d440682b2851f 0xd3407083728567 0x19ac25e82b28707) (w 0x28e448b89f902b6 0xa2e14589a91422 0x2162159c0e9107d 0xfc41ae82b1051e)) (q (w 0x21dc4708844851f 0xa2c1f584610562 0x236c407428b851e 0xa2c5a7428f9012) (w 0x28c1c0837f000a 0x8cc04080830476 0x17c02e80a10202 0xa40128027013a))) (q (q (w 0x291225ec05b0046 0x18c43068a430d02 0x262418e82810cd6 0x216c3f788b513f2) (w 0xa2c35c84bd06c6 0x28c1c0837f000a 0x8cc04080830476 0x17c02e80a10202)) (q (w 0xa40128027013a 0x18fa25ec05b0046 0x1dc42ac46b98ea6 0x9e41908a448f2f) (w 0x16c4d48989042e 0xdfc5a6823300be 0x20c02e823b0702 0x9c05080a30102)))) (q (q (q (w 0x16c14584bd004a 0x9c01280290046 0x28c050805f013a 0xdfc1c082330202) (w 0x204041805d0476 0x232c40d4005800a 0x1522041c1651092 0x1d4c3a5861b13be)) (q (w 0xfd42cf81648477 0xdfe29085468517 0x17402f800512d1 0xe061a58370800b) (w 0x1ac42d280830569 0xe9c1c3408387ee 0x203431a43a78682 0xf1a25ec6b1056a))) (q (q (w 0x8341b847db8876 0x4e43b683a6901b 0x20244098103020a 0x154444587df0fca) (w 0x15e4270868f098e 0x211c0b282b50562 0x1fd43f688611032 0xfc41b3885510b2)) (q (w 0x8c00380030002 0x2140408027004a 0x1600280a30142 0x26a003c8e11161) (w 0x2c4c1ba42b1862e 0x704124809a874f 0x3d430681211486 0x20c3588a3b1056))))) (q (q (q (q (w 0x20e1fb89171472 0x29044218755074d 0x291c51c815b0106 0x20e50889171352) (w 0x20c33584bd16ad 0x26a45978a4707ee 0x245c4fc8989000a 0x8c02d80211422)) (q (w 0x27401380250052 0x28c050805d00be 0x1fcc40e40058202 0x56e3f7885a8107) (w 0xe9e18b82470501 0x26a25ec43d0731 0x1db617685518332 0x10f43f9c7430741))) (q (q (w 0x205e12384bd897a 0x1ea40dc4390135 0x207616482cb09ea 0x1d84415c339070d) (w 0x11043b987be9077 0xdbc0f48aac908b 0x85c2028b2f103a 0xd8a2d1c31d0b46)) (q (w 0x75c09448478672 0x291a424c56d147e 0x4a40eb8a3f0516 0xd8c42c87ed1032) (w 0x90c13c428b8672 0x484071801f0416 0x271c40b809b0382 0x26a44248a3b0516)))) (q (q (q (w 0x284451c89170b46 0x8c02d8021063a 0x17c04e8027004a 0x140a981010142) (w 0xa2e1208278800b 0x168e1218351073d 0x27e2424c24104f9 0x20fa002c05f000a)) (q (w 0x239244acab506d6 0x1cf41e348b19196 0x1e1c3ce48b3873a 0x2ab60e1809a93bf) (w 0x1e6a5a6c7611585 0x11a25a7c7810d62 0xf323f5c7eb10ee 0x2ab451f4b558f1e))) (q (q (w 0x28ec13f856d0482 0x38407a801f156a 0x28e45088129024e 0x118620b8460955b) (w 0x3d459a889506e9 0x2ab44d448958eae 0x17c04e805b0042 0x2cd602f89170202)) (q (w 0x7bc30d861f0d09 0x90413c831905d2 0x38404d801f156a 0x2cbc09481270386) (w 0x28ec2b68a3f0483 0x284451c8b2f112a 0x17c04e805b0042 0x245c59a812d0202)))))) (q (q (q (q (q (w 0x225602f89a900be 0x215a147c28f0205 0x9c3f5c3670fd6 0x22541f380a1004a) (w 0x9fa002c0050146 0x114c1ce48958496 0xc841414ab58ee6 0x8441bb4b2f842e)) (q (w 0x2d6e30b863c966b 0x174002805f12d1 0x2d763b0877c800b 0x2b0a5afc5d70ab9) (w 0xbcc04d4b618eba 0xd5c1aa801e96c7 0xc8410d828296cb 0xf941f4899a96cf))) (q (q (w 0xce4147813496d3 0x41b3836307a2 0x20401380250006 0x91c04d428f800a) (w 0x2db621a839c96d7 0x2dbe14081e30505 0x2dc622184450135 0x4dc2be85790a75)) (q (w 0x41440487df101e 0xa400180010aca 0x15f60028081004a 0x3bc09181cb1511) (w 0x4142b38a7312ae 0x4d440787df1012 0x43f583e907a2 0x9c012805b0006)))) (q (q (q (w 0x40405180a10102 0x1fc444b857d000a 0x291a147c28f10ba 0x17c4d447df87d2) (w 0x1f8c408428f851e 0x40c19d880b026a 0xc000884706c6 0x140408027004a)) (q (w 0x72407781208003 0x15f44fc89471476 0x442e87f1112e 0x14080805f00b6) (w 0x602f828f1352 0xe02f8005128d 0x16c00180ed024d 0x151a000c0010202))) (q (q (w 0x2b2440c40038e96 0xe62002c15d06ba 0x1ea2040c247088e 0xe72081c7f511d6) (w 0xc4404d41358896 0xf2c0cc8b6282bb 0x82c145428f878e 0x32404d801f0622)) (q (w 0x2db44c2428b832a 0x17243d4435d9302 0xa4c21b83c28afb 0xa2c50581c10136) (w 0x206a145c12716ca 0xf6c00247e3886e 0x1e3c54f47f18676 0x202614a83ca8feb))))) (q (q (q (q (w 0x20462eb87710f81 0x20664c283f31415 0x206e226844f0135 0x1faa44bca31003d) (w 0xa2c4c447df8fbe 0x141e783f507e2 0x26c40b89c70672 0x28e450881290382)) (q (w 0x1fc44f089f9122e 0xa2e2cd8a46800b 0x4a23f5cb5d138d 0x27e400289470392) (w 0x16c01089a90fbe 0x27401380250046 0x40405180a100be 0x1dcc1ce40018002))) (q (q (w 0x8e10f8374800b 0x15b451f82411559 0x9648b8a391422 0x9451d80f5024d) (w 0x17c04e805b0042 0xf12000c0010202 0x105c1d64025888e 0x221c26340278682)) (q (w 0x1f7e30d863e8483 0xa0a3f8c2f70501 0xa4c0124a318656 0x4ec22483c6804b) (w 0x1e72556c0250136 0xce44af4b638e5a 0x1e6c35382ce96e7 0x17c000896896eb)))) (q (q (q (w 0x10b41c4400180ba 0x235c449405d8ece 0x7240e58a0280bf 0x2dde56b835e9127) (w 0x1cb43d446318c62 0x1e241d54b798e52 0x1eb439287aa96f7 0x6842c585e48f57)) (q (w 0xbec17a83c48f5b 0x238a5bec6950de6 0x2bdc3cd4b7f91ae 0xcec1ee83651703) (w 0x2e0e3c0879a86cb 0x2e161e3858b0f8d 0xd7a5c3c60d0c5d 0x251a5c4c33b07a2))) (q (q (w 0xbbc04d4b8b8ae2 0x15bc4a34b8d816e 0x4442ac851f1296 0x2e462888606971f) (w 0x2e4e197831b0135 0x25643ac85d7171d 0x24fc3af894d0eb6 0x253a5c7c77d0ec2)) (q (w 0x1efa5c7cb8f1716 0x92c3304b958e8a 0x3cc2a44b978dc2 0x2e6e12586649733) (w 0x2e7635d86190c79 0x23725cfc3190135 0x23b442a4ba195c2 0x83c31f4ba391d6)))))))) (q (q (q (q (q (q (q (w 0x2e9e57b8b82974b 0x118a58ccb1910d5 0x7c41af4ba98846 0x2eb60d584649757) (w 0x2ebe3e781d70c11 0x15525d8c10d0135 0x197a5d9c5d10a4a 0x1f125dac6db0c3a)) (q (w 0x1c845c984450bb6 0x17fa5dbc6e10ede 0x1b0457884db0ba2 0x2ee639087230db6) (w 0x17645ddc10f0ab1 0xcb418c8bbd8136 0x253428f87751772 0x23d42b785691296))) (q (q (w 0x253c3358949128a 0x255433d893b1716 0x19cc4a9867712a2 0x12c25dccb8f128e) (w 0x2aec32f87bd0bae 0x180a5dfc6e10ede 0x2bc404d85d10386 0x2bc636d86e309b6)) (q (w 0x2bc433082491779 0x252c4a6851f0eea 0x142c288856f0ad2 0x25244a288f51772) (w 0x24ec5c5894f0cd6 0x254430b89550cf6 0x251c33989530cee 0x128c3214949971e)))) (q (q (q (w 0x1562578c7530442 0x38c08585470bea 0x1bec3304bb98a3e 0x7c10782450c7e) (w 0x1d4c3ba8af11772 0x15bc2b4894b129a 0x25444a986171292 0x19dc339893b12aa)) (q (w 0x2e2c4a789470cf6 0x251447a8b8f0cd6 0x89c109801e91eb 0x1f6446c8804928b) (w 0x26a06ec00b01ba 0xca423d4805816e 0x16140a5494983a6 0xfcc1af49518192))) (q (q (w 0x2b8e57184629717 0x19c45c7c23904cd 0x2f06395879a977b 0x159453d4bc38c5e) (w 0x2f163bb877914de 0x2f1e026804f0715 0xdbe1b7873b06f1 0xe1a1bcc67f04f5)) (q (w 0xe7a3b5c76b0472 0x70c5884bc98222 0x13b401c84a49623 0x88413f863f0c86) (w 0x19fc5d24bcb95e2 0xcec5844bcd8c2e 0x1cac3174bcf87b2 0x238c45a8bd18f3e))))) (q (q (q (q (w 0x216442d87ed0fde 0x2f4e0ce81508fdb 0x2f5617881e90549 0x10a611b8429070d) (w 0x227426387e51115 0x222e1e984628fcb 0xe6a44ec49d0c89 0x47413c4bd78486)) (q (w 0x2f6e33f863e97b3 0x2a625eec1110739 0x32c5e94bdf8eba 0x2f86088855a97a7) (w 0x131a5f1c0071065 0x1d844ed48899112 0x2a643408a9c97cb 0x2fa608a839e97cf))) (q (q (w 0xdc25f5c67d0c7d 0x235c41a4bed843e 0x2fbe08580cc906b 0x5423f7c7ef106d) (w 0x1cd42a14bf18342 0x3d41b94bf38e8e 0x2fde306865097eb 0x11925fcc7f90119)) (q (w 0x22c445a4bfb90ee 0xc8c189809a9163 0x12b62568654916b 0x20da5fec1cd0fc5) (w 0xf7457a415b82b6 0x2bd61008846906f 0x2fb25ffc3391715 0x18545674bed8eaa)))) (q (q (q (w 0x22c431746158c26 0x1cb4397879f1803 0x3ac06f801e9807 0x151439c854c980b) (w 0x1536203836e8a8b 0xdd4603c74f0a91 0x10541d14c098eae 0x30361eb8ac69817)) (q (w 0xdd24efc3dd13bd 0xe641ce826f0e66 0xe7417b8550981f 0xce41c54551873e) (w 0xcec1e883609823 0x2ef45f1862e9827 0xe8a5f1c60d0ce2 0x1a9c3d04c158466))) (q (q (w 0xd241ff8376982f 0x223644684c69833 0x306e50683e9153d 0x30764ac83e71419) (w 0x1e1c60fc59f0f39 0x157429285e49843 0x1b8432f4c238ab6 0x23544404c258ede)) (q (w 0x23643ec800a9103 0x1c40e38182984f 0x30ae3c087a89853 0x2e6e39987371735) (w 0x1982616c3950501 0x1ccc39b82490dc6 0x30c614a81ee985f 0x30ce10582950591)))))) (q (q (q (q (q (w 0x1e9261ac6a10541 0x2cce2e288591666 0x30de08085c50ab1 0x30e642c8b7f0f39) (w 0x11ea484c9090135 0x185c6124c3b8656 0x30fe61c8360987b 0x1b844b986751509)) (q (w 0x19ac39187190656 0x310e3e58a869883 0x4343e0857f0bc5 0xe6c1d087490222) (w 0x5d40904c458ee6 0x11dc1a782730822 0x4340e0839d08f6 0x252462282470136))) (q (q (w 0x16f2623c4410ee6 0x2a1a2dec5c3099a 0x16f40e4847b0656 0xab45ff45c38a56) (w 0x238c42a83ab0f3e 0x218446b88ed10de 0x484080838910ca 0xca4033847d02ea)) (q (w 0x11144f4809b0f0e 0x170c20a843b0886 0x311c4e887610672 0xfcc153859306b6) (w 0x7246218a55124e 0x2cb22e1c52b0b7a 0x2a1c54186e10cfa 0x8cc54286b10ede)))) (q (q (q (w 0x238c1c3876b0f3e 0x216447688d710c2 0x1e1c5e7876110aa 0x11044f489d10682) (w 0x21961f984150876 0x1f14596c1a50249 0x31045c78a84988f 0x2e3e17f87090dc2)) (q (w 0x1dc4620c56514ed 0x11ec5c98b8f188e 0x9925c7ca55124e 0x434119812100b6) (w 0x2e4c5c789d1188a 0x238c3cf86a7150e 0x216447088d71066 0x27a43c38bcf10ae))) (q (q (w 0x11dc17f83fd02ea 0x295449383f308f6 0x14ac2de81c91886 0x170c4b9886503f6) (w 0x7a2e1ca030b26 0xa0c5b7810b0442 0x215e19480670242 0x219612486ed0cc1)) (q (w 0x191e32387370c81 0x2e3e28284ff0e41 0x215c30b84b11849 0x1104221809b1596) (w 0x1a0c5c7847b088a 0x48242bc7cb0656 0x215c565c05500a6 0x1f2c195847d02ea))))) (q (q (q (q (w 0x2e3e4718c1690af 0x27e22e1c56d0b85 0x15bc4fc4c178cee 0x2b362678acc9887) (w 0x104404d81751595 0x11f421d8443088a 0x14442fd8acb88f6 0xcac3e4835b09fe)) (q (w 0x2aec2db8410988b 0x1cf43e14abb8f1e 0x19c05e47c38f8a 0x1c7c42b86ce8f8b) (w 0x2b2c28284d3142a 0x10442db81770f8a 0x75c23d847d0876 0x1f24621832b188a))) (q (q (w 0x134e2e182a706b6 0x5dc3e28a5f1595 0x11ec23e843b0822 0x4a242bc35b03ae) (w 0x26c50ac05500a6 0x2b2e30385030bb6 0x2b2a622ca2d09b5 0x75c42b8329062e)) (q (w 0x134c2e182a71412 0x311e27f851690af 0x5d42084c4989ca 0x252423e812b0876) (w 0x17ec624832900ce 0x215c50482a706b6 0x282242bc4d30b86 0x170c26988570f9a)))) (q (q (q (w 0x1144229809a89a7 0xac619482b090af 0xd3c1e680110541 0x1044566895101fe) (w 0x4ac0948175018e 0x176c1778acb0166 0x1dcc3e087bf0be6 0x1f340eb847708f6)) (q (w 0x2e4c5164acb8882 0xa9c1ad8abb1226 0x141428187c29577 0x1d241ce810d1576) (w 0x110423d84771596 0x14ac1ad87cd03ae 0x280255dc773054e 0x2aec6214acb8aca))) (q (q (w 0x19ec48b4abb8b86 0x176c3e14acd91f2 0xcbc5668b9316e2 0x312633587cd0e42) (w 0x31244b6867b1471 0x2b345b887c29893 0x312427f85110be6 0x2c3c4b44acd8f9a)) (q (w 0x2b34370856f161f 0x19ec3398976959b 0x2c8c49d4b0f961e 0x16dc26d4c4992ce) (w 0x1e3c1fe83c70282 0xcdc4e2893f0876 0x2f3c5848bff137e 0x31261f98c4903f6))))))) (q (q (q (q (q (q (w 0xd9c1b081fb16e5 0x2dce1f98c4901b2 0x2d7a624c56f12d1 0x15940808a3d0ee2) (w 0xce411c84b30716 0x271c5218a110ec2 0x2184624856f122e 0x1b745b9885511da)) (q (w 0x1d1c3de4b5f8a0a 0x1dc42eb855516e7 0x28442598565147a 0x312e2b78a39122e) (w 0x271c626c3391611 0x17cc3e14c4f92d2 0x2d7c6254c518e32 0x142c5df4b5f8f9a))) (q (q (w 0x15c2458501176e 0x19f430b8661184a 0x2ede370876f0f9a 0x2efe10281fb12e9) (w 0x15bc52086b10fd9 0xd7a625c3f317fe 0x1ac4629cc030fda 0x2edc5df8c4b13a6)) (q (w 0xfcc566859316be 0x2d7e1fe893e959b 0x310c55d84d31599 0x15bc52244d38b86) (w 0x26a269c4d30b87 0x2f7a55dc43f087a 0x15fc2aa4acd8eb6 0x68c04d4bb78b02)))) (q (q (q (w 0x105436987a697bf 0x7240eb85bc9897 0x30e63c08c3898ab 0x48262bc2470735) (w 0x14443e24c598212 0x10fc208809b02ee 0xcac0eb8435087a 0xe6c0868b6a82ef)) (q (w 0x15bc5244b6b873a 0x19ac119827a98b7 0x2ffc3be838703e2 0x5dc20a89c70672) (w 0x31543e7847d08f6 0x15b451c8917147e 0x14ac1ad832b0ade 0x23b4430875b054e))) (q (q (w 0x23a443f885f11ba 0x164c1f987810f3a 0xfcc2b78c4e82ef 0xd9c067812490c3) (w 0x28f462a81fb0222 0x14ac2b7856512d2 0xe43214c4f87e6 0x5dc627886098bb)) (q (w 0x1e74474887f10be 0xfcc2c98c5b0f02 0x2186088855882ef 0x134c2e181771885) (w 0x86c30b864082ef 0x313e085855889a7 0x1d40b68b650795 0x2ef40ad836282db))))) (q (q (q (q (w 0x2b4620a8ad086c7 0x11e25b2c1530b81 0x31861fd8c5f8876 0x1c7a254c4890951) (w 0x1c40bc4c638d8a 0x1d7c3b089ce98cb 0x160c2c283c698cf 0x2dfe5bf89de98d3)) (q (w 0x1daa620c56d1881 0x13c42dd4c6b8672 0x2f963ad8be498db 0xf0e1e487490785) (w 0xf263708b951849 0x1ff25cac56d150d 0x30140bc47fd918a 0x4ec1e18295056e))) (q (q (w 0x16c0914c058136 0x132426885c098df 0x13463c0879c8993 0x155e2ab87410ab9) (w 0x217c47a80d9106d 0x15764ef88e910fe 0x30fe1fa80d9187d 0x1162638c6e70f7d)) (q (w 0x2042639c0930122 0x191a63ac7cd0876 0x207a63bc6c30436 0x28fa63cc7f711b2) (w 0x23263dc56f0ada 0x1b8438d4c7998f2 0x30d43df4c7d8f96 0xf0c1e3874306aa)))) (q (q (q (w 0xc6c3e58b930276 0x31fe3c7843b07fa 0x1e44167840302d9 0x29120b6cb23052e) (w 0x2c8c48b816d0d7a 0x5b62b78a391422 0xc4c19187e31809 0x284448b8a3902da)) (q (w 0x29220b6c3fb0ade 0x30fc3bf878118ea 0x31542c9816d128e 0x159451e83390a56) (w 0x2f4c091416d8ade 0x1d401c8179180b 0x290435f8641094a 0x7c4398860b0c52))) (q (q (w 0xd7c33580cf0a62 0x233442f877d106e 0x102459188ed10fe 0x237447485b70b5e) (w 0x1e1c1ee89df0aba 0x28e4508816d13c2 0x164c3b083390ade 0x14ac6218c5518f6)) (q (w 0x14c62b789c682db 0x7ac3a8416d82da 0x317a0f6c1ed03d7 0x2622314c3fd18fe) (w 0x5dc0b686418ade 0x2c8e361864682db 0x1c7a62fc201151d 0x1efa63ac4e509e2)))))) (q (q (q (q (q (w 0x2dfc42c4c7f8dba 0x1e4414b83c496ff 0x3202641c34f1903 0x321e1a78c858806) (w 0x1024644c7cf08f9 0x2422645c5c303a2 0x297c55d490993c6 0x5ac09249e3942a)) (q (w 0x155a646c10d0352 0x323404d4c8f8222 0x74423b85f5142a 0xc4c19189e314be) (w 0x7442048c8b064a 0x28560b68c7b1886 0x1574645c56f13c1 0x14c07f8120991b))) (q (q (w 0x324600a8055001a 0x32362c984351919 0x1f3c649c55d13dd 0x3234239847b07f6) (w 0x14ac2de859318aa 0x13c427982ce991b 0x160c2bf87c0992b 0x49400880fe992f)) (q (w 0xe640a1877704aa 0xfec1a788b3073a 0x324a459c10d1922 0x324404d88b30b26) (w 0xc9419189e30992 0x323418e831318aa 0xe72264c35b0a56 0x310a459c779022e)))) (q (q (q (w 0x13260b68a150992 0x20f409b80090519 0x2343fc88db101e 0x1a4c170818f0af6) (w 0x2dec1d687a71856 0x2374476886b11d6 0x1d6c19d83dd13be 0x26744c1809d0f02)) (q (w 0x105422084351576 0x263447e898b11f6 0x1fe62b689928013 0x2662407c10d0249) (w 0x14ac62a880f1726 0x11dc0ba88fd131a 0x242958c5508f6 0x2662004c59302a6))) (q (q (w 0x243fc880f8f9e 0x13cc01d807e8013 0x1fe603387c50256 0x20f621a855d1305) (w 0xdec3bc811106b9 0x15944c8435d869e 0x315423b841106ba 0x2441e852b06b6)) (q (w 0x5dc0b684c9130a 0x242de880f0b26 0x5dc0b684c9130a 0x231441040098a56) (w 0xef4164416d90a2 0x19820bbc40302fe 0x23021aec5590e96 0x131c36c888711b6))))) (q (q (q (q (w 0x203e28886088993 0x14a608385290199 0xf1241ec7910789 0xc5404d4851852a) (w 0x23b45864887864e 0x23ae38487c29183 0x40a47dc31f0135 0x22fc35b41038b8a)) (q (w 0x131e263888511b2 0x8243ec88d91049 0x1cbc31746b78016 0x22163a286608fb3) (w 0x1db245fc61b03dd 0x135c364476d816e 0x11f438884e7003e 0x135e3e28c330436))) (q (q (w 0x2d744a286791505 0x26164e88a2112e6 0x28b433c8945151d 0x1c40bb89790efa) (w 0x262c3e7880e9317 0x2af426b856d130a 0x5dc0bf80df01d6 0x1f8c5f280711852)) (q (w 0x21aa0bbc4090876 0x203e42a84d791da 0x1e1c1ee8837075a 0x262e4e889e90672) (w 0x15b44c587cd0c05 0x37c09681510b16 0x30a422c817f019e 0x1024049809100e2)))) (q (q (q (w 0x11624f1c177082a 0x5fc167819f05e6 0xb244a286c8942b 0xbcc26684d909aa) (w 0x67c064845902a2 0x28560bf8183142a 0x2f9417b8b5304f5 0x69c28b8600961b)) (q (w 0xb1458685178136 0x2902586ca1500f2 0x277c29687310c4e 0x235c46688e30efa) (w 0x215442c856f11da 0xcec3c3883706ca 0xb2c0f8821b13de 0x1e45f2851705e6))) (q (q (w 0x31ec3e78b0d142a 0x5dc4f18b7108fa 0x203c1af43658812 0xcec3c383dd075a) (w 0xbcc16581f113de 0x5f4096819f08b2 0x1f3c5868365019e 0x1054204847d18f6)) (q (w 0xd964f18b7102ee 0xb2a28bc6790ef9 0x21ac4c283ab050a 0x21540be88ed01be) (w 0xce44c58837025a 0x26164f483dd13a2 0xeb4438c87f10e1 0x262e4ef812d11d2))))))))) (q (q (q (q (q (q (q (q (w 0xf74067853702fa 0x235c471879a942b 0x20dc4c288590d4e 0xce43c083dd142a) (w 0x15b44e88a8b13d2 0x2dc40bb84150812 0x24621836513c6 0x217c50a883686cb)) (q (w 0xf743cd88e910fe 0x322c42fc33b0f0e 0x5dc20a84090d4e 0x180c0818a48930b) (w 0x1e1c41b856f10aa 0x322c19d8787142a 0x40e5f284150f9e 0x5dc4f18b7113de))) (q (q (w 0x28b44a24b0d8812 0x1cc406f8627151e 0xa14296817d0596 0xeac3be89df025a) (w 0x21ac46688e3075a 0x215442c88ed11ae 0xf743c3833b106e 0xcec3c38a1510be)) (q (w 0xd944c28103161a 0x5dc4f18b7117ca 0x310c2048009082a 0x5de36986528207) (w 0x2a3a1b2c67916b9 0x40c23946538cf2 0x27ba081cc430812 0x1a9c63d87cf10be)))) (q (q (q (w 0x37c0a884d915e6 0x2aec0388c2902fe 0x105421a843d087e 0x24081847d08e6) (w 0x2952081cc430812 0x13fc281856d0c02 0xb2a081c0090206 0x217e14288598d4e)) (q (w 0x2a435c06304f1 0x92417e47dd8fba 0x1dcc3c787c6919b 0x25163e58c6091db) (w 0x1f34543498598b6 0x26142b68a9d18c2 0x169461f49859886 0x1ff63fe808c93c7))) (q (q (w 0x1e0419c89e3128d 0x26142b789c70ade 0x10d423949858206 0x261662183fb130a) (w 0x28563e685d70c05 0x23d42d2855d13c1 0x19cc4f0455d8ade 0x11043e5847a95e7)) (q (w 0x40c4c2855c961b 0x157628187ac8207 0x30d23d6c16b12a1 0x122c259495185ea) (w 0x1bde28286f68967 0x178a258c48b0961 0x140c2f345e38a06 0x188e24786228bcf))))) (q (q (q (q (w 0x1bca37ac5050de9 0x141437746f38a0a 0x129e24484a68ddf 0x2aaa2f2c5030bc9) (w 0x15c12c49859882 0x94e02b825284b3 0x952378c5050de1 0x15c12b425580ae)) (q (w 0x2aae1788b0284af 0x144a08cc0550231 0x13fc28a451389fe 0x1a6029806889ff) (w 0x2ce2252c4890949 0x14145c645158eae 0x23b622588ec9607 0x2bf259cc681185d))) (q (q (w 0x1340824afd8eaa 0x13de27b8508820b 0x126a028c051095d 0x13ec2e6449b8902) (w 0x142627d85ce895f 0x14722e6c4fd0db1 0x13c11e451d890a 0x8fe027823e847b)) (q (w 0x2d9a2e7c677156d 0xd0402e46d98d06 0x2061a7808080bb 0x2e1a012c34f0049) (w 0x19fc2694ab78cda 0x21963b7886489a7 0x8ea4a2c3251289 0x1e4c5c2423b891e)))) (q (q (q (w 0x2df62828b7c96cf 0x132230ac4870c29 0xd3c55644c989fa 0x2e160098bca955b) (w 0x2b72314c9450c51 0x1bec379494587be 0x2a3d9c7b30d2a 0x1fec046400b8fce)) (q (w 0x1fde3fb808c8fcf 0x2a2046c7ff0119 0x224428e40a99006 0x1fee46787308a3b) (w 0x1cc23ffc8d10e61 0x232c45e473191a6 0x2a645580a89007 0x1fea436c8e110d9))) (q (q (w 0x235c3ff47fb91c2 0x212e43f884a8fff 0x1fda41cc87f1071 0x236c3ee47f791b2) (w 0x90646d82408fbb 0x220a28ec8db0a39 0x2354405487f91aa 0x20a646a88289017)) (q (w 0x228a441c8c51185 0x22944114891914a 0x2e452800a9047 0x2052046c8a50119) (w 0x21cc417481590e6 0x123e247801e905f 0x7a244c489003d 0x123400f44cb8996)))))) (q (q (q (q (q (w 0x11fe23f801e891b 0x7a245c48b003d 0x243c00f44d589aa 0x228e509801e90e7) (w 0x7a452ca11003d 0x259c00f48ab930e 0x230e51a801e917b 0x7a462ca25003d)) (q (w 0x287400f48cb9452 0x23464d3801e919f 0x7a469c9f7003d 0x288400f48d5938a) (w 0x7e516801e91af 0x136a00dc01b09b5 0x7426d40138026 0x136e48984da803b))) (q (q (w 0x14627c848300a1 0x12c2259c5010965 0x15c55544b18a02 0x1ece17d87b291b3) (w 0x122a23fc91108fd 0x124439448b80b2 0x21ce48c88a28093 0x229226dc91b09b5)) (q (w 0x23f445548a3922e 0x22ae47c88bc914b 0x231245ec9391185 0x24bc46548c39256) (w 0x232e49188ce918b 0x2342467c91f1431 0x243446948d19202 0x235648288d491a7)))) (q (q (q (w 0x235a44bc935112d 0x24cc00f48d7924e 0x236e2018aac803f 0x8ba314c7cb0c51) (w 0x1af4361801d0026 0x822470c2cf0592 0x1f8441288890d5e 0xfc03d4209984e)) (q (w 0x23e6244854a904b 0x23f639d874f06aa 0x4c480c01b119d 0x24365268295052e) (w 0x199a0a4c14909a9 0xe22331c6630e7e 0x1d3c2a5490f8672 0x1d1c2a449118e76))) (q (q (w 0xd541e549138e6a 0x26c09d83c29233 0x50c066491b8fc6 0x50e1ab8523020e) (w 0x246a48fc7530c89 0x24ae1fd83130646 0x2f23edc78f0fb5 0x1e3c1e2493380c6)) (q (w 0x261e1a7844b12cf 0x269e09d84490785 0x5263c98149078d 0x1d6c566824f1179) (w 0x13c4276854a938b 0xcf419f87e093ef 0xaf415d80469423 0xaf60718bee8577))))) (q (q (q (q (w 0x284e1ab835509a9 0x28661a7844b16a9 0x28763a986190ea1 0x155c2ac87750965) (w 0x28963c985909443 0x243c1b08ac110c5 0x15c452a4a298672 0x1e441e34a2d9472)) (q (w 0x31a42dc813d0036 0x320400d4a3586ae 0x1f3c23c4a5586ae 0x20f400e4aab864a) (w 0xa5412a4aad852a 0xe7439e8777078a 0x11ca56ec34f0732 0x43456e4b55863a))) (q (q (w 0x2d542398313116a 0x26a56ec43507f6 0x50c090808100ce 0x1802040c0e30212) (w 0xa5c3c6090f6a 0x187435240038e6e 0x4040924b8d8dce 0x1c8a5e5c2330716)) (q (w 0x18225f7c5110f92 0x151a613c5110f92 0xb22617c7350e8e 0x46261ac40300e2) (w 0x25ca61fc19d0196 0xe1a620ca830cf2 0x2441984c558ece 0xf541f589828663)))) (q (q (q (w 0x18fc27684a498c3 0xf4c4a04c818c86 0x132249ecc61127a 0x744804c61850e) (w 0x322e59b87a69203 0x2292445c3051115 0xa32646c01b003a 0x2e349800b1082)) (q (w 0x32461a5821106e1 0x2c22649c5c50c05 0x234a64cc8771582 0x326e00e801b0026) (w 0x7400d801311a1 0x32360098c8c993b 0x1ae183806b0569 0x264215ac7650af9))) (q (q (w 0xad2183ca7903fa 0x6c46a457d8f12 0x1d964e5801d0026 0x327264fc1fd0c5d) (w 0x107415a49ad935a 0x109c3f342b58f12 0x2d442324c9d884a 0x328e5a884629943)) (q (w 0x304e609841d1941 0x24024fec9fd1935 0x20a411f49018026 0x326e20a8472847f) (w 0x2e4a650c87708c5 0x2c9c2324ca5887e 0x7400d88aa964f 0x10743d44ca78026))))))) (q (q (q (q (q (q (w 0x304e1e88c129953 0x1982655c22306dd 0x25b46534cad8da6 0x121424388c092db) (w 0x13f427d87a4994f 0x6240c587a8995f 0x32ce44f84ae9963 0x32d6246848f0ea1)) (q (w 0x222a65bc34706e5 0x105460a488b883a 0x32e607b864a982b 0x7d43174cbb81ca) (w 0x32f6508888883eb 0x267a65fc4150f7d 0x297c6224cc18ec2 0x330e393877c988b))) (q (q (w 0x225a480ca4d1201 0x298c00e80130036 0x33163aa8a9094c7 0x1912663c67b148d) (w 0x329423b4cc98c36 0x14943a84ca588fa 0x7d630881f49997 0x235a308c34d11a9)) (q (w 0x33364a780e501ee 0x16a2002c4410009 0x1f2454945a98fca 0xc3a3f2ca8f1506) (w 0x10b43d3430f90a6 0xf5c1ee89a2999f 0xd341a58cb899a3 0x198265cc37106de)))) (q (q (q (w 0x334e3bb861f049e 0x3356181842508c5 0x1ef266bc3250205 0x10a266cc6dd0f16) (w 0x183c31644298682 0x6160c283ac99b7 0x33763c383e31629 0x337e07b80e5119d)) (q (w 0x12bc2e688831141 0x106c0c2846499c3 0x11f41918b70830b 0x17146154ce388ee) (w 0x183e3078c9e99cb 0x2922673c61715f9 0x185c5874ce98eb6 0x338a675c66b15fa))) (q (q (w 0x20544464ce3880a 0xeac1d6868f026e 0x33b617c8252826f 0x11f264fc6b1193d) (w 0xd7a677c325080a 0x23943cd4cf195ee 0x239664f86b115aa 0x192c65d834d06e5)) (q (w 0x250465c82230422 0xfb41f789a11306 0x1efa65dc3cf07d2 0x2cf43d04cf38dd6) (w 0x1cdc3a58548967b 0x112c3b98c7e99eb 0x306267bc7910f92 0x318a67cc75701ea))))) (q (q (q (q (w 0x1f72193c3270a1e 0x1222287c343068a 0xe7a3eec35106a6 0x1aac3074c63868e) (w 0xe741288bb08c1f 0x30ba355cabb0736 0x180a5d8c91309d6 0x182267dc5ad0ba6)) (q (w 0x129a67ec5b30a16 0x150c67fc5470086 0x16d407785469a03 0x34163a7873b1a07) (w 0x146028887f1111 0xe2243fc34f16d9 0x2e7a5b6c3390846 0x7a41504b9f865a))) (q (q (w 0xd5c09e83c68543 0x21461aa88509a0f 0xa82684cd07112e 0xf5c65d42a185e2) (w 0xfa41eb89a09977 0x10840d784649a17 0x343e3ff88e29a1b 0x34464df878713b1)) (q (w 0x151a689c4a30911 0x17145104d158e9e 0x185c3324d178202 0xd341a58d129a33) (w 0x2aba689c3751812 0x192a68dc213044e 0x191a325c21d041a 0x230442a4d1d89d6)))) (q (q (q (w 0x2be619c8af89a3f 0x1292690c1b30be1 0xe40934d23808a 0x1d42692c0f30a92) (w 0x147c2a14d278c3a 0x147c07a85469a53 0x348e691863c9a57 0x308c3a781a71165)) (q (w 0x12a2611c5570ab6 0x93c1d144a989d6 0x118a696c3510eee 0x3d46044d2f87da) (w 0x2e0c2118aee9a63 0x34d62c9879c9a67 0x34de01c804504fd 0x34e601a804104fd))) (q (q (w 0x343420f81b51685 0xd7a69dc46308d2 0x1e7212ec38704ba 0x34fe2ca8d3d8f0a) (w 0x35060e480ef0249 0x2c84434825d08c5 0x131a12ec33910fa 0x2c2427086d50aee)) (q (w 0x1e743d38c2b15f2 0x23a44798ac10f36 0xfa4415825d10c6 0x108c3b387810672) (w 0x2cac1c64d438472 0xbdc1294d458f4e 0xf2461286670c3e 0x138c25243c98dc2)))))) (q (q (q (q (q (w 0x18f431f8723044e 0x2b6a333c3250d86 0x27aa11ac237046a 0xc324c1c9830d62) (w 0x1e0c3c28b430d6a 0x1fdc426879d0f42 0x1e0c356879a95b7 0x1674446830d1a8f)) (q (w 0x1fdc4268adb0b2a 0x167620f84210fd2 0xd7a3fbc3210e35 0x19d43be484d8672) (w 0x1efa6a4c75d15b7 0x1b843b787bd034e 0x175c3e487bc9a97 0x353e2b889e09a9b))) (q (q (w 0x27a42eb81110f2d 0x1d7c4f3851f1a9e 0x1d6c4f98761137e 0x19f461e4d4f8efa) (w 0x250410f8cb8987b 0xf3c1f983f71342 0x1d4c27784a49283 0x134c31f82d3007e)) (q (w 0x32e630b86c30436 0xfcc4a087551341 0x5e4279807c9283 0x6f404d44f382fa) (w 0x354e33b89e09aa3 0x355636d861d0cc1 0xa926a8c1cd1aa1 0xa9616982c90d7a)))) (q (q (q (w 0x18d2673c67d19cd 0x3441b04d578402 0xe7c3a787969ab3 0x92c3bb839a9ab7) (w 0x353e6a789e49abb 0x1f9a6afc7710aa9 0x19dc3be4d619052 0x4ac0cb81269ac7)) (q (w 0x359e08681289acb 0x35a637684430f7d 0x34f2355c7770d55 0x278c6a74d3d8b32) (w 0x1df4394877d0e4a 0x35a26a7c9f11aa6 0x30045a74d538ede 0x4443bc8b3a9ad3))) (q (q (w 0x26c08683a09ad7 0xe8619483171576 0x1e6a6b6c7470a95 0x20023c1c7830d52) (w 0x32d26b7c7570816 0x6c00984db06b2 0x26040fd895e9ae3 0x35c600e8d709303)) (q (w 0xe021efc3df0759 0x157a1c0c755042a 0x140c282877116e6 0x1dc4665455f8a02) (w 0xbdc0f74b738f1a 0x1e4c5314ccb85e6 0x6560ca88049ae7 0x2016129877704a9))))) (q (q (q (q (w 0x1e7a1ccc7f30731 0x2b0446f835f0e5a 0x83c24586648f3f 0x2fa23f9c6170442) (w 0x1e0460f4be986a6 0xfd41f38a0a9aeb 0x23ee17688fa9aef 0x35e613d80b304fd)) (q (w 0x8be0078019045d 0x25c26bdc3510915 0x15864b789730ac2 0x4a22cdc59b0f39) (w 0x4a26bec125006a 0x93c1cf4d7f80d2 0x1b6c3344d8186a2 0x1e343e04d838c3a))) (q (q (w 0x222414487e69b0b 0x3ac03b817a8513 0x44e089839c9b0f 0x362628285030f79) (w 0xdba089c1130135 0x2aec0894d8b8816 0x1b943df411386a6 0x12226c7c4431b1b)) (q (w 0x36462a3854301d2 0xbf623982fd1aa1 0x2d3a6c9c407196d 0x10041b94d9587da) (w 0x15f6216857c9b2f 0x22f2406c34b1019 0xa0a6ccc20d043a 0x92c1cf4d9b8442)))) (q (q (q (w 0x3e43a5854a9b3b 0xd445eb4d9f95e2 0x368610c828297af 0xa02031c31f00c6) (w 0xe6a6d1c27b006e 0xcca6d2c24708a2 0xe7a199c27b1af2 0x129a6d3c05500ae)) (q (w 0x36a62a4854709d6 0x18b4458c8b10f41 0x15242a384910b26 0x16e42d880129b57) (w 0x128c6cf86191b5b 0x8742464d9f95e2 0x1d3c1ba4daf841a 0x5e26d8c5231b5e))) (q (q (w 0x110c6a84db380de 0x1efa6dac47d08ea 0x13fa6dbc78f0896 0x1c6c39084e70172) (w 0xe7c0d1839a9b73 0x19bc30684ac9b77 0x100c09e8180895b 0x187c12286609b7b)) (q (w 0xbac30b82589b7f 0x34e402182830c86 0x155201ac011006a 0x22cc04d4dc18e9e) (w 0x16425848b39576 0x346633f8d188963 0x1462e485c700a1 0x34622e4c21910d5)))))))) (q (q (q (q (q (q (q (w 0x18fa435c24b0eee 0x18ba6e1c73f0e66 0x311a337c60d0cde 0x1ccc6814c4789c6) (w 0x6c45e4d038e82 0x726e2ca67003a 0x1e826e3c5ad0b66 0xa5c1e54dc995ee)) (q (w 0x373605880689b97 0xdd26e7cd650231 0x374e0788dd1843a 0x375614182eb04b1) (w 0x32026ebc83904cd 0x2eaa6ecc7330e7e 0x56c1af4bab9582 0x75c0e58c1c82b7))) (q (q (w 0x376e2bf85e6983b 0x37126eec2930789 0x1a926e2ca670026 0x1cf439f82f305f6) (w 0x12ce02c84b29bbf 0x35ca412c4ef1049 0x38c0a14d738f22 0x26364c68c8c8287)) (q (w 0x337a5c6c78b1719 0x1de45f44c8d81f6 0x27164e28be497d3 0x2faa15ec5270579) (w 0x1de45f04beb8c2e 0x337e3b88d4c97c3 0x363a6a6c7731b49 0xc7c2e44d8f8f96)))) (q (q (q (w 0x23f61ab88fc8b93 0x25020a4ca130291 0xf8c610494187c2 0x367e3a98d9e9843) (w 0x15423f9c67f0fe5 0xd5455645519b4e 0x246e1fe891a955b 0x3422689c7531a25)) (q (w 0x1dbc1e44d098806 0x32e633e8cb88793 0x3642089c0150225 0x13ec0284d918eae) (w 0x8d6027823480a3 0x1b4222ec45d0b39 0x32e22cec6cb099e 0x120c02846cb8642))) (q (q (w 0x20600a808080a3 0x1ccc3a180ed06e5 0x1b4603381208907 0x32e63a98cf50c79) (w 0x1a92512c1411449 0x369614b86bd0db6 0x298a6f0c1410301 0x32b26f1c6c50d7a)) (q (w 0x1b9438d4cad8466 0x2db63b38b6c9bcb 0x36b62a38dad1b51 0xd5430f820b1861) (w 0x379e63c81b69863 0x37a636086bb14c5 0x7ce0ff81f30fc1 0x1d920ffc0ed1b2d))))) (q (q (q (q (w 0x152c0c0879109de 0x4f46838a350292 0x88c46a80150a46 0x3ec1bb89cb0422) (w 0x52620087570692 0x175c51ac527189d 0xbb40598bde989f 0x2f7e029847d08ee)) (q (w 0xdc557834b06e5 0x14c1b785150eae 0x37ae2b689cc9b2f 0x37b60e6806f0305) (w 0xb2241ec69b1079 0x244ec4def8526 0x16c43b24df188b6 0x1aec31f4df38b72))) (q (q (w 0x24663c889189beb 0x27326f8cdf11399 0x116c0048df781de 0x37e6076899f13b2) (w 0x341c1e2829d11a9 0x37f62b889c69bf7 0x38062da8dff93a2 0x37c263fc78b18fd)) (q (w 0xf403e4df19c02 0x38060cf836f02f2 0x11f423b832f16e1 0x235401e81789c07) (w 0xdcc28a834b02a2 0xdca702c75706de 0x38263ab8e078692 0x37c44cf875706e5)))) (q (q (q (w 0x6740bc4e0b9bf2 0x365c702803d0242 0xd2c1a688d506de 0x37cc0e48e091c16) (w 0x37c44cf8df90b62 0x1e926cbc9d11bd6 0x1842173c7a905ce 0x6f45c946118696)) (q (w 0x36d63e58db51c06 0x32266cb81d11911 0xc941978e0108ed 0x32244e589051726) (w 0x1f3c0e88df90b6e 0x32266f8899f1b2e 0xcc0be819d0245 0x27320cecc890306))) (q (q (w 0x27446cbc56d0a8a 0x60c01f8df18f9e 0x180c4e84df39912 0x1f8c0a8858b1b2e) (w 0x6745c98df308f2 0x272c03e800f007e 0x32240be8183120a 0x67610a837680fb)) (q (w 0x272c5c98df108f9 0x37c423b4d97920a 0x1f42778d97033e 0x1f6644818302fa) (w 0x365e4e8856d1bed 0x37ce23e8df18f9e 0x3bc6fbc5311399 0x2f943be407d80fa)))))) (q (q (q (q (q (w 0x2b244718b4e9bf3 0x1f41978df29c03 0x1d943c88dfa9be7 0xab43cd4dfb8282) (w 0x60c055812a855b 0x1f66448df300fa 0x1d926f9cad5156d 0x4fc39b87350d4a)) (q (w 0x26c46a837305f6 0xae410882c50c22 0x153403c8075033e 0x24144e5818302fa) (w 0x36d42398c7301da 0x1f419289051396 0xa145ba413f9912 0xc940bf812d075e))) (q (q (w 0x2b24471885509ae 0x365c64987a88573 0x10545b889db17ca 0xae40388df108f2) (w 0x33c41b8855166e 0x344419289051396 0x4fc4cf83dd0676 0x26fc644807d13b2)) (q (w 0x1e6c0f888588573 0xbcc56488dd06be 0xeb404d886f09ae 0xf7419d8415033e) (w 0x24144e58473025a 0x4fc4cf8d11064a 0x60c03889bf13b2 0x322415c817d00fa)))) (q (q (q (w 0x1b1435e8764827f 0x1c40bf8abd0282 0x322448289cb0fc6 0xae609f807d064a) (w 0xf0a1d7c0ef0305 0x39c0b488d5052a 0x23f46fd416980ea 0x1e403a816902fa)) (q (w 0x241408189cd075e 0x267c0a48dea82d3 0xae455589d102d2 0x1f419289d9027e) (w 0x1f60e48c8908b6 0x4fe39084e70e35 0x24420a4c78f1b1d 0x1d246c741698946))) (q (q (w 0x216621b83c28573 0x275a47ec43b12cd 0x284c404407d80fa 0x202620181410f26) (w 0xd8206ac0d51421 0x259e56088df16c6 0x2be2555c42d18a9 0x15225bac46316a2)) (q (w 0x115a0b5c54302d6 0x19c454a4c739256 0x31ca644c979151e 0x1b1c00e4c7385da) (w 0x34461088d6e9927 0x238616786c511c1 0x2464665819f0135 0x30d403c801d0c42))))) (q (q (q (q (w 0x100c1aa820b1866 0xa5400b80111012 0xbec16286a49adf 0x67c46d84571996) (w 0x206c31089190f22 0x1e4038801d0fc6 0x44404840306aa 0x2dd2162c295002e)) (q (w 0x26cc4e88a0307d2 0x115e5448a8312e6 0x725bac6bf1925 0x100c0bf89190b72) (w 0xa5400b80111012 0x84c363889c9927 0x221c6b788e0913b 0xb1400b80111012))) (q (q (w 0x100c1e283cb033e 0x2a5a665c355052a 0x25ec4ec8a9117c6 0x118c3cf88769b2f) (w 0x2f8c4db479f87d2 0x1e7c4da899f12ba 0x2dd4168479f9b2e 0x350c4eb4b758426)) (q (w 0x26e45158a09152a 0x2a6c6a1ca5d153a 0x6640e3809b088e 0x71c40d4d9792f2) (w 0x35bc4708bfd1b2e 0xb141aa8d110eda 0x5c0088809052a 0x2b343be4bfd8806)))) (q (q (q (w 0x275a6cbcc891adf 0x112c6448db596ba 0x352454a4deb9b2e 0xa545ba8dea9be3) (w 0x332c00b80111012 0x100c5fe8c93077e 0x37ae1aa8d11058a 0x317e4bc8c5f1371)) (q (w 0x67c6f588fb1865 0x100c00b8bfd1926 0x1e3c6b748fb858a 0x19d420188fb10a2) (w 0x2ff428b8a8c97fb 0x2ab444e878f159a 0x1d1400b80111012 0x100c47d88510e6a))) (q (q (w 0x30cc18f815c97fb 0x221c4bc415d802e 0x37ee47089789bd7 0x5745fe83551a22) (w 0x1e414a83c30276 0x4440488fb155a 0x5746f58403002e 0xf0c03c813b17fa)) (q (w 0x202420188fb155a 0x23ee14a80170022 0x4440482951bf5 0xd546888403002e) (w 0xf0c3b68c9297fb 0xa545fe8deb0276 0x30c25fec403002e 0xb145564c31848a))))))) (q (q (q (q (q (q (w 0x44404840300f2 0x1a2433042c5802e 0x2702581c73d1606 0x194c3be4dfb87d2) (w 0x221c58183ae9c0b 0xebe20183c30276 0xb3c581c4ed02d5 0x1cd41e18c31075e)) (q (w 0x2ab42dc88510e8e 0xb145ba88fb0c3e 0x5c0088809052a 0xd944ec43af8806) (w 0x2c0c1684e0b9522 0x1cd43a383af03c6 0xa544288aad0786 0x100c00b80111012))) (q (q (w 0xe1c4eb43af858a 0x1c317872f0e4e 0x99c418883315c2 0x26e454786790402) (w 0x1a9c649819f110e 0xb2416882ff0eda 0x2dd411981e3049e 0x5c0088809052a)) (q (w 0x2ff41aa8d110806 0x105447d8c31058a 0x221c54d4b03875e 0xb143b68c93033e) (w 0x118a706c017075e 0x2a741f4878115da 0x72576ca091372 0x164c2dc8aed171a)))) (q (q (q (w 0x383420a80ef0306 0x1db4649819f110e 0x202417f892b057e 0x344420180170022) (w 0x2c0c0f783af058a 0xd5414a88fb0c3e 0x2a744c38db4857f 0x1d6c3be43af8ca6)) (q (w 0x238432983af15db 0x2ff41aa8d11057e 0xb145ba88fb1862 0x5c0088809052a) (w 0x269c70542bf8806 0x82c4bd8a9b110e 0xb145ba82d1059e 0x5c0088809052a))) (q (q (w 0x378c54d48fb8806 0x5c008880911f6 0x2ef45a58c6a91f7 0x2d2e61b87a89607) (w 0x2ff63c8878f0de5 0x31ca61bc4f102fd 0x202400e8aad171a 0x100c16780170022)) (q (w 0x29c25c6c295058a 0xafc0e88b95972a 0xb14164821111c2 0x202414a892b1862) (w 0x31ce20180170022 0x29b2649c8ef0f4d 0x2d72688c96f0cf2 0x25e4705c9d70ca6))))) (q (q (q (q (w 0x8444708e0d96ea 0x24ac61882c50592 0x5c0088809052a 0x5c6398add0806) (w 0x1ddc127839a98e7 0x1ddc34486649c1f 0x84461888e116ea 0xd5430f824f03de)) (q (w 0x100c00b80111012 0x34b2708c295058a 0x2df45fe82fb0222 0x3844258868919a6) (w 0xb145ba82cf11c2 0x30c400b80111012 0x7bc1088403130e 0xd5414a861f049e))) (q (q (w 0x2a743ad8e0496fb 0x20241628b75130e 0x5c5be88870022 0x37ac2018295134e) (w 0x5c14a89a716fa 0x25e25becc310806 0x2eac1684bfd9862 0x25f45d486c510ee)) (q (w 0x1e443c782ff003a 0xce45fe8ccb11c2 0x23ec4b1895f07d2 0x202414a82c506b6) (w 0x2df420180170022 0xd9a5d5cc731862 0x27fa5fec3e91946 0x33c5fe8ca38012)))) (q (q (q (w 0x1db40f8817902fe 0x1b141e182d1082a 0xbfc443801d0276 0x100c66588e10f22) (w 0xa5400b80111012 0xd6c47d82bf058a 0x2f0a5fecc731862 0x216c5648ad511c6)) (q (w 0x2eac5fe8e0a9c0b 0x20241628b7516fa 0x100c14a80170022 0x7bc17583349757) (w 0x1ca41c243358592 0x3b41b74385871a 0x57435e8e0c871b 0x202400e89190276))) (q (q (w 0xa5416280170022 0x93c6f84bfd8806 0x1af40f7897917fa 0x188448c813b02ba) (w 0xb140f88355003a 0x100c0088809052a 0x1e8c6b74bfd802e 0x194c4dc83af1756)) (q (w 0x202414a82c516ea 0xebe20180170022 0x20cc0038cc30c5d 0x7bc17f823304ce) (w 0x194c1d782110592 0xd54547897917fa 0x4ec0ae862116ea 0x100c16282951232)))))) (q (q (q (q (w 0x202400e86bd0d4e 0x25e21d7c0170022 0xebc167888702ba 0x7448c813b058a) (w 0x100c00b80111012 0x2df45c64bfd852a 0x202400e89190276 0xa5420180170022)) (q (w 0x2c0c4dc4b8d875e 0x2c0e54a89d7151e 0x2ff45c686f5130e 0x84417f888705da) (w 0xb4416786a503e2 0x1e4420a813b075e 0x7455686211232 0x202414a82c516ea))) (q (q (w 0xebe20180170022 0x14212bc2eb04ad 0x2cdc32a87a90ad6 0x8e45de88311172) (w 0x1463b1860d0ce2 0x15ae1f489671941 0x26d44de86a900a1 0x15ac4db899f135e)) (q (w 0xd8a028c25b0f3e 0x281450389c10672 0x33c22b80511346 0x5fc0bc85930b6e) (w 0x332c3bf878f077e 0x2dd40f882111606 0x444048295058a 0x137447d82bf0806)))) (q (q (q (w 0xbfc20a825b075e 0x2f8a028c0170eda 0x2a544eb80ed18be 0x13c43628183151e) (w 0x1db402882d10d4e 0xa541628b7505fe 0x100c00b80111012 0x382a028c25b075e)) (q (w 0xb145ba82cf0d8a 0x5c0088809052a 0x350a1b1c3af0806 0x4ec0f788870422) (w 0x21441e187450f1e 0x96c1b1825700a2 0xa542018355002e 0x1b144bc405191f6))) (q (q (w 0x5746f58257859e 0xa5416283c30276 0x1441d78403002e 0xa54619825686c7) (w 0xefe5a88ad284af 0x33c4ae83e908c6 0x4ec16881790422 0x257c4bc88870d8a)) (w 0x1db417f841512c6 0x23ec1d7805104ae 0xd8c20182c5052a 0x457802e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,124809335447700),(2,1148524020133937302),(3,3416421),(4,995364242830393397),(5,2251510887994791519974630409420804),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,131952268165252),(17,9003042531802678108308),(18,9224218816401341014189),(19,94905178138069340432818202),(26,604184865318231756453801271429),(36,89070240825351),(40,4665464298171409017717144870428713),(46,1396185707433091094),(47,3449173),(49,1044930232648343685),(52,92368641532036),(53,742796666782169733297973993489),(62,869298094390616118),(64,64382900795311118863302803),(65,3547421),(70,14942214005766452543494),(84,129660245848911147956273160),(106,119988322805688494993874950),(110,207993875130472236912331505668),(129,435807185773713844138603446325),(130,1252047977422446610),(137,74356538834153407654289552),(140,963870386419851410),(154,9408947465916824043670),(155,234973840395912376422046390803157348393671558875545618),(159,9445818464106941358256),(161,117110539018387),(164,9408947495604309156015),(173,1337602078235050020),(174,510088122598960060052230357132),(180,8449599694786998206597),(181,9002970490152766644379),(182,2498849),(187,108207678930658481849253926),(194,792376530320781445275872280607),(202,7600855791170697257094),(206,73752924452054386326397076),(245,75566940623001156505100451),(246,9224480056517621768355),(249,119988322805682997972582406),(250,13134568226422339739683),(255,1098981125563760797),(260,11419197076555677939049360733958707010131013451780),(279,1026919682362613907),(282,1582191373794258791636246970105860),(285,8449631219985530536068),(286,10847144907794660253730),(287,14647174191377277050914),(288,14499618272979467206722),(297,819750800968704162),(298,1035923583082487970),(299,507612242520402812500337328168),(300,1035927981531652258),(302,1072091739731173935371474346025),(324,65798611401359282513404559324264660998),(325,53332555767880),(327,5071112489035516588560464538108038),(336,128654404575399),(338,4888526236156368524870305942093964),(342,114852565098880341893275685),(344,7600927850414539522182),(345,7859128224799693914259),(346,14093884482798926438459),(348,9408947495604309090479),(349,71636086715060426458071173),(350,968391029819654291),(351,7859240819739455676573),(354,7600900826617349382285),(371,14093884496544902397999),(382,39548711528881885540352572892803997830),(387,8412679162495584509989),(391,14905257468874591666192),(403,9445818464105129156753),(408,8855234388183685071007),(409,594281343638853625652685619364),(410,2676397070988656737957670847037383774584307852),(430,609138438975003869461639118998),(433,4665464298171519720704533738053789),(434,6778445865),(439,103366241058964),(444,8523427183136846692516),(447,1098999270056042644),(448,125906699329699),(449,134153036538003),(450,1396149973036613654),(454,103366241058973),(460,104465886920854),(464,609128766129384717154684027014),(467,8560158545546373832840),(468,9003056068992054100132),(471,7600977395508267212957),(479,1445688469426184212),(481,855787295844155546),(484,633902378027490739006675009704),(495,777463219196379063835288641562),(532,11437512782895236112425),(555,4665464298171409017717145206022301),(558,4237311745022750506392440503135045280143114246),(560,96716463916148333144834080),(575,89070240825411),(577,135802303979677),(580,887298196832829572),(581,109412279795844),(582,950348591616016516),(583,1022406185653944452),(589,11953868503918762827780),(594,116561924366468),(595,125358017388676),(596,1026942225304035460),(598,108203214751036999385817126),(599,12913153249393756520478),(600,1753287),(601,1884359),(605,1026909232438181952),(606,869295345141858454),(611,269902968788186869195566759980),(612,33551602663466231138893870),(613,923326993851793540),(616,1711437685778513980),(617,8707903660212067082409),(618,986377388634980484),(619,3383611),(621,128657491853447),(633,465517444485211665817465389188),(635,1513262256791060552),(639,123159329734800),(644,12913288357382577635358),(647,14499438109751106387972),(649,131956429430988),(650,117110606307475),(651,7919673385),(654,14499546213186808733714),(660,8080475632439965941907),(664,12214509622),(674,120960574849172),(678,869294244891959444),(680,74356538789114661729124496),(683,122060220711062),(686,139653010940059),(687,1153061706769490070),(688,1008923978503618600),(702,14093884482798926389303),(717,14020088513049400090684),(718,131957302001836),(721,1107986124989816982),(724,2150173130585465956269840052797468),(734,123160135106716),(737,1966165),(740,779215655408902277),(742,1648378493627318318),(743,100616521982053),(753,1008928926708973726),(754,1144037465621479582),(755,1144036915530088606),(775,13134563722822712401961),(776,819754649997312054),(778,255045572327589054522597621764),(785,1053968771944571042),(788,631422265417103577517823074438),(792,257522057164172482776318492708),(800,11543420972),(803,1062977070777794724),(805,6863004039872313966650),(809,131956697014313),(817,1071984270166769830),(819,5192901046120339846584829820281005),(823,13134568225872584187940),(853,69823067010598548517552262),(857,3449189),(859,2028404381750012634529708617285636),(860,8707908163813708046500),(869,8892371100948625727657),(872,761196308023378065),(876,1085493415888887944),(887,1144046262788374758),(888,1080995317913796782),(889,1144046262788374702),(891,1144045712696983726),(920,15938536383717355175986),(946,1053962173263822902),(949,11437445230550093021225),(950,927846538478362758),(961,1711436585059000380),(971,1148539965200285846),(981,1720444884026638398),(982,121506639339669),(985,141303285129407),(993,1153061708313116862),(994,7674638261117061832844),(1004,13134568226422339821604),(1005,9408708775686597656730),(1006,887309743919513732),(1007,9003074085041038721187),(1008,14647012050793696116740),(1009,7600927858112328761478),(1010,1157550457016320096),(1011,14610172612439680614406),(1012,15089787958356128956422),(1013,12214665288),(1014,765084727195193116863389728804),(1015,3481897),(1016,8560149534498828394632),(1017,74357461333478982599090322),(1018,138001259675772),(1019,77380144857966264442003625),(1020,547232368000786668223638765713),(1021,15385134061506068627506),(1022,14794640053176776130566),(1023,15532708014095745040434),(1024,73752334156244027620753565),(1025,3481959),(1026,1112484776747786402),(1027,3186967),(1028,66195588485396870957416580),(1029,3252503),(1030,1098981675319500963),(1031,2580789),(1032,9445881521098324631742),(1034,3350811),(1035,869295345141883030),(1036,864785690750591029),(1037,9408767324131020636294),(1038,465518653890705178656339263620),(1041,3318049),(1042,108312365498509),(1044,3252519),(1045,11437512784544503603238),(1047,3350823),(1050,3449129),(1051,1387177408666705940),(1052,3547433),(1053,1396149973036736550),(1054,8744815141316982169778),(1055,7859114700806403817619),(1057,761199053446381620),(1058,9445881521099196866743),(1059,1387138925356941332),(1060,70124191579785292424700040),(1061,3547437),(1062,1387141674270367780),(1064,9224227824150619988131),(1067,9408767324130752200838),(1068,7121289991997915218074),(1071,6936768500367971164203),(1072,1108007568553951415),(1074,9408884439714182324393),(1076,3547447),(1077,1040457421293019305),(1078,3416379),(1080,3547451),(1081,89070240825423),(1086,3547457),(1087,1107991623756079254),(1088,3252549),(1089,3285359),(1090,9261373541367982907558),(1091,8892258482369632387206),(1092,14610298737421724516418),(1093,11806488200064876781609),(1094,15053020595190753755202),(1096,3318111),(1097,88521222914112),(1098,8560329682331811217544),(1099,89070240825468),(1102,73752924623208766164541603),(1105,89070240825416),(1106,774708206148550700),(1108,3514721),(1109,756693807639068712),(1111,2941285),(1112,1607853793696514108),(1113,532376483693691140661029503110),(1114,7600927850414807957638),(1116,3383655),(1117,3449191),(1118,1144003375592931454),(1119,8449410519962276364451),(1120,15237560108916392214578),(1121,1026909785281298532),(1122,1035916984536039526),(1125,963859390498111574),(1126,71939609518613187676946601),(1127,954852191243370580),(1128,810737003167514676),(1129,864780198695960640),(1130,819744202422255670),(1131,1008895386771816544),(1132,126456052408487),(1133,619032286222306828269533659270),(1135,3416445),(1136,40047415448402309076098764210397577356),(1138,309521885896220999688657412137),(1141,77380661380303429066801329),(1142,1148548761762881719),(1146,1277980),(1148,4949452701291341407418559786696836),(1150,9408708775686597656746),(1152,1053962173800874068),(1156,837765198806908986),(1158,65894279507321682803384404),(1159,11437512784544503603222),(1160,990909029164671124),(1161,138003005079700),(1165,510089633756239082487679156358),(1167,8707894651364685938852),(1173,510089633756252594936701231238),(1177,62870636635070970534658181),(1182,837764099160416317),(1184,8449446548206787207213),(1186,25942680003081725013854013281011702741382419578886),(1188,1153027620230996113),(1192,131403183644834),(1203,15385147558008749203476),(1206,1053962173263708200),(1216,6715389554328785559589),(1217,8412553061708635938874),(1218,15034138836),(1219,1148521271623344298),(1221,3144083010451462239192467322085426),(1222,1053962173263740972),(1235,6936818045461833441437),(1238,1053962173263806516),(1250,1144006124372000887),(1263,1711436584052023349),(1265,4612235504314728464413),(1275,9003078578194030895252),(1278,1053962173263904832),(1288,14647012061241271173124),(1289,986391134744920196),(1290,9408852908468738728096),(1292,1148520721598988442),(1294,75566940582470409327886514),(1296,999917328870326406),(1298,8191345281055680061597),(1300,35665599345142918407176212),(1302,1835215),(1304,8892375584755768656008),(1306,135254830145683),(1322,539804124335263322627856769171),(1329,128657491853436),(1360,131956832239721),(1361,14362091606),(1362,1753185),(1363,15034138720),(1364,1835222),(1365,11437553315291882471462),(1367,1058434982672908420),(1368,52594619603403980974112900),(1369,8892371075659052949640),(1370,1148518522240098454),(1371,1603340847884836900),(1372,8301962670360853979270),(1373,7600927858112060326022),(1374,584365431650461100515561529484),(1375,193133457167108237248782532614),(1376,3416373),(1377,7919689829),(1378,77380144857964064948953233),(1379,1711436585125773371),(1380,3449141),(1381,117660629770304),(1382,17047535735),(1383,2150158270771006118228631549427716),(1384,11437841596249796960306),(1385,1387141674270367764),(1386,3481957),(1387,2924853),(1388,11400574283493642354724),(1389,7919689769),(1390,62266800995639601627660422),(1391,1026915284316102803),(1392,3383607),(1393,1400655222401368112),(1394,292173496603584993957834522662),(1395,75566940623001157109170323),(1396,852071),(1397,3121473),(1398,1040488),(1399,1715907196317302816),(1400,8560320698775009304709),(1401,102261628657722),(1402,11363649243207575085076),(1403,3121461),(1404,11363649245956488470569),(1405,73753367372096930460311716),(1406,8892375604550803300525),(1407,8892375584755768672420),(1408,8301962680807086891142),(1410,11363649245956354228269),(1411,11363757354887399489581),(1412,11363464594523139973161),(1413,9445818439365110866079),(1414,9408924951217222058144),(1415,15436415081),(1416,1013423177534283910),(1417,8560320674032709181512),(1418,14020088513048594579485),(1419,134155184283795),(1420,3121467),(1421,309521886412716319656584380466),(1422,1711498158918287420),(1423,1108007568553976006),(1424,3547445),(1425,8892375604548789969060),(1426,633898146455067160037731631249),(1427,1724914395572043808),(1428,3449143),(1429,3137847),(1430,122606285217940),(1431,8892375578158967365768),(1432,9076870067985375895718),(1433,11401092210096583131246),(1434,73751411787513495148585108),(1435,3383679),(1436,1103514415360499881),(1437,1108003720128938134),(1438,37782916774043986845630496),(1439,9003024534998502056084),(1440,11843341154166113714198),(1441,2150158270771006118235229424582662),(1442,115457101795695840444506167),(1443,1112523262674829493),(1444,1004422574141300882),(1445,7748489600081777517864607317213207),(1446,6913040439),(1447,14020097521898190503981),(1448,2629941),(1449,1908854),(1450,7121298999746791547040),(1451,128099816112168),(1452,77380144857966264442167465),(1453,9003074085041173471428),(1454,852023),(1455,7121294495598011400220),(1456,843877),(1457,1711436584052031539),(1458,995415378645057565),(1459,631423777755086811763161129138),(1460,94562362564661),(1461,609128766018704253262182350982),(1462,11437553318590417379350),(1463,1044931881915932808),(1464,9408767325230800699526),(1465,9408938480160462266546),(1466,567042432050778493411266945164),(1467,1607818055877279780),(1468,1720444882952634419),(1469,94905362591999278646181930),(1470,69823066983576950417940637),(1471,1391681010508718133),(1472,1391681012522385468),(1473,1711437685778645052),(1474,73753035317191151713566853),(1475,9408852908468268949664),(1476,1387144423317872676),(1477,11363757328498919055396),(1479,1891642144012861500),(1480,9445818456959444320401),(1481,8892258491165993844870),(1482,16107962580),(1483,631423777865825845543112728745),(1484,1098995421161226373),(1485,9039949558238112309417),(1486,9003096604688644874436),(1487,8892258482369363951750),(1488,3121463),(1489,3137845),(1490,73753182904656193364762787),(1491,1391682112235339836),(1492,11806488200064943972400),(1493,69823066983571452188663861),(1494,1441240395807178812),(1495,1085491220020068545),(1496,138003005153428),(1497,1108009218089869510),(1498,9076883580983483097286),(1499,1108007019066613958),(1500,77682560807326208140943507),(1501,1108007568553951391),(1503,1026913077574344741),(1504,1711436585126092860),(1505,940942028867007175288410308644),(1506,135803914608742),(1507,1396180759362289671),(1508,1108003718115508390),(1509,93697912953311692188999730),(1510,9003074084491282948259),(1511,1387141124380270633),(1512,7708197100478522779962659396091940),(1513,119859250946199),(1514,128655344099495),(1515,1107989974220087459),(1516,6494015113553260060823),(1517,73753182900152593737392292),(1518,1108003718585311410),(1519,77378853383192728430633097),(1520,118211594469559),(1522,17047142519),(1523,1144042409799172198),(1524,118209782268051),(1525,9003096605238333579428),(1526,1031427680909017257),(1527,77077913394053208400593041),(1528,1004422576154566802),(1529,138003474981060),(1530,1098995419684708530),(1531,108203214782563847118823494),(1532,14462598659850004201478),(1533,1873533183275270176),(1535,11363757329598632009764),(1536,14056905430107817787428),(1537,309517654655852345188011106340),(1538,8043618173639388725384),(1539,1098995420221563028),(1540,959374484917485716),(1541,9076622340864584368191),(1542,1711436585125814331),(1543,470472529963214962081739735177),(1544,11437512780696078565398),(1545,4685765761137155244052),(1546,9076622340863509913639),(1547,105560163524672),(1548,9002853380617992962196),(1549,1144019866924589109),(1550,9371959387879752835125),(1551,14020088513049399885853),(1552,1711436584387567645),(1553,628947897159989211547750031510),(1554,9408924972660920434886),(1555,9408924968811890999441),(1556,8117414164280441471121),(1557,14093884498194169839678),(1558,70124745018140149356355720),(1559,138003474981012),(1560,1040434329870999715),(1561,56826413396899792099238028),(1562,56523776100114064710279313),(1563,71636418824001700930732172),(1564,1391682112235208764),(1565,9445818439365110866080),(1566,1148550411634647238),(1567,117659959255191),(1568,1026943871617933408),(1569,12885598272),(1570,131957100593356),(1571,131955422699664),(1572,11274985512),(1573,14094388937636923261046),(1574,11363464595622852927529),(1575,1148553160010948755),(1576,5192928280801425517408258914754750),(1577,309517654655852345188011122724),(1578,11437553316941149913126),(1579,9076653868811560542377),(1580,824246702672339080),(1581,17046683733),(1582,73753035317191151377784965),(1583,1080989266975457317),(1584,2251600032976984778332598683672619),(1585,1107986125795147926),(1586,56825896815999337094086801),(1587,14362787959),(1588,8154447273364238590130),(1589,11437445230550093045801),(1590,1067476271821963476),(1591,87970997764105),(1592,77380661420849021597835454),(1593,69823067010600747205419165),(1594,9445818464106203160752),(1595,8892375604548789969065),(1596,10662569380665836568582),(1597,1835093),(1598,77077913394053208803385520),(1599,9445881518900375281854),(1600,73753035317191154599231620),(1601,8670825501939333521581),(1602,8670825501388973645981),(1603,8670825501389309190301),(1604,1080990369708310633),(1605,15237582629114894729278),(1606,815240603533221972),(1607,122060220711095),(1608,1098981675319533731),(1609,15348263093557152038974),(1610,8154384221869138354346),(1611,9445881518899032973502),(1612,11843079940439588315177),(1613,869298093987987519),(1614,119688341966159519812812806),(1615,107599010100150317097525289),(1617,8154415749262129758261),(1618,633898145495674338618920665222),(1619,1860053724232704050),(1620,115457101795695840444555323),(1621,846776247359012997),(1622,9076843046387409870887),(1623,1720444884832141391),(1624,14093884496544901898271),(1625,14462679751585358856222),(1626,619044377583409274917980520580),(1627,1098981675453816980),(1628,8707908163812835491988),(1629,1098980572048924733),(1630,2150158270771006118239079124484100),(1631,9445881521099734106175),(1632,100067638698036),(1634,134702322122852),(1635,8322359337),(1636,9003074083389556687011),(1638,8264956585624875040796),(1639,115457101795695841518247991),(1640,864790092890742843),(1641,1071984270166646947),(1642,11806488200064943906857),(1643,4888538611627161988944772733599797),(1644,9445881518900375281886),(1645,13134568228071808999492),(1646,1711436583582261277),(1647,9408965510005838848215),(1648,2251609940124814520603068091187230),(1649,633902376736042985972070350982),(1650,14094316844858378993726),(1651,1085494519158710445),(1652,17046626376),(1653,8892362067360085246057),(1654,1076460377775333538),(1655,9445818439364506919072),(1656,1715904446934171684),(1657,77380661420849021597499567),(1658,124808865546388),(1659,9408924974309784903863),(1660,959369537115234468),(1661,9445881507354026614944),(1662,9445818456958840709280),(1663,73752887702699021317013701),(1664,9003038049645876625612),(1665,135804787269789),(1666,123709353779357),(1667,9224227824150619857043),(1668,75564874330930581660008572),(1669,837768495126552637),(1670,11806353092076122857503),(1671,14056968488198980911154),(1672,1026937274548166740),(1673,8449568151996413935750),(1674,1098999269653110932),(1675,968389377598939159),(1676,9076838541686392299686),(1677,8671001134076987064454),(1678,8707908163813372436644),(1679,11400637341584805478450),(1680,106389051217826614904102941),(1681,604186074354943536047022768293),(1682,1098995421160849541),(1683,75566940623006105717063858),(1684,1098999269787607236),(1685,1098999269787607221),(1686,1040435979809480854),(1687,11806479192865823391789),(1688,117111143178404),(1689,38388006945207401595723808),(1690,1711489362825265212),(1691,1044943426788049029),(1692,1044928033423794309),(1693,3568263527607189239452275158109090302256349190),(1694,1711436583984922653),(1695,1711436584387829820),(1696,117110941655190),(1698,314473646569911867457222787094),(1699,1711436585058664493),(1700,843817),(1701,9445881521099398504607),(1702,1148518522240229545),(1703,837725059920863261),(1704,7600927848764735201414),(1705,9445881521098727104687),(1706,9076883580983483097254),(1707,107598382910851808959569961),(1708,11363464594523139842067),(1709,77078097798434202045431958),(1710,1040435979809603753),(1711,1148539965200285894),(1712,10883930309550351187974),(1713,7919673417),(1714,10671521928),(1715,100616052662408),(1716,2576175537318417996189787459264548),(1717,118211795796151),(1718,9261364524271848161428),(1720,41543364945226588714589561438342660276),(1721,138002401026172),(1722,14020097521897922068509),(1723,105557210341405),(1724,1044928033423917201),(1725,896316943174353028),(1726,10738647173),(1727,756692708395974788),(1728,1108012514208407702),(1729,9076883580983415718054),(1730,9445881518899100082366),(1731,8117490718327281238149),(1732,1153061709118619855),(1733,815246651317002388),(1734,77380661420849022000152751),(1735,9408965512754818982063),(1736,66498779337635443300679812),(1737,9002880403315805626516),(1738,14020097521898190544941),(1739,1144046262184345768),(1740,9371761233896812986494),(1741,8560320671284265549957),(1742,9076838516396282683542),(1743,70126147105814232777859205),(1744,8560081978854747472005),(1745,1044931881915957381),(1746,75566756115030772616224941),(1747,135252212596871),(1748,9003038045797384093828),(1749,40545774544665063296724337208698093628),(1750,604185469744387709752225013908),(1751,7785341243557791547526),(1752,73752334259826818446164102),(1753,56825417187140972093513861),(1754,16107618408),(1755,9445881518900173562039),(1756,77380144857964064881901729),(1757,1107986125593821343),(1758,66497819940297229112336524),(1759,9076870068535265927331),(1760,1108007568553853107),(1761,1112518865903722660),(1762,1144042962843959422),(1763,8634089657922559262883),(1764,1391681011582730300),(1765,75566534542408513138040986),(1766,92369782382724),(1767,7896026201702930727048),(1768,9002826357370692731013),(1769,1098977826827477125),(1770,574473698178420331718269747336),(1771,15975348768584749072420),(1772,9113736533434378256516),(1773,1144036915731415198),(1774,75564874335441879278411949),(1775,1112518866104737967),(1776,66499000599488434212601996),(1777,1085497816955330684),(1778,77380661380311127191584943),(1779,237708063293524588113074192390),(1780,1085497817693896828),(1782,66498041368780108037496965),(1783,56826413396900891879309452),(1785,1914089222173401124),(1786,73753367385609378811625636),(1787,14228570166),(1788,17047142504),(1789,7084369448160220069941),(1790,12214607926),(1791,15033876534),(1792,11400659863431434174509),(1793,633902378027373624524971180166),(1794,93394131737694472273100836),(1795,1098981675722252436),(1796,959370087273767060),(1799,1040435979809603747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480637,get4 s2480637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x574168813b186d 0x95c3b684570416 0xa54162805106c6 0x1461d78403002e) (w 0x24ac16481e305f9 0xa5420182c5002e 0x29bc24a8a4284af 0x2b8456a8c6b0c6a)) (q (w 0x26e457a885510b6 0x275c4bc8c89151e 0x1f8c0e68183019e 0x8443778257082a) (w 0x325435386c503e2 0x23f461982cf0592 0x2dd41aa80511256 0x444048295058a))) (q (q (w 0x133c15f8403002e 0x2dd46cb4051875e 0x261c00b80111012 0xa5402889a702ba) (w 0xb3a0aec403058a 0x269c0ae88870d8a 0xa5416283af00a2 0x36d2028c403002e)) (q (w 0x57610882d10d8a 0xebc0ae8b5d133d 0x2df42018295058a 0x60a0aec0511756) (w 0x19e44ae425781da 0x2dc12b42fd936a 0xb4427886c5066a 0x57417e82110592)))) (q (q (q (w 0xa541628b7506aa 0x100c00b80111012 0x31cc618861f075e 0x2b92028c0511756) (w 0x21b4431415d8466 0x29342b78a3884af 0x2ea45758b82858b 0xcd63b98d8885fb)) (q (w 0x31521b1cdf310b5 0x344a1d7c3390846 0xc245a1445781ea 0xe2e060838a89bb) (w 0xbf22b5c3e91705 0x2bb2310c30507da 0x1d7c3be46ef8cf2 0x1e7e15386ce8deb))) (q (q (w 0x157c3a283950cd1 0x272c52887c3066a 0x1d843af8a6714b6 0x14143ac875b0eba) (w 0x364a19ac5010a06 0x1d5c6c9450581da 0x1dd458f455f81f6 0x2d4a280c5010a06)) (q (w 0xd0455545038ec2 0x20c610b836e9013 0x299a47dc66b15d9 0xcd63ad83350f92) (w 0x24663aa82251831 0xe7a4c3c77917b9 0x19d45ae49a78212 0x29361a383749397))))) (q (q (q (q (w 0x296c533c6730ef9 0x28e42b48a510a02 0x28b41628a5f066a 0xcd60f48252858b) (w 0xdba280c0ed0a99 0x148c246454d81e2 0x28e62c984d0945b 0x294603a80eb0305)) (q (w 0xd9a52dc341070d 0x3d465b40d581aa 0x20063ab880094bf 0x602555c5a70f41) (w 0x1532556c0f700ea 0x7245aa4ae5843a 0x2c0e1f88ad295eb 0x2dd63bc834f17b9))) (q (q (w 0xf4c5c6c41708c5 0x2eae1e8846487a7 0x2eaa5dec34f073d 0x16c45314bab883a) (w 0x29cc5eec9570b72 0x1ca40ad826a97c7 0x2ff63a9854682b7 0x30ce30e87911b49)) (q (w 0x1d4261bcc3906bd 0x2ec1404c398b12 0x10c2a34c55816a 0xe42534c6b8a86) (w 0x32263f9837898e7 0x35dc4ab83e91285 0x325624f85449287 0x2da440c4ca181f2)))) (q (q (q (w 0x15762ae85589033 0x281a661cdfb13b1 0xd7a665ca9707d2 0xb1455c4ad995b2) (w 0x26e162809a9573 0x236a3f1c2c50fc5 0xb1414748db858a 0x2c061628b00851f)) (q (w 0x2e4a588c2c51621 0xb142a84b93858a 0x221e16288868aa3 0x18a25b5c2c516d5) (w 0xb145b84629858a 0x206e162881a96e3 0x1db242bc2c510ad 0xb1455d476d858a))) (q (q (w 0x2b761628adc9577 0x246a00ec2c50039 0xb14495491b858a 0x22d616288b49257) (w 0x2952040c2c50101 0xb1400d4a55858a 0x4e16280128037 0x2e7a652c2c51949)) (q (w 0xb143554b9f858a 0x338e1628ce28d57 0x308a6a1c2c51aa1 0xb146cf4c23858a) (w 0x22ce16288b29aa3 0x35c2089c2c50225 0xb141d04d6f858a 0x65616281948743)))))) (q (q (q (q (q (w 0x371a15fc2c5057d 0xb147014d71858a 0x238616288e09b13 0x36b2158c2c50561) (w 0xb145ef4d93858a 0x2df61628b7c97bf 0x307a028c2c500a1 0x185c57d42c58e4a)) (q (w 0x317c1af4afb8436 0x365e1ab88d6983f 0x14f63a5853d0c89 0x94a3a5c6e10cc1) (w 0x86c3214d9f83c6 0x15c1cc4da58c2e 0x1b9404d4dad80aa 0x15402c855a9b8f))) (q (q (w 0x37c62b88a489bd7 0x37ee3ad8df39516 0x2912701cc3d14f9 0xd3c3a84e0b8cf6) (w 0xf4466189f10fea 0x7445147f587d2 0x384633d8a3e9c1b 0x380e2588e0314f5)) (q (w 0x4d2709ce0506bd 0x1b8466f4135869e 0x328270bc9791c2b 0x1b1c3234ca18b72) (w 0x4c46246c7893a 0x211270cc01b003a 0x2912422c7cb0dc2 0x742444e1b8ae2)))) (q (q (q (w 0x128c24e84db0036 0x387e2b88a429c3b 0x1d7c633884514f9 0x388e009822a9c43) (w 0x389633d86791481 0x6c009801d11ad 0x6c00e88ca9c4f 0x1d747014e298026)) (q (w 0x38ae70e8d289c07 0x4c00d848b163d 0x1ef2716c5b31ae2 0x38b6716878b0dce) (w 0x1d426bdc3531af5 0x38743214e2f8a4e 0x38ce123809a9c63 0x38d61258d7b1a31))) (q (q (w 0x38de225834f0745 0x38e654786771489 0x185c5788e350ea1 0x12c43314e3b8cfe) (w 0x38f653e86810dc2 0x35ea71fc78b1439 0x1d3412586651b46 0x1d743af8a7a9b47)) (q (w 0x2e063588b809c83 0x390e4ff83e914e5 0x2772722c3d113e1 0x1e3c3fa8a0b19a2) (w 0xd6c3a287350e8e 0x280c1f48a888feb 0x39167228a0a9c8f 0x391466883e913b9))))) (q (q (q (q (w 0x35c471549dd86b6 0x22164428cde99a3 0x198a66fc0cf0a89 0x19a26b8c6810dc2) (w 0x1a044424e458962 0x38544eb48858dc2 0x392e61488da9c93 0x30562318c1504c9)) (q (w 0x1b4c32d8c0b0f55 0x1db402082788cb7 0x302e0328d7d024e 0x482726c67f1709) (w 0xe7c6d18d390eda 0x34e6032824b0732 0x26a727c5e30f8d 0xe6c1ce8251021a))) (q (q (w 0x4aa728cda710ae 0x39560758e5380c2 0x18c639387290c61 0x2daa72bca1d1c39) (w 0x199272ccda710ae 0x100c7254e5b849e 0x1e3470e4e4b8f1e 0x397e05d871a9cbb)) (q (w 0x4442eb84b30aad 0x398e3768e449cc3 0xa22732cb9f1565 0x4c4099812f0fc2) (w 0x1c9439483ad0756 0xe743db8558825f 0x166a144c7490e8e 0x16c470e459b8e4a)))) (q (q (q (w 0x6c00e88c29ccf 0x71c04d4e698026 0x43c033809a9cd7 0x13fa736c1250256) (w 0x2ec04d4e6f8176 0x1e342ee87bc8177 0x1fde34087f69ce3 0x36a2739c11110fd)) (q (w 0x39de2a48e758072 0x39e60e981c10135 0x247a73dc0e30915 0x1f1a48fc4a3044e) (w 0x1e6a73ec78d0bba 0x1e2c6384c019802 0x151c64b8e1c98e3 0xe8264bc7530a92))) (q (q (w 0x43455a4e7f8496 0x21145c987491d03 0x2e662518b989d07 0xe7a742c24b0731) (w 0x22f2743cd191af6 0x3a265f4839f06a2 0x3a1a745c75b1be1 0x122a743c24b1a72)) (q (w 0x147c2fa8bb918d6 0x94405d87189773 0x1b6c6aa86bb0e36 0x17445dc8cfd1b8a) (w 0x35ac3a985590bb2 0x19f408889390a3e 0x17446aa8cd08177 0x1d4c05d8559049e))))))) (q (q (q (q (q (q (w 0x33a42b78a750a3e 0x1d6433e8e8b1516 0x1d7c5408be50222 0x8fa05dc75b153a) (w 0x56c13488890606 0x256425b81dd0b32 0x3cc0778a49117a 0x14d453a854501c6)) (q (w 0x1abc354879d0b26 0x2b2470287ef11c6 0x18c41af849110b6 0x19e41008c1b153e) (w 0x1d843ae87250e52 0x2a4c5068a651466 0x3a2205dc75b0176 0x24e412586811a72))) (q (q (w 0x2ec4be415b8222 0x2f943ac8a9d02b6 0x2ee3ad875f1502 0x38c6bd89c5073d) (w 0x2f9408887591ad6 0x8fe3ad875f1502 0x2a745d78009153d 0x4a422d8069016a)) (q (w 0x37ec12d823f14ea 0x2ec0888d7d024a 0x2f943ad875f1502 0x3a140338aba8607) (w 0x24e4094830312fa 0x2ec3af8a810222 0x8fa05dcbe50eb6 0x31ac11f430381e6)))) (q (q (q (w 0x1d4c2ac85f70a8e 0x2f9408887590a3e 0x8fe3ad875f1502 0x8fc49cc56f14e9) (w 0x1d6c05d8dfb1492 0x17dc1818544847f 0x4443ac851f0ab2 0x1d6c3af8a8117ca)) (q (w 0x29d424a8a488607 0x80431884910606 0x307411f8a930cf2 0x2ee05d875b1bf6) (w 0x8fe73c82510979 0x2ec4be815b1539 0x1d6c3ac8be51502 0x1d7c70140bb8ebe))) (q (q (w 0x1d4c5cc415b8176 0x325c6968e7a8607 0x1d443c587af0f6e 0x4446b585591af6) (w 0x147c18187530c2e 0x1d6405d8dff097b 0x15c451d47af8ec2 0x56c3d78a6b0f6f)) (q (w 0x1840e381228f5f 0x342446d806181d6 0x250c40c89350896 0x1fd63fa83e913ba) (w 0x27e23d7cc7b0f5d 0x256650188db8ae2 0x112c6418be31c95 0x277440c893501de))))) (q (q (q (q (w 0xf9c7218cc31286 0x15125ccc3cf07d2 0x2b2424888e31a6a 0x291c100835f0c62) (w 0x389439287291482 0xb125dcc0ef0ae2 0x2904523820119e2 0x2ee447a85710e52)) (q (w 0x10540974bb98f6e 0x38dc1d181dd1a9e 0xc2c119848b11ea 0x3cc07780e30e76) (w 0x1514694826b04d2 0x238c3ce8593096e 0x125c24984d70fde 0x215442d8ac90922))) (q (q (w 0x35ac1af8631147e 0x2a245418a6b0402 0x31045298a1f124a 0x1ca43ac81111772) (w 0x37fc12d80bb0e4a 0x1ebc05d87611732 0x125451f412f9552 0x310454182010c62)) (q (w 0x1d6408887f50ada 0x96c05d87610eb6 0x124e0978aa90f5e 0x27641008cf10b35) (w 0x124c4e989d11986 0x1ebc3b08729025e 0x187c334412f92b2 0x38c13488cb0466)))) (q (q (q (w 0x28f42a284b701e6 0x238c3ce85930962 0x2b2424886e10fde 0xd7c3188a7d10b6) (w 0x56c53c86790402 0x1d7c39287290eb2 0x28f20adc3e90176 0x29a43af84938ade)) (q (w 0x1d7c53f875f02b6 0x330c08887f482b7 0x12de2e18a70892f 0x1e5c3a3859b9c2a) (w 0x56c2eb8111097a 0x180a25ec7590176 0x1f2438d87c30eda 0x164c4eb86e10cfa))) (q (q (w 0x238c3cd879d0d4e 0x1c94394835f1592 0x1d8448280bb0bae 0x1e2c3c6801c8f5f) (w 0xc0c46a889d1c92 0x2ec627851f0ea6 0x1ebc4c086170eb2 0x27323d7c25b0ec2)) (q (w 0x27644e387af0ade 0x4bc0ad8497097a 0x1d643ad87610176 0x1d1c28f859a897b) (w 0x56c2eb81110f2e 0x142c2ff459b8176 0x1e2c3ce87650b26 0x1f2470a88e31ce2)))))) (q (q (q (q (q (w 0xd7c4eb8ac90dc2 0x166c4ec89d30402 0x56c2eb8497097a 0x1d6c39287290eb2) (w 0x56e09780bb0ec2 0x1e5c3a38e151411 0x28044e085d70222 0x1d843af812f02b6)) (q (w 0x10c321412f8176 0x35ac6be8d7a82b7 0x388405d44978222 0x361c4a644bd825e) (w 0x1c94394800913c6 0x3cc489459b8ebe 0x132c2cd8a69093e 0x4245e981d3049e))) (q (q (w 0xe74355839b1c52 0x1d243c7878b0f1a 0x1d7c3ac8a7f097a 0x4bc2208dad08b6) (w 0x10244ab449f8176 0x21145ca44bd9336 0xe7411f8749092e 0x11046d6849f0222)) (q (w 0x127e09780bb0eb2 0x37f203ec07d127d 0x1d8424f89d10ec2 0x4441448810893f) (w 0x273467d8e2c8513 0x175c0eb8a150012 0x1d843ac8c6713b2 0x2ec24f87cd08b6)))) (q (q (q (w 0xa2453e459b825e 0x75c6d6847b1d06 0x127c3e6859b0882 0x2ec3af8759025e) (w 0x92c7268e34825f 0x122a144c73b0e9a 0x127e0888d6b1a4a 0x166e335874b1c71)) (q (w 0x18c42e482051325 0x2a0c006849510ae 0x391c5358a3f11ae 0x399224ac24b0176) (w 0x233c538800d00ca 0x2ec22984950ada 0x92c71e80ba892b 0x18c63af812f12e2))) (q (q (w 0x4bc394c57112d1 0x12523d7c12f12e6 0xd44144849f0b36 0xe7c3a6873b0e9e) (w 0x1d640888e8517d2 0x1ebc12586310176 0x11040888398892b 0x2ec3d7824b092a)) (q (w 0x4f406644958c62 0x1d8424a8dfe8b37 0x1e5c3a38e16892b 0x1d7c4b881110bae) (w 0x1e5e24a812f0176 0x18c42eb81111ab5 0x2ec3ac87970496 0x2eec04d4631892a))))) (q (q (q (q (w 0x2b143e1874705ee 0x1a043e48e15110a 0x275c3cbc5d70dc2 0x18c4633895f120a) (w 0x1d6405d812f092a 0x12cc6b540bb8ec2 0x2ec4ea8e41025f 0x29ba24ac75d0ec2)) (q (w 0x1d7424a86318ada 0x4bc31844958176 0x1fd633b8a428f5f 0x2752408c7c91529) (w 0x2b3472087611cc2 0x2ec3ae8495150a 0x125630f8e5a8177 0x149c08a855d0199))) (q (q (w 0x8746d4455d86a6 0xe8a422c75706ea 0xe8e3bb8251088e 0x22165c48b511115) (w 0x2212023c4a1008d 0x3ac467488583f6 0x3ac44b488b81be 0x13243d2489d81be)) (q (w 0xdc03442e785ce 0x2440cc81211227 0x342c4ee89ba92b3 0x25741f4897a9303) (w 0x26ec1f6897e942b 0x1ddc6c04acd96d2 0x222e077888a96d3 0xd7a5cac075119d)))) (q (q (q (w 0x1b0c54140d581aa 0x7ce0f980d49733 0x2ee60d681b10fcd 0x7a5f1c30b1939) (w 0x15b45344c1b80ca 0x313e4ac8374983b 0x1fa264bc30508d1 0x22340d68c9d8362)) (q (w 0xfbc69e8d47192e 0x38407888d29987 0xf94182846299a3 0x4f4632809a99d3) (w 0x2846f34c65802a 0x33c60dd81788143 0x118c232830b1bcd 0x1b0c44382d28617))) (q (q (w 0x1b543fd8c929a13 0x1d5c5fa46138c26 0x2fd63c48ca88dab 0x324e6d68e330731) (w 0x23e2654c1bb1cd5 0x19cc57448f9891a 0x349607883749a17 0x34b6106821d1195)) (q (w 0x34d6106821d119d 0x356e07580df11ad 0x118c05283011bcd 0x87446b4d8188ca) (w 0xc7c04d4d87841a 0x37ee10582790622 0xa3a6ffc3e5192d 0x35ec5f04d739ae6)))))))) (q (q (q (q (q (q (q (w 0x1192701c74f1af7 0x6ac6374e058bda 0xc140fd8dff182a 0x159c097897098df) (w 0x15b43248d4912de 0x49405885509c2b 0x1de40888e17824e 0x30762b38c1c9c43)) (q (w 0x2532716cd4912dd 0x325a4a6ca7f1aea 0x327a719c8e910fa 0x26c264fc60d0ce2) (w 0x308a4f3c9e71826 0x304e3bc81110966 0x2ee42328be308d1 0xcfc6ac4bb999aa))) (q (q (w 0xf9c5dc81f383e6 0x385456d89729773 0x33c609d8cf097c7 0x225c03a80610136) (w 0x2b341f48b7d126a 0xe8e1a783a3079e 0xf9441c887d18dd 0x1ebe3d78a7a926b)) (q (w 0x23a451cca390a8d 0x262471289350ea6 0x1ddc51d851f148e 0xc0a49ac1110cf6) (w 0x28ec71288a30a3e 0x15741d1893516fa 0x19ec3bb834f0222 0x23d43be856d1552)))) (q (q (q (w 0x26a21d1cbe30f5e 0x159c1d1877d0cf6 0x289c52c8bb88747 0x2df6590887d125a) (w 0x292c48e8a171771 0x35d2637cb2110fa 0x29cc6378d5991d2 0x84c2454c6f87ce)) (q (w 0x1b0c3a9830317d6 0x2cec28f8e0b1c4a 0x1ddc088855d126a 0x1ebc6378aa9126b) (w 0x15b41f385670efa 0x15c44d44c6f869e 0x2f8c1d18c6f1c2b 0x31be1ff899a8747))) (q (q (w 0x159c4a68e331321 0xf3c1ff88f50366 0x26143ab837303fe 0x7fe1a783a31c42) (w 0x389449a83031c05 0x1df451d851f1352 0x2f8c2a787af1302 0x7fe2b8856d03fe)) (q (w 0x15c40ff85671479 0xe8e7108aa483ff 0x7fe39481ff068e 0x1ebe54b8b7d1ab1) (w 0x383c32d8415164d 0x122c2ac85c519a6 0x1de40888b3b0a3e 0x28f432dc0e301e6))))) (q (q (q (q (w 0x6cc07789430f5e 0x3bc47a89a90f5f 0x159c3be866b1476 0x24d61a7856d0ae2) (w 0x380c3d7865b136d 0x3cc47a81b313ce 0x1df43358a3b01de 0x26042b685710ace)) (q (w 0x7fc0678be3126a 0x308c5b4848a8cb7 0x26143d7c7770222 0x38407880f50c62) (w 0x196e0ff8be30cb6 0x383c4b3841517f5 0x22ac0d9859f06a2 0x3bc07980e31276))) (q (q (w 0x25ec50a856d12de 0x25dc0ff80cf12ba 0x158249acbe30cb6 0x38407880f50f5e) (w 0x7fc32d8977126a 0x2c845dc41ff97c6 0x15b44ff456190fa 0x7fe0ff88da8cb7)) (q (w 0x1ebe07080f10915 0x25cc49ace110ef9 0x308a0ffc1ff129b 0x2de41af49e78222) (w 0x21d443b8b371582 0x1cac56c4b7988ca 0x38446b4ad98e5a 0x2ee647484d096fb)))) (q (q (q (w 0x11525f1c0130949 0x25404b8dad177a 0x29b25fdc05500ae 0x302c2454c238ada) (w 0x279c5f48e850b46 0x279e12587770222 0x1ddc33f87f31129 0x2d8453c48958496)) (q (w 0x304e6098aa89ab3 0x1ddc5fd89e71551 0x29aa0ffc1ff1826 0x3cc46b49e798f6) (w 0x4240934c1381c6 0x12242a44e0f81c2 0x374c02a820d1b5e 0x3d43ab812706ea))) (q (q (w 0x87c5168da89c67 0x3d43ab8375041a 0x38ca516c06500a6 0x383e1a38a2d1c1e) (w 0x37271ac20506cd 0x37ca19ec33d067e 0x1142a441ff83fe 0x149c2cd4e379b52)) (q (w 0x108c20e89be8b37 0x390611488d49c7b 0x390e11482151155 0x33b2723c56d1475) (w 0x33b6332865f03c6 0x33a2724c3051a5d 0x166a64cc3e51932 0x9722cdc3570216)))))) (q (q (q (q (q (w 0xfc253425d87d2 0x390610a8e4099d3 0x392e026804f0709 0x39361f78aef09a1) (w 0x396e18283eb08c5 0x37022cdc0df0b35 0x39041bb4dc18e86 0x390607683490b36)) (q (w 0x1eda730cd110ef9 0xfa45dc4e6b8ada 0xb941c34bb984ba 0x85411488c49cf7) (w 0x3a2611183769d07 0x6a1dfc3bf08c9 0x3a2e1ab813d1b96 0x108c12e88f31855))) (q (q (w 0x2b9e1ab8ae69d1b 0x32aa747c10f0aad 0x67c0a54cab81e2 0x8cc369835c9d23) (w 0x243c41587a70202 0x291a1aec86311de 0x164c5dc882b8ae2 0x2ee63a984230a8e)) (q (w 0x2ee4749c0ef11e9 0x35dc06783be9d2b 0x108c74a8bb90366 0x2ee628b8a90877f) (w 0x97447485eb09a1 0x35de21183e91d1a 0x147c6fe83bf1772 0xefe0ff8e6b0e52)))) (q (q (q (w 0x29fa5dcc567139d 0x2ee65dc8d770ace 0xefc5dc856712e1 0x39bc38d43bf83fe) (w 0x382c35d86db0e32 0x15c43be8a430cd6 0x15242758d491c3a 0x147c3ab85470b62)) (q (w 0x38943be4bb981ea 0x385447a8bb91aef 0x6cc2cf8e4c9773 0x2ee4746c82b1cdf) (w 0x30aa5dccdfd0846 0x2b8459b83891a2e 0xefc0ff8bb89d2b 0xefe39487d51cd6))) (q (q (w 0x2ee60d983ef08c9 0x12221dfc3bf1551 0x3a441e54e978696 0x1e046534e91878a) (w 0xa5c0094e99945e 0x148c24683c51942 0x100c3a787470a42 0xefc46d42bf857e)) (q (w 0x345e68b87a8877f 0x2b8459b8b4b121d 0x3a6e16a84c89697 0x41274ecc410ef9) (w 0xefc4a6480b9016 0x253610788d4877f 0x3a7e106821d11a9 0x28826f7c3111bdd))))) (q (q (q (q (w 0x370a750c5270216 0x8844a64ea38436 0x13f427d87aa929b 0xe0c57288d289f7) (w 0x34d42a647ab901a 0x3a964068383119e 0x23d25fbc66d17ed 0x3aa61b78ea781da)) (q (w 0x278a1c6c2170719 0x38146154eab8672 0x23744748b3710fa 0x17bc5938c2a9c0b) (w 0x108c702879d0bd6 0xe344c74b278f02 0xf3c1f483ed135e 0x29cc737894b164e))) (q (q (w 0x15b44e689ff0846 0x34a21c6c3bf03fe 0x42c74b4b2799fe 0x4940298065145a) (w 0x211267fc0f50256 0x3a82422c375043e 0x28b47194e97802a 0x38cc29188449d43)) (q (w 0x2de2516c0f5145a 0x134431585ef0bd6 0x2de6702877d1706 0x2ff2719c3e91055) (w 0x2de42688a410b26 0x3bc2b88a471c0a 0x108c746842311ea 0x7fc6fe8e330a3e)))) (q (q (q (w 0x2de65548e15071a 0x8743a18deb0911 0xdbc1b98515101a 0x2ff63ab851f0a92) (w 0x12cc2e4865900c5 0x103c245810f03b6 0xd241a58dc10ab2 0x15fc74b8ea10e86)) (q (w 0x13ac5fe81710b7e 0x147c2a4854719fe 0x32ea031c75701ea 0x36c20edc3cf1c0e) (w 0x18c5544bfd8eae 0xe341df8b7900c7 0x2de630d8ba4871b 0x236a5d2ce01160d))) (q (q (w 0xbfc0ae438d871a 0x874032828304fe 0xd34070837482bb 0x2db267fc8d71977) (w 0x36040c38cb11656 0x1342595c42308ca 0x215446e8ad30a6e 0xebc32787a696db)) (q (w 0x108c5708b371182 0x21a41d7464f8672 0x82430a81df0e62 0xb406985970b42) (w 0x2b4c595856b09a2 0x215443a88dd109a 0xfa421186130c9e 0x8263c0833913c6))))))) (q (q (q (q (q (q (w 0x279a309c74d06e9 0x19cc51f4615871a 0x3a52398cb5d0c9f 0x154c53b4b2b8a3e) (w 0x2cdc4878c2b1656 0xce4211892715c2 0x264c3a98afa9657 0x18ac1578a871506)) (q (w 0x2ea45ae856b0cd6 0x215443a88dd109a 0xfa43988a851656 0x280c0ff89d1077e) (w 0x7fe30a838d1512 0x1cc647788df1471 0x26ca51cc6b11a65 0xe3430a81ff00c6))) (q (q (w 0x153445e4063877e 0x7fe40683831b32 0xe36078822906dd 0x37221dfc67b1491) (w 0x37ca30acb070d62 0x3b46c5406380c6 0x362e30c863e9657 0x259c1b085971979)) (q (w 0x169472649679582 0x237c6a38966997b 0x13766a384dc92cf 0x1e4c0a08a13078d) (w 0x15763bc855c9b33 0x121c24086331445 0x39407b88aa8903 0x39649d895b00a2)))) (q (q (q (w 0x24ee10e820d003d 0x45629381150ab1 0x34226d8c6c30e45 0xb746a24dc9844e) (w 0x8941b84d4585b2 0x116c0314deb87fe 0xfc2524df38f46 0x381610a87de9c03)) (q (w 0x2cdc4048cad0f4d 0x8444554cad95c2 0x2292719c95b0446 0x38cc10b820d043a) (w 0x390e10f8e429c67 0x7a726c5970f39 0x2c52746c2150452 0x85c5954b1587de))) (q (q (w 0x12cc6478a3c9657 0x18945ab8b129d2f 0x119e18484669627 0x168c07880e10919) (w 0x4447108be117f6 0x119a5fdc3470ef2 0x1eba233c3eb0362 0x4447108bfb0b46)) (q (w 0x32d23d7c3470ef2 0x1cdc3a2861f1ba6 0x374e033812a97f7 0x2c5269bcdd51a6d) (w 0x37563c0856111d2 0x3354232818b0615 0x3a2c3c8801a8317 0x33562d785b70617))))) (q (q (q (q (w 0x14ce56985330f39 0x335609e8cd502f9 0x3964ad80e51831 0xeac745c1e10479) (w 0x21f40c58c2a9d43 0x62e46e88e9166e 0x383600d80131c19 0x2f22756c5af1449)) (q (w 0x12c0504bc98ef2 0x2862b28a7c8097 0x25e4757ce0b0ef9 0x10043aa8e409d63) (w 0x3ace188809a9c83 0xdbc07880e1112d 0x266c10b8c6f1862 0x34c19f83609337))) (q (q (w 0xcfe033827881a7 0xcd2308c3470c21 0x13bc674433585e2 0x120e203848298df) (w 0x1252418c4051061 0x1dbc63844958eee 0x4d63b9813498e3 0x39f2674c7711ce1)) (q (w 0x116c4c04e718ee2 0x39f612d8b0e9303 0x452702c7551c09 0x2ec48741158ef2) (w 0x1b460e986d0921f 0x3692556c40b1559 0x19f457d4da58cfe 0x14f639c853c95f7)))) (q (q (q (w 0xa22162c3ef0589 0x100c18542898e86 0x12b63b484ac8617 0x36223b4c7551bd5) (w 0x1d4c7154d898f96 0x368e3a18da29bd7 0x39fa715c7771ca1 0x5c6fd4e518eee)) (q (w 0x37260068dc89bf7 0x28a266ac40319a9 0x88401a4a298176 0x39fe33f8e86806b) (w 0x1e5a69cc00d1a71 0x147c24f47978ee2 0x38ee3bb8e3a893f 0x2562605c00d1815))) (q (q (w 0x100c63249598346 0x18561f9861498cb 0x211212ec0bb04b9 0x1cfc5fd48458eae) (w 0x313e0d18c4e97f7 0x13725a5c0bb1695 0x1dd41ae44dd87da 0x39ce3bc8e7286bb)) (q (w 0x39623b4c3490ed1 0x1ddc73f4e598ee6 0x34e63bb8d389cff 0x28b271dc7531c75) (w 0xfcc4b34a2d8eae 0x137618084dc92cf 0x20221aec76706b9 0x3a1e1a087891d42)))))) (q (q (q (q (q (w 0x61c658872d0711 0x384451472d9bce 0x3ad60ad8c809d43 0x3ade009801d1969) (w 0x231275cc2171831 0x1ddc6ce4ebb827a 0x3af60888a7e9b3b 0x35c29d802b02c5)) (q (w 0x2c6c1a2850f0272 0x131434884af0a36 0x228440988c70b9a 0xb743fe808d17f2) (w 0x17c3d387a91752 0x238c59b887d0106 0x6b40d888dd11d2 0xfbc65e85a5162a))) (q (q (w 0xae3c08df30bd2 0x3a1c2e6882f1191 0x2dec3d382e50d26 0x2b8426b8b371012) (w 0x1d6c561405f8682 0x28f43d7896881af 0x1e8c22d85650ade 0x19cc3368a4082c7)) (q (w 0x58a28dcaed0a1f 0x15bc52341639a92 0x1a4620a8e5a8a77 0x1a4e53d8997130e) (w 0x384409c0f11145 0x28f40888e2116d2 0x290a349c3470d26 0x19e4520869319ce)))) (q (q (q (w 0x15942b7887d0efa 0x1e043ad8b1511d2 0x1df433d8a408d27 0x28f2417c75b0dde) (w 0x19ec2b280ed1c42 0x1a4c1a3877d11ea 0xdd2349c75b0b86 0x14ea58dc0f10452)) (q (w 0x15bc52146938d26 0x3afe0328da8997b 0x3b062dc85b10615 0x150a761c0f31ca5) (w 0x1d1c3c887931c3a 0x3b1e2db80129d8b 0x23742994ec98b5e 0x2ec28c8e9510aa))) (q (q (w 0x1cb2299c3390f02 0x119441d80a505b2 0x21dc43188ef1752 0x1222765c3e90176) (w 0x18f424a8ecd808a 0x3b3e30b867d17d6 0x2b2443c8e5b098d 0x1384345888903e6)) (q (w 0x15ac3ce8d3d0f4e 0x2ec2b088e911e6 0x15120f9c78107d2 0x30b40944e5b81e6) (w 0x2e7c588809b00ce 0x396a616c449088e 0x18646fa4e5b8946 0x35a63588d689beb))))) (q (q (q (q (w 0xd7251cc3ed1471 0x21545608b3719ca 0x7a1aec7810176 0x3402672c0fd01d2) (w 0x108c7374ed18e82 0x31ac07384889cdf 0x31bc2a24ed38a86 0x1e2468b805c9dab)) (q (w 0x235a68bcb3715c2 0x36a276bc0e701f2 0x3e40c14ed98a46 0x3b4e76985469db7) (w 0x3b760288c8d1231 0x37aa656c7671959 0x37ae28f8bb3143a 0x1476257851d113d))) (q (q (w 0x387276fc8ef1855 0x1e4c3a84ee18f26 0x3b96360863c9dc7 0x2872773c2051ad1) (w 0x14443004a1d8f22 0x1ad4356888c9dd3 0x3bae1ab848a8d5b 0x37fa776c0cf15a5)) (q (w 0xc2c4624b5196a2 0x18ca777c99700a2 0xd1c4c34ef18e5e 0x1d6c6b18a3a9de7) (w 0x3bde6b189c69deb 0x25a277ccd5d12c1 0x19e433b8a431aba 0x271c1a78efb8cda)))) (q (q (q (w 0x1054576867713c2 0xb9a77ec423083a 0x32ce65782411966 0x290477fc56f14d9) (w 0x1a4a77ecefd1e03 0x1d6c6f9469382c6 0x58c77c8cbc9be7 0x107420a83470d26)) (q (w 0x3be62b78a4082c7 0x291a781c56f1351 0x5b40db4f059ac6 0x34e4451416d861a) (w 0x28f40888be90b46 0x19b433585cf1486 0x15945e289690cee 0x1df433686790cee))) (q (q (w 0xaa5e2cef90eb6 0x23743be866d00be 0x1e043ad83ef162a 0x32cc04384c88057) (w 0x1e0458a4d398b2e 0x1d47648182962b 0x14466a8c331146 0x262452181cb01da)) (q (w 0x3b264a389a913c2 0x2f14783c75b1ded 0x3c261f389ba978b 0xac45084c3095d) (w 0x392c27d8c2b0ffa 0x159446e8ae1166e 0x291c015c75b162a 0x118c2328301035a))))))))) (q (q (q (q (q (q (q (q (w 0x119e1f585e908ce 0x21dc46f8b15148d 0x322a233c4670987 0x2c5401588dd05ba) (w 0x6b4523875b0f02 0x17a423184650362 0x266c4dd402b8986 0xf9c4f8897b152e)) (q (w 0x119c01583d507de 0xae576866d0cee 0x2cdc72584fb0e59 0x2d3c18088dd15c2) (w 0x118c23280a50eb6 0x32c416e816c88cf 0x3b220b6c0a50f4e 0x130e4d489890816))) (q (q (w 0x8f40db81870709 0x213c42988291046 0x207a186c0a5061a 0x35140db8105100e) (w 0xd0c1a2830d010e 0x2e0c29686270ff6 0x23bc43488df09a2 0x294233816d11e6)) (q (w 0x19b43c0846308ca 0x21e3ad85650efa 0x134429b8ad30985 0x17c56088df1b2a) (w 0x19dc043887510ee 0x1e043be88f50cda 0x291a043c75b0bd2 0x21c78241058cee)))) (q (q (q (w 0x3b22043c75b0b86 0xfa4576866d0cee 0xf3c2e183ed07ae 0x37cc0158f05010e) (w 0x2f1477e86ef0eb6 0x3bd4536402b9df2 0x5b633b8a3a810f 0x2e0a015c02b010d)) (q (w 0x165c65941b78c56 0xd9c1018966861b 0x2e0c26886b50a6e 0x7dc5c5434391be) (w 0xd9a0fbc7e11422 0x36e0fb80db0406 0x27844e38b751479 0x107420a85650ade))) (q (q (w 0x159424943858846 0x30b2249cb7508cf 0x124e249856f122e 0x3b2c1a1cac10685) (w 0x2db46538ae11c96 0x1e043ad8eab0672 0xd2458983748987 0x130c4d488430eaa)) (q (w 0x15bc51b44fb938e 0x124c2b784fb0c4f 0x96c3128df30bd2 0xe142e1802b0d06) (w 0xd0c2e28ede8927 0x1ebc73f89a91d2e 0x245450789170222 0x116c2b2856f147a))))) (q (q (q (q (w 0x189c3ad802b0f46 0x2c4c3098c8089f7 0x26a4421815d0eaa 0x271c4f084c30682) (w 0x124c27d856f0c4e 0x96c3128df30bd2 0x1d6c2e1802b0d06 0x2dd20aec53b070a)) (q (w 0x100c3654493985a 0x3aac10488f51486 0x283c3c085e90a66 0x1d6c48a825b146e) (w 0x1a0c48b8493138e 0x26a2249cdf30056 0x124e01584930ed2 0x4946be80df1145))) (q (q (w 0x17a261c1110b46 0x271c2998b6d0412 0x278c47a81cb0986 0x28f43c085e90676) (w 0x28dc50789170aca 0x1d6c2b7891504b6 0x2bf458986128413 0x278410489a90eaa)) (q (w 0x1b0c10d8dc30926 0x15942b78a3d1312 0xac341825b1be6 0x14ec0ae83850b86) (w 0x37fc0258c1482bb 0x7ec18288771066 0xe1602888c48413 0x107471e81631341)))) (q (q (q (w 0x273c34989b082c7 0x4443bc82088927 0x271c51e8343069e 0x28dc48a8a0f13c2) (w 0x108c20e85650ade 0x267a104c425084e 0x3c0a1a1c93f1c82 0x159424983430d26)) (q (w 0x17a4211820902c6 0x37cc0ae8c490056 0x352435a8d3882c7 0x1e9c5c184d11a8e) (w 0x21dc5078b3711be 0x39242b2856f10ea 0x37cc2f48c4902c6 0x58e3c0815d0eb6))) (q (q (w 0x2ea44d48693138d 0x283c43e83051baa 0x23a44b48a37122a 0x5740b18b150ade) (w 0x8260ae8c4882c7 0x72c2cd8a511145 0x251c51e840300a2 0x3b1c45143439312)) (q (w 0x166c1a7834318d2 0x271c643840300a2 0x26244a38a3d13c2 0x107421185650ade) (w 0x10960b18df3082a 0x109e19d8d1f106d 0x1a342138afd1351 0xd0c263861713c2)))))) (q (q (q (q (q (w 0x14dc296866b161e 0x1df42c985970b42 0x283c0c58b8309a2 0x15bc4c48a37122a) (w 0x17a410484250aca 0x170c01586251be6 0x58c3c0815d0eb6 0x1df467589a88317)) (q (w 0x28dc48a8a0f1baa 0x62c2b789691312 0x1d6c2e1802b02c6 0x19d4576415d82ba) (w 0x5760ae853a82c7 0x38020c5cd230c7d 0xb4c591820989de 0x1a0c361821b0642))) (q (q (w 0xd0e1e78a15159a 0xc2a212c3ef1e11 0x35ca213cdbd00f2 0x6040be807900e2) (w 0x130e3c88dca8927 0x2982172c2e50f4d 0x3932277ccaf0f02 0x38cc07244fb8f0a)) (q (w 0x14b635a87a081cb 0x14b2299c6a10541 0x24845a1452d8b42 0x1d5464045979436) (w 0x23b45b38b488b37 0x3dc74445a18ee6 0x184e2c58b4881ef 0x1f043df85db1b8d)))) (q (q (q (w 0x382c4bc468d8f92 0x7f46eb88b68d27 0x165a338c671193e 0x162c2f14597949e) (w 0x16dc544472d8342 0x6c75b476992ae 0xbd437844db89b6 0x188c3a847af8d42)) (q (w 0x27a420b89d08c47 0x207e1a38da6900f 0x265a411c44b0735 0x20a60f881fb1646) (w 0x18122efc5df0f81 0x210e37286fd1572 0x213e19c833b137d 0x214e3b988570d19))) (q (q (w 0x26c42b86ed0f7d 0x315439048a18ee6 0x23b63708681173e 0x248604d881b1b19) (w 0x26da49fccc51375 0x214a4b3ca8d0eaa 0x2ec6b1499b984e 0x28562c581789423)) (q (w 0x29460c080ad02f9 0x1a9255cc5d31d59 0x8144264b138dba 0x2d26107827a962b) (w 0x2d9e4ef8af7106d 0x3b925b6c24b1ae1 0x2bac5dc4b759c3a 0x9ea575c4171842))))) (q (q (q (q (w 0x17c25e2cd791d66 0x1afc6c545f18a12 0x15247338546982b 0x31a62d88de0985b) (w 0x1c8a643c5151c65 0xc046974c8b8d82 0x8041354caf883e 0x33ae1a3839a998b)) (q (w 0x347e0f181e70735 0x2c0442987491a99 0x348e1958b0d03b2 0x8b4136826f0179) (w 0xe7c6d3885703c6 0x60c5e9840b073a 0x34e63b9834702f6 0x178c2c484d90c45))) (q (q (w 0x5c45fe85468b13 0x1dcc3ab8cb7103e 0x1e2c693462381f6 0x349e3ab8cb6903f) (w 0x35163ab80fb1c6d 0x1e743d087871305 0xd1c6a283749307 0x30b26a2c75701f6)) (q (w 0x3ec3ab8d451c7e 0x2aa2616c773068e 0x30b6616851f0b6a 0x19e43be872711c9) (w 0x353610a848c9a8b 0x152c71f8e5d0ea1 0x347c2288ca89ae3 0x138c69c8623045a)))) (q (q (q (w 0x30b463784a7099a 0x102c20087731b4e 0x1d5c1ba804506e6 0x35c2311c0fb068e) (w 0x85431b8ecd0a46 0x1d5c1ba8c2d0c46 0x1dcc1a38da701f6 0x18de1148d4c8c47)) (q (w 0x3ec61686230a89 0x30b61248e628c47 0x2f0a69ccdcf024d 0xe469b4bc38d62) (w 0x1dcc3408b969a6f 0x35363418db0972f 0x1b3a6b8c2431bf5 0x3a42367c4cd09b2))) (q (q (w 0x19ec3be4d738f22 0x362e05d89f91af3 0x1a043a5c76f0e95 0x369e05d85169b1b) (w 0xb843d34db19346 0xd7a170c42f0756 0x238c59086b31de2 0x10be3588b4f11d2)) (q (w 0x11a2011c3470045 0x21626dec1b307d6 0x21662018d430526 0x372e14b892b059d) (w 0xd7a6e7c7e31079 0xf6619d820507b2 0xee41d9868d0ded 0xb4c35082f5081a))))))) (q (q (q (q (q (q (w 0x14446e18825059a 0x35343418b230e36 0xece10d83210d86 0x10c41d6818f0f51) (w 0xee63b98822831f 0x215446e81b706bd 0x1abc06a8888836f 0x36aa06ac62b0d52)) (q (w 0xe469c440d8a3e 0x1a863c88ee08863 0x2cd2411caf7160d 0xfcc5d24af78696) (w 0x34e617986a4966b 0x345a667c789199d 0x1cbc6004dab885a 0x26c2397ce1315b2))) (q (q (w 0xf0a56cc0bb0ebe 0x1e2c6794c018c26 0x3756427835e99e7 0x1e9c06081df0015) (w 0x10b402e880916f6 0x19ba005c2e1005a 0x10c2256c4ad115e 0x10c66d48549001e)) (q (w 0x35fa337c1d308f9 0x74c3f148af9afa 0x2d1a6bfc47d08ea 0x42c2ad4b478e66) (w 0x368c6ae4dd78a4e 0x162c5f84de18d02 0x2ecc2ee806297e3 0x2ece05d85250aaa)))) (q (q (q (w 0x22226f9c0bb0ef9 0x13ee6a3852d09f6 0x2cfa296c61717b5 0x19ec6f94b3f8a3e) (w 0x207e3b7881e97b7 0x2f4600388df17a1 0x2a3433c8df3136d 0xb16162877c9bf7)) (q (w 0x2f0a6ffc4151de5 0x1e46f800703fa 0x9ac0c482e30095 0x20e443e846304ce) (w 0xb8e587877c8313 0x20e635d86c10025 0x38063c987911c31 0x37ca709c52b02b9))) (q (q (w 0x38fe12d8e3d961e 0x2c8441b80cf0a8d 0x1e6c70c88e90b06 0x1d1c39a86a70d32) (w 0x164c58b4e418efe 0x3b3456488e313be 0x18fc0f8820f06be 0x1d144978e410c7a)) (q (w 0x38fc4bb86830e6a 0x2dd2720ca950676 0x13342678a950d06 0x25dc39a87451c82) (w 0x2dd454a4e419c7e 0x2a52726c7350e8a 0x1e447008e4d0d06 0x25dc72089ed0f26))))) (q (q (q (q (w 0x358c5214e419c7e 0x2a3472ec0bb1c9b 0x21640bf4e639c82 0x398c53748598806) (w 0x1e3c54c83ef1c26 0x3b6a731ca97140e 0x39c66a4e6780ea 0x16d40288e67118a)) (q (w 0x265c4a989ed03a2 0xfcc1fa83dd1996 0x1e6a073ca97079e 0x3a2a58cc3ad1632) (w 0xb6405282611ac2 0x11941c383ab030a 0x21f44348871171a 0x335620b83410ec2))) (q (q (w 0x2afc6f38d3d09b9 0x98405281870bde 0x13845c6846505b2 0x1e1c1eb879b0f3a) (w 0xd043b083870712 0x13dc0544d61882e 0x411e867b04c2 0x5540ac8827111e)) (q (w 0x2b3c1208b4315d6 0xb7c0f0868f026e 0xeac0c680c50af2 0x21d443d84d7075a) (w 0xd041c483871ac2 0x1e6c3ce84e1082e 0x1d843be8cd511d2 0x16a2000c78707ae)))) (q (q (q (w 0x15e434785ef02aa 0x21d41d683ab08ca 0x44318ae110da 0x23a43ce879b09c2) (w 0xd043b0877d19aa 0x2a63c383d7082e 0x2964513892d197a 0x34146178dea82b3)) (q (w 0x29ec54680ef1a06 0x12cc52185690cee 0x1fd4263423d8b6a 0x1f7a16fca59144e) (w 0x396c58b88c50426 0x1e0c16f44f78ea6 0x13744cb84f7151a 0x1e6c2c984e10d4e))) (q (q (w 0x289c4968d3d0f3a 0xfbc3c0866b14b2 0x15a452142df835a 0x173426284af0fbf) (w 0xb743f488a71192 0x237459b8c2b0f4e 0x1dec52c892d05be 0x117c0d681b10f02)) (q (w 0x1dec22d80630bd2 0x3bec54642df8f46 0x1b0c27b44c5869e 0xdbc07888c489ef) (w 0x90c19f8e588ef7 0x3d41ba433f86a2 0x18c63ab8630904f 0x387243dc15d14dd)))))) (q (q (q (q (q (w 0x223e2a385490b5a 0x3882453c0e118b1 0x32f453788c981ea 0x145c4bb4b43868e) (w 0x340e3e78a9498b3 0x2d0e5a187df14f5 0x11f423b843f0561 0x379e1958a949a0b)) (q (w 0x1dea681cd031509 0xdba3bdce830702 0xe0c3bd4deb81fa 0x1dee1ad8a8d12ce) (w 0x3a0e4068ae51189 0x2d0c4ea876118b1 0x3a0e3bd83831d06 0x2a62318cd030c62))) (q (q (w 0x1e1c3c089ed0876 0x11f46f38c589a07 0x2a1262cc76103ae 0x29bc3188c590ada) (w 0x27543bd8e830eae 0x1d8472646319686 0xdc43a68eb48ef7 0x23745a74c5986de)) (q (w 0x10b43be867900be 0x11ea6f3c7610f0e 0x181c2888b7111d6 0x3382475c5d70f9e) (w 0x30ac3d382870266 0x2dec0c782e107be 0xf7e3c384d7166e 0x29bc4b385931a55)))) (q (q (q (w 0x237466e8b4f0f3a 0x23ac54c842d07be 0x75c3b087df14f6 0xd6c4978e1f150a) (w 0x265c2038953079e 0x2d0c4ea8341080a 0xfe44f68a970f0e 0x2d12318ca950c62)) (q (w 0x16543cc47df8f12 0xd3415945958f0a 0x23ae096883e8567 0x27544f68159152d) (w 0x18c63188a071686 0x28b24b3ce7d0ef9 0x18c63188b458692 0x18c4670ccbd14dd))) (q (q (w 0x27543b089668c63 0x18c631889771686 0x36625a1c0f106ed 0x1c403c8eef1036) (w 0x265c201892f00ea 0x18c441489b69b33 0x2b245c7863c9053 0x33c07983670476)) (q (w 0x7c461b4b8f8ea6 0x18c471e89b69c9b 0x39f628f85469c7b 0x1f8c4628e011a0d) (w 0x341e038807500f2 0x366a5a4c2431691 0xae472c4d9b80ca 0x2c343b989491cf2))))) (q (q (q (q (w 0x8c215cc32b0f96 0x5f2118c2c1007a 0x6dc3be42c19d82 0x10b402f41b78176) (w 0x300c3f68b089d07 0x11f419787e28fdb 0xf741af4e8988ee 0x399c75d4e8b8676)) (q (w 0xe12756c05102fa 0x1f8a1c2c0df01d6 0x3ace23e84770646 0x2f5a0fbc1f709f5) (w 0x19403388c510ae 0x3ab275ac773125e 0x1de44304ead8806 0x3ad41a98e5890c3))) (q (q (w 0x24bc6834eb580ce 0xd3c1e24d0780a2 0x1e240054eb7886a 0x18c472e89b69d77) (w 0x3b0617d86f69cbb 0x2c3a18ac3151bc9 0x3796335871b0642 0x2a325c8c1d51721)) (q (w 0x24bc58787f50766 0x116c70f8a850c62 0x18c44db80bb0efa 0xa5c60043b3952a) (w 0x284a3face1914aa 0xf1c43d873b18d6 0x174c2c585871532 0x26dc665892f0fea)))) (q (q (q (w 0x17d4700845b0c62 0x1fd61d98e1f150a 0xb7e23282df08c5 0x30ac3be88f310fa) (w 0x10543da8a9910f6 0x332c05d85c50fea 0x18c44db895308b6 0x1df23dac3b3152e)) (q (w 0x116c66580bb05be 0xb7e31889b7152e 0x1a2c2d380d5098d 0x1e9c69e84d11706) (w 0x21dc59b8ac111be 0x1e043be82df10ea 0x2964513892d1532 0x26dc22d8ccb0176))) (q (q (w 0x204406aca970c62 0x10541538e1f150a 0x5744088a988feb 0x2a143fa8a1394de) (w 0x26dc22d8ccb1c3e 0x284c54247f58c62 0x26dc22d8ccb1c3e 0x20445424a138c62)) (q (w 0x3ba404d48119c3e 0x2c4470c81470b5a 0xd3c0128c83078e 0x1f4c06a842313aa) (w 0x1fd450988111532 0x24bc70083b30f6a 0x254c22d8e1f150a 0x2c5c4624025854e)))))))) (q (q (q (q (q (q (q (w 0x32520a3c7531cb6 0x19c4bb43b381e6 0x37ec588809b0246 0xf141e382930196) (w 0x2314071814306ae 0x398c42881470766 0x18c44db892f0b66 0x338422d8e1f150a)) (q (w 0x7542868b868f6b 0x1b146f2450d9036 0x1434760877d152a 0x1ed467085b30fea) (w 0x2ec4978025099e 0x18c44db8e1f150a 0x2de44bb402592a6 0x164c3538753028e))) (q (q (w 0x13445c18a8d03e6 0x21dc33588df1b2a 0x289c49682df0efa 0x116c66580bb14b2) (w 0x7ce31889b7152e 0x2a140ea8c271529 0x1aec38d42df9c3e 0x1f2419686dd0d06)) (q (w 0x18544bb8a8d152a 0x2a5c70f8a851932 0x3864286c631136e 0xb7c2c985b30b5a) (w 0x112c40d89d50672 0x24bc20a81f31532 0x18c44db8e1f150a 0x1ed65878b5c85bf)))) (q (q (q (w 0x1b7434186bb18a1 0x393454c47f58f92 0x2a5434187f51bea 0x185454687530f6a) (w 0x164c22d8ccb0672 0x2a142d985ad1c32 0x2a5c31889b71c3e 0x131457888c48f6b)) (q (w 0x25dc3be80810cd6 0x2a6426888e90ac2 0x2964513892d19ee 0x332c70f8a850176) (w 0x2a5c31889b708b6 0xa743518b11152a 0x27541a783c50536 0x16b47008e190f6a))) (q (q (w 0x2a1449785930b66 0x1cba040c2df1c3e 0x2a3410286b1098a 0x18c44db845b1996) (w 0x1c4431f429d952e 0x16843e944c58e2e 0x180c30084c50f5e 0x79414c86131622)) (q (w 0xf141e38b170c36 0xa747208753028e 0x332c54b892f069e 0xb7c70f8a8508b6) (w 0x254c01289970102 0x180214ec631136e 0x184c5888603098a 0xf141e381e50532))))) (q (q (q (q (w 0x51c58b83550c36 0x2a5c4978e410ea6 0x387c542845b1996 0x2a5431889b705be) (w 0x254c01289970102 0x943bd8a8c804b 0xf1a012c29d13aa 0x20600c83550c26)) (q (w 0xf141e183570c25 0x1efc3e0808112a2 0x9467040818f1e 0x18c471f89b6804b) (w 0x16b43a68e56828f 0x13dc29e8dc30c7e 0x1b0c72087531646 0x3974546821b0d06))) (q (q (w 0x332c54b8e1f150a 0x25dc31889b708b6 0x26dc05d8ce112ce 0x942098a950c62) (w 0x1fb2012c45b0c62 0x33c468442998d62 0x366420183850436 0x1c6a14ec92f132e)) (q (w 0x1f245cf8bef1b8e 0x1d0442187bc85bf 0x386455c85af0ba6 0x1e3c49786bb0d82) (w 0x104e70f8a850f92 0x41c1e682211561 0x1a340d487431b86 0x24422785db0276)))) (q (q (q (w 0xa9c20982df0132 0x39745468683053a 0x72c497878f1c7a 0x2a5470f8a85004a) (w 0x2cfc2b48a7a820f 0x21ec07787531486 0x26dc66581071532 0x387c542845b0c62)) (q (w 0x814217429d804a 0x265c14e8a8d05bf 0x3bc2a28ead0922 0x41c54c887b0b6a) (w 0x387c54280250396 0x26dc54b845b1996 0x8f44a940258c62 0x10740f981078efa))) (q (q (w 0x387c54280bb10f6 0x944f6845b1996 0x2a520f9c631136e 0x24bc72085b51336) (w 0x116c31889b71996 0x275470f8a850396 0x944f68a9702b2 0x8f60f98a9919c2)) (q (w 0x386436e8cbf0a19 0x309c67e8cfb0b26 0x2a543e4885303aa 0x1dcc4f18a6f1c82) (w 0x56411e89d512a6 0x332c70f8a85125e 0x18c44db833b08b6 0x2a5c01289ed0f0e)))))) (q (q (q (q (q (w 0xf620f9c1f31532 0x332c0f98a8d1702 0x1e1c31889b708b6 0x7ce54b802513da) (w 0x7cc4cb86d91529 0x41a11ece5d151a 0x2a6443d841d01aa 0x5644ea823d1d6a)) (q (w 0x332c70f8a850176 0x18c44db8a9708b6 0x960f9802513da 0x26dc0128e3f12ed) (w 0x341c0c140258c62 0x9450381d7070a 0x7da06ace1f150a 0x3544f6410781a6))) (q (q (w 0xfd41ee899712a6 0x18c44db800907e6 0x39c53783cf004a 0x2a1431889b7152e) (w 0x179c5c840d59c3e 0x348c21f812f1576 0x1f3c195847b125e 0x281c70f8a8503ae)) (q (w 0x2b4c4ea40e7804a 0x1e744748b2101ce 0x75c195847b1a06 0x18c44db8a9701aa) (w 0x945038a950f9e 0x32f453785ad0b26 0x2e3a097ce1f150a 0x19ac33c8a8d1052)))) (q (q (q (w 0x150409789770efa 0x35405d892f019e 0x29bc31889b7152e 0x4be2c98a95197a) (w 0x4043ce8ba1121d 0x4944ea84151a06 0x25dc19580e708f6 0x164c2d6812f028e)) (q (w 0x26dc54b80d503ae 0x1f3c65e8a6f0c62 0x281c70f8a85152a 0x37d444740e7804a) (w 0x33c0f8866b0ea6 0xd7c3be8a8d0a3e 0x21540db8a7b15a6 0x213c54c805f0ad2))) (q (q (w 0x1f8c5b889d513da 0x11ec20a8d031576 0x2ec497825b0656 0x18c44db8a9701aa) (w 0x2ebc2888cbd14de 0x75c3e780e71486 0x387c5428025140e 0x26dc05d82e3152a)) (q (w 0x15a448b40258c62 0x24143bc805f9246 0x15402b8bbc81ab 0x254047890901aa) (w 0xe7a047c905012e 0x241402b80551c06 0x249a02bc05f001a 0x1542b3812903ae))))) (q (q (q (q (w 0x15c3bc892300a6 0x11546d64053920a 0x15c3b9809500a6 0x241404b808f074a) (w 0x15e3ba8b3a80a7 0x54467856f122d 0x24ba006c017001a 0x15a4339892300ae)) (q (w 0x1df402c8055122e 0x3600680530ec2 0xf0a00ac7cb0f81 0x1a0c391401782ce) (w 0x1aec38c40538656 0x2c14102836280ab 0xfe43ed40578672 0x19f401240598692))) (q (q (w 0x23e559802480bf 0x1a1204ac6490965 0x192437b40978c92 0x39e30b802481ab) (w 0x92097c61d0049 0x192455041478dc2 0x59e32f802482b3 0x920f9c6650049)) (q (w 0x198c01241f78cc2 0xa763348024847b 0x1bc212cc64904b1 0x192412a42e38c92) (w 0xd8e32488d884ab 0x1a1a1c2c7770049 0x19fc01243d98c92 0x10be34080248827)))) (q (q (q (w 0x92259c7750049 0x197401244c58ede 0x92e125802489ef 0x92286c61f0049) (w 0x1b6c012453d8dd2 0x168637380248ac3 0x9230bc6ed0049 0x1b8c012461d8cae)) (q (w 0x93e12780248c3f 0x92122c2450049 0x92401246318cb2 0x94612880248493) (w 0x92126c24d0049 0x2f34012437986f2 0x196661280248caf 0x9232ecb9b0049))) (q (q (w 0x219401244d389a6 0x19863248b0e8cbf 0x92331c8cd0049 0x334c01246659672) (w 0x19f663e80248cd3 0x9233fc6ab0049 0x352c0124681987a 0x1a1e5f580248d0b)) (q (w 0x92346cd550049 0x1b2c01243c98792 0x1aae67380248d47 0x92365cd530049) (w 0x360c01246db8fe6 0x1b8e68c80248dc3 0x92373cc310049 0x322401246e99866))))))) (q (q (q (q (q (q (w 0x1bc672280248ddb 0x9237bce7f0049 0x36940124495892a 0x1dbe3cb80248e23) (w 0x923bace3b0049 0x31c4012477796b6 0x8fe11f80248ef7 0x923cbce850049)) (q (w 0x2bec01247af9cca 0x1f6e3fb80248f6b 0x923f6cda30049 0x2cc401242898512) (w 0x1fd671580248fe7 0x923fbce510049 0x33b4012481196d2 0x210e44a80249053))) (q (q (w 0x92429c6491d2d 0x3574012486590d6 0x21ee6ce802490d7 0x92447cbfb0049) (w 0x3b3c01248959b7e 0xd761ae8024918b 0x92466cbb50049 0x2db401248d9995a)) (q (w 0x22864508024920b 0x34da476c8ed0049 0x1d2c01249098c92 0x245e6c680248e97) (w 0x92491cb970049 0x207c01249279bc2 0x14b62968024903f 0x1622012cc2d0049)))) (q (q (q (w 0x110c3e145898c92 0xfd456946498dca 0x1f603e89c0925b 0x194a497c2450479) (w 0x254e6f9866b0c86 0x259e70181111af9 0x2ac24bbc2eb04a5 0x3404d4997801a)) (q (w 0x8ee006823a8137 0xa3a3f1c00d0fc5 0x34580428f801a 0x26de0068b929337) (w 0x2daa443c00d110d 0x3431449d5801a 0x27b60068b708c53 0x215a40dc00d1035))) (q (q (w 0x343b64857801a 0x281e0068aba8edb 0x2b72081c00d0205 0x345104a13801a) (w 0x246e006891a9443 0x24aa265c00d0995 0x34246492b801a 0x289e0068aae891b)) (q (w 0x123a26ac00d09a9 0x34244448f801a 0x22d600688b48913 0x32d2521c00d1949) (w 0x346894a55801a 0x29be0068b9e94b3 0x338a33fc00d0cfd 0x3468d4a7b801a))))) (q (q (q (q (w 0x1f7600687dc950b 0x22ca546c00d1a85 0x346c848b3801a 0x2a5e0068dae952b) (w 0x6521d0c00d0741 0x346c44195801a 0xac600682b09533 0x1bda22bc00d08ad)) (q (w 0x343b746f7801a 0x8fe006823e8edf 0x39b23d7c00d0f5d 0x3473c4aa1801a) (w 0x1fde00687f6955f 0x2ff247cc00d11f1 0x3474a4ab1801a 0xafe00682be9567))) (q (q (w 0x2312447c00d111d 0x3468b48c5801a 0x2aee0068ed29573 0x2282249c00d0925) (w 0x345e248a1801a 0x23b600688ec95bb 0x35fa490c00d1241 0x347664afb801a)) (q (w 0x2c3e0068daa9603 0x373a588c00d1951 0x3431b4b31801a 0x2ce60068dca8c6f) (w 0x2e3a42cc00d10b1 0x3415c4b3b801a 0x2cfe0068e888573 0x34125adc00d1d65)))) (q (q (q (w 0x3466b4b69801a 0x2dae71c877c801b 0xc0a1d9c4f10765 0xecc62286c90a42) (w 0x167234dc69b0767 0x1d5c1bb8e8d0446 0x44007834919ca 0xfd45d38eec8d93)) (q (w 0x2db654e80f912aa 0x35cc5b8c73b180d 0x37b45984b8189b2 0x40403049119222) (w 0x20f45988415121e 0x5aa030c6c91372 0x2b84030873b0e9e 0x24442c9879911ba))) (q (q (w 0x2a743c0800f1702 0x2a6c36489b916da 0x1a9c34c8eb713ae 0xd7c56b863480c3) (w 0x25e462f83f50ca6 0xb24495831d12aa 0x11401f8a8f0b3a 0xce403084910946)) (q (w 0x1a9c54d86c91372 0xecc34c8eb713ae 0x394a030ca090d36 0x386c543416b9336) (w 0x26e454d8b6d02d6 0xf0c1a484370fc6 0x3adc4eb80610796 0x282434d83b30d32)))))) (q (q (q (q (w 0xd5c00f40618d4e 0x12cc3a8416b86aa 0xa9c2ce43b38a3e 0xa540288e908b3b) (w 0x2ec5b5469b8032 0x20f619487c48d93 0x3c4488c383003d 0x2bec0e088b49337)) (q (w 0x2dc04d4ad796b6 0x2cc61fa8d74816f 0x19a45b6cc4b0735 0x43404d4b81849e) (w 0x2e3e1aa8d96970f 0xac45c8c10d0731 0xfc471a446f88de 0xae622082b89727))) (q (q (w 0x281a5cbca0708f5 0x2aba493c92700ce 0x2e6e5218475087a 0x2abc5cfc0670251) (w 0x28a4080844313da 0x19b433e4a29882a 0x6b42324ba18cd6 0x2ec5614ba78836)) (q (w 0x2ed63b98db6975f 0x2ef619d83db06bd 0x4a25e2c0951ad5 0x2d43e24bcd955e) (w 0x281c5b78aaf0156 0x90c5eb83a1087a 0x2f5e5578aa08157 0x92c3ba85230dd9)))) (q (q (q (w 0x177c04d4beb870a 0x361c6f545df93da 0x28fa5f7c51511ae 0x10bc11e4bfb8cee) (w 0x30060a387bc97fb 0x2d0a58dc3471635 0x7044db4b438446 0x389a5cdcb9b180f)) (q (w 0x235a40fcb73103e 0x15225b9c34b069a 0xf745634c259602 0x30b608688ae984f) (w 0x22d415b813b10b1 0x356c0c142b79256 0x1c402881cd07fa 0x29aa42cc94f0fc6))) (q (q (w 0x333476b89b30206 0x2a243f181cd08b6 0x182618c94f00a2 0x31b410c822311c2) (w 0x2af42c288d7186a 0x30c40bc8c65077a 0x116c028807110b2 0x73421c843707fa)) (w 0x18621d894f0fc6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287856492972325566014228819009542),(1,124809335447700),(2,1148524020133937302),(3,126035128849273409461657641),(4,995364242830393397),(5,2341888177456319076855661271398141874608073662858923253766),(6,596745435989643792528123101237),(9,128657491853445),(10,77078245480487479047364798),(11,66800162143235817224806557),(13,128657491853459),(14,128657491853475),(15,131952268165252),(17,9003042532902391062676),(18,77078097816448050262253670),(19,94905178138069340432818202),(21,125358553686081),(26,73753035317166962457616517),(35,69218567076679453313663109),(36,89070240825351),(37,29017097570010325697396745),(40,102815948365981),(41,77380144848955215286116521),(42,77380144857965714686648528),(43,32644797613770723289374765),(44,1148524020402397338),(46,1396185707433091094),(47,132506789388390),(48,554655475318145275068488089628),(49,139653010686070),(52,92368641532036),(53,742796666782169733297973993489),(62,846776789799190556),(64,633902378211769004919182688412),(65,3547421),(67,125358553686100),(70,14942214005766452543494),(71,8892154899028178436198),(74,1630311),(75,131957033566311),(77,11678236816),(80,16107880533),(84,2535553765614793221825510685204486),(85,9076843025493803737251),(91,97318457319582),(93,974901),(105,1387155418501259283),(106,1144045712696524903),(107,8523669605),(109,65969186582495076837594343561932980230),(110,207993875130472236912331505668),(114,604171263131810597752248008732),(115,15369789542),(123,73751411787513495148535941),(129,53199119357137852752724021),(130,8322359397),(131,517280375533175857565062240456364024446980),(137,9076667379610173989008),(138,122060220588179),(140,963870386419851410),(151,15772442726),(154,140200283398294),(155,234973840395912376422046390803157348393671558875545618),(159,9445818464106941358256),(161,117110539018387),(163,140203907735654),(164,9408947495604309156015),(172,131956697014375),(173,73753035317191151377883269),(174,954832945695694908),(177,8523669545),(179,9076870068534930620518),(180,8449599694786998206597),(181,131953946157188),(182,116555279802452),(187,108207678930658481849253926),(194,792376530320781445275872280607),(196,589386341418315082868859843807320327069724),(197,73753182904656193365115084),(199,7748657933327505630536693407170591),(202,97318457319579),(206,73752924452054386326397076),(219,124524045456307010006327346),(237,9002826340875064844349),(245,75566940623001156505100451),(246,9224480056517621768355),(249,9076843043636752203878),(250,13134568226422339739683),(251,9076870068534930358374),(255,9372044971119771721854),(260,14228693133),(279,1026919682362613907),(280,8412566576908249350285),(282,1582191373794258791636246970105860),(285,1031449123533389956),(286,1071984267951915110),(287,869295344202203238),(288,14499618272979467206722),(290,92919941062758),(292,96218610196582),(293,100616656707686),(294,96218475946086),(295,100616522457190),(296,100617059360870),(297,819750800968704162),(298,783718705347706983),(299,2580791),(300,819750800901554279),(302,130870831952070099880812585),(324,1031424931995656294),(325,53332555767880),(327,75564800543957035869487248),(332,2535558722513401578514652368019492),(334,9076870065234516426854),(336,128654404575399),(338,4888526236156368524870305942093964),(342,114852565098880341893275685),(344,106114751733918),(345,959366236768223379),(346,14093884482798926438459),(347,8117436689976502100125),(348,1148550409084133545),(349,71636086715060426458071173),(350,968391029819654291),(351,7859263339387799576733),(352,4320618767556242464379806395039891),(354,14020088503153795276829),(367,38388006913683853471555629),(368,7748657933327505630536693407170607),(369,1080995317913337959),(370,115457101795695838296924199),(371,63473212966842433501781209536843579458),(382,38388006945207401595723824),(385,125908377288837),(387,8412679162495584509989),(389,8043699253277296402579),(390,285857938298936282707347226200775570227977466122092574),(391,14905257468874591666192),(394,77380661380311127191576749),(403,9445818464105129156753),(408,8855234388183685071007),(409,594281343638853625652685619364),(410,100067035119783),(414,207993875831552098353216012292),(415,9408663733092046110883),(417,72846230195429248162308136),(430,6267839036691043417734326883115061),(433,100067035111527),(434,6778445865),(439,103366241058964),(444,8449401512213265809510),(447,1098999270056042644),(448,125906699329699),(449,134153036538003),(450,16577388646),(453,93696104699460626340290579),(454,125906699329669),(460,104465886920854),(464,9076667379610375495846),(465,100617260531809),(467,8560158545546373832840),(468,9003056068992054100132),(471,11437553318590417379366),(473,75566866754954021261688934),(476,1148520721599053990),(479,139646433304617),(481,855787295844155546),(484,633902378027490720863659294822),(489,11806208973589176516653),(492,128108406833255),(495,37726427281084829913152651557617967969331724001309),(518,40545815116911910835777466752595411004),(521,128108473950310),(530,98960409075741),(531,66498963701488990584733843),(532,11437512782895236112425),(535,132506788896870),(536,73752887675677423552610452),(555,125908377051300),(558,4237311745022750506392440503135045280143114246),(560,96716463916148333144834080),(563,1753173),(567,9482495749231985631398),(575,89070240825411),(576,1603406818917769252),(577,135802639523997),(580,108312768168068),(581,109412279795844),(582,116009349562500),(583,124805442584708),(585,4462595634781988683334969405374588),(586,1044943977483362406),(587,968391030155403424),(589,11953868503918762827780),(591,9002979499000416452754),(594,116561924366468),(595,125358017388676),(596,1026942225304035460),(598,32644797613785567904186404),(599,12913153249393756520478),(600,1753287),(601,16577650790),(603,1966292),(605,1026909232438181952),(606,869298640253190172),(609,8670816494189718904986),(610,17114783846),(611,269902968788186869195566759980),(612,33551602663466231138893870),(613,112710814679172),(616,1711437685778513980),(617,8707894634869326946406),(618,120407396073604),(619,3383611),(621,75566940623005555088785586),(622,517249968732870609721648218416342255255558),(631,210015244697679),(633,465517444485211665817465389188),(635,135803042062438),(637,980563363678953434772801028141),(639,123159329734800),(640,106115020128413),(641,1908791),(642,1098984424232886429),(644,12913288357382577635358),(646,15235047526),(647,15301681255),(649,131956429430988),(650,117110606307475),(651,7919673385),(653,15301861479),(654,237713202851810149244262924306),(660,8080475632439965941907),(662,9003074083387744747622),(664,12214509622),(665,131403183644839),(669,1015893),(670,131407411535974),(674,120960574849172),(678,103366241058949),(680,9076622340864248823952),(683,122060220711062),(686,9371954913970765332627),(687,959372835784401053),(688,132507192090726),(693,14020097521898660306997),(702,14093884482798926389303),(708,334878395129018942157775482684239905013863),(714,1711436585126076507),(715,529870376669163829950157144080),(717,70126147164364327273922692),(718,131957302001709),(720,140203773485158),(721,1107986124989816982),(724,2150173130585465956269840052797468),(734,123160135106716),(737,1966165),(740,779215655408902277),(742,1648378493627318318),(743,100616521982053),(751,633902378359595176130824749200),(753,1008928926708973726),(754,1144037465621479582),(755,1144036915530088606),(760,58493130969887786238063657035741003806),(775,13134563722822712401961),(776,99517815881782),(777,122606016749714),(778,4612140932570844381229),(779,140203772993638),(782,131407277252710),(783,132507191599206),(784,38388006945207401260097577),(785,1148535015250239645),(787,696399),(788,9408924951217490362525),(792,128106460668006),(795,1031440325292630162),(800,11543420972),(803,1062977070777794724),(804,9445881516150320799919),(805,6863004039872313966650),(807,123152349585504),(809,131956697014313),(811,9003074083387744739430),(812,9408924972660584661094),(813,116561118240832),(814,9039949540095163703398),(815,9408884436961980653670),(816,11275149415),(817,71938096822548198619160678),(818,1103514411602354278),(819,5192901046120339846584829820281005),(820,1071984266945257574),(823,1153027620096835729),(824,37782732347126299540922406),(830,77077913394053206253109350),(831,869295345343004774),(832,1148550411500175462),(834,9445881521099397914726),(835,9003096605238198829158),(838,9076883580983482564710),(840,11806776430440088936477),(841,16107503721),(845,75565907353110007013286051),(848,1130529414847176891),(849,8892362071208375951462),(853,1085493416425791590),(854,123315045777652445849600045),(857,3449189),(859,2028404381750012634529708617285636),(860,8707908163813708046500),(867,8560320691627646886052),(868,16107995189),(869,9445881521096176820326),(871,130307430506668),(872,869287646882594961),(874,117110606307506),(876,1085493415888887944),(877,74357387276285060783947878),(880,9076883580981200863334),(881,9076829517442761146470),(883,842268249416818790),(884,1085496715363328102),(886,74357387307811907510091878),(887,8523653161),(888,9076870065235590168678),(889,1144046262788374702),(890,852055),(891,1031424931324412006),(904,9003042540048679772262),(916,11275083816),(918,123160269340827),(919,37782916828106973583417380),(920,948335822426856595646787330108),(933,9408924972660584398950),(946,1053962173263822902),(948,995408225913012252),(949,11437445230550093021225),(950,12819243169),(951,9408924968811555528806),(954,75566313294082264026914918),(955,9003074085041038983270),(957,1153061708111528038),(961,1711436585059000380),(971,855784545856962662),(975,1067481769849749549),(981,9002875902464957423680),(982,121506639339669),(983,8892154895179149541478),(985,141303285129407),(986,9003096601386150076518),(987,14227873876),(993,1153061708313116862),(994,7674638261117061832844),(1004,13134568226422339821604),(1005,77380144857966260482547814),(1006,108314177724548),(1007,14093884494344268242999),(1008,14647012050793696116740),(1009,106115691405456),(1010,1157550457016320096),(1011,14610172612439680614406),(1012,15089787958356128956422),(1013,12214665288),(1014,8560113507351143981158),(1015,3481897),(1016,8560149534498828394632),(1017,9076870066881837711462),(1018,1148518522239975526),(1019,869295345276100710),(1020,547232368000786668223638765713),(1021,15385134061506068627506),(1022,14794640053176776130566),(1023,15532708014095745040434),(1024,7859159751647963676829),(1025,3481959),(1026,1112484776747786402),(1027,8264979114614571147327),(1028,1396185707433091110),(1029,1787976333079535634),(1030,1098981675319500963),(1031,2580789),(1032,100616253915238),(1033,815240602996326472),(1034,3350811),(1035,869295345141883030),(1036,105564659490869),(1037,140200551866512),(1038,465518653890705178656339263620),(1039,42374091833204089992328416442924712032),(1041,14056981989648994025517),(1042,108312365498509),(1043,1098995419214921892),(1044,609136625364764877852272533606),(1045,1015905),(1047,15301861417),(1048,869294245496037524),(1050,3449129),(1051,1387177408666705940),(1052,1085497817693896837),(1053,1396149973036736550),(1054,7674714822310727131276),(1055,7859114700806403817619),(1057,8449433037409314996326),(1058,7859258830839765868692),(1059,1387138925356941332),(1060,70124191579785292424700040),(1061,3547437),(1062,1387141674270367780),(1063,102266795630643),(1064,9224227824150619988131),(1065,999899729503109192),(1067,140200551833744),(1071,6936768500367971164203),(1072,122060220809399),(1074,1031433178601300070),(1076,3547447),(1077,855784546461098086),(1078,3416379),(1080,3547451),(1081,89070240825423),(1085,824256599686299750),(1086,3547457),(1087,1107991623756079254),(1088,3252549),(1089,3285359),(1090,4685765761137155350569),(1091,132503030833310),(1092,14610298737421724516418),(1093,89070979162196),(1094,15053020595190753755202),(1095,8375637058864567959654),(1096,3318111),(1097,88521222914112),(1098,9076870068531105128550),(1099,89070240825468),(1102,89070979162236),(1104,77380661420814381813465190),(1105,89070240825416),(1106,774708206148550700),(1107,824258248349737096),(1108,3514721),(1109,756693807639068712),(1111,92369715380368),(1112,1607853793696514108),(1113,7932969247040450445456),(1114,106114751766686),(1116,3383655),(1117,3449191),(1118,1144003375592931454),(1119,8449410519962276364451),(1120,15237560108916392214578),(1121,1026909785281298532),(1122,604187585659791991528058142822),(1124,968391030155419826),(1125,963859390498111574),(1126,9076883580983482826854),(1127,954852191243370580),(1128,810737003167514676),(1129,864780198695960640),(1130,819744202422255670),(1131,1008895386771816544),(1132,68626385329631267472830494568373248055),(1133,12885696576),(1135,3416445),(1136,4888600513163336140453903810756748),(1138,309521885896220999688657412137),(1141,7859114698607246336027),(1142,633902378027206976493338108006),(1146,1277980),(1148,73752592523240602864861316),(1149,1908863),(1150,9408708775686597656746),(1152,1053962173800874068),(1154,9408924953966001070182),(1156,574463724540408509378176524391),(1158,65894279507321682803384404),(1159,1396149973036736534),(1160,9003092075247071150212),(1161,92370050875529),(1163,9408924969358224310374),(1164,1031427131153162388),(1165,7121285481251126616208),(1167,8707894651364685750405),(1168,633902378359595188225049870480),(1169,9408924969359163859046),(1171,72844901899249359837536358),(1173,7121285482900595490973),(1174,11363757329598631878676),(1175,8781695123062290407526),(1177,62870636635070970534658181),(1178,123153221943337),(1180,139652204838985),(1181,1080963427713982610),(1182,837764099160416317),(1183,134698496720948),(1184,8449446548206787207213),(1185,105563585749045),(1186,25942680003081725013854013281011702741382419578886),(1188,1153027620230996113),(1190,8449428533810962776118),(1192,131403183644834),(1193,73753330451569039173394473),(1196,860279898878763156),(1203,118209782374560),(1206,1053962173263708200),(1211,819752450236145826),(1216,102266661511229),(1217,114856365416451480232886332),(1218,15034138836),(1219,118210252169394),(1221,3144083010451462239192467322085426),(1222,1053962173263740972),(1227,6420241650806150021252),(1229,9003092075247071150229),(1235,1107986125593821331),(1238,1053962173263806516),(1243,132504104607902),(1250,1144006124372000887),(1253,6912663593),(1258,9076653868811560493200),(1262,105565599014965),(1263,1711436584052023349),(1265,4612235504314728464413),(1267,15034122336),(1270,140200686117008),(1275,9003078578194030895252),(1278,1053962173263904832),(1283,106115691372688),(1288,6778593333),(1289,869297544702042272),(1290,67405694964184562686656652),(1292,1148520721598988442),(1294,74357608907455764484284594),(1296,122060220809366),(1298,8191345281055680061597),(1299,129203489095812),(1300,631407757753757723539347513364),(1302,117110136520873),(1304,8892375584755768656008),(1306,135254830145683),(1308,38388006913682203868504096),(1313,9445818439364976763040),(1318,1098978926540390548),(1320,8117414155484147122321),(1322,75566940622974765004636292),(1324,1031441424804249748),(1325,11437512784544772055078),(1327,1098995419684724917),(1329,128657491853436),(1331,7919689801),(1335,132503030800542),(1341,9445881489759290106016),(1346,1058471818124632210),(1350,106114550341789),(1354,8117526774613701574788),(1355,950359038520238226),(1356,1148550409084174496),(1360,968369588738982036),(1361,14362091606),(1362,1753185),(1363,15034138720),(1364,1835222),(1365,14020088505351476314141),(1366,8117382639083049926789),(1367,12953436321),(1368,959382731254734996),(1369,8377167543998324164386004071276594),(1370,1148518522240098454),(1371,1603340847884836900),(1372,1022603459960732926370852069431),(1373,9003002017000365244573),(1375,193133457167108237248782532614),(1376,3416373),(1377,7919689829),(1378,77380144857964064948953233),(1379,1711436585125773371),(1380,3449141),(1381,117660629770304),(1382,98967589756989),(1383,2150158270771006118228631549427716),(1384,11437841596249796960306),(1385,1387141674270367764),(1386,3481957),(1387,1153027620096925869),(1388,14362771575),(1389,7919689769),(1390,8560068465856641007774),(1391,1026915284316102803),(1392,3383607),(1393,1400655222401368112),(1394,103366241099909),(1395,75566940623001157109244051),(1396,852071),(1397,4612122903329330618397),(1398,1040488),(1399,1715907196317302816),(1400,8560320698775009304709),(1401,102261628657722),(1402,7121298999746791547037),(1403,9002857884217620324500),(1404,11363649245956488470569),(1405,1153027620096925872),(1406,8892375604550803300525),(1407,8892375584755768672420),(1408,108312969625746),(1409,11363442076524667445268),(1410,11363649245956354228269),(1411,11363757354887399489581),(1412,11363464594523139973161),(1413,9445818439365110866079),(1414,9408924951217222058144),(1415,124829523920987906051104823),(1416,11678261405),(1417,77078245457966733004128426),(1418,11363649245956488470573),(1419,134155184283795),(1420,309521886043619291002078380058),(1421,1099004215442186373),(1422,1711498158918287420),(1423,1108007568553976006),(1424,3547445),(1425,8892375604548789969060),(1426,633898146455067160037731631249),(1427,73752887702700121030017228),(1428,3449143),(1429,99517413531805),(1430,122606285217940),(1431,8892375578158967365768),(1432,14020097521897922011165),(1433,11401092210096583131246),(1434,4686036000204541804589),(1435,3383679),(1436,584378730055891841214181515404),(1437,38552257076983496145163337105691549732),(1438,37782916774043986845630496),(1439,9445818439364976795808),(1440,11843341154166113714198),(1441,9002857884217955950725),(1442,117110539198633),(1443,135803981758645),(1444,8560320675133026279587),(1445,8377244297794979301006968348926005),(1446,6913040439),(1447,14020097521898190503981),(1448,11400380600668360351776),(1449,1908854),(1450,7121298999746791547040),(1451,128099816112168),(1452,77380144857966264442167465),(1453,9445602263834016719008),(1454,852023),(1455,7121294495598011400220),(1456,843877),(1457,1711436584052031539),(1458,995415378645057565),(1459,563000534916046868),(1460,9445602263833748250784),(1461,16107995254),(1462,7748489607334336541080172905840758),(1463,1044931881915932808),(1464,117111143162004),(1465,1008905834346872928),(1466,4949504701120663904890212757184717),(1467,1607818055877279780),(1468,9003074085041038762147),(1469,94905362591999278646181930),(1470,8264956585624875335776),(1471,1391681010508718133),(1472,63475626845951724394519941797177639014),(1473,1711437685778645052),(1474,73753035317191151713566853),(1475,100616992120976),(1476,1387144423317872676),(1477,11363757328498919055396),(1478,11806208974139200823344),(1479,1008909132881756256),(1480,104465886920863),(1481,11363649242107526488084),(1482,64079451742694310860136532),(1483,9445602261084499345552),(1484,8892398119796603650144),(1485,9445818439364976763041),(1486,9003096604688644874436),(1487,92919471194257),(1488,77077913394031764634935397),(1489,3137845),(1490,38388006913679454955257901),(1491,11806208974139200626717),(1492,11806488200064943972400),(1493,11806488200064876847136),(1494,1441240395807178812),(1495,6913040437),(1496,138003005153428),(1497,9076784490794282647605),(1498,1153061708312830135),(1499,1108007019066613958),(1500,11806479210458210877469),(1501,1108007568553951391),(1502,1387141124380196893),(1503,1026913077574344741),(1504,1711436585126092860),(1505,940942028866989159237881798692),(1506,118211795673191),(1507,1396180759362289671),(1508,118209782366374),(1509,93697912953311692188999730),(1510,106114550251656),(1511,1387141124380270633),(1512,1032479775680835256241600561188),(1513,119859250946199),(1514,128655344099495),(1515,968380034435063956),(1516,6494015113553260060823),(1517,4899381289),(1518,1053963823134769180),(1519,9445602263832204599433),(1520,118211594469559),(1521,1053962173800874181),(1522,17047142519),(1523,1144042409799172198),(1524,118209782268051),(1525,75566313294067420150177894),(1526,1031427680909017257),(1527,67707705058170881143226464),(1528,122608030015634),(1529,138003474981060),(1530,14093884494344268292155),(1531,13208400242012121243718),(1532,14462598659850004201478),(1533,123152349569120),(1534,8892402609102311964774),(1535,11363757329598632009764),(1536,77380661420849022000414822),(1537,309517654655852345188011106340),(1538,8043618173639388725384),(1539,132504104607905),(1540,959374484917485716),(1541,860280448701612165),(1542,1711436585125814331),(1543,470472529963214962081739735177),(1544,11437512780696078565398),(1545,1008923425392205920),(1546,9003069581441411424420),(1547,105560163524672),(1548,9002853380617992962196),(1549,1080956830174298249),(1550,14363033697),(1551,762643608161497164995828817970),(1552,1711436584387567645),(1553,125358553464929),(1554,73752334255314422256009362),(1555,1711436585125765173),(1556,8117414164280441471121),(1557,14093884498194169839678),(1558,824251101524254864),(1559,138003474981012),(1563,38388006873147058308923428),(1564,74357940935343790536409266),(1565,9445818439365110866080),(1567,117659959255191),(1568,1026943871617933408),(1569,12885598272),(1570,131957100593356),(1571,131955422699664),(1572,11274985512),(1574,11363464595622852927529),(1575,73751522467977937070317716),(1577,309517654655852345188011122724),(1578,1044950023857815697),(1579,9076653868811560542377),(1580,73753035317183456407363748),(1581,17046683733),(1582,73753035317191151377784965),(1584,2251600032976984778332598683672619),(1585,1107986125795147926),(1587,14362787959),(1588,66196547783655892404306060),(1589,1098999269653364869),(1591,15302434957),(1593,125358017388681),(1594,9445818464106203160752),(1595,8892375604548789969065),(1596,10662569380665836568582),(1597,1835093),(1599,9445881518900375281854),(1600,73753035317191154599231620),(1602,8670825501388973645981),(1603,7859159751647090278440),(1605,77380144830940816776732848),(1606,815240603533221972),(1607,122060220711095),(1608,1098981675319533731),(1609,7010586999660775391376),(1611,11806208974138261184544),(1612,2398355981899552628777),(1613,869298093987987519),(1614,1012658528587207463445446500358),(1615,13134644787066249257001),(1616,117111746961541),(1617,8154415749262129758261),(1619,1860053724232704050),(1621,103366241132677),(1623,11806479192865353621549),(1624,14093884496544901898271),(1625,4259615216634865379300079022350520556188090398),(1627,1098981675453816980),(1628,8707908163812835491988),(1629,134152566636691),(1632,100067638698036),(1633,4237577169921246848400250581401117624841248774),(1634,89464348029142593159110664),(1635,8322359337),(1636,9003074083389556687011),(1639,14093884494345341984823),(1640,864790645130305600),(1642,71946939985828455861025151938879479814),(1644,9445881518900375281886),(1645,13134568228071808999492),(1646,1711436583582261277),(1647,120960574849045),(1652,1153061708313092311),(1653,1107989974220185766),(1655,9445818439364506919072),(1656,6936818032266821402764),(1657,9445881518899972260015),(1658,124808865546388),(1660,959369537115234468),(1663,73752739953079104916455520),(1664,9003038049645876625612),(1669,843849),(1670,11806353092076122857503),(1671,14056968488198980911154),(1672,1026937274548166740),(1674,1098999269653110932),(1678,8707908163813372436644),(1679,1107989974220054691),(1680,106389051217826614904102941),(1682,1098977826827436165),(1683,959370087005331604),(1684,1098999269787607236),(1685,1098999269787607221),(1686,7896021708000048857174),(1687,11806479192865823391789),(1688,117111143178404),(1689,38388006945207401595723808),(1690,7822234731705210650708),(1692,75566645439072129009574063),(1693,3568263527607189239452275158109090302256349190),(1694,1711436583984922653),(1695,1711436584387829820),(1696,117110941655190),(1698,4612235513111291207721),(1699,1711436585058664493),(1700,843817),(1702,77380144817418470874783913),(1703,837725059920863261),(1704,8560320691625230835845),(1707,107598382910851808959569961),(1708,125358687707222),(1709,1008895387510153312),(1711,1148539965200285894),(1712,517282373127514354978265486303899595235334),(1713,7919673417),(1714,10671521928),(1715,100616052662408),(1716,314474552747727231760134938660),(1717,118211795796151),(1718,9261364524271848161428),(1719,5071211541165355067697820354396340),(1720,6752287546632903573640),(1722,14020097521897922068509),(1723,15301787689),(1724,7919444009),(1725,968389380887961732),(1726,10738647173),(1728,53171067135856878937267547814341345286),(1730,9445881518899100082366),(1731,8264956589474239889504),(1733,105557411668009),(1735,9408965512754818982063),(1737,73753109099656702850211988),(1738,14020097521898190544941),(1741,1044961019443880069),(1743,819750800968704165),(1744,8560081978854747472005),(1747,6778429481),(1748,9003038045797384093828),(1752,864790091280154665),(1753,56825417187140972093513861),(1754,16107618408),(1756,77380144857964064881901729),(1757,1107986125593821343),(1758,11806353092075317469213),(1760,122060220711091),(1761,1112518865903722660),(1762,1144042962843959422),(1764,72846230087339015056490629),(1766,92369782382724),(1768,9002826357370692731013),(1769,92919471177873),(1770,11364032118995359801380),(1771,135254360244371),(1772,9113736533434378256516),(1773,1144036915731415198),(1774,75564874335441879278411949),(1775,1112518866104737967),(1777,1085497816955330684),(1779,314474552673940234574508777517),(1780,1085497817693896828),(1782,66498041368780108037496965),(1783,56826413392396192471875724),(1784,17046683745),(1785,852021),(1786,9003096604688644874404),(1787,14228570166),(1788,17047142504),(1790,12214607926),(1791,118209782390847),(1793,118209782374532),(1794,1062977070777671843),(1795,1098981675722252436),(1796,959370087273767060),(1797,16106987561),(1798,128657491853384),(1799,117110270763177),(1800,123152349528105),(1801,69824693149756),(1802,12080390196),(1803,1107986125593690260),(1805,1966177),(1806,1053968221517553861),(1808,118209782366356),(1809,579421832369809290518511001762),(1810,15301681193),(1811,1053965472738410592),(1812,1053962173935091798),(1814,116559507677268),(1815,75566940623001156840734867),(1816,604185469892033728732838142116),(1817,815242252061605928),(1819,9003038045797384233108),(1820,16107995241),(1825,1031423831544315944),(1827,14227873864),(1828,11806479192865823367209),(1829,170428463505415),(1831,5172633493308538213648956292317342),(1833,87970863521925),(1834,87971467501701),(1836,1148518522240180368),(1837,125908847075461),(1839,77380144857966264442298513),(1840,1026937274548273236),(1843,66498779238551853317988485),(1844,1053967671761666148),(1845,1736801),(1847,4686035998006323896349),(1848,1148548761561784510),(1849,118210453528759),(1850,73752887671172173785104521),(1851,9003038045797384093833),(1853,93696104951668803683893295),(1854,1098999269787607188),(1856,140200014921887),(1857,8376949639954709760927775741894696),(1859,427446166400878266673539187374803858604072),(1861,1387177408666705956),(1862,1080989816798355602),(1863,122060220711071),(1865,14295408668),(1868,1860056473011773490),(1869,52894600262762031548563522),(1870,1026943871618039904),(1871,6715430087282637553718),(1872,815240602996211784),(1873,9113754549483296104617),(1874,9002965974457504833620),(1875,12147925020),(1876,103366241058844),(1877,4612235504314862706717),(1879,16107094057),(1880,16107503734),(1884,9002853380617993003156),(1885,285875021662148324145813390746287816762853736939954182),(1886,100615448395862),(1887,73752887671172171906056329),(1889,117108726964357),(1890,9261364529220120387771),(1896,9113790576080688160972),(1898,1026941675614929037),(1900,9003038045793223336068),(1902,8449451058406706356308),(1905,74357940935341590908985522),(1907,314474552747727231760135004205),(1909,896319142197739652),(1913,118210252169397),(1915,100063477801014),(1916,15301640277),(1919,125358553464905),(1920,15302557796),(1921,12080291892),(1923,100064081780790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480637 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b43c382ad0755 0x218c5608b8b11be 0x2a244c983f30672 0x1d4c73e8aa8855b) (w 0x287c492810714d6 0x41e54483f314a6 0x10de26281470f7d 0x33c5c58203020d)) (q (w 0xce45828a8306c2 0x164c544899307e6 0x36e417c8aae820f 0xa0c03387e308f6) (w 0x2a2a101c32b04f6 0x41c10187cb09a2 0x2a0c46f8a870d06 0x25cc5c581f1160a))) (q (q (w 0xfcc4318ac11612 0x27a419c8a891326 0x41c3d04203855a 0x237c1f98463055e) (w 0xce44318ac11716 0x264c54482031406 0x1322083cae110ea 0x13445c1857709c2)) (q (w 0x1e0461587a71a8e 0x1d2a101c3f30176 0x3a74156c05f01ce 0x2cdc47182031516) (w 0x8dc42a8ac9150e 0x287c4b98c4d0ed6 0x2a244c983f30176 0x41c41d82330672)))) (q (q (q (w 0x2b545fd862e846f 0x1ac41028b0710b6 0xab448b8a830c16 0x80a157c3391512) (w 0x2ec47188f105ca 0x2bfc03142e58f02 0xb945648b8b03e2 0x2a1c21782af1516)) (q (w 0xce454480bb143e 0x193c3be42af8466 0x15a264c0bb05cb 0xaba02bc3f30d62) (w 0x41c41d82370992 0x186c24741079326 0xabe05d8934846f 0x107c26e8c9d08d1))) (q (q (w 0x22342d48a030842 0x10dc26f85350f96 0x1cac3c28a8b0c66 0x1e6c5d286150efe) (w 0x294c50f89251a8e 0x238c43c885b15aa 0xce458380571592 0xfcc20a86b1040a)) (q (w 0x41c5438a831512 0x9245eb460b9326 0x7c406783791552 0x2a241f98bff06c2) (w 0xcac4c9860b0672 0x2a1c08384231406 0x279a317c2af12e6 0x2c5c535472b8ea6))))) (q (q (q (q (w 0x1ddc32b8b0118f6 0x1a9c2c9872b0a5a 0x2b24471879b0f3a 0x2a241f987810c5e) (w 0xabc4b9860b0d06 0x16fa317c993150e 0x152409284eb1622 0x2c5c071810b1ce2)) (q (w 0x2bc446b85231552 0x197c44a89e70ea6 0x18bc5458147098a 0x1a0c083841501ce) (w 0x2a1c15789730c16 0xabe3398df2820f 0x18a2083c4c9020d 0x15bc535460b951a))) (q (q (w 0x2545548d6b0c53 0x18be08389d1147e 0x1cba32fc6751be5 0xfcc35882050cda) (w 0x1dae5088a3e8e57 0x216651f8bdb12e5 0x4443b58a830dee 0x12c35a8cc2922f)) (q (w 0x238c1328c97184e 0x106420d87ef10f2 0x2f3c64c885b1592 0xc140fd83f30676) (w 0x99625889048097 0x274431789171551 0x19ec5764107820e 0x19b43068ee68833)))) (q (q (q (w 0x2df4092441b87e6 0x26cc11f88111afa 0x3d44f3462f820e 0x245e08389b3120b) (w 0x2abc5038c0f0241 0x2a361a388170da2 0x1e1c545813513d1 0x25cc0fe88e51ad2)) (q (w 0x19b43068917151a 0x26cc4c98a890c5e 0x2aa2317ca83020e 0x239608389b31de6) (w 0x25146588c790371 0x2cdc04187a70dae 0x169466e88dd11d2 0x235c53581dd1022))) (q (q (w 0x249406780e101ea 0x1e044c98a53143e 0x2a2408389b30eb6 0x27a4557809d024a) (w 0x105421a843d140e 0x141458d894f11ca 0x2a2c22d862f0eaa 0x41c4d98347000a)) (q (w 0x253c241887e800b 0x141f083f713d2 0x41c4d989931512 0x120e0e9867e800b) (w 0x1600281111551 0xa8429984d91c9d 0x19c47028a828543 0x2a2412d830504aa)))))) (q (q (q (q (q (w 0x8cc08389b31326 0x18be03382828a0b 0x26c28289731b0e 0x1c0438386e5028e) (w 0x1f043e387d70df6 0x4341508a190e5a 0x4d41dc8ef30212 0x18c4f487730896)) (q (w 0x2a24392877f0f0e 0x280c08389b3068e 0x37fc7244135800a 0x23a43af887d14ee) (w 0x264c1f6879b0efa 0x41c4d981351512 0x3922150c0051406 0xe7441a841510f2))) (q (q (w 0x235c0f8810904ce 0x2c6c073805f0c7e 0x1ac45438a830eaa 0xd1c54482a10d4e) (w 0x264c18281071366 0x93c70880051406 0x35244b982330ee6 0x87c67f42a192e6)) (q (w 0x28fa282c7551636 0x1d7432a862d096a 0x22e4359866d0c1a 0x1ac43cd88dd11c6) (w 0x92c12185051506 0x264c1f682330542 0x26cc54480051406 0xdca09ac135020e)))) (q (q (q (w 0x1d5c07a8623081e 0xe7c1dc8111130a 0x141a38773026a 0x18a09ac1071366) (w 0x1409a8a8b0eb6 0x16946958a6a800b 0x24d209aca890b26 0x144e889730ec2)) (q (w 0x26cc3ab89e68543 0x13ac2df43b9820e 0x39f42a48743176e 0x29ac07a8ab1145a) (w 0xa8451f80950ade 0x41c4d983b902a6 0x27a421683de896b 0x26cc3b083370692))) (q (q (w 0x264c54483f7020e 0x28fc516862887bf 0x1e7446e84b507be 0x144e8854f026a) (w 0x41c4d98a8b0f02 0x264c54483f70542 0x1a0c54341358772 0x4d609a8aa68773)) (q (w 0x14046c3851513cd 0x4d44a784070542 0x144e8876100c6 0x367a09ac1071366) (w 0x19f431f83df85d6 0x2bea25ac2ad01ce 0x74c4f6450187f2 0x2d72282ca9908ea))))) (q (q (q (q (w 0x188e00289d117f6 0x151a314c1d31ba5 0x19c63ab86559562 0x2a1c53787130d09) (w 0x190c31f82831212 0xd2c5b980650772 0x87c1ba874d0e92 0xa8409a80050eaa)) (q (w 0x2a0a002c1071366 0x26cc48280050c46 0x8341ba4005820e 0x10bc57f41078696) (w 0x20209ac20d048a 0x2063e581490c16 0x5263ad8bfb0ef9 0x2a2a150c75d05c9))) (q (q (w 0x1afc16841498292 0x2c845c442e5852e 0x182e6b0877c8773 0x92c311c353134d) (w 0x182c33689d1098a 0x2b8443c88e30efa 0x18c74588551592 0x235c4d98a830176)) (q (w 0x82c10b82190436 0x294c50f892503e2 0x2a244f4845b000a 0x396417c82588cfb) (w 0x13fc3a6861b0e3a 0x1d4c363852d0c7e 0x296a36bc6830642 0x1c1e4f489d1100e)))) (q (q (q (w 0x19c63d86d714d5 0xc8436186d904f6 0x116c0318005150e 0x2a0a031c77d0cd6) (w 0x18e3be806317f6 0x27441a3811110f5 0x1d7c3b089b314ee 0x20da36bc0bb0eba)) (q (w 0x218c3ce8ac10a6e 0x335400080a911d2 0x19f403140a98f0e 0x15a453b40638dae) (w 0x19f63b58a828a6f 0x143a9864f0f69 0x193e33e8df313ce 0x26cc10b8cf913cd))) (q (q (w 0x2a1c03180050c9e 0x2944147817c80c7 0x5e42c9898a851f 0xcec1ee87870306) (w 0x135c59b800a8c9f 0x2d9c61b88dd15c2 0xf743c380bb13be 0x7c4745400b8676)) (q (w 0x21bc1798ac90596 0x2c641d6809b0d4e 0x164c0be812d033e 0x281c54589d10016) (w 0x2494327807113da 0x1420482a7143e 0x2a241ee8787082a 0x217c613464f8676))))))) (q (q (q (q (q (q (w 0x2b2426b88e30756 0x356c41b820b10aa 0xf7419d864f019e 0x105403089e90f0e) (w 0x224c5958af51366 0x10240a9831d1512 0x18600280631406 0x1df40db866d1d05)) (q (w 0x4f4160464f8f0e 0xe2457081b68583 0x1b4436c81011506 0x18c501800500ce) (w 0x1844a783f50176 0x274460983391512 0x10d43f18a8b0fa2 0x18c50184150876))) (q (q (w 0xc740818a6b16aa 0x18c501800507f6 0xfec18e8afb1512 0x19f60318a03000a) (w 0x198c30b861f0fa1 0x2abc23882930992 0x141fd831d15f6 0x132633e80631406)) (q (w 0x13244d98bef13cd 0x18c501800507f6 0x19b45cc8a868993 0x2a2c3b180050efa) (w 0xa541aa88fd0596 0xfec26486e70416 0x140318a03063a 0x1d5c4068bee8993)))) (q (q (q (w 0x142028c7b14d6 0x193a331c0631406 0x193e3b3834107c6 0x1d4c51f82af0f69) (w 0xcec54189e314d6 0x2a1c33189b30292 0x13244f48787000a 0x186030894f1512)) (q (w 0x9f20a4c78d0bbd 0x2bc05a82cd17aa 0x1b7471381490bbf 0xc5438d8dc309c6) (w 0x1b0c3418b231a9a 0x1324002831d0436 0x1840318a030f96 0x27b4585809a8cc7))) (q (q (w 0x1c6c39186dd0bbe 0x1324002831d062a 0x1840318a030f96 0x1d1c6eb8588862b) (w 0x363c46b87490e6a 0x26c03282910c92 0xb345ea8b0b04f2 0x1f2c2648005063a)) (q (w 0xc5421780950cc6 0x1840318a0313da 0x132427484fe8993 0x26c3728cf30e3e) (w 0x1418e89ed1616 0x1840318a030f96 0x200c0bb871e8993 0x20ec1668867015e))))) (q (q (q (q (w 0x105413c823306c6 0xae44a4806713a2 0xc740308ba10f96 0x1d740318a03000a) (w 0x198c541842f0c1a 0x29ea057c4c9062a 0x26cc20282d3015a 0x1418e84c9015e)) (q (w 0x1840318a030f96 0x2bc3b88aa6815f 0x177429b40af80c2 0x2c2c51f809b0c92) (w 0x18c50187cb13da 0x2bc35e86c51c4e 0x2f20bbc061000a 0x19c16382830e1a))) (q (q (w 0x1f2c18e850503a6 0x1840318a03000a 0x26ca030c177015e 0x2a0c03082170ed6) (w 0x18654380050cc6 0x205a031c927011d 0x2be557824717b2 0x5de18f83110135)) (q (w 0x2a61f480a91be5 0xb22163c06110b1 0xdca188c3fb1256 0xc563ab8347080a) (w 0x25cc34084191515 0x2a1c1508a3f00c2 0x40447583ac8993 0x207c545805d085a)))) (q (q (q (w 0x127407384c90962 0x17c3bb8b010a46 0xcec1ee87870426 0x3a2c42a84d715c2) (w 0x1d4c361868703e2 0x2a1c35589b313ce 0x132654480050542 0x17c3bb855d1601)) (q (w 0xa8436186870426 0x144f38753150e 0xecc29b44e9903e 0x1d4c1508a3f01ce) (w 0x160c2a3450593ce 0x148c25888cd1c3a 0x1cf434382131602 0x1b0c150805f0eee))) (q (q (w 0x279c3a98005150e 0x27a426489d109d2 0x127407385050d42 0x17c3bb8b010a46) (w 0xa8436186870426 0x279c0028753150e 0x13a621688d88993 0x3a2c42a878713a2)) (q (w 0x7c41138b8f13d2 0xd4c54486ab1366 0x39c10987771602 0x1d4c361868700be) (w 0x1415089e70e86 0x1c1c5014505950e 0x2a2c15684b50466 0x3a2c42a8ae10a0a)))))) (q (q (q (q (q (w 0x1845c7835313d2 0x26cc05d822703e2 0x1ddc5808a890d56 0x1b0c343821300be) (w 0x279c3a98a870542 0x2c0407184c9000a 0x1d4c34387770426 0x279c00286c300be)) (q (w 0x26ca002c2a1150e 0xa864f382c701ea 0x3882163c3fb15ad 0x27444d984b5868e) (w 0x1df45ae80bb1552 0x1840028c410542 0x14415f8aba800b 0x13e427e865080c3))) (q (q (w 0x2ec5338a368543 0x195c58b8872857f 0x19dc52b87530606 0x1e6c3be85930d4e) (w 0xfa447788df09a2 0x27ec53084ef0f02 0x2f6c4b582bf0176 0x2f2c1bc44c98a3e)) (q (w 0x21a406781f114ae 0x23cc569835f036e 0x2984277835d1566 0x25ac15f842f0176) (w 0x10541e7833917b6 0x18c23d847d1392 0x13243e7832b03ae 0x15bc5278a4b0a3e)))) (q (q (q (w 0x29742b880050ad2 0x132615f8bdb12d6 0x1d1412486850135 0x1dbc2588659047a) (w 0x29940a387c9158a 0xafc52e842f0992 0x15c40028bdb12d6 0x6c0098872857f)) (q (w 0x13c468e44c9803a 0x7460e8800489f3 0x1227ec7cd0009 0x73c00245058f9e) (w 0x72e0e58004839f 0x1229bc5b50009 0x16dc002455d8f92 0x16ce2d980048b13))) (q (q (w 0x12285c50b0009 0x175c00245b58bea 0x174e2e980048b6f 0x122eac5d50009) (w 0x176400245d78bb6 0x176e2f980048bb3 0x122efc5f70009 0x17ec00245118a22)) (q (w 0x17d62fc80048be7 0x120ebc1d70009 0x17f400245ad8b5a 0x16be2d780048bef) (w 0x122e8c5d10009 0x70c00241c5838a 0x6fe0df80048387 0x120ecc1d90009))))) (q (q (q (q (w 0x182400241d583aa 0x17ee2ff80048bf3 0x122fec6030009 0x180400245ff8c0a) (w 0x1630380048c03 0x178a2dec5e90b79 0x17a42f245e38bd2 0x144e2f485128bcb)) (q (w 0x1f5a27fc5e909fd 0x17a42dd46038bd2 0x16fe2f485be8b77 0x1f42302c5e90fa9) (w 0x1a0c63b45e98bd2 0x18263e586488c0f 0x1f7a324c3e51629 0x1d9c66746518ece))) (q (q (w 0x198e0e9883c8cb3 0x2021eac3d5174d 0x13345ba40818876 0x1b4604888ec8cfb) (w 0xb820c7c789031d 0xfcc16f42e18f12 0x1b5e3c38b1885bf 0xa62006c45b0019)) (q (w 0x10b4743429983f6 0x1c363b38ab88e0f 0x1c82392c7671d75 0x1cb604d89b70c3e) (w 0x17ec2fc819b03b2 0x1dbe2db85968ed7 0x1dfe3b885b719b1 0x1f262fe80b90bf5)))) (q (q (q (w 0x1f3628585b30bf5 0x132466c8aed14c9 0x132652e87cd0b5a 0x13243e7c51f164d) (w 0x2142b485970966 0x12fc25c808b0112 0x1d5c33b87cd0982 0x295c52e82bf1356)) (q (w 0x147c6af44c9946e 0x28dc2b480950b2e 0x22ec47884ef14ca 0x2143ae866d0542) (w 0x12fc25c808b0112 0x295c264860d0982 0x132633d8a368543 0x21ca3e8c569149d))) (q (q (w 0xc0c22b810b042a 0x15a42cb851f1442 0x12e40458089010a 0xafc4d584c1097e) (w 0x115a150c2a1146e 0x165e15f89ab043e 0x1d6c3af876f14c9 0x12e40458089010a)) (q (w 0x1f42042c4c1097e 0x19ec5768a650b6e 0x28dc150859712d6 0xa84042877c8113) (w 0x22e0eb8124810b 0x295c0428677146d 0xafc51b40858112 0x2ac439840899356)))))))) (q (q (q (q (q (q (q (w 0x29843ab80f503b6 0x25aa0edc75b09de 0x22457681db0992 0x157452e408993f6) (w 0x226042808914ca 0x214044850514b9 0x2142b88a36810b 0x22610f8cba810b)) (q (w 0x21ac125846b04f5 0xd1c209821f17da 0x11142eb87c283b7 0x2143138a4a8543) (w 0xafe194862e810b 0x1d42194c88705a5 0x30e225cc58d0b1e 0x10fc45a44bf8b0e))) (q (q (w 0x290a260c47708fa 0x7471144c99736 0xcc604c833089df 0x1fca2c3c1d9140d) (w 0x64115458d8496 0x142c2fc4019801e 0x189e2ec85fe8b2f 0x1f9a3b7c1e304a9)) (q (w 0x21444447d1810a 0x236042808c8fab 0x1ff23ebc08517f1 0x2143f447df810a) (w 0x1fa6042888c8fcf 0x16a2120c0850481 0x21426345a9810a 0x4de0428136898f)))) (q (q (q (w 0x34ea22ec08508b9 0x21411a47fd810a 0x200e0428d80846b 0x1372403c085157d) (w 0x21456744dd810a 0x1ab604286ac903f 0x227dc08509f5 0x2140c44001810a)) (q (w 0x20f60428cd48313 0x182a025c0850095 0x214054460b810a 0x2a60848c62810b) (w 0x29a23f0c7e10fa1 0x19ec51d48599c42 0x27343b0877d10bf 0x16cc2d6876490cf))) (q (q (w 0x16dc2ae8cd890e7 0x21ee3ac8be518ce 0x1f5624d88810fa9 0x152444c4c51801) (w 0xe143a840558ac2 0xd24207488d868e 0x224e1148d2518b2 0x29d445dcd1115d9)) (q (w 0x16cc2d68dc491af 0x1d4c6fa8e3091b3 0x7640e2872c91cb 0x3844e2472d8a0a) (w 0x2f240888e211afa 0x1792475cbe5068e 0x39d460448ed8b16 0x3d43ab8e370256))))) (q (q (q (q (w 0x17e402a88d891e3 0x934346405580be 0x176445e8e1d0136 0x17f458b8d290ba2) (w 0xc0c3a9805f0966 0x15602a85110a3e 0x23f65f28d791491 0x241604d86df0e35)) (q (w 0x2a02484c0f50249 0x2ec3af89bd11d6 0x245e0488c2c91d7 0x7541a381110aa1) (w 0x1d7c47589bd1502 0x23f43be87590176 0x2c021dfc3bf1be2 0x1a94374801903ca))) (q (q (w 0x37d45ce86bb0f22 0xa3a0f2c0e70ac2 0x2bb2147c7930282 0x1a2c263475990be) (w 0x43c04d48eb89c2 0x24960b68a6c91fb 0x5f40c1813d1729 0x1db4164492780a2)) (q (w 0x100c480890d190a 0x1db46ee8194921b 0xaec058809a832b 0xb4c16484ed0526) (w 0x1cd409d890d032a 0x88c07b8aad00ea 0xa3c4938427119e 0x1442018349191a)))) (q (q (q (w 0x3de1c2858c8163 0x2d6c23a81d90fc5 0x167c61b419587f6 0x2f0431942bb87ea) (w 0x216c5648ad511c6 0x1b044804427909a 0x29bc39044ed8d76 0x263c64c896e8b1b)) (q (w 0x2752319c88714de 0x19c467885706a6 0x1dcc19f828300ca 0x2436179809a867f) (w 0x3364193878d1201 0x1f0c3b988570f7a 0x1b1435e8900924f 0x24d62b48a689257))) (q (q (w 0x25161fe81d108f1 0x124a7c09309fd 0x2bb453a496b8a22 0x26165b08a6c92e7) (w 0x2ffa4c5cb611bcd 0x2e146404993840a 0x39c10f87550826 0x26ae5ae89cc934f)) (q (w 0xe1405449b3868e 0xb7442f88068153 0x118c3be8cb1014a 0x2cdc43e87a708ca) (w 0x27fc48e88dd11d2 0x184a16ec7810eb6 0x184e76e89190192 0x29b44e2c16d16b9)))))) (q (q (q (q (q (w 0x2ed44e686131393 0x26ac1a4839c93a3 0xca24efc2171a22 0x26c0398a711256) (w 0xf1414b89010526 0xd241e3858b0342 0x277a039c3ff0f1e 0x1cc11188cf0196)) (q (w 0xf1c30988510f72 0x1eec1ff878f0692 0x235a194c9d100e7 0x52a3dcc613042e) (w 0x2c63d680c90162 0xf1439a87b91831 0x2c41a483ff0526 0x11e2058c58b0342))) (q (q (w 0x29d2064c8b503b2 0x26c06489ff0056 0x179430983ff0162 0x29c2058c1a10b16) (w 0x85c0bb82cb1256 0x29d405883bd1176 0x162c30981a107fe 0x22d428040b18652)) (q (w 0xc9453840c9834e 0xca606483ff08f2 0xef60e281d90135 0x3241e182930652) (w 0x2d6a194c0b107fe 0x1e4c19485e50336 0xffc02c80c9078e 0x25ba02cc0b10692)))) (q (q (q (w 0x2bb442f802b17da 0x29d44ff834907fe 0x66e443871e8193 0x233c07089191391) (w 0xd241e582951686 0x2ed44e6878f07fe 0x16405880c900e6 0x2c43aa89c88163)) (q (w 0x3240398bb5139a 0x1d6c615405980b2 0x2c63ac896e80e7 0x25bc064c3ff1d49) (w 0x1d5401543298eb2 0x19b45928a6c8787 0x25bc10b877d0cd6 0x22243ae881b1a92))) (q (q (w 0xffc3c78a7100b2 0x1ccc0648e2c8a03 0x29c444485010f82 0x29d202cc0590f1e) (w 0x29b2064c0590652 0x29d4064875501ae 0x1aac53840c980b2 0x29d457680c9124a)) (q (w 0x10144ff405980b2 0x164439a802b1d4a 0x30ac53485c50a4a 0x23740968b370afa) (w 0xf8c61085bd0dae 0x10b43b0834102a6 0x324595894a8193 0x33ba064c05913ca))))) (q (q (q (q (w 0x32401589ff03ae 0x2d3444440c99256 0x1edc495878d0ba6 0x32653680c914ea) (w 0x29b4064836512dd 0x35e20284c88193 0x35e06b802b13fd 0xca63358ae9085d)) (q (w 0xcfe10b8321067e 0x51c3af8ce914d1 0x3444280cd490efa 0x35c53a833f12de) (w 0x32649580c9139a 0x252a06bc6790a01 0x16dc71080ed1772 0x324538433f868e))) (q (q (w 0x3243618a708193 0x19cc51d40c994e6 0x1d5411286870a03 0x3bca2bec16d14da) (w 0x273453a8a6908a6 0x1df45ae875b0ebe 0x25ca2c5ca71110e 0x184e574866b028e)) (q (w 0x1c7a3d6c7b70a15 0x3242c587230c26 0x29c43d6857d14e2 0x664486458b8192) (w 0x29b43ec83aa8c27 0xb3c0f88225050a 0x5bc03d428585a6 0xb4c677803b015a)))) (q (q (q (w 0xc9420282171062 0xb2c056861282df 0x2b403d42cf85a6 0x88c1128d11050a) (w 0x1acc23a8415059e 0x1e6c46e88e309ae 0x27943c3894b07c6 0xc942028a7300b2)) (q (w 0x3242c58a7102de 0xc94202847d0392 0x105419f407b94e2 0x24043af877b14d2) (w 0x51c06b877d124e 0x29d45368d11139a 0x35243ac86ab0002 0x162c48e8a1704b6))) (q (q (w 0x23a443e88dd15c2 0x1ec4ff83d70f36 0x1644f28a730f0e 0x35e0a387da815b) (w 0x35c0b7c50115d1 0xf5c20e82dc81af 0x35c53a428593fe 0x1e6c06482a7050a)) (q (w 0x1e1c03d89ff07ae 0x25bc02c89e514e6 0x16a202cca71015a 0x15e434785ef02aa) (w 0xeac1d6846509c2 0x23a443688750f3a 0x441e886315c2 0x1e1c1eb84170efa))))))) (q (q (q (q (q (q (w 0x29c203dc7610682 0x1df402c86a70afa 0x14045ae40ad8ec2 0x35e1f18d3c8193) (w 0x131a056c0ad1399 0x2d7434784e10cda 0x237c1d580d70f3a 0x1e1c43a887709ae)) (q (w 0x9ea06bc4170682 0x85c125842f0642 0x240442b877a82ab 0x175c0cd85110a16) (w 0x51c49385710ba6 0x1a9c355815511ae 0x29c40b780ad00b2 0x12c40b340599476))) (q (q (w 0x5567798a68815b 0xa160988133103d 0x20b42bd8891095d 0xd043c48707075a) (w 0x92c5e48a68859f 0x5562b3815485bb 0x2b1a19fc2331791 0xd1c74043e387c2)) (q (w 0x74c5868972898f 0x29c41a3867f065e 0x15ee68889ab130a 0x18c2bec9c51399) (w 0x29b4538857b0656 0xcfc534457b930a 0x20cc2b489cd04ce 0x7f4182800716ba)))) (q (q (q (w 0xb744e6400787da 0xb763be8b5d0ebe 0x25ba19fc62f0135 0x263c51d800705ba) (w 0x29cc49289b300b2 0x2614536857b13fe 0x1c64271818a800f 0x39c02f87550eee)) (q (w 0x29d216ec147000e 0x74c4b78b0d0eb2 0xd1c33f81db065e 0x25bc43381db800e) (w 0x162e003821f0af7 0x22222bdc32b0af5 0x35e44b745ef8ba6 0x15ec51d8c811b36))) (q (q (w 0x76c4e687610b16 0x1c073805f0eaa 0x12c467484ec83b7 0x1c340814705ba) (w 0x224c0e5812a85bb 0x15c458d803500ca 0x19ec4b7821f1902 0x39c02f87550efa)) (q (w 0x1c02c875b1476 0x1e16e8a7503b6 0x320201ac7e30789 0x76e46780598c36) (w 0x2d4a064c0c9000d 0x138c38c42dd8eba 0x2ba400344ed8c7a 0x233a003c0070a02))))) (q (q (q (q (w 0xe043aa8383071a 0x359417580b68af7 0x10c6cd89a70256 0x104c10f86430072) (w 0x26a05bc75501ce 0x1c538458b839e 0x26bc2808df28c27 0x175c0cd45018c26)) (q (w 0xb5c15588068c5f 0x2dec0c28c27014a 0x21c446f84631756 0xcec47988ef10fa) (w 0xaae20e878707a2 0x1e9c36980f7010d 0x25bc04289cd0556 0x247450b8759083a))) (q (q (w 0x1e1c30989af0176 0x1b443fa42ab94e6 0x25bc491824b0e9a 0x263c495871e87a3) (w 0x10542888c990c66 0x26bc34284371142 0x249a319c1470c26 0x3982317c92b0c5e)) (q (w 0x285c0258233055a 0x12e12d80bb123a 0x1e2c342c50b1201 0x249c2e986330c5e) (w 0x27341e8804b131e 0xaac53a8147010a 0xcec48e8a1714e6 0x12e3db8613135e)))) (q (q (q (w 0xaae37b81091085 0x2794280804b14e1 0x263c76e89e48097 0xfbc1f683d71296) (w 0x34e06980da87a3 0xd9a044c7550111 0x2a32017c031005e 0x22f2018c0e10212)) (q (w 0xdd43a6834b15e2 0x22410f875501ea 0x3863418a9c81b7 0x36c07380b71901) (w 0x36e10f87550826 0x2c6c13f831904b1 0x1d5400880651b36 0x16445e4319843e))) (q (q (w 0x22410f87550632 0x2a74070852b01b6 0x16422b8a7480b3 0x177c6e04059843e) (w 0x15c42a384310256 0x29240328a4d012a 0x2ac465d834b117a 0x16407a875706ea)) (q (w 0x6ac09540db97ce 0xe1c570887508c2 0xcac54e40e1882e 0xbfc11980e1141a) (w 0x36c141827f17ca 0x276c4f988bd00ca 0x293419b83490696 0xf3c07a8cbb06ea)))))) (q (q (q (q (q (w 0x38da06dc75703fe 0x1d5c07a80e19562 0x292202cc05901b6 0x7fe54080db8ad2) (w 0x9fe217824b0d19 0x1eba02cc0591271 0x11861a3824b1b76 0x33ba02cc0591491)) (q (w 0x315c45945018a0a 0xcca317c779140e 0xbbc53781770db6 0x2fac1448dbb0a46) (w 0x92c3ba80f70826 0x19dc5244333870a 0x3042319c0bb0efa 0x39c0fb468f8176))) (q (q (w 0x1b6e102872e8da3 0xb2c32283231049 0x1afc3a9861905ca 0x38ba172c29707f6) (w 0x1b0c3ed4707869a 0x1dee28584a48eeb 0x2f439184f500fd 0x2d6227ac51100ce)) (q (w 0x1ac436d47ad8a0a 0x14140eb847a8db7 0x104c02f89788f5f 0x1f6634585cc8f73) (w 0x5fa40fc0e70c7d 0x2aba412c17d0076 0x92413d482d862e 0x370a418c31b085e)))) (q (q (q (w 0x39c11e81671b3e 0x210e2b489a89067 0x2912428c5110fc5 0x29440348678ad2) (w 0x22863398a449127 0x1b4c32684b30da1 0x2daa368c2330cd6 0xc043e848b38ec2)) (q (w 0x75404d43018612 0x237c06984fa8fa3 0x13ee291848c81a7 0x22ee0ea81c30135) (w 0x21246bc56914f9 0x28ac4988b5d0ce6 0x248e4338a7c921b 0x19cc578816b0766))) (q (q (w 0x27bc3c88df30cd6 0x170c5388753121a 0x1a7c07b47918c32 0x1e444eb8a670666) (w 0x2ec2d985ad188a 0x29142e18a7108b6 0x2f2446b43338d92 0x1e4652283510486)) (q (w 0x19cc762816b0765 0x15a46f989ef14fa 0x186c3c889d7121a 0xccc72d8b17003e) (w 0x29c43648753148a 0xcce05d8eb10b86 0x29f2364c8a10ef9 0x386c19947918ace))))) (q (q (q (q (w 0x2d409543339536 0x2e5a450c545188e 0x243613c80af00ce 0x24963fb80631245) (w 0x249e50387970222 0x132c379851309f9 0x1f140958041144e 0x18c4a484730462)) (q (w 0x74c04982ab0fee 0x1bc41a98351124e 0x8c61c2874d0496 0x1bcc0908041144d) (w 0x1bc411884410722 0x1fdc031824b070a 0x1d3449381d30126 0x35ea118c35106a6))) (q (q (w 0x8c408881210082 0x8c649381d30e9e 0x289c24786f30de1 0x8c45e489248557) (w 0x110415542318496 0xc4106821d1792 0x24c118834710d6 0x18c1258385124e)) (q (w 0x1fb433f40638fee 0x1fdc031806704ee 0x8c62b48e2880c7 0x228c26a84cb0222) (w 0xd4c1a88797144e 0x194033867f140e 0x92c3fb806304f2 0xd4c1a88c1a80c7)))) (q (q (q (w 0xaac2b887ae8557 0x1940338a071146 0xe82155c35306a2 0xaae3a182ab04e6) (w 0xaac15881c11acd 0x29cc07988968723 0x2bc1c981288743 0xaae155839104f2)) (q (w 0x2a6a0adc15b1bb1 0x15a452343918a0a 0x2d5a3e2cebd0727 0x7bc14889890836) (w 0x96c2b488a31352 0x43404d87c503fe 0x42408d873306ea 0x281c4ea873f0732))) (q (q (w 0x9e403280671cb2 0xaac5e4846f04f6 0x1a0c53e47f780c6 0xa444c8841b14f2) (w 0x1fdc4d888cb03de 0xdd404d87c503fe 0x1ccc084810d0236 0x281c4ea83990e7e)) (q (w 0x9e403280671cb2 0x18c237827b1792 0x2e1c09241ff8556 0x29f2148caaf0c52) (w 0xa0c01d89330e2e 0x46c158809b1196 0x90c084810d0222 0x7fc1238291155e))))))))) (q (q (q (q (q (q (q (q (w 0x32045088a788077 0x26c439f873301c6 0x281c31789d51196 0x4a46be806704ea) (w 0x2abc12182ab0076 0x9d60ff82470522 0x11be033862f1479 0x11bc09481111479)) (q (w 0x7fc1238aaf0556 0x19c31788ca8e2f 0x9d40948d7d0062 0x90c15587170076) (w 0xc60ff8247155e 0x159451d403b8ad2 0xec45180e304eb 0xa4455782431afa))) (q (q (w 0xee01881ff048e 0x228c07982750061 0xec14881090486 0xc42b481ff048e) (w 0xee41680ae8063 0x4341ca89490135 0xac42358b90815f 0xc401d8b69121a)) (q (w 0x91c01880ae83ff 0x9cc5cb40af83fe 0x7fc01d803100ce 0x1ccc39f815a8063) (w 0xec057812882b7 0x1a0c4da40318062 0x15bc538403b9372 0x19c5038398815f)))) (q (q (q (w 0x4820ffc03104de 0x2f3213ac817155e 0x106c52342ab902e 0x290410c862f9312) (w 0x18c04b82b91492 0x82c31747178062 0x188c38b862f9146 0x2924520803104e2)) (q (w 0x1c5e03180970572 0x38dc02080e30c5d 0x292438b87330e82 0xc452080970572) (w 0x38c13a462f80c6 0x18bc4d447178212 0xc4107820d0c5f 0x874110862e8f8b))) (q (q (w 0x28ec38b87c51146 0x75c095462f8062 0x264420d8ebc8f8b 0x2546b5856914f2) (w 0x18c01882210432 0x1fdc2b48a808fef 0x88404b82b91ad6 0x1fde03180950062)) (q (w 0x1fdc40bc5691361 0xc410e804104ea 0x18c04a8d6b0c5e 0x1fe63fc85f88fef) (w 0x1ebc282896b140d 0x106c53f482d83ae 0x82c107899114f2 0x15a44658d2d1362))))) (q (q (q (q (w 0x2546b5862f0062 0x24363fb871700c6 0x2a0410782b9012d 0x15a401880631196) (w 0x18c04a8d6b0e2e 0x1fde31787f7121a 0x29ca486cbe91269 0x25c15c8a750836)) (q (w 0x82c107898f14da 0x34d44d78063119e 0x44449a49258062 0x2434492804104ea) (w 0xc4138862f0fee 0x18be2b488ca84e3 0x18c5e287f79146 0x10fc5c8490d8e2e))) (q (q (w 0x78c5b782b1124b 0x106c1c949278062 0x26a44c48a411492 0x35a453f492b8ad2) (w 0x29e44c886730c1a 0x24ae4958a3d1502 0xb8c3e387351ad9 0x133426784e50bc6)) (q (w 0xf3c49582b90a26 0x24cc1ca839708e6 0x434158809b0502 0xf410c82750f8a) (w 0x243410e82210082 0x18c5e287171602 0xe9c557803103e2 0x1041484275924e)))) (q (q (q (w 0xe5613883a70062 0xe5446781090251 0xe9c557892704ea 0x91c5e6427184e2) (w 0xa4402087f684eb 0x9d408882430212 0x228a13ac031048e 0x42413888cb0ac6)) (q (w 0x75c09580410556 0x14442fc42918062 0xe562f3857f140e 0xae441687af0a0a) (w 0x75c148820f012e 0xac4140803100c6 0x9c42b68275124a 0x18c08882aa80c7))) (q (q (w 0x42401b87f680c7 0xc403181ff0222 0x9c649a8a3a812f 0x9c42b2856f08dd) (w 0x2ac3a087331c6e 0x25c0f3820f04ee 0x7fc088811b0062 0x37d4151403180c6)) (q (w 0x36ec1cc87330892 0xba45378321021a 0x90c10788bf1692 0x38c066406386a2) (w 0x36ec0cf87411bb2 0xd4c0328a6f04e6 0x57451d40978212 0x9ec123809a8157)))))) (q (q (q (q (q (w 0x25e0338097033e 0x324c39f814511c9 0x38c41f8097073a 0x25e084835300ce) (w 0x96c04b83430155 0x2924044803113f2 0x18c45183531cb2 0x2e2204bc06700ca)) (q (w 0xcec3c483ad101e 0x67c04d844713c2 0x2ac071883f025a 0x26241cc83e5082a) (w 0x25c0f8821b04de 0x4244d48e591492 0x19c451808906a6 0x18c01889f900ca))) (q (q (w 0x25c0718126812f 0x2904084866b148a 0x13d2066c6730cda 0x37c2b6855d03aa) (w 0x2ad472c8a6f024e 0x33451d80ab1492 0xd4c08489a907ca 0xc44fc800f0112)) (q (w 0x19ac04b86d91312 0x19cc522866d1482 0x175442b8d84819b 0x15b452488390e26) (w 0x10c51d80ab0c8e 0xf9409380f302b6 0xcb453789a9021a 0x228c1108d9b0632)))) (q (q (q (w 0x25c36c8989019a 0x29144fc8a4100c6 0xc433586730cda 0x2ae0328da0812f) (w 0x4aa066c09715d1 0xcca0adcd650fa2 0x25c6f9419f8aba 0x90e0ae8a6883ff)) (q (w 0x28f2137c0670135 0x7fc43242719422 0x7fe1388a790962 0x8c1e780f50485) (w 0xc4500875517da 0x383c0154023868e 0x2a040ff89b10046 0x29f2011c0311402))) (q (q (w 0x8e066802304ca 0x20fa0ffc7571499 0x3343cb424381c6 0x1542132c0230222) (w 0x35f460581d5071e 0x8c13287790222 0x19c0ea812884e3 0x69c04a8c8e84e7)) (q (w 0x92c13982758136 0x9c47018bc9048e 0x9c613280230222 0x2f2412382750495) (w 0x4a46be80671c06 0x9ce13280230222 0x4441c78c0b1c05 0xa0a13ac2650046))))) (q (q (q (q (w 0x9943b6804105ba 0x92c1398e21023e 0x99601182751792 0x9d45e480950495) (w 0x375c24642738046 0x168c132827317c2 0x8e01187790222 0x9964d7815d1379)) (q (w 0x8a139c8430045 0x16b40a642758ace 0x1fe40b985f884ef 0x75403380bd0256) (w 0xe640128b8682e7 0x153c72c88570e9a 0x9612583850046 0xe12148c4c718b5))) (q (q (w 0xaae1cc839d0ede 0x3d43ab8375189e 0x2641a3829114ea 0x313a148c4c7021a) (w 0x24f40ae42b9868e 0x3b41b582250af6 0x1e9a16ec0f50056 0x57405842e991d6)) (q (w 0xb741b8832d879e 0xa441a382b901ea 0x1d5c1e142b98892 0xdc407a832c85bb) (w 0xb7415c82ab06ea 0x43404c83470522 0xae61a38e168523 0x194a16ec3bf12f9)))) (q (q (q (w 0xcb633586750e96 0x11ea1a1c1470de1 0xe5e282838f877a 0x17f21c7c4fd071d) (w 0x10da1ccc1cb0a6e 0x15a44c843a78aba 0x263c1a380f51c42 0xf0e4c4897f0c82)) (q (w 0x256c01185691311 0x111e29b8e7c886f 0x26241e18bdb086d 0x10de0e289b68787) (w 0x11d20cbc1970135 0x10de2828477086e 0xe2a224c75518b1 0x33a44c64345868a))) (q (q (w 0x157466c81470f9a 0x2544cc87710b6e 0x15c42db8771163e 0x15bc4c785691322) (w 0x1c7433985608717 0x26644ca8a6f0d76 0x19ac33d867712b6 0x17d4510810f15da)) (q (w 0x264428f85710b6a 0x1bec32b446f8ad2 0x2bc458b88a5112a 0x2654259875301ce) (w 0x19dc339895b1332 0x15a44c8866b0cf6 0xf0c1c58df8898f 0x2672263c4c70787))))))) (q (q (q (q (q (q (w 0x16b44c6838b08de 0x11be2b884c70b66 0x1aec263c26d0e35 0x39c2b0868d11ca) (w 0x256c4cc89950966 0x19ac33d86770ce6 0x26341c5899d15da 0x26442b885b30b5a)) (q (w 0x9ea1c5c46f0ad2 0x91432b846f8dfe 0x2c5c452820f112a 0x265425987530606) (w 0x19dc339895b1332 0x264428f866b0cf6 0xe2e1e1838b0ad2 0x34521e1c8a10bf1))) (q (q (w 0x17c36644cd8e76 0x13d607386430c8a 0x144e30d83550ea1 0x23b22a8c8df1639) (w 0x3c0a841a18342 0x15e427081368b47 0x1e740c680c501ae 0xf5c00083ad0f36)) (q (w 0x21dc46f84d70f0e 0xd0443a8ae10712 0x12062c761082e 0x107c73d40d78eda) (w 0x15e62ae877e826f 0x190628f84b31695 0x26242b7838b131d 0x194e3c484e88717)))) (q (q (q (w 0x1bc2366c24904f1 0x1b66286824f070a 0x49e0928dcd024d 0x17e2378ce5f09fd) (w 0x6fc2c547179176 0x6bc0da87d68b17 0x6d635883e2835f 0x2c3a3b7c3fb13e1)) (q (w 0x1114158477f8a3e 0x7da3cbc47708fa 0xbc64a8829f05e2 0x11d23e8c5671401) (w 0x1e5c5578443062e 0x167c0d98b3c862f 0x1fde44388e08f2f 0x2440e081a5115d))) (q (q (w 0x203e2cf8d208ff3 0xe2a42bc5d70561 0xc941c548a187f6 0x22fe0808126914b) (w 0xe2a465c5891359 0x206c3e348e19646 0x10b45bd48ed8f1e 0x19dc4d4490d8682)) (q (w 0x24ae3a98927936a 0x24ac499cf03135d 0x12495c7610efa 0x1bf437d861f1176) (w 0xc0c4688657112a 0x26d44d7895d0a3e 0x19cc33b856f0cf6 0x26c451a89a90ae2))))) (q (q (q (q (w 0x26a249cc77d0cd6 0x26e249ec4b30ce6 0x26c43be893d1272 0x9942b685b69273) (w 0x38c4684265935e 0x1cc4728731041e 0x26f407383030846 0x16dc2e889b512ba)) (q (w 0x15c433986770cf6 0x26e4132851f1352 0x1df433589390b8a 0x24ac4d183ed0ec2) (w 0x202c18042659362 0x11a421084dc8603 0x1fa226ec3ed08ca 0x1f9c69e86ad1556))) (q (q (w 0xc241f68d471006 0x210c13246ad9a5e 0x75c27e847a84cb 0x92c1448b6c8fcf) (w 0x21aa07bc0f7070a 0x215c3e042898512 0x298a1c7c4fd071e 0x2dbc12c47698ed2)) (q (w 0x315404980b504b3 0x200e390813f09fe 0x28ea10dc21b0715 0xab4522428b8516) (w 0xe2a156c67b1482 0x215e4d4880b95fa 0x23cc43e825d1a5e 0x98433586d10f4e)))) (q (q (q (w 0x8e407387810846 0x24ae5bf8e8a84c3 0x74009801b0915 0x24f6109838a9273) (w 0x12cc4a4c4b10479 0x207a4a5c68d0ac2 0x38141c187771602 0x17544db495b8eaa)) (q (w 0x141439687230bfe 0xaee19c82ba92e7 0xf8402e82570759 0x95e3c08341085a) (w 0x2abc4ad86fb167d 0x247c245497f8c3e 0x251c4c2ca3b00a2 0xd7c1c583f5001a))) (q (q (w 0x344c2498997fe 0x17ac2708cb2930b 0x351c61b8b830aee 0x14124c6c78107e6) (w 0x261423c89470576 0x238c4c6838b064a 0x39c3b089891592 0x1bfc23c4985941e)) (q (w 0x26324c2c9850df6 0xd7c1c58ac911c6 0x1d844c283cf07f6 0xfe44bf43fb941e) (w 0x28d41fd89a912ff 0x1054219837d0b8a 0x13a43d387a513c2 0x1e043b0825f166e)))))) (q (q (q (q (q (w 0x1b4433c82ad1492 0x7dc30f8aaf03e6 0x291433580e70966 0xdf633d82390466) (w 0x1741b58229117d 0x1a9c434895b103e 0x278432c83e311e6 0x1d5457e838b12fe)) (q (w 0xb0451d43e381ce 0x1b0c00689471312 0xe2c06783cf07ea 0x2ffc423835f13c2) (w 0xf8c4d483391d16 0x2abc1be885511ba 0x7cc0fb89f90c3e 0x19ac12d84b30da2))) (q (q (w 0x19e41568a4904be 0x19ec1198a4501ce 0xdf633d8a3d0472 0x29141be82611479) (w 0x19e41568a490ec2 0x291c11982390cf6 0x12130c67b1c4a 0x16bc3b442ad8afe)) (q (w 0xdba1f1c95706fb 0xe0c1c08e8d1336 0x974724885687f7 0x108c3d388f310fa) (w 0x22a219c7810ec2 0x278407a805d0202 0x21a42b2897f0192 0x10cc4fc850511e6)))) (q (q (q (w 0x29242b380e70da6 0x1bfc70289508193 0x27841fc8479078a 0x3243d38659082a) (w 0x14143c0876115fa 0x1b4c21989f9077a 0x29242b3861f01ce 0x30dc2c985fc8193)) (q (w 0x2ffc599833907e6 0x1642274c7810ec2 0x228c2d685d5028a 0x14441098e1d0136) (w 0x1c8c40f8777123e 0xe2c19286c30cce 0xef406489a909d2 0x1cf421989f90a0a))) (q (q (w 0x15843a187330e82 0x7cc2b386d30c3e 0x97c2588a49047a 0x331c130854f0cf6) (w 0x39c119866b0e96 0x3267128e0b0472 0x84e0eb851f11e1 0x1b5c43688ef05d1)) (q (w 0x1e0419c8761075a 0x6e212fc3dd085a 0x3a8a0dcc7df1042 0x9cc4cf42618d06) (w 0xc963ae8bf685d3 0xeca274c6c30715 0x8941c545918eae 0x15742db8888844b))))) (q (q (q (q (w 0xc9e193838a8ccf 0x182a276c6c109d9 0x21bc26b8b2911ba 0xb5c40346c38ec2) (w 0x29436183ab030a 0x1e1c0628465171a 0x3161a0841707ae 0x1d421ebca0708e9)) (q (w 0x1c92368c4fb06a6 0x1b5e57084d7166e 0x672392c2330479 0x16cc531419d8696) (w 0xc3e046830e8e7b 0xe361c0838d112d 0x3d460486370a91 0x184c4d7474b8ea6))) (q (q (w 0x75c280838a8ed3 0x18629b80608a03 0x31e09480c70255 0x27fc094c0090bf9) (w 0x26e21ccc3990396 0x128c24447a58a0a 0x15ec1c183810e96 0x42c10a8b008e97)) (q (w 0x15240eb890914b2 0x1f7e3ab80f50a3e 0x29c2030c0610715 0x8c4b148218a0a) (w 0x39cc4b048479382 0x1522437c02312e2 0xb241c548898912 0x22fe5b089d28593)))) (q (q (q (w 0x34a458b8c6b0911 0xa4c1c549478a3e 0x2640e08aa08527 0x87c1a483748133) (w 0x203640689108383 0x2824488c3331371 0x256e29b867092af 0x2a744eb86111cb1)) (q (w 0x101c504802b16ba 0x39644eb4611901a 0x28240158b5d153a 0x32c49d497f880e) (w 0x1cec4bf836f09e6 0x26e4595895b0c22 0x1943128e39024a 0x386c0e5812b00ce))) (q (q (w 0x32e3128e391be6 0x15a4538844714f9 0x111e52285710ade 0x29142238753015d) (w 0x12da057c0cb151e 0x326a057c0af01de 0x404087890f0562 0x111e1998a088197)) (q (w 0x2a6c20782a70189 0x28ac4988e0f13ae 0x26e44f780af04b6 0x8a279ca090666) (w 0x3144eb86118aca 0x24c454d840f054e 0x2bc4f7825b1456 0x1d34447493b9412)))))))) (q (q (q (q (q (q (w 0x13cc49d8a70911f 0x26e4572880c89e7 0x564000480d8666 0x6515893116ba) (w 0x44eb88670045 0x29c466e88dd15c2 0x2a6c40687550eae 0xccc4dc80af12aa)) (q (w 0x650489ef09e6 0x10420acca111489 0xc5e27e8317063a 0xd6c18b8a290fcd) (w 0x1d843bf88d6862f 0x215418b8a9d148a 0xd0425b800106c2 0x27bc057895507b6))) (q (q (w 0x16640ab825e862f 0x27b454e864f0016 0x1044153831d08f6 0x96c515893117be) (w 0x22c314835b13de 0x25540eb87c51536 0x418b80cf015e 0xeb40ab84d084bf)) (q (w 0x174431886d11be 0x97c27e8a9d085a 0x22c0808a9b0f0e 0x25541ed8317019e) (w 0x27bc1a08001015e 0x97e10f8a5882af 0x12da18bcab111e1 0xf6e0ab89b901ea)))) (q (q (q (w 0xd3400f8b5315e1 0xf6c08383750e9a 0x12dc3ab8761043e 0x55e45981571372) (w 0x40ab803113ad 0x1d7436440019c36 0x15a41d98a7c82af 0x5ae522816b0d42)) (q (w 0x39c3a98af10eee 0x55c00086a71c72 0x25543c089e314e2 0xce46f9866b015e) (w 0xccc504803113ae 0x2bc40b5864287b7 0x29c40ab800101ce 0x2bc4aa878113c6))) (q (q (w 0x38e43a98df30cd6 0x23a4590835f03e2 0x29c41fa83db1706 0x2bc4aa878113c6) (w 0xc44eb83391be6 0x2be54e83331412 0x131427e86cb071d 0x2bc3c7843b1c36)) (q (w 0x41998a091536 0x70407040af82ae 0x29c43ab80f506ea 0x26e400083490ade) (w 0x7a000ca45015e 0x7e1c18cab1922 0x7a057c0010d25 0x1d541fd401f880a))))) (q (q (q (q (w 0x44e5897881c3 0x5ae202838a82af 0xe2a0e0c40b0715 0x10241c5438f8806) (w 0xc8e191838a87b7 0xe2a10bc2170715 0xc7c1c543218642 0x89e113838a863f)) (q (w 0xe2a111c2230715 0x82c1c542118422 0x86610c838a8417 0xe2a1fdc3ff0715) (w 0x1b141c542c38586 0x100e35e838a87ff 0x103a202c2a70821 0xb4c1c54409854e))) (q (q (w 0xb2e165838a85a7 0xe2a03cc0790715 0xb441c542cd859a 0x102e153899685a3) (w 0xa7a151c2a70545 0xa9c115429f854e 0x8b6153822c8457 0xe2a18ec31d0715)) (q (w 0x1d41c54295852a 0x103e35f838a80eb 0x1fa14bc2970715 0xc4c1c5407f854e) (w 0x1c6038838a8627 0xe2a208c81d0715 0x30a41c544f3965e 0x193e443838a8b33)))) (q (q (q (w 0xe2a349c2a712a1 0x284c1c541038206 0x1afe45a838a8d7b 0xc1a362cb550715) (w 0x33bc1c54307854e 0x1b2e542838a8d93 0xe2a152c2a50715 0x378c1c545c98b92)) (q (w 0x203648c838a8fcf 0xe2a028c0510715 0x1b1c1c547b58f6a 0x206615388188d8f) (w 0x2b32185c30b0715 0x37241c5481d854e 0x14ce153853290cf 0xe2a261c4c30715))) (q (q (w 0x181c1c544938926 0x21b660a838a8c0f 0xe2a443cadd0715 0x2bdc1c548b39bde) (w 0x235e6a6838a916b 0x260a48ccd710715 0xa9c56f4931854e 0x1b3e15386ce9277)) (q (w 0xe2a4a8cb390715 0x399c1c546a38d46 0x1f6e3ed838a92ab 0xe2a355c6ab0715) (w 0x1ba41c5400d801a 0x1b9e373838a8dd3 0xe2a269c4d30715 0xa9c00c47118e22)))))) (q (q (q (q (q (w 0x13be15384ee8033 0xe2a160c2c10715 0x5dc1c544c18982 0xc46188838a82ef) (w 0xe2a34dc69b0715 0xc541c5495b9956 0x2061538080862b 0xe2a163c2c70715)) (q (w 0xa9c19842b7856e 0x247e48f838a8663 0xe2a172c2e50715 0x66c1c54195832a) (w 0x1dd63ba838a8337 0x13d24bfceb90715 0x1dbc1c544f5854e 0x5ce15381728edf))) (q (q (w 0xe2a153c2a705e1 0x1fdc1c540ab8156 0x986130838a85e3 0x32ea00fc01f0715) (w 0x844580438b9276 0xbcc17682c88fef 0x24ee11184fa85db 0xdda4c1c4fb1b51)) (q (w 0x13ea1bbc8b51276 0x12a245ac2230422 0x37d2254c5410086 0x44bc493b8d06) (w 0x242c01888f692f3 0x964140490b9206 0xa06244864284b3 0x2bea4c2c76d0e3d)))) (q (q (q (w 0x20b24c4c477180e 0x245c4db87af072a 0x1a4063439583ae 0xcbc3f1482d801e) (w 0x26261fc898915f6 0x18f465c80410475 0x2cfa470c4e911c2 0x1f24c6c7e303b2)) (q (w 0x116c19c884f16be 0x26463698724931f 0xce4403882308b9 0x199220fc421083e) (w 0x1ccc1de8b1f012a 0x16b42e887cf0bfa 0x26dc4a248238a0a 0x26562858c8a928b))) (q (q (w 0x1fce30f82490fe5 0x142202cc05905b9 0xfdc5e841938326 0x1c724cbc1fd0d62) (w 0xd3c2414999929e 0x19420844838d7a 0x74c55782930d9a 0x66a208c31d0d8a)) (q (w 0x10541cb499b8a16 0x1e04369861f0f4e 0x19409543978eb6 0x1702078c0f1133b) (w 0x3d44bf41498292 0x13a434345c18eae 0x1cc2bb88ea92ff 0x23ae5c187810f4e))))) (q (q (q (q (w 0x7fe07a821703fd 0x226c2d583ed1a8d 0x137c24d87d51102 0x152429186368937) (w 0xb2a2d5c753149a 0xd5435080350646 0x22843a98cc9052a 0x14144c68436806b)) (q (w 0x309c3158aec8597 0x4045cf46379d16 0x10543f18471121e 0x353c1008bbc88e3) (w 0x7460e888f48fab 0x9c20cec7550339 0xefc4be89db01b6 0x9c629b88f481b7))) (q (q (w 0xefc4be827513b5 0x158426340db81b6 0x236434686bb1276 0x2a043a980550966) (w 0x15bc2b48a9314ea 0x1df433586770ce6 0x37c402c89bd0176 0x23641bf8dc480ab)) (q (w 0x265453a87531276 0x29221dfc6830ade 0x83c424405580aa 0x29bc3418282898f) (w 0x17cc39048498386 0x22f43398b170c3e 0x131c424822116ba 0x15bc53a87530d06)))) (q (q (q (w 0x22ec0e18a6f1492 0x15406d86331526 0x131e6f88059137a 0x152430f863b0e35) (w 0x83c5ae84fb0ce6 0x131c032811f077e 0x29242b78a750ea6 0x29bc3198a930d06)) (q (w 0x36c02a81c31176 0x25e402c89bd1be2 0x18cc4de405584b6 0x28d4205411f80b2) (w 0x239435d85610d4a 0x16b446c85b50d42 0x12cc73e85490fe6 0x2a044f98af10a3e))) (q (q (w 0x15a404280e70f6a 0x24dc3a98a490ce6 0x47c54986831466 0x26f405d80db0efa) (w 0x14145068a9f00b2 0x37c402a825b12f2 0x195c389827a810b 0x19cc45e820f048a)) (w 0x21452480e301e6 0x47c54986830ea6 0x1644de80bb0efa 0x15602a825b12f2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966249),(1,124809335447700),(2,1153043564357484640),(3,1153054009986555988),(4,995364242830393397),(5,2576175532481312576006844515188742),(6,72844901795638525223673900),(9,128657491853445),(10,77078245480487479047364798),(11,66800162143235817224806557),(12,810740302977589293),(13,128657491853459),(14,128657491853475),(15,1099010263427227692),(17,12282306646),(18,1148518521635995750),(19,94905178138069340432818202),(21,125358553686081),(23,1387146622408237061),(24,12953510057),(26,584376917405054700216334442540),(29,1049437680566042676),(35,69218567076679453313663109),(36,89070240825351),(37,1153038065322328129),(40,102815277228076),(41,77380144848955215286116521),(42,139652272300158),(43,4612149944718035689517),(46,1396185707433091094),(47,132506789388390),(48,73752334165254524000534572),(49,8892375604547917521059),(52,92368641532036),(53,742796666782169733297973993489),(56,86321394720812),(57,1720444885033271358),(58,86321126219820),(60,112710479093804),(61,2535571102215730766344075073740806),(62,846776789799190556),(63,918820095353978925),(64,77078097883990500673282093),(65,3547421),(67,125358553686100),(68,125906229469331),(69,106112939622496),(70,1823983139865886726),(71,8892154899028178436198),(74,1630311),(75,100616656199783),(76,968380034099437716),(77,11678236816),(80,16107880533),(84,824258248752390246),(85,1044931881915686956),(86,9076870068534930751590),(87,1966185),(88,116559507873876),(91,8449563648397121986662),(93,974901),(98,309504959495711182305943158790),(99,10738622600),(100,57728051781671),(101,6288079349686518078315735082786869),(102,12282306663),(105,8458527413569014467755598292557830),(106,1144045712696524903),(107,9445732879218595209312),(110,207993875130472236912331505668),(112,131956764803253),(114,604171263131810597752248008732),(115,15369789542),(120,99517145022597),(123,945855407769472976685080952934),(129,53198639584143957704482860),(130,8322359397),(131,1098977826223448212),(137,9076667379610173989008),(138,122060220588179),(140,963870386419851410),(147,92369044275332),(148,633892401400624418990288535605),(151,15772442726),(154,8892199937773231431782),(155,93696104951670452951334959),(159,9445818464106941358256),(161,117110539018387),(163,140203907735654),(164,42540468488699539411159063681704362128),(170,7822275271799511720020),(171,16106971191),(172,16106954805),(173,95667444842592),(174,954832945695694908),(177,8523669545),(179,9076870068534930620518),(180,8449599694786998206597),(181,106115557138476),(182,116555279802452),(183,14227923028),(185,77378927093597383235993645),(187,97318121750572),(194,792376530320781445275872280607),(196,71946574880161486195829882326192758812),(197,73753182904656193365115084),(199,945881095376874730880709836831),(201,12913288357382577635351),(202,9445602263283522076716),(203,95668317380752),(205,77380144857966262831267884),(206,1031427680908894356),(207,1157565298409742389),(208,139652943274081),(215,14462684238689358585862),(218,1711436584656003117),(219,124524045456307010006327346),(220,29016581061176261829853190),(223,88521357631584),(224,103915996815404),(226,106113677910112),(229,10805813344),(231,88521223315552),(232,106113677393948),(234,10805715040),(235,12953329760),(236,106113677795424),(237,604184865318366861692635218004),(242,4949504701422895359772427023614054),(245,75566940623001156505100451),(246,9224480056517621768355),(249,9076843043636752203878),(250,13134568226422339739683),(251,9076870068534930358374),(255,959367338091946028),(257,63478344428853673239700496770534850605),(260,14228693133),(261,92919806844972),(264,99516876611628),(265,8412683688642382045280),(267,99517145063468),(268,92919806599212),(269,125905424130092),(273,99516876365868),(274,125906229436460),(275,125905155432492),(277,6641584561993418833965),(278,8412471993069535789101),(279,1026919682362613907),(280,1053962173935091785),(282,163424709428498568361369796612),(283,125909316288644),(285,1031449123533389956),(286,1071984267951915110),(287,869295344202203238),(288,1769972933713297474),(289,959364587500781715),(290,92919941062758),(292,96218610196582),(293,100616656707686),(294,96218475946086),(295,100616522457190),(296,100617059360870),(297,819750800968704162),(298,783718705347706983),(299,38388006724525521289560086),(300,70124412945220525681082471),(302,130870831952070099880812585),(303,1031441424804290708),(304,9113777069680456179756),(306,7084360440960562659373),(311,95668854309001),(312,121510329843740),(313,100617394921524),(314,12282306657),(315,66801010684440064751263840),(319,9076883580980194254950),(320,604184865318429912088492261508),(322,2150123604822501335320604474130436),(324,1031428780554788966),(325,116554742865992),(327,66499000599488435621961876),(328,824258248886706241),(329,102816082649132),(330,102815814148140),(331,129205167022124),(332,309516445619311716127276900393),(334,9076870065234516426854),(335,837765199679471661),(336,9445881514499106922592),(337,1053944579064422445),(338,4888526236156368524865358005370924),(339,609136625364710828609026965549),(341,57430728741762265953640598),(342,9445728381667422503008),(343,6912811061),(344,106114751733918),(345,959366236768223379),(346,14093884482798926438459),(347,8117436689976501968940),(348,1107986125795016852),(349,38388006895662307666591773),(350,968391029819654291),(351,1044941227764777105),(352,527419283148896830507585789996),(353,130304812818476),(354,14020088503153795276829),(355,140750441898028),(356,6936768498718703976492),(357,1085473625686368352),(358,8707655929794820931628),(359,234991013240874057862871503236141138340979123733987358),(360,8707709972990349377580),(361,8707709976288884260908),(366,17047027838),(367,4686036000205548462125),(368,945881095376874730880709836847),(369,1080995317913337959),(370,581901037326483939666536136748),(371,63473212966842433501781209536843579458),(372,98967388340276),(374,7047503009105268801580),(376,4888600513163336113429556461928492),(382,38388006945207401595723824),(384,212945333609637742707724140550),(385,125908377288837),(387,8412679115213833052197),(389,8043699253276222578732),(390,285857938298936282707347226200775570227977466122092574),(391,19344621101943064459608070),(392,58337570644391532195577900),(393,106114751782956),(394,7859182270745813352492),(395,8412674663849330475156),(396,72846340952455440820641895),(398,106114751733804),(399,97318121644076),(400,132503030800428),(401,106114751537196),(402,1612349146651205702),(403,9445818464105128927276),(404,16175145129),(406,9408866422562866667561),(408,1080961228623568941),(409,16106659893),(410,100067035119783),(414,207993875831552098353216012292),(415,8560081979404503515294),(417,77078097884008644359798886),(418,11437512780695071793171),(430,6267839036691043417734326883115061),(433,100067035111527),(434,6778445865),(439,103366241058964),(443,604179122256532828507451064364),(444,8449401512213265809510),(446,8634071608333704101916),(447,1098999270056042644),(448,125906699329699),(449,134153036538003),(450,16577388646),(453,9003038028202379468845),(454,1031427680908755068),(455,103916399468588),(456,141300197195872),(457,1015895),(458,633902075795954749664360988768),(459,7748477227934312613130258239766624),(460,633892402581360170839432495157),(464,729665063049199700),(465,100617260531809),(467,9408965510002616615008),(468,9003056068992054100132),(471,11437553318590417379366),(473,75566866754954021261688934),(476,1950094376739184676),(478,106114550341728),(481,77380107883400674514468960),(484,633902378027490720863659294822),(488,69218825407645030770286653),(489,11806208973589176516653),(490,1441187618846138397),(491,9445602263833748308112),(492,128108406833255),(493,106115556941868),(495,819752450236145829),(497,1053963817161850908),(509,103916399665196),(511,132507057627180),(513,132507057872940),(514,851282596235280429),(516,864795044787486765),(518,40545815116911910835777466752595411004),(519,130307900350508),(520,3914975527546114201695927197810732),(521,128108473950310),(524,8523423785),(525,4686036001307274682413),(527,1393934065102628254362415282727498128373710854),(530,98960409075741),(531,309517654545023244365528997924),(532,11437512782895236112425),(535,132506788896870),(536,73752887675677423552610452),(537,328070753968893827861003805155597111189545),(539,1085473625820594272),(547,16107700277),(548,8560320691076750287012),(555,125908377051300),(558,517249968874817763061610332816706338160646),(560,74357830061201471201935462),(563,1753173),(567,72846599242929307320107172),(568,767600504962149513158325624885),(575,89070240825411),(576,1603406818917769252),(577,869297544701460524),(580,108312768168068),(581,109412279795844),(582,116009349562500),(583,124805442584708),(585,4462595634781988611275725697155116),(586,1044943977483362406),(587,968391030155403424),(589,517244651820902324129812893113608726347780),(591,9002979499000416452754),(594,116561924366468),(595,125358017388676),(596,125359158239381),(598,32644797613785567904186404),(599,12913153249393756520478),(600,1753287),(601,16577650790),(602,118209782390932),(603,1966292),(604,9076897086833690034331),(605,1026909232438181952),(606,869298640253190172),(607,9076897086833958805682),(608,9445602263833748176940),(609,8670816494189718749228),(610,17114783846),(612,1153054008711545015),(613,112710814679172),(614,120960574709908),(616,1711437685778513980),(617,8707894634869057962028),(618,120407396073604),(619,3383611),(621,75566940623005555088785586),(622,517282369375181913734801562681486497546246),(628,132507057823788),(630,633899053481513820926045339853),(631,70730204146705235390537773),(633,8892375578158698659884),(634,604185469781240657803597365293),(635,135803042062438),(636,1044961022464073892),(637,117112149655684),(638,141304358510688),(639,114912656490593),(640,1085473625215860780),(641,1908791),(642,141303418986592),(644,12913288357382577635358),(645,132505178579040),(646,15235047526),(647,15301681255),(648,132505178087520),(649,75566940623002805772705955),(650,117110606307475),(651,7919673385),(653,15301861479),(654,237713202851810149244262924306),(660,8080475632439965941907),(662,9003074083387744747622),(664,12214509622),(665,131403116503085),(667,121510330343520),(669,1015893),(670,131407411535974),(674,120960574849172),(678,103366241058949),(680,1878131345130995772),(683,122060220711062),(686,141304358903904),(687,959372835784401053),(688,132507192090726),(693,14020097521898660306997),(700,1148550411902967904),(701,1031440875518337108),(702,116560447184980),(707,869299743725199456),(708,121509793472608),(709,95668317429856),(710,77380144857964063808102558),(712,75566202622626670157643878),(714,1711436585126076507),(715,9445818454209524400224),(716,8117414155483744444460),(717,70126147164364327273922692),(718,131957302001709),(720,140203773485158),(721,981886983952621701),(724,262472305979671137239836409884),(725,8449568160244026482836),(726,121510733455456),(727,121510732996704),(729,121510330736736),(730,141302211256416),(731,140202699579488),(733,995415378645057633),(734,121510263226465),(735,995415378107793505),(736,959369537115201580),(737,1966165),(740,761199606222594092),(742,1648378493627318318),(743,100616521982053),(744,122610245099616),(745,140202699612256),(746,122610244640864),(747,140202699120736),(748,122609976205408),(749,122610379268192),(751,122610378874976),(753,1004422578033639521),(754,1144036915529629793),(755,1144036915530088606),(756,141304291786849),(759,77380661420846271743967328),(760,58493130969887786238063657035741003806),(761,121510061940832),(762,141302076940384),(763,141302076547168),(764,1153042464845856864),(765,1153043565163184224),(766,1153043565162791008),(767,9445732885816805687392),(768,999920077515260000),(769,141303351869537),(770,141304291393633),(771,1085493417432391724),(772,1148550411030372527),(773,63144820938417280139994100791842889734),(775,13134563722822712401961),(776,12282306645),(777,140751716917332),(778,4612140932570844381229),(779,140203772993638),(782,131407277252710),(783,132507191599206),(784,38388006945207401260097577),(785,135252212498579),(787,77379369991116979216572512),(788,106114214690961),(791,963859390498111561),(792,128106460668006),(795,114859316629765055612149813),(800,8377167544905018515577380977172533),(803,1062977070777794724),(804,11363649248705267540013),(805,6863004039872313966650),(807,132503030710316),(808,1720444882952609847),(809,1022612829947937540303772672055),(810,9003002016998419144852),(811,9003074083387744739430),(812,1720444884026351671),(813,116561118240832),(814,9039949540095163703398),(815,6912647209),(816,11275149415),(817,936854836707729548),(818,1103514411602354278),(819,9408965510004294336608),(820,1071984266945257574),(823,1153027620096835729),(824,990909028157956244),(830,604187585586018543077418508493),(831,869295345343004774),(832,1148550411500175462),(834,72846414689909184872054868),(835,9003096605238198829158),(838,9076883580983482564710),(839,1396146124611698710),(840,11806776430440088936477),(841,131403116462125),(845,75565907353110007013204012),(848,1130529414847176891),(849,8892362071208106967084),(853,1085493416425209900),(854,517282369375196765992921531204318246715398),(857,3449189),(859,2028404381750012634529708617285636),(860,8707908163813708046500),(862,869297544701935660),(863,106114751643692),(865,792376832662921319723829747718),(866,7121298999746523037740),(867,8560320691627646812204),(868,9445818439364506812460),(869,1058471817587605548),(870,6494042136800291520614),(871,130307430506541),(872,5071211541165059897263096381726852),(874,117110606307506),(875,562167572986611031660386899395931000709126),(876,1071974371340607590),(877,4612154448317998604333),(880,9076883580981200863334),(881,9076829517442761146470),(883,842266049990410284),(884,1085496715362746412),(886,74357387307811907510091878),(887,8523653161),(888,633898146676459638311309901921),(889,1144046262788374702),(890,852055),(891,1031424931324412006),(899,75566940623001156840759443),(902,124829523920987902293008439),(904,9003042540048410787884),(907,1153042464845971552),(914,1071984267951390759),(916,11275083816),(917,563006585048571949),(918,72846340857886445178503264),(919,37782916828106973583417380),(920,948335822426856595646787330108),(926,8634071641874781667424),(933,1099004215777730644),(940,116556756058153),(946,1053962173263822902),(948,140751716122676),(949,633898146455026638637543243872),(950,12819243169),(951,869298640253304876),(954,77380144857962411922866220),(955,9003074085041038983270),(957,8892285521561193054304),(959,124829523934498704933216311),(961,1711436585059000380),(968,16107880545),(971,37782916796561984982482973),(975,1067481769849749549),(978,1157531219186679860),(981,9002875902464957423680),(982,72846562344937561884270688),(983,1085473625820495968),(985,141303285129407),(986,9003096601385881092140),(987,14227873876),(988,128108473401384),(993,1153061708313116862),(994,106112805306464),(996,1153043565162668128),(998,9445818455309573267552),(999,9003038049646010867916),(1000,117660629868608),(1002,11364032074464669016093),(1003,1765436344710070278),(1004,1648378493828644910),(1005,77380144857966260213563436),(1006,108314177724548),(1007,8449577176789801148512),(1008,163421989087109479419942584324),(1009,106115691405456),(1010,1157550457016320096),(1011,1085497816954929196),(1012,1837526928123854914),(1013,12214665288),(1014,8560113507351143981158),(1015,3481897),(1016,8560149534498828394632),(1017,9076883577681122500710),(1018,1148518522239975526),(1019,887308643468460076),(1020,122608499884191),(1021,15385134061506068627506),(1022,435579043897361967101744708191226041860102),(1023,15532708014095745040434),(1024,7859159751647963676829),(1025,5192893617573409557895535380979809),(1026,1112484776747786402),(1027,14811038588914364519153670),(1028,1396185707433091110),(1029,8892375604550803300396),(1030,1031427131152957484),(1031,106390084249006641032732701),(1032,100616253915238),(1033,815240602996326472),(1034,3350811),(1035,117659824365620),(1036,105557210341421),(1037,140200551866512),(1038,98960409075757),(1039,9003074085041038721126),(1040,1157541665419558996),(1041,4888625281334588388808167752278112),(1042,8117414157133615939717),(1043,1098995419214921892),(1044,609136625364764877852272533606),(1045,1015905),(1046,92369715355792),(1047,15301861417),(1048,8892199934474696556646),(1049,4827797863493787298636242756108390),(1050,3449129),(1051,1387177408666705940),(1052,1085497817693896837),(1053,1396149973036736550),(1054,8782585447488825119798252865511430),(1055,7859114700806403817619),(1057,12080308276),(1058,7859258830839765868692),(1059,864738411750539304),(1061,3547437),(1062,1387141674270367780),(1063,102266795630643),(1064,8892272001965815717984),(1065,999899729503109192),(1067,72846340952480173322043436),(1068,7822243743851126374484),(1071,116555279663145),(1072,122060220809399),(1074,1031433178601300070),(1075,72846230087330767511265324),(1076,3547447),(1077,855784546461098086),(1078,9003069581441411350572),(1079,869295339168284712),(1080,3547451),(1081,8634071639123921993782),(1085,1085496715027341408),(1086,3547457),(1087,1107991623756079254),(1089,3285359),(1090,4685765761137155350569),(1091,8560050449808729817132),(1092,73752334255312772049027204),(1093,89070979162196),(1094,75566866754951270469378150),(1095,1022416632558010470),(1096,3318111),(1097,14811038588914364720594950),(1098,9076870068531105128550),(1099,89070240825468),(1102,89070979162236),(1104,106115557187628),(1105,89070240825416),(1106,132504104607788),(1107,824258248349737096),(1108,3514721),(1109,756693807639068712),(1111,92369715380368),(1112,1607853793696514108),(1113,56826413392393993112879148),(1114,959382731254702124),(1116,3383655),(1117,11678261344),(1119,125356540223542),(1120,15237560108916392214578),(1121,1026909785281298532),(1122,604187585659791991528058142822),(1124,968391030155419826),(1125,70730314890220071692271668),(1126,9076883580983482826854),(1127,954852191243370580),(1128,810737003167514676),(1129,864780198695960640),(1130,819744202422255670),(1131,77380144817418470874751020),(1133,12885696576),(1135,3416445),(1136,73753367372096929588084780),(1138,72846340952480183121256612),(1141,520014597561169296016584266218486792421420),(1142,9408947493956987871376),(1144,1026937827123175584),(1146,1277980),(1148,73752592523240602864861316),(1149,1908863),(1150,118209178165392),(1152,1053962173800874068),(1154,633898146602668158414629355664),(1156,117110136373398),(1157,35187996295175),(1158,11585127268431583174698),(1159,1396149973036736534),(1160,16107601985),(1161,92370050875529),(1163,100616589541535),(1164,6752269528935523483692),(1165,7121285481251126616208),(1167,8707894651364685422636),(1168,633902378359595188225049870480),(1169,1966294),(1170,106115154362527),(1171,125356406022196),(1173,563000534916046884),(1174,11363757329598631878676),(1175,8781695123062290407526),(1176,114856365416425639494778925),(1177,14228553780),(1178,117661971939401),(1180,128657491853511),(1181,9003096604688443056292),(1182,125905155678252),(1183,134698496720948),(1184,8449446548206787207213),(1185,105563585749045),(1186,633898145016045481352156651616),(1187,1098999269787607202),(1188,1071984269025656934),(1189,1085496718383169638),(1190,8449428533810962776118),(1191,114912656744545),(1192,584378730055891841213107634220),(1193,73753330451569039173394473),(1194,66498779238544706290884652),(1195,16107700404),(1196,860279898878763156),(1197,103366240804908),(1203,118209782374560),(1205,9445818455306016006240),(1206,1053962173263708200),(1209,4888645092304410363104644838506592),(1211,819752450236145826),(1212,1966120),(1215,9003096601385545547820),(1216,102266661511229),(1217,9003038045794162868356),(1218,77380144857966262831538337),(1219,118210252169394),(1220,1153054008711536821),(1221,38388006913679455357952045),(1223,869294787197820956),(1224,1044943972651024423),(1225,11363757354887533731885),(1226,77380144830940816575168608),(1227,1032479775533247787902085439517),(1228,596759038729728513003729838177),(1229,633898146676459623464479490092),(1230,92919471177861),(1238,1053962173263806516),(1243,132504104607902),(1253,6912663593),(1262,105565599014965),(1265,4612235504314728464413),(1275,9003078578194030895252),(1278,1053962173263904832),(1283,106115691372688),(1288,6778593333),(1290,67405694964184562686656652),(1294,74357608907455764484284594),(1296,122060220809366),(1298,8191345281055680061597),(1299,129203489095812),(1302,117110136520873),(1304,8892375584755768656008),(1306,135254830145683),(1308,38388006913682203868504096),(1313,9445818439364976763040),(1318,1098978926540390548),(1322,75566940622974765004636292),(1327,1098995419684724917),(1329,128657491853436),(1331,7919689801),(1335,132503030800542),(1354,8117526774613701574788),(1355,950359038520238226),(1360,968369588738982036),(1361,14362091606),(1362,1753185),(1367,12953436321),(1368,959382731254734996),(1371,1603340847884836900),(1373,9003002017000365244573),(1376,3416373),(1377,7919689829),(1380,3449141),(1381,117660629770304),(1384,11437841596249796960306),(1385,1387141674270367764),(1386,3481957),(1388,14362771575),(1389,7919689769),(1392,3383607),(1393,1400655222401368112),(1395,75566940623001157109244051),(1396,852071),(1397,4612122903329330618397),(1398,1040488),(1399,1715907196317302816),(1400,8560320698775009304709),(1401,102261628657722),(1404,11363649245956488470569),(1408,108312969625746),(1409,11363442076524667445268),(1411,11363757354887399489581),(1412,11363464594523139973161),(1416,11678261405),(1417,77078245457966733004128426),(1419,134155184283795),(1421,1099004215442186373),(1422,1711498158918287420),(1423,1108007568553976006),(1424,3547445),(1430,122606285217940),(1432,14020097521897922011165),(1434,4686036000204541804589),(1435,3383679),(1437,38552257076983496145163337105691549732),(1440,11843341154166113714198),(1442,117110539198633),(1443,135803981758645),(1445,8377244297794979301006968348926005),(1446,6913040439),(1447,14020097521898190503981),(1448,11400380600668360351776),(1449,1908854),(1451,128099816112168),(1454,852023),(1456,843877),(1457,1711436584052031539),(1458,995415378645057565),(1461,16107995254),(1464,117111143162004),(1467,1607818055877279780),(1468,9003074085041038762147),(1472,63475626845951724394519941797177639014),(1473,1711437685778645052),(1478,11806208974139200823344),(1481,11363649242107526488084),(1486,9003096604688644874436),(1489,3137845),(1492,11806488200064943972400),(1494,1441240395807178812),(1495,6913040437),(1496,138003005153428),(1497,9076784490794282647605),(1499,1108007019066613958),(1500,11806479210458210877469),(1501,1108007568553951391),(1503,1026913077574344741),(1505,940942028866989159237881798692),(1507,1396180759362289671),(1508,118209782366374),(1509,93697912953311692188999730),(1512,1032479775680835256241600561188),(1513,119859250946199),(1514,128655344099495),(1518,1053963823134769180),(1520,118211594469559),(1521,1053962173800874181),(1528,122608030015634),(1529,138003474981060),(1530,14093884494344268292155),(1534,8892402609102311964774),(1535,11363757329598632009764),(1537,309517654655852345188011106340),(1538,8043618173639388725384),(1539,132504104607905),(1542,1711436585125814331),(1547,105560163524672),(1550,14363033697),(1551,762643608161497164995828817970),(1553,125358553464929),(1554,73752334255314422256009362),(1557,14093884498194169839678),(1559,138003474981012),(1563,38388006873147058308923428),(1565,9445818439365110866080),(1567,117659959255191),(1569,12885598272),(1570,131957100593356),(1572,11274985512),(1574,11363464595622852927529),(1577,309517654655852345188011122724),(1581,17046683733),(1582,73753035317191151377784965),(1584,2251600032976984778332598683672619),(1587,14362787959),(1588,66196547783655892404306060),(1589,1098999269653364869),(1591,15302434957),(1593,125358017388681),(1594,9445818464106203160752),(1599,9445881518900375281854),(1600,73753035317191154599231620),(1603,7859159751647090278440),(1607,122060220711095),(1612,2398355981899552628777),(1615,13134644787066249257001),(1616,117111746961541),(1617,8154415749262129758261),(1619,1860053724232704050),(1623,11806479192865353621549),(1627,1098981675453816980),(1629,134152566636691),(1632,100067638698036),(1634,89464348029142593159110664),(1635,8322359337),(1640,864790645130305600),(1645,13134568228071808999492),(1647,120960574849045),(1653,1107989974220185766),(1656,6936818032266821402764),(1657,9445881518899972260015),(1658,124808865546388),(1664,9003038049645876625612),(1669,843849),(1670,11806353092076122857503),(1671,14056968488198980911154),(1672,1026937274548166740),(1679,1107989974220054691),(1683,959370087005331604),(1685,1098999269787607221),(1688,117111143178404),(1689,38388006945207401595723808),(1690,7822234731705210650708),(1692,75566645439072129009574063),(1695,1711436584387829820),(1696,117110941655190),(1698,4612235513111291207721),(1699,1711436585058664493),(1700,843817),(1703,837725059920863261),(1704,8560320691625230835845),(1707,107598382910851808959569961),(1708,125358687707222),(1713,7919673417),(1717,118211795796151),(1719,5071211541165355067697820354396340),(1722,14020097521897922068509),(1723,15301787689),(1726,10738647173),(1733,105557411668009),(1737,73753109099656702850211988),(1738,14020097521898190544941),(1741,1044961019443880069),(1743,819750800968704165),(1747,6778429481),(1752,864790091280154665),(1753,56825417187140972093513861),(1754,16107618408),(1758,11806353092075317469213),(1760,122060220711091),(1768,9002826357370692731013),(1770,11364032118995359801380),(1771,135254360244371),(1772,9113736533434378256516),(1773,1144036915731415198),(1775,1112518866104737967),(1780,1085497817693896828),(1782,66498041368780108037496965),(1785,852021),(1786,9003096604688644874404),(1787,14228570166),(1790,12214607926),(1793,118209782374532),(1795,1098981675722252436),(1796,959370087273767060),(1797,16106987561),(1798,128657491853384),(1799,117110270763177),(1801,69824693149756),(1802,12080390196),(1805,1966177),(1806,1053968221517553861),(1808,118209782366356),(1810,15301681193),(1814,116559507677268),(1817,815242252061605928),(1819,9003038045797384233108),(1820,16107995241),(1825,1031423831544315944),(1827,14227873864),(1828,11806479192865823367209),(1829,170428463505415),(1833,87970863521925),(1834,87971467501701),(1837,125908847075461),(1844,1053967671761666148),(1845,1736801),(1847,4686035998006323896349),(1849,118210453528759),(1851,9003038045797384093833),(1854,1098999269787607188),(1863,122060220711071),(1865,14295408668),(1868,1860056473011773490),(1869,52894600262762031548563522),(1871,6715430087282637553718),(1872,815240602996211784),(1875,12147925020),(1876,103366241058844),(1877,4612235504314862706717),(1879,16107094057),(1886,100615448395862),(1887,73752887671172171906056329),(1889,117108726964357),(1890,9261364529220120387771),(1896,9113790576080688160972),(1898,1026941675614929037),(1900,9003038045793223336068),(1905,74357940935341590908985522),(1909,896319142197739652),(1913,118210252169397),(1915,100063477801014),(1916,15301640277),(1919,125358553464905),(1920,15302557796),(1921,12080291892),(1923,100064081780790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480637 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7402a8c5b14e9 0x1661ed88f480ab 0x15142c5804505d9 0x13ec07c807512aa) (w 0x1441c780611576 0x13ec55d40458a6e 0x3a4c2a2406191ea 0x23d2042c5930b3e)) (q (w 0x2be44e340db9662 0x194245411f92d2 0x2d42f380048387 0x151c03485ad0122) (w 0x1216ec1d70f8a 0x250a176c5f91bb6 0x23d2022c9dd008a 0x3645c943bf8396))) (q (q (w 0x5642b6850481b3 0x102e2b489f882b3 0x23a45908993108e 0x5645058819169e) (w 0x154295802b1b4e 0x17bc02a41598c4a 0x11940d686ac898f 0x2b8446f8875195e)) (q (w 0x25b22c5c3ef10c6 0x19dc4b446338b5a 0x51c38082ec8d5b 0x1d54721837485db) (w 0x144428581488e03 0x16dc00285fd0c12 0x1eba0a4c4fd0ee2 0x15942574609936e)))) (q (q (q (w 0x14da257c8c71122 0x3ec3ab85470e52 0x31244b7851f11ea 0x1e742f68aee9093) (w 0x22062a385930a6e 0x25c4448c56912d1 0x90a424c8491137 0x38cc0848b1704ee)) (q (w 0x257c1a38291149a 0x23dc4b280f5018a 0x1024624896f0eae 0xe9422d884902a6) (w 0x9de1a388c88487 0x2bac2b3895f12e2 0x2124624896f0486 0x15a44b8424392f6))) (q (q (w 0x25bc07a8e21074b 0x90c4b083491892 0x22f608481269093 0xe92424c84912d1) (w 0x1c0400781270216 0x25a412189610692 0x90e624896f01ea 0x25a41218d6312e9)) (q (w 0x90e424895f0ec2 0x84a424cb5d12bd 0x25a42b489710fbe 0x90c4b189690ae2) (w 0x23d2121cc4912de 0x3ec47a48019002 0x231e37588ec81f7 0x275a00bc171002d))))) (q (q (q (q (w 0x1b7c29e834f02ae 0x34cc53f41579622 0x1f4440e88bf0ace 0x13643c884031072) (w 0x1d0c04a8b1f0d4e 0x7240d58349069e 0x1d243a681570d4a 0x1e8c2f28b110536)) (q (w 0x14f626c81bb0396 0x12dc41c802b0cb5 0x13640e581c90a7a 0x1d243a681570d4a) (w 0x308a29ecb110536 0x2a4232dc2650e56 0x20e445f865b16c2 0x180e26c86030806))) (q (q (w 0x180a32dc2191165 0x1a940e48349069e 0x39f467987490e9a 0x1d0c0ab88ed0bc6) (w 0x3ac0e581bb09b2 0x14f402a881b002e 0x1cec588829b038e 0x180e1a489108a7b)) (q (w 0x206c67947d191b6 0x7243e881ca9167 0xe3c03a865a917f 0x92421781f68cb7) (w 0x152464c7430e9a 0x1c2c49088d995da 0x1d0c3a681f70cd6 0x31fc46c48df8e92)))) (q (q (q (w 0x1c82385c66b0e16 0x330246cc4cf09fe 0x15b468849118176 0x39f4490c9110efa) (w 0x236430288ed0bc6 0xd3c26c87430e76 0xbac00b870b0692 0x20e446488df05ee)) (q (w 0x55c352853d117e 0x1d0c3a684d90536 0x6ec0e480eb0e92 0x5e0e38b110396) (w 0x1cec02a8d930055 0x55e00b80eb0e9e 0xa6e1c7829305e1 0x1d3c39d8abb1241))) (q (q (w 0xd3c1a481cb06aa 0x4c2dc89208a7b 0x1b94476853d0afe 0x2c441a4834f0e86) (w 0x55c0e581c7002e 0x267c13289ba82af 0x178e1a489b88a7b 0x7240e581570fa1)) (q (w 0x25bc2118c9882af 0x2d44584470b939a 0x1f442b6896e8fa3 0x219a3e8c81d0a7a) (w 0x4a433c38f00ea 0x1f440b485b90b62 0xcdc0ab860310ce 0x6ac0758349069e)))))) (q (q (q (q (q (w 0x5c0e581bb0392 0x55e0e481cb11b6 0x3072023c077008d 0x1a0c04a8d511766) (w 0x4c58887430fe6 0x3ac0328221008e 0x5c0ab83490a7a 0x40e5834f0392)) (q (w 0x187c464416982ae 0xd24395853c8377 0x2d344ec4603869e 0x29b2301c34f0c06) (w 0x6ec301856d1b26 0x1d3c39d816912f2 0x2c440e581c901d6 0x196c0ab825b002e))) (q (q (w 0xb2200bcb1102ae 0x307a0abc1770432 0x164c3d088e91642 0x394c04d416987d2) (w 0x3ac1c7801719e2 0x16d445941bb80ea 0x28220e5c093118e 0x14dc0e580550056)) (q (w 0x7dc6a4897a8397 0x72c46d868902d2 0x1a540dd82eb0bc6 0x1a9c2788013081e) (w 0x1d3416882c90622 0x55c1788743066e 0x16141e0834919e2 0x3ac00b818302f2)))) (q (q (q (w 0x29ca0b4c38f00ea 0x1d9c4cf41bb8a76 0xdc09541cb8176 0x5a6075801702d2) (w 0xb464d18ca31415 0xec4188c3bb1b65 0xedc0bd43b19036 0xdc62e43bb8306)) (q (w 0x2aea2f1c73b0e9a 0x15bc4ff45378a6e 0x1d3c39d89f90a6e 0x2902301c35511b6) (w 0xc0c2c9865b8c2a 0x1a263a78337099a 0x1522395c5711476 0x6860d08179007e))) (q (q (w 0x1cec5398a9b0102 0xff40b4874f0e86 0x180c39580eb002e 0xd2470a816901d6) (w 0xff416540818ada 0xff418887e28e57 0x2a6c0048a708623 0x14dc39587d19372)) (q (w 0x1cec3a783550102 0x26e2395c6030692 0x251240dc97912a6 0xf401f881b0a0a) (w 0x1cac0be81830276 0x180c1fe80810622 0x3ac1a4873b0e9a 0xfc50a4081802e))))) (q (q (q (q (w 0x11c49d86430026 0x1c2c110868300ca 0x180e075802b02ba 0x68607581a10a6d) (w 0x6840ae860314e1 0x68602a845b1032 0x1d3c39d873100e5 0x19dc1818a908c07)) (q (w 0x108c3018a471be6 0x1d3c39d85371bfa 0x180e22d881901d6 0x4c01f857f02f5) (w 0x194023893b0c86 0x57438582210d06 0xedc19986030056 0xcdc3a680550342))) (q (q (w 0x3ac1aa874f0e76 0x14f440c85c5002e 0xd24040845b02d2 0xcc0954047869e) (w 0x1d34281863c8067 0x2c4c5f141a18e76 0x68641c81a10942 0xedc1da817b0afe)) (q (w 0x6821dbc7490e9a 0x60c0bc857f0782 0x6863a4874d076e 0x15b42b285b7139d) (w 0xcc0d043b7939a 0x11c1db801701d6 0x116c29e8333069e 0xd3c0b483490102)))) (q (q (q (w 0xe9c2ca849a8343 0x109c564897911c6 0x1ac430a86790cee 0x1b6c1028b0700ae) (w 0xcdc5398a1714da 0xe9e22d88190e92 0xe9c2b685b708cd 0x840a983b70342)) (q (w 0x3ac00b80470762 0x20422d81690a7a 0xca010c34f0692 0x1d3c181403381d6) (w 0x6863448a46808f 0x11c2b8865b148d 0x14f419b83bb0b26 0xd24040845b02d2))) (q (q (w 0x14dc0758017069e 0x1cec3a783550042 0x682010c0170066 0x5a429e80eb0ae2) (w 0x39ac1a7834908b6 0x23b436e83328067 0x14f43a1802b00aa 0x1bc1a7834908b6)) (q (w 0x28941dd80770026 0x1aec19940478e9e 0xfc00980470c8a 0x28941dd8077007a) (w 0x8400b80eb0e9a 0x1d3c1aa80330a6e 0x116c0b4853d0e76 0x24ea023c34f0692))))))) (q (q (q (q (q (q (w 0x574199870b0442 0x1f02037c45b1032 0x20602a83b1033e 0x1d243a1833700de) (w 0x14dc010801701d6 0x14f439d874f06aa 0x116c1a7834902d2 0x11c2d785890026)) (q (w 0xac04040478066 0xcc29b853d008e 0x1d243a1873b08b6 0xd541a4834f0e9e) (w 0x840b4801701d6 0x246c2dd8dec8067 0x136426783fd09fa 0x1a4c37586dd1412))) (q (q (w 0x1d0c1d887c10f8e 0x1802023c3550e92 0x18143e980090e0a 0x1be4d18a0b13fe) (w 0xc4448d82ef08e5 0xd2403783fd1caa 0x5c0108033008e 0xd540b4869301d6)) (q (w 0xff4188847680df 0x1bc07580170103 0x27fc2b68398833f 0x67c177c9a31416) (w 0x84019834900de 0x5c04082ee80df 0xd24010803301d6 0x26bc59a8a6c8103)))) (q (q (q (w 0x564548419f8ada 0x1aec0cf89bb14e6 0xff40be83c10d4a 0x1d342dd86050bd2) (w 0x13642678749066e 0x84019804700aa 0xd24075801702d2 0x282a0acc08100de)) (q (w 0x56404080330722 0x2cd40048a6c833f 0x268c28287d085df 0xf401f864505de) (w 0xed41e0882502f2 0x1cec19b874d0d4a 0x11c02a83490e92 0x5c0b480210066))) (q (q (w 0x564040806f01d6 0x1e944d1406f833e 0x1942f18bbe8667 0x1df41af866b0256) (w 0x23a459083f3066e 0x5c07583f31706 0xd3c1a481cb02d2 0x67c03786a70666)) (q (w 0x1541a4808102b2 0x5a40108033008e 0x2672023c0eb002e 0x1dc009406f81d6) (w 0x1de3a78a250776 0x2461b81fb12dd 0xdf2040c59307e6 0x29cc2b6815982a6))))) (q (q (q (q (w 0xcc0b483370102 0x5c010804700ee 0x26ba040c05501d6 0x16bc465419f8ada) (w 0xd240378081033e 0x5c010804700ee 0x543e8406f81d6 0x1dc1a4803305a2)) (q (w 0x1bc0758017008e 0x563a487430042 0x1dc00a831105a1 0x5c0758349008e) (w 0x26a200ac0330042 0x14dc1a485710342 0x5439d874f06aa 0x152200ac16901d6))) (q (q (w 0x1cec2b688cf1116 0xd5400a84890e9e 0xadc081401786ae 0x228a010c45b0012) (w 0x1d3c29b88cf0ade 0xd5400a873b002e 0x2b04069401586ae 0xce02589fe802f)) (q (w 0x11e480856f1c19 0x34e2025c1d708f9 0x17645dd406f8dbe 0x19fa03bc7390e66) (w 0x19dc706408192ce 0x19d44ba40d39cd2 0x19dc4ba41698cda 0x28120cfce2512d2)))) (q (q (q (w 0x22ec55041a18056 0xb4625984b0856f 0x65a188c895125e 0x65e1cd839d04a2) (w 0x17f2199c78d0bdd 0x73c2fc437d8ba2 0x10b438641cf8a22 0xe6612881f68723)) (q (w 0x15b40eb800d1489 0xec62a98a3c874f 0x38e21dac3f31899 0x25440ab82f1081e) (w 0x33c46348013052e 0xb044518ca100ea 0x144010888b1476 0xf7447a89e10392))) (q (q (w 0x864d483cf07ea 0xb9428d86e91c71 0x47c19580aa85cb 0xede3358a411c72) (w 0x1d4c18184a30751 0x28f21d4c66b076e 0x16b42c28567057a 0x1d4c36385471c1a)) (q (w 0x104415f87e2876f 0xedc520851b023e 0x2b4c067866b05ca 0x228c1ab84fb1142) (w 0xce41af81f10752 0x72416042bf86f6 0x2b4c06788a3057e 0xce41af81f10752)))))) (q (q (q (q (q (w 0x47a15fc8a106f6 0xdec520851b0dce 0x1adc2748e0a823f 0x34408f8625006a) (w 0xafc0ee805111ea 0x2b4c0168a0f122a 0xd619c835f03e2 0x18dc35386b91481)) (q (w 0x1b5c46e40d19706 0x2c2c9800301a2 0x283c48a803513c2 0x7c456980cf0cd6) (w 0xb3a01ac33906be 0x196432885530c9a 0x174404818f05c2 0x11c4362405d885a))) (q (q (w 0x1744f088a1032a 0x25a418e83390176 0xf6c0658d4081a3 0x2cc42b388f5147a) (w 0x2cdc26b8ae101a2 0xd456488e310aa 0x25a457683a71476 0x75c0e480da81a3)) (q (w 0x207c49e88a281b7 0x19d43a98e5b162e 0x1a9c06d80d11c4a 0x238c2688b830b26) (w 0xe9c51d80351592 0x26a4576866b0042 0xecc1d882e68043 0x127427783550aea)))) (q (q (q (w 0x1ddc0f28ec51146 0x1d4c72d8b17103e 0x39c4d480bb141e 0xa2c2b2830c806b) (w 0x1a9c35a80351476 0x2e0c6a389e10322 0x164c404868f070e 0x30dc5708b3711c6)) (q (w 0x31340fd88551592 0x96c70586750192 0x19ac3c080bb141e 0xce459a8a4107e6) (w 0x176404d40359352 0x17f40e782fb01a3 0x1eb43d788f5147a 0xa2c4f185650a0a))) (q (q (w 0x47e19585931476 0x1d4c58b8b791145 0x29141958d9b023e 0x2e0c06d85930d4e) (w 0x2bb4335878109a2 0x36e59a8a4107e6 0xc1bf88e51489 0x288451e411f8ea6)) (q (w 0x14842bf811d0ace 0x9ec7068bcb0b5a 0x1d4c1958df50506 0x2ec08f8a4509f2) (w 0x2cd45208aed0cd6 0x2b4c06788dd15c2 0x23a4590835f03e2 0x47619c83f301b6))))) (q (q (q (q (w 0x4944f083fd0195 0x23d40eb805d147a 0x28ec4f1856d0aca 0x2c8456980cf023a) (w 0x23a457084d7166e 0xd44b480db11ba 0x2ec19c802107e6 0x864d48aed0f02)) (q (w 0x28f42fc85110101 0x15b42b281d70a0a 0xaf201ac45b0012 0x12fc3fc849f029a) (w 0x28844088d411c06 0x147c73981110606 0x2063a980e7070a 0x28f42b385050729))) (q (q (w 0x271c01a8a3b0102 0x847058e250cea 0x1e8c1ad825b15da 0x20607188a2806b) (w 0x204411f81251afa 0x19fc01c8b708197 0x36e0798ec30256 0x383208ec5651479)) (q (w 0xa842bc89b7132a 0xf2419981470962 0xfe4165411f8a0a 0x2b8440489e10323) (w 0x1aac1fb84d111ba 0x1543c08eab1352 0x389433a80c9023e 0x169412d837b0cd6)))) (q (q (q (w 0x47e5228aed148e 0x14ac0eb81490239 0x291408f805502a6 0x52633d89c6823f) (w 0x73e1f483ed10ad 0x5742e181dd948e 0x39c33d866b10be 0x164c4a341fb8cea)) (q (w 0x1a844f0833b186e 0x247c0f887dd0766 0x25fc49e89a90eee 0x1d4c02a880b09d2) (w 0x383211fc0e7039e 0xecc145c67d0f26 0x22144f0834f03ca 0x1d4c073825b06b6))) (q (q (w 0x1d4c50e828a8543 0xa8413b89a88517 0x19ac7058a47047e 0x1540fd86750cf6) (w 0x7ee33c867b1482 0x28f211fc5b111e9 0x28f20fdc67b03f6 0x7740ae42778cf6)) (q (w 0x39c33d866b10be 0xd7442641dd8cea 0x202c4bf89a903e2 0x367a150c0e70846) (w 0x1a9c3ec881f05aa 0x226444182a10c42 0x10cc36981f70ae6 0x15412d8a47039e)))))))) (q (q (q (q (q (q (q (w 0x1d4c29580e70966 0x1cc444080728543 0x39bc0e788f501de 0x1d4c07384230f02) (w 0x147c02a82a1148e 0x9dc33d866b03ba 0x15433a81fb0292 0x19ec520867b148a)) (q (w 0x23ac26840ef8cf2 0x19d43558e0a83bb 0x97472489a903f7 0x108c33d88f310fa) (w 0x326447481dc8543 0x73c4d4833904ba 0x108c073875b141e 0x217a0eec45b12ae))) (q (q (w 0x19ac0ee425d8aca 0xa8433c86750cf6 0x1ad474d883283bb 0x12c431086a70d16) (w 0x1b4c0ee81fb141e 0xa8403987a70b96 0x19ec335825b0f02 0x38942a7875b0cea)) (q (w 0x331c02a842301de 0x3b8a0eec67b138e 0x3cc04041fb869e 0x278420e87a70e62) (w 0x19f4706852103f6 0x12540b388cd0da6 0x1d4c70584b1039e 0x153c3ad867b0cd6)))) (q (q (q (w 0x39c0ee838501de 0x97402a87810cea 0x1522040ccc701de 0x2902077c7f7116a) (w 0x20633d86790102 0x73e2828565000d 0x62c0eec6bb1c19 0x1cb427586268317)) (q (w 0x26542858777136e 0x271a12ec5050d82 0x160c47a888d023e 0xa8633a867b0b5e) (w 0xa840eb850506f9 0x28f412e818b0a4a 0x19ec2828007039e 0x19ac33a80e70eaa))) (q (q (w 0xe72003ce25096e 0x1a0c5c10908da 0x152003c67b1c8e 0x19ec5238035806a) (w 0x27e433d80071352 0x49a003c67b0102 0x3a42b38a3d0216 0x1c11482151146)) (q (w 0x115c712825b0cf6 0x2c720e7ce25000e 0x9764bf868707e6 0x73c01ac0351351) (w 0x73e040867b13f2 0xb72145c28b0765 0x13ec45180e90fbe 0x14143a98229042a))))) (q (q (q (q (w 0x20433d89f9039e 0x382c712800704b6 0xd4712800708ae 0x1e040867b13f2) (w 0x291a01acde91535 0x367a003c67b000e 0x17f2040c3df1332 0x25cc288809b0baa)) (q (w 0x15841de8e1d0b5a 0x14143a987770c3e 0x45625f8114839f 0xe2a150c55f11e9) (w 0x161c21b42bf8eae 0x2022160c5051486 0x1c8a064c0c910d2 0xb2e503846b0a22))) (q (q (w 0xb3e30f82f70479 0xd0a0c1c18311e9 0x1434408824f0222 0x30fc09142dd8ee6) (w 0x14842d6854685cb 0x151c266837685cf 0x1bc438c430d8eae 0xd0e2b28a6c8667)) (q (w 0x35da1bbc7611aed 0x15c452043958176 0xcac282804a874f 0x29042b88a8f0097) (w 0xec62db80548753 0x2ec3c088c1036d 0xeee687879a876f 0x2ec3c3833b194d)))) (q (q (q (w 0xf6e2ae80548793 0x87c044875503b5 0x1c4c34341db935e 0x87c0ed83191b36) (w 0x76e4d787690eaa 0x61c16c81df0fc1 0x20ec05280c1005a 0x1194569884d121e)) (q (w 0x21f459088691752 0x1934101402d8846 0x1e9c19c883b026e 0x3063c0875b0846) (w 0x3042f5858b0b51 0x1384475868b0aee 0x15ac3ce87a700e6 0x108c01688e911e6))) (q (q (w 0x3da060c7810eb6 0x3de3ad88f3012e 0x233c08480970ded 0x18c23182ff1b36) (w 0x3044e680f710fa 0x285c312866b03b6 0x1e8c003896f123a 0x18e5398781096e)) (q (w 0x18c20a80970511 0x285c48e80c1139a 0x25bc0ed862514e6 0x12dc33587a3000e) (w 0xf444d7406395da 0x21c539806307d2 0x172448c88ce80c7 0x94311809100ce)))))) (q (q (q (q (q (w 0x2aa012c4c50496 0x15f2043c321085e 0x29b40318055004a 0x38b4012ca6d16c2) (w 0x71c084812481ef 0x256c16e87f5119e 0x3b607681c1068e 0x27340768df3135d)) (q (w 0x3b6031805516ba 0x4de1b3833d06bd 0x9468880f701d9 0x2d740aa89cc81db) (w 0x3de43e8bb9082a 0x29cc07b88e90589 0x37cc4d787690aba 0x18c02a80ed11ea))) (q (q (w 0x9625b80251a22 0x29cc1f6816d0db5 0x1572012c02514da 0x15401287690f6e) (w 0x12da012c4b700c6 0x116c3c780330aba 0xce3db806300aa 0x12dc34086670961)) (q (w 0x18c02a80250f6e 0x100447a40258066 0x18e1c788f48067 0xb32012c16f0049) (w 0xaa41dc40ed86c6 0xf4c30583ab11d2 0x1e1c20b83410d86 0xe1c16c81ae81ef)))) (q (q (q (w 0x15b40124155978e 0x13c347890282df 0x15840fb404d809a 0x19f2027c05f0c32) (w 0xa120c3c753099e 0x1b60af816500da 0x57e0ab82f11535 0x57a0d7c3b30961)) (q (w 0xc2c09d889700ea 0x133c26c82970986 0xf9402883cf06b6 0xf9c47a801507d2) (w 0x26a0afc45b13ba 0x298c09d80790536 0x227414785990926 0x5620edc01500a2))) (q (q (w 0x76c0accbdd02de 0xfa41f283cf06b6 0x116c4ee83e711ea 0x76e1f48a9b02be) (w 0x2f40a084e514c5 0x16640e3831f02f2 0x14444e807100ce 0x1d41498156817b)) (q (w 0x4f409d88970136 0x564249415780a2 0x57c0ed80bd02ae 0x2774028889d002a) (w 0xfa41f283cf08b6 0x156200ac3e711ea 0x1463bc81170bb2 0x22f205ec5d300a9))))) (q (q (q (q (w 0x153c258411781c6 0x34020abc02310ca 0x5663a087330bb6 0x920afc02513fd) (w 0x9b41ef415d82ba 0x77e3aa8b1a83b7 0x982101c38504fd 0x1d5c695426189d2)) (q (w 0x9fe27d8a9484db 0x3b12142c0151099 0xc8446b42898ea6 0x1e1968006851f) (w 0x1a6a04bc0970cc1 0x1e4c573429786aa 0xaa61f986da8537 0xc62162c7810f4d))) (q (q (w 0x1d543a542d98d06 0xc2e33c86ac85bb 0x21120cbc385032d 0xfcc14c43199562) (w 0x79602f81e48533 0x2382022c8190089 0x11b4165431f8ea6 0x45e00781168597)) (q (w 0x1e5a196c015084d 0xf844c5433d87de 0xbb638182ec870f 0x45200bc3f3002d) (w 0x1d9c3bf411586a6 0xee61a88b80871f 0x542118ae3075d 0xf4e3c7805487a3)))) (q (q (q (w 0x1521eec77300a9 0x1e2c02a43df8ee2 0xf963c6805487c3 0x1521f3c4c500a9) (w 0x1f2c02a43e98f62 0x103e22580548803 0x152208c7bb00a9 0x1b7402a4147828e)) (q (w 0x10ce3728054884f 0x152220c44100a9 0x185c02a443b8876 0x11c62f080548897) (w 0x152249c5dd00a9 0x114402a445388a6 0x110e221805488a3 0x152222c44500a9))) (q (q (w 0x113402a444f889e 0x126e3758054889b 0x152250c5a100a9 0x175c02a44c589fa) (w 0x13ae3e1805489c3 0x15227cc7bf00a9 0x1ef402a44fd8f82 0x1563e380548a07)) (q (w 0x1bca28dc7a30bcd 0x1e8c06a45258f46 0x14de3d185e481ab 0x11622a9c7a30f29) (w 0x1e8c22a44598f46 0x15763d1860488ab 0x23d22afc7a30bd1 0x4ec47a413d827a))))))) (q (q (q (q (q (q (w 0x5060a088f48277 0x23d22b9c5b911e9 0x37c47a407980f2 0x101e20388f481bf) (w 0x23d21fec3fd11e9 0x71c47a41c98392 0x7360e688f4838f 0x23d20bac17511e9)) (q (w 0x3ac47a40f981f2 0x1d603a88f481d7 0x23d20b8c17111e9 0x6f447a407180e2) (w 0x15de2d788f4837b 0x23d22bcc58911e9 0x70447a41bf837e 0x5f60be88f48383))) (q (q (w 0x23d20c0c18111e9 0x5fc47a417b82f6 0x5e60bc88f482ff 0x5320a7c153029d) (w 0x54c0a5414d82a6 0x1fe0a9807e8297 0x3fa2bec1530b79 0x54c20240ff82a6)) (q (w 0x161e0a985be880b 0x17e20a9c1530811 0xbcc04d8511130a 0x1cdc21386a509f2) (w 0x13e2204c7350e66 0x100c0cd45898866 0x1f240df809a8337 0x92419f41bf8bfa)))) (q (q (q (w 0x7c4102888702ee 0xa741d884b082ef 0xcfe09784a10a06 0x14da261c13d0985) (w 0xf2a29bc55b034a 0x18c14a82970282 0x3a4c13885448283 0xa5e20784f8852b)) (q (w 0x355a1bfc23f06fd 0x39f21e5c20116ee 0x9c42a3455b9d26 0x1c40bf458b9d26) (w 0x147c1d88a2082ff 0x16660a38bfc8b2b 0x7aa2d0c1c908f9 0x51429441eb8a1a))) (q (q (w 0x14fc1ba41458036 0x14a61a5875703d6 0x7442d7c40708f9 0x14a45b285bb0b63) (w 0x15fc4db8d9f04a6 0x13e428184450886 0x16de0a3840107ce 0x1c7c23c879f02d5)) (q (w 0x13ac2b885db0bbe 0x383412989770886 0x16dc1f283e1003a 0x16de02f81470802) (w 0xdc420388270af9 0x13e4275873509c2 0x76c4bb84450696 0xf9c2db8c75136e))))) (q (q (q (q (w 0x12c22dbc1470802 0x1434275816708e2 0xf9c4db8977088a 0x59a238c1470802) (w 0xf941f085b99272 0x16ea2dec3e70e8a 0x176c6cf82530a52 0x13e428184430afe)) (q (w 0x11c463a87210b7a 0xf9c20081470b6e 0x16ec203880088e3 0x2d942d745b78b0e) (w 0x16dc2f984b10b22 0x14341a581e302ce 0x13fc2f945af8e42 0x11ea2dbc72108f2))) (q (q (w 0x16dc20385870be6 0x16bc129809305ee 0x253c12945af8e42 0x1c843ab85ad03d6) (w 0x11f22dbc5af0b02 0x15f420384ff0172 0x2b22bec5b70e42 0x94c0d1850d0ab2)) (q (w 0x11ec3f182f708b2 0x16042be85f30a22 0x1c8423885af0afe 0x367c0088dd8815b) (w 0x1b3c23d82f7100a 0x20ba286c16b0b5a 0x11ec17b8d9f11ca 0x90c203850d16ca)))) (q (q (q (w 0xdba238c73f08e2 0x2562286cea712b2 0xe0c22484d50082 0x10dc0cc847d0656) (w 0x6661c087550a0a 0x11261ee844109f9 0x10dc23e850d136d 0x2802286c1d7080e)) (q (w 0x22322bec56510c2 0x122a2d7c75501ce 0x2f2415e8095049e 0x1428d849717c2) (w 0x10d42888ec3029a 0x14142208a07087e 0x5d45b2853f03ae 0x15fc28d89671c42))) (q (q (w 0x281c21f8511000a 0x141426481d70882 0x6944848b64892f 0x1c540eb80050afe) (w 0x1434121847d136e 0x6960eb850509e2 0x16de1f283e11cd1 0x16f426383e70b71)) (q (w 0x69c2c645b987b6 0xf9c28184f90bb6 0x104095458d885e 0xc5a020c06504f2) (w 0x101c5b2831781ea 0x1114221809a8b77 0x12c0eb85ba8b7f 0x2ac471b8d308b77)))))) (q (q (q (q (q (w 0x85a2e4c0f50eae 0x166a2e5c21f0f3e 0x15bc3b445d3846e 0x19c2df45d79352) (w 0x177617d80d504b2 0x32ec03284570ba5 0x2d922e9c7550506 0x178607a8ea7055a)) (q (w 0x2cb437e86fb0009 0x13cc033809b0bc2 0x1bf437d86f909e2 0xab400e45e19176) (w 0x1bec27885e104a6 0xab645d86fd0d2a 0x17864bd89cb13b1 0x15fc3b2837712d9))) (q (q (w 0x1a5437d84f1000a 0x9ea2f1c4e90dfa 0xab42f185e58b96 0x1a5437c84f11176) (w 0x5a457642ad8dfe 0xbe430f84330bca 0x1a5437c84f1055a 0x51a0b4c4e90dfe)) (q (w 0x15f430942ad9396 0x27f42bf85810b5a 0x5a434a86fb09e2 0x142bf8e0c8bc7) (w 0x179e45d85e58ade 0x184c01585e98866 0x1bf434a86fb09e2 0x29322f1c5e309d2)))) (q (q (q (w 0x3d43ab86d50586 0x178e0b483470bc6 0x5a42f1816b0581 0x1be42e585d282d3) (w 0x17a2160c6ff0d2a 0x13c437e86950df6 0xfdc70989628bc7 0x17ae1bd85e11396)) (q (w 0x17be50583eb02b9 0x178c2f5861f0bcd 0x1bf434a86fb09e2 0x384c2be89c08bc7) (w 0x17a429585ef07ee 0x2d942bf85810bc6 0x1e7c16086fd0df6 0x14ac278869502d2))) (q (q (w 0xb041df85e48583 0x13c434a86fd0df6 0xb040eb85e48583 0x13c434a86fd0df6) (w 0x6c24685488583 0x3d470e8013003a 0xd6c16087690b5a 0x5a43cf87550df6)) (q (w 0x22220b4c69509e2 0x4c00e801b091a 0xb062d680f50eae 0xac0ae83eb09d1) (w 0x178e27882c08afb 0xdd452a80370f89 0x164429f85230db2 0x5a41a38385111a))))) (q (q (q (q (w 0x178c34b86990eae 0x179617b87ae8a7f 0x17941298d9f0a51 0x2334370870f085e) (w 0x14a629f85e30d32 0x19ac3188aed067d 0x14a42f186990a0a 0x28c44bb80ac8bcb)) (q (w 0x289c07e8e771c6e 0x1414258851f03d6 0x14a42f281f70eae 0x1a6435d816909e2) (w 0x2b629f85e30d2e 0x1d5c1b8882f0485 0x178c35d81e30e86 0x11c423c437187ce))) (q (q (w 0x94c39082cf0be6 0x13c427b837112ee 0x252429f850502d2 0x2b4259825382d2) (w 0x289c07e8dd086e3 0xdc207ec757026a 0x1d0c1f380fd11f6 0xf9a056c5e3015a)) (q (w 0x1d5c291875111f6 0x1a64056834d0d2e 0x164412940fd8bc6 0x1a5c3ab85230ea2) (w 0x178c34c80ad069a 0xd34074831901fa 0x174c3cf40ad815a 0x17cc26c86c90b96)))) (q (q (q (w 0xcac2d8872116ca 0x2b4282816909e2 0xe4021812a81d3 0x39c3aa84f51902) (w 0x85441684d481fb 0x1b3c26c80fd0452 0x14442d886c916ca 0x2b427887150be6)) (q (w 0x51207ec0e90a0a 0x66426a836906d6 0x8a410a850d16ca 0x1c844db80e9015a) (w 0x5a435d850501fa 0x1d0c0fb414589e2 0x44526837512ee 0x51427a8c810086))) (q (q (w 0x13c435d875501ce 0x1c8445280e9015a 0x460b4850501fa 0x101c21b81a70009) (w 0x26dc00886cf16ca 0x3f4390872d114a 0x1414056816909e2 0x6c247829c8023)) (q (w 0x10e0098939003a 0x17c278879f0a01 0x2d942d840e98022 0x4438780e909b2) (w 0x4628284f1015a 0x1b3c2e586830ba5 0x1aec16040e989b2 0x16c40748b650b76))))))))) (q (q (q (q (q (q (q (q (w 0x140428284f10656 0x6940b1801081d3 0xf7414b40e981d2 0x25a4287858c81fb) (w 0xf6c3af85690efa 0x140a0a2c6950d32 0x16341f389710762 0x143c3be416987b6)) (q (w 0x5140b481998eba 0x2c7a0a2c6950d32 0x1e7a0b4c3b107be 0x29e20a2c4f1028a) (w 0x5a431741a58ad2 0x4c00e801b1c1a 0x514129c4031272 0x94a0a2c5ad09e2))) (q (q (w 0x2902129c5ad09e2 0xdae5b082978ad2 0x15a44fc80ad1351 0xa644cb88771c92) (w 0xf9c27c8415052e 0x38941ed859306d6 0x1a5434c8271028a 0x2b627882530f3e)) (q (w 0x21dc0088e491401 0x29e46298bd11362 0x13e41d88415060e 0x1a9c2c983e70a06) (w 0x1e7c34a869907b6 0x5a46ac430789e2 0xfdc0568307012a 0x514712827104a6)))) (q (q (q (w 0xec41ef8502815b 0x94e2b48a7e828b 0x298c34c8695028a 0x13c42d680ad148e) (w 0x16fc27540ad87b6 0xec400286fd0a22 0x15bc534815f03ae 0xc1e05683db0ad2)) (q (w 0xdae1f283e11c19 0x51434a86fd0bd1 0x28ec1ed8565147a 0xc1c1b8c4f106d6) (w 0x15bc1b840ad815a 0xef400243078a56 0xf6c2bf85ad02be 0x8c60b4823086e3))) (q (q (w 0x1aec27883711202 0x28ec2d68e0c86e3 0x2541838371086f 0x13c437e8433028e) (w 0x24d21b8c0ad0d76 0xf6c2c185ad028a 0x2b435d843706e2 0x24e4118437189e2)) (q (w 0x1aec21b83711202 0x2b618384f1015a 0x24e41d883df0aa9 0xf7422884f88463) (w 0xdc61bb89d2860f 0x1d1c1f283e10461 0x14443314471828a 0x1fe202807f0fc6))))) (q (q (q (q (w 0x572247c5ad0375 0x3a44fc84f787de 0x4444e38eab1352 0x15bc2b28a3d1442) (w 0x15fc056848f0f02 0x123e2bb85ad0b02 0x25bc51087f311f9 0x19ec53484b314da)) (q (w 0x10dc2b486730cee 0x75c57680050a22 0x2b4278848f02be 0x16b42c0857f09b2) (w 0x1366621815e891f 0x15dc2be848f0a0a 0xaa247c0ad0b5a 0x15bc4fc8e0d0d76))) (q (q (w 0x80c688452382be 0x249c1778009131e 0x11c35d84030a1e 0x148c22d8b6501d2) (w 0x13c4056848f15da 0x3a66c58962808f 0x776287867303b9 0x12423f802d1359)) (q (w 0x6c4fe82c10eca 0x20e40ab83f7003a 0x9c447484e90d76 0x1e6457681dd008e) (w 0x164c278848f0f02 0x27aa024c0ad0d4e 0xe440168265168a 0x24a451189d30a3e)))) (q (q (q (w 0x15a433b8a79140a 0x9945a289e085df 0x29044e3802d070e 0xbbc4fc8a0f122a) (w 0x34c201820307ee 0x9c447488dd0092 0x1e6457681dd008e 0x2b435385930f02)) (q (w 0x271a024c4f1091e 0x10543d742658042 0x19dc53c89d30c82 0x249c10182650ad2) (w 0x34e195878101a6 0x13d42a481f11675 0x7400d89ad091a 0x20e43a98e1d07ee))) (q (q (w 0x4406984e90d76 0x9c433588dd0092 0x1e6457681dd008e 0x2b435385930f02) (w 0x25b2008c4f1091e 0x67a00ece0d0cf6 0x2bb4008801d0d76 0x4624780ad09e2)) (q (w 0x11e523867715d9 0x2b401a80499522 0x1a32069c48f0022 0x67e2178bfd05a2) (w 0x10143f1851102e5 0x17d438e41dd8f5e 0x1822168c0d30e36 0x3f414f42ef924a)))))) (q (q (q (q (q (w 0x1a94037833503d2 0xf842c684f9067e 0x4bc02383db07ce 0x16cc2d68a630ac2) (w 0x25ec6a481bb01a6 0x7a6165847a808f 0xf6430e8bc905d9 0x182424b82cb18ea)) (q (w 0x14140698917136e 0x158c53f429f83ae 0x17242c08a731442 0x5d425484050b76) (w 0x68c00281250a16 0x291c31281a70872 0x11c195847b0096 0x291a176c1d70a0a))) (q (q (w 0x146c208425384a6 0x34c002871f0afe 0x133c06a805e867f 0x125c22082cb0e3e) (w 0x261c17b89b70a22 0x2f2448b88af053e 0xc4264811112ce 0xa7e0eb850501a6)) (q (w 0x1784023805f1521 0x26c22c819502e6 0x1c8c38f83b105f6 0x75c28280d3000a) (w 0x82a0b9c609136e 0x7bc1f1820d080a 0x155444b873f1bbe 0x155c6e085190216)))) (q (q (q (w 0x10bc30680950ff6 0x1c6c02083410f12 0xbec17b82f313e2 0x144404d85bf0fc6) (w 0x12c06981730bb6 0x75c282832b08f6 0x2a4401889d90ec2 0x147c29380fe8417)) (q (w 0x35f451084bd0a02 0x69c0d182ed0132 0xcac23d804b0416 0x94c54881d70a0a) (w 0x176c2ec817281ff 0x26ec48781011442 0x15bc53982130a3e 0x2764523886304a6))) (q (q (w 0xcac23d84150062 0x3fe07f81d70a0a 0x1d4c2a0823b0c79 0x181c10f840482e7) (w 0x5d40b9877b0c8e 0xbec22c81a3024a 0x1eb46cd85bf0fc6 0x3fc02986830a22)) (q (w 0xcac025803108f6 0x3fe0eb850501a6 0x24fc4dd83830719 0x57431283cf002a) (w 0x3c76c41738056 0x25ec663877c8347 0x5f2105c75b041e 0x31bc0c1423b827a))))) (q (q (q (q (w 0x704138830c85db 0x2a5c44d42f381f6 0x1d5c0d18e370a3e 0xd1c7108a788347) (w 0x29041b880f50ad2 0xe1e3ad802b0a2e 0x60a176c2ed0529 0x19c3f1438d9daa)) (q (w 0xa4e14983c48723 0x3ae03a80eb0305 0xf1622084c508f5 0x3af433d80cb14e5) (w 0x2ec2b3877d0ada 0x26ec0eb803112f6 0x13e21ecc67f068e 0x6ea1f1c1470802))) (q (q (w 0xd4c44b83d901b6 0x11ea1a9c67f06a2 0x12c21ecc32f0802 0x234221cc167028a) (w 0x6021abc35706aa 0x100c1e08013047e 0xc8416982c913ee 0x3e43a7873b0432)) (q (w 0x2d744e9401380ea 0x6062d6873c81f3 0x167210cc3b109f9 0xc940a342c981a6) (w 0x5a427584ab0da6 0x3a3a169c3db0762 0x16f41f1432589c2 0xf9c0a385bf0783)))) (q (q (q (w 0x247c36886ca88ff 0x13e2246c619127a 0x12247c44107ba 0x205a002c1d70a0a) (w 0x125e4d484eb0762 0x25d2254c8431361 0x274c10184ab9c4a 0x544948a230182)) (q (w 0x1243be802b0a56 0xbfc16842038176 0x1d044e38d0107a2 0x233411985cf0e66) (w 0x158426784b11296 0x159c33b866b0056 0x2ec101877d0a9e 0x108c5a581b685ff))) (q (q (w 0x12cc28f89c70672 0xbfc4a58a3d0b9e 0x1e0433582030cee 0xac02480150efa) (w 0x305c57642038176 0x26a101c203140a 0x4ec1e342ff80e2 0x1134149413b80c6)) (q (w 0x113c09d429387a6 0x3be4012413b87a6 0x5342b382e6878f 0x8444618109107e) (w 0x7041fd8a790446 0xa4465b8e21149a 0xd1c1e3875701ea 0x88e2b38a788423))))))) (q (q (q (q (q (q (w 0x8441e8c37112e9 0x1ec4748c0c8423 0x1e1c07c89cb107a 0x3e64e98a231252) (w 0xfee10885c1078d 0x24a40ff80c513a5 0x96c1e38a911446 0x8461fd89eb0422)) (q (w 0xdbc07881710999 0xd2c1a688c3043a 0xefc07841719d4e 0xd2c1a688c30ada) (w 0xd1c1e88171004a 0x26c228819681e3 0x14cc1cd4171838e 0xfee228839a832f))) (q (q (w 0xdc40788e210349 0x6964ba8a411d4e 0xdd225ec2970045 0x96c1e387570346) (w 0x3c60788ea7034a 0xd1c07a8e210445 0xd2418c41a386e2 0x3d40788aeb13d6)) (q (w 0xf74207839c834b 0x69470789d28447 0x68e0d189751522 0x1d4434e87e50289) (w 0x2d4c38c41a58a3e 0x25d218cc5030bb6 0x1d0c1ee8371145a 0x2a3c3f284270632)))) (q (q (q (w 0x16b473482110592 0x1d7c0d185b30b6e 0x54c1b7431994f2 0x6941a583491602) (w 0xf7c1d88a350a92 0x84422d83190a3e 0x16b4734875701e2 0x68c2d985b701ea)) (q (w 0x108c5d6812a8347 0x383c55889d31d7e 0x1d5c10880f107d6 0x21f43be84ab01ea) (w 0x68c3ad84d111d2 0x3c41f585931522 0xe1c4ba41a38422 0x69407a8654834b))) (q (q (w 0x19c20d2c1a30eae 0x56a18cc1a301ea 0x20d4135805b0ace 0x1054228846310f2) (w 0x2c040f18d1f000e 0xe2c0f885450006 0xc141b883dd149a 0x9b453c831912ea)) (q (w 0x84407883eb01ea 0x16e0d281a30eae 0x26a0adc7cd0b6d 0x113c0d1c8bb12d6) (w 0x1f940a284fd05f6 0x29e41ef83b1151e 0x941e9856d0aca 0x69602d845b0342))))) (q (q (q (q (w 0xf541c481310601 0xd042b28027171a 0x1e1c1f58761082e 0x3bcc3488974804f) (w 0x9c4e98a790046 0x2b8426b88e910fa 0x16941f5893111ba 0x9454881a513d6)) (q (w 0x24a410880f100b6 0x9602d80250aca 0x6f40e686bf07ad 0x56c0a240278982) (w 0x2a3a02dca790762 0x1d446140f18a0a 0x15cc03c818280eb 0x17fc008871e80f3))) (q (q (w 0x13ac270860882b7 0xe9c3d741a58802 0x73620885fe837b 0x29e2108c10f115d) (w 0xcbc4db8211052e 0x281418d8aaf0656 0x9450281bd004a 0x9ae19f85f8837b)) (q (w 0x1444135829f0bf1 0x1324503843f08d6 0x14140de837713a6 0x9450283a703ae) (w 0x29041098efe837b 0xa5e0128a05074e 0x1d5c07a8ab10861 0xc414b8a790686)))) (q (q (q (w 0x9450281bd12ea 0x6f60598912804b 0x20a2012c025151d 0x26dc33742978962) (w 0xc0605e8448853f 0x50218cc43b09f1 0x34547433f86aa 0x28145488025136a)) (q (w 0x9c474982ec8687 0xd0c536805905db 0x1d21a1ca0503a2 0x18c0be8183027a) (w 0x4f61ca897480eb 0x1d20bec3c70685 0x3e406240758282 0x54511892906f6))) (q (q (w 0x30bc03a89eb0a56 0x5f41388e93099a 0x944da8343077e 0x30140bd40f99522) (w 0x114404d8071016a 0x5060d383bf017a 0x119423181851125 0xbdc43e8871000e)) (q (w 0x11543be88f305aa 0x3e44e9814117ea 0x2ec4948415034e 0xc2fc801508b6) (w 0x1e1c19d85fd0b8a 0x1334617807513d6 0xefc0be82711d26 0x2a4401289b50686)))))) (q (q (q (q (q (w 0x13e42138a8e8007 0x1e05e8e6907ba 0x29416b8263100d 0x118c1af81850756) (w 0x21f4590887108ca 0x10745fa877d11e6 0xc07c89d3000e 0x1d44f5833b0f0e)) (q (w 0x133461785c509c6 0x3a4c14a85fd0bf2 0x541df817d04e2 0x2a4405d89290686) (w 0xe3f28025136a 0x3044e984bd0955 0x5f429580030efa 0x288c4948343002a))) (q (q (w 0x944da8a910176 0x11dc22286be8007 0x272c250400788fa 0xe1d3800280eb) (w 0x29600a80c11be5 0xec40bd806505c9 0x165c2fe8c6f094e 0xdc44ba8a8f0fca)) (q (w 0x3a4c1df8271052a 0x29207cc3a71e02 0x24a450281a10a56 0x944da8a911446) (w 0x95c096817a8283 0x22c2a2810118de 0x27ac7808e9304e2 0xf440a083a907fa)))) (q (q (q (w 0x3e44e98a910006 0x26d2001c3a7077e 0xa07cc025027a 0x1652001c0f9097a) (w 0x43443f41018222 0x4b62648609080a 0x2a3c0a3856900b5 0x29042878ef914da)) (q (w 0x1f9401289b51be6 0x129c66f892c80b7 0xbdc47980411642 0x17140d3809b0ca2) (w 0x17f454785110a16 0x12ec18e847b0bf2 0x1e047558a6d08b6 0x22844f5800b0b26))) (q (q (w 0x288c0a080030752 0x2a4402d83d11252 0x3c44e98025136a 0x1064e9805b0282) (w 0xf4419581dd0751 0x5040208a8f0a0a 0x274c012800300b6 0xc2b480228007)) (q (w 0x1622001c0f91482 0x1172012c3d3089a 0x238c6de8bb90612 0xe9c001404190f2) (w 0xbec227809a8007 0x21f40c4846880b7 0x48c1d88c3e81e3 0xf9426340f98bfa))))) (q (q (q (q (w 0x3e421383068247 0x144401c89fd0136 0x17e425384e1017a 0x28241ed85970bfa) (w 0x30bc1df8c6f02f6 0x57c14a8e9304e2 0xbfc0c140399886 0x3f207cc13b0526)) (q (w 0x369c78140fd87a6 0x28f20a0c003027b 0x15bc4e384b50dea 0xc753867916ba) (w 0x24420a0cc490282 0x5ea0becad90202 0x138405e80630b46 0x17f41768c6f094e))) (q (q (w 0x9c41df83db0b2e 0xbcc4ab82951d26 0x2f0a0a0c14102be 0xc1407888b711d2) (w 0x3124078c3ed03fa 0xc01c81410616 0x614176815e830b 0xaa4078895d0486)) (q (w 0xc01c81410616 0x3c654d8039877e 0x26c007802517e1 0x13840ac84a702f6) (w 0x17f42cb8c6f0a22 0x9c474982950bf2 0x3c41ed853b02be 0x31d2007c039077e)))) (q (q (q (w 0xf945b284e501ae 0x2824156814509d6 0x93a012c3b1001e 0x38846478cd1012a) (w 0x944e083471792 0x2b2c0018db10762 0x10cc238402582be 0x17f445d8a090a16)) (q (w 0x9456583b10bf6 0xf6c504402582be 0x512012c0250073 0x16cc49c83e100ea) (w 0x40413681691382 0x1d607a875705ce 0x9403a840b1401 0x9601c80031b62))) (q (q (w 0x109c27085db0335 0xf8421381448073 0x35e3ab80ee80eb 0x3f420781970799) (w 0x57a077c3dd07a6 0x204a078c003027a 0x12d408888531022 0xec451a8365138e)) (q (w 0x15bc2b28a3d07be 0x3c6078800302be 0x1f9c118810f1335 0x5143a383e50ab2) (w 0x3f603a83b107be 0x3ba087c5b30581 0xae408481530296 0xd1c14883dd1a4e)))))))) (q (q (q (q (q (q (w 0x5f43be413d81ea 0x50607880030cf2 0x566393840d18cd 0x4f4526810901ad) (w 0x3d43ab83dd0572 0x21ec439826c827b 0xd944eb877d18ce 0x3d41738679027a)) (q (w 0x1bd453e413d8eae 0xf6c1b289d70202 0xc33c8141027a 0x3e0788025001e) (w 0x2d72012cc670ef9 0x1ab43be40f18d5a 0x4044b8875f027b 0x31240af80f112be))) (q (q (w 0x2122007c003001e 0x3c612180f51a4e 0x20a0c1470fb5 0x92c2cc417b87b6) (w 0x626297862c830b 0x65e3af8761108d 0x336a0d0cbd50599 0x91c1fd42318d52)) (q (w 0x51402d84fc848f 0x16e1d883df07a6 0x3c12d81970ef9 0x51600189f90cee) (w 0x3aa20cbc3dd048d 0x26a123c2170382 0x4ee031813b0526 0xffc1b584c71c19)))) (q (q (q (w 0x19b433b81410806 0x57c3088001004a 0x7544b5402582f6 0x283c06289e083ab) (w 0x16c2b789c7122a 0x57c12d800103aa 0x5ec2a780230762 0x6b43eb4257804a)) (q (w 0x26c04a8324835b 0x3f40ea8433028e 0x95c0bd83b10002 0xc0078145004a) (w 0x51c2178720804b 0x12c4066818481fb 0x23a4336883c830b 0x27840da8b5d0f0e))) (q (q (w 0x6d61f689c7122a 0x41ed81d500b6 0xec40a280030ade 0x3c233854f0046) (w 0x96012815f0a76 0x10bc466813f09b5 0x1d3426383e7028e 0x139c0b385bd0e6e)) (q (w 0x5040a3842f01fa 0xc842588b4d07ce 0x48c49c405b8002 0x5a403a87cd012a) (w 0xc000805b0762 0x3c0bd8025001e 0x9040d881ac80b7 0x1e1426f85a909ba))))) (q (q (q (q (w 0x1e843cd8481065a 0x8143588caf0f06 0x238c43c885b15aa 0x2154570804d1592) (w 0x48e1bd80030c92 0x1d842ca8ad105a5 0x22e4091825302f7 0xce4000885515c2)) (q (w 0x16c29e881d0c92 0x94295800f0006 0xb0a02dc14506f6 0x377c5a382790592) (w 0x13ac281876d05ee 0x17dc2ef83e10936 0x151c095810f1176 0x1d5c07a8ab11d7e))) (q (q (w 0x1d92091c025001e 0x100c2de824b098e 0x10bc07e859909ce 0x12c45618141028e) (w 0x3bda0a0c3db0642 0xc00081410202 0x940be8025001e 0x6120a0c12300b6)) (q (w 0xaa433b89c70202 0xe4c01141018002 0xba40a0810113b2 0x3c001812300b6) (w 0x744176400f804a 0x960078059001e 0xdbc2d881bd0255 0x16e20381d11d4e)))) (q (q (q (w 0x17e43e284e318e5 0x9c40e88e93052a 0x28e051830e8203 0x30ba091c4e10351) (w 0x50607a83e1021e 0x242404882130231 0x4240a5414583ae 0xd3c43f80ef0602)) (q (w 0x4b4202833107a6 0x110423d847707ba 0x6fa077c4c503ae 0x60c0bf80df17e2) (w 0x66c021414b80e2 0xbc41568511066a 0x52c2bb8579096e 0x11142df844300e2))) (q (q (w 0x7441bd84c50876 0x12da021c3e700b2 0x10c0bec479114a 0x10e02c81d1098a) (w 0x10ec2df84430295 0x52e02c81d1098a 0x52c23c88a512f1 0x52e4b7895d0012)) (q (w 0x744262845b0086 0x272c0a5404380b2 0x744262845b0086 0x10e0078059004a) (w 0x131422286bf0b61 0x131402c81d102fa 0x9600780250086 0x26b2021c56f023d)))))) (q (q (q (q (w 0xc9c0cd815b017a 0x52e4dc82ad0a22 0x14440ea83b104d5 0x7640218a7102b7) (w 0x131422285bf0d7e 0xec449a417d801e 0x29c415684eb1476 0x3c0be84c50086)) (q (w 0x31244b7417d804a 0xa4118417d82fa 0xc3c4208cc5051a 0x6340f0808d046a) (w 0x20ec48784290262 0x2b541d683ab1c96 0xf2457084d70fde 0x353c42a885b0f0e))) (q (q (w 0x52c1fa83390faa 0x16fc35f809d03b2 0x116c20a843b088a 0xa633c8761098a) (w 0x3112046c3b11245 0x16cc2d689cb0942 0x23404ec4eb0bfa 0x10ac051408d898a)) (q (w 0x13441d826704d2 0x1d1414e40a386f6 0x8e41f384f90962 0xab40bd80a30466) (w 0x22e43f78429011a 0x353c42a885b15c2 0x116c10083390faa 0x11e445086790ec2)))) (w 0xab424b408d898a 0x234262814b9372 0x3c0be81d70052 0x46c003004a)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966249),(1,1867876),(2,1085489569947197536),(3,9445602263832204394540),(4,995364242830393397),(5,2576175532481312576006844515188742),(6,72844901795638525223673900),(7,125357211500640),(8,1085497817156264032),(9,4888588133763201554576784128049180),(10,4362575925),(11,126035128763685774618370054),(12,810740302977589293),(13,128657491853459),(14,1053962173263708265),(15,1099010263427227692),(16,7121253930212191174711),(17,12282306646),(18,564551437447699729087816106012),(19,9445602263833747226652),(20,262729726232509585990049905106523852709917),(21,125358553686081),(22,1072094459851175067233418649606),(23,1387146622408237061),(24,12953510057),(25,103916399665180),(26,130307497607292),(28,633898146565720621021011902508),(29,1049437680566042676),(32,69787005320088857081964731086384898054),(33,7120875604749049995293),(34,9002970480250450321461),(35,72845934849334901295808557),(36,15301861500),(37,1085473625686220896),(38,170436516552711),(39,9076883580983281238118),(40,968389380887797856),(41,77380144848955215286116521),(42,9224480053219892379774),(43,4612149944718035689517),(44,106115556016156),(45,9445602259984450322460),(46,4259869779082362713614173141908875696482435112),(47,132506789388390),(48,9003002016997143773212),(49,103916398542876),(52,92368641532036),(53,742796666782169733297973993489),(54,25942836127355588952794822908137608699918113996806),(55,75566756119536571266883759),(56,79724055724060),(57,1720444885033271358),(58,9445818462456532418656),(59,134704604110944),(60,64382863906313925277614108),(61,2535571102215730766344075073740806),(62,846776789799190556),(63,328066100940655197861618141569767847600157),(64,40047821170884083536116554957134798945),(65,3547421),(66,959374481158840413),(67,1085460427855151148),(68,125906229469331),(69,106112939622496),(70,37886649149404433040454992221528490025),(71,8892154899028178436198),(74,1630311),(75,12281782375),(76,968380034099437716),(77,11678236816),(78,42540164193131944086910287553728274473),(80,16107880533),(81,3457018417375943143590866343708954832044081188),(82,2576175534899828329553451492483078),(84,824258248752390246),(85,1044931881915686956),(86,1085497817156272224),(87,1966185),(88,116559507873876),(91,8449563648397121986662),(93,974901),(94,122610244370528),(96,172884213713171500531068368022003490660358),(98,309504959495711182305943158790),(99,10738622600),(100,15975452382713468084265),(101,7859182270743732600904),(102,12282306663),(104,1004420926081728608),(105,132507057758304),(106,1076488965479981159),(107,7859128217652465647660),(108,11363649259700249534493),(109,7859182270744403943526),(110,207993875130472236912331505668),(111,10000424988),(112,131956764803253),(114,604171263131810597752248008732),(115,15369789542),(116,105564391079989),(117,8117414157132004425756),(118,584362711161498060632718368812),(119,477900170161988695944316952605),(120,959366237707370536),(123,3568541202671462588240683363482929800132534278),(124,4462595634781988624783224567332892),(125,117110136283164),(126,77380144722825286043811942),(127,8892326045159867252832),(128,9445759903565272055836),(129,53198639584143957704482860),(130,8322359397),(131,1098977826223448212),(135,1053963823135236192),(137,9076667379610173989008),(138,74357940935341591244497043),(139,117110270656659),(140,963870386419851410),(142,14361993288),(143,58334212954113564349898781),(145,57429880105955486069669984),(147,92369044275332),(148,633892401400624418990288535605),(150,42540285934625242860782821015772569629),(151,15772442726),(154,8892199937773231431782),(155,6247190151800804306102736316841988),(157,6899884003474337529884),(158,92366896406568),(159,9445818464106941358256),(160,1130520616606089312),(161,117110539018387),(162,564565040335290851457223499872),(163,132507191197798),(164,100062605000745),(165,633882730731941768502886957097),(166,981886983952621597),(167,981886983751221277),(169,864795044786577437),(170,65138459632621177910949352234379780129),(171,125906363687014),(172,40545774475340421096792583609472819260),(173,5192893603366465042998298091176032),(174,116556755902524),(175,14228652116),(177,8523669545),(179,9076870068534930620518),(180,968391031161602144),(181,106115557138476),(182,116555279802452),(183,14227873857),(184,55314924013425935224979484),(185,116556756385857),(186,121508719665180),(187,70123933248770228957388837),(188,6936696432327499284508),(190,564564737181246511745637736492),(192,1053963823134769248),(193,8117414157133011845148),(195,8892375604550803562701),(196,107598382910851810973098067),(197,77682560577622833787977875),(199,945881095376874730880709836831),(200,1085473625619210336),(201,12913288357382577635351),(202,9445602263283522076716),(203,824256600089108606),(204,1867879),(206,1031427680908894356),(207,8892402629443277078630),(208,584378427566128466333705273388),(209,9445818455306955636832),(210,8892402606354941853792),(215,75566866754952920810537062),(218,56221765789928570491510829),(219,124524045456307010006327346),(220,29016581061176261829853190),(221,1736828),(222,97318054699145),(223,9445732885814523461660),(224,103915995889692),(225,896309245452107913),(226,106113677910112),(227,10805714972),(228,12953329692),(229,100067638763639),(230,633897541549340921010334974048),(231,4888652521154014661897437489971296),(232,106113677393948),(235,12953329760),(236,106113677795424),(237,100067437764773),(238,42540184403733771536248167541128929309),(239,125906363785349),(242,604187585622898497333123940454),(244,42540184510209611347025628859636908128),(245,75566940622992357526364262),(246,9224480056517621768355),(249,9076843043636752203878),(250,13134568226422339739683),(251,9076870068534930358374),(253,74357940935341590908985527),(255,959367338091946028),(257,72846451628422327945707573),(260,14228693133),(261,1031415035316920444),(264,968366289600110736),(265,8412683688642382045280),(267,99517145063468),(268,77380476935376840541847648),(269,125905424130092),(273,842273747578830974),(274,125906229436460),(275,125905155432492),(277,6641584561993418833965),(278,8412471993069535789101),(279,1026919682362613907),(283,125909316288644),(285,66497856896837420582068252),(286,1071984267951915110),(287,121510733455388),(288,1769972933713297474),(289,103915996905512),(290,92919941062758),(291,99517144072220),(292,96218610196582),(293,100616656707686),(294,96218475946086),(295,100616522457190),(296,100617059360870),(297,1753212),(298,783718705347706983),(300,70124412945220525681082471),(302,7707919836973036005900339565609013),(303,1031441424804290708),(304,1112521614480973868),(306,7121262966548638703688),(309,5192893610318969237024618317070432),(311,95668854309001),(312,121510329843740),(313,100617394921524),(314,12282306657),(315,117654791307305),(319,990909028157898884),(320,604184865318429912088492261508),(322,1387144423049437220),(324,1130529415317070011),(325,22473308692947607072298776121261028584917767602248),(327,9445818459157528125484),(328,824258248886706241),(330,117111142481948),(331,609136625364836935446310461542),(332,37782769240638636752740393),(333,9076897086833690108051),(335,9445818439364976558225),(336,959372835784400924),(337,1053944579064422445),(338,4888526236156368524865358005370924),(339,609136625364710828609026965549),(340,563007134804385837),(341,57430728741762265953640598),(342,1085498910291976233),(343,6912811061),(344,106114751733918),(345,959366236768223379),(346,14093884482798926438459),(347,968369588738883680),(349,38388006895662307666591773),(350,968391029819654291),(351,8412674663849263259693),(354,14093884498194169970750),(355,140750441898028),(357,596758434119069105568045523040),(358,8707655929794820931628),(359,8892375587506024210534),(360,8892402627797499379808),(364,8892362067359816523879),(366,125906699329620),(367,4686036000205548462125),(368,945881095376874730880709836847),(369,1080995317913337959),(371,1098998719897043040),(372,98967388340276),(374,8412674667697016668188),(375,8892199942721973305440),(382,38388006945207401595723824),(384,77380476813767555505176672),(385,125908377288837),(389,11275149413),(390,8117526762519073554476),(392,1071984266005733478),(393,106114751782956),(394,7859182270745813352492),(395,1026937825176920224),(396,77380476935389485127393406),(398,106114751733804),(399,8892375604549931008044),(400,132503030800428),(401,106114751537196),(402,968382782207148128),(404,16175145129),(406,309517654545023247114308067364),(409,77380144857966264442257505),(414,4612172460517820334109),(415,1126002722118926364),(418,11437512780695071793171),(425,869295343061139558),(427,842272098378350644),(430,6267839036691043417734326883115061),(433,100067035111527),(434,6778445865),(439,103366241058964),(443,15301271593),(444,8449401512213265809510),(446,9445723878068264894560),(447,1098998719897042972),(448,125906699329699),(449,134153036538003),(450,16577388646),(454,68916889244796380622520348),(455,15237978995910485958711),(456,869299743993700489),(457,1015895),(459,7748477227934312613130258239766624),(460,74357719601438150637248614),(464,729665063049199700),(465,100617260531809),(466,117659019059240),(471,11437553318590417379366),(472,122609975935072),(473,75566866754954021261688934),(474,11363757329598632009769),(475,314474552637033247722902560818),(476,7748489605218716289179136627228774),(477,309521886412761358951392968754),(478,106114550341728),(479,10805313564),(480,4990069521536892952744601928581222),(481,77380107883400674514468960),(482,7121267467951457419360),(485,267426484283500700389649825833),(489,16845856894),(492,8892199942720429629566),(493,141303418437728),(494,16577388670),(495,16577650814),(496,16846250110),(497,75566940609472214338617446),(498,16846119038),(499,16576921702),(500,141304090058878),(510,106115557187612),(512,141303418986622),(513,132507057872940),(514,851282596234371101),(515,106115557138460),(516,5192903522000566018316264899854432),(521,128108473950310),(524,8523423785),(525,4686036001307274682413),(527,1393934065102628254362415282727498128373710854),(530,98960409075741),(531,132507192090750),(532,11437512782895236112425),(535,132506788896870),(537,132507191599230),(539,8634071634170348208200),(540,5192915902912189920106092702777440),(544,106115691372670),(546,106115691176062),(547,16107700277),(548,9445858987704877244542),(549,131403384602726),(550,105015911243902),(553,105015642677374),(554,7084410014099555205247),(555,125908377051300),(556,7047494005754975993983),(558,517249968874817763061610332816706338160646),(560,74357830061201471201935462),(567,72846599242929307320107172),(575,72846340839872045528367206),(576,1603406818917769252),(577,869297544701460524),(580,108312768168068),(581,109412279795844),(582,41543364945227193804792254998085148716),(583,9445858996500970266750),(585,122610245099646),(586,1044943977483362406),(591,9002979499000416452754),(592,131407411134566),(594,116561924366468),(596,14362771508),(598,32644797613785567904186404),(599,13540342547899881267230),(600,1753287),(601,16577650790),(602,118209782390932),(603,1966292),(604,9076897086833690034331),(607,9076897086833958805682),(609,71031328720402175523913756),(610,141300197212256),(612,1153054008711545015),(613,112710814679172),(614,120960574709908),(616,1711437685778513980),(617,8707894634869057962028),(618,120407396073604),(619,3383611),(620,14228652096),(621,75566940623005555088785586),(622,517282369375181913734801562681486497546246),(624,122606217838688),(628,132507057823788),(629,1153052361390276734),(630,633899053481513820926045339853),(631,70730204146705235390537773),(633,8892375578158698659884),(635,954832948380049437),(636,9445859000902036734078),(637,117112149655684),(639,114912656490593),(640,1085473625215860780),(641,9445859000902036996222),(642,141303418986592),(644,12913288357382577635358),(646,77380144655274040344969244),(648,132505178087520),(649,75566940623002805772705955),(650,117110606307475),(651,7919673385),(654,237713202851810149244262924306),(658,1080995317913337983),(662,9003074083387744747622),(664,12214509622),(667,609133904986599416346117660769),(669,1015893),(670,864791196093284397),(674,120960574849172),(678,103366241058949),(680,1878131345130995772),(681,1130532163961700479),(685,1098999269787607068),(686,141300130111585),(687,141303351337057),(688,132507192090726),(693,14020097521898660306997),(697,121510330736668),(699,121510732496924),(700,121509792972828),(701,1031440875518337108),(707,995415378107310109),(709,1098995421160407068),(715,9445818454209524400224),(716,8892222449174096887910),(717,70126147164364327273922692),(720,1153027620096835612),(725,8449568160244026482836),(726,121510733455456),(727,9224403476630446973030),(728,9445602259984987193372),(729,121510330736736),(730,141302211256416),(732,4888650044669473167813821923639392),(734,9261337509270549151846),(735,106115691053182),(736,959369537115201580),(737,1966165),(740,1026937826183651497),(742,1648378493627318318),(744,122610245099616),(746,122610244640864),(747,140751716909108),(748,122609976205408),(749,122610379268192),(750,4848075321335953630440586065813607),(760,58493130969887786238063657035741003806),(764,1153042464845856864),(766,1153043565162791008),(767,9445732885816805687392),(771,1085493417432391724),(772,1085473625820348512),(775,13134563722822712401961),(777,140751716917332),(778,4612140932570844381229),(783,132507191599206),(788,106114214690961),(793,70730314867715268433149992),(800,8377167544905018515577380977172533),(805,6863004039872313966650),(807,132503030710316),(808,1720444882952609847),(809,1022612829947937540303772672055),(811,9003074083387744739430),(812,1720444884026351671),(814,9039949540095163703398),(815,6912647209),(816,11275149415),(818,1103514411602354278),(820,1071984266945257574),(831,869295345343004774),(834,72846414689909184872054868),(835,9003096605238198829158),(849,8892362071208106967084),(853,1085493416425209900),(854,92366023991336),(857,3449189),(862,869297544701935660),(863,106114751643692),(866,7121298999746523037740),(870,6494042136800291520614),(874,117110606307506),(880,9076883580981200863334),(881,9076829517442761146470),(884,1085496715362746412),(886,74357387307811907510091878),(887,8523653161),(896,8449424035157996879912),(899,75566940623001156840759443),(904,9003042540048410787884),(907,1153042464845971552),(914,1071984267951390759),(916,11275083816),(919,37782916828106973583417380),(940,116556756058153),(946,1053962173263822902),(948,140751716122676),(949,633898146455026638637543243872),(951,869298640253304876),(954,77380144857962411922866220),(957,8892285521561193054304),(968,16107880545),(975,1067481769849749549),(981,9002875902464957423680),(982,72846562344937561884270688),(983,1085473625820495968),(985,141303285129407),(986,9003096601385881092140),(988,128108473401384),(994,106112805306464),(999,9003038049646010867916),(1005,77380144857966260213563436),(1006,108314177724548),(1012,1837526928123854914),(1013,12214665288),(1014,8560113507351143981158),(1015,3481897),(1016,8560149534498828394632),(1017,9076883577681122500710),(1022,435579043897361967101744708191226041860102),(1023,15532708014095745040434),(1025,5192893617573409557895535380979809),(1027,14811038588914364519153670),(1028,1396185707433091110),(1030,1031427131152957484),(1031,106390084249006641032732701),(1032,100616253915238),(1034,3350811),(1036,105557210341421),(1039,9003074085041038721126),(1040,1157541665419558996),(1041,4888625281334588388808167752278112),(1045,1015905),(1047,15301861417),(1048,8892199934474696556646),(1051,1387177408666705940),(1055,7859114700806403817619),(1057,12080308276),(1061,3547437),(1063,102266795630643),(1064,8892272001965815717984),(1068,7822243743851126374484),(1077,855784546461098086),(1078,9003069581441411350572),(1079,869295339168284712),(1081,8634071639123921993782),(1086,3547457),(1090,4685765761137155350569),(1094,75566866754951270469378150),(1095,1022416632558010470),(1096,11275001896),(1098,9076870068531105128550),(1099,89070240825468),(1105,89070240825416),(1106,132504104607788),(1107,824258248349737096),(1108,3514721),(1109,756693807639068712),(1111,92369715380368),(1112,1607853793696514108),(1120,15237560108916392214578),(1122,604187585659791991528058142822),(1126,9076883580983482826854),(1127,954852191243370580),(1128,810737003167514676),(1129,864780198695960640),(1130,819744202422255670),(1133,12885696576),(1138,72846340952480183121256612),(1144,1026937827123175584),(1148,73752592523240602864861316),(1149,1908863),(1154,633898146602668158414629355664),(1156,117110136373398),(1157,35187996295175),(1158,11585127268431583174698),(1163,100616589541535),(1167,8707894651364685422636),(1169,1966294),(1170,106115154362527),(1171,125356406022196),(1173,563000534916046884),(1177,14228553780),(1180,128657491853511),(1181,9003096604688443056292),(1182,125905155678252),(1184,8449446548206787207213),(1187,1098999269787607202),(1189,1085496718383169638),(1190,8449428533810962776118),(1195,16107700404),(1196,860279898878763156),(1205,9445818455306016006240),(1206,1053962173263708200),(1211,819752450236145826),(1212,1966120),(1215,9003096601385545547820),(1216,102266661511229),(1217,9003038045794162868356),(1219,118210252169394),(1220,1153054008711536821),(1224,1044943972651024423),(1226,77380144830940816575168608),(1238,1053962173263806516),(1243,132504104607902),(1253,6912663593),(1283,106115691372688),(1288,6778593333),(1299,129203489095812),(1302,117110136520873),(1306,135254830145683),(1308,38388006913682203868504096),(1318,1098978926540390548),(1322,75566940622974765004636292),(1327,1098995419684724917),(1329,128657491853436),(1331,7919689801),(1335,132503030800542),(1360,968369588738982036),(1361,14362091606),(1362,1753185),(1367,12953436321),(1368,959382731254734996),(1371,1603340847884836900),(1377,7919689829),(1380,3449141),(1385,1387141674270367764),(1389,7919689769),(1392,3383607),(1396,852071),(1397,4612122903329330618397),(1398,1040488),(1400,8560320698775009304709),(1401,102261628657722),(1404,11363649245956488470569),(1408,108312969625746),(1409,11363442076524667445268),(1419,134155184283795),(1424,3547445),(1432,14020097521897922011165),(1435,3383679),(1440,11843341154166113714198),(1442,117110539198633),(1443,135803981758645),(1447,14020097521898190503981),(1451,128099816112168),(1454,852023),(1456,843877),(1457,1711436584052031539),(1461,16107995254),(1473,1711437685778645052),(1486,9003096604688644874436),(1489,3137845),(1495,6913040437),(1496,138003005153428),(1497,9076784490794282647605),(1499,1108007019066613958),(1500,11806479210458210877469),(1509,93697912953311692188999730),(1513,119859250946199),(1529,138003474981060),(1535,11363757329598632009764),(1537,309517654655852345188011106340),(1539,132504104607905),(1542,1711436585125814331),(1554,73752334255314422256009362),(1557,14093884498194169839678),(1563,38388006873147058308923428),(1565,9445818439365110866080),(1569,12885598272),(1570,131957100593356),(1572,11274985512),(1577,309517654655852345188011122724),(1584,2251600032976984778332598683672619),(1589,1098999269653364869),(1591,15302434957),(1600,73753035317191154599231620),(1603,7859159751647090278440),(1615,13134644787066249257001),(1627,1098981675453816980),(1635,8322359337),(1653,1107989974220185766),(1658,124808865546388),(1669,843849),(1670,11806353092076122857503),(1672,1026937274548166740),(1683,959370087005331604),(1688,117111143178404),(1690,7822234731705210650708),(1695,1711436584387829820),(1698,4612235513111291207721),(1700,843817),(1703,837725059920863261),(1717,118211795796151),(1719,5071211541165355067697820354396340),(1722,14020097521897922068509),(1738,14020097521898190544941),(1741,1044961019443880069),(1743,819750800968704165),(1747,6778429481),(1754,16107618408),(1770,11364032118995359801380),(1771,135254360244371),(1772,9113736533434378256516),(1785,852021),(1786,9003096604688644874404),(1787,14228570166),(1790,12214607926),(1793,118209782374532),(1795,1098981675722252436),(1796,959370087273767060),(1797,16106987561),(1802,12080390196),(1805,1966177),(1806,1053968221517553861),(1808,118209782366356),(1819,9003038045797384233108),(1820,16107995241),(1825,1031423831544315944),(1828,11806479192865823367209),(1837,125908847075461),(1845,1736801),(1847,4686035998006323896349),(1854,1098999269787607188),(1865,14295408668),(1868,1860056473011773490),(1871,6715430087282637553718),(1872,815240602996211784),(1875,12147925020),(1876,103366241058844),(1877,4612235504314862706717),(1879,16107094057),(1887,73752887671172171906056329),(1889,117108726964357),(1896,9113790576080688160972),(1909,896319142197739652),(1913,118210252169397),(1923,100064081780790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2480637 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22940e284e10139 0xc014808d0d7e 0x5f4012800f098a 0x11140ad85be804b) (w 0x165a014c1d7098a 0x3b4427c408d8b66 0xe420184270812 0x138405e896d07c2)) (q (w 0xe600784c5011a 0x13ac2fe84270c65 0x2294014808d0072 0x5f401281d712f2) (w 0x1a012c00f098a 0x1e0b584c503ae 0x2a6a012c00f004a 0xe622286bf0052))) (q (q (w 0xf9c1f084a109f1 0x5ee1d8825282b7 0x5f60bd81810bf9 0x5f40ad82390145) (w 0x216c57087ef0852 0xf3c3b78af910aa 0x19e43b084c508b6 0x56c53140a38402)) (q (w 0x17f42d985ad1396 0x28c23c86bf09c2 0x26ec01c853b14e6 0x944bd81d7000e) (w 0x9600784c50006 0x26e4014c9b70051 0xaa422284c500b6 0xe60018679001e)))) (q (q (q (w 0x17e453880bd0d09 0x164c1e585350bfa 0xce414c83f302b6 0x28e33c86b100ae) (w 0xc00784c50bae 0x2c841da814a82fb 0xa542488635116e 0x1ac4262805b02fa)) (q (w 0x74400181fd0cf2 0xe60128039001e 0x1314021c0430ed1 0xa20a5c6790552) (w 0xafc0a24029888a 0xdec0a580291372 0x19e400785bf0552 0x51601c80250006))) (q (q (w 0xc26280a30085 0xf8a021c00f03ae 0x17f41d8892317e6 0xf9c1e585930922) (w 0x131402b83390532 0x75c1fb86790d62 0x13841d881188147 0x26e404e82bf1212)) (q (w 0x3c0eb837b098a 0x27415681a4813b 0xc00780430146 0xe60128039028a) (w 0x25a4021c3b10749 0x25e40a3802909d6 0x15e262895d00ae 0x11f422289b712f1))))) (q (q (q (q (w 0x75c02b824308ee 0x3c26280030072 0xa454d4025804a 0xab40bd84ea8073) (w 0x25ec26280391536 0x275a012c025001e 0x11ea01cc4410052 0x75c26284e10d7e)) (q (w 0x27645287ae80af 0x116c02b812914e2 0x271a051c1d7098a 0x21ca08cc9cf0ad2) (w 0x19fa094c9d7084e 0xc8c18988a505c6 0x11241e2874907c2 0x15c27585fd0252))) (q (q (w 0x15e0eb84c50146 0xe402b809d1371 0x1e012800f000e 0x249412a83510739) (w 0xc4c1a98057821a 0x110423d83230d7e 0x1c4ec81d707ba 0x1e012800f098a)) (q (w 0xe60128039001d 0x29c202dc05b133d 0xec408086090142 0x314c2c985fd09c2) (w 0x75c35884c507e6 0xc0fe8679001e 0x26a425689b0813b 0x6941198211028e)))) (q (q (q (w 0x26e4177860907b2 0x27402d8477080e 0x75c3588025098a 0xc00381fd001e) (w 0x1c24002405b8072 0x1ebc30481a509c2 0x3d43e2400593ae 0x26c30480b3096e)) (q (w 0x33ac1ce82eb021a 0xf74077847b068e 0x131401c805b000a 0x3c0eb8007004a) (w 0x138438485fe800b 0x25e401cc609034a 0x2574080896f0012 0x11dc23d824301de))) (q (q (w 0x75c002895f0882 0x9400784c508b6 0x11c01c4005800e 0x75c220847b1536) (w 0x94003800513b2 0x1600784c50006 0x764000851104d5 0x1422282b10762)) (q (w 0x1e00785bf098a 0x6fa012c0010009 0x268201cc2b702ea 0x25ac01240479a9e) (w 0x3c2df81d9098a 0xc740ca4007800e 0x419587ae804b 0x160038005001e)))))) (q (q (q (q (q (w 0x12003c3df0431 0x16e0af800f8ada 0x4ea04ec56d02bd 0x37cc4d140a1838e) (w 0xc6d38e148147 0x5643be40b3800a 0x40633c86b107da 0x4a60e080f50619)) (q (w 0xc33c85710fd5 0x3d41d1413b800a 0x4ec1a3805b000a 0x2ec09e40b38166) (w 0x4ee059800312ba 0x25841a484c301c9 0x15cc11f896d018a 0x1d5c47b89650252))) (q (q (w 0x3d41218d2712be 0xc35680f081cb 0x16e02d80b30276 0x12050c0a101f1) (w 0x133405040b391b6 0x203a078c0631d26 0x8c4e340f98b8a 0x552094c75f0ec2)) (q (w 0x4c1ab413b88be 0x3a4c4d080630142 0x167c1f787a08027 0x15c4094877c8143) (w 0x16640e1827c8253 0x225405f83450466 0x37205fc3e7028e 0x81c0fc80bf141e)))) (q (q (q (w 0x134569828503e2 0x23744748ae11642 0xdec00a80bb0a56 0xcb42488084817f) (w 0x164c07889e0810b 0x2fc60687a101bb 0x37f2078c0150642 0x3c40a2c5670046)) (q (w 0x227c09d85f081e3 0x37409dc2410ffa 0x34342b38a0f00f6 0x2b844548879009a) (w 0x34fc42a885d1592 0xdec19c80bf050a 0x1aa400a80bb0a56 0x1a9c38e85070d5e))) (q (q (w 0x514190814701e2 0x19b433580f10c56 0x1ba44d6407b8cee 0x4c4d08573047e) (w 0x23fc17489a5018a 0x412d824700f6 0x29c07c40138cda 0x2ee420a841f00aa)) (q (w 0x2b8443e88a9009a 0x237447488e7141e 0xf9c12d833d0142 0xf4c1bd8001028e) (w 0x4ea03dcaeb1a9e 0x1346868d3f141e 0x22a443c88e30ace 0x215442e8ac915c2))))) (q (q (q (q (w 0x18ac38e82850a0e 0x1ec35386a90d5e 0x19dc335837b0672 0x167c000866d028e) (w 0x1ee0a280bb07de 0x33c02a8bb10b79 0x27c40781650b8a 0x6cc2cf83e7014e)) (q (w 0x1704483405587de 0x15440340a791fe 0x343402ac41505b6 0x21f404188a91772) (w 0xcf405088e911ce 0x30c09c40a187de 0x117404f816502c2 0x20c5dc8d0d08d2))) (q (q (w 0x2bac0d9859f10fa 0x2d0204fc3ef1a7e 0x14240c98d0d0842 0x227c04f88ad101e) (w 0x2d8c3f48241102a 0x1d842b383ef1a7e 0x154234409f8b3e 0x20c4548bb91a1a)) (q (w 0x27c47488e710fa 0x1abc38e8507141e 0x29c05086a70d52 0x51c190825b15d6) (w 0x1561f781b30002 0x15417481ff138d 0x4190801300f6 0x4a433b866d0cd6)))) (q (q (q (w 0x16c002800302de 0x20ac00240138166 0x14f2009c01300ab 0x21430a407b84e6) (w 0x51435882050672 0x2140828b5c810b 0x276204fc16f00f6 0x1ec042809f04ea)) (q (w 0x16c002800302de 0x1fc412c40858026 0x291c5a281b4813f 0x214007815f0ae2) (w 0xc002805b0026 0x65c229826e801f 0xf9c1a3846110d6 0x21402d8b61001e))) (q (q (w 0x3e02d80010006 0x236a009c34b0911 0x26a007c005001e 0xf7455783d900ae) (w 0xa7c2df40578882 0x22c464f405b888a 0x21635883f70b3e 0x11da050c31b08f5)) (q (w 0x16e02d8475180e 0x13fa053c4071d51 0xcac07e813f0c52 0x14200842f028e) (w 0x2732059c199001e 0x2ca05fc96f0062 0x15c44b48a3b1d26 0x2ce4bc80050ada))))))) (q (q (q (q (q (q (w 0xc62061c7490cfd 0xaa441540dd87a6 0x1405980f18cf2 0xce46fe40f98006) (w 0x159c30a892b10de 0xc41582050b3e 0x3c407c800f000a 0x1470a8003000a)) (q (w 0xac43668aae81e3 0x38dc75f80990256 0xdb43838a2681f3 0x11f414184b1043a) (w 0x2e405a88cd025e 0x1c843cf847f0b7a 0x10bc195871b027e 0xf9c2008135028e))) (q (q (w 0x25e4078800f0332 0x16e200805a8173 0x110477940fd8486 0x2e407e8978820b) (w 0x28f205cc0f1001e 0x2d742b889c7020a 0x3c405c86790ace 0x2e60018005001e)) (q (w 0x60c0bc858517a5 0x8b401b803d0242 0xdcc703836f0696 0xf620381c91d4e) (w 0x3c602c831d0b41 0x11fa013c059004d 0x10bc09f81770122 0x100418e892b028e)))) (q (q (q (w 0x100416380471586 0x25e439480bb0b3e 0x1400780b91c2a 0x15605980550006) (w 0x2ce07180f311a1 0x1d245578433091d 0x26c4220898708f6 0x22945ae8567133e)) (q (w 0x369c4dc86790802 0x3c002800300aa 0x321c4b740058172 0x1560b58247014e) (w 0x16c25b8757003d 0x3c05c800502d6 0x3e2b98c44800b 0x132409684350809))) (q (q (w 0x1200fc505070a 0x2bb400240a78092 0x3f65d780028173 0x41600186ef0009) (w 0x37f409b802311ed 0xb7c2b6802f0ace 0x12044748b2117fe 0x238c35882050d66)) (q (w 0x1400183f3169e 0xfcc6a24121814e 0x14e414a815e8253 0x81416f83670922) (w 0x145a788e91642 0x4da095c00307e6 0xb7c1b3802f0a72 0x1acc24088e91642))))) (q (q (q (q (w 0xfcc0028b4f11c6 0x242c00186b1040a 0x2c845ff812b08b6 0x8141f98b4f11d2) (w 0xc00287810252 0x29c3c081290242 0x2bb2017c0050006 0xbc090c005124e)) (q (w 0x143ad8b6a805f 0x159c01189688257 0x15c4094812d9bfa 0x23a45908bff0f02) (w 0xc10280051662 0x4be70a802f014e 0x33c2a285b3086d 0xd9c33b849102be))) (q (q (w 0x81439782df01b2 0x2d3c4748b210d62 0xc20d820307e2 0x214439040d9800a) (w 0x10bc20283970f5e 0x7c4af804b0656 0x2c845ff80d90a0a 0x23744748979166e)) (q (w 0x1e0420d8b4f0252 0x8140978005014e 0xbe01783f10006 0x1414025832b03b9) (w 0xbe017812081b3 0x6d44f082b50045 0x237459b803313f2 0xc1e78b4f0ae2)))) (q (q (q (w 0x145c1214129800a 0x143ad80030252 0x192c3298e9e8253 0x2d1c1b788dd111e) (w 0x1eac6ca8e090a2a 0x1d5c0028003085e 0x17b4039412f9a4e 0x257c59b8a390846)) (q (w 0x236c6ca810111ba 0x140018d27025e 0x4a40cc80fb0eae 0x15b4053802f02be) (w 0x29a4085812480e7 0xdbc69a81c90ace 0x309207dc4071d4e 0x3ec3ab8ab10a2a))) (q (q (w 0x3a9c203836f041a 0x1f42b3885881f7 0x344401e873b16ba 0x3ec753840708b6) (w 0x406017856d00e6 0x3ec08087570079 0xf601780730ada 0x19642e382e118c1)) (q (w 0x1ce3288341121a 0x25bc1218a5f12bd 0x4bc5a2815281f7 0x40600180f516c2) (w 0xc737836512c5 0x145c07d4129800a 0x57c3ab81010252 0x3ee00180050eb6)))))) (q (q (q (q (q (w 0x18b40f884911a61 0x1ac4306866d156e 0x146ba88e30d66 0x28f2080c00307ee) (w 0x159c558875701f2 0x15c451d810101ea 0x3d41b7410181f6 0x21455b824303e2)) (q (w 0xd944b440858d62 0x44406541298006 0x4a42b38a3d138e 0x1acc2b88a3b010a) (w 0xfdc0028d7511c6 0x29c08080fb0006 0x4ac017803d0ada 0x3d45588ebe807b))) (q (q (w 0x14ac0158c42810b 0x54c2c540cb800a 0x28b4558812f0692 0x32c0af875701ea) (w 0x664053803d005e 0x32c1858aec8197 0x1ffa065c003000a 0x1734306866d0312)) (q (w 0xb841438133095e 0xd0448683ad031e 0xf42b789e1138e 0x1acc26b87810d62) (w 0x2cdc61582c511c6 0x29c1fb8b4f11ba 0x3ee002875b0006 0x105407d83170ed1)))) (q (q (q (w 0xd6c0eb80310f5e 0x141419585b10322 0x3ee065803d005e 0x63c17081b900d9) (w 0x18d460184990a72 0x19e4035860f03ea 0x283c4f0896903fa 0xf42d2856f122a)) (q (w 0x2cdc26b875b0d62 0x23a4425808311ba 0xfdc5a788e30d66 0x1ae00180a7000a) (w 0x1b8401b81e309f5 0x1d1c0cc837509b6 0xb9c258874f0e82 0x84c478808d0f8a))) (q (q (w 0x1ac3b4875701ea 0xd6c0eb89890a1a 0x32c282845b005e 0x33aa017c0fb007a) (w 0xbc0954037849e 0xf617a80d4805f 0x1ae5db85370aa9 0x1f6a036c6770171)) (q (w 0x4cc28e40838ac2 0x63c1d687a90262 0x32e26b8b371182 0x1cdc39a806f08b1) (w 0x164c2fe87cf034e 0x100c06588dd09a2 0x210c4d88823135a 0x2343c0852b0c1a))))) (q (q (q (q (w 0x105402583cf0396 0x1419081d708f6 0x11c018899f0682 0xbc0788501058e) (w 0x20a037c0030a0a 0x26c441189ad0806 0x2344d4806f0ad2 0xbc280850503ae)) (q (w 0x271a041c0fd00df 0x1c92046c0031422 0xe3c40483970962 0x2340db8ae1166e) (w 0x1bc4278083085e 0x12c1e783210062 0x3c428082c7008e 0x140018505005e))) (q (q (w 0x260a023c979014e 0x12543f6839f0236 0x23c12580870cba 0x12c4066842f070a) (w 0x153c01789790642 0x1b44fc406f8046 0xbb2023c003008e 0x1b61e783ef077e)) (q (w 0x20e0028f070005 0x108c19c8641036d 0xc0cc81210106 0x21e002806d0f02) (w 0x2cdc1d789910589 0x108c19c81b715c2 0x66421781210106 0x1d6c00180870962)))) (q (q (q (w 0x10ba036c06d000a 0x9e406982cd06c6 0x2ac42a38c6f09e6 0x3d410b85c9010a) (w 0x29c023806d0eae 0x1bc01789790642 0x1d6c09e8002808f 0x22a023c005008e)) (q (w 0x11a036c0e30212 0x3d418a4047820a 0xe0c06b836e80df 0x20e3ab816b01ea) (w 0x14023802b09b1 0x38e400689268057 0x29c05c81d7005e 0x140425b400d8056))) (q (q (w 0x21e4088ea0810b 0x11c01780850019 0x2084309400d8056 0x34023802b010b) (w 0x26bc0b68df28057 0x3402380030056 0x32015c56d001b 0x92455040479cd6)) (q (w 0x1ba42b08961033e 0x1ac005893912f2 0x12cc1c68593047e 0x1e400680050a3e) (w 0xbc0e480591d26 0x342b380471546 0x2a8433280f88017 0x1ae078851f0abe)))))))) (q (q (q (q (q (q (q (w 0xbc002895d1362 0x11c74981c9001a 0x25ec0358a7e80f3 0x142b380790016) (w 0xbc0158055001a 0x1f40238e930392 0xbc082805908b6 0x2c2b889148017)) (q (w 0x8bc152400b801a 0x8fc5e981511022 0x10fc038818302f2 0x2294239843d140e) (w 0x3a4c24183150abe 0x1401381c90062 0x11c0178059001a 0x283a005c1990016))) (q (q (w 0x270a02ac00d0ae2 0x154005406b86ee 0xbc12389268017 0x258c072895c80ab) (w 0xac005815f005e 0x1c402a877c80e3 0x15605380050eb6 0x108c1428ba30589)) (q (w 0x1b4c4fc89c70eb6 0x342ae802f0fb6 0x18ac4b480a7000a 0xc4bc86a70cee) (w 0x143ad80550efa 0xb40a240798016 0x23744748ae1009a 0x3400280150ad6)))) (q (q (q (w 0x154053800d11b6 0x23a203ec0790016 0x23dc00a856b005a 0x15403e896312be) (w 0x2c053800500f2 0x143ad80030a2e 0xba2016c00316c2 0x159c006405583fe)) (q (w 0xdec096800c80f3 0x23646d800c80fb 0x1c202ac37b00a9 0x57c0168055105e) (w 0x2c053802f0056 0x19dc03e4055800a 0xc02a8aed1b4e 0x2592016c02d000a))) (q (q (w 0x704693824700d6 0x57c749802d005e 0x512015c02b0016 0x369c1db89650672) (w 0x12401589a5002a 0xb4242848713ea 0x3400280030016 0xae2b880208017)) (q (w 0x15c401780831351 0x291a016c08d001a 0x15c41ad80050042 0x15c41324055801a) (w 0x3402a8dfc80d7 0x127a016c08d005a 0xc408881171022 0xbc0378e1480ab))))) (q (q (q (q (w 0xc4394402f801a 0xbc001800d1b4e 0xb6023808d005a 0x1240058e6f0019) (w 0x2e0068dfd000a 0x2c011851712d1 0x1d6c001857100f2 0xe016800d000a)) (q (w 0xa241d940058c4a 0x2e00180e70ea6 0x367c258849311c9 0x7dc0b385030126) (w 0x51c200847f0b7a 0x39c02f818707ce 0x73c38d400d8006 0x141402f84e9114a))) (q (q (w 0xd24145402d8006 0x17c073875313c2 0xbe00184b30a3e 0x16e2023c2331295) (w 0x17c0c38147119a 0x12600183e701ce 0x37d2037ce0b1b69 0x59a038c00300be)) (q (w 0x51c0c385bd035e 0xf9c073875300be 0xb44dc40798006 0x924376407d9c2a) (w 0x49455082b10216 0x12cc74981c90132 0x91437140838006 0x20c3a084fb0962)))) (q (q (q (w 0x104c57887530b16 0x26e2046c00301ce 0x23e70a808d01b2 0x26a404cc67b16b9) (w 0x1f44cf808f12ba 0x16c06e840480fb 0x16e1f381470802 0xc3a987b512ad)) (q (w 0x61c04081f6811f 0x17c274814712fe 0xc1f380e70ea6 0x23c04c895c8103) (w 0x267c03e853d1352 0x224083828080fb 0x1d4c2098af1043e 0x23e00180f501ce))) (q (q (w 0x266001852b05b9 0x15c43be80c913c1 0xfe41218d7511d2 0x1d6c04c83cf080e) (w 0x26603e808f1bfa 0x18e415e894b1245 0x15245e98a271b3e 0xfe41b4810f0126)) (q (w 0xb7413f806909f6 0x1f140458229042a 0x23c04c845705ce 0x1f43a9852b01ea) (w 0x38400140698006 0x22c75782428117 0x34045c9d70ec2 0x1a603e8069011e)))))) (q (q (q (q (q (w 0x1c44044801306e9 0x39c3a9841315e2 0x266001822501ea 0x258c47b80c512c1) (w 0x203404c89d71d5e 0x1d6c03e80f50d56 0xba04cc00300d2 0x135c59b827700e6)) (q (w 0x21d43be85710d6a 0xfb41828e4905fa 0x236c2b3875b0846 0xbc3ad8eae805f) (w 0xbe6fe808f0e52 0x252c2b0897705a1 0x25c44b68e7d00e7 0x25e43dc8569030e))) (q (q (w 0x1d4c1218969033a 0x43a053c00301ce 0x8a410a827f00e6 0x23c073805f11ca) (w 0xc07a875305ce 0x1d6c75780a680e7 0x26401782e700e6 0x1a404780f50ea6)) (q (w 0x25e2017c00300fa 0xc0c245406980de 0x59c3a7834d0696 0x39c02f814700f2) (w 0x1a4037c00307ce 0x1ca017c07d005e 0x26ec54d8a470ae2 0x14840fd402f805e)))) (q (q (q (w 0x1ce001875300d3 0x1f626283e50601 0x42441f84b90035 0x23143ee88cd01c6) (w 0x13a431e84b1123e 0x39c3a9805f030e 0x1afa00dc003070a 0x1542544099922e)) (q (w 0x29e01780030ea6 0x2e64ae84191351 0xc0c09340c584e6 0x2cc258851f0222) (w 0x17c0a3866902ce 0x255c001838501ce 0xbc0538273018a 0x2ce3a98002814f))) (q (q (w 0xa062c7550005 0x13a400140c9843e 0x35630d80028197 0xa06bc63f0005) (w 0x128c00140dd8c7a 0x39631c800281c3 0xa07cc63b0005 0x85400140fb893a)) (q (w 0x406114800281fb 0xa082c2210005 0x190c0014107841e 0x43e0028b568217) (w 0xa08bcaf10005 0xe04001411b9282 0x4966ec80028243 0xa093ce1d0005))))) (q (q (q (q (w 0x320400141298606 0x4b672180028257 0xa097c94d0005 0x181c00141319cb6) (w 0x4d643680028267 0xa09bc28f0005 0x1a1c0014139918a 0x4f635180028277)) (q (w 0xa02fc05f0005 0x1aac001413f86f2 0x54632b80028297 0xa073c0e70005) (w 0x104c00141558a5a 0x5860ef800282b3 0xa0b2cb9d0005 0x794001416b9b36))) (q (q (w 0x5d640f800282db 0xa01dc0050075 0x239400140898112 0x5e62bd800282ef) (w 0xa0bdc7750005 0x13b4001417d85b2 0x2de05b800282ff 0xa0c0c5130005)) (q (w 0x24f400141838f6a 0x62648f8002830b 0xa0c6c2610005 0x894001418f89a6) (w 0x64e10d80028323 0xa0cac25f0005 0x16ac0014197844e 0x66e4ca80028333)))) (q (q (q (w 0xa0cec31f0005 0x1c04001419f8fe6 0x6a64bf8002834b 0xa0d6c93b0005) (w 0x55c001405380a6 0x13e027800282af 0xa01ac0350005 0x1406041af839e)) (q (w 0x61e0c380028183 0x2920d8c25d0005 0x12340014005800a 0x6ce2d78002814b) (w 0xa0dac59b0005 0x82c00141b7846e 0x94434f85248007 0xe1407381f302ce))) (q (q (w 0x6fe08482b28373 0x7060b0858f09aa 0x154c0a681bf144d 0x3f427d81b30382) (w 0x19fc52683f90122 0x2cc07a81610daa 0xbc05382a1068e 0x23e42c38140829b)) (q (w 0x42452a84d50996 0xe7412780f502c2 0x2cc0a6844119d6 0x29c1508347070a) (w 0x4040854141805e 0xa8a080c0b301c2 0x1c40bb861f00d2 0x3f4127866903de))))))) (q (q (q (q (q (q (w 0xd1c1c280e70166 0x2bb2034c14b00be 0x70425888cd003a 0x6cc07a808f1c42) (w 0x61c080806909f6 0xd1c1c280e700be 0x6e40728548803b 0x12c407e84fb0366)) (q (w 0x3d40b08e21149a 0x761a380b3003a 0x6cc2a583e1024d 0x148444640698166) (w 0x40607380b307ca 0xf4c1f08153001d 0x3f427d81b300d2 0x58436a8a4d0322))) (q (q (w 0x7403c810101ea 0x29c0a083470166 0xd6c035400f805e 0x2cc47d810a803b) (w 0x1a63c98180805f 0x1dac2fe851101a1 0x2a92035c50500be 0x2cc61b8593128e)) (q (w 0x29e00e802c80f3 0x2b4c2b880cf05cd 0x6c44748b210042 0xd6c07380b302ee) (w 0x3461f9805f0f02 0x79c4b0800b12e1 0x19ec244805d020e 0x3740988b170ae2)))) (q (q (q (w 0x2bb435380210ad2 0x135c59b88e31706 0x2154564859315c2 0x3440f88bff186e) (w 0x2cc19c80a707e6 0x17c05d835b01ce 0x34c1be811880bb 0x17c073813b02ee)) (q (w 0x2cc6fe850503ae 0x9c473e811881a3 0x1012080c0b31d26 0x12c3d780c70722) (w 0x31e0eb832b025e 0x404063841912bd 0x29c6fe89c701a2 0x29e007835b00ba))) (q (q (w 0x12c404d824d0479 0x2cc1bf40c78baa 0x49a080ce9301a3 0x23ec059810b026a) (w 0x2bb2080c0e70202 0x12242a14135815e 0xfd461b8593162e 0x6140cb84fb0b16)) (q (w 0x4d20a0c1f10166 0xb454d40a7814e 0x31c1d0402d9056 0xdf42fe85110dfa) (w 0x34c173876b162e 0x17c282813b02ee 0x75c07380b30a56 0x39414b40c79536))))) (q (q (q (q (w 0x9c414a855b0e82 0x39c059808d0b16 0x298c5e5894a811b 0x75c4ec80e7030e) (w 0x2a6c02f80b305ce 0xfc41af885515c2 0x276419c80bb011a 0x29fa046c0c703e2)) (q (w 0x13bc2d6856906fa 0x61c282894b148e 0x41c0f18a9b00be 0x31c04680e30742) (w 0x29c41581d7005a 0x3c1ad80e70a56 0x23673788da805b 0x5403c40a78202))) (q (q (w 0x29c0f8818511b6 0x255a03cc00f0672 0x3a4c068812700e2 0x39c059802f011a) (w 0x304500402f86b6 0x2b842ad804d15da 0x2ffc61b88550b26 0x206401781f10576)) (q (w 0x14ac19c856700f2 0x37f4007802d0166 0x5040d48956805f 0x1c619c835b0166) (w 0x33c173817712ad 0x2e0c4748b2115a6 0x39c05981750d4e 0x234a03cc35b11f6)))) (q (q (q (w 0x1435380e902a2 0x4c458b804d1706 0x2b242c98ae111c6 0x7c45ff8c3710aa) (w 0x14ac19c807100f2 0xcdc005404d8166 0x20dc1b089cf137e 0xb9c59080cf0ad2)) (q (w 0x6c4069817711d2 0x271c4ab805f0276 0x1e041ad80e70166 0xb4458b400b809a) (w 0x3840f181db11aa 0x1d940b2894b0ac2 0x39c059805f030e 0xd6c05982e712ae))) (q (q (w 0x257c0a48df280e3 0x2c03880e3025e 0x2cc0178045009a 0xc42005c00f005a) (w 0x2c5c1d0824508de 0x5d40bb80d305ce 0xbe07380b30a56 0xb9c1d7804714c5)) (q (w 0x225c42a80e315c2 0xbc0f88003050a 0x20ac663897b022e 0x37cc3358957030e) (w 0xb400589d91416 0x3c1ad80e70166 0x16e403a84b08007 0x61c0a383db0092)))))) (q (q (q (q (q (w 0xca4000400b81ce 0xbe0a58a2a805b 0x10040a3817b0019 0x11e08a8126808b) (w 0x3740c285611602 0x17c0c381a90666 0x1261c280b301ce 0x1360b684ef02ed)) (q (w 0x37433480191601 0x37402384b080e3 0x11e1c280b301ce 0x17c0d780710275) (w 0x28aa038c0b301ce 0x270c04789a500ba 0x19ec507405d945e 0x17403ac96515da))) (q (q (w 0xa140f8815480bb 0x3a641dd88550d4e 0x23c4d28339002a 0x1e0424384850166) (w 0x1744fa8075145e 0xe00189c30eb6 0x3c50d8569141d 0x4d202ec0b300aa)) (q (w 0xc05980550036 0x4ec00c813880eb 0x2cc02a8aa48033 0xc4038813480f3) (w 0x1224085407186b6 0x19ac59b83b90456 0x1a9c5c18aed11ba 0x1b40eb80db00e2)))) (q (q (q (w 0xe1405980e700f2 0x1e041ad875b0062 0xc02e807507e6 0x1444197826a80bb) (w 0x93c1cd8a9b0a0a 0x1b4761889706a2 0xd4c04881d31056 0xc02a838500ba)) (q (w 0x644526405d8166 0x3a036c0b301ea 0x32c0244071934a 0x1b42ae89570036) (w 0x1c8a024c05d0006 0x193c4a385b50bb6 0x147c02881850ab2 0x6c06581a90222))) (q (q (w 0x255c1c280b300be 0xc036805d0092 0x38842b48a1a8037 0x1c407a8347141e) (w 0x93c0274049801e 0x12fc0bb89390456 0x147c2ac81291c06 0xe140598d6b0222)) (q (w 0x17c073818702ae 0x255c1ad8aa5009f 0x1c5a028c04906b6 0x94437e86fb0022) (w 0x12c40f981670032 0x2cc073805f009e 0x1444ab8157070a 0x132008c04906b6))))) (q (q (q (q (w 0x2cc073805f030e 0x27c403989570033 0x3a4008897b110a 0x6c024835b02ae) (w 0x39c001838500ba 0x3c01780708007 0x6e77583b28023 0x114017c0af0ef9)) (q (w 0x16b42fe40458176 0x60c0404049817a 0xc02289570166 0x2a026c01106b6) (w 0x4a426a400b80be 0x2cc290829b00d2 0x134005895680a3 0x441ad8003008a))) (q (q (w 0x1c4047808a8017 0x46001807100de 0x59c258805b0105 0x39c0a3805f001a) (w 0xd6c05d802f07ce 0x3600580030022 0x3c038806f1455 0x225400d84b0801f)) (q (w 0x39c0b380b3022e 0x4402880188023 0xf9c073814700be 0x3c1ad895707a6) (w 0x35bc07c86a48023 0x28d42a4849302ee 0x7ac153835901c6 0x16f4258851f0766)))) (q (q (q (w 0x17c0c3816703ee 0xf9c05980e7028e 0x3c1ad801112ae 0x2e0058003001a) (w 0x1e42006c003001d 0xf02007c0b300aa 0x39c0a3805f030e 0x2c220800f07ce)) (q (w 0x55c04c400f8006 0x3bc07a81988023 0x11ec09382950022 0x1f426281d702b6) (w 0x55c0018441001e 0x11c245400f8016 0x59c2de8189014a 0x61c06581a90cd2))) (q (q (w 0x2cc073814700be 0x3c001895707ce 0x12c2008c00b00da 0x51c02f8167009e) (w 0x111a00cc3e701ce 0x341ad8019001e 0xe001800b0022 0x5ac252400b9266)) (q (w 0xc0ac831d031e 0x3e0018e6a801b 0x9ec10484cf0341 0x64c18e818f001a) (w 0x1532006c00302b2 0x4841c188ab025a 0x272008c0c50486 0x52c25b40198006))))))))) (q (q (q (q (q (q (q (w 0x4aa017c0030037 0x1160c2833f0e6a 0x572023c04b0001 0xff40234015802a) (w 0x69c01c4047801e 0xe6259819f08b2 0x59c22c80770961 0x4fc09581250492)) (q (w 0x3c436287b30156 0x3418e819300b2 0x7440ac800301ce 0xadc4188000809b) (w 0x20dc6ea80cf03e2 0x10b42b48a6906ba 0xc4e68a3b13ca 0x136026811b02b2))) (q (q (w 0xb3c22c81a70bf9 0xe623d80390962 0x564282804b0656 0x116c026800903a2) (w 0x3fc01c404d8002 0x564282804b0656 0x2c026800103a2 0x12da01cc00f008e)) (q (w 0x11e0018063027a 0x310c026c98102b9 0x11e001815f008e 0x14f4027c0151885) (w 0xc01c815f008e 0x51c1ed84388073 0x12dc023c3e701ce 0x5fc2de40518006)))) (q (q (q (w 0x1cd4073814707b6 0x14602884b700ab 0x142023c055008d 0xc00781590072) (w 0x15dc2bc89ac8073 0xc073804480a3 0x14c42b78020808b 0xc058853b0043)) (q (w 0x13c05c40558072 0xe4001805502be 0x12dc02f80468073 0x3c027c003008f) (w 0x9400640398072 0x3600085050196 0x963c08eab0a61 0x12c3d7816b00fd))) (q (q (w 0x12e282832b0336 0x3c0ac800d0002 0x3aac4e0400d8072 0xe43c0800d02be) (w 0x6ec001800b002a 0x94058400d8006 0xc00681bb0006 0x3c027800b0072)) (q (w 0x1da428284b6801b 0x2dc0da402582be 0xc06480e702b2 0xc0124039801a) (w 0x1414286402586b6 0x32027c003096e 0x57200dc0030036 0x6c621805587da))))) (q (q (q (q (w 0x3c0018025009e 0x4200dc039001a 0x6c042856f023e 0xc007800d0072) (w 0x257c0a48aec801b 0x13dc26c800d0072 0x6ea006c0030036 0xc023800d0006)) (q (w 0xef4035400d801e 0x39c22583988037 0x141409a4025870a 0x1d6405f4027804e) (w 0x6c04988ae8073 0x4e200dc0310222 0x1bfc33f81130e76 0x7cc0b382f9065e))) (q (q (w 0x13e02f838501ce 0xe5c165855111dd 0x12c40b3804f0f5e 0x132401c80090036) (w 0xc073805f0a0a 0x72422d838506f6 0x9c09a83f30f02 0xc005800f0376)) (q (w 0xf64061401b801a 0x12dc220838507c6 0x3400181c90036 0x22940f484c88037) (w 0x75c02f85050196 0x29c404c8102804f 0xc422d8003004e 0x7c25b402783ae)))) (q (q (q (w 0x6ec0058003004e 0x6c0068003001e 0x234406f823a8017 0x1ba402880eb008a) (w 0x1541df83cf00be 0x640ae85c3009a 0xc0af89bb1346 0x6600a80e8801f)) (q (w 0x55c0058003001e 0x13dc4d1400f801a 0xc00780191376 0x3e00681570016) (w 0x268c00cc16f008d 0x64074401b8006 0x2c0ab800f0036 0x1152005c00d0006))) (q (q (w 0x42412882ab12b2 0x3f40ae88d30152 0x29341e784070066 0x55c0b08ea7196e) (w 0x2c1a380c50006 0xfa4390400f801a 0x12c40de80b50e0e 0x122c08488a70556)) (q (w 0x17c01281670136 0xa440b884b7028e 0xd1c1c280e711b6 0x3f40ab8161001e) (w 0x3a9c65b8407149a 0xc00580c5001a 0x3e001800f008e 0x5e4467846d006d)))))) (q (q (q (q (q (w 0xd6c1c280030ed2 0x1da40bc818b02c2 0xd1c1ad83850006 0x44404384b48033) (w 0x5842b78565147a 0x13dc62140198032 0x6e001801902be 0xc00d81731415)) (q (w 0x88c0a9401b8032 0xd1c06281090706 0x19a42458166803f 0xe14073814700be) (w 0x584017801f096e 0x3c00d80030032 0x48a001c00d0016 0xa005c14f021a))) (q (q (w 0x1004050400d9a92 0xc220803100ae 0x664e58002801f 0x2a00dc00d12f1) (w 0xc4c19186bf0226 0xf7403e83c50d7a 0x75c018844101de 0x26ec015899e8017)) (q (w 0x7c00e882a803f 0x7e1578a46803b 0x1d8c012c6610ef9 0x76018801c804f) (w 0xae06a818501ad 0x9a017c0b300c1 0x3b200ec003003a 0x4cc065827b0412)))) (q (q (q (w 0x4016832b0326 0x109c2ee40338006 0xb4195847b1006 0x2aba01bc0030802) (w 0xcac01b88030866 0xde0018401005a 0xc01cc66115d1 0x386c00e8037008b)) (q (w 0x7404b877c803b 0x6b200ec0030eba 0xcc01bc5dd0166 0x64c3d680310f5e) (w 0x25e4195802d0196 0x5da023c00312ba 0x174406a804d820e 0x9c463585fd005e))) (q (q (w 0x7442eb80b30a3e 0xb4023804b0a0a 0x156a017c95d12f2 0x26c2023c0b304e2) (w 0x7b2017c01d005e 0x1224059851f0d3e 0xcc23d827b0bba 0xc438d816b1bae)) (q (w 0xb4099818d0326 0xc45280cb012a 0x25e4282875d004a 0x11ea019c00303ae) (w 0xc4534871b006e 0x25c4081802d0326 0x22940eb803314fe 0x1414017845b0196))))) (q (q (q (q (w 0xce001801d12f2 0xc132867315d9 0x298c2ec8904806f 0x3fc1be85fd006a) (w 0xc404f80670336 0x75c195847b005a 0xc401b80030a0a 0x44428888ae806b)) (q (w 0x25bc00480210bf2 0x116c01a897b008e 0x260eb89790a0a 0x25e400480d9004d) (w 0xabc51e40098006 0xbc00e80330012 0x15a413240098006 0x241c988910062))) (q (q (w 0x732004c00302c6 0x14440298721015a 0x30ec19584c50b7e 0x75c262802d0002) (w 0x8619281a28003 0x82013c04309d5 0x10cc2b489710762 0xc04a8969004e)) (q (w 0x25e40148019098a 0x37da000c0010032 0x464001809502d2 0x600e80090002) (w 0xf7c2aa8747000d 0x9c41e140078762 0x3c00584b71d26 0x2400084c503ae)))) (q (q (q (w 0x3d40ca4001803a 0xb40be81b70256 0x22406480c512f2 0x352400180010022) (w 0x33d40c440018006 0x134244400981c2 0x375c1bf8549036e 0x2cc1ef851f0252)) (q (w 0x2572005c003012a 0x1222007c00100f6 0x674015818d1bae 0x15c40878a3d12d2) (w 0x25406580b30ace 0x24008c00312f2 0x27e2004c9790196 0x2ecc2c340198002))) (q (q (w 0x15241ef800b01f6 0x37f428f8e7d000a 0x2545078915147a 0x2cc295802d0046) (w 0xc00085710ace 0x15c400c800f12d2 0xc6a4800912f2 0x1045648b028013)) (q (w 0x25a45078915028a 0x33c0088019001e 0x35242b88e9301e6 0x271a004c0030012) (w 0x42a005c003019a 0xb40db81a50026 0x25e4044817d0192 0x4605980250006))))))) (q (q (q (q (q (w 0xc3ae800901ea 0x49a004c82b001a 0x2cc0ce8193035a 0x5dc0938cf4801b) (w 0x2405982e7035a 0x4e0008957005a 0xc00c86730145 0x197c00140198002)) (q (w 0x1c6c0a18a6e803b 0x24ac1ed842715e6 0x243ae8c370efa 0x255c19c801f0006) (w 0x8e0008003005a 0x49c0118d0b0015 0x15242c980d30912 0x3c40c84fb0a8e))) (q (q (w 0x340f88107020a 0x2cc173802d0026 0x4001800912ae 0x3524001875d004a) (w 0x32c015400d8006 0x2574007803b11a2 0x6ac2d384dc8027 0x32c2ba80490f42)) (q (w 0x5dc43c88e30d4e 0x41c56483db01ae 0x24544518ad3000a 0x2cc295800b141e) (w 0x38c07981b7019e 0x255c0068e93084a 0x400c802d0012 0x7c001875d14ce)))) (q (q (q (w 0x255c00980250006 0x38c079875d0166 0x35240008003001a 0x1d7400840058006) (w 0x3524001800501ea 0x40af40058006 0x362b68009800a 0x19401f80ed04f9)) (q (w 0xf2008c0030326 0x82425282cd099e 0x1c741ed80050006 0x34008877b026e) (w 0xb40c983210266 0xe400284b70196 0x25c574400d8006 0x22006c00d0006))) (q (q (w 0x2782008c0011886 0xec40038021089a 0x218c08e800b01ee 0x1d7400b856f10ee) (w 0x2404a801507b6 0x2452003c0050006 0x283a005c0090ade 0x2c25b80070ade)) (q (w 0x206429d80050012 0x3122003c0010012 0x1c004c009003a 0x3429e801102de) (w 0xa000c0050002 0x2b6c0074007819a 0x1c00480030eba 0x4aa000c00d0002))))) (w 0x5f40014005800a 0xc0db80048007 0x31404480c9005a 0x22801b0002))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h76 h92 h100 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z879,Z4071,Z879,Z879⟩,Z1532,(R Z2483 u108 108)⟩,⟨⟨(R u7 Z304 7),Z3635,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1021 u92 92),Z4146,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u37 (R u1 Z1666 1) 37),Z2680⟩,⟨⟨Z493,Z3904,Z493,Z493⟩,Z1184,(R u101 (R u71 Z1997 71) 101),Z2890⟩,⟨⟨Z703,Z4000,Z703,Z703⟩,Z1358,(R u101 Z2307 101),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z906,Z4090,Z906,Z906⟩,Z1559,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3754,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1072 u69 69),Z1757,(R u101 Z2742 101)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z3923,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,Z1221,(R u121 Z2096 121),Z2910⟩,⟨⟨(R u71 Z746 71),Z4018,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1392 u92 92),Z2346,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3524,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,(R Z4108 u100 100),Z944,Z944⟩,Z1586,Z2590⟩,⟨⟨(R u1 Z389 1),Z3820,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1119,(R u37 Z1880 37),Z2791⟩,⟨⟨Z635,Z3964,Z635,Z635⟩,(R u57 Z1248 57),Z2161,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z790 76),Z4035,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1490,(R Z2380 u126 126),Z3260⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3572,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z977,(R Z4128 u126 126),Z977,Z977⟩,(R Z1627 u28 28),Z2642⟩,⟨⟨(R u76 Z469 76),Z3875,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u7 Z1145 7),(R u37 Z1913 37),Z2837⟩,⟨⟨Z676,Z3983,Z676,Z676⟩,(R (R Z1311 u28 28) u58 58),(R u44 Z2224 44),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u1 Z823 1),(R Z4053 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1509,Z2427,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R Z4075 u56 56),Z887,Z887⟩,Z1540,(R Z2487 u108 108)⟩,⟨⟨(R u7 Z315 7),Z3665,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1038,(R Z4151 u126 126),Z1038,Z1038⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R u76 Z522 76),Z3908,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1196,(R Z2032 u56 56),Z2895⟩,⟨⟨(R u7 Z713 7),(R Z4005 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1364 u28 28),(R u101 Z2316 101),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z4094,Z910,Z910⟩,Z1564,Z2545⟩,⟨⟨Z360,Z3762,Z360,Z360⟩,Z1077,Z1763,Z2758⟩,⟨⟨(R (R (R u76 Z597 76) u92 92) u108 108),Z3927,(R (R (R u76 Z597 76) u92 92) u108 108),(R (R (R u76 Z597 76) u92 92) u108 108)⟩,Z1225,(R u121 Z2109 121),(R u57 Z2922 57)⟩,⟨⟨Z754,(R Z4022 u100 100),Z754,Z754⟩,Z1467,Z2351,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z88,Z3531,Z88,Z88⟩,⟨Z950,(R Z4113 u100 100),Z950,Z950⟩,Z1591,Z2594⟩,⟨⟨(R u65 Z418 65),Z3825,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1123,(R u101 Z1889 101),(R Z2800 u126 126)⟩,⟨⟨Z644,Z3970,Z644,Z644⟩,(R u121 Z1268 121),(R Z2167 u108 108),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z796 76),Z4039,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1497,Z2388,Z3298⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3579,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z994 u28 28),Z4132,(R Z994 u28 28),(R Z994 u28 28)⟩,(R (R Z1632 u28 28) u64 64),Z2646⟩,⟨⟨Z476,Z3879,Z476,Z476⟩,(R u71 Z1158 71),(R u101 Z1935 101),Z2845⟩,⟨⟨Z683,(R Z3987 u100 100),Z683,Z683⟩,Z1319,(R u60 (R u44 Z2231 44) 60),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z849 65),Z4058,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1513,Z2435,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z4080 u100 100),Z895,Z895⟩,(R Z1551 u126 126),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z320 71),Z3699,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1050,(R Z4156 u126 126),Z1050,Z1050⟩,Z1712,(R u37 Z2712 37)⟩,⟨⟨(R u76 Z529 76),Z3913,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1209,Z2057,Z2899⟩,⟨⟨(R u7 Z722 7),Z4009,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1379,Z2325,(R u121 Z3149 121)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,(R Z4100 u126 126),Z915,Z915⟩,Z1569,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z365 71),Z3776,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1097,(R Z1813 u100 100),Z2771⟩,⟨⟨Z605,(R Z3931 u56 56),Z605,Z605⟩,Z1231,(R u44 Z2121 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z772,Z4026,Z772,Z772⟩,Z1474,Z2362,Z3241⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3548,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z4117,Z961,Z961⟩,Z1597,Z2615⟩,⟨⟨Z446,Z3837,Z446,Z446⟩,Z1127,(R u101 Z1895 101),(R Z2805 u126 126)⟩,⟨⟨(R Z651 u69 69),Z3974,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1276 121),(R u44 Z2174 44),(R u121 Z2945 121)⟩,⟨⟨Z800,Z4043,Z800,Z800⟩,Z1501,Z2409,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨Z287,Z3596,Z287,Z287⟩,⟨Z1000,(R Z4136 u56 56),Z1000,Z1000⟩,Z1642,Z2651⟩,⟨⟨(R u76 Z480 76),Z3883,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u71 Z1167 71),(R u101 Z1939 101),Z2855⟩,⟨⟨Z694,Z3991,Z694,Z694⟩,(R Z1336 u92 92),(R u60 (R u44 Z2240 44) 60),(R u121 Z3037 121)⟩,⟨⟨Z864,(R Z4063 u126 126),Z864,Z864⟩,Z1517,(R Z2459 u64 64),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4086,Z902,Z902⟩,Z1555,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z330 71),Z3729,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z4161,Z1060,Z1060⟩,Z1729,(R u101 Z2734 101)⟩,⟨⟨Z545,Z3919,Z545,Z545⟩,Z1215,Z2064,Z2906⟩,⟨⟨(R u71 Z739 71),(R Z4013 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1388 u92 92),Z2339,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4104 u100 100),Z926,Z926⟩,Z1582,Z2583⟩,⟨⟨(R u71 Z369 71),Z3784,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1108,(R u37 Z1873 37),(R Z2777 u56 56)⟩,⟨⟨(R Z625 u5 5),Z3938,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1239 57),(R u44 Z2132 44),(R u121 Z2933 121)⟩,⟨⟨(R Z783 u12 12),(R Z4030 u56 56),(R Z783 u12 12),(R Z783 u12 12)⟩,Z1482,Z2373,Z3254⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3566,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z4122,Z969,Z969⟩,Z1605,Z2630⟩,⟨⟨Z459,Z3866,Z459,Z459⟩,(R u7 Z1135 7),(R u101 Z1901 101),(R Z2829 u56 56)⟩,⟨⟨Z661,Z3979,Z661,Z661⟩,Z1282,(R Z2219 u108 108),Z2999⟩,⟨⟨Z804,(R Z4048 u126 126),Z804,Z804⟩,Z1505,Z2415,Z3317⟩⟩,⟨⟨⟨Z293,Z3616,Z293,Z293⟩,⟨(R Z1017 u92 92),Z4141,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1656,(R u60 Z2662 60)⟩,⟨⟨Z484,Z3900,Z484,Z484⟩,(R u71 Z1174 71),(R u37 (R u7 Z1971 7) 37),Z2886⟩,⟨⟨Z699,(R Z3995 u56 56),Z699,Z699⟩,(R Z1340 u92 92),(R u37 Z2285 37),(R u121 Z3041 121)⟩,⟨⟨Z873,(R Z4067 u100 100),Z873,Z873⟩,Z1527,Z2475,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z881,Z4072,Z881,Z881⟩,Z1534,(R Z2484 u108 108)⟩,⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1022 u92 92),Z4147,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u37 (R u1 Z1672 1) 37),Z2686⟩,⟨⟨(R Z514 u12 12),Z3905,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1187,(R u101 (R u71 Z1999 71) 101),Z2891⟩,⟨⟨Z704,Z4001,Z704,Z704⟩,Z1361,(R u101 Z2310 101),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3473,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z4091,Z907,Z907⟩,Z1560,Z2537⟩,⟨⟨(R u7 Z340 7),Z3755,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1073 u69 69),Z1758,(R u101 Z2745 101)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z3924,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,Z1222,(R u121 Z2100 121),Z2911⟩,⟨⟨(R u71 Z748 71),Z4019,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1393,Z2347,Z3211⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,(R Z4109 u100 100),Z945,Z945⟩,Z1588,Z2591⟩,⟨⟨(R u1 Z392 1),Z3822,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1120,(R u37 Z1882 37),Z2792⟩,⟨⟨Z637,Z3965,Z637,Z637⟩,(R u57 Z1250 57),(R Z2164 u108 108),(R u121 Z2938 121)⟩,⟨⟨(R u76 Z791 76),Z4036,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1494,(R Z2381 u126 126),Z3261⟩⟩,⟨⟨⟨Z179,Z3574,Z179,Z179⟩,⟨Z983,(R Z4129 u126 126),Z983,Z983⟩,(R (R Z1628 u28 28) u64 64),Z2643⟩,⟨⟨(R u76 Z470 76),Z3876,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u7 Z1146 7),(R u101 Z1932 101),Z2839⟩,⟨⟨Z677,Z3984,Z677,Z677⟩,(R (R Z1312 u28 28) u58 58),(R u44 Z2225 44),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z840 65),Z4055,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1510,Z2430,Z3322⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3425,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z891,(R Z4077 u126 126),Z891,Z891⟩,Z1543,Z2488⟩,⟨⟨(R u7 Z316 7),Z3666,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1044 u5 5),Z4152,(R Z1044 u5 5),(R Z1044 u5 5)⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37)⟩,⟨⟨(R u76 Z523 76),Z3909,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1199,Z2051,Z2896⟩,⟨⟨(R u7 Z714 7),Z4006,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1365 u28 28),(R u101 Z2317 101),(R u121 Z3142 121)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z911,(R Z4095 u56 56),Z911,Z911⟩,Z1565,Z2554⟩,⟨⟨(R u71 Z361 71),Z3763,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1080,Z1765,Z2760⟩,⟨⟨(R (R (R u76 Z598 76) u92 92) u108 108),Z3928,(R (R (R u76 Z598 76) u92 92) u108 108),(R (R (R u76 Z598 76) u92 92) u108 108)⟩,Z1226,Z2117,(R u57 Z2923 57)⟩,⟨⟨Z758,Z4023,Z758,Z758⟩,Z1469,Z2354,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3534,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4114,Z952,Z952⟩,Z1592,Z2598⟩,⟨⟨(R u65 Z424 65),Z3830,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1124,(R u101 Z1890 101),(R Z2801 u126 126)⟩,⟨⟨(R Z647 u69 69),Z3971,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1270 121),Z2168,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z797 76),Z4040,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1498,Z2394,Z3299⟩⟩,⟨⟨⟨Z261,Z3589,Z261,Z261⟩,⟨(R Z996 u28 28),Z4133,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1634,Z2647⟩,⟨⟨(R u76 Z477 76),Z3880,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u71 Z1161 71),(R u101 Z1936 101),Z2847⟩,⟨⟨Z685,Z3988,Z685,Z685⟩,Z1331,(R u44 Z2234 44),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z851 65),Z4059,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1514,(R u44 Z2436 44),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4083,Z897,Z897⟩,(R Z1552 u126 126),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z321 71),Z3710,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1051,Z4157,Z1051,Z1051⟩,Z1724,(R u37 Z2716 37)⟩,⟨⟨Z531,Z3914,Z531,Z531⟩,Z1210,(R Z2058 u100 100),Z2900⟩,⟨⟨(R u7 Z723 7),Z4010,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1381,Z2329,(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3509,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z4101,Z917,Z917⟩,Z1572,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3778,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1099,(R Z1814 u100 100),Z2772⟩,⟨⟨Z609,(R Z3932 u56 56),Z609,Z609⟩,Z1232,Z2124,(R u121 Z2930 121)⟩,⟨⟨Z774,Z4027,Z774,Z774⟩,Z1475,Z2366,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3550,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z964,Z4118,Z964,Z964⟩,Z1598,Z2616⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,Z1128,(R u101 Z1896 101),Z2806⟩,⟨⟨Z652,Z3975,Z652,Z652⟩,(R u121 Z1277 121),(R u44 Z2177 44),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z801 76),Z4044,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1502,Z2411,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨Z289,Z3613,Z289,Z289⟩,⟨Z1002,(R Z4138 u126 126),Z1002,Z1002⟩,(R Z1653 u92 92),(R u60 Z2655 60)⟩,⟨⟨(R u76 Z481 76),Z3886,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u71 Z1169 71),(R u101 Z1940 101),Z2856⟩,⟨⟨Z696,Z3992,Z696,Z696⟩,(R Z1337 u92 92),(R u44 (R Z2245 u12 12) 44),(R u121 Z3038 121)⟩,⟨⟨Z866,Z4064,Z866,Z866⟩,Z1518,Z2463,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z4087,Z903,Z903⟩,Z1556,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3745,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1064,(R (R Z4163 u56 56) u126 126),Z1064,Z1064⟩,Z1734,(R u101 Z2736 101)⟩,⟨⟨(R u76 Z574 76),Z3920,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1217,(R u57 Z2067 57),Z2907⟩,⟨⟨(R u71 Z740 71),(R Z4015 u126 126),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z1389 u92 92),Z2341,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R Z4105 u100 100),Z938,Z938⟩,Z1583,Z2586⟩,⟨⟨(R u71 Z370 71),Z3787,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1109,(R u37 Z1875 37),Z2780⟩,⟨⟨Z628,Z3960,Z628,Z628⟩,(R u57 Z1242 57),(R Z2142 u58 58),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z785 76),(R Z4032 u126 126),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1485,(R Z2376 u126 126),Z3257⟩⟩,⟨⟨⟨Z141,Z3568,Z141,Z141⟩,⟨Z970,Z4123,Z970,Z970⟩,Z1606,Z2639⟩,⟨⟨Z460,Z3868,Z460,Z460⟩,(R u7 Z1137 7),(R u101 (R Z1904 u69 69) 101),Z2833⟩,⟨⟨Z662,Z3980,Z662,Z662⟩,Z1288,(R Z2220 u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z808,Z4049,Z808,Z808⟩,Z1506,Z2418,Z3318⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3618,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1018 u92 92),Z4142,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R Z1657 u92 92),(R u60 Z2667 60)⟩,⟨⟨Z485,Z3901,Z485,Z485⟩,(R u71 Z1175 71),(R u37 (R u7 Z1973 7) 37),Z2887⟩,⟨⟨Z700,(R Z3997 u126 126),Z700,Z700⟩,Z1341,(R u37 Z2291 37),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z875,Z4068,Z875,Z875⟩,Z1528,Z2476,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4073,Z882,Z882⟩,Z1537,Z2485⟩,⟨⟨(R u7 Z306 7),Z3661,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,Z4148,Z1023,Z1023⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R Z515 u12 12),Z3906,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1193,(R u101 (R u71 Z2000 71) 101),Z2893⟩,⟨⟨(R u7 Z707 7),Z4002,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1362 u28 28),(R u101 Z2311 101),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z4092,Z908,Z908⟩,Z1562,Z2541⟩,⟨⟨(R u7 Z342 7),Z3756,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1075 u69 69),(R Z1760 u100 100),Z2748⟩,⟨⟨(R (R (R u76 Z595 76) u92 92) u108 108),Z3925,(R (R (R u76 Z595 76) u92 92) u108 108),(R (R (R u76 Z595 76) u92 92) u108 108)⟩,Z1223,(R u121 Z2102 121),(R u57 Z2919 57)⟩,⟨⟨(R u71 Z749 71),Z4020,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1447,Z2348,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z947,(R (R Z4110 u56 56) u100 100),Z947,Z947⟩,Z1589,Z2592⟩,⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1121,(R u37 Z1885 37),Z2795⟩,⟨⟨Z638,Z3967,Z638,Z638⟩,(R u57 Z1251 57),(R Z2165 u108 108),(R u121 Z2939 121)⟩,⟨⟨Z794,Z4037,Z794,Z794⟩,Z1495,Z2382,Z3262⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3575,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z991 u28 28),Z4130,(R Z991 u28 28),(R Z991 u28 28)⟩,(R (R Z1629 u28 28) u64 64),Z2644⟩,⟨⟨Z472,Z3877,Z472,Z472⟩,(R u7 Z1148 7),(R u101 Z1933 101),Z2841⟩,⟨⟨Z678,Z3985,Z678,Z678⟩,(R Z1313 u58 58),(R u60 (R u44 Z2226 44) 60),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z843 65),Z4056,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1511,Z2432,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z892,Z4078,Z892,Z892⟩,(R Z1549 u126 126),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3670,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1046 u5 5),Z4153,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2706 37)⟩,⟨⟨(R u76 Z525 76),Z3910,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1205 u56 56),Z2052,Z2897⟩,⟨⟨(R u7 Z716 7),Z4007,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1366 u28 28),(R u101 Z2320 101),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z913,(R Z4096 u56 56),Z913,Z913⟩,Z1566,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3764,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1083,Z1773,Z2762⟩,⟨⟨Z599,Z3929,Z599,Z599⟩,Z1227,(R u44 Z2118 44),(R u57 Z2925 57)⟩,⟨⟨Z761,Z4024,Z761,Z761⟩,Z1470,Z2356,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z956,Z4115,Z956,Z956⟩,Z1594,Z2601⟩,⟨⟨Z436,Z3833,Z436,Z436⟩,Z1125,(R u101 Z1891 101),(R Z2803 u126 126)⟩,⟨⟨(R Z649 u69 69),Z3972,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u121 Z1271 121),(R Z2169 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z798,Z4041,Z798,Z798⟩,Z1499,Z2404,Z3300⟩⟩,⟨⟨⟨Z264,Z3591,Z264,Z264⟩,⟨Z997,Z4134,Z997,Z997⟩,Z1636,(R u60 Z2649 60)⟩,⟨⟨(R u76 Z478 76),Z3881,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u71 Z1163 71),(R u101 Z1937 101),Z2850⟩,⟨⟨Z687,Z3989,Z687,Z687⟩,Z1332,(R u60 (R u44 Z2235 44) 60),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z853 65),Z4060,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1515,(R u44 Z2442 44),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3449,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4084,Z899,Z899⟩,Z1553,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z327 71),Z3712,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,(R Z4158 u56 56),Z1054,Z1054⟩,Z1726,(R u101 Z2729 101)⟩,⟨⟨Z535,(R Z3915 u100 100),Z535,Z535⟩,Z1212,(R Z2059 u100 100),Z2901⟩,⟨⟨(R u71 Z733 71),Z4011,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1384,Z2332,(R Z3155 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z919,Z4102,Z919,Z919⟩,Z1580,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3780,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1102,(R u44 Z1820 44),Z2773⟩,⟨⟨(R Z620 u5 5),(R Z3936 u126 126),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1233,(R u44 Z2128 44),(R u121 Z2931 121)⟩,⟨⟨Z778,Z4028,Z778,Z778⟩,Z1478,Z2368,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3563,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z966,Z4119,Z966,Z966⟩,Z1603,Z2618⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,Z1129,(R u101 Z1898 101),Z2817⟩,⟨⟨Z656,(R Z3976 u56 56),Z656,Z656⟩,(R u121 Z1279 121),(R Z2217 u108 108),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z802 76),Z4045,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1503,Z2412,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨Z290,Z3614,Z290,Z290⟩,⟨Z1006,Z4139,Z1006,Z1006⟩,(R Z1654 u92 92),(R u60 Z2656 60)⟩,⟨⟨(R u76 Z482 76),Z3898,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u71 Z1171 71),(R u101 Z1941 101),Z2857⟩,⟨⟨Z697,Z3993,Z697,Z697⟩,(R Z1338 u92 92),Z2276,(R u121 Z3039 121)⟩,⟨⟨Z868,Z4065,Z868,Z868⟩,Z1519,Z2464,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3458,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,Z4088,Z904,Z904⟩,Z1557,(R u121 Z2525 121)⟩,⟨⟨Z334,Z3746,Z334,Z334⟩,⟨Z1067,(R Z4164 u56 56),Z1067,Z1067⟩,Z1755,(R u101 Z2738 101)⟩,⟨⟨(R u76 Z577 76),Z3921,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1219,Z2086,Z2908⟩,⟨⟨(R u71 Z742 71),Z4016,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1390 u92 92),Z2343,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3519,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R Z4106 u100 100),Z940,Z940⟩,Z1584,Z2588⟩,⟨⟨Z386,Z3789,Z386,Z386⟩,Z1112,(R u37 Z1876 37),Z2783⟩,⟨⟨Z631,Z3961,Z631,Z631⟩,(R u57 Z1244 57),Z2148,(R u121 Z2935 121)⟩,⟨⟨Z787,Z4033,Z787,Z787⟩,Z1487,(R Z2378 u126 126),Z3258⟩⟩,⟨⟨⟨Z153,Z3569,Z153,Z153⟩,⟨Z971,(R Z4124 u56 56),Z971,Z971⟩,Z1608,Z2640⟩,⟨⟨(R Z462 u12 12),Z3873,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u7 Z1139 7),Z1905,Z2834⟩,⟨⟨Z673,Z3981,Z673,Z673⟩,(R Z1309 u28 28),(R Z2221 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z811,Z4050,Z811,Z811⟩,Z1507,Z2420,Z3319⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3619,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1019,(R Z4143 u56 56),Z1019,Z1019⟩,(R Z1658 u92 92),Z2674⟩,⟨⟨Z486,Z3902,Z486,Z486⟩,Z1177,(R u37 (R u7 Z1974 7) 37),Z2888⟩,⟨⟨Z701,Z3998,Z701,Z701⟩,Z1352,(R u37 Z2294 37),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨Z877,Z4069,Z877,Z877⟩,Z1529,Z2477,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z4074,Z884,Z884⟩,Z1538,(R Z2486 u108 108)⟩,⟨⟨(R u7 Z314 7),Z3663,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1032,(R Z4149 u56 56),Z1032,Z1032⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u76 Z520 76),Z3907,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1194,Z2011,Z2894⟩,⟨⟨(R u7 Z710 7),Z4004,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1363 u28 28),(R u101 Z2313 101),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z4093,Z909,Z909⟩,Z1563,Z2542⟩,⟨⟨(R u7 Z344 7),Z3757,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1076,(R Z1761 u100 100),Z2753⟩,⟨⟨(R (R (R u76 Z596 76) u92 92) u108 108),Z3926,(R (R (R u76 Z596 76) u92 92) u108 108),(R (R (R u76 Z596 76) u92 92) u108 108)⟩,Z1224,(R u121 Z2106 121),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z751 71),Z4021,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1461,Z2349,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z87,Z3530,Z87,Z87⟩,⟨Z948,(R (R Z4112 u100 100) u126 126),Z948,Z948⟩,Z1590,Z2593⟩,⟨⟨(R u65 Z415 65),Z3824,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1122,(R u37 (R Z1888 u5 5) 37),Z2798⟩,⟨⟨Z641,(R Z3968 u100 100),Z641,Z641⟩,(R u121 Z1265 121),(R Z2166 u108 108),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z795 76),(R Z4038 u100 100),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1496,Z2385,Z3263⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3577,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z992 u28 28),Z4131,(R Z992 u28 28),(R Z992 u28 28)⟩,(R Z1630 u64 64),Z2645⟩,⟨⟨Z473,Z3878,Z473,Z473⟩,(R u7 Z1149 7),(R u101 Z1934 101),Z2843⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,(R (R Z1314 u28 28) u58 58),(R u60 (R u44 Z2229 44) 60),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z845 65),Z4057,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1512,Z2434,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,(R Z4079 u100 100),Z894,Z894⟩,(R Z1550 u126 126),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z319 71),Z3690,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1049 u5 5),(R Z4154 u56 56),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u76 Z526 76),Z3912,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1206 u56 56),Z2053,Z2898⟩,⟨⟨(R u7 Z720 7),Z4008,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1378,(R u101 Z2322 101),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z914,(R Z4099 u126 126),Z914,Z914⟩,Z1568,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z364 71),Z3775,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1089,Z1787,Z2770⟩,⟨⟨Z602,Z3930,Z602,Z602⟩,Z1228,(R u44 Z2119 44),(R u57 Z2927 57)⟩,⟨⟨Z768,Z4025,Z768,Z768⟩,Z1472,Z2359,Z3240⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3547,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z4116,Z958,Z958⟩,Z1595,Z2607⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,Z1126,(R u101 Z1892 101),(R Z2804 u126 126)⟩,⟨⟨(R Z650 u69 69),Z3973,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u121 Z1274 121),Z2170,(R u121 Z2944 121)⟩,⟨⟨Z799,Z4042,Z799,Z799⟩,Z1500,Z2408,Z3310⟩⟩,⟨⟨⟨Z284,Z3593,Z284,Z284⟩,⟨Z999,Z4135,Z999,Z999⟩,Z1641,Z2650⟩,⟨⟨(R u76 Z479 76),Z3882,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u71 Z1165 71),(R u101 Z1938 101),Z2853⟩,⟨⟨Z689,Z3990,Z689,Z689⟩,(R Z1335 u92 92),(R u60 (R u44 Z2237 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z859,(R Z4061 u56 56),Z859,Z859⟩,Z1516,(R u44 Z2448 44),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4085,Z901,Z901⟩,Z1554,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z328 71),Z3713,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1058,(R Z4160 u126 126),Z1058,Z1058⟩,Z1728,(R u101 Z2732 101)⟩,⟨⟨Z538,(R Z3916 u100 100),Z538,Z538⟩,Z1213,(R Z2060 u100 100),Z2902⟩,⟨⟨(R u71 Z736 71),Z4012,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1387,Z2335,Z3166⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3512,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z4103 u100 100),Z922,Z922⟩,Z1581,Z2577⟩,⟨⟨(R u71 Z368 71),Z3783,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1105,(R u44 Z1833 44),(R Z2776 u56 56)⟩,⟨⟨(R Z621 u5 5),Z3937,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1235,(R u44 Z2130 44),(R u121 Z2932 121)⟩,⟨⟨(R Z780 u12 12),Z4029,(R Z780 u12 12),(R Z780 u12 12)⟩,Z1479,Z2370,Z3253⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3564,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z968,Z4120,Z968,Z968⟩,Z1604,Z2627⟩,⟨⟨Z458,Z3861,Z458,Z458⟩,(R u7 Z1132 7),(R u101 Z1899 101),Z2824⟩,⟨⟨Z659,(R Z3978 u126 126),Z659,Z659⟩,(R u121 Z1280 121),(R Z2218 u108 108),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z803 76),(R Z4046 u56 56),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1504,Z2414,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨Z291,Z3615,Z291,Z291⟩,⟨Z1012,Z4140,Z1012,Z1012⟩,(R Z1655 u92 92),(R u60 Z2661 60)⟩,⟨⟨Z483,Z3899,Z483,Z483⟩,(R u71 Z1172 71),(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z698,Z3994,Z698,Z698⟩,Z1339,(R u37 Z2278 37),(R u121 Z3040 121)⟩,⟨⟨Z869,Z4066,Z869,Z869⟩,Z1520,Z2465,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4089,Z905,Z905⟩,Z1558,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z337 7),Z3752,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1070 u69 69),(R Z4167 u126 126),(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z1756,(R u101 Z2740 101)⟩,⟨⟨(R u76 Z583 76),Z3922,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1220,(R u121 Z2093 121),Z2909⟩,⟨⟨(R u71 Z745 71),Z4017,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1391 u92 92),Z2345,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3522,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,(R Z4107 u100 100),Z943,Z943⟩,Z1585,Z2589⟩,⟨⟨Z387,Z3810,Z387,Z387⟩,Z1115,(R u37 Z1879 37),Z2786⟩,⟨⟨Z632,Z3963,Z632,Z632⟩,(R u57 Z1245 57),Z2150,(R u121 Z2936 121)⟩,⟨⟨Z788,Z4034,Z788,Z788⟩,Z1489,(R Z2379 u126 126),Z3259⟩⟩,⟨⟨⟨Z154,Z3570,Z154,Z154⟩,⟨Z974,(R Z4125 u56 56),Z974,Z974⟩,Z1614,Z2641⟩,⟨⟨(R u76 Z467 76),Z3874,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u7 Z1141 7),(R u37 Z1910 37),Z2836⟩,⟨⟨Z675,Z3982,Z675,Z675⟩,(R (R Z1310 u28 28) u58 58),Z2222,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u1 Z814 1),Z4052,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1508,Z2424,Z3320⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3620,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1020 u92 92),(R Z4145 u126 126),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1659,Z2677⟩,⟨⟨Z491,Z3903,Z491,Z491⟩,Z1182,(R u101 (R u71 Z1988 71) 101),Z2889⟩,⟨⟨Z702,Z3999,Z702,Z702⟩,Z1355,(R u101 Z2304 101),Z3105⟩,⟨⟨Z878,Z4070,Z878,Z878⟩,Z1531,(R Z2482 u108 108),Z3388⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
