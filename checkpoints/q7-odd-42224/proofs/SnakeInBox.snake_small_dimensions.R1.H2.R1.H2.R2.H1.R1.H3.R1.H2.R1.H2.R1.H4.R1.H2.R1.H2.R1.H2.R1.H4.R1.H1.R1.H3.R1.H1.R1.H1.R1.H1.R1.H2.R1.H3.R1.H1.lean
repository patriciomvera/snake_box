import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (lf 1318945) (lf 69823216672799) (lf 53332622934048)) (node (node (lf 7379454317793767399558) (lf 10469629980) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 11074289796) (lf 97926681079912863791333380) (lf 69826438324327)) (node (node (lf 5704491029) (lf 109964048269376) (lf 5704491029) (lf 5704491029)) (lf 3288719403) (lf 15101206729) (lf 17114783927)) (node (lf 7969822186296669536392) (lf 279253416822489110) (lf 1008925627905540248) (lf 3211529))) (node (node (node (lf 2483101701) (lf 12483354682) (lf 2483101701) (lf 2483101701)) (lf 88521357631641) (lf 140200551866543) (lf 7181475939)) (node (node (lf 1433745) (lf 13892911144) (lf 1433745) (lf 1433745)) (lf 127005338443943) (lf 40136939708425) (lf 1908945)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 12819226791) (lf 14698569875) (lf 16846119099)) (node (lf 120409073901723) (lf 135802505322647) (lf 53332555817045) (lf 3277083))) (node (node (node (lf 1105927) (lf 15033491552) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 106115691421873) (lf 4353900032388126785574)) (node (node (lf 5436219409) (lf 14362001452) (lf 5436219409) (lf 5436219409)) (lf 468400752277356552) (lf 128107668971721) (lf 679987)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 12953460911) (lf 9003002018649834291348) (lf 572024230268092478)) (node (lf 86322065875085) (lf 279255615845777434) (lf 123709890928797) (lf 3326271))) (node (node (node (lf 79790579942186610048679940) (lf 10201194520) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 2751766563) (lf 565315) (lf 57731273498697)) (node (node (lf 10403094675) (lf 126456051843126) (lf 10403094675) (lf 10403094675)) (lf 1400875) (lf 5436448781) (lf 1728691)) (node (node (lf 84122774184073) (lf 126458065109076) (lf 84122774184073) (lf 84122774184073)) (lf 12282388643) (lf 9076770979996205891734) (lf 17249067201)) (node (lf 4228112411) (lf 12953559197) (lf 140202833862871) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 53330676293663) (lf 106115691405495) (lf 123710025179297)) (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 30239724216359) (lf 116561454579844) (lf 17114718439)) (node (node (lf 117108257235091) (lf 117660629778496) (lf 117108257235091) (lf 117108257235091)) (lf 4228243499) (lf 1008921229322158224) (lf 2056315)) (node (lf 32437673631771) (lf 531458844581478422) (lf 8255168603) (lf 3162383))) (node (node (node (lf 4630814725) (lf 1105987) (lf 4630814725) (lf 4630814725)) (lf 123705863954585) (lf 7084410014100092207262) (lf 15504007331)) (node (node (lf 1695903) (lf 11275108392) (lf 1695903) (lf 1695903)) (lf 127005875364007) (lf 468418346611163204) (lf 1712305)) (node (node (lf 47832447000599) (lf 1597540) (lf 47832447000599) (lf 47832447000599)) (lf 26941189365801) (lf 50583239802948) (lf 2007261)) (node (lf 981886983952629915) (lf 9076653869361651925142) (lf 53332555767837) (lf 3178789))) (node (node (node (lf 581639) (lf 15436144742) (lf 581639) (lf 581639)) (lf 2885984291) (lf 106115691389089) (lf 131407143526567)) (node (node (lf 10805715081) (lf 17046683692) (lf 10805715081) (lf 10805715081)) (lf 101716705222823) (lf 8560262138234951729288) (lf 2007267)) (node (node (lf 118209782210711) (lf 14362992726) (lf 118209782210711) (lf 118209782210711)) (lf 12953460881) (lf 531476438915366982) (lf 140204578693311)) (node (lf 103914386137229) (lf 549471593488007194) (lf 53332690034775) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 123155503644696) (lf 92918464454789) (lf 92918464454789)) (lf 3020234789) (lf 1614019) (lf 57731273269289)) (node (node (lf 1220629) (lf 13087752250) (lf 1220629) (lf 1220629)) (lf 10994736874783114616866) (lf 647239) (lf 1040503)) (node (node (lf 119307817394327) (lf 126458199326806) (lf 119307817394327) (lf 119307817394327)) (lf 837769598262853778) (lf 119311441764553) (lf 17248821441)) (node (lf 6375858207) (lf 35738356244527) (lf 122610245099679) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 10470088732) (lf 1335431) (lf 1335431)) (lf 53328528777233) (lf 106115691372719) (lf 123709622460577)) (node (node (lf 10470162573) (lf 11274649640) (lf 10470162573) (lf 10470162573)) (lf 56628540137507) (lf 98531217785703672605851654) (lf 1144045712428351662)) (node (node (lf 117108257235077) (lf 139650862661696) (lf 117108257235077) (lf 117108257235077)) (lf 7449600047) (lf 5704933395) (lf 8255266875)) (node (lf 87421711769747) (lf 105015777091735) (lf 14832853203) (lf 3293455))) (node (node (node (lf 13221568645) (lf 1695751) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 1581121) (lf 468429893160960036)) (node (node (lf 2214731789) (lf 12482723884) (lf 2214731789) (lf 2214731789)) (lf 1384489) (lf 114912455614661) (lf 974947)) (node (node (lf 84022336846697872777953286) (lf 17047249022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 50583239688212) (lf 2089087)) (node (lf 51129505521685) (lf 106115288719529) (lf 12839352759550854397980) (lf 3309867))) (node (node (node (lf 1630343) (lf 92369177608216) (lf 1630343) (lf 1630343)) (lf 11476967587) (lf 141300197695665) (lf 9076870068535266394310)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318121808009) (lf 876611) (lf 2023651)) (node (node (lf 7896026205551422750854) (lf 1695844) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 417827) (lf 119311441748167) (lf 9445881521099733975230)) (node (lf 8117414157133615939724) (lf 9224227824150620029098) (lf 69825498701855) (lf 3260743))) (node (node (node (lf 92919001391241) (lf 92369446043676) (lf 92919001391241) (lf 92919001391241)) (lf 6778331173) (lf 1613893) (lf 7047028777)) (node (node (lf 5704425491) (lf 116560715481146) (lf 5704425491) (lf 5704425491)) (lf 12483649698) (lf 1695943) (lf 8523800679)) (node (node (lf 101715094446217) (lf 139653010145376) (lf 101715094446217) (lf 101715094446217)) (lf 409620) (lf 119311441666201) (lf 3227907)) (node (lf 14966595743) (lf 35738356211743) (lf 9371954918371161129118) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 1105964) (lf 873787397950718084) (lf 873787397950718084)) (lf 53330676293657) (lf 140200686117023) (lf 9445746397715736690848)) (node (node (lf 385055) (lf 11274838056) (lf 385055) (lf 385055)) (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 1958065)) (node (node (lf 954846693886673028) (lf 1597519) (lf 954846693886673028) (lf 954846693886673028)) (lf 16040468655) (lf 14698586323) (lf 2056411)) (node (lf 120407060603027) (lf 105015642841239) (lf 16846151899) (lf 3227927))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 4362584096) (lf 61029808365639)) (node (node (lf 3288473609) (lf 13422362668) (lf 3288473609) (lf 3288473609)) (lf 216195324652584968) (lf 114912455614601) (lf 1007699)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 11215908654132681342992) (lf 8117540287063797563540) (lf 69826438225983)) (node (lf 414348759850500116) (lf 105565532897432) (lf 14832853205) (lf 3309873))) (node (node (node (lf 40134925950981) (lf 105563317338136) (lf 40134925950981) (lf 40134925950981)) (lf 15235080355) (lf 9445602264933595480224) (lf 9076870068535266164902)) (node (node (lf 3422724115) (lf 116560447045686) (lf 3422724115) (lf 3422724115)) (lf 8560081976655523119240) (lf 1794243) (lf 2056403)) (node (node (lf 13745371906056) (lf 17047347326) (lf 13745371906056) (lf 13745371906056)) (lf 3691405331) (lf 122609976533143) (lf 2105599)) (node (lf 2214846491) (lf 9224227823600260169882) (lf 105785658228184424664121374) (lf 3195211))) (node (node (node (lf 6198790635083801870468) (lf 105563585773596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6778298373) (lf 46734143692805) (lf 15638012073)) (node (node (lf 1677893637) (lf 126456320278586) (lf 1677893637) (lf 1677893637)) (lf 26391299309604) (lf 53331750395977) (lf 7986798647)) (node (lf 119309428007049) (lf 1499191) (lf 123709622395033) (lf 3293443)) (node (lf 12819095703) (lf 69823216705591) (lf 53332690051153) (lf 3211631))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 35736342749213) (lf 96111964126363120197550110) (lf 53332622835744)) (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 11275640964) (lf 117111478853765) (lf 69826438291503)) (node (node (lf 5704425477) (lf 12885549120) (lf 5704425477) (lf 5704425477)) (lf 3288719399) (lf 123709085524113) (lf 16577781975)) (node (lf 7969822190145161576584) (lf 531458844581576742) (lf 1008925627771322520) (lf 3227913))) (node (node (node (lf 4630585349) (lf 12885426183) (lf 4630585349) (lf 4630585349)) (lf 106113677910173) (lf 140200551866527) (lf 6778806307)) (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 127005875314855) (lf 44535120453641) (lf 1908913)) (node (node (lf 47830433718291) (lf 15033172035) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 1744981) (lf 2105595)) (node (lf 120409073868947) (lf 135801968320663) (lf 53332555816989) (lf 3178785))) (node (node (node (lf 73735) (lf 819207) (lf 73735) (lf 73735)) (lf 8265006124671624773776) (lf 106115691421857) (lf 4353927054535982366758)) (node (node (lf 9731940489) (lf 15033172012) (lf 9731940489) (lf 9731940489)) (lf 97318121824421) (lf 8560262142083443769540) (lf 549504032302579762)) (node (node (lf 100615985488019) (lf 14227767375) (lf 100615985488019) (lf 100615985488019)) (lf 106114751733905) (lf 1761367) (lf 572022031244836926)) (node (lf 103914386186389) (lf 549473243359494186) (lf 15101304989) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 13892780056) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 55528088969251) (lf 581699) (lf 57731273498665)) (node (node (lf 12013707411) (lf 139650191573046) (lf 12013707411) (lf 12013707411)) (lf 32438747504683) (lf 6241755205) (lf 9224480056518695862450)) (node (node (lf 101715094462613) (lf 139652204838996) (lf 101715094462613) (lf 101715094462613)) (lf 12282388627) (lf 9076798002144061472918) (lf 141304358772929)) (node (lf 6375596059) (lf 105565801365660) (lf 123710025162911) (lf 3211601)))) (node (node (node (node (lf 1335429) (lf 10200743943) (lf 1335429) (lf 1335429)) (lf 35736342732825) (lf 106115691405487) (lf 123709890961617)) (node (node (lf 9887797121270329483268) (lf 10469802012) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628003282983) (lf 1630279) (lf 16040911023)) (node (node (lf 117108525670547) (lf 123158187999296) (lf 117108525670547) (lf 117108525670547)) (lf 7449468971) (lf 1728595) (lf 8523833451)) (node (lf 32437539397651) (lf 105015777091763) (lf 6376087579) (lf 3211535))) (node (node (node (lf 9463472261) (lf 1597575) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 9371810785588751483038) (lf 126459072495778)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 6715398561535624495238) (lf 468414498119122952) (lf 17248886961)) (node (node (lf 30238650327059) (lf 15435874371) (lf 30238650327059) (lf 30238650327059)) (lf 35737416622125) (lf 50583239802900) (lf 2007229)) (node (lf 981886983952621714) (lf 9076626847213796245654) (lf 53332555702301) (lf 3211559))) (node (node (node (lf 1122439) (lf 17046683655) (lf 1122439) (lf 1122439)) (lf 6644080675) (lf 141300197744817) (lf 127008828350631)) (node (node (lf 14026940553) (lf 102266795671606) (lf 14026940553) (lf 14026940553)) (lf 97318121824393) (lf 8560262142083443769480) (lf 2007251)) (node (node (lf 6715326495144419672198) (lf 15033172047) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 531476438915366934) (lf 140204310388927)) (node (lf 6936696433977169445004) (lf 105016045559963) (lf 69825498701915) (lf 3342661))) (node (node (node (lf 92919001325701) (lf 10201366552) (lf 92919001325701) (lf 92919001325701)) (lf 24741763391493) (lf 1630403) (lf 7047258185)) (node (node (lf 1677893651) (lf 109963645616186) (lf 1677893651) (lf 1677893651)) (lf 102816082649251) (lf 778319) (lf 974951)) (node (node (lf 119307280507017) (lf 139652339056726) (lf 119307280507017) (lf 119307280507017)) (lf 3422855189) (lf 119311441764505) (lf 3162371)) (node (lf 10805829787) (lf 35738356244511) (lf 140202699612319) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 11274616839) (lf 1335443) (lf 1335443)) (lf 53330676293661) (lf 106115691372703) (lf 9445746397716005191888)) (node (node (lf 10470137988) (lf 100066832859176) (lf 10470137988) (lf 10470137988)) (lf 56628540203047) (lf 98531217821735768159698950) (lf 1958121)) (node (node (lf 117108525670533) (lf 13422362691) (lf 117108525670533) (lf 117108525670533)) (lf 11879702699) (lf 6107619411) (lf 8255135803)) (node (lf 102815008792731) (lf 135802505339063) (lf 16846135515) (lf 3326223))) (node (node (node (lf 10000375941) (lf 1105999) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 35738356162593) (lf 55531914428452)) (node (node (lf 3288473613) (lf 12885426220) (lf 3288473613) (lf 3288473613)) (lf 26940786663461) (lf 119310502125765) (lf 974931)) (node (node (lf 84023517438318590189256710) (lf 13422420040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737416605713) (lf 121510599237843) (lf 69827243663455)) (node (lf 51129505521677) (lf 106115288719513) (lf 123709890978005) (lf 3178801))) (node (node (node (lf 1122313) (lf 10200907800) (lf 1122313) (lf 1122313)) (lf 12013838499) (lf 7121298999747529801888) (lf 9076870068535266394278)) (node (node (lf 1204243) (lf 109963377180726) (lf 1204243) (lf 1204243)) (lf 128104984289445) (lf 876635) (lf 2023635)) (node (node (lf 1253401) (lf 15435874383) (lf 1253401) (lf 1253401)) (lf 417811) (lf 122610110881991) (lf 9445881521099197104318)) (node (lf 8117414155484147122316) (lf 9224227824150620029082) (lf 69825364451415) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 10469343260) (lf 110511187435657) (lf 110511187435657)) (lf 55528088969221) (lf 46734412161093) (lf 15638257865)) (node (node (lf 15944596496389) (lf 117660227125306) (lf 15944596496389) (lf 15944596496389)) (lf 26941055131685) (lf 1827023) (lf 8523800663)) (node (node (lf 119307280490633) (lf 15435874404) (lf 119307280490633) (lf 119307280490633)) (lf 3355738132) (lf 123709622493385) (lf 3252619)) (node (lf 10671579287) (lf 69823350956087) (lf 9371954918370892693662) (lf 3211615)))) (node (node (node (node (lf 1089541) (lf 12214255623) (lf 1089541) (lf 1089541)) (lf 53330676293649) (lf 105015911309487) (lf 9445746396616225063072)) (node (node (lf 9961593105864873607174) (lf 13087604776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 100616656707747) (lf 8486466157489704943750) (lf 17248936169)) (node (node (lf 954848892909928580) (lf 14227767363) (lf 954848892909928580) (lf 954848892909928580)) (lf 11745452199) (lf 14295916691) (lf 2056379)) (node (lf 120409073885339) (lf 100617327796375) (lf 14967070875) (lf 3277079))) (node (node (node (lf 13221666949) (lf 14362001415) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 35738289045536) (lf 61029808136231)) (node (node (lf 5435957257) (lf 647212) (lf 5435957257) (lf 5435957257)) (lf 468400752277372964) (lf 128107668906183) (lf 1007667)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 11215908654132681310224) (lf 9003002018649834406036) (lf 572024230805094494)) (node (lf 414348759850500108) (lf 101717040758936) (lf 121510733455517) (lf 3326257))) (node (node (node (lf 22541666230281) (lf 10201096216) (lf 22541666230281) (lf 22541666230281)) (lf 8338730055520019054755) (lf 9445602264933327044768) (lf 9076870067985174806694)) (node (node (lf 1812127763) (lf 117659958689846) (lf 1812127763) (lf 1812127763)) (lf 8560118005452542083208) (lf 14631420098) (lf 2056371)) (node (node (lf 17593863946248) (lf 117661971955796) (lf 17593863946248) (lf 17593863946248)) (lf 3959840803) (lf 9076798002144061571270) (lf 17249067233)) (node (lf 2214846487) (lf 106115557187741) (lf 123710025195735) (lf 3244363))) (node (node (node (lf 7379382255801213173892) (lf 10469531676) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 88255274378863047984037892) (lf 55530236715013) (lf 7449960547)) (node (node (lf 5704458261) (lf 139650460008506) (lf 5704458261) (lf 5704458261)) (lf 24741830492172) (lf 53331750395921) (lf 7986667575)) (node (lf 6789122479188201341064) (lf 34638307680279) (lf 1008925627905638600) (lf 3326211)) (node (lf 14966579351) (lf 69823216705583) (lf 53332690051105) (lf 3244399))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528793629) (lf 96114251527134608588390430) (lf 53332488618016)) (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 1368103) (lf 116561655931074) (lf 13503516619794991923246)) (node (node (lf 83418980732527781374738436) (lf 13893107776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4228259887) (lf 14027399313) (lf 16577781943)) (node (lf 7969822190145161560200) (lf 531458844581576726) (lf 1794139) (lf 3326217))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 2483200005) (lf 2483200005)) (lf 123705863954589) (lf 140200551833775) (lf 7181492323)) (node (node (lf 1433735) (lf 117659019165736) (lf 1433735) (lf 1433735)) (lf 100617059360931) (lf 57729259986953) (lf 2105553)) (node (node (lf 30238650343447) (lf 15033983072) (lf 30238650343447) (lf 30238650343447)) (lf 8781505959783715651750) (lf 46734814781461) (lf 2056381)) (node (lf 837756402579759250) (lf 7010591510958326464662) (lf 51133398294557) (lf 3244321))) (node (node (node (lf 188423) (lf 1106020) (lf 188423) (lf 188423)) (lf 1335331) (lf 141300197744829) (lf 4353927053985891008550)) (node (node (lf 10805715085) (lf 819244) (lf 10805715085) (lf 10805715085)) (lf 92919941079177) (lf 7969930299079227113608) (lf 2023669)) (node (node (lf 118208171532435) (lf 14228774996) (lf 118208171532435) (lf 118208171532435)) (lf 12953460905) (lf 47834326425623) (lf 141304358756543)) (node (lf 121506572230805) (lf 549473243359494170) (lf 14832803997) (lf 3178821))) (node (node (node (lf 79791760605864921497911300) (lf 116558433779736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3020202019) (lf 680003) (lf 7047274569)) (node (node (lf 10403111059) (lf 105565599039546) (lf 10403111059) (lf 10403111059)) (lf 32438613270563) (lf 1695823) (lf 2007253)) (node (node (lf 119307280507029) (lf 123159664394326) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 9076798001593970114710) (lf 2105569)) (node (lf 4228112407) (lf 1564735) (lf 140202833862815) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 10201653272) (lf 1597573) (lf 1597573)) (lf 53328528777241) (lf 106115691405471) (lf 123709890961569)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 56628540153895) (lf 56630687899719) (lf 17114718383)) (node (node (lf 86321931657349) (lf 12885721152) (lf 86321931657349) (lf 86321931657349)) (lf 4228243495) (lf 5839167571) (lf 8523833435)) (node (lf 10404368998033204142098) (lf 101717107957927) (lf 4501428942933745877018) (lf 3244303))) (node (node (node (lf 10000343173) (lf 13422362631) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 9371810785588483047582) (lf 57181383442500)) (node (node (lf 927837191354318982) (lf 139649252048936) (lf 927837191354318982) (lf 927837191354318982)) (lf 8486285992611741450374) (lf 468418346611163144) (lf 1153052362061512880)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 35737416622121) (lf 46734747664404) (lf 1810621)) (node (lf 1286173) (lf 9076653869361651826838) (lf 51132995575837) (lf 3227943))) (node (node (node (lf 1237127) (lf 17046757502) (lf 1237127) (lf 1237127)) (lf 3615787041520735256611) (lf 141300197744801) (lf 135805726941383)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (lf 101716168335497) (lf 8560262142083443753096) (lf 2007219)) (node (node (lf 7895918115861830975622) (lf 15034081376) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 450611) (lf 531472590289027094) (lf 9445881521099734106334)) (node (lf 8117288054694580748428) (lf 105015911211163) (lf 69825498701911) (lf 3211591))) (node (node (node (lf 110511187370117) (lf 126454038577176) (lf 110511187370117) (lf 110511187370117)) (lf 55528357437477) (lf 1728707) (lf 7047258153)) (node (node (lf 1946329107) (lf 12482895930) (lf 1946329107) (lf 1946329107)) (lf 11678343330) (lf 909391) (lf 974935)) (node (node (lf 88520954912905) (lf 15033204832) (lf 88520954912905) (lf 88520954912905)) (lf 3355738132) (lf 123709622509769) (lf 3187075)) (node (lf 10805829783) (lf 69823350956091) (lf 140202699579551) (lf 3244381)))) (node (node (node (node (lf 1597587) (lf 11275395112) (lf 1597587) (lf 1597587)) (lf 35736342700049) (lf 140200686117047) (lf 9445746397716005191840)) (node (node (lf 253969) (lf 102265856147496) (lf 253969) (lf 253969)) (lf 88858040197222780681601030) (lf 127008023060679) (lf 2105583)) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702695) (lf 5839151123) (lf 13946306040904549089338)) (node (lf 120407194837147) (lf 101717107859607) (lf 14832853147) (lf 3178773))) (node (node (node (lf 11074117765) (lf 1695879) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 35738289045536) (lf 57181383196708)) (node (node (lf 5435957261) (lf 548908) (lf 5435957261) (lf 5435957261)) (lf 22542605918217) (lf 110514274869385) (lf 974899)) (node (node (lf 84023517546408279781031942) (lf 13893173320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737416572945) (lf 119311307415701) (lf 69827243663423)) (node (lf 144131132739452940) (lf 101717107875993) (lf 15101305051) (lf 3244337))) (node (node (node (lf 22541666164741) (lf 100065759117336) (lf 22541666164741) (lf 22541666164741)) (lf 11476983971) (lf 9445602264933595545776) (lf 8781695141208057757862)) (node (node (lf 1543675923) (lf 12214460470) (lf 1543675923) (lf 1543675923)) (lf 6789194545579406164104) (lf 12175328519692063703106) (lf 2023603)) (node (node (lf 13745439023113) (lf 15436734566) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 122610110881943) (lf 9445881518900173848766)) (node (lf 8117414157133615890572) (lf 9224227824150619963546) (lf 69825364418591) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 3020201989) (lf 55530505183301) (lf 15638257833)) (node (node (lf 1946361877) (lf 123157785346106) (lf 1946361877) (lf 1946361877)) (lf 26941055082509) (lf 1958095) (lf 8523800631)) (node (node (lf 119309428007061) (lf 17046683748) (lf 119309428007061) (lf 119309428007061)) (lf 3355738132) (lf 123709622493337) (lf 3260675)) (node (lf 12819095707) (lf 69823350956079) (lf 9371950412022486253726) (lf 3277151)))) (node (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (lf 87045020344130017658339344) (lf 105015911309471) (lf 1859683)) (node (node (lf 1187975) (lf 109962437656616) (lf 1187975) (lf 1187975)) (lf 127004935774371) (lf 1646665) (lf 16040927409)) (node (node (lf 954848893111279748) (lf 14228676692) (lf 954848893111279748) (lf 954848893111279748)) (lf 12819226795) (lf 14698602707) (lf 17114816731)) (node (lf 102815008776339) (lf 105015642742935) (lf 9224371956933029675162) (lf 3326231))) (node (node (node (lf 13221798021) (lf 14362402902) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 4362469408) (lf 4353927054535982596166)) (node (node (lf 3288604689) (lf 1695788) (lf 3288604689) (lf 3288604689)) (lf 468396903785332744) (lf 119310502125705) (lf 811091)) (node (node (lf 100615985504407) (lf 13422592072) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783081) (lf 9002984002601856041108) (lf 572024230805094462)) (node (lf 414348759850450956) (lf 105565532782744) (lf 14832853149) (lf 3244351))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 1351717) (lf 9445602263833815416992) (lf 1908841)) (node (node (lf 3422740499) (lf 123157516910646) (lf 3422740499) (lf 3422740499)) (lf 8560118009301034123400) (lf 5436448837) (lf 1859795)) (node (node (lf 17593863929864) (lf 123159530176596) (lf 17593863929864) (lf 17593863929864)) (lf 3959840787) (lf 8191327264458147414166) (lf 17249067201)) (node (lf 4228128799) (lf 12953559227) (lf 140202833862875) (lf 3260747))) (node (node (node (lf 7379454313395251101828) (lf 13087506460) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 92370051022980) (lf 55531042086981) (lf 7449960491)) (node (node (lf 1946329093) (lf 12885450816) (lf 1946329093) (lf 1946329093)) (lf 26391299260428) (lf 53331750363153) (lf 17114783975)) (node (lf 7969714099905612644488) (lf 30239992635415) (lf 1008925627905638552) (lf 3350935)) (node (lf 14966841503) (lf 69823216705567) (lf 53332689952801) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3195259) (lf 1106053) (lf 1106053)) (lf 35736342749209) (lf 96114251522628260181950494) (lf 123710025212065)) (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 30239321546787) (lf 109964384813188) (lf 13503584176538449985582)) (node (node (lf 86321931657363) (lf 116561118134336) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 15101206673) (lf 16577650871)) (node (lf 1269787) (lf 531454995955236886) (lf 6376104027) (lf 3178765))) (node (node (node (lf 4630683653) (lf 1597447) (lf 4630683653) (lf 4630683653)) (lf 106113677910169) (lf 140200551833759) (lf 6913024035)) (node (node (lf 1433759) (lf 123156577386536) (lf 1433759) (lf 1433759)) (lf 127005875298467) (lf 44535120437257) (lf 2105521)) (node (node (lf 47830836387863) (lf 819267) (lf 47830836387863) (lf 47830836387863)) (lf 1450033) (lf 51132995510293) (lf 2105533)) (node (lf 981871590655615122) (lf 9076653869361651925158) (lf 53332555767885) (lf 3277089))) (node (node (node (lf 319495) (lf 15435874311) (lf 319495) (lf 319495)) (lf 2617548835) (lf 106115691389105) (lf 131407143526599)) (node (node (lf 14026940557) (lf 15435874348) (lf 14026940557) (lf 14026940557)) (lf 128104447402149) (lf 8560226109437932765320) (lf 2056437)) (node (node (lf 118209782145171) (lf 14362001487) (lf 118209782145171) (lf 118209782145171)) (lf 11879653521) (lf 52232641372183) (lf 140204578824415)) (node (lf 103914654638229) (lf 549473243359428634) (lf 1826911) (lf 3195205))) (node (node (node (lf 84122371432581) (lf 117657945423896) (lf 84122371432581) (lf 84122371432581)) (lf 6778298403) (lf 811075) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 12482797626) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 58827831877675) (lf 663631) (lf 2023543)) (node (node (lf 88520954929289) (lf 14362116182) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 123709622509781) (lf 2105537)) (node (lf 6375596055) (lf 35738356244535) (lf 140202699612375) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 10469212167) (lf 1204359) (lf 1204359)) (lf 35736342732817) (lf 140200686117051) (lf 141302345441489)) (node (node (lf 9664831620) (lf 139648446742556) (lf 9664831620) (lf 9664831620)) (lf 30239724199971) (lf 98530627489893313900199942) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 7449468967) (lf 6107603027) (lf 8523833403)) (node (lf 10404369013426501148690) (lf 105015777091751) (lf 14967087323) (lf 3260687))) (node (node (node (lf 11074084997) (lf 13422878792) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 9371806279240076607646) (lf 57181383442468)) (node (node (lf 1187857) (lf 12214255660) (lf 1187857) (lf 1187857)) (lf 8486322024707295297670) (lf 468418346611146760) (lf 1007735)) (node (node (lf 47832447049751) (lf 17046683715) (lf 47832447049751) (lf 47832447049751)) (lf 35737416605737) (lf 414377900465750036) (lf 1153058959936684220)) (node (lf 18143888236565) (lf 9076653868811560468630) (lf 12839366271999406604316) (lf 3309863))) (node (node (node (lf 1368199) (lf 85772107743256) (lf 1368199) (lf 1368199)) (lf 11208532131) (lf 106115557171361) (lf 131407143297191)) (node (node (lf 14027071633) (lf 12214362166) (lf 14027071633) (lf 14027071633)) (lf 128104447402121) (lf 876621) (lf 2056439)) (node (node (lf 7896026205551489900678) (lf 819279) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 483379) (lf 531476438915268630) (lf 9445881521099734106302)) (node (lf 8117414157133615939732) (lf 7010609527555859234970) (lf 53332690001951) (lf 3227975))) (node (node (node (lf 110512261111941) (lf 139648178307096) (lf 110512261111941) (lf 110512261111941)) (lf 2751766533) (lf 1859779) (lf 57731139051561)) (node (node (lf 46731190509587) (lf 13893058618) (lf 46731190509587) (lf 46731190509587)) (lf 12483674283) (lf 1712335) (lf 974903)) (node (node (lf 101715631349909) (lf 126458870415456) (lf 101715631349909) (lf 101715631349909)) (lf 409636) (lf 123709622509721) (lf 3195139)) (node (lf 12819112095) (lf 35738356211759) (lf 8265145767599913156766) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 360455) (lf 1597603) (lf 1597603)) (lf 53328528744465) (lf 140200686117039) (lf 9445746397716005126304)) (node (node (lf 385041) (lf 105564391079976) (lf 385041) (lf 385041)) (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 1958097)) (node (node (lf 954848893111279762) (lf 1695811) (lf 954848893111279762) (lf 954848893111279762)) (lf 12819243183) (lf 14430150867) (lf 2089211)) (node (lf 102814874558611) (lf 105015642841255) (lf 14967070931) (lf 3211543))) (node (node (node (lf 13221601413) (lf 14227767303) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 4362584112) (lf 1892455)) (node (node (lf 2214731785) (lf 1597484) (lf 2214731785) (lf 2214731785)) (lf 26940786647049) (lf 119311039013063) (lf 1007715)) (node (node (lf 87421443301523) (lf 116561655005256) (lf 87421443301523) (lf 87421443301523)) (lf 11215841098488869093392) (lf 9003002018649834406084) (lf 69827243532351)) (node (lf 3394345040695296950284) (lf 106115288604825) (lf 123709890977949) (lf 3260721))) (node (node (node (lf 40133852209157) (lf 102264782405656) (lf 40133852209157) (lf 40133852209157)) (lf 12013854883) (lf 9445602264933595545760) (lf 9076843046387410583718)) (node (node (lf 1812111379) (lf 13893025846) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034123428) (lf 1794255) (lf 2056419)) (node (node (lf 17593863946260) (lf 17046683727) (lf 17593863946260) (lf 17593863946260)) (lf 3691405347) (lf 119311441649815) (lf 9408965512754617893054)) (node (lf 1302559) (lf 9224218816401005428890) (lf 105784551419033653416149022) (lf 3162443))) (node (node (node (lf 110512261243017) (lf 102265050841116) (lf 110512261243017) (lf 110512261243017)) (lf 6778363941) (lf 55531042054213) (lf 128108608430249)) (node (node (lf 46731190542357) (lf 12483067962) (lf 46731190542357) (lf 46731190542357)) (lf 216197523944275980) (lf 1712209) (lf 7986798679)) (node (node (lf 119309428072601) (lf 139653412798566) (lf 119309428072601) (lf 119309428072601)) (lf 294932) (lf 119311307448473) (lf 3285391)) (node (lf 14966579355) (lf 69823350956063) (lf 1843297) (lf 3318163)))) (node (node (node (node (lf 1409359877) (lf 12482723847) (lf 1409359877) (lf 1409359877)) (lf 87046200935750735069642768) (lf 140200551866551) (lf 6913040483)) (node (node (lf 1302673) (lf 11274936360) (lf 1302673) (lf 1302673)) (lf 100617059377319) (lf 44535120453701) (lf 2105577)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 16040452267) (lf 14430134419) (lf 17114816699)) (node (lf 120407194820755) (lf 135802505322663) (lf 1810525) (lf 3244315))) (node (node (node (lf 7231862348606289805445) (lf 15033171975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 106115691421881) (lf 4353927054535982596134)) (node (node (lf 5436088337) (lf 14227767340) (lf 5436088337) (lf 5436088337)) (lf 468400752277372936) (lf 119310502109321) (lf 811059)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 11879702697) (lf 9003002017000365523092) (lf 572024230804963390)) (node (lf 103914654638235) (lf 1531963) (lf 15101305045) (lf 3277119))) (node (node (node (lf 40134926082057) (lf 109961363914776) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391523) (lf 1597507) (lf 7047274597)) (node (node (lf 10134659219) (lf 12214632502) (lf 10134659219) (lf 10134659219)) (lf 8560118009301034107016) (lf 6241787981) (lf 1859763)) (node (node (lf 88520954929301) (lf 14227898452) (lf 88520954929301) (lf 88520954929301)) (lf 12550856883) (lf 9076798002144061571222) (lf 17249067233)) (node (lf 6375612447) (lf 12685107357) (lf 123710025195679) (lf 3342667))) (node (node (node (lf 7379454317793297612932) (lf 109961632350236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11275640994) (lf 55531042021381) (lf 1957999)) (node (node (lf 46731190509573) (lf 13087801408) (lf 46731190509573) (lf 46731190509573)) (lf 1433647) (lf 12396576851988690042896) (lf 17114783959)) (node (lf 7969822190145161576596) (lf 34638307581975) (lf 977398781112287384) (lf 3178761)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 53332622934096) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16442c7855a95831ba45604b51882610440564b4f87b621d25a6c4f509e6235c45089550ea60f945594b4b84ee09a44544b49869a26a25a2cb450ce219944554b4788d211ac2614b45913a199c49f49f5868627d25a1c425084e02b25a0c14103052cfe03880d08eab09dc43547538eaa1b3c3a94b3d89ea13bc3564b3b86be0f6c1e94b398a1a153259bc6b506e12cd6344874c96670d1422d4b31904202b2597c11f0b8e157a596c6c50d920a84345865296570d1c594c07505b92a5e36286c9152d2c9e36286c90d1219cc32945c98a2617242a44b25900a1dac00247c990061f22591c30307052c8603b82dc963f047c2a6478390061e0a58ec6fd0d1219424fcc3b113f12c6e2b085630a3a17c258cc10115e72bcc1b84b178dca171429f85390a2e16023efc7df09a92c5614283ae96270d3c1b84b11869a0e1a526c6e50ad22932587c5c50a752c3607a8370961723ec55b88c89613145c2b4853a960f16e42ce4b0589fa12b24fec3ab07520c844fe4b0381ea05722a0c0fb02b914e629c86cb0a812c0612e82d495ff11dc2964afd8c4a189c4c34afb8d7214aa57cc1250242266257bc27114192b6e23b8ada95eb0dcc579c6c10a552bc609486fb07092bbe24686408f171e2c04d4aed869e0db6138836c95d70cbc21e4ae983ee06aa573c4ff01361f84402878895cb0a8c1d34ae3842610f2570c50d0a552b7e0a383aa95bb1bbc47147db8fb6135256dc61f0c592b6636c86cf15af05042b04ad5850a0aea569c21902ad2b460808acf8b522b22566c6310d7a14b2565c47713d92b2623b8530958f05041d44ac587ca0e9a561c05f02b92b063758976957f05041da83a8957b03ec2964abb82ce0b524e6c717126225644e64ab98dd61bbc4bb88e3028228723eec29b074d1dde26a87770fb92ade1a789a8935f08a44d74ab582820eaa559c6f9051a0e0a558c045008e0e1a557c663051a0aea556c3d1079e1c840f981a6954316e45504aab81f60dda141c35f08120f4a13fc27f00160a0a554c0e1154f16540d34aa584720d0c1db845a880f026c20387bf8f1e1ff43df4aa383e21e5606680ac820b0014082876b100a1e52550c5190a7d04fe09f855e953f176c28e855a953b04f40564a9b840210e254cc5190a6d2a5e1518656952b044429e4a9380da120c2644a918d120a8c3294a8f8dae1d3a511c71714452a363af86890e2e1d32545c5010c252a2644485dd1107220c43e84da950f0d241a080ac8faf14140564319819a0c64056476d8eda1f5c26a4a85828212542b04a83869e0dba540c61f0c5d29fe1c28383025a0a4c148899894fb20243b74a7b893619dc24b4a79892a287436e865694ef02e405b843a94eb19ec3164a7383ee166c2f84a718a1a152a537c4ab017612a2536c0fb0e870dc4360852c8e831d0c357874094d71c3c1e14a698d6a1aec39f4a678dea0fe41c24a4d8b8a2932532c6810e75298e0c9841d07a5298624a856494bf1f6426a4a5d8cee243a52dc67905b9296638083a894af108421180ac94ab1d6c529c5e10dfe1d42508c3e5142129460878a4f8b8a1b94526c5170a75292e1ef83d294930d7c0c9841d1431286e2bb8a1a940b102c5024a478b9a1cfa514c3d307ae07bc5144a4587be1cba521c41f0751290614f841b074928fe087817c947b1b9451dc5c507c21cba51cc5c3046228de28085790c3528d633c8a309467105c20c80ac94630b7412782de945f0a6c1d54a2d853e02b2515c33f05b928a618e80ac944f1bac37688ab092a2292512c2a305b5288e344874e943715e42b88a1b12b928863cd87d18ffa1f4250fc71f07b1287624a87030ac1286e4f6896494330ea450bc6cf07a5285622e81ef08a9284e14d83610755284638d83d2941f0a6c16a4a0d869a0dca505c4150e021d3a504c019140f11a423584c8940b103405649f9853e27e42088a038daa0eb2500c29b06c20e924ffc31713fb07bc05649fb867e02b24fcc411074927de19e829f05b927d619e80ac93e70b7c16e824f050127c628c853a93df122426449ed8a1a14b24f5c6ff0abd27a624a865693cf16a429849e5868a22ca4f1c577021206024f0c67905b5277e30f8632923b247400c49dd8a02132a4edc839128a02b24ecc5010c35275e28d80e691d323a4410801893ab15e411e818293a71da430d49d1868a1ab24e7c935122a1cbc4e6c71909b5272e1fc873e9393026c26a878b10121f624e3c5c50e5d27162df853a93870fcc21b49c18a2e15824dfc5a9137b084c30049bb83e603940a549b98b9a18024dbc20b087926d6146863e9367145c2ad49b18212146c29d49af847602b24d6c345044e116a4d5c19307a51e4e37c863f0d7e0e1a3bec09b0efa1e4a4d4c26906dd269e13b836e934b08ac11f80ac93470d1c03882dc934309c41b7499f843210e24cac5070c2d264e4ca87011325267630f899b84da18ba4ccc00501361dbc404878a932b26543a84997869e0d34475841f11a51dce00287718ee61dc24cac9951327234c1a68992932b107c475834f13270dbc45c82771279264628e8564931f0d341b8498d8cbe24f24c5c09f014210a24c4c47d130f001426a877110061f6a4c2c507068e1ab24c1c235044a02b24c0c67505460b724bfc25105d925f609785cf07e225ee2a586c1070925e62d185c90c01) (ReplayFast.packedGroup 6 0x47c0ac4c0581be0532601c21904162222600c8d7002e003400a887c97ff05242f8855a97fb0c841564bfb8e1e291a5fcc96704da23025fbca4711b52fd6238863097e7198c5404bf181e2040c4c34bef88ee18c25f6c77b17d716842d387de8f6f086c130826f0f6d2fa627e84f917b5291e3798a4697cf1de43e7849097cb1be414686630c3e19025f1c66f17c311dc5664bc5801a2f125efc1f503fa16725eec08303a92f6e2e585d11391016e02d821702b92f3645e8bcc97b303ec55b8b6b06e52f360068bcc97af00544034bd58a2214aa5e9c017002a003441c4bd181f60dc25e7c67d0f63026c3ff868485d300143d882e8979b005400b87fc97971b742ad4bc9865e10da5e3c017002a21725e2c017002a23a248ac01712292f0e2e3875097830b8c4cc425f850e097c15e4bbf84da0b025dec6f507052eee4b6866d114d2ee644f889913312ede36386d90a7505c616c817105ad2ed6491894b107e26625d9c45f0fd626625d8c109027204dc0bd8a4100e202b25d7c6c707a52eb6390859c96c315742af87030931287e1af841f143d2d1e1b3836509b12cee039850501a12c1e0cd8721167529ee1a883530ee5297e39081a10505285e3748ac1054e2012503c72112320f4a498c35f083e1c7c1e8406980d20342496c6d5142d04de1b3851b026e067407349298d9a1b8429f492590e209c44454921869a0e1248ec34d0705195632a86d10cb124660d184d8922b005441748ff88d214fa468c76116c122de2b88a0691371bec5cf40199082006242ec80d10b921f640e88b69073209444d482f90722472413c83d10f920464248826901320444044807908a201a402c84d1009200e40a88028ffb20643fe47f7905e1fda41ac719160d20ae2788a7a89b720d426d47eb90661faa3e1c0410f8511ae028846a88bf20a422f449b89e2126a24bc4f1092d12662788498892713a4249449189d21242247c4e9091d124e23184928923118c248448f88c6123a26dc82b09b5005e00b84da801b003426d4015802a136a00cc9250031217642e8018916f234400c489b91fe006243ec9210031209e4968018901321f400c480792520062402c9310031200e44d80188ffb22dc00c47f7922a00623f5c91900311f0e413801889b3136400c446b88d6006222fc45f003111b6236801888d311a400c446f88de00623bdc7c30ef51f063e187c08f771f0c3dd479d8f861e723c2c7c30f09026e3fb809a800b1fdc00247d38fee1f4a3bac7fd0ee91eb640187ac8f33200c3cc47cf90061f3a38ac8090e291f1e4048a5e8edf20243b7479190121faa3c6c8090f8d1e2640287888e2b201c38a409b8f22026a3c4c78901351de63c6809a800b1de400247758eea00123bdc77b000929fe37b8a7e945b0ed45164afd967a2d1a57cc04515f125f637d897c89ab13b426a4ab988ce2bf2503c6e9157127be50389ee9757198c4ce4a798e0629e250cc35f143126b61db89ac9677102459d4b2b8cf22caa583c519160d2a4e2bb8a92965b197c5404a7b88d629ea520c35f1481299e1aa8a6693ef0ec44fb4299808e0a6214ac047052904c60228130852f011c14b468789da1a1a27fc4e709fd120623084808d0b13b434245d789d6175a2ecc4eb0bb10196021806480c7010c031406180860182249c049092512460248490891f01242474135808a04d2099c04502652aa633a8b2c8eaf107c3ab431989ea0c62551c4f315452a863728aa080fb012c03e4079809601e203dc04b00f5020602580808a1313bc284414d809a05320a8c04d02a1052e026814a829f01340a742ad809e0ab2155c04f05550abe02782ae8be313cc2f8448588d21212243c469090d18ae237862a8beb13cc2fa45ef89e617ba2f9c4f30be5126e235849a892f11ac24b469189ea1a4224cc46b093101fe025807e863f0c7c17641c5838a2aa2539c4f314e526ee02689ba975310543b0845a974f187c31f4ba591f219944754ba38bc218525d0c703092a19425cfc50d0252152a5cec79b0f1f1e3c04d4a7d800a29f43cb47578e021c7c3ab4b9b86a60d4413787728f7f1efc201476f8ede00125ccc28d05792e5e23b84a885930ebc16483bc93ff03344ff4b958dae194a5c9c6bf0c5d2e460a383a88ed7001413d876b100a1ea25c7c62f171b1afc1b947d98a0215b430947b781e226623b8c4710a5106360c680050ee21e7a26ac4d50d0a1f6440487f88f4f1edc3fe87a6971701c459f8185171300cc0494b878e0e05241d44b858db61d422c9c5930b1e1d425c1c01b0ee52e060a0855c966323bc5984b7f90a209c44354b7981f62bd25b0c3db16f22d8212bc2570dc52df6207875296f714942944b798e3e103c1ed8341150e064c1e783d306ca0bb25b9cb7301352dde2ff849f0a912dd604d821d16e71e2440287a28ac7028404f842e8abb1574369856296e31c0c24a8562951f014c0be47bf8f7e026a3c7c7fd0f1d151e2a3864087ab1a245478b1c879f0f5436d83ce95bb1ba456e4b6f850a2db612e82d896d709c44624b69869a2aca5b3c5930b2a0f4a5b2c6ed0dde236a5b1c8f511f617344794b47968e136a244c46909112d86207845896bf19cc34486ac96bb0edc22e4b5b869a26825acc50d0a51149635e85250c6128b61d483a7027a28b25abc14102fd2d5601c811a96a7)) (q (ReplayFast.packedGroup 6 0x1d9c22d4d8f8ece2a926bfc6fd1afd363613b8d189b17168c2e585fe9b1309c46c3c66d0c5d2a763828a9c9b0b360c44a4a238e2e352437e8a23150e105c3eb4b8d8a6e14ec23880e9171a18c26c1c66d1b0309c46b3862e9aff1a3c20b874e9afb09dc1bb4d7b84e20dda696c5a9163120866968820944b0ed45124d798172101a6bbc3b5027a060a6bac3b5130135ce0c281ed030135861da82a305ba06140c081ed13f520866b98d6111de20841b7837706960d3407a88cb10ae18bc32e866d0cbe225447c83b5054601dc38283ab05ba04f44fd4d739a5a23ac3358d610c5d35c618286050c0203040f487789adf0c1c181863e9adb0a8c38283b5074d35ae05c843c9ad31d6437e8a229acf1afc4d04d6580ee132a6b1c10106e1358635f8d2d06dd357e133827914f61dbc6aec0ed06e1356e1b786bf0c61355e1388d569ab3099c3b94d5784ee0cda6aac2710c69353e1198d4e9aa709dc47b4d518d72152a6a7c22301591f5e5af8d490fad2e161178b5c86331054380845708aa2e1418c4caf892a32ba6a6c5e11a971d7c3a64d498d121bf43a681fd0e9d351e05d80b70c05351664985489a872acc14686bf0c7d35061a6836e9a7f099468d4d3d848e0dba69dc7db048e1dca69cc681139134de246854e8fe71fcc2ec4d3585120a1c4cc4d338df204a4246854d0d820e1a698c4dd139134a61a68d29086d34be08785389a5b09dc4584d2b8da614f2694c38305660dba693c3351a4b086c21e4d2383f60542690c20102f5329e2e38ca69a3f03d41bb4d1d86ee0dbc07c8a7a9a371e2c3bc876f14f603ac1b84d1997260dba5c2c1ed03e22e1268bca7b0d85345614286449a271e2c137826106a61dba5cdc37717360dc2688c02d00720b6a687c2850c85343627c89c89a1729ec6054d0981aa04c23a2c14115ae157437087450751341e2af83ab064207f42154d058b9a173c2034d0388e218b25c2cb85075134061b08705054e0eba67fc69f0e5d33f637285bf196133ee2ae856116361b840fe8b8699e31c2c6784cf98a1a152267bca69070533d606e813099e7145c29b4cf18e1a2722677ca7b06e533b619382d499d71af431e4ce9822214f4018818099cf16e429d4a9589062a52672c12915e2338e360854a99c31a4c3a74bf384e22fca66fc54b0d72291a66ec48b0a9d2fc62d085a717e1336e1a68bd0823b1c642dc872e822f045c004811c99b308cc1a1845c99af11dc31a4cd58cde11dc65e4aaf865e2aba65ec0fb1979334e1068156995712346554ca7994e1d32668c11f0b8e2d82667c3f1199b082421c4ccb83060604116811a999303a41008184998f1dbc3e6848e99830c6c6604cc584f20dca661c367032e0f4a660c25505d927ee1a389fa997f0d341f98384997b09c45c68cb69977123c65cc7cf0fb532de1388630996b14042664cb38b82043c29d4cb18a6e03ce29d803b090d015602a80f302b92a761d98b51074e0ea41548a9c995f1c1c0a089c0824f0d841b184688247049c0918998995b0d5c1ac876e955f09b45574cab8cd232ac35f8ab299571be41468640995317844d94ca78cfe18f260cc6f30b9a1cea607c6f30a92303c39d45318a62306423989c8994b051c28f8a1c994719ec3614c9f8dd21bb464f4ca181d227b264fc971128225ac280856d0c353276288852c993718844cd4c9983b6079c30041d987d6076421c435d86ba14443614c97861e0c1c15d41d983b20f1264ac6210c59324e35e864099231f6c3118772991f203c43d89c8991b0cb41fa8436991719cc644c7050c520a9c3294c8786222722642c2610edd320e1aa8ab299030fe439e4c7f842a10f252cc41514b131f627384eb0bfd31ee23284610a5131e6558881a98b7188c62d4c75929e249c42189c897b32f6463a889498ef0f9421c4c75914630c44284a618e062982639c2150ef131c61608247057d2f665ec8c6d11e131be2e3873e98db2adc45f4c678cda257a48ac94512292f665ec8c6710ad31ae3978bc78e32218c0068bc698d30d3c5bf836e98cf2adc4294bd997b223dc33688f701f631965b58b8e98c71c645e94c618e322f5e4a88017001a2f5a62fc6ed14e12f661a78bd898bb10041ff878a98b7098c3174b1587ca2c5262cc77318152f1e4318719178d315e1a783c498ab084c21c4c538a1e14ac61ecc3f1879314615d8021057d313e1f68bc8989b017c15e4c27984e0d544674c4b8b421802624c0450086056a623c7590eca25c2622c46d08de1b8a621c4e709d6180a620c48113d930fe29584e30a5930f63bb87ef0b5d1fa628787890f1e1fa43fa85d70a1a27b429584e30b5d30ee3b787aa98731194230852c986f081c1f58438986b0cb41f4843698671d9c3ac89108a1f143c2c3852a986303ec5894c2f8b9a04d22c6c50f0b42172c2c64c2d94fa04d2615c1dd03be1cfa614c4ed09d61cea613c46508ce1b0a60bc70f0ba2305a610c8a11841309633f865298470fb439f4c21801a005c00a8802983f0acc3184c1d8016046260dc1f303a1306628785a10a55305e1fe873e982b061c2e3859c982718bc15d861d050a194a48ac00d12292f4e4828bd296d709a45b54c11808a010c0ac4bff97fe1582607c48b0cfe1942606c5d10269302e1fa83f70ef11db627f876d0fc12f164778bc498131c3c1f68a46980f) (ReplayFast.packedGroup 6 0x2ef2739c8bd09ae39cc5eb4dc38e2e1d646e14e7b9b2a255273bc4d7179a2f5c6608e73114209b473b85311cf139de73b88a09cf32cb44aa4e778cba39d66b3899a9ce736544aa86750a6139c6197826905f12df627984f516f939be1ac8121070d39b62de80169bff1da411b85c30c2d33661ed8cd9140a37fa735cdf11c0602b2734c1e502ad399e4af80fb10d539961bb810314f50e26138897287030e2435a83809cc71c141538d0102c60e9a633cc67114539862f084969cbf1afc3588382965f2cbc39f4e5d98f603c43b74e5b820603c453eca7d1a11396638d8e578dca271a72ac34d15e138ce0948e3297ef2fdc46e4e5380ba2c12728c1cf03a603140474e4f87f22ef2726c5b91801392e21e843906ee0dbc19a8c0b1c9303f453d4e3d81f614aa4d5c7ab0531234646b88d1046620744d58a051c9132ee65d863c935726ac7244a078db6372a4d5c8d1103a235c6a789ab079e0bac6008e3d140d26ae0cd8c0091a3207446b89ab11c62344724c8cb115e237c71cc277150526ae4d58e391c8a073c1a487310ece1164600819b0ac5391e13a8a7a9c8b03a44578d7d11bd366e3358c5788ee366a4d5c8af18ae03a44d588cb11be0d3c721c27706e526ae40e88d7140a26aa6e6c19b03a126ae40e88d70ece1c6c22c8dcd150e0d944d54c579c72073c0c3881d11ae390c543876708b20f945198a0511c6232c3878c569c8738e40e781951801390639f83110e7538fe390819b07a506ae0fa81aa9c7b002c6e64e3b890a00fa6e6c71b0ece30042de819b0e5e1b346e683d29c7316f46004e378f1e1e6c09a4e3592ea0fcc46f4e3380be056a718c26f04c21dca6bfc6fd0caa194436b8629141635fc15547858b9a15246a3849100c61e143ea4e2f87660ea25b9cb73043d38b65348ab29bcf14ec6f38de4977f19bc5df4cbf8dea32fa612c285184938ae0cd81d2975b066c5d64e29876e01c40bd4c539872314a5d8c00f176132ee2318cba9c031b247004a858e0e2a120d1c00f0345271628b89c49c4f013c02886548a6313c427a86548a5f14bc29847e989d61fa2629c4eb18a535c66218d709ac319d46b04da98d6636a25f4c4eb17d137ce3798df29a0b13ac682497b8df625ea69ac0471a69339637d8ce49a871be46a14123808a048a712c6f30e752ec61da8bb097671f0c5d94bdb89d62f6a675c6f719d51b461d886d0997713ac65d4e018dba3802704c3b11c11288e3ac8a22991f22046474bff8e0e2ffa5dcc813177127f66f189fc950b15c45424e05876238121eac6fd07a9381e1a78b0c940f2d1c50341a38e42068a56dc6d51c0d19863308ada938b1b944e24dcb8ec2372a6f0c7011bc1353637f8d4c95af1c1c56b458d8e1a163250bca1715b932ce2ba8cb294071c1c5014dfb8e0e37ea09bc109026d12f602884bc90570144415449b80a2126a24cc0510931388e21b843d07d2086c3bc4e0d92b200347064e2184aa0ab270fc58f0be9387630f866117dd2c3e0878b0e9c37007c0824e19891a2502642c37106de03f46424e1781fa03b41308335133134ce1468d329c2b18bc709c277119138462d980169c1f11ec13c86309c1b256400b8015100932ce36986c51965382e30f86610c5d102e0fe85970be10c76205897f07ad068e0d1836700260024503831d07ad33ae675854c9bb3159467d85170b052e1e204835f074d1b4633b870505461254368865706860cf45c344bb8aca12ec2af46d1854619dc36889e8997717342e58cba8da31b7c36882a30cee3762704cdff19b22d42703c6e1073615925c3c6df170d38164fb829f067a381401782d6892f014424b4e05814201ec4fb4b8796a22e1c0564e0386be0a7c20d83a69c0314dc29d803b01be11ba6ffc45508ae0cf46a74dfd890e14fa6fdc51f028e15926fcc4fd043618126fbc4fd0c052bbe330861f15dd37d627e84ae9be7173452386b90a9137c61d581f9074d37be0fe85648d231a443564ded8e3e107c3a74deb84ee22ca6f4c03105a933b612e8cec9bcf16ec0064de5890e14f26f1c04d009e0eaa6f0c29f084a0e9a6efc2d7005e0b723eec3610fb93776649854c9bb714142634dbd84ca1dca072c0e51b7937666e883a705ba01d45a84dd78de20fd4341873c9bab19fc32a4dd38f761f7a18ec31d05d93746025804f05b9373e20484549b9b102c17683d69b97105c6e4c68d0e9d371e37a8c5d0f1637162e8873e9b8713d4279874c9b8301dc16f452f88ca11842974dbf80ea0b7a219c21b08660f0c124830113312b0e10c8ac29b7b07cc0a64dbb821e15dc29c49c58ace27126dcc5dd0e3a1d426dbc361054e0eaa6dac17f005a060a6d9c00b055936c601884889b5f0d842354adf820203d44324a0386c62b7a25ec4bd092d0e9650183a49b5b123437985cd0c7a1adc39d4dab8dd20fcc39f49d18ece274267ec5170ace33f23cac1eb0f2919663818677092a19626d4c50b0d7231bc2ce4da789b6005400b846d08d6209c2f086ff0aca156c2b7814a9b43005c6d04da58a4203842ce4da384d2224a6d0c015001a136c1b48c449b3f040457049d98ae627626cec27106a603ac1b94d9b8a5a1af43164d99869a269a2d1c5a30b961802648c62119210eb61db8343067a2d44056813d0759365e09c89e29b2b09dc5964d9382821c1c2b589c09b23))) (q (q (ReplayFast.packedGroup 6 0x160c75588a31156224c07d8ea516262252755c6ef144e160c35a8ead17a2257c7558eaf84e22a0a756c6eb12c23a9e4b980fb1d4d3aae46c88f11d4b107c6b44dd98e2e1d643974d89890614e2561c71f158530ce00b87f695870d7c3714a278b06289c44b88a704321bac56188aa944f1ad451386eb17eb0e241b74a27944e2fd4485893b1776017c74488c297eb160c37687170dd21b9c58b890918661a243a685e717a52c5e10c8ac398ee35a2513c5830dce2b0c3768a27114a145c2b4855b0bce3082561c6e51586145c2b486eb162e25cc1c48e331d4e171407a888c962f1bbc2c18ac30ad2145c37286b50dce125450e89b3023e179c5fa8bd3162e25b41388e330b8a222465ec0f506e52c5e10c8b1697eb197433688df1ad21a241ce8654962f145c37286b102ae03a407a8a4f0a7a222c4928bf495871ac43768d8912cd160e0a983bd0dd222b42c18ac31d32160c37486ed12d627140748ea895871ba456189630dd21bb44b5856d15821254661847112ea19b465e4ac38dd21bb44b585170ada1b942df897504e238ca2c1c6e90dda25ac37786eb12222b740a986e712e208647528eab1282160c338805f1586056c07480f501d6223c08f8523162e11c425784ab09f2122c2498dd90f9a1f542e387910f3a18042d881350b0a075c2f84eab8dd21bb44b5856912c603ec754c9751d4f1ad41b64ea58dd224444b882190dda25ac752894100be2b0c2a080e901ea258c527888e9d4b1ba4488897104321bb44b58ac115ba1b9c24a8cfb023e3a9437486ed12d62b0424a8add0dce145c4d98bff0b1e25d413886e51c653a964b18ea381f6055a750c04d00a2158274fcb430ea21d3c2f68e9d8d1a02b274cce9912810c6618c8a0a9d37013402783a49d3322b44ba8cd512c53a5e4e689c69d2b25742e188849d2725c42e1888e9d173a2c4af4e9183ca056a747c3051a353a3614283e507493a2e13b88be9d1309a419782c09d0f1a243294e858e3a3082741c519184139b65a58b6b112134fe13a8d3e80ab01547364cd980aa3362735c0551cd5376602a8dd89bcf01546f346d180aa1b424fac05513e9384602a8e108f2b01543ca43ad80aa0eb26d3c0551b4d368602a8da09c13015470447d780aa1f5a67dc05519f5358602a8d609a9f01546a74a2380aa288a54ec055153927ee02a89fa801b0154006401580aa00525d8c0551761005e02a801696a301545a849ff80aa27fa5a1c0551685295e02a8a56946701545194a2d80aa28b24fec05513f92c6e02a8b1a950f015454349af80aa26ba4d2c055134928a602a8a28940b015450240ad80aa02b24c1c05513053a0643c8e7f8b7a2f4a73ec8730b7a2f3273dc8cd0df2243a73cca730abd39de2da88829ce718cc238853895a703ec5694e598cee125454b40318062121a727c3df1cb100ee29b803b0a75112e02a89f5089605241d24e498b321b8a719c6b50a76380607483729bff14745d64dc388b20e3c22e4d25819201e267ec48b0955330e339850109852f2e29d803b024d137e30084df0c052efe2e285b911052df628f8390969b0fb421c4b3d823e2c0e1af83aa958f18a436e84950ad228744d98bff009a163c7004abf88ee2af24e1c3e7086d266e0808b1292b311c426349558e0e0d7c55f4951820214aa4a6c247133125262388634863b0c741e9402b839600ac03e4945876608bc22949359c920dda48bc5cd137d24161068b0291df12342a448d7823e153a45ec6d90ac9228609c83aa90c709a41bb483185160afa393c707158d1c8e2e68a4714d21adc1b985270c6114c606089c889eb302c279c3331a4913c602c82c089df2f2c32d4391832e330c1c880e689cb0a341c044d786aa393a055c5450c8102a634087c680ab14c4054895100aa241445e826d12a21a7c32e84f109ea0cbc59689550576266c142861d0cb61bf438289c280ab2544298869f0cba02a448b84e509ae13bc2798bcd04da1c8c0558959133a2554339893519ae25143938dff19fa16fc44189490c26185c2ba820110c6017c5df815b00aa316c194833102451c9e13689350dd2335c4a28705122e20c427884f5129a326c4cd86350c3a1af423a865b050a0aec15e83290662017c2508bdb10c615246c989488e472544136865d0562235c3918959138623bc39389350ce62282393c95119ae1c9c4a248ef8dde09b432e84f109e613d44a68b2d12aa19cc4cd8635126a187435f86b70d7a11dc32d88ef128a0a144a483870a2e047c2b249c392b2235c377826d0cba22843398703126a25244cd86350d6e1af423b89450e4e23bc4a647278b7e1c9a477c5cd148e152c2a4837f09420af2450c99d12a91c8e6e186fd0e451c9e27784f30c26185c2b385750402252471988628e47235c5be8b4d06aa23ba055c4f309ea02aa298c0a90e461d9c4a884ef09ea1ab419388bd04da39e44a8866d0a611c8e054890512a219b445e826d065e2cb44aa853195aa14c2216c271057902ae20a87528153228473989c30ece22f473b84d717ae1d64391872712b21ba414280a9054639ea054c959120a135c05580a911ae10b41f9838306960d541e88bc4938722f427784f5138624141a286ad12a219d473d49c39ce6254445e89c312b2370c37e8e7a938709dc59689550cea0a8c59e88d7064e270a5dec34d07e6) (ReplayFast.packedGroup 6 0xc8c1d746078dd21bb44b58add02821b9c28b855f0c0e14e40b781110dd21bb44b58add02821b9c6c981090ec6285c1d54a798dd21bb44b5858310de2b743738c9f115a29e4337c56b0ae2258c3378940993f050442683b5054619d458a8ed494f31ba44ba82710cda3b5c2c1886f0dda25ac56e81411c66258c6ea87650bee1ba4376896b15ba250464f8673194a29e42da800d142d3b5e374858310de1bb44b58add028221343738ed7115a0ed41518ed38cea2c547694ed78dd225d413886b506dd3b5650183ab06c22012769ccfb0ec60eaa337c66f12e93b461da82a307492d7e2828b5e9d9f0a8c1d64ecd85460eb416e4ecb8472089c056466f84e219ba764c71d0bce1d32763c2a101593b162b58a509d87005442e4ec1905a244c499893d1d7f35643bc4ebd845a02b275dc0d70209369e0068da68e931b6c36c83a90e92157a75cc06b1d513ade0388ea89d6705ac754c9fb13011a3e347882a9a5f17146974ea7854e195a74cc27710a5389e6f18b431459382605082428e8b12643a24dd588ee352e358863099ab01cc66a4433841210ca688c073015933561168184998716f47064b958cea2c5603583b505460e941d58db91a2227fc0bd4aa380d636d40c089ff00720b52545cb2b0159271621b8b15057119be358866e93670a142458dd48cdf19bc5f746d1820e20e22c1c6b5138a1bac2c18bd112c116ce2b685e10eb62a2a2c1c9c50dd61bbc47086d1158238442f085830dce159c28b89b31d42157c24c81490ebe19e428089fb0c2616cc57e49c58d6a2a8c4e286ef17a2236259ac7171a9527165518add02a61b444e28b6495db1a2433a8aec9057196c4158652934b16cc4d24b178cea2c5a576cb951a992a8e36886e715da1c5c3ad8aa3166e160a58bc6890ca92bb637489cd0dd21ad458b86e90dda25ac42686d10dce16fc37285670a2e2bb4679803b0c5211a46528cb0962f2f444b14aa38bc22cd2368c6d10dd62c5c55143198eba1c5c18c4b178dde1b4466a8b1695472a8c4b04b1795462362586c3e11c111b463688b1719861bac35a87170dca28ec586888c9c231bac37689689987330c58b86d10dce33543ae87170dca1a246b4874d081e179c6d04db98dbe0a8c32b8ddf0ec5330e58b86d10b061b9c5b282a3082a0ec41d386db1d651d1e15185170ad2396465284950cee1964750855b0cae179c3a386df0c5200346224c898a7612cc29f4b178dde1bb437586d10b061b9c58b890f1212233415187170cea1a247138c8919852c5e37586b5162e36be4b989a7118d2c5e36886ef19aa2c5c46e4cd58b061b4459b86750d12389c37382a31912194c36b8cc38eb23a7c3a683470bce1ab4065800d05020b6259bc6750d12389c5b282a30e2e1d646b486551a92109424b89fb0fad2b1e20f835f075d2a362388aa094a70a7c05646d18dd21bb44b5884d15822b742c18a530da20ec4151815312e219d43b3834505ba377c029807b0192241422e83e1111d294e37486b312ea294c4b18a8d157e2502546c6e91582160c488897114a6258c4e686750dda25ac56e82a30dce125432c8e590cae1a2c36e86df158e2a3453083af0b8e07f44df842b0be2223c1ef85bd0e5d2b1e3748ac10b062b7415186ed12d61a5432c4a8d823e2b4a4f4cac713d1294e37489cd0dd225d4376896b15822b7435886e7166e25043358e148ec70d8c6d745838ec61ba445685830dde224c20a86eb1ad222aa4d2c5671c22003400a846b13651d8e546858319861bbc3b181530e2e36e42f089c514a6105420c841711be236440e8cd5134a02b446985030ada1862661ca8d0dd22b044ba86ed04e219b44b58e3312c63a6407d8acd092a15b42388cc29c6716fc37285170ace38ca6dcc7630dda1b9c5b2841517ff36e45e5c00d002a005c4134aed8b7e145c2b386e3179633ca546cbff0e2e1bac5468ea91d4e2ffc3778aec9d5b0054006801700313aa65ff87170b062a345ff8ea90dde0f846bf88d09d53148c7564bff951a03ec3748ea8951b2ffc38b8a8c9d6b19c4336893c951b2ffc37786eb0b062a344b08d7f11b13ace6bf8b649d63136c755c015002e11a2546ca8d17fd35fe3b0868914152a3637786eb0b062a344b78d7f11b92a362c186e514761bbc3758a8d15da24fc446805f12092bb62c1875d1d5603d43448d691416103c46f8aed11953aae6bf8874951b160c3ae86ef0dda1bac3738a8d11c225a420a87510bce3a1600a8017001a2042546c583151a2d946bfc4151ad128ee3ae8a3a97ff1ba44b189cd0b061ba4376896b12e22b0456e86e70dca2cdc4a0805f0ece241451d888e966f1b9428b8ac70ad212543718ca517fe0d842dc803b10092a363b084950d1219cc6bf4a27890611a24ecc6891a99160e51385830dda276445286eb11561a247428d4c93b3289c2c189d91519290e1af8a42951b1bb448485e10dd6243c3738a8c938b1d6c4e249d993b22a8e07d8b3693b3289c2c181530eb6276437581530dce1c5c55186ed127219c402f8e899d1223024ecc75b0dd61b9c38b89d9154717843a68eab138b1b944e249d98dda1bac4ad8b6512d215cc2df86731ad2140434489d9084a2d7c3098e2715453aae3448960938b1c5c2f085170ace16fc4e289eb00761cbc30a80df038e0452752c0df0229289e37786eb144e)) (q (ReplayFast.packedGroup 6 0x2f8c35f8eb51c1e23da041c1d501063604197826905f936064628eb51b0136de4a1891b106e23c41a7870f07da2d345418b13078a10dc13780d69aff06ac1af871b14c6342c62c802a9a17228c2b585f3184234060cd883498b31c6c197843707ca0f441708e7080570d7c3828d011d4e00ac0a0816518b215ea015c5510056043c719402b86be00ac37288be9a0305d40bb88bf18b317140e7819b179906ae1e681aa97e30d3c38783ed169a2fbe5418b13086e09bc6bf43cd87be0a9c58588ac854f0a9c179c89511220d3c38783ed15060f0c1798436854f0f346468be30e1e0fb45a68a831792305c5898c290e7e086c13088170bf60a9a5f1c8e7103e23b4458832f15d626a421b821b1a1506ae0d5884b125e255c4568bb3928219c43db897496f7086c2fd826f04c20a9e72e878a835706ac291857b02820a9c5bd80e902ea041c08685510aad2dee0d582a70a4615ec0a08b7b1a020f9421984370872227c44c8813112a0d3c3878eb896f70a9c291857b02821b343658bb301ce061c2198895166f0d3c38783ed078910ce21983cd84de040c1bb42a78e0a148c2bd81410d9a2cdc36586c714c60a9c0ba8107021a15446f1846b09b217c42b242a78d9a1b240a083cd0d961b1c36681410e0a0a9c6f1817b1a96019c06181cb14e6065c2358564854f1b2c36386cd07220a9c40387f71006117c3e187eb134319b43dbc47704e22dea153c6c70d9a148c0038d4b04fe2fd20d5c5230af605040d580e902ea041c0868551054e155e58988e88aa31c146db42a78e0a0d7c581871b1bc60a9c62241ab8aae05dc291857b02821c143db8be30c520d841538d0107ca06ac37185510cb619fc39e86bb0e1e268444a41ab80261c640d5805497c7148c2bd814117c60d8c28f80e7033200525f1c7b717671d1c219801b11d209bc5414747912a0d3c3a344339d6a10cc35f834f11d623dc1388bee88670dc41b789a101e209c438783ed169a210c4a78927086610da5bec71900191ede2ab81770a4615ec0a0835f0e362df43db8629079b09fc1e64b7b8c622b245f186210c462fc2564c47716f62b225bec35f16f91ede38d835f0e0a1edc6468c5906a20d4c77086c1188a1fdc02783af07ca10dc21c8a69017a08242fd8bb308f214a2770c0071a9602340ea85bd0019316638d835f0a4626a41b7825d0ffa001c5fa8d4a8f6f1c6c1af8803000e352c04681d50b7a30822abc5230af60504382802b06961b841b1836106be1d1c6468557105a244c49988eb06e20dbc5a68c170f6d155e291857b0ce2268438783ed0e7e10e42e385fd0402155c2b249a1934223da3a3c89f1132204c44a88030e1e0fb400d874706e100ae3828de31d4e0eac1d4817b05520a9c62c842b013e07d40154c59883a1c6c0568067018631646224edf892e3b6e1da82a30e0a19d432b86df07563ace6f88eb2922f259c48b888a9daf2294451891710e13b565a684371d732c4c54180f1020610ca753c169158139e6083810d104d38ee66083d09c67041c086882e9bab14645d64c59832e072a06cc0d906a2040c62c4d7f81e210ca1e6c2a704b634041e680549a972e5453180ac97eb019c0468e3a972b1c14154841b075d015602a81ce966f05dc560c22d13f91d1628f814701ce29cc6fd46b586c6147c0a38e7901cd181e3148ea6805f00bc01e84c68b07181c70886eb0dde23842c1886d0dce2cdc517896112e61ad42b8893f08ee19ac6a58277118d1ad630386eb0dce38442c1886d0dde238459b8ac10d6a1d143a4c0e906e11d161da81410e920604025807100ee1d1474f4a2f876a05042b58d93093201dc4f1818102221d8c5178810966f1bac30386b517ea22aa357c32f118d181e37785830dce181c6ea86af166e2d9442a8893103a04fe2b785e10d1219d43af89d915da26143a986d9064204fc0564b378dce181c3578b37172a0a8c5764b95966e1abc30386ed0b061b9c43383b505461a2433a875f1056261436f8e26966f1abc6ea86070dda160c42888a5028217842b78e328aaf122c2ab84ad00a605ea537c4ab14de0182357c6070dde1b9c3578b650d121d647648c008d6320e40038b948d5f181c38b8d7f0d62181c3738b3702823b542138ed7076a0a8c50183ab0dbe1b343708361150a3b6476d86af1d7220e2357c3b50c0e107c21383e51dbe3b8475c845f0f861fac35788e89dc30ed44178eb9800e3ae276fc95d127625b423b8d4b1dbb09dc4614edb8cba3a1a76cc1410ad6364c674846a9daf181c59b8dd50dce1a243ac8ec918412cde6ea86070dda2cdc45246b18c0e1c5c2c186b11afe2162358c58310d2202c42d88610c0e3b541f2841f10ae1ac443286af8d5e1ad41b881030e8f03c421b843908660dba358c5830c0e3b5420f885707ca375442888690dda219c405885b10c21ac435786b50dce1d1c42f886b0cd60dc41e2843708720dbc70780d781ae10ca76acd690c0d3b0e00680171d8538ce4f586d913b1375635a8c9f96d60dba56ec5e71d5929e62cf8600942f26a445947718b3e1dc245bc10d00ce19be116817c8c0f1bb437485830dce2b74437896b0c0e327c45646078dd2160c43786ed12d619bc53c86e90b0621bc376896b15ba050442686e71dae26bc15489750cda09c46a584710c0e258c23b8941116e125436e86e10cb6) (ReplayFast.packedGroup 6 0xc6c15641cb87be00d40e5819b001920ae191882a9aa3173462f4b3d914a302444a47f1886e10e4197821310e51ac62d48d9e812f24242e682a30e0a360435c870f0a962cf4472402b8fe2242c488802b076a1ac4484809711ca1c3c6c04097812e00aa358c3b505461c140a08a030aa21ac23f8c02b076a0a8c38287f1108235444448a211dbe05042b58b0312ba266c47a4d518fe221040158a211dbe0ed4151814114063b442a883e5003210e4086806b1a411fc601587f11442125c6a8884d1db5354638282a3076a35441098b4d08720f941d3835f1dc9354651083b502a61fc42bd8523012e35442e68c09103e23dc47588e70cd6360435d86b70d720dc41b78e0f0a96099c06a81049b0317341518705148e1cec1f2867f074e1b7c4154d519076247c4798967069e1c3c1f68a8316260f141338c85804a3aea510c3b505461c1403b8677144a0b7412e832706de10dc1a58ac48fe30ed4151870502823b441d583e5086e0c9c33a8db8812f0ed4151870506be2c0c6f18eb280570de40a9802b120623f44118911112e242c04b887903b231c469689070ad615dc48489010b9a19c433d87c1040a168c26f86030fb61c2c60c8a4703ca153c24f8a7512191f060ec8c71016239043bc467b842237da058c1d90d761ae41b88c850a961e5c68440978056242c4888897104623f4481837902a606b405889070ad615dc48489010b9a025c30084df0c0613f43c6854b0f82079433d8a468f833b9c3cb879b0f221e3c720870d0b611e36360851506e20dbc1378261020919ee35d89a91b01025e33885cd104623f4481867b012e076c6a88c2a812f2dd404b8e41043a1aec35c87a506e20dbc2a580d51c61134e3f888010b62134c342467b817a0174160827112190d762e281cf01bb066c5e940b18056242c488889711fa240c31b837902a60374058849d0ae224242e68e9718be12443e687d514421e743e0870b1832291c720867b03ca100c1ae8130816300ac058889686db2404338808281bb242c488863706f2054c058849d0ae224242e6850d1d2e317c24881db0f9a1f543c6879d1a1204c461f89ed000203741b684808163242c480867111fa208c48180838f6e2432015c02b12e2252c491883f114e02c44ae8577191a020c44481d918e23b866ae843d087235fe19a8c0a9abb080c107877898e338c449a41d986a63572041c971114e323441f894b02a606b404188f5069e1c3c1f68b4d03b21f4e21b80bd16e5020e08788a70fa608041ef85c5010502c64b888a701622224573c10106ee0a66138896c8163229c6468523107e252c31b837902a60a642bd8965093a02c421e8439066a0fdc6058be70f323b9c59c40b1835a323441f8923129618dc0a98ae716e60cd4058843707ca0fb447a835f0e360f7c1e888c305c209a417b4299835a229c41f892312960de40a985430ae224ec14c87d395d6230a14cc671191a2b9c5b9833500ba02fc63882bf095a0a6424987d30f5d2b9e64683f703be30ac3a08a690e160dc41b7868501e238c43fd4a218c02137c2d087c6805700ac2bb8571093a18dc1bc81531afe28844478d2d12c528867748ed7191a28844ad8943106e22142e68213087a137c301833515cd28867748d2d1442221a6bfc02b0aee3b844568d7f12c6255c497884b093a0de40a9820904362324776cab7065e09a44d4843706ee0d441a9840702062c94186877f00c60ae2770c5771dc2228c0d5835f1dd70f7c62c88be9dc33ba42b8849d0c6e0de40a98ee1114a28862e68e9718be12445108ee69dd30fdc6664ee79a1204c406e83709dc332342b88cb9093a18dc773843d08720cd41fb8ee09dcf323465c849d0412086c770cbe71cca3a5e2e68cf89ccb247c7324be789d22f9a732c94711821de41348e65135133d62318df3123d32e60228049167220ea299c5cd148e37cc5ac85ff0e161c3424884dd197113c630084df0b421f1c3858c19148e19ec1fb8cf50d8500ae299802b07c61c140a9835f1c2e3a5c278889f1132204c4488871042610f421c833318162d2c49ac93506dd13c6725832f04d226a421e837706a20d4c109887f10f6203c33884f10209385e2918d2d186b15ec43f888f10e221ec407888110e60504197826913522bac21b89c506a20d4c10d8c0b00b21dca299c02b0a663ae461a88ad112a3b844384c359dce212c4978957111e23ec62a8a83186a2c4c57183eb1c2d3b9e0d5856b1dc6084c5a68ee5904223da771c887181221da770c3ed18a93ae6696888f10e221ec407888117e221da299c02b0e0a0d7c29942638b522b3c56480ef01fe098c3b945338a663a5e456888f042635fe57588c88a671c6c6bf8e970ad61b9424b85330e5e1a7c34a86550ca20a1430e8eb91cda22a444e866b0c5d3ae67258eb516d60cbc15d45338dca16e429986e309b6003400b801508dd392e4398817116a22ec1098e6d1c953a5e4518db7910a084c57588be9aff34b443f887119ff21ec40788810ce21edc44541ab9b6e228a015c1ab00560f7c5f1cb0b1dc222b2585cb0b1b6e15ac5f18c1391823024458402b835635fc45689410ce200ac47d8ab71b0100ae4b186e51d2e171445687050e3600ac67f832f04d21a5460989749aff35fc0d58eb91dc3228c44a856b1812229275ccd7f1b022f8e55b89a911d6)))) (q (q (q (ReplayFast.packedGroup 6 0x308c4754efd91f2308e3878c22834f31ec3008c7d040205ec03587c311d20fb40d34def82821c1c1da8de307520eac753874505360c840bd806b00e211b46f780ac9df7123474b4ef18bf610e25fec35f16062ff41d4428b8e360d7c1454edf8f6e2312738c0bf16e9394e3cc8ee69b6f351c1604d0d88c6119448f85cd0a912c2e3cb8ee6834f37e430085ff0e7e1d0410484f90d0633c2041c02b06f2054c0d389031046244444b890b121e199c0418879161624242e686b1120e15dc480848d1b5a19ec2a785490d061ae428a8a4703ca1e3c677c79b02612c2e43c890b0ad615c448389010f4b2b444864083834e242c48888970056243c333882311fa240c0a980831212173410e89070aee043c37285c5120212346d6854f0b92152472986810d06142c35c853f148e11c40f28d0d0951087648589110b9a06b444b890f06f2317c10e88b304ab242c2d085a70cce208c47e890304d2243464d89df0fb611fc2938cee843b2b8430085ff1932342405f87990f4a0872041c90b112e208c47e89030ad615c448380831201069e0158efb034e050408f802b04aa2c2c425892f12ae22b44bb896b111e34b40ec8ae312c60cd41968577128231c424687790b9e153a585c255034e050408f802b161622ac4528ed70b9a15dc69b889c96170de401581a7028209540a98efd1b6d095601583791616212c4ab825511592c2e0d3813d0282047c58588a5167a173462f8d0a961739c40d3814100560de41af8b0a9ce3069c0a0811f00560de40a98ef10af6127462782e18e360f7c7758edf07ca0f441708e711e0f354446041a78056069c77dc9711296248c41f88a71df62224770c1d918e232347704efb92e2229c4b786671bef20fc4a58153035a230c643c32f179209a45758c8d07ee0b0405bc0b716e50a2e13e8df6834f069c1bc884b12ae22b4015825592ee2324333832f156e2f241348aeb0576082410d828b080d070612a8df6834f00ac1bc81a703820d7c59e8b0b82a6313c2918577161507060d3802b03823bec455889f1132204c43888a51dae084c2e68577168a227433d8dad1dd210e44bc84df0d02321a77dc1c1034e00ac1bc81531df63bf62918577168a3bf2782c88d1e07123443f4f019076251c48f88870426076457184391aff31c46bf4efd8fe20fdc77c85cd1dfa3bfe02280490a9d3bf677e832f04d226a4571837705820d441a9887b1c353bf62e688b510e622e445d867b0f813be64438ef911813bee1bc8db69ddf13a4231850d0b9a291c3a0870b0e1a1a0c7778ef29b6f3bdc6db4ef984262baa77bcef50b9a32e474b8c5f09d234b44468b6b10e53bd64438d2d12b507060d3802b06f2054c0e085771de222ac44f8813113a2294448848d0b9a2dac2a74ef18aee148c58582a78b8a043c38d83df1de20f941534ef199ea0e442e68a471be61d04385870d1de608047784ef389d210ec26f8747065a123426a4ef187be073c0cd8bc9179907060d381c1167a00ac1bc8153189f313c6094eef8412086c75c4b7b9076251c4ad896911e61c3c5418c17169a2c4c39f8dd716f5313e62788f911da2d8c479881f1c2f23c45b58c5e8383069c2bd849d00560de40a981c104fa0f9470b8edf9dbe3baa13ec71b04fa292a76fccb919ea0e445238df30b9a1434385870d09d2317c3a382090436323475cccf10f1e30fc3cd8d088383069c015837902a6070470bc8ab113e204c4518d11914a14342e6854b11222dae7748ee70f361e6427a8b6a986b0ccc21e4b6b9dd21d0421c868304361e3a0e0c71b07be298c0d3857b093a00ac0e08bf5055a1a941d283e519ea0e445b585cd148e37cc0bd870b0e1a13a4100874697eb106c1d2831b07a12dae083810d17921ff23a3c43b09be180c19a876c8d4b012c6884391979223020e0c1a702ee05d4015857b03821c6c1ef82a787a20b84525819b1ce22f320e5cc7d07ee17345708c5f0c02342410d87991815070638d83df14c60f9420d81c107222f243fe8007015a023459d81c5864e10da0e0c50b179222ec46088b5117e231c40b85cd0cce317c39f87410a921adc341863b118a2dac391863108fa0af415d8c99017233c20d3c1cb034e15ac38383a907ca07043f888a31a5a21c20e0c707034e0eac01583a906420ab4710856b0382228c1e682a70e3609f41eb41c18e0e069c1d5802b07520c847108571168a0a9c3838ea707560ea419082851bc615c424c871b07be298c1eb80ad14e61594365874702e607040e2872f0d4e1a94068474782f6014c5b582bc834f069c0e5c35f054d069e0bb81750ad6069c4518d2d10e23ae42b581a7114615c46968871079a05d401584990e8a05dc401874716fa1c1c5318df70836072c5fa41a78ae215ac38381a7186a084c5758e17117d30d62b8856b0e0e30d20d3c1a702ee05d475cc055054d09561d7825507a101561ef805504fb066c00b41a782ea00ac2b8856b04fa069c4c8c99118aa0fb475c88f093233ae444241a789321d14383871b0fe20f941d782ad014e0c6c1ec8a731322069a75dc3e50fe13ace4048d2d105d09f60ba802b0ae205dc2b5827d054d2f8e2de81ce854f15c41538be284fb12643a28b450e0e1c6c1ef8a631bee106c13e8bf508be1fac3e1882f0fee1edc4034bf5800e2fd4056427d839609f26fbc3af07a2) (ReplayFast.packedGroup 6 0x302c6d6c33311812e0e48f883b126a097416a8285053618fc4138627170514c629888471256254c49f8969111a084c0ec843d0a963ba421c867b0d820fd4605809b06e20dbc3dc80fd1b7a0cda298cd0d138e3bfc2a5854f0d72144c2748f050e7e1cec6eb821307ee1a0421e860309be14c24e3c939110e084c33d8ee908720fd475f46a78d4e2d8c27585cd1076247c06b46a79dfa1a9c39f83ed11d634dc47946a78d721c3c2a588f28d3f1714372871b07be271c0e786a70d3e066c00689f2937b069c041802b137a15c42bb895b12c2250c41b891b0b9a30244788dad110a084c2d1843d0872180c26f8ee914cb0fd40608cf114ca27226d6c3b514820f7c52489db1e2238cc14d8b2a937b069c041802b137a36b42e685cb09d60ed478c89691076247c49c88870cca084c0ec843907ca0fd439c83a5050a18fc35f862506e22fa407e86050b562ae26d6c9bd0b9a13ac2e3802b0932069c0418dad0af620ec48f8d3916c6035e1a7837106de00941a783ed0e1e0f145a680d7086d36b61da87070ad6159450986e11c6637ba4dec1a7010600ac4de88471256254c4b0893f1dfa34e444682130cf610f4774843918160fd449a809b0f72355c4b94d39876a043c7888dd0937b069c041802b1e1e3c642bd8d0d137a3b8c62a8ee90426168c1f683f51886180c26f88eb11e6207c5d284fd1a7236b24dec3b5148204dc4de80e902221f9c1f28a01074a1fdc4138285091a19946a247e794d20dc209bcd0d06f2054c00780d3176204dc10080ad188602bc30184df08720fdc1fa8ebf1dfe1df460587e70f3213fc0988d369d7f137c621883b110e33c43be85a30e761a043ef49bd86be1b941da81531a1a3c5c1f283f707ea280474d83a90da626f400d806b02f6080462186010c06137c2cf853f08e200f475f8eff1e26090c0f881eb106a003278dcee70a953c4e15880af019a1e2416f877f0fc219740308f1309fd3afe41d8939110e259c27e81d91d7e277a4dec8ff1012167c4de4f17876a3acc1da8a41009601ac03880ad083a28043fb8f17104d3c662b5888504262d3421c8f1591e20f944aa4f0f805612640d38083076a3c3c2bd86e5021e17147888dd11e2a0d8c4eb819114a60f9439f870f11d63c5c4794f15876a043c7888f1502f608041108b4d14a623ac47983e51e2f12346f94f15876a014c025806b11fe280450983e50da61cfc29f870f08e223ac4798ba51e27123425548ff88da23fa6e8c6e514821c6c1ef89c7149202b4353869f1ba13c46038822d02f53c3e1da87070ad6284c7198def06be308c47849e184423af23a2c10d1bdd1c8e1b18744834f1c8c08f81a70ae2148c4f08d511de9278604183b5034e01dc391804d027204f42b8811f02d23b541d083a30d9e1b5478785cd1e1623cc4f08a829e1f317c7878f0b9496066c5e54ef79aa225a276acd0d19723c2c27585cd1dee23cc38783ed069e3b5277bc5cd076a380c77b80ac9e170ed478580ad18be380c787cc2311e53c2e62f8ef780ee19e44fd8b3b14620b7c01a88269d4f2904545c41d15151c8e0d3857100560de40a987231c77148c77b4dd3818210ea391c7230106069c2b8802b06f2054c6e983e507da38ec47c881f11e623b45b1850d0a962dac4584e3b876a38ec1d24dd3834e15c40158dd312d217345348dae9ba7020c0d38077076a374c0bd80e9020e043475386790aae07145184ea781060ed40d380771ba605ec086810701d21c8c2b88a4107be292471d8ea70b9a3c2c4134e3b87be1b3c36a839f1c753c2e0088a8a9d4f29a41b989e184ba27826e9c7230106069c03b8571076a054c116822114a60e7c6ed86791ba5376e1bc8a41015a003c0038011008220cc41385cd0a1a152c5b587fc8e47069c2b88523010600ac391835f1bb63bd42e689bf1dc5376e1af836106c6020c03b83b51bb605ec074810d0aad376e0418077076a08b41108a530cf2376a529ce9b14a60e926edc35f072e374e215831705b91c8e2b8849b00ee148c1da82b102a6378c1d483ab05360c843918ef518ea17346e9817b01d226fc771841d015a27b423886791bb5374e1d483e50b9a14341bc820113fa180405785a90b9a21ec40788810a961cfc3a0843b09be2dac385870d0d06374c19b472387520f942b88ea702f603a4083810d104e204428688070a56197c39182770ff9069e291857b02821c1c01580831e16069c0748f1106be3c3c1f68d2d10ed3c46291802b01063c2c1da81a701d215ec0a0870707520f94787c4991e1e127c295852d0b5211dc445449f8a161ae46378564834f00ac0418f0b0a4615ec0a0870709320ed424f86e106c60d841af85650b8e069c2d4880910ee01ac1f68eb39a4210e25edc73d1bae1a045ed449f81060ed4291857b02821c1c1d5829b050a00ac24c87451e163acc035817b040227f40578c75093e3c3e696887e98eb34b4446449f8cca127c2d486611115127e30086050b8e172c2e884f90aca142c294849f08ee190432186250d0631d2785c5230af6050424c83b51e163c360748107021a3c341b0835f0aad3c363838de307520eac14d846d09b2155c2b2841d0be13c2e291857b02821c1c24c8def0dc20d8c1b0835f0aca171c7858c2311d13c2e1da8f09800e01ac0bd8201045a0884056829f18ee0e920d3cefd034e)) (q (ReplayFast.packedGroup 6 0x2ce177802b0c6e01f4391806d055a286c13f87070d6a050412d80b285df00ac31b807d0e4601b41568a1b083a02ca156c6e10ec62b5a059c6370e0e050402982ad075e0a1473680b284b7029c025870707160e3c0fe855f0dba11b4177825a855b029c1af841d075e09f41564a7d865e09a415c4a1b805618dc03e87230e0e1ad473681648e4700ac0a0817d040239b43918b2d11511c8e5758b2d1189059603681410e0e00ac58d86a50ec611ac15283af07ca106c5418895179222c2059ca830166225433188f681672a0c15e889481070f94145407d82821c1c24c8ad71636157437080a7013e0884205817d075e36cc03e402b816624444b8802b01061c8c4b58977076a05944b185771282286c4de810f022204244478805042631dc5004a1b92ee258c2bb8941091a19941da811f027a05ac2a686c10d7a19041428a1b109a3c4a50dc25d06dd26f624685c90cca24bc42583b506f2054c4de888f0426076421c83e5074a0a1432086bf0d7a189c1b885490a9a03f42e78a7c937b12344b1884d12ae24bc4258153035a1f4c4de805311f612ac2568a83162613740148a1b146b145406a854c94372ae408282470c810596059891112e200ac0418723093621341da85231a5a15ec4478a1b01d2059408681071626201447d829b1d4e280250dc07712220ed43e9813d14360e8c51a4ced8cf227ec5184a35909a1a7e33c869e9437244403b87d302720ed450d88050fba0f9421b83271469286e4268679073704f403b83b513f60b7416f839d073600bc2828a2c8fa70ed4788817b040208843e947238ad615c44b1849912e205041da8d2d111e3c341da87070282284c42687231e2220140358f0f02f6029c10087d398ee294a3a2c10710211a7e4fd82dc834f07bc704842a8167069c485883f1246252c015896f01060ed41bc8745023e050409c813d02ca05a40b589650d3e15dc4ae850d18be174c2ea87d3111204040ec8b1306e20ddc50d86bb06a200a46eb8773176a1e7c6ae818f087a02cc0da47d3921620fc4a58153035a33b447a870f07da2d346eb87d299db1eac32f896c8f570d7c0d6890b108220fc4a583b506f2054c3d580190536230c3e583e50fba1b3c6768f1393f60b52676c25107be0f423e5c439086e02f41958b728f5706b441f89230562006c3d583f50e721cdc4b6861f0d8618fc1a8835319091eae41f894b087210dc05e8b7312da187c6b7469f92ca242c420883f12460ac449d857b0cca12342a686bd0c820a144fd82d504ba2a0c6a288f50d3e22223a2c83f1246252c4b782b106f21d144b28f1301d22c4c47a8ced093a15dc50d895d0a1a14ac61f8a8b1a6e22240ec85a506e20ddc35d86bf06a200a46eb87730ef61dbc3ed87cb0f561a0424082950cbe18fa69bc10d1a6d2a2e1da8a4110820a6c5458a0099db3c4c0b98965107e248c1da82b106f224ec2bd8665091a043c08881091d1a222400c8d0f1a8a0a6c67684369e272594420883f1246252c1da8f130aee01dc4ae817b0a1a08045a688f5148237bc4448101163210e421e8a1b06e20ddc61f85a507ca0c9c01486bf14f609741d282df0fb60a1432e86810c7d37be7888dee9e27259441f892312960ed41588379127615ec332848d131a22240ec8e8d0ba617546a28d0f087210dc100820f02f6014c25684ab09ba00a455c86411ade38ce1238bb49a1f0f9439c8d0f074935160ec837706de03f435d86bf06a2375c3208c858ede1eac14a498d8a46210441f892302a606b44de88f50e1e0fb41a78a83078a2c4c1e1824919091d16420883f129625bc1da87070ad615c4509895d093224ec332898d01d22c4c47a835f1482255420e80ad07ca02bc24f852b0a5a30fc23c8745111207642d28439086e0dc455c82031ade0d445da47458e8a34de0838018931b0ed43838a130e460064035817b04022d3447a8c7712a925461428aee8a5f19944c641a781060ed401581a7104a14bc2e385cd12121c1c0a0856b0ae2284c48384990aca37ec370850b08da1d144a8452f834e00ac487852f023e05044848d45120e15dc69b89009a8b317c484452f834e00ac4878083076a351443c852f121238cc4838577120219942468e8d8a921ae435e873f1d1a1902719c6b1121114be2b5852f120d35160d388250056243c04183b51c66241c2b58577137a242448088e50cca12345fd83e5074a0a146a24e33834e020c1da85230a5e24242bd80770da20f9450083a5053e20947878839020e38ca368c077104a0ed45fd88e514820f7c33c8f0f149227ec4f9452f8056243c411890301060ed438385711426240436883e512aa3a6c1d283a911ca0a7c1b1870f182e0fec41c873b0d023c3c43c85a9020219ec2974f0f80d60434719cf1102f637be11080ac8da300ac2b884990e0e020c39f849f0e1e2394368895190f216a44a846d1876a1c1c1af8de31482255420e80ad14263c443a286d0937b0ed40878f11148226f420e80ac9ba31a0460c49bd86be0ed478883a514a60ea40c986cf19820f620d3c1a701060ed401589bd023e01340a08139027a05940b4816b1ba215dc4ad85cd0a96302435c88f10e7e0d7c1f2867913f60b7c16e8a31074620bc516803516753746158857b0d4e1a7c29884eb0b9a25a441d8939110e199410981d915c60c9c21c87391706) (ReplayFast.packedGroup 6 0x211c49589531dc10a9e24a8ad9039501561af807d005601542e682a7111a1c141778872854f0a9c02a42ef8e4626a408f8ce2854f0d7c2a182a70b9a3bfc1bc81531dd63a5c53884e91dd23234773879b1a4e1e3a12dc6711dbd01561af807d0056015444688870e0a05043918872839705041af8a8516e229cc033c40b07a50156015805100ce20ec02a406785de19b44b3405592b623041c88aeb07ee0fd410d8e6480a30f7c1af871b14c61c1c0a086b503962c6c5ca8051015a08b40be806700aa11aa03ec07d114e199c461899d12d909660ec8c7082c716a4570408389be25e44e4406d8e0e050467d8c4b030201b424c407d896a096403e80830056058c074810f0222096c77187f11679096e38381410a2e0ab468383a882c7096403e85230c6e00ac37281631825096603e825b02120444087808304b21e343e0889f1132204c1c547c184b601f42918a8e8f1b3be445242598e361b941af87070282145c5818de3188a0964637425b8056020c1af8c4b00fa096c44f889910262fbc452838b94ca21c2177cd2f08e235544b3425b81060d7c0158c4b00fa148c153835f18963c042e68eff1a1a096c1098c4314c9096e333835f189634341bc8153138a1f0203ec25b16f601f212dc02b0c6e020c12d807d05de228c3338db30f1a2212177c02b0c6e020c12d807d06f232e40a982ef113e3442177c0e902a602cc43188c084b70d7c383814119f6378c5fe8b0307521264009800b054a107405686a5199501f6041825b035618dc015837902a60e2c03e8b3d01660bba03ec707028201f467d8c4b030201b6036876284b7020c015835f1896096c6d9c1ad1a5a3bd44a188371236299212dc35f04b6228c6bfceeb1109096e015808304b5313e1af818102fe2fd406480ac84b70d7c625871b04b621c445283df14c6173474b8c5f091a047c44e818117ea1a9212dc35f18960de40a986670166096c0c280531d11312e3838141030205fc06489fc943717342a540b18b9a1ae4385870d0162152c3ed85ab1931020e04184b5912e2fcc4864163828212d2041c16316f6020a145cb131435020e0b1808300560a2c0a08c13967a199c0d58c1302a606b412a8ab711ce2712145c163010618dc015828b11461b9425a8b3c8517058c04186370056199c14581ab0dca095425a8c139dc6084c5a688ed103e239c53288f2896b1c1c4e085170932157c29d853d0b1e12d42f881f102f909565288c1282c70d7c0418255113e226440988a31896058c0878111021221c4401821314ca22943838517189e31be38d86e50dc5313e12c8c77075d312e04182551146204c44c889f0c6e00ac625887114ca22940a086e5189d299610985cd087a3ba421c860309be25e45324c4f8e0e270428b84991912157c2c78c209897020c12a88a300562fba620c0c10c052fbe37285c51d0614ea12ac08304aa2a3e333878d01d20ddc1348925042610e41b888bb087a22d440b83531afd1fc6109843906ee199c1b886bb0d7e0d4c6148ae3066a0acc320804908c638c4605478d82a606b4087891b138a22fa12ac08302a61fc40a08255023e3c0468685cd1dfe153c2a584e90d72144c28a8c190d021e34638821309be1f6a4e2c32f04d226a4160837706a20d4c0218e1a8fe3271401586670516392a3e0cef910e61fc440b88bb116a173410983f70f820cd421e49c581060952145c32f04d22bac14582c08e470cbc1348aeb138a0a2e1008a8e83970f7c1af871b14c61c1c03e8b1b051601440e5425586be00ac775835f14a20a9a041c0830e46225c07488b304d2095457a4bdb87ca09f2391c0830e462dee0748b13112a286e43188b08e47020c074835f0e4634b4438810d020e200c13e8991843a0f9439f8ef115e51c8e04180e91a5a1c8c3e4c86310e51c8e0a9837901660d7c041816301d200ac3918e7904fa0f941c847238e0e30e431b828b07ca107420d8bc91636014405680af102e087439f85c717b6157c2858c3e843b1aec73683728107020c10e811f02823544484421d8106225c10e83cd91ca2adc459421d810618dc0a983cd043a19be6968878843b19bc10e89088cdf1c1c14543cd80560f941c983cd10f204042d486b10a56242428586b918de157a1e6c8250c6e00ac0e5807d12023bec48441c186be0702145c3df05150e3e1a78bef0871072e20e841b015a1a94337408381063a5c27485cd18be3bfc1bc815316d62244059ce9709d2173462f8eff0a8634342868eef07ee0fd40e580b30b4e16841c78d471d7237444e4438f8b42169c333848d09d2173416082bf04e209bc31d873b0e162fac3ed879d0f92342462042e19ba6180a059c3f7066a394c60540838a4618dc05988a5128e20ec48f86670106047c17089390f6e259a170cef505de0d7c1bc8153093a0b82041c523114a0bbc77a835f0e36020c1c98f0a85df2dec1f688f284b7080457588c08107148c77a8153079a3bd44528379189e020c1c841658b96312a059c1410e0e18dc0598d2d07160e3c0b2887106be107405383af05de0a1424586410d7e26a4439416582821c1c01586b51a5a21c40b2817d0402096a0b2cd2d0c6e0504383802b163612644928164871f34b433388708717148c4c842ef82821c1c291802b15ae2b642ae86e114e6102c1d78e2107b2264212dcaeb10e5))) (q (q (ReplayFast.packedGroup 6 0xf9427b87dd0752131409c8a26826f197c30f8077076a343445b85cd03963bfc2748a650d6a0d7c70187c1026e04f433c89fb0736235e5188a08916f34341da89471076221c77480d704262b8c47984391ade0d7c1f283a7145a0a14057863f0e723afa401cef50b9a09f432f81cb1dfe34342748a65110a1ad462f835f023e1f060c183a9040231da3c6c051076a0a2c0a0802b04aa01dc0c181a7050a0e2c509878d00fa122c325c27d0a63187c32f8640834f2c0c0d383a48517014412a8077076a10cc0158403096a0a2c08785c51a5e14ec5db84830dc21464153c01718890a2e24d83b500ee100c12d85cd18120a2c4788c5f023e284c0c0810d11d10a2e1da807706be380c38d83df14c602b466a810d0cf227ba12dc3b500ee100c4ad838f06be380c38d83df14c602b4116864b030509561c58051076a10cc015849900fa096c12a85311dc60a9c1f6882084b701441da838b0056126403e84330516043c2e2825b0a1614ea12dc02b1a5e11c4028837902a61a9c2e6854b0a92302408f84e91a72096c77e46a792d2230413b89de85170ed4353838f0b9a302477e88eb174a0a2a353c3b506be380c38d83df14c602b4038822d080606140c180e9021a047c62287dd07ca1a9c2e68cde8d4f24e44b4895b1182199423b827715990e2e028838b0d4e1f043f8c973129e210c493888b14ca259a3e0c077076a0504509888b0f1a34b44af478d8282145c4f18ed88d4f01441da84330056126403e82550a62302447b4531876a0ac41af85cd0a62047c1d483e51be631547824255876a24e44b489471076247c443866515c6084c0ec832701ae23cc21c89c706be0f9439c8a2d075202bc03881391706302a10ecef5043a0d7c77182a71a5a095210ec5cd0a62047c1d4821d0cdf0f9462a438b80a20ed4219802b071601dc201894f1086249c25a80d711ee0d7c701871b07be298c0568cd5045a043c0c1895f0c97047c76a44b5876a0504036807d142604342354433809a013c05180a51d362c0c21544038272041c0c043cd8b9a3024476881f1c2e22c21c7c9471076247c06b88f2871701441da802b093201f44b38973127a1734177c665051712340e5425b903e22c45b586a6843b22147828e968397235c74641ab8a161522058c505099501f60a08cfa80a3014448588a7107e248c4a581531dc2230c48588a7107e252c5dd8c8680ab14ec2dc8bd280a3014403e889700aa0f3448781ab10f20efc41188fd120600ac1bc81530396242445985cd04b226a405887bd0d8229a4720840303ab07942a541cb8dca1c140a08517195e12d42af8901083a19c42f8890d0b7209c45c641ab8056043c37285c50a7605f628c8bd280ab014444b890700aa0f32039cd47057d0156028866f0e360d7c028882500fa243c01583df00aa24242e68c5f023e352c45b807301d2041c41c8e6307ca08745234073845a317c08f817d00e6030c48081d50b3e0bba02ac71b07be225c41188fd1206072c1b6405180aa01f445580510356228c0878111021221c4401821306c231dc73141ab80aa204c44c889f00fa22ac02880e91a5a035c4388895021a041c1af88031322398a02ac05504b601440748153162606ac476881f11ce043c7708ee280ab096c028807d00560154087828b0716173477f8d0d071e084c325438f82120444087835f10123aec731438b8716221a145c8471256254c770888c80ab096c02880e900fa0154145840b11090a2e6bd891684fb31d44b04055821a041c02a8107021a0d7c0748d7b100e231473183e5179101561af881117b6015212dc05100fa00ac2a187070282096c08781110212270428b82ad08d609f414582a798aa1ad2145c3e507da398c47c427d98de18a41c5888c84b70144074828b06be150c03e802b04b60e2c6bf425b80a203a403e8c3904b6150c015838b101e22046468d2706e23ba4689837684b71c6c1af81410e0e0144074807d0056043408383df14c62c6c235827d07ca01541538c39043a2f2461488b9102e096a02acbc9118d014602a8051114a1734409889f00560de40a9838f0dca2fbc43882130c0618047748439087a03042cf83f50f1e14ec3cd850b1e350e3e02a8051114a2cf438d835f0b9a226444f807d115600ac1bc815311463b5c74b850d14e20f7c08f8a63172a0e3c44e84910d4a1f343ea817d0f3a0804278438f8b9a29c44098899113e0bbc2d385a1115211dc33589ed01e2040c648863104ce1dbc7748b0a85df14345bb8b5880a3015403e88ab1026226444f80d7112a00ac0288871042634b421c88a307ca12d212ac3ed11e1015602a82550426315421e8ee9191a0fb419a88ed103e239c12c877884ab015435a8055086600ac0a981ab04aa1b942e28ab7135214ec5b188f306961b4c17741ab835632e468683791dd23234693878d0e1e0fb4614838e8f1b32e44768b6311e61e3c53887238f363b9a219c02b14a210ca35ac87710f6203c44080d6886701540d58055005601f439186e115ae1ad424a84328e470154383802b02821c8c4588817117622d45f846b5908e24ac4a98bf111f1015603e8055042600ac1c585430b9a3bfc686864b98863b821c5c2131a5a10e41f2838b081612d44a3883b123e3b8225ac70506be05041d789c10a2e192c637440b928620dc48d8ee08717) (ReplayFast.packedGroup 6 0x2504332848d0a922ce425685cf023e17e427e852b01d234240bf879b1bde0bfc3c741a780a200ac03e891112e234b4447813712d614344bb81a7043b03a44648d7d12e9069e1da884d0fa606146b9811f040208b42a680ad091a0a7c4a0867905ba0c9c21e407d80a224444b888ad12ae24bc425837902a601f424e88c915d6349c1048eec80fb255c497884b17650146028802b00fa069c42081cb04f60a8c382890b076a25b410e8201096a061210ecb4d0872087447a427b85461c1442083b500d601c413d8139027a0064056828b0fb909ee382855107560d8c00c41a780fa0e2c444896f1216210441f8923129601441da82b100560de413d895d0dca0e8c4b2849b0a6224ec13e8077076a06044f180e90222069c00c453183b20de4332848d05de35142e9853100a612ac25684dd00522ae431e86410d0234ea298c2ef091a1994298811f0a9a33ac360873906e2332421c45319a1e0f3654d818287470ed4383814100da145c50981091db109ee0ec810116320dc41bb85ad0b4a1aec35f86c106a2375c2968029164a1dec0028a7b0f521f7c3d78d5d0d020a5421e84390c7e302c32f833304f50e2e03e802b00a204dc4b281ad12de242c420883f12960ed40a9838b0dca043c4c68b0f1186047c370850b0da6152c2a685d5091a1f2c49d83e519aa28b21c5c02b00a204dc03e896512de2574286838b0baa0f344b6865f074612d607484339dba0dda1d1c90b00ee0e8c09e83b5080606143d58201169a23d21e6c02b00a201f44ae850d12761994246854d023e0e8c02984ab08ee25b21d1c841076a06040c180e91a6e08b41108b13140202b420d88f487170ed41778a711276047c03b818101d234dc0d3cb13151623d209bc7070715025e4f1811108d501f602883b5005604dc412807d0396025a03ec82500a20ed4015890f00fa126c48485cd05de24040d3887907461b1436986b1120e2a5413e8077104a0ed40c189e3107228040f7825487470ed42e682ef12022094358890704fa01dc1da8a130302278c0888838834f0ed42e682ef1202069c36286d3161e241c1d1811f14e10e8e1da85cd05de240403b8183045a088452983e50da1069e03b81a7023e317c2a589070a160e6e3728b0e834f0ed42018a130302043441c407d921e0ed4015870700fa0e2c24c83b50e0e050401580770306069c142807d071f122c298890c851718a4415421d86be2b1209bc02b00a204dc1da87050866072c1518705076a08742e68d8118121ae42a5811f1da2284c1d58b0315460d8c474421d85461c141da838f06be39ac6f88eb683970a8c38283b502823b4a09bc1370dca1b143668051076a0ac401581cb04b60a2c10e807710050a2e0a0807d0756122c142864a84b7257c696888a839704dc37286c50d9a0144015838b04b6173424d86e50d8a0ed460481cb00ee0a2c08f813d18be23c470180b113b50a2e36286cd1582060a0e5cc090736173437286c70d9a0ed40e589611dfa24fc77b83df08ee047c5318ca10f81072e36283b50d9a378c37286c70cbe0a2c0e5811f091a0ea4475841d08360f7c0568f0f0f8201c40838cca8737173436283b50d9a378c37286c712be253c421892701ae23dc5388e0307be047c5318a131e1e1f04083880684b7259c4ad83b51bc6096c3c6893887170ed40368107096909f609c813d04ab01dc1cd41618162090a09bc3cd04aa04dc38386d300a200ac13e81610b9a126c6868eff0716254c44682130c063ba421e843901820fd46058789126a1ecc6ab438b8b9a3bfc1da865f039613a42468a6510fe01dc1c5804d027204f41cdc67913f62a4c46b438b80ee0ed44f18ce9030220240748a0107ca1f9a0b0c27d079a095409b87070da601441da802b12d2221c1098439087a0f94193816100ee0e2c1d18a5a87170ed4674839a82c3221c109865f08720f9421e861f123e0ed44e381d90e7218fc14283a502720e2c03581611bc90e2e30f863f050a0c9c41d82d5170609746b8859f171909f61e68255026e1c1c02883b51dea09f42e6865f0396343477f84e9071604dc383825506f2054c71d43cd84aa04dc38387f087370ed40c08a010212209a1c5ca651109095609b86d300562c3c1cd870700a21ad403b83b5005634341c5884712a6258406b8ef711f2047c1ef884904a90e2e35a837902a61a9c1e6805100ee1b3c36a83b507be0e2c531804d07461a7a353c70700a21ad403b849b00561a9c238867909911ad63838051076a1b3c0158d0d0d6a211c4a9896112d224fc06b84771dee23e44f6811f07be292407487c1989e012c0c046b580a20ed432f87c10b9a0a2c60481cb023e123447586b507151f06383893912b61e3623b86a6873704dc1cd897300561b4c587870712ce302447b85cd00a201dc1c5811f18be257a1cdc02b026e1b4c587813712e61c1c028839b0d6a0e3c60488f11df623aa35ac07100961c1c36786d5076a0f7c53180ad1482106c08f8f0b0b9a0a2a1cdc70712ce1734604828b023e23dc1c5c051076a00ac0c1822d0e0e1b3c36a815307be298c5fa8ddb13b50a2e62f854f091a24da12ac6cf0daa298c0c18bf51d7904de0158051076a0e2c12a807705161e344018433026d02c633c80b0826f126c03b83b5026e211c495895312d2223406b85cd042620841af84390c06)) (q (ReplayFast.packedGroup 6 0x22ba0b0c02b02c2224a03ec02b00fa23744538531121509662dc8eac81530c3c2fc407d815215ac2bb807d0056098c48188fd1046233444b8879121224042e6867b056a10041ff8779104623f412c42b58b9a19ec4bd8a4714d21d0425a812f07060c3c2d58cf084c702a42bb856b00fa00ac13182b5113e22644098893114a22742e683f3042636ac35d838312fa10ec33d84df060633c215ac02b015215ac2bb807d04c60ad410983910b9a0fcc6d586b90e161c3467a85491de61d0215ac21315d622ba131c87510e221ec443887f07e61734655897d1be6291c53487410e161c343418382815302a42a340b3866a083c21d40a980fa02cc44b802b120e21e42d488cd104623f448182b508020ffc13189010ae224242e6850d16b23a5c30085ff0a56137410881af19e231745f3858d01521cea131c02b119a0ad41ff8401120e21e441188fd120619c43c2821104c51e16338890710f216a441188fd1206181427e82628bfb040457a85fd0a55098e3bc8263121917f62888e30856b00ac48388790b52233447e890301fe15c448485cd0a1a2d643008a690a56009c10882050c9503fe015890710f216a446688fd120219c407f84b50bfa243423b8ac90a5212bc36082b5070512d639f8e2d14d21d042ff870b0e1a0e0c27c84b481ff241c48080ff0b5223f448186010c0a174427e890d08ee2b3c29480ef0f0903fe07f847913cd1e163608d35070502ce03e802b016621c410988930e8f0fcc21c47358202263a0c9c045008e0e0203ec1931216229c03e8577127619c46fb41938056064c368c897119a0d3450b4683851217e410d8ef2832701f4087856b0a4617143418b3d07be342c1108193039d1a0e015807d0ad615dc0878683072217341f98bc91cda23146d58eb50d6e18ba1c8c3f307211a9e01b84868d07234c33888df115e300413685d392922a8203ec07d0a8f229c485802b11ba14c61f9854681b32bac1b7837704360362278c66b19ad01f603e802b085b224c145ce6d1a8101f6059807d005623341ff8401120e208c48181ad02a60a2c24e85711212173462f837f06da2434286866d04e22bdc21681030a4e277c3c2436d8c0239c42ff40b380fa00ac1f988d911aa233c40d83f507ee054c1b6849d0ae2236c2e6850d016613c21b6c3f311b22354467881b11a619c4341407d805601f4466890716d20a2c24e857112123a5c24887cf0ff61a9a145c8fd1206208c1b6890680fb00ac03e8637051612742b8853111b2246c4a1895b0b9a36ac385870d123a25f43a38289043617e2298c571093a18dc299839085170a2c5e488be851700ac0b08bc91cda14c20b0cbc9115d01f6015815300fa12742b881610ba60a2c4b045d3851614ca0b0c16112d101f601581530af6150c3688b450ba601f44b045d380fa211c4958953127e1edc4b940019bf232643c587790ba61e6400081328da3206c46788d511b2234c5a286838f6e237a2a3cbc911850d660cd8be286af0a343338e2d09ca397c2a3406d87e60a345598e2d09ca350c1ab835903ce1a0c09987970f3601b43b746b5817a3102353c5cd148e29a43a0870b07060a24342469f916611dc1368c9b159218c42d385a10d6e397c25a873c89e329c474b849117ce1f343ea821b0f3a13c2325c383070a04b469a45338a8633d474b8a4709d21244385870d0a661f342d387c68bf336ac53487410e1631e427687b08bab11fc31845d398f61dbc6568511070a035429545319d6a231440b88bb116a22e42a885310c621adc6d54551918a11dc45c45318ba2172c23b863115921adc31085a70bf61cf43e3843b192e0cd43c544b585121352201c6c30e6a18fa1d1c63b0e810a2e2e68eff148e37cc53486b91566152c77788d882c3054c0b0857111b6229433383f300f90586469889d07e62d1403e413787e60fb4465407d851a2acc2728d431cbe19041ac8a69008a13b434184630ba204cc3cb879b195a01b63c7833518a101466f2803d0a7900ae028828b076a24444b88137111e084c0158705054610f4193843907ca3b443ee83a7027220141a5806b16020dba015c051122200ac03e828b026e223c4b88213076a0e8c03b806d093610f4193816101d204240888377100a0974507416180ee0ed40c28d7302c101b603b83b50e0e05046c9806d1426025a1d1c97704260ed44a084991b2625ac246843907ca100c1d186cd0d8a0e9c4a8897488070ed4074810902220dc440286c1163e28021d1c2130cca10e424681d915c6148c497884b137a047c2a6850b0d821af429d837106de19042cf80fd048e1dcc6b8413780a22444015807d051604dc510894112ea19ac69788c908e2095613b8d5a826f043c0d68971076a148c4268977026e25ac24d83a3128201dc2018d7304a90e8e497884b02a6199424689bd023e153436086bd0a2a0dc41b7864107170094123810485170144456805104fb360c4ba427b86ee383c0e5c35106a604120d3ce1d12e901f6028896300fa01444b8884d12ae24bc425802b034e072c4b5827b00ee25044ba866b08ee2b2c5ac80f10206169c2d08c911c2909ee028802b00fa21340d381cb12d624444ba827b01d22b2c510894084f700ac028884d1ac1069e02889711a5a223c03e83b5109a255c425802b06f2054c4bb813712d614340d3805300ee) (q (ReplayFast.packedGroup 6 0x1f6054807d0002148c0158153011629441a683f306e22ef465f8c7902ee3ba462a8439086e350406a887b04360c0c1238025133102a60a980010a4601f42b5808b87e60d34558837119ea2ef465f8c551a8203541c5407d8056000410288d5119e206c03e8153051e236c05485cd07ee0fd4170821314ca022c21e88e10dba142c36982f50d6a2f9c2a442f58b9a137c46a88cf103619ec6788675181d0b863728875161e1464600428f80560004102851714a2022c43a41bb8f161de46af89348117084c37288d5119e206c0ec8439087a035c1fb83f50b46022c2cf8e450a7506e66be88ae811718146b880c1126a1e3c3c487a10f0e063c0dc81bb01fa138417a808a840b00ac000857711a6237c45781338cd63632054cee911b6173446a881b17ee1d0421b86b9060e1ad42a5878f0e45019e035818080031574000890700ce17341f98943123620dc0158921096a04bc10d8bbd1be61d0431d80a880cf0fcc4a1883702a60d3465f88bf026603541b840018002019c2ae40d98cd62b22033c8b3069a269c486400180021574015815300ce16842d385a907e610e4104821b0bf636ac0c98bbd02ee1d04387870b061e33c464783df11cd019e03380d908c22d62033c34d06e2040c03340d987e6173406c8cf6826710dc667833306562e7409940018aba0fcc0158193177a05dc0008cf50a8e230406cc3f302ee064c2e684b50a6625f474b874104361234054406787e605dc5de8cbf032631ec1088c9902660db43cd828f0f1e086c21d80c10c0900062a1855d197e047c1f98177177a064c1a6800100fa0ac40a980d9093a0e8c46288b501ae22c438d8067118e197c30f82910aa60db40788511025630fc10286c30436137417045538206331206cc3f302ee2ef465f83a3118a154445a88b90cd6124c278827901b114ce1f985cd0a663a5c3a08a690c760e0a249c0f119390db63bd87750ede1e6c0998099012a32646e3870b17d505de27684eb0e8103661f9819301b2026404a85d1041232646d5843b0e160cdc3dd8bea81b304cc3cb879b0f321dbc3e8828f0522124c3bc8a77160900062ae834d02a600044838837123622fc1f98371197e31546a080d504ca09d408240018aba0d3403e8153000205dc48188fd1046154c2bd89090b9a1ac474b8a71025e04b4486827706e6040c06c83ff06da169c2d08527192218ca06cc5cd123a1d0406c863b14b903662e6891d0e82036431d890e8aa715c4480890d0a5b09dc27841778a5a15ec03b867902ed14b62a1815307470fcc1a6843906e2082408180f1032632fc6a0813304ca09dc3cb89270edd05de1f98bbd086e3504142832716d900062ae807d02a622cc45a881711760fcc5de8285074615c40bb88b90aa61b2436288c50aa219ac278825d04ce09e400088c70cea0b6c32b805319f900062a18cbf023e2ef41f9834d0c6e187c14984990002127c29686c301e21c2c5f64553917222cc1f98bbd07460a1469688731176205c45a80d711620f7c38d88c50cc22f34463851d0b7a2eb439785530cea1a5432a43a38af6230424e85cd1d2e0e8c2994177916634b443988bb102e22d406b88b102ea05dc5e6835987be0d622aec02b11b200ac457802b119a2354467881b1dd2151c1fa8e3504ee0dbc1bb835106a6040c279c76f09e61e2a2a3cee9086e10e419583330ef21e2c2a385a70bf633c439f454795e6040c72e835794f609941b7406d87e6199c1ab806c80fb01f42a34531965e248227dccd10e7d01f6015807d0da1015628b86e500a91396314836518dd12d62e683f31b561aec35c870b0e1a0e0c4be85490e82180c187863b085b1a1426a880109f61df21c8c53b0a322f320b0c2b3172502d62dc8c2080fb00ac216807d016a0584372802b1036233c46a80d71dc2232c43a83df161e1b8462c88ae85170fcc62a421181e22f52102c34d0d862ef41498cf0836f1cbc07fc5bd1229036648e8e9713661d0205ac07d0056036448188fd1046233444b8907096a03fc1fc840107fe08142e585a9020217f4295879f0ef21444108818f0c0a02d40db42058056233407f83ff0802241c2d4882311fa240c30082110bfa1de207fc907035a00ac466882311fa240c10285c70b9a24241c8890f051603fa1c8c28d0cce139472f8390840b16a439f8a690c0217fc35c870b0e1a0e0c10882050a520a2469844b581b2241c0158897119a208c47e890300fa054c25a840107fe2434336853106da172c39b855c8b1b0a345d3455d869a09c457b80f10206149429486c308fa3242298c66d104623f448185a70b4214c206ec0dd149514c61388af701e2040c2938c910c6112d6483802b119a23f40a9890d0cda15742e385cd121212d4487828b0a6115763368879120e208c47e89030e7e29a435b870b07060e141398289050e1574096812f0ef62fac1b6455d920e1cfc38788e507be29a41c2811f1c5a243c384866d11fa242403385318d3e2402277c09b0f720cda26ec70b0e6632ea25ac61f0cc60a342728391823e15742458640866b27bc01e84c884e709cc2ea42b5857e3144031428b892a2dc408f82b481b30a2c06c42b58e060e041c282850d7629a439e85c70cfe13ba033cb71143a29cc370806684c72f24462416187e634a206cc1610056236444988d5119e206c46f827101b2) (ReplayFast.packedGroup 6 0x1cba54dc5cd19c92a5601d8eb10a6d020e34080828c5718ac3714a798b8e29e2547c00d090d2a2e2b289bb0b3929fe06181cc8b471bd42d14a778b06008a539ca730a75042e0858113003113ee38784fb14cd29ce29b803b021611a2152c2a5074929c60888d8894cb00f42344a638af20ed403b89550baa1b4239cc3e5091a2ce4341811f0e7234541d24a5d8eea33ba3cfc0e901e500ae02c802a87471b4c51741bd80ee01ac6f240498092011c32041b58e0a0a8c1d7418f8d7630a2042c3f7100603dc10583a30f3e302c04281b5037a16940c74a5b91ce1c3c6134a518ada1262153c00d054d292e0ed8c2b0d760e12522c0e90ade2d5a521c3df10e51e8621c8437017a1e8203ec27500f928ee3828a3a93df1c144f7445186be11422c6c6f90b19277638089dc92a31c5c4a840839886020a17ac04305e914c62c185308c971bec32547d1832629fa359c4610fa110b6276842c89e7378c279449f8d66127a51dc3b11d9928be3728cb0944f119c6484a17800e2a8a507c7011d3d04fe37f813e93df001c58a44519bc639aa225c451089506de72781b68cc7001c787458d8cc616324f6c6f31d2d278e1af8bf493bb0ed471349c78e0a3b3a4e2c6d51b7126f637f8aec93671c1c517499d8b062c420a1c36302850e2e1ef838a8d071bdc341499980922f9a4c8c577152902c603a80b0931b1bdc57749798e36292a4acc701158525463728a3a929b08e471449218b06248248ec5831239051e383814684b316fc12c491786be2e5246bc6ff1d9122de3808ac690831c0452146078e0a181a415c07105a9200e07887f186a60dc23e9c04d029202b23e8c9350f0a0dc23e2c20b08711f0610580f702ad1cde65f8439131e1cdc6a044f58e161c3435c84f4816f010c05b47bb8e0e2ad23dbce6d15551ec600a800d18651eae2e184808f53130c6d884ca8f43077c5b9479d840e31ca3c6c46108ce18b23c3c05f057d1e160148a7a8e6f076c02a41918cf227ec399829f05ad050e0a1819101cd1cce33c89fb1b7e02b234fc57900ee1a7c0c0814109350bc617883248e4701c40c240c1818202e425646dd8cc2259a368c49b0d3f19e44ee469588c6119c31e46838a1a23ba2fec9590c5917e607083d88bab1c1457245a389ae309439e455d8e6210c429180228a8f011471b41478a3e051c2af453380be19c416044f5987a2bea279cdf11e25138666083d689bb1c1c1d744b58cda2312250c72f0e3622c206ec719179901762de8dfe804701740be802307ca017448380011216216407d8b790b5221e41b9834b069e239438d80dc804701740be805d120e000442c80231215120638d8a44804703ec41188fd16f20dcc50686bb0d820d441a98a69148e2af42e885fb0a82055c0118c2c82b7351c0ad41b78e360f7c0db43a397a2391c555438b8b7a37321b6c27711150bd6360835106a62afc3b7878100c90176000805d10d22574170c0fb06ee084676e896c80bb000402e80a91dd208441708865128608644cf843d1d160bd21aec0b90042346a17ac3f304320dbc1bb8d1d06a20d4c07c8c0b0ede02e435a8797185e056a170c5a706ba08642a0899f17a22aac569843d07e60adc17082f486bb00044358e99000221841b7837706a20d4c081877306d9084600080a900ba31f4774821110ca08644cf843d0c0a0fd46b880c1117e34fc68e4211800202a402e8c7d15e6084407d81030716214c132877306b90e2e0008af301f601740548c7d02060dbc53d836d90a60d7627a854685eb1b041a88353157a008c3b78b250f2e1f1424084a70942180c74b8c0c85c31b041a88353157e2af423f876f0f021e5c0328095185e351a054c46508c2246c55e885a80bb011441b8ad310150156012892101aa0152015c05d1a69000600089110056238c170888f05ea0fbc1f88971069a255c497884b06e2076407e80a91a810bd662a897085c3000417089630056238c488810f05ea0f9c47d8e0d01e60d640cd88350ad608842f942f592e20d344ab892f10960d7452882f486bb0d344ab892f109615ac17ac37112d624844be8d41025a009402a42e1800224444b8802b11c60d344ab892f10960dc46678d41020603c402a83ef0153232403ec26509e5015621b8439123a02f4181894c80030004485802b11ba015403e80a911120d341f98d4112422ef421b843906e203541238303040602f407e8bb48153043c0798eac80fb0d341f9856b12ca24845de812d025e0dc421b84391a82009418180bd1c650156000890b12ba00ac46e83f3107e252c0a9834d12422ef421b843906e20c0c05e81db02022dca000c07d000202a402a80a901e62f4a102c36f02fb37ac48640f38dca146467340a9805623341a6874880ab02a402a80010aee01f4480802b119a24242e686e5104623f448180f30402180426f86030b3e13f429f8471040a10041ff817d0efa33c44008c190d0a2434147c66b14e908162e6891d1242291c3a0812f061e33c2079c07d0056233402a89090b9a0d3441188fd12060004291815306e20dbc07983f908020ffc472820510f219ec0dd890c840b0f7c1ae417d8cca12342a7854906fe324a079c0250b9a24744908741048e04b4097830f020a1dbc33d878a8153000403e817c80ab00ac03e88cd069a1d2403e80010ad60152045c0f319e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2144e6850d0b061c043a885c70a96047c1868310866f0d2c1b84311979a2f5c71c8bc4861b1c043a888b7061a166c188430d861a22da188ccc1143d0c361af8701198212943958930860f0f946b488e111be197c6c688ae840f336c2c183810a8213a427582b2826b02144e683e5026a1d6c52a8cdb066e236a09ac3e5010a192c10c8215040e03ec2c18923107e252c1b886bf0d820d341a7835106a62af42038aab00520c4418687750ef61e6c3ea813502b20c1c6b4896e8c97192c4a3883b19b61502325c64b19b6312462185408c97192c1bc83e5010a273452a894b107e150607d808506e2150421e464b87ca02144e68a5519b62372322c3bd075115061a7830506b635e42a045d78eb2376453c87508b27317c2e387590ea114962e3889a89eb1cbc2c984a589b60054153443b94aa10ea230c5e700b910ee37f875915ba1d421c0c54319710d6e0ee8e68866f1c045ff43078c8a18fc252848e85cb1d7c3a8874f0bca3a720dcc9fb03710ace3768cf885131c7c3908e0c84e71e145554263944e18c2042c085043f30c40c7caab1aa622c20b0c35b05ca29aa042c6e90aba17dc2918153010a063c0bb8437087202f41038161065603ec0548c11043d063e04286e90aba0f940b08aab17a209dc1a58ad911150586521881702c10306605879d186902161df87b70562030437480f71872082c624843917a2063c04240c1841603dc21c843d189205741fa80b9066e03043da421f8dd213d43f4873e841f2d2c55541df8eca1c6c39787ab1ced06e603a80d082c3054c29180a901f61c6c2fb86e90eca231443988bb0b861eac27a86cd179a38fc0cd83e50b0a054c29180a901f61cfc6d48abd1c7a30fc629847f0b5e188468b87ec825735ec46240c182021acc3a140b3820609d41bb406d800a22fc002806d12be20dc4a180c1158617dc37487a680db001406088bf12be246c41b894304ee10dc21c893506563572002c00500da077c46f80c1158617dc0b088c480db00140ef873511bd0016095806d0182077c0028ac30bee06e4374819302ee10dc21c80bd0166292c35d8b2316e506e6095806d01822b0c2fb8161832605dc374843914961f2a095c73500d902de2da8afc816702f439e8c2b060e1ce204cc47d0c5901b606081df000a083c56181b910ea28e404c88d2800b083c3748ac30bee19b40bb80b30256064c05b88b5000a1cf435d86b70e161c341c18273050e09c457b863101e22622002c6e9158619b410780b30bee04ac05b88b502ee064c03680050d761adc385870d07060a2426a847d196d0016374866d02ee2b0c10780b30256064c036834d04e22ef457b8553192e0a1c0788525000a1b0c3ff86210d0902de0bb866d0dd209b419782bb08760b041448a4b016d04ae43a8a39157e234a059cac3041e1ba433681770bee2f2405988af032601b4095873d0e821aec35b870d070a0e0c13981e705121e3c3fa85d70f1a192a095c1610dd219b40c980b302ee1aec35b870b070a0e0c1398289050e1a1440087ff0efa080c095843b000a0acc230863082c31ba40c9816117921cfc2e38765117215e4280821f0c2501b6374806d08c62f920b0c6e90cda02cc23b8437065a058435d86b7183e0e0a0b0c6e90cda05dc39e873f14ea1a14400877d03ce0e140b08380841f21546cc885283bf1ba40608ac30bee298c34f8843124e253c13188a9076a083c4458231118a1f2c21c81df03b630ac62f84f5148a259a107c6e90d3e0304131894f124e210c0808a3706e210dc21c86bb041e080c39e83071aba391c277469f94c603045618ac1158a026434f87a311711a7e3748437087202f440181770bee09dc195837706de03a408186bb06a229a461587a1177220b41da8a210d3d02663358477092617dc6ad8277102e22d404c4ac58dd2040451b8371086e10e44018d9b04f209dc35d820f04061e8c39e83071d812b061388bc9146e2afc45c8a3910e52afe13884f0946f04041bb47a38eca10e41008a37043f16d45e64099886e10e46ad80bd04ce09e413b8b250f461ecc10f8099066d298e37480c1158617dc405886110d62b1c42987a784ee1f2c21c836f0d7630aa39cc3370f4e087a205c00f000e2172060c3e507da0fcc39c88f111b20d7c060888507be38fc48a40c18e720f941f988d910ca0fb4478835f12be0fd41fb8ac30182298c20588a281830d7c48d88371286219455f89371582228c1da8955037617544ad820f12c210f424680c08e730fcc1f28ac30e621ce471a81370eca06e443a83df0f561b3471f8c00837304040dc473987da2b0c562873911ee208443b8a39116214b4475473995860f94562835f159e210c493894f15b2222c39c893d14c63b844544ad987be38fc5eb47398dd2253c493884306be0f940808ee106e222a435f83b512aa17544b3873912e52b3e1af8ac307ca2b145678ad914c639b451c887115cb19b468c4a398eca28e256cc35f07ca04045318ad39cda0dda567c3e5159e2afc1af8d1904ee290c5e68e3f10e52b3e0808d9b06ee09dc45c4ac587da0f94435885706be2b144278ac795be3a641bb4ac587be38fc7614ac38dd21cc421880010aba2192560c2711dc209ee6b3827b06dd2afe1af865f0cda19ac49f8d6d11392ad61c1838505260a4457c4ab18c06137c27f4aa384b2) (ReplayFast.packedGroup 6 0xed4057809f12d221043ee8d05023e152c28586e50eb216643a84ac386e20d441bb821902ae057421c843d03ca02e40108e8e8e6f2b0c2c189531256211c39b4ac392ee2b0c4b08759158a22347278ac991f22b1e4638e3912e52b16667834d12a624ac4238c5507de231c0ec807d06dd2b0e667834d0b06254c495884706e203c46a0805507de01f44634179898e05e426149cb8e1e272a560c1f70bdd2afe2de8e84957b0d0422a47a788ba115c20989f48f471e9c11d87a31d0900160428004951f38fc74248118cc62042415c3b506c20a6c41589dc8fb31d943ec85db149913f627e85fe86bb082c07a87c506e210f41fb83f506a20ddc1ae815c832f0fb447c83f507ee02144b089531256211c55e888d032e2a444b74197908e24ac4a983f707ea2af444685830e6e23841f688f906be0f94042896110922a3c4b487070e361b944bc819703360a9a55ec0f5041606ec6b5815c95231b943b281b68e6f0fcc39b4a8f810a160c2e68ee90432267c21e84df13720fd435a87b50efa06ec26947f181d61fc253cc0770cee0b6a04bc0770ad60ed438381411b26284c04b818094db160c28e855b153e179c0004a638b362ba201bc037091127162c1834f0e1e1b0a2b0c675138a175209dc51f027615820c5c45d08aa08e450241898e1e0f14535818903162f0252acbab117d294634f836e949b120c755421d8b7e15cc3728a4b043a03ca525c4db002e003400a846908da14da10ec5730b7e1d9428086130bba0872522c975144303a46be4a0f8da612924f5c3e10b8a395c36c8719151e14fa4f4c3e118c2395a4ecc0251a3526f61b78377069e03d447283df10f113ee1fc84fa934b1c3c64049978d1237b24cac25d04ee279416f47878cd21e1a4c4ca5707021d440fb83d292cb37ac1ba479994ee24422a0c5050d590b861bb836f01d21afc7394207840e21541f986e910c2216c4058736840f0b844b288690dd201b439887050f3219dc15185410cae195443386df0cfe173460c87410d720f94103854a8f3321441bc8965093a21a431b86e900da218442d880b1dc2213c7748d27191a1de44cc8799173603a46848983149a219a4c1c5cd0a9d0b864b288690dd210c4430885b1016122c24a88670b9a035c42b854f1be6047c1f283f310aa1c141af82e092cb217c429886b0eaa24d63358d188a831c144f443fd8e0215020f1c3fd078a078c39f49318bba2cd244dc5b91d851fd638083a716562d0a3f7c583139a1c5c01143fb81d20dda185c3fb07860c2c39e47ed81d209741bb47e98dfa3a1a3e5c71b0e5d1f062b38cf28f6f152c2a4812f13311ed639d8741060a33c23d1c5dd0b6a26523c6c7010cea2a423bbc8bf0b8a06b410c86e9117622d440b80d711621c6c1ef8bcd0b0a14640cd8bad0b8e180426f85b10fde1ddc3858dab0e7e22bc1f2835f07a51e1623b866b159a03c4081815915911ce633a8b1c8e3b2434459826d112d1a3e150868e8d8f0f9c64141cd81ca0732359c1ed0299192e4ef88f68c571c742ce45998bde166431545f983ce24822d9c23b1d960002186c6ed091a199432041dd83ba3a4210fc5670bc2145c4f586ff1d42087c4d2830d0b66184c0f684990a0e3b1c4de45a78546175436f86568b4316ec715452786ce17e2188c36317210c362b38ba285eb03d44c742e585462c5a131c2771c15087e2b38ca883a709e46ac41598b4e16842938262818b074c06281ce815311dc53640858152021418340a98152056420f821e82b31d640ac878d062202a2139c273118d05660ac864b12ce1e344b2883d0d8e02a43d380af0ebe247c07d8bd1155630c46bd827911e60bd420f8c07061902a617280a90e72395440e88df0862054c1dc80fb17a22aac6bd8acb0d3e265c12e88930842108c39942e582b22d943c6864b0d6602a439c8e550f0a207446f843102a60ee407d86c70d8a1d3c6b482e50cfe2384565865f0c3e234c31f8d7b050a2cac449473982b2336c46d46b38f1a02a439c42e1875206d41de41598f1a05641704381815a295c6e441598a86192c36386c5015217843af89d91a9a1d443d1867f0d1a07e408f804d015a02bc49087b50702107c0ac8c3111f1056607d85830cbe1a546bd8bd11556056413c82f487031a34056875f07021f0435947b58bc21b1c4ec87a3023e237c3e087b48f471b2c36287a28f6b353434685e10ebe222c4228983141e26542db8bd68e731ce446e47858eb62372325c7850416192a3d3c70116860b923d1c7a30ac912ee2b284bb09311e8e528855e8f0b1d643c287a31806192a27ac70107be107c1af84f48f4703ec3d1859f15e51e8e3c28481186223d43c6c2190c951e163c280fb010a2734579859f155630c4397887706da290a3c2c7ab043d1ce672a89648d67336c43a469f869a0d3c465464b815210e22ecc51d0bce2a2a214c1ef085116be03a84c68b0f1fd42ec4541883e0e9a1c0c983132a16dc6d340a9810a02a4183c8c912ea09ce13b8aaa840f047c0da418f915e09dc46f41358ea2295456e40a9810a273407d858307ca148c0a981350a1a0e04103820b04320c1c1b8834f15e602a43a18c3f04e61fb42d7858718be047c0c7875906190c1e07d8371069a0c1a103c20702690c462868583010a273438087510b8e152c08f830d0622177461888f48623)) (q (ReplayFast.packedGroup 6 0x65a151c2a3032d193637e81968c931c0c0cb45d98cea065a26ec677032d136e3828196893719cc0cb42af8c6e0aba24cc65b032d102e32a8196879b194c0cb43a38cae065a1c9c651032d0e263448196842f19340cb41df8c92065a0edc6370935056e31b8498814b26040cb40a381f609dc506409d81d22c4a027c355134d003e0ed8438800f001c1a6800e809b017c5cc404b804e12aa020c6ff0bb1008e10b815a802303e46624007800e0d3c007c819134e2112003c81d014a028c04e8b31004601340278011001e001c1af83af081220e41f280410816012c3e2880880970044007800706be013402783af081220e4020840b07ca012c4cf80188097027405280a30022003c003835f009a013c1d784091072010420580851522276a020c04d009e22dc4268011001e001c1af83af081220e43748b03009620a4419804100020ed41c488150aea3b844048231147d008e40e804d009e028c04e80a5166222dc01183e508120e4c008800f000e1b9c36283a310120f7c0ef8011001e001c41c80190002267c20543a3909a0044007800710720e8c00083cc874700441c483a3079b1f1420543a3809601342ba83cc87130044003800f04e700144174023903a1b3c36280a3013a0294598800f004609cc1c4876907ba1cbc553892c87132074051809d014a2cc401182730d8a1da43d5427384e6013402788b7109a0d7c008800f000e20e4414883300820e8a139ce9b009a013c45b884d105220cc0208011000e003c40683b3076a20e440a8ee1101232cc0364023903a3a6c373804d009e028c04e80a5166222dc011880d07660002011c273103a1c1c41e86e70d9e1b4c362804d009e028c04e80a5166222dc1af802307ba1d9c3978b6709b5008e4268011000e003c00c88291066010441c8023043226e42cf853b01d22b0a139c81d0022001c007804d009e028c04e80a5166222dc426835f105220cc0208273071220e41d1c35d10120f7c71f84da87132074051809d014a2cc436786c50146003c1ee876705061cbc7278aa684e70d7c0a9804f0022001c026800f105e0214412840909ba15f20cbc19712de0e8c487876904e608f44248973158e23e436888ab07122b92368c3b707ba062c22b834314090e8e463819712de1d943d183a312ee2b24727888d032e25bc2df86e504e615d44a9892b1092211c7428ee10a3222ac29b8a2f00ee1f6436843a38f46065c4b785bf04e615d4398821d074609cc0cb896f109221b474247a392c209cc0a9806d12ee2b24498888d0f461cd447047a3832e25bc3ad871b04e621243d1493184e6065c4b78a3912e614b449f486d8b6a1774498868d0d2e26bc30b427384e6065c4b78765032e25bc372886d158e23e43d5888d01ea231c6be897284e72584436827312e5262603b814103c627e476549698e021c5c20a875d0ea11d0e204835f07a105a6765816913f1040e081874300520dda4a2c1cf08a607cc4fa473780ee0edc16f41e38ae22d020cbc197121e1d9c0f188ab12e61cdc75788f887b70f6c40882331a9e281455e481188ae251422e4737832e243c42481e3102225a44c48a0507b61cda4c4c3db069208cc22e845908120eea4b4c197121e20441ed81e3115625cc424822f12d20ecc4708af701d20d6474249698316115c4a2c349140920460cb890f07ba22344a28811032e243c4248a87081a0d044b981e31156115c3ca8ecb03da21b450c80f515ee23824a2c88d12e6078c4558271032e243c42488111b9e062c470886d069a32f2408c97303c622ac138894510da204437289610b522de24a2c97303c622ac0cb890f07662d6c470481183c6065c48781530e361cbc742859505060eea400c71f0d9a1b144c447b9876e062a3a2c5b917991cde54786cd157e12020f1c1e311c20d346d746af80ee26444f945d787c22e120f1c197121e1d9c0cb890f12e6175c44681e310da065c48783b1068a381c2cc88f88baf0ec44248cd911f238e4463433b8a0a028433c869083c7065c487833b082a25dc20488f90e1e0d3c4248b51015e0f942c18953108e0f0c18581e3179e1cf219dc197121e212427a8977067621240cb890f07620d1403b867913ee3b2c6c844f587620d143b08ba90e022a947658a0713b90cee4b9893f09ea22340cb890f07620d145688961136625a42e6867b067623e43b3859987ba373a19dc2b112e6065c2c18953108e0d3c3878c17061630643be809b10021ee44638685067609dc17382f889eb065c48783b1068a08bc27a8ba911f225dc38785d70cf212642cc83b10b060f942088a470e7e25a42e38707028237ec50988108baf065c48783b1068a21242eb89f714620b743578b51073a253433187448d5f065c48783450b31175e0cb890f068a21240388b510b330f844a244f587b610244a243c98a2e15ac29d41c1869e0f220cbc4310bee160c0e08731000221b44cf819712e5070639b89531256211c4bb81c110da2b0c07a888d159221b4042896112ee13d447041c18e6e23842fb85991592107c38f835f0e021d641ef89790ea238fc560814112aa070227ac71f0dca1d6427a45998e6e23843808431111a34b41098c5512c20f942cc86e50e2e0f8c2eb459995c631541828d2d12c21cdc2cc86af1155166638f88e106be0efc1f287010bee160c42389dd1366) (ReplayFast.packedGroup 6 0x223c49780f51585081e1ab810b000208642c18c431dd2267c21e87f1060a0fcc103887b1a1a155c07a854302ba02e42a342078216000410c8c4918860d5c1ae88730183086421e899f060a3ba46218c49040e03021abc357119200041ab892f021608646218c4911f210e447d83e507be25d470689a7069638fa1abc10b000208642c18c43189229dc5a686e506ae3ba44cf843d07ca0c141f980c1040e343447388cf0e0e1c6c1ef835f1c7e12921abc10b000202143bb4207843210f41998c4318922b0c07c83571a3500062c1800110de081c4298d9510d528ee009800b022928a63628d2a943b271c14f8abb13f1029651480a494132cb441940c5818a245c0e7400f869a160c6a08371001e0e124b8c139108125b633c8dc091430d8c450495d89b62e1a391c2390e45252e316861d0c3e1ce23d5cdcb0dce24ac3d5481580ee205249dc3b505ca20a403b849692630a8c1d88345165625bc2b0492d876e08bc22d4923876e2c82485ca33044f089c49548f5892a04ea461c3890e99194e2ec840a842315a4329410b8422042c75688c3121616e438c86e50ece1cbc1ee896d1c7223d246ec3b10e360f742cc84090506115c19e8794914f1b9412c8a94831305840c448898da61b844e38239082224c241fc9c70305168631485a08fdf135c5338297024230ea2d0c4db06c21b8a04bc09702b6364a085c10b12da2eec7368d188abb1c046f6410b8216230c6ca896c89cb187c2c1843303760fa46b784368217084421886e50b0620fc491894b1d5a25b412c810b111213944b8800106ba081a272c8c304ee1c6421887590e061b9c6ec89af07c6254c41989351275042e461896d04ee042c54188f482173ab428c82591c9e0f7c0cd81a31baa1d64623810b09ca192449681fd0be5042e1ef827302162a842d084830d4d10ce1f5820308710846504821112161fbc50e88a712ba160c2ae8971118625b471c827711ea3464278865f12760a6638186e712a626bc419421192ba10cc07d8211114e0a6446e8af712d90a661088433114e257407d829915ce22241b983e106960d3c47a8ead081238fa108c43312ba28241a2821111ba27ec1d888890b32381c47a4a39829607e60fc81ed08b10f4e48783d2842303ec1088a0c90d30c4c3ca4433941221a450e8433114d28ce51184550822271a516c3dd0f7128a62b0807112dd28964b7845a88670d142eb88890866257227ac41509e910ce4b681010865288e1d9845708ba0d244b74a1d85622eec4b6895d053220fc491894b18b618d43178b8f1d5a009c23e862101e216144c34a0994121d9c4854a19827a0e92504c95d0b0615746234a07876a1752446c3b505462232502c66300ab04f4056400f801e015216bc2d7054202b24ffc457062a07b406680ac8f4f0d0c59f4007800e1e9a4fdc00716191b4600386d090db001c4364989800e26220b4c00702d12516003894487b7001c1ed4811800e2042400c00710011ee600387b889eb001c27a45b3800e16ca4fac0071499278600389e08feb001c3fa44fb800e13ea4f7c00714c9062e003818a8703001c1c042a7800e0a9a4edc00714e506e600381b893b3001c6764733800e1cca0c8c0070321212600388488633001c18c4845800e21124e3c0071d9520a60038828827f001c09f4815800e2052225c007089526e600389f48f2b001c3ca43ad800e0eb23d5c0070f551c1600387049367001c6a7468b800e1a2a093c007024d1a260038688935f001c4fd4997800e311248cc007123126060038b4688d3001c234446f800e11ba26cc00709b125de0038a0888db001c2364973800e2d824b7c00716a1258600389fe92b3001c5a14953800e295a49fc007146524c60038a2c9257001c5434917800e28a2487c007140902b600380ac91ff0c5415547c18dca16fc3e048f991f20ccc63f48f9869e0dbc1328371186e27641f4832b086d23860228c2c91a3233446888748ba317446158600918f15a42ad455781ea334a139c0070032217421884d90e621ba400082730dca155a00cc085105e10c437280188aaf17dc2ba82591495006641c8085105e231c2ab80071072021441788c708da11bc3f587c308be00641ae880512b2263c43e40199072021441788091c9e23843b2801891c320e4042882f118e1fac3e1845f1585231e00380e901ea2efc47f45af8cf214142d748ab8bb2136c15183a28c6f1a3420b8752867718dc19d4197932e065a39cc739032d1a3e3478196840f081c0cb488d94f2065a2b0c561032d1e363c681968fd31fa40cb44bb8c6e12ea2d3c5a7032d0b9617281968b47168c0cb484d9aea065a348c6370d2106d60da81968bab17540cb44e589ca065a424cedb032d211e48b8196908b271c0cb483d8c6e3842419cb5f032d20a67548196904b3b440cb413f827e065a40ec6371cf5181e3038196903327bc0cb48159476065a406ce59032d1f6653081968faf2a140cb46598cb2065a3d5c7d7032d1e8e5d0819687ab0f540cb47059ac2065a381cd69032d1bf651281968dcf35240cb468b9446065a344ca9d032d19de65281968ceb322c0cb46739552065a32dca97032d195e58e81968cab2c9c0cb4653943a065a154c2a9032d0a8615081968c9f193c0cb429d853a065a24ac495032d194634581968c8f191c0cb46298c52))) (q (q (ReplayFast.packedGroup 6 0x4d637f81348e4301d416c45ef8bde1cba062c72103360312499c5b51229248e11d89fc921705fc09e85f49207166c2f248f98a021bd6103823f04561bd2461c64d11851d7e32485170ebd02de00288f118da228a010c0b70041003e05b800e831302dc0c444e5816e13921aec0b706b923d605b88f891df02dc56147b5816e1ed23b6c0b70ed9056605b815891db02dc4c346e7816e1b9a015c0b700551e7605b879c8f4302dc3d041bb816e06ea03ec0b700f913be05b84ee91ab02dc67848c7816e3b8245dc0b7144d229e05b8b7481af02dc06b489f816e3572440c0b71c4521b605b8bea90c302dc69a4833816e346a091c0b70245205605b8c5c901b02dc4e447c7816e1f1a3efc0b70fbd1df605b877c8f1f02dc3c7478b816e1e2a04dc0b701351e2605b87888fb702dc3ed4779816e1de23f5c0b715711f4605b8af8880f02dc20347c1816e1f423dcc36f06ee0d3c3dc47bf81f60dca3dcc8f1020221da139cbd3002a005c0068272822b06b408a46198c32288a025c01f0095131628184c48f6f00cc08c81a300291e9e2cb8e488f33214c04288b28f0b1bfc273856f0ab51dde11580ac8ed314644fa408b8a2e022a3b2c507127d1d7e24a88c6819f177406785da8eb709642ed85010d2e28bc369874c8eaf197c5eb472389ce2e0237ec52300091be6273874c843b087455146f5815a24ac379c6510d591bc62bc823d0b851b9e37c8ab485df1bc417746778df61eda185c70f061504fe09f87848cd304fc4d0404d8cd2013231bc0471909186e1db8a1c814b0edc05246198766242a30bc3b31465185637b88ee8c271bcc4c141b9813e06e21b5c67906d518461db87228c1f15c447a460d84721e9a305c6f51349182637a89ca8bef0ecc4c440078762001a10ec177043917ce3b086368b6702842d945f18aee29c22f7c2591d2900063b380008af717dc2bd457d8bee15f2121c5f7048516062fb85808a1317dc28445e58bee17c22f1c5f70bdd17862fb85f28217186408545df8c2e042a2eec6150215176e309810a8b87186c085423b8476042a11fc23f02150896112810a845308a4085422b8456042a2e0c5db021516de2db810a8b6b16d408545bf8c1a042a11ec23d0215168e304810a8acf159c085456f8ade042a2b6c56d021515e62bc810a8aeb182c08545738c22042a283c50702151566307810a8a07140c08545018a02042a2a3c5e3021513b62f2810a89d7177c08544e98bba042a273c5e1021512962e0810a846308c40854235846a042a211c5c302150f562ba810a86af1d9408542378eb6042a10fc2370215081e3b4810a82ef15cc08540018eb21d9400040b7929e02dc6c1889e816f02dc0858207027e24cc26e821f11aa05dc48184a510c201dc1ab88ed07ce270c193891d16de2a0a1abc13f126602dc0bb820700020d5c38187591066254a1abc703084626ba0bbc345016e042c09f8933040e160c345817712ad0a9e1ee8767068a1ee210fc207027e24cc49880b70216240c10f88ed040e04fc49984dd1506129412e886100ee1bf210fc0b70002081c0d5c41f0e0502de103813f126613ac2748583035602dc48183571852235438486b90e1e136c2a488ed128e0d7c24a856d101a19dc54f82a6816f06ac09f893309d6160c10f886107aa235405b856d0ae6251c5cf894287ab04fc4998207126102de0d5821f10c21da4103813f1266137446a83d50a020d1405b89d287ab08dc17a8880843f1da4103813f1266137403b83b7047a205446a89d50da2047c53388ec843b1b6438c88a68363192424a83a2835704fc499821d1286255c3ad82070c9a13740d58903010a21842bc8077196a21b40068488835704fc4998957040e1a2a09fc1b1021606ac44f849d040e1764273895707121d7c4c283d5127e240c09f84970cae102c36b82a10dce02b209fc75f027e087c276886087ab1d7c1c483d51cc21d4a273c5830362042c27584e909ce253c33584ad095211c423b89430b461f044308947117615242a782770d8205541b941b18356227c2c185f703621cc4000834502ef30a40bb8c430ece1c3c1f2820108b20f7447641b1836219ac4a741b1836211c427484e7095106c64ab81ab113e06c4103838909d613a42c186c1069e0d342a488ed11aa251c15182e50eae156445b41b1988613ac27385ff040e06ac44f85d912ae151c4a1849d09d2160c0d8888112a2240c25288610b7e251c24b85490cae142c36487768a8f13a4273894f0cd62e5a0d5c4e909ce19c42a38861095206ac4a18477129d06ae2c184710f3206ac08547998b0613ac27485bf128e152428586c10dca1dde27584e70bfe310c2cf81b10a7e043c44045bf8a2e15ac3728cf30a7a16e40848111002e1faa2d1c4eb09d2139c2c181ab021630a42ff8c430d761ae40d8854911023b144a341ab8dca13ac27485750f8216fc4a381ab0a6d151e338805f095906c60d88370840f081c30f894e89db02144a14207929e197c2c18206894b0864621436b868a248a1abc3f302ed081e27484ed0c7905f61fc85a280030004102817d01d200043cc86bf06d624345e98a8d0c6505f6000817d06ed00863f885830aae381c07a820d06e205741bb898f0d760d44010820711c217345238d471c821efa103c35b1b8900060858001043231246218357040e) (ReplayFast.packedGroup 6 0xae41a282d50c360e5c6c842bf904221da15cc6d505720b2c1d642b980e225bc1da861b1b21029642280a4856f0ed416a861b00e2289215ac35b080d0a762c288ec852f08ec11480ac850f146c236426f810a148c03689cc84d72a0c1f582650ee6031c44042058dfe15bc09a874d019e08142ee425f8dca2a8a126c23b0159092e3a68751040b25644a98323085106ce27381b312b204d20d9c23b0a06042a063c33306561de205fc629053a06c205ac773113d02ae2ef85dd0a0215fa04dc1770a02170a043c34d1116269c439405987aa09644d8402b83420f3a00ec33d138d000e00185cd0dde18e400e80239cda0dba00ec5cd00060fcc3778639040a173400183e507e60fe40558023003a1bbc31c802b0bb2016412e8d4080e7073c01981d08057216442b885100560dba02cc3b70ece0d144d68aa505ad00ae74c87ce805302fc300401d804602ac00183ff08020fcc2e686ef1dfe00743368671005620543c4809b133219dc3c887e10ffe33e42e486b918321a14267867d016a13fc2ff8603036600a417d88c48057007437780030b9a289c6a3802b18321ae42a5837f00b100ae00e85cd1a8e289c37780030156197433f802b00b300a415c402b850a0dfc66e840a805309a425a401d803a17343778eff0a86343401180ab00060ffc01580731a8e0dfc1438c5f0a96153c35c8515183201643e687f909221a1433d84fd1bea133c26980290ef50166137876e8057173431c8eff0a8634341ff840107e620543c487b300b2021c2a58549025a0dfc0158c51057e1dbc251824b0bfe180c36188a70b562352043c7790a2a38c202cc40107fe1e243d9877f102a0fcc2e689990cee184c28a837f056a00ae15b833904d6097c3b7401d8dde173400186391dfe008c05583ff08020fcc04388150f12026c3bf87b30ffe00ac1c382bd057604b419c80590cee018c35c801d18321a1433e82fa80b3173477f809b0ffe150c68680590ede031c2a486b90d7a3064126867d0d09031e2e68eff0a8634342a284a30bfe180c4538d8b0b5623543e38ca30f6900ae00183ff080217343778eff010e026c3ff85431a1a008c055837f18be152c2a786b90a2a144c60c89990d0a133c33e802a810f17345138db68057000c1ff840107e6173401582c1144e20543c488610f221ecc19c80b5010e0bea05ac8a70b621802011c003080217342a186ef0252343431c854b00460e1c28a80b5018e218205ac5cd02521bbc2a7848b000618e41c382850156152c35c8c190cfe102c1ff84011dfe008c04d87af0d7a0a5c123865d0c5e176445440ab8006173437780ab025218e42a5854f070e1ae431d8c188157000c2e686ef016a0a343338403015618e6360837b0a9502ae05583868807173435e86390a9102ae0558402816b02d4286800307f20fcc2e686ef18be27b41bd837f0c72100c32f86b10e82243445487cf854e21aa31cc6b70c7230623a0c89510ae239443b83450ece175a05ac00307f20fcc1f2834d016a225442b88e5068a1d9c49684e39dca21da05ac4e31146225c37283dd0ece02d43e544e389c61b9443282a7120d138e10282a709ab0f74432876711361f2a216c85f170a21fa171c0770aee06120c9c2e705c62032001ca9b0b9a150c37781931a1a25ec523874114d204bc09686b90e1a1c2c33f83830a920a14187848b0c76102c216865d0bfe13543c4809b0cee23543bf87af09c612bc015806100060a5a26ac5cd0dde291c38681930a8634343a0870b12f604bc5348383061e1ae42a4863b085a17fc142867f0916102c32e87cf1a8e12bc27184d4817f02fc2ff47cf8b9a291c3a086b90e16152424887cf0ff61a12039c5cd144e01ca515c207047a116a513c5cd0d69288e2cf8df904b128764dc845492af0ec41a28957040e11524abc20712ad25761d882a312b9031e13780f91419030e06380c3098d2756487845882e300040b8497f865e09b456a438b8a020e2a4bcce3912e90e2e11885790b8505c61c588ad02e238321c5c8c912ea09dc1c58a8311f50e2e661897507be1204366866d1c1a03140748c6482e3330c4bf83df1c9e05c4240819b12221b344bc82a707b6031422487b7071525fe47d89d512e905c60008cc3119227341ef8e4f12c60214437872f0d9a1b2c7068e3f033603145d683d703fa33044d7897504ee3464596865d0ce625fc0b849d59c72232249fc6730159188e03b87048097160c158892f06f2136c383866512d612341b786bf06a20ddc4d08641061e012c31b45ad840e24fa2d2c2a1145503be33584770c5a315c31a8c950d7a188c01280ef0a521dec2d285ad0fbd274e1f38c54828704e40838f11028602b2013c029004e0dda4e5c10d020e20121fdc8c91c1a09dc68c866b128205dc1fd80f29393145c517479d87de10da174c3f906aa0ba45354249869e0f0c21b843915062c4c3f8830104921e740128772934b23c41a788bf134e257a4d0c665091a18f24cfc3e7001d262611a80ac930f243c1e849858d2e1d4a4c1c34706750bbe2e682ee92af25bc11f8006929f19441c4842a87d70fac66644ed884e13b43a849478ada176a4a1c22b047e02b23e8c83712360d722f7c2370bdd0cc628084ca80bf141c085404d851a017c026878704be09ac19483310fa124fe2838573144916de10f85b70bbd)) (q (ReplayFast.packedGroup 6 0x14416582b705a2059c038896f1b21014615b80a5076a07040e480510bee050438387bb1406056c1a18189074a284c3708565007215bc20a84d90bc9014602882b700d2062408f813900be05a40308039104e35440f0406180d20ed40c2822f00a2017c0c4811f0382029415b825d06d613d40d3888712ce24e40808477054e01820b4c1c1076a07244dc82dd0cf20adc128805100be01a40c4811f03820ed40e489b905ba197405286eb04ba13d40b4869b049e061407482531672354470c425392ce2f8449c424f938e1134192416983820ed40e489b9056e029427a805100be01a40c48139023e09740b48185045e069c44389671272040423b88dd00c1069e12782ef034d093e6a8894082d3148c2eb8b5480bf01a40e083b5039226e411e84f500be28ac10385f50b1e25bc28385c280d301a40b481c1076a07244dc80510a46002c1b5857b145616b4103896f167e175c049406982d207041da81c913720b740288523056e093c034896f145619e42bd406980d213042bd8506849f0a0415b41c180a2148c15b80a5076a0a7c14d82c3038204e409e8141073a27bc05681db049e0adc14f81c1014a05040ed829b027227bc08f82c7050a13241bf8039104e0ffc3fb4069806a01a2127c253145507061a182b7076a00e416182c713e501461da805113ee271c12781c1052a20bc09c834301d20b5c16983a485af0adc12e840905ae23c2169c2b705860ed46c8429580a207044fb89c7056e02941da803d007200d41a1837f027a05044dc80ad03b60b74034839d154a1564129c5af0af5070612789f7056e0ed40e08039068604f44dc80ad05ba0e746c7424f856e0ed41278a31137207262098a1883830d140e081c907aa0ed416e82850732029404b88270fee0ed41ff811f068613d419c41c983820e64052809713ee271c1da81891aee047c4dc8a3105ba1fdc413828507fd0706052809703b60e644fb89c7076a15dc5498d7712ee26e451840518cf201420c4c3b5073d018616b864a80a30adc16382d3014a0ed40c4805100c2070401c8035068613d40a0896312b60bbc11e8a2b030a25bc2d68b3e83830adc16382d3014a0ed441782530f76256c27a896305de28ac103896f13f6141c049860c80c302941da83630272280c4fc83a514b2256c4e3896303060bbc0e4405183120e6402880610382078627a8804838302940ad8d930742197412284f5119225d43b381e1038223ea0f0c2b7058e0b4c1da8409170e280422d86c50da605a40af8de483830294375843106f20ac41a7861f091a263431e830f052a1eb43de87fb0d0e1c4417383c30382078420243a189ea25aa030c0a502b6364c0c4865d056e09740308a8112cd01861da806107aa0e84087840080bf08f4515820700be25ba200c23d056e0b4c1da8a2b12de141c5c54061814a0ed4177405183120adc1da803906860e84052815b023e0adc27a8039007a364c16383b5080225ac3b3861900c222240b4844300a228a436683a680c3029427a82b712ea187c24688c9125e00d400d82d30cba1bac1da81530562116c1f2896f081202bc03488fb09ee0d3c201844100c21c4417383c280c312343ed878300c212b2220c4750c59100e289854c8803029415b815b1b2609741da82ef165a259a1d0c23d07aa06120c4c189126d0e6609c81090685062615b82d3076a062436286d307320d0c02883a102d236421ccc25d01d20a9c16b88ea8313029427a894102b6364c49c82b7058e09741da8b8711d60d3c450840103121fdc3ee83e512de0e64700861087332fec1ea4189856e0b1c1da8b8711d60d3c27a8941122620b4169801b007222e43728b7d0ece28f443f8399074e0f944b780af03110e6615b83b50dc20e64028816908b5100615b83b514260d0c01c87f6873f27e441f4343876a27e44e3817a85af0d3c1ba41c992de0d0c15b89f9138e0ed4165817b0072255c2d68b3f0392024a165c2b7076a0b14038896f07490ae60848111104d0ade2008491076a0b2c0bd80e90ece0ae41a2845b08120adc47d8975069e384c1ba42b7876a029415c87670802001c15b829b09220b2c0c1817b068a25b422d840902b60e7c1f280e905ae100c220857b126e0f8424f887e85af0ed43b38401056e0a6c24882cb030605ec16b834508b625bc2b785ad1cf2128a220c15b01d2100c2bd844112be0f84445849f8b52127c29544418c3e127c57f89c511e10b5e26787670802001c1da8491059605ec0c182d7166611044b781c90b5a1832267c2cb076a1d9c2008007092205ec0c182d7166611044b785ad09472e2459f42cb856e10043b383b500e20b2c512433b80ee15e40c142d7814a1d9c200800705720ed416b8b3312de110419d42d78a86124420083b505ae128c4b780710af6060a251c491056e10043b383b5154a116c52982cb0af635da16bc2d7056d124615b829f0ece124215bc7670802001c1da82b71372110450c42d78ece100415c80a5076a0a7c14d840305ae01ac0bd8491827a0e7455280ac85af150c20082b90ece02941da82d702720d144a68a248807044419c4401803a186a15cc7670572277420a8aa487ff123433286eb1bb90eb66a8820686ff271c1da861100aa05fa19cc15b1b26042416b42fb931a0bbc4ba42d7904e1fdc17788048583163c2f142b9876a) (q (ReplayFast.packedGroup 6 0x41c39386e10abe07c40c84107876a25844b640d980ce01442c18707076a280c14282a301b215c41c7813a81b30144033801b0212241c0838879076a280c151851f1202056c56b87a50add0236028890c80370ed438381411426014400d883906c6280c1888c4b053e0a8c2b8815b00d1006e02888230e0e05041da801b00d605ec0c0856f0ae215ac4808907011a0284053829f13fa294c1a5831705aa0b7412e865d121a11dc06c837509260562052c5d91031023602883b50282198c43c80a506be01ac0c0856b120e040404640a580a205041da806b030215ac483810102f6160c38389fd0b662104046c8e5069e25944864069876a312c2b781410a3e050c0738dfb03ea166c48188410351019e0338701076a01a40098361053602941fe88f309e60974541406980d2019c38083b5011a228405289ef05b60b54380834709e61a7435589590db61d3a046c8c112ce02341af8e3911e50236034808d08d2006c15188c1033a069c4b3419d80ce277404f8069011a27bc1da8190811b01a403383b506c627740388009090e365c244406991820ed4033870112ce06742ec8679011a228403481bd104d01a61da806706c201a41fe825d150623ca0dec19d12ce176433c801b034f09dc0e0408d9272019c398805112120a7c14d82cf058e19844ad82b901a603b44138887007e023409c419d833a069c0de806713ba23040e5806713ba027c4d78071076a27ca0e5c071013e0ed400d89af05be09740e0c9671272019c0288909123e20ec0a980ed1afa0dbc70e81ca837b019c4ee809f1275069e46089670696269a0cec067076a06744ee87f50b5e076c151419d80ee019c1da86df06961b34370836306c21e3441381db132213242d7895b0af20dbc696825d110e0b7c16d831502730ed4502406792ce019c4438051121225ac0a9806d021e04e40ce866b0cbe188c49c419d9b1a23020b3c34f07da1c3c37480d70e7e0c2c3d0413980ce221c028890912d6054c036891f10760f5406b88f3016b0004727406792ce0144484896b033a247c41d806707aa084c21e8c551dd20fd46d681ba80cf02d402889090272019c382413980a224241da807700d6125c03384db0546176445588a10c0e11ba05ac0e9118235f44b3406792d606bc479819d076a019c09c810917620604064816680cf25ac2c181af11e606741da8067027a02d441382b900d6061410085b3087a02b4193829f1c060b544f78a28816b06bc479819d123e20ec46080b5087a10e4199832b07ee06ec4b340b5848a08040d380e906e20ddc35d835304ea375c05a41a7876a06140d38071015906be5a68b37035e2c4a0d3c3b51c061b1436981bc80cf0ed40338a0107ca10e4100818302fe01c40748b13038223ca033c8270572019a0cec00512b505a6696891b106e258c06b8f1518a903b60ad83b501da025c0a0884101fa34b44d240fd8ade1c8a076c52f033a1cc4069837101d204044ad836f04ba03b405283b507aa35cc0b440ed8e62034c1b880e90202256c1b7825d034e23cc07680fd123e20ec13588c0834f029438083b51082107c38f813d02d22b8c19382df000233820cec6eb076a0d2c35f834f11e60ff4142863f0cfe00042ae416987aa05a2052c06b00e202944134169876a26bc034882700d60b540c2829f0499012e12c80f31495009e3758379056224bc0b481a712d612340ec819d100a009c08f854d049e1b0407e8370804f0a6c12281d9091a24bc42583b502a60de41588a0114260f940258439086e0974101832705aa014c255802714ba093a0cec1d9091a1bac49783b506f20ac400d806b03c2093c08f817b01d20dc435f83510339093e3758ddd19d61534187824e83c3076424686eb125e0de41588201087a10e41f2830503c2047c6ee854d049f18dc3608d3c83c31bac2d983b5074a294c14282fb0451069e1da809702821c1c4b18a13020234b440283710ade0d2c4918db482d30ed4447816912d605043838a13100a272c7844169911e1bac497884b02a60de4158848d1192069c0b48b13150628d401282650ede04143cb86831672079c09841a78dd624bc07489cb06e20ddc12286bf06a609d40cec9a1061a05ae187863682d3212c47d81a7076a06740b4805300d612ac40284710536114436286d302d628040e0ca41083a02b20b5c11f02d62ce429e8962834f0ed41bc820113c208c421e843905fe2904199811f1a0a153a0b4c3b502d205ea0cec3b51e2205a608f854d0d82269c4ba40d380c20ed40a982b101a60d8c09c816913ba212c49781a7033a059c47d8b1315060784012888f049e25ac0e082470ed61984082424f86c60ed43dd851f053e050a0f0c92f109604e41b180d300a20ed41bc82b1020203f44b1809713ae25ac0e08285048e0e9431b81f505fe10aa0e0c30d131a189c3b5416786c6059a0cec92f1096034c0748109020e258c4478a37020606741b841a786c605a44ee8a4506c605a44ee8139076a069c47d81679482059c05680e7083a1b4c1d441a786c605a44ee897882d304e41da8071034e25c40b48188834f1bac46485b3148a05ea0cecd9b06a21daa0c4c13906c60ed438083a907ca3aca0b4c0e9020e2c4c2714167833a290405640a586c22772034c36110560d1c4ee4061927a22e42978d8c80bf001449b4051876a) (ReplayFast.packedGroup 6 0x22d443980f5041607643e2837106ee055c0ae835b087a0d4413c88e10172048a02cc059117e1b9418287c5000206dc4394059917e1b9438d8437087a0fd410582191192290c2f74055918a22441da804900aa22e402c84db054613744d1845080b3224402a88b900ee006c2a183b502a622cc32f81db00b223240368577013219e416d84c904ba252204cc077076a365c00d854303b60a6c3fe867915250166448801b0a86076c02a88b900ee0ed4024835f13ba378404f80d880ab160c448801b0cd60ed4024835f06f222d402a86bf06a20d4c707805909b60a8c2288df100e220a202cc98d02d6268202ac5831122006c1bc88b506e20dbc012825d04ce015430f898d091a268451a816a80ab22441da804906be22cc26d82a3140e11441f28071038a0b52024c891116622c402488bf000a1e64464801b0a86231402a88b9092e198417240558f32006c1a7850d0aa6160c45a881700ee01541b7825d04ce2234401861f0ef61b0c389871101321f7a02ac65f00aa0d1c42640499122012442988b11506097446280590cbe19ac44688b880b322cc429805911620fac45a881701ae23241a7837101d21b9407088b900ee15dc0c480eb0dc20d844c887fc81c322cc45888530036016454182670b060fac45a881701ae23241a78371004a150c291849d092e03840e581ad020a085651a848d1091072e37283e3056d038638b88b311620d3c1b880e90dca22d440b80eb0dc20e6c070853b10e6288c27240eb876a22cc45888b5102e27746f080af00e2061410089e1087221cc1f481ba80b3214c458834f04b20f5402c8749176d0166429801b0a860ed402c800107aa097c1f1810f039608c4079890a80b31b9402c83d504b20ed411b825f07c6043c1cd81cb04621b84531818514fe2772024c8b1116622d440b82b9118a2a0c133804907ca0fb446487010e2e08dc3a884e91799012661b834f06e203ac07c87c504921c4c21c8437042a20cc0c68048857322c445988b5102e086406b843d11921c0461b843907ca0fa438b881709de00045e186b4856f1d146ec42ad84b205dc1c842a78b8e173412c817706ae14042ed40bf89ba02fa0b2c2a71cf900a62e5870d02ca390401485d1114d0a9e45f859f1631096e2da8bcc81c31d142d0825b10e622d440b853b00761ff408480df01c2214c14a884705da287c29388c908120d74459429590e6381c458425b8b8a276a129c1fd0581093e37d8ddd0b92190409687ea849b2f34122c5b90a3228ba101c5b91531078e12c8a2e83c3001445f41cb84620f5425285dc83831d9c34841bd92de11144c141a98a0a06e20d3c6e10da6146c28b86b3075106762b389c08323081c0c8877708b5064611f820708b5060e01d8ea50a7501ee1d883a508b61acc11f81ed0012004c14082d5032201ea0b4c1f30b39050e27585de827700f46f441078762104c4b789b91651036633c89af0e6602b406c89f280d319e403440d98a0a00ba069c2370e5d029627485b50bbd02363f483890936125c24c404b87aa012a02ac2a309b6006c2a183b513ba256436f83a50d1e0152035cc3f0a1e1f1c3f9406980ee15e419840678b5e00f439940498602009e1e086bb078d006e1da806702821c1c50980d90ae2006c0ad82a314060294235401b80ce0364013804906c60ed4501829f00d203a415181410e0e04ec2b285c70ae20f9400d87e701a5009e024806702821c1c09d856503fa03642b5808d076a284c013882f09b2050c2f2880910822564474809d1e21009e033814101b215ac046801b076a01ac013866302d20804109817b110a03a40028107111d009e033870700d603642b585710092006c1da8153053e109418b83230f760b7436f865d093201b4013806082d3006c63b8048828734b4046413b80ce03642b586e10d96147c38383b50282284c36c89970f760a7c331806b054615c4046804907ca006c030852f08720804109817b110a03a40028027020f2c4c420887681db09740c840d98092036410083e50872006a06cc04900ce05041da81831b6a01dc03882ad0f760a7c15180ed0159023602480670e0e05041da856f011a0ab43dd829f054603644fe80ad067603b60fe815b17010366038823b03050236033856f00921c1c0a083b51b6a285c11d839713f90126033870702820ed439386e1009215bc156855f1b6a151c11d8a52809302340338141104a197c30f86eb076a0e94142801b012e18fc39386e10c82122c56b857100c2036423b8a751c3a2b6c2e384630092054c03687070622009c707849304ce366c2f6877b01d2294c43680711a42180206cc067076a1c9c370808d0282209432f86eb0c3e0e94142801b012e19042458ad70ae2054c036829f0e0e0c44509882f12c6198c0768884811b02340338141104a025c1da83a5053e01dc0f189e104b5023600d80670282209404b83b5074a0a7c39387070622284c0ad8adb0b8e02344178663110a03b40b4408d811a198c403408d937e222a00dc08d00a2019c09d856f00360ed438381411426036441c8111120e041c480810d15a221e209dc05100ce0ed438381411426036441c81071202006c0888907021a21e403581830276285c0f7829f015a08ec568808c827705041da8727104a1b840ad8ad6820f0ed403581e3003615c401c87070282))))) (q (q (q (ReplayFast.packedGroup 6 0x346202ac01106f21d9c4af82771c72283447880e907b601540c48153077619cc48a89b306b1022e008808b120e03fc0b088a312be29544518ab711e209b4338883712362e3c12a8c5b08f606240a985331b3a03b41dd83290ede0de44d5418981d22194117835912290586045801101fe241c45182690ece0f6c54188f081ff241c07f818911b103fe3b380ff069a0f844af82771c7223c424086cd06e603a4062891481b71c3c1a6858314ce0f140b0873f182e0dbc06d858b04ea06320c4c76713f5022e008812b0115060e2b38a4e82570f841ef88e51c722432045c08b093a04ac3b3817d8dca27aa095c08b002204ac04e816b0ece395a0b5c71b11ed04ae07482770cd62e3a045cc630002395a011c70f02f9007600e86d0802300444598767004622bc4628b5b1122022c45f89e50e6a336c43985d710a504861aa83f90e1e0f1460a8608817b166c0fb85e2811704ac4648121118a0044459868b0c3e022c37282b7004622bc1a68bcd0e5a146405e41658ece096447c809a82571d1409086e5004622bc4c780e91612230400182ac82431d1409540d38c9214c2024c3f10709004621881210f320214291801111621c6c01188af116a205c462806d11921d641a680491172154433587350aa6124c4398a4301a619a409f889104ce1dbc3c08a6f091618b4330861d0e71012601188af069a048400888b10092358c52140498242148c042806d11921d642188799002222c438d8049004622bc1a68121118a154c69688730a46021403688c90eb20044458871b116a2f342de846103361cbc46086cd100225f450883d7015e1f046608654824322fc00080111162393c4398023115e059446483f3179a16e409088b90f8a214c4c785770f3d059601188af002222c437282b7069a1c6c4628bcd0e5a360c0908519112222e414c865f0c3e02f668180d68093096c6ec816504762002008c023115e0f9c00889d310e602f437285c5087208644298049021e22e42bb8dbb13e227d2095c121117102f601188af002204ac1f383550dde22d440b88bf07060c0c46283e706aa200c1b78ccf0872074c05e87788023096c0b588c903c20d5c01188af07ce004445c84390402026a0b5c2370e2e23145e684e902d622fc090875b02ee22e20b5c8c3004622bc2188799040a076c33088b90d8e01a4448416582ca3762069c0d3046205963628bcd09d202940aac6970e9904ae01189c3115d034e21180d282470d6408689808243008c457804910a61b9400888b1024600042504011918a01244298023115e1bbc703887306aa1b94335849d116a205c4cf88b312a223241fc84d714ce182c3048af1061e230428b84fb0ace004407481550a7e11c4257828f17d1004626b830f14ce04841aa801115ee283412382e90d021fba091c2f51485012624e8049092e230401188af118a19ac5ad8891131e03a409188c900060f541264123979a2a84238894a80931274024410784720d2406840498ad62722012c6ff0339007e00f8025057900ce37786671369008e011804900660ecc42980fb076204ac44840ed8ce2313206ec037099902661038457020e1152019c0dd006602640248415119225bc21888b5102e08fc11c823310a600844394099809200cc20980990ece012204cc92b08b900ce0118523006603740b280990d9e03b204cc0490046026443980ed0d8a1c1c39788c10d62081a076c049063223241b1802306220e9c1d488c1023e0eb40704033804600cc0918873020203b2091c3e1009103b6019812307ba012206ec04901ba0dc41a783dd11610376024802302020f8443940338046037436d86cf074e0ea4660818301ba1b6c36783a700920ea40b584530046148c0b28285006603b4448403388a601444a289b9023200cc60d40ed864e12d415880ec82d7008c024811f040205ac18d8183045e3a8c429418390e62ab4080812282d7271c4d9894310a6155c43940e193fe115206ec04900460264439810101ba115422b80e102472c4c4584107845624aa070c28310d21d0a06ec02310e601246968206813302644588049160e2f3204cc049063223241df80230a46026442980fb01ba0e9408f815704022f64229845712ae112c78340dd8092000422a8457062a26ca04cc049045e000422b408b8cbe2312011c8bf0132038401188c9009210244b7841107ca0004458870f0b06012439f85c7020e291c460874500021b94024808b0ad6214c70380dc820f09644a185070bbd008e02484091162041c01140dd81ba28f44394107809225bc2098411137203ac2828679038103ae15184dd020d038604c88c9009222fc21888b5102e000437280e101d601444f283b113f6214c22d8873034e008412c81770322060c4fc40eb9122360c46240e180020124070889101d60ecc42980dd147a21cc07a812a81d722e40708891009203ac193892b0246214c7368532824722e444886710092072414280ed9cda0aea075c001009216644588023869e008a070c0010092014446e89fb052a214a06cc20704bd035e3a4853e816b1d842f989430bbd02660248761082a160c38b89690e06282c33f88c50cbe187c5e685e70bd623045f989a11122346445c83b101d901264628d83009101663728055800206da024c0550f3222fc02483791166214c4628059016a) (ReplayFast.packedGroup 6 0x186442780fb0f9101ae0c8808710ea018c37e81ab111d018e07e82c710f2018c0358ccf10f6203c1f788031a8206ce03e801081fb0b1c43c806310f6203c007406b858e21e42918005111e0214427888b110619842da84e910fe15e40e24063858e21e42918005111e21d4380826f010a213c43d880f100601ac08180fd093a018c438801b03921dd43b7879b03660254057813112b2164a0e4c35106de099c44541b3858e21e4042884f10ea203c43d880300d6040c07e849d00c621c400d854303b6143403b83b50dd61e5c0d98201041203b409882ff18be17ec5798b5901d211c40bd813d036f16bc05641b3901e10f421c830503921e2a031c0850cce349c0d98773164a1dbc3f2877f00c606dc076878b087207a455841b7865a20c207ec00110fe01ac43a82c710f2021442780fd19fe006c43841b384c20d441b740fd90fe199403582c710f2148c002888f10ea1c0413780850dd621ec407850d1e0618540db8b390b9e0b52035c2c710f2148c002888f10ea1c041378085109e1bac43d880f046e01ac4388667036621fc0ad80fd110e14347818615036e2ce40f382d58d7e189c72d837083670b1c43c826f0a460014447823705aa021442785790366221c0ed850d05ae0b6c05686a50a0613143b885c285b708dc380842515121d4216bc701052e10946e442d58e0213b2035c2c710f2148c0028875010a213c00d854303b601a41638879010a213c43a801b0a1a223c11b870104de1bac43d880f10fe3c0c2978615036e2ce40f386270c4a396c03542c791161d9c0c882d5003a058442782c7055a1efa16ac88b124a2cb20c8c88b032221da169c6cd175d0b462e185df0b8215fa167c2cf125e212c0b8888f01ea0b44477891085a305c444782d1115a03d4703898f11f6058447142d182e2223c07a8d7b12e90b3e167830712c507fe0ca81fe859f0fec4ba42cb82b619ca163c431069a1a7c5a788d0825f243c11f8810809304bc0244227844e062c1a4890e844f115c113818a81bb037406842c389d230820e9c1d305b90b06094899c80cf027c2d7806709110af6488886f00a222b200cc01700310aee46688d9010a21520fbc1f712bd0abe245849513da242200cc015001a006442e429d8c3e06da0fbc1f7121903162de80c485331bfc37c428d8e360f42069c5170ad6034a06dc3f901b5007600e8a2c831b1d740c6413583d217e2092c6490c1e125403b84dd017e2a4c4bb405b919a006c44b404d82e2223a019c95f12ce3b14445402580661afc64f401f8532007c14686670dde0de46a187930b1a190c08f81290916259c02680851c6a00944af404d8532007c2c68357051a199c3c98d4306f600cc1588379121a04d426b88f707ba0eec14e401f851a199c3778e6f1a861e4c34a80330c86011409481250c4e0abc182801f009a123a00fc7cd0faa1dbc3be801f00b501361468793009a004209ac28d0cce1bbc35f861f12ea397c1c3864307ca047c094848b12ce04d437f84e711790abe3c38c51198d0a76559858d07ca026448642998b1a21aa14ac4db0455013e008822b009e215212ec26310b108ae12e886b04562dfc428866d10ca202c42d86350c5e316c6328ec308fe11f431080f105390976115825d10b20a5444d86e504ba21643b38c6a852b0f7463488568457097442c81610456215a12ec26310de08ac42b87170eb221ac131886f083e1d3c33f8751032e0d7c2188299052a197c30f885f0c7e0a1445b83fd03f60ef44d783810cf2282412e872084572a0c3aa8010834b17042ee41478b8214740a3859d0bba08ac0d2429f8dca080a13cc2b910de09e442c801110d60abc1ee81bd9c72215a075c1bd01d501ee14f807a855f0d5c008886b178e09dc12f8865055e1404278885e855f00444358277165a0d5c1578bc70e5e097c43286cd057221bc13c8859002221ac13b8ec3057617641a289570ce61bd422c85df03fa13c42cd80ad085e217c18e84e10e410aee008886b04ee2b9442842b98e2e0d5c43580111d8613a46ca88c2856f366400842af8b6a3b0a14ac26d05290ab613b8010852b1c040cb8857093a0a5424b886b05ca3abc428429587120a5214cc6e90dd61bb4437886707121d6414ac8d71d850a3e11b84e711850a0e24d87a284c7202c42d826302ce215a131c27900da1cc40008e4f109e098c4354167835e059a13cc86b00da0964008806d04ee3464170866b02ee217a136cd950021098e43782131016216c21e8ee908720fd400883330375096e4b388db16b62292126c6e502ee09646fe424784c60042015c40d005508e632687610f55086e28086f0840b005c006801508d507de042886a83c318a423741d590ce02144ad41d394620aba0e5c423110507262e781d4838b140411b85da836f1bdc2468ca70d05069e4ac8750831b0edc0c689c7082e0cf422a419d919a24240018910832338e4008418d88ae117420c89b88313381c772417d82c20ec418c805110de23ec0b88e07111d05863b388dc825724344af888b0ece27a207fc0ed087a333c199878a81db082410d878a813b08944c44055802204ac02a808b01da24043b38e4f02fa027447540ed80aa17140008e4f1cae1c64076809d178903b637286d90e3227d429f4055920e00444af8277165a1d9c4af801104ee015446c89fb18ce)) (q (ReplayFast.packedGroup 6 0x2612013c71717ae19ac32f82390f61009601282b90b6a096449981cb0b3e03dc57940258b6a003400b801508d611b412c87850b3e16d40e589331b3e061200fc897010a228a00cc01f0dd600640088277003e1bac596801980321c5c1ab8bd709d216d43ad81c50bb61774067898512be24f427b804112a6009c125401f80221c5c1ab864d11860a3c2748bd317ae005c006801508de11ac32b808d0e7219740124019803e139c274801117a62f5c00b800d002a0064237846b0af20f543d889150cd6090c3268739011a00964bf8c20803f1c5c1ab88c3004a13dc28385010aea010400f83d50ade264c41e898512a626940aa802787ca0d5c38b88c30da61d2c11080110cc2237c421892711ee0d54332848d048616143158187070a0e0c01384a9025a0a44173847908e623b2020c701034d007e15c83570e2e00942ba85010a0e15cc461801f0cfe0a643a6875301561b4c4a980110d521a84020859d00322f4a020c25f0a4607d4056832107c60ee40e18055049a377c12d8211009234cc557893c803f0d5c38b80250aea230c280815b003e24345e98901103a187c4d080411211007e38b835711860094280815b0aea0064020802500320d5c38b85750a0e15cc46180ab04be004441a85190d2e1aa4350875312a607d4056832107c60ee40e1824d1bbe084400f80499756237a012c71706ae012421d87510ea61b4c33f868d00ae009405680a50b7e0a5c0f5859d0031029638b8357118620f42ef80a5030a00642bc89931342187c5eb40258e2e012421d83570ea21d4c02b867f0e02230c0e985df014a108c0068c0100320094610834701262cfa0e9c71700920d5c3a887530d1a1c04461809d052e033406480630572004434983b903a608440fbc2691a3d076e56f898e80af1a3433f86d30e2e0d5c46181db107a08b448689090bbe187c32f8bd30d2618ac0f589a1015a240406485fc80931c5c1ab8049014207dc11685df040208ec04e8057120e2f4c123823680af018c15c871706ae230c486865f0c3e1bac47e80af07ca148c07b8249083e0aec0ab815d02520884484867f0ada18fc480837d00ae1b9a124c0630572381c47241f780921c5c1ab88c303ee021413c85790ade08ec4c985df014a072c0c286650492262c380829d17ad092620f8735180107de024835703ee0f5411d89330bbd07de02480a10e2e0d5c0088019014a027411b841f048e23646cc81f6848f097c1e58834846f1c5c4d283e304bd012638b835712a601244d2825f04b20f542ef81ef048206fc02a88350031012638b8357118608dc04282790af2264c02485b5048719845eb40498e2e0d5c4618237010a09e42b7883d0af2264c4ac895307ca1cc42ef8201049610a43a582ff04420044286866111be210c47b83550c2a012421a833317ae1e3c2c28586846f25644a983e50e2e0d5c47e882311ca23341aa890d045a177c12586c50da61bfc6ec890917a62bc43158279037e15e403180ef120108b62da8bd284430d5c38b8299046e24e41168220846f148c28083570e2e0a640c2822d016a0714484857903a908b627483570e2e0a645e5422186ae1c5c14c86dd118506162da8bca821b00441b38365021a0d7c43e84d91b322f5a091c221030904360868123001908860bd85551a450876328821c821b08dc1168221021a1b6c36a8759070108de11786cd1cfe0004240410d8462088408686e10d9a054c025806d1322379c2b585e11a02003210ec6d50dbe0a842ec83cc8423224c6cc88a8840f05fc25e817a83cf1a4c24c419d86ae1b941f1821c827309dc2918139112e34b4002826f1a32311c025865f0586230a09cc27702722aac4284139820206b413b837500020d3c1a682bf11260f7430c4029834a012c29180051046000413b858302a6079c296890102721afc35e819d112e19b42a9837301e20564014852908fa22ea0cec61f09361adc30e804b010e24240ce85cd09b60a8c1e6867f1c4904e60258523000a00040f3852d120209dc103889702720de40ce8b2d010f15c43248495010e29b4006420784ee361a09cc523000a2334031889700b619e41da80770a86081c0ed84db0546169441489a302721d8c6f8420780ee0ed433c852302a6081c32f8849066a2232103c50d00c6148c00289c51aa21d04318811f0e360f7c23889e3149206da0f3c0630a460014211838b0a5a24020e4c66b04a906960808d7c8217170c70f810a821f043c03141918b6a06920b8c571010f1924043404b809625d206ace4f00c5012e15b804a809b0354490404b832225d413e88ad009a238c028891100960ed4497884b02e2018c6968c5512c60f940e488fb06be09b450341c98aee018c62a8ae3060a01dc589843301d206ec1718d73015e090a026c27d11c601340e48911009609f445688e3059e05c44378063076a2b8c62a832707ca15820e4c975048e2502026c431059e0af2025c975002238e416788fb10de35f402586e512c60404026404b81d2012c4b18101188e018c74984808357082c0314191859e21ba0b3ceaf104104be33c85408133081c097809880c700441b6836f06ee1afc074888b00c622143198a8d110503f60b3870f07da092205fc5170421021e26e8077017e183c4bb406b83c20e4a031c0630322021c43a806b10f20f744ae88710ece) (ReplayFast.packedGroup 6 0x185445486510542194a02ec2770f7100ee1f081d100e6023a01ac01f06ae00942da803504360f54122403584f20d5c0128719003e03641ee8a3d00530624031401f803e00941ab80350022146437280290b6a017413c83d5136209144f8803b09b2026c074816f02da08041148aeb13b2263c449405d8032012c00f802506ae00d4008802900ba233c40d88df134e035434f405d8e3214642da834d07e61f1472a837100c603a47278183024223ca00fc02506ae00d400886e5005216d400f890d04ee3464335866d1202225c28081770136057c2ed89f1052e13ac3f683b90e6500d601480250032012c0208035120e02dc01480190096009401a88cd120e010413c80a3002100d60368005134a054c46c83f30f8a395403181d50b820172014c0250032012c0898041005201b400289a5106e246c1af835d00c600441ef8a21018900a6008805f0226241c00c804b06ae00942da8041019a007c014857f0a02363432e815f0cbe19b435684db112e0a8c04e84eb0b36168c05681b90e4200dc06180350c8e1d8c14080930f4e004c39581191ca1027600c804b06ae00942da81130082241c014805f1b1a007c066857f0a02057c055809d034a018a089c0cd02ee0044089890d02662402089c019009603341ea8279004a1c641ab80110a3216d4374811302ca308c2e3859d030e2cda089c155004a017c066818507aa044c0ce8140830b0f5428c80e5030a13ac41a419d819a006402583d504f20d5c01285b500be05dc24b801107ca10e421b820104160cbc0318e4f05e61764151840b0d2e050c4a74113804a146438c86e50b42136c02f80cd02ee125c1ab83d504be16d436f835f06c622ac1f184d9077a044c29f86a7034e06741cb81e70745069e35981cc833b0e9415480ad013a13ac0ff4155819a006402583d504f20d5c01285b500be05dc24b871904be004428c86e9013e141c0aa85df0b8e308c0b28185033a050436f835f1156069a0cec09f01420f9421584391c9e06aa0c2c3d5180a0534004824c82cb059410580631c9e365447b41659892365449388f701ab0d7406a41558402168c05a82350872312403183e307ca0d7c0a08d95124e0d720a0c4db036a1912066c357004a16d400f8719019a054c0a086e50a32097c122820313e200ec0088501013611c409385db0402071c275859b07c628ec12082810142032417683d907ca10e448682771b1a277c0aa865d05460b620a0c011019a00640258357004a16d40a085010bb6059403181850fa2241a0c2c1a50081059601284eb0032012c1ab8041019a017c00f81410a02042c04e8d8d02bf197432f86f2828301040968133126d04b60208005037d033600c802504f204b42cb80cd00220e6c0a040cd804a04b42cb84eb04f2017c00c83570b6a0334280810b052e00440a086e5136206744f8803b0836057c0b782a509b105060b2804a819b0334025412d84f200640258357004a16d42ed8501019b0914096405f804a170428e870700be09e40a0856f0abd017e00c80cd0022017c0c241bf815224020c2c0250b6a170438c851d0b3a1c1c1ab85dd0bb6156c04e81bf0a02056c32882a90e5e1a84067c6c9079903360a980250b6a170438c851d0b3a0d5c06785dd03d60332067c0190022017e2b6805e819b1774067824080bf012c2b3804104ee24d402f8900816b1acc07285210b39007e008801900960d5c01285b5038601040c28153003e1c6405a872f0d321aa435186c90d8a0b442e185df0ada13ac06689af000a07166338d8c816b00640258357004a16d40e18041030a007c19380b5120e02a448081550a02050c4d740b5809600144d283df0169070e0c28357004a16d400c804b003e0c9c38c825f0d52177c27589af02aa10f41058063086e0f7c1f681a7912a360c47b4185803e0d5c01285b504f2061428c83d50136078a0c2c2790032012c096c04100da241c05bc0290021007e00c804b06ae009438c80b704be0044020801f025a09e200fc357004a16d438c80b70e5e1b2c36286c90032012c12f80410d461a640088201064e06142e0859d0f2a0cfc18a801f17560f320c2c041087a03360a989091b1a197c33683cd112e0a1415182c1057502de4b08019009602dc0a982970462004418983e3019a0f540b2c041025b01b40148906819b0d5c01285b50e320064025812d07b2166c066412d8d9a1b844c0835f0076010403680f79b32233205bc357004a16d400c804b04f203dc05b81f1019b1aa42ed40b7819a26bc12083df038e03cc05b815481ef03344b080250b6a1c642d180f7025a26bc12080ad077a06fc18a859d074a147429086b282ab1c744de412d92c207ac0f6859d0dc21b4c16483a881ef168c0128201064e10f448688cd16b6225c4d781eb044a20d40ed8062816b26dc03140258032012c012827280832434002895e804b2f5c01280410cda3082034c65f0cce22a2012c0410eae0094020865d02ca02d45eb4025808200945eb8915002e003400a81e108d6004433587f7115601a460080a304f102d633587b0814b2d24158808d8d3e368c1b74057847a2d72024c18904f101060088bd7004a0104013c00d002e0054235846f17ae00444558e75184100961368bd680330064008802509d22f5c0138d8c808336646004025804a00641ab80b50eca))) (q (q (ReplayFast.packedGroup 6 0x343e182ad027d04be24d854081cb039441a81fb019904a604c8652824b330417682510e41048637287ca804b00944f8411b812a031208cc0bd018d045e00880f1022738e447240d583f60352086c1ad07c5042e0d6811a812706b40494063839e018a081c22300c503fe119806281f308bc03140f187be018a076c3e100c503ae0cd806281b31cc421740d58e621792066c7310bc1012e3a6804a818f1d4402540c58e9e012a061c4210095030620c804a8173105c02540b7884a012a059c427009502ae2f3804a814b103c025409b882a012a04cc3890095025620f804a81231d64025408b8c9a012a042c70100950206374873a8043007c010406d8dda286a034c4db0b4d01961a3812e80b317642d24005800a01b2023c06d120d007e218801f002201a40238063010a01b471c806500b2239a032c01100d2269c1a88d7d01f2086462487f1087210f4197833304ee026459281dd03d21dfc03286030cd6129c12a4069808e018c042806d00d2016447b4069924e210c47a8010808f00440238927108601a410580f5087a1f141b888f506660cac1a682b480d3011c493884306b9011e105843d041603d43e2830506ee35f40ae835b182209c405c84ee808b01a4045801104ee249c0368045100609dc059808111bd01160228047133a206a045c06900da022c00880b310060dbc6a08351119e206c3b780990fc6025410484df0c0613fc09f88de80d3022c008806d010a0244380822b0166200c052809b04122bac300843907ca07943818c5f003622a40348b4b02b235f2052c5830086011c77f801b14fa204a04dc08501221c0411583790e6234b4031809b08c630e463d82b301d2167c00d889917922bac1978ab704d2349c203820111ce0c241ef8bdd05ed026e40180b3010a0244380822b06f20264132876f0f2e04c462f801b169502661b7835114f61dbc063843d086e03b418482f88103333c6a0807d01021e72045c08b0b8e01b4137809101321c04000875107ca107c40f88e7002223dc05989a7087210dc53d8209018d0266036808b0b0634b40528135069a026c63c891d07de0262052c0630862232c15d83df021a063c1bb80e9018a300204dc04704de02442e38001118604d414980999a82026c04c84670022200c03e409b88ca14440d94099869a160c09a86c30b12263c048873101e2004403e80ff09a21c52048c6fd0095022e036810310060d3c00889a71086249c13540898dd2308a040cdbd018d01b64af80111b2a01b4025808111b2246c41b870307ca003a040c01112be01b402587010eb226946ca819680db006448d806d01820042039c5770249017e0c6804a80af03d407d808b00c50106020895f00a700641f08d2d00c5012634b869302f100fe1a0845500771944190840a806b0bf417c8089032500a62de8062804b16ec031401980ae09e4012871906ae16d400f80350076018c07a8073007e15fc00c802907ba0264487872f0d9a1b1416989870b3603940d08cc10156176c49583af04021a841dd809d02ba014c5b68aaa803300d40398057007e15fc00f801906ae027c283823f021500a602b8279007600a201fc0730076018c02b8279004a1c641ab85b5003e170428e859d0092141c354803f137625cc2b9818907ba275201fc03b004a16d400f80490a0e024428e87190b82167401a8073090a015c08b805f07ba06843a18161015a0bac13f8081007e246202fc049003e1aa401285b50e3200d402b827900760d5c00881470b5a0ec402f407b96962942024c049003e0d5c03980250b6a00d402b82d10402147438c85c10076018c13c801100be176407a8157023e12ec362872f07ba0622024c01f06ae01cc01285b5006a015c16889430a3a1c642e0859d04f200ec03180110dea056c02f8e0513761594362872f07ba0122039c0250b6a0d5c28080730b82251a039c0730136140402b8357003e00641a2867912ae24c4075807b038102764c788d8813700d402b82790076018c07a8011013635f44af409b8a0200941ab85b500ae09e401d806301ea004404e809b0252055c10085250bbd027600888db1b32259a04dc1a511bd01ce02b8279006a004402fc20f00ab07144af403b8032015c13c802506ae16d400f8035002210c41f0821f00aa017c28085df09d6166c495803b039e074422c87b70ac6255c0398277013619b45c987be813730c444a407384f230c447b405f86ae00942da8719003e0f8439786cb0d8a087c0398057006a006416885070d5200ec22c859b033606540cc896f015610bc0a583bb0596159202bc0250e320d5c2da801f002210c411e821b00ae15bc24b805f035a0f8402a872f0c32234403986c90d8a0edc0ba81cf0b3606542db892b0d421a5c22c839307ca026c5b488a881372eac330889c80bf017c0314073803e00942da835708ba24ac354814280bf0d5c01285b5003e086c01a801100be09dc0398a831041023e0808e4280e709dc00e8d1918ce3ad409c405f803e00441ab803512be266c47b83dd003a017630c88a91692237a02bc357004a16d400f823d006a00442e185dd0a0e13ac2cd892b0076017c02b861708b2243c02e80a51151017e1ab80250b6a007c0088035047a086c0c885dd09d6170c283859b007602b42e3849707ba01744af893d11ee259c1a7850d1352) (ReplayFast.packedGroup 6 0x1ca436586c50d9a1b24031803b092a009c040849b0ece00fc1e68cc10086117422a812f03de0c844b7890f01b1010e38c80190ece0d24495898717be038422b83a9015e040a01fc0350e521b14366806300761254013871900321d9c328864f0d32117422a89c703de033405680b501fe0eac02140358076018c3b38035007e117422a81ef0936012435684b900b20402024c6510c9e2cac056403f8ece00640318081004e1c6401d872f0052165401a845d007e115400884950936010c30c822b12de15f407a85050192133402a847113cd010e3b3845507ca018c01d849501020064057890f031604bc33f80f915be1aec1b8403f892a1b5426d8217025e245c0574035804e1d9c38c872f0b221654014859f0022018c01d84950b0a020424d8019064e0d141a4834112561a6401f80350daa136c1e980ea806b075c01a83cd0dbe0f4c6f880ae806b02c466082ab0e8608ac10680f501aa01545708605008602ec48f88a517f200d4479403f804e1d9c38c872f0052018c01d84950102006430c812a8077009c38c808100c61d9c24d801900761b1432484db0e5e00a4024803f02021ea42be812b844e02ba080c5050d5228540564049804e1d9c38c803b0d8a1cbc2ca802909b6192436a808100c6126c00c80490afa1ea428283d3015d012601387670e3200ec362872f0052136c32486d50102018c00c80af16ce243c2238049025d02be057800311b2266c46540af92b61cd446d4049876e009c3b3871900761b1439785950052136c32486d500c6020424d80190cfe194434b8049023a1ea425f803707ca041c1e980f90e1e23c435888f280770204031849b00761b2408083930ca204ac0578131076e0aac0058489009104c6031849b00761b241c98651015e271c3b3869908b902be0958063093600ec36483930ca20404040876702620d1405782cd058a285439940af81020064031849b0ece009c01d86c907261a5c3d4857d02023304365812b02620d142c186510cfe1b3438c8585093a131c2448037001228e42b285c70b3617a41eb80ad015e03441008a5b0e76180c26f870b0ed904c6328876709360aac1dd800b09121a6434b845d1a4a131a095c063093600ec36483930ca2040436580270e321d9c04080190c3208ac66086990d2e1d0c3d4857d0256370c2b281f1015a062407f412b873a0e54070404f8fa61f6201dc0270e320204031849b0ece1cbc2cf80290b22163c095804f016200ec09887d902920e741ca892b08a904c600c87670c3208ac106872f0b3e15f409a403b80c61d9c24d8019055623fc01d865108b21ab41008132816318a412b404f8256009c3b387190e5e163c2c8808100c6126c00c8931054204c42b2804f015a019c05883b70af9013e1a287670e32330439780290b3e0064015813903de11741db82cd0afa132c27b8605041a21ac027885682730d143b3872f0b3e00644d684590afa080409ac7a9026713dc3024131868a04c409981f9015904ce04f8067076e053a098c34516a615c4098412b804e1d9c38c872f0b1e164404080630936006420586510d321a5c3d4812b12620dac2be87d9026328e40048145091206da095c0270e32018c3b380810936102c34b87a90e5e163c2c88029003204ac30c822b0afa08343ec811f01ea055a095c0270e32018c3b3849b08161cbc2ca83a30dbe18a432882ed07ae1a6433f8029023a0f9407c870f112a059c47b411d88aa11644e383ba82031b2436283a2804f005c00a802681f72d2c1b740f98b061cf2013c00d004d03ae34f8adf06e103564828294804f018c3b3849b08da07842358469100e035432482830362194401382ab0b5e0d140b880ad147215940fe81f108b1009e4558c210cda009a06ac08100c6126c00c87671796000c6008619115615f426184c90a0a01e2040c06300321d9c0698081177e005400680170f86117c06a8bcb0006393430c80211135035605f80d50ebd020606986e509361cbc4fa86d70db21b3c3848537040a0e4c2b4867f17960a9c04040d38dca0472031c0110ece018c37285230862034c75a826906ee2adc5a48d19127a23dc46f805707ba186426a40d380c61b9400c876701a609dc099889d01d603b45df89ce81d7244c416802110be00740288a5081a7018c2918431025622a400c80630ece210c493802110d6007402888f711be1c3c00183f901a6259a031c13101f603e400880630266257a031c0190e321d9c69680ed00521cbc29686cd11520d14339814100c6399c58988f680c703ac0d183d307ae03fc1768c1d00c503e607d81311d6a0ac40088b4b027203a455b813512be010447b8e67020203ac07c802900c504d627881348273218c00840fb927a03ec09c889d1d6a319209cc0fb127a04e41ee80ed1626208209cc767026224f449b80fb02860d142ec8019027211540f781470b52052c05083230a1227420a5c431138e02b442f80c9132a2de20a3c7190ece00a407f893f0e5d050e1d888d3055a283209cc007131e234a07dc93702621d9c09c889d068a040407d80ed085905061db80f908b904e6074810101f603b4014885f002203e455b806301d623aa09ac271106e246c2188057026a09ea098c7b10262245209ac837123600643b38d990042236414a80510c32228c1ee816682632f5c00c8017002a)) (q (ReplayFast.packedGroup 6 0x360c1398d95048a294442480159c722252007c019001e007c131400f800a00542188577004e084c01185170e8e00ac014881b001d00a628b80288057233c014c26d0fad003e2188577004e008c00788c7112609b40394023886215dc013801700460a2c46d4023802e247c41d801b118e229200bc2130dd2150c2e6843d1a1a3bfc7748c55144e0fd40dd4015886200142bb8015004e005c4b3800300460d7c46f40278dca043c012827280473ba400188df0b9a249c42186e90426231c62a8ae309be22a41f283f5144e1ed40418a06802f001429185430066249c42188c71152006c46f800f87e6003a00ac0151086249c07e88f6802b001400a8d8507da1b940d78bbf021e2fec7578b09114900562bb86e500ee005400d83b50b9a02244108bbf021e14ec0c0850b023e01b200ac0150aee1b9400b810f0a761da429c4017826e315200ac4310b7209ca009c085016e0312006c0850235002600487670016026404589cd018a030449580b9015a04bc04d80a507ca012c006858f0156004439784970d920e4c24c85d9050a2474046400d8ece002c04c808b139a031405c809b001a081400a801703c20e4c24c85d9055500263b3800b0132022c4e680c5014a008c2ec802b00461764005808b0ece273404c80c5088610fc0768011018224ac05c80ad025e012c2e3809b014a0f9400c858f0b36165c0558497004e00240098093090e0aac24c86df0d42034403f802904b602344bd811f01ce03a40b1809c805304245504027803205440138a2f0b021a840148aa1006205ea014c11102e6024c08340278af6096c0468ce5004e05fc6da810a804f214455b88568047002c0458767139a02640628443087e03b4060892b017202b4097809b014a012c356872b019636842cb80ab092e102c05882ab13e60b7c004803d0072048c55081db11a6236446f80a910a9002e031802307ba002c01380290936136c0068205002a01aa014c0190e4a1cac6008da1001a005400b80030c92209a013c00b004603b400883dd00c6126c3b38027125604bc35680ad005200b4021840b054201ea016c01900f60a8432c80ae80530aa433a841105e1009e38c8029004603b400883dd003200bc0fd81f3004e20d4369851d005a02bc09e803a805f027c01180ed07ba006401a85190a3a00bc4b780ae806b1c64014806317be010401786e5006e00d401f8c88808712c425b829e806f1d9c4d68036806b018c38c802917be010401780350016018c24d802300220f7403d84db07261b7c021803f01cd00d6031849b0dca00a401183dd033e00d42f8857709b214ec30380e90d3e0dc201ac043004603b400883dd09b600d2021c00b00c6126c1c981e109062a8401fc0e915a500be005802301da0f74031849b003200bc016803e808317a43ec403f815e136c1c986df1c5e2f62017c023014e002c076801107ba018c24d8019092a00b405784db005e1b7c1a583cd071a00ec4e38749040d00be00c83dd01da02bc0088e2f007500b601180ed07ba018c00c8931015d002e34b800a804f07ec0b4400b8052008c076801107ba018c24d80190ece1c943958699005e002c013803f0ad201040168043006a136c30382870a7e27d409380e50dc6077c1d7843f0755010e2b48535022a131c00a8da500f2027c066402d89060034263802d15410106031802f0ece006424d802301da00a4392872b0d32002c013803f040a085c32384b30a322a8437180e9066d00fe52580f3053e146424181151b4a037c07180bf019a027c5ef81f100f2116c26583bb042e193c1d74027801600bc34c80230e56194401480ed00220f7403185f10aee271c0498a4b053e2cec013807a801700bc011872b0e4a00a407683dd00c6126c00580370aee359201bc0631262008c076801107ba00d634f837114a203d43aa400b9262081410b864f0c8e14641b58c890dc6038c08a800b06d100be01180ed07ba018c00c803f126200bc24a80ae805f018c01f89310d32008c39587250ca200a41ee849b00321ea401b80350e6e0edc03b802f13e500d62be80350c92368201bc0670b5e113c01b81a8807f008c076801107ba01044108d83069e023c451403b815e08ac07a80550b522bca01ac0ad0afa192428e85e9009e2a2a015cbc518423abc5eb40298e5a008a013c1270d11008e03180190ece020401387190076125401f802b00461b1439780af0051008e015803f00c600ec24a80270e321d9c040849b003210c4057802911a21cbc3648003004623ca015c03500c600ec24a80270e3202043b3849b003201640218345076e15f403a86df0d9a08744c083650e5e01bc01580490b2a02b41e785050892037203ac3450e321d9c24d80a10b2a06843978673015a141403a812501ba112414640a1868a0f4c1eb80a10249016638c87670daa1b1410b872f0b2a2d9c1e98447025d010e0088043069603ea024ccc1063e0f32015c0a705da00aa021c0270e32010c04f81a107a5010e01d80270e32018c3b3892b0086193c660812f130d010e031892b007e004401387670936010c1f2890f025e19fc07d86bb01f1010e38c876716ce04743978651019d00fe008803500c600ec24a848b004e1c6404087670032136c30c83b1045600fc3a18a5f034633040a6835f08120eba01fc05513da30c44794035806a) (q (ReplayFast.packedGroup 5 0x26400780650026003200fc0a310b1006e00c80170006004402289cd0122008c00f81bc802f005c01686e50022043c001827717a62a8400d89010cd6174a016c0470006004400b8015005a0062018c29b06c237c44ec402d812209dc41189cd027e24046ca808b0132003c032804b03fa02b40618112802f006402286e5177e043c00189cd002200540168471003600940e48016804b3664001401b821e15dc01289f4802f234c00b8543003500b63728aa11252283c29f4015804e225c4e68019000600440168091002a00be6ca866f001d00560118014805b011444b402b81a62f4a014c099001e094c025400f8116003a013cd830005005e24b8061002d007604c85d90d59005e1518128801b02cc0564007810a0a2404a801707b1000e0008003121a00640228011000a273400f886b004e001c46f8085003a0434109835f012a00340638aeb11520ed44aa87dd017a0c7c1ec401d800e237c001890d003201143728523002200144e6801f10d6160c49388430066008c087854317ae23dc5898025150615dc5a5827504d624f424b8214800f000c4868019008a009c00388f7021a000c48683e7069a006402285230022007c493884315060dc413a8265009a0412003c0110006243400c8045000a273449388430046001c19581d9199e01f46a040078032000c4868005139a0114571802280071d9c4938843005600640168007004221ac02883b711be000c39a896712be1b9428b856b17ae0d140148244800f00ac076801d11be0ec400380ff020625bc50e401d803200b4218834d0006259c00e886b17a20dc44af80e900ae1b945df8b0912790076008802d003200ac4938843003a036c47b402d805600b4435802f11be05840be818901d900be017895f005a21ac01382f501d900be015802f11be058447b834f02fa358c076402f805a336c435402d803200ac4218051076e007446f869f00be0044396872b005a257c004834517ae1464014893d048a14bc2b5836f01ae259c13a8471090e123409d84a9050a13e4127402d8056014c02f402b915223145a5802b10d62aac4af836f069e23dc0b581f7004500ae4628b4b00560f7454188f68057017446240298cf21aba013c0d317ad005e66083a6801f02640624005801e006400b893d124e210c07e816b11ee10c400f825d000a00040118c55118e0f941f988a911be0ed41af801b05de1752011c6e5004d005e00c80050dca0004011871b002e009e5df80f10e5d005e2188005002209dc00f825d002e09cc122856b1a3219ac49c40238032008c1098b4d1041008e0028431002209dc00f825d0dca2efc08783c9092e) (ReplayFast.packedGroup 4 0x110032001c0028001000609dc004800b11fa208c010825c8013002400182770017346400380030cbe002a004c00304ee3464001865f0cda0022000c027003200340078007004a002c00380050006225c12e88cd000217647408e39022e239409087cb008e196c157812c801f00640068007001600260038005112e176401288cd00b60a8c26d83b50a86268c22888e50012125c03483e517f500261da84db0bb2223403b8031050220a409e8818800f00440068009000d00366ca8002800f004c001800d0022001c42c80f51af9001e00a80190026005c0018011139a0244003800f0116026402581fd135e00742848071109a03da003c0150032004c001800d00222734048801b008e00ac08682771a82233404283b5012e0d7c04a8119000d006e0098017120223f4411800d01de000a00bc013002a006c42c80170132022c4e68091001e019402583e503fa02b405b80c306422334472865906aa2bc4484401b802a003400c89cd0122005c0458099010e003c032804b005207f405680c30ce60434397401784da000a009c019000600340088091139a00ba006c019002e006c008801500062734048800d008e008c089400d812209dc41189cd027e240400f88cd165a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h60 h64 h118 h120 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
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
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,Z758,Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z192,Z3969,Z192,Z192⟩,(R (R (R Z915 u86 86) u90 90) u114 114),Z1735,Z2817⟩,⟨⟨(R u26 Z459 26),Z4067,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u7 Z1132 7),(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨Z596,(R (R Z1362 u28 28) u155 155),(R Z2274 u124 124),Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3908,(R u1 Z38 1),(R u1 Z38 1)⟩,Z785,Z1594,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z321 71),Z3989,(R u71 Z321 71),(R u71 Z321 71)⟩,Z950,Z1822,(R u120 (R u118 Z2897 118) 120)⟩,⟨⟨Z496,Z4088,Z496,Z496⟩,(R u71 Z1172 71),(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z641,Z1386,Z2330,Z3446⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z805,Z1634,(R Z2618 u179 179)⟩,⟨⟨(R u7 Z344 7),(R Z4009 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z996 u28 28) u148 148),Z1861,(R u57 Z2928 57)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R u120 Z1217 120),Z2169,(R (R Z3235 u64 64) u191 191)⟩,⟨Z683,(R (R Z1468 u30 30) u157 157),Z2368,Z3612⟩⟩,⟨⟨⟨Z162,Z3949,Z162,Z162⟩,(R u26 Z866 26),(R u37 (R u1 Z1666 1) 37),Z2650⟩,⟨⟨(R u65 Z418 65),Z4045,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1023,(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨⟨Z574,Z4135,Z574,Z574⟩,(R u121 Z1276 121),Z2220,(R u120 Z3299 120)⟩,⟨(R u7 Z719 7),(R u126 Z1542 126),Z2414,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,Z768,Z1580,Z2468⟩,⟨⟨Z267,Z3973,Z267,Z267⟩,Z922,(R (R Z1763 u102 102) u114 114),(R u120 Z2837 120)⟩,⟨⟨Z470,Z4071,Z470,Z470⟩,(R u7 Z1143 7),(R Z2059 u102 102),Z3105⟩,⟨Z602,(R (R Z1366 u28 28) u155 155),(R u37 Z2290 37),Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3913,(R u1 Z45 1),(R u1 Z45 1)⟩,Z791,Z1600,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z331 71),(R Z3993 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,Z961,(R (R Z1839 u44 44) u164 164),(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨Z503,(R Z4092 u114 114),Z503,Z503⟩,Z1183,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R u118 Z3201 118) 126)⟩,⟨(R Z649 u69 69),Z1390,Z2342,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3930,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u1 Z817 1),Z1638,Z2633⟩,⟨⟨(R u71 Z365 71),(R Z4016 u86 86),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1001,Z1868,(R u121 Z2932 121)⟩,⟨⟨Z538,Z4117,Z538,Z538⟩,(R u120 Z1228 120),(R (R Z2191 u44 44) u171 171),Z3253⟩,⟨Z695,(R (R Z1472 u30 30) u157 157),Z2383,Z3635⟩⟩,⟨⟨⟨Z179,Z3953,Z179,Z179⟩,(R u26 Z875 26),(R u101 (R u65 Z1692 65) 101),Z2657⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z579,Z4142,Z579,Z579⟩,(R Z1282 u90 90),Z2251,(R u126 Z3306 126)⟩,⟨(R u7 Z725 7),Z1555,Z2421,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3898,(R u65 Z26 65),(R u65 Z26 65)⟩,Z773,Z1584,Z2479⟩,⟨⟨(R (R (R Z297 u69 69) u86 86) u102 102),(R Z3980 u86 86),(R (R (R Z297 u69 69) u86 86) u102 102),(R (R (R Z297 u69 69) u86 86) u102 102)⟩,Z932,Z1788,(R Z2858 u117 117)⟩,⟨⟨Z481,Z4078,Z481,Z481⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨Z626,Z1373,(R u101 Z2307 101),Z3388⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z797,Z1606,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z336 7),(R Z4001 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,Z970,Z1845,(R u57 Z2920 57)⟩,⟨⟨Z514,Z4102,Z514,Z514⟩,Z1194,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211⟩,⟨Z665,Z1425,(R Z2354 u62 62),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u65 Z843 65),Z1650,Z2641⟩,⟨⟨Z386,Z4037,Z386,Z386⟩,Z1008,(R u37 Z1883 37),(R u121 Z2936 121)⟩,⟨⟨Z545,(R Z4121 u114 114),Z545,Z545⟩,(R u57 (R u26 Z1244 26) 57),Z2198,Z3260⟩,⟨Z702,Z1495,Z2392,Z3647⟩⟩,⟨⟨⟨Z184,Z3960,Z184,Z184⟩,(R u26 Z879 26),Z1712,(R u60 Z2667 60)⟩,⟨⟨(R u26 Z450 26),Z4056,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z586,Z4152,Z586,Z586⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2258,Z3321⟩,⟨(R u71 Z740 71),Z1559,Z2432,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3902 u86 86),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z777,Z1589,Z2486⟩,⟨⟨(R u7 Z314 7),Z3985,(R u7 Z314 7),(R u7 Z314 7)⟩,Z943,Z1814,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨(R Z490 u90 90),Z4083,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u71 Z1165 71),(R u121 Z2096 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨Z632,Z1379,(R u101 Z2316 101),Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z801,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2606⟩,⟨⟨(R u7 Z340 7),(R Z4005 u86 86),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z991 u28 28) u148 148),Z1851,(R u57 Z2924 57)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R Z1206 u56 56),Z2165,Z3231⟩,⟨(R (R Z675 u30 30) u142 142),(R (R Z1443 u90 90) u124 124),(R u126 Z2361 126),Z3550⟩⟩,⟨⟨⟨Z157,Z3945,Z157,Z157⟩,(R u65 Z853 65),Z1656,Z2645⟩,⟨⟨(R u1 Z395 1),Z4041,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1019,(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4131,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1251 57),Z2214,(R u126 (R u120 Z3292 120) 126)⟩,⟨(R u7 Z707 7),Z1499,Z2406,Z3663⟩⟩,⟨⟨⟨Z188,Z3965,Z188,Z188⟩,(R u26 Z884 26),Z1727,(R u120 Z2692 120)⟩,⟨⟨(R u26 Z454 26),Z4060,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),Z2022,(R u57 Z3014 57)⟩,⟨Z592,Z1341,Z2267,Z3325⟩,⟨(R u71 Z748 71),Z1566,Z2437,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z761,Z1574,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z247,Z3970,Z247,Z247⟩,(R (R (R Z916 u86 86) u90 90) u114 114),Z1753,Z2824⟩,⟨⟨(R u26 Z460 26),Z4068,(R u26 Z460 26),(R u26 Z460 26)⟩,(R u7 Z1135 7),Z2055,(R u121 Z3039 121)⟩,⟨Z597,(R (R Z1363 u28 28) u155 155),(R Z2275 u124 124),Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3909,(R u1 Z39 1),(R u1 Z39 1)⟩,Z787,Z1595,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,Z952,Z1825,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z497,Z4089,Z497,Z497⟩,(R u71 Z1175 71),Z2117,(R u126 (R u118 Z3186 118) 126)⟩,⟨Z644,Z1387,Z2333,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3927 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z808,Z1635,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z361 71),(R Z4010 u86 86),(R u71 Z361 71),(R u71 Z361 71)⟩,Z997,Z1865,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1225,Z2170,(R (R Z3236 u64 64) u191 191)⟩,⟨Z684,(R (R Z1469 u30 30) u157 157),(R u126 Z2371 126),Z3613⟩⟩,⟨⟨⟨Z163,Z3950,Z163,Z163⟩,Z868,(R u37 (R u1 Z1672 1) 37),Z2651⟩,⟨⟨(R u65 Z421 65),Z4049,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1025,(R u37 Z1910 37),(R u121 Z2945 121)⟩,⟨⟨Z575,Z4139,Z575,Z575⟩,(R u121 Z1277 121),Z2221,Z3300⟩,⟨(R u7 Z720 7),(R (R Z1547 u86 86) u90 90),Z2415,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,Z770,Z1581,Z2472⟩,⟨⟨(R Z270 u5 5),(R Z3974 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z924,Z1765,(R u120 Z2839 120)⟩,⟨⟨Z473,Z4072,Z473,Z473⟩,(R u7 Z1145 7),Z2064,(R u57 Z3116 57)⟩,⟨Z605,Z1368,(R u37 Z2291 37),Z3384⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z794,Z1603,(R (R Z2537 u114 114) u117 117)⟩,⟨⟨(R u71 Z332 71),Z3994,(R u71 Z332 71),(R u71 Z332 71)⟩,Z964,(R (R Z1842 u44 44) u164 164),(R u120 Z2903 120)⟩,⟨⟨Z505,Z4093,Z505,Z505⟩,Z1184,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R u118 Z3202 118) 126)⟩,⟨(R Z651 u69 69),Z1391,Z2344,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u1 Z821 1),Z1641,Z2636⟩,⟨⟨(R u71 Z367 71),Z4034,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1002,Z1869,(R u121 Z2933 121)⟩,⟨⟨Z540,Z4118,Z540,Z540⟩,Z1235,(R (R Z2193 u44 44) u171 171),Z3255⟩,⟨Z699,Z1476,Z2385,Z3641⟩⟩,⟨⟨⟨Z181,(R Z3954 u114 114),Z181,Z181⟩,Z876,(R u101 (R u65 Z1698 65) 101),(R u60 Z2661 60)⟩,⟨⟨(R u26 Z443 26),Z4053,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z581,Z4146,Z581,Z581⟩,(R u26 Z1296 26),Z2253,Z3317⟩,⟨(R u71 Z733 71),Z1556,Z2424,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3899,(R u65 Z31 65),(R u65 Z31 65)⟩,Z774,Z1585,Z2482⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3982,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,Z935,Z1791,(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z484,Z4079,Z484,Z484⟩,(R u71 Z1158 71),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨Z628,Z1374,(R u101 Z2310 101),Z3390⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3919,(R u65 Z66 65),(R u65 Z66 65)⟩,Z798,Z1614,(R (R (R Z2566 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z337 7),(R Z4002 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,Z971,Z1846,(R u57 Z2921 57)⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1196,Z2144,Z3225⟩,⟨Z667,Z1426,Z2356,Z3545⟩⟩,⟨⟨⟨Z141,(R Z3941 u86 86),Z141,Z141⟩,(R u65 Z845 65),Z1653,Z2642⟩,⟨⟨Z387,Z4038,Z387,Z387⟩,Z1009,(R u37 Z1885 37),(R u121 Z2937 121)⟩,⟨⟨Z546,Z4122,Z546,Z546⟩,(R u57 (R u26 Z1245 26) 57),Z2201,Z3261⟩,⟨Z703,Z1496,Z2394,Z3649⟩⟩,⟨⟨⟨Z185,(R Z3961 u86 86),Z185,Z185⟩,Z880,Z1723,(R u120 Z2679 120)⟩,⟨⟨Z451,Z4057,Z451,Z451⟩,Z1077,(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z587,(R Z4153 u114 114),Z587,Z587⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2260,Z3322⟩,⟨(R u71 Z742 71),Z1560,Z2433,Z3752⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z778,Z1590,Z2487⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3986,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z945,Z1817,(R u120 Z2890 120)⟩,⟨⟨(R Z491 u90 90),Z4085,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u71 Z1167 71),(R u121 Z2100 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z635,Z1381,(R u101 Z2317 101),Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z802,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2613⟩,⟨⟨(R u7 Z341 7),(R Z4006 u86 86),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z992 u28 28) u148 148),Z1852,(R u57 Z2925 57)⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R Z1207 u56 56),Z2166,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),(R (R Z1444 u90 90) u124 124),Z2362,Z3551⟩⟩,⟨⟨⟨Z158,Z3946,Z158,Z158⟩,Z859,Z1657,Z2646⟩,⟨⟨(R u1 Z398 1),Z4042,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1020,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4132,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1253 57),Z2217,(R u126 Z3293 126)⟩,⟨(R u7 Z710 7),Z1529,Z2409,Z3665⟩⟩,⟨⟨⟨Z189,Z3966,Z189,Z189⟩,Z887,Z1728,(R u37 Z2712 37)⟩,⟨⟨(R u26 Z456 26),Z4064,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R Z1101 u30 30) u54 54) u150 150),Z2026,(R u57 Z3015 57)⟩,⟨Z593,Z1353,(R Z2270 u124 124),Z3327⟩,⟨(R u71 Z749 71),Z1568,Z2439,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z762,Z1578,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z261,Z3971,Z261,Z261⟩,Z917,(R (R Z1759 u102 102) u114 114),(R Z2829 u56 56)⟩,⟨⟨Z462,Z4069,Z462,Z462⟩,(R u7 Z1137 7),(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨Z598,(R (R Z1364 u28 28) u155 155),Z2276,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3910,(R u1 Z43 1),(R u1 Z43 1)⟩,Z788,Z1597,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z328 71),Z3991,(R u71 Z328 71),(R u71 Z328 71)⟩,Z954,Z1828,(R u120 (R u118 Z2899 118) 120)⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,Z1177,Z2126,(R u126 (R u118 Z3193 118) 126)⟩,⟨(R Z646 u69 69),Z1388,Z2336,Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3928 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z811,Z1636,(R Z2620 u179 179)⟩,⟨⟨(R u71 Z362 71),(R (R Z4011 u86 86) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z999,Z1866,(R u121 Z2930 121)⟩,⟨⟨Z532,Z4115,Z532,Z532⟩,(R u120 Z1226 120),Z2185,Z3247⟩,⟨Z685,(R (R Z1470 u30 30) u157 157),(R u126 Z2374 126),Z3632⟩⟩,⟨⟨⟨Z164,Z3951,Z164,Z164⟩,(R u26 Z869 26),(R u37 (R u1 Z1677 1) 37),(R u60 Z2655 60)⟩,⟨⟨(R u65 Z424 65),Z4050,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1028,Z1958,(R u126 (R u121 Z2978 121) 126)⟩,⟨⟨Z576,Z4140,Z576,Z576⟩,(R u121 Z1279 121),Z2222,(R u126 (R u120 Z3304 120) 126)⟩,⟨(R u7 Z722 7),Z1553,Z2418,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z771,Z1582,Z2474⟩,⟨⟨Z284,Z3975,Z284,Z284⟩,Z926,Z1773,(R u120 Z2841 120)⟩,⟨⟨Z477,(R Z4073 u114 114),Z477,Z477⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨(R Z621 u5 5),Z1369,(R Z2299 u173 173),Z3385⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,Z795,Z1604,(R (R (R Z2562 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3998,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z966,(R (R Z1843 u44 44) u164 164),(R u120 Z2910 120)⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,Z1187,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R u118 Z3204 118) 126)⟩,⟨Z652,Z1392,Z2347,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z833 u145 145),Z1642,Z2637⟩,⟨⟨(R u71 Z368 71),Z4035,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1004,Z1870,(R u121 Z2934 121)⟩,⟨⟨Z541,Z4119,Z541,Z541⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2194 u44 44) u171 171),Z3258⟩,⟨Z700,Z1487,Z2388,Z3644⟩⟩,⟨⟨⟨Z182,Z3955,Z182,Z182⟩,Z877,(R u101 (R u65 Z1703 65) 101),(R u60 Z2662 60)⟩,⟨⟨(R u26 Z446 26),Z4054,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z583,(R Z4147 u114 114),Z583,Z583⟩,(R (R (R (R u26 Z1309 26) u28 28) u30 30) u154 154),Z2254,Z3318⟩,⟨(R u71 Z736 71),Z1557,Z2427,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z775,Z1586,Z2484⟩,⟨⟨(R u7 Z304 7),Z3983,(R u7 Z304 7),(R u7 Z304 7)⟩,Z938,Z1799,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨(R Z487 u90 90),Z4080,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R Z3129 u62 62)⟩,⟨Z629,Z1375,(R u101 Z2311 101),Z3412⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3920,(R u65 Z67 65),(R u65 Z67 65)⟩,Z799,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z2567 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z338 7),(R Z4003 u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,Z973,Z1848,(R u57 Z2922 57)⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,Z1199,Z2158,Z3226⟩,⟨(R (R Z673 u30 30) u142 142),Z1428,(R u126 Z2358 126),Z3547⟩⟩,⟨⟨⟨Z155,Z3943,Z155,Z155⟩,(R u65 Z849 65),Z1654,Z2643⟩,⟨⟨(R u1 Z389 1),Z4039,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1017,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R u57 Z1248 57),Z2203,Z3262⟩,⟨Z704,Z1497,Z2401,Z3651⟩⟩,⟨⟨⟨Z186,Z3963,Z186,Z186⟩,(R u26 Z881 26),Z1724,(R u120 Z2680 120)⟩,⟨⟨(R u26 Z452 26),Z4058,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1088,(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57)⟩,⟨⟨Z588,(R Z4157 u114 114),Z588,Z588⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2262,Z3323⟩,⟨(R u71 Z745 71),Z1562,Z2434,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3906,(R u1 Z36 1),(R u1 Z36 1)⟩,Z779,Z1591,Z2488⟩,⟨⟨(R u71 Z319 71),Z3987,(R u71 Z319 71),(R u71 Z319 71)⟩,Z947,Z1818,(R u120 Z2892 120)⟩,⟨⟨(R Z492 u90 90),Z4086,(R Z492 u90 90),(R Z492 u90 90)⟩,(R u71 Z1169 71),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨Z637,Z1384,Z2325,Z3430⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z803,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2615 u179 179)⟩,⟨⟨(R u7 Z342 7),(R Z4007 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z994 u28 28) u148 148),Z1853,(R u57 Z2926 57)⟩,⟨⟨Z525,(R Z4108 u114 114),Z525,Z525⟩,Z1213,Z2167,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z678 u30 30) u142 142),(R (R Z1446 u90 90) u124 124),(R u126 Z2365 126),Z3609⟩⟩,⟨⟨⟨Z160,Z3947,Z160,Z160⟩,Z864,Z1658,Z2647⟩,⟨⟨(R u1 Z401 1),Z4043,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1021,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4133,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),Z2218,(R u126 Z3294 126)⟩,⟨(R u7 Z713 7),(R u126 Z1530 126),Z2411,Z3666⟩⟩,⟨⟨⟨Z190,Z3967,Z190,Z190⟩,(R (R Z911 u86 86) u90 90),Z1729,(R u37 Z2716 37)⟩,⟨⟨(R u26 Z457 26),Z4065,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),Z2029,(R u121 Z3036 121)⟩,⟨Z594,Z1355,(R Z2272 u124 124),Z3328⟩,⟨(R u71 Z751 71),Z1569,Z2444,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3867,(R u65 Z19 65),(R u65 Z19 65)⟩,Z764,Z1579,Z2465⟩,⟨⟨Z264,Z3972,Z264,Z264⟩,Z919,(R (R Z1761 u102 102) u114 114),(R Z2830 u56 56)⟩,⟨⟨Z467,Z4070,Z467,Z467⟩,(R u7 Z1139 7),(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨Z599,(R (R Z1365 u28 28) u155 155),(R u37 Z2278 37),Z3372⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3912,(R u1 Z44 1),(R u1 Z44 1)⟩,Z790,Z1598,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z330 71),Z3992,(R u71 Z330 71),(R u71 Z330 71)⟩,Z958,Z1831,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨Z500,(R Z4091 u114 114),Z500,Z500⟩,Z1182,Z2135,(R u126 (R u118 Z3199 118) 126)⟩,⟨(R Z647 u69 69),Z1389,Z2340,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3929,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u1 Z814 1),Z1637,Z2632⟩,⟨⟨(R u71 Z364 71),(R Z4012 u86 86),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1000,Z1867,(R u121 Z2931 121)⟩,⟨⟨Z535,Z4116,Z535,Z535⟩,(R u120 Z1227 120),Z2188,Z3251⟩,⟨Z690,(R (R Z1471 u30 30) u157 157),Z2382,Z3633⟩⟩,⟨⟨⟨Z178,Z3952,Z178,Z178⟩,(R u26 Z873 26),(R u37 (R u1 Z1678 1) 37),(R u60 Z2656 60)⟩,⟨⟨Z436,Z4051,Z436,Z436⟩,Z1032,(R u37 (R u7 Z1962 7) 37),Z2999⟩,⟨⟨Z577,(R Z4141 u114 114),Z577,Z577⟩,(R u121 Z1280 121),Z2250,(R u126 (R u120 Z3305 120) 126)⟩,⟨(R u7 Z723 7),Z1554,Z2420,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3897,(R u65 Z25 65),(R u65 Z25 65)⟩,Z772,Z1583,Z2478⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3979,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z928,Z1787,Z2850⟩,⟨⟨Z479,Z4074,Z479,Z479⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨(R Z625 u5 5),Z1372,(R u101 Z2304 101),Z3386⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z796,Z1605,(R (R (R Z2563 u54 54) u58 58) u178 178)⟩,⟨⟨Z334,(R Z4000 u86 86),Z334,Z334⟩,Z969,(R (R Z1844 u44 44) u164 164),(R u57 Z2919 57)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,Z1193,(R (R Z2142 u58 58) u170 170),(R u126 Z3207 126)⟩,⟨Z653,Z1393,(R Z2353 u62 62),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u65 Z840 65),Z1644,Z2639⟩,⟨⟨(R u71 Z369 71),Z4036,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1006,(R u37 Z1876 37),(R u121 Z2935 121)⟩,⟨⟨Z544,(R Z4120 u114 114),Z544,Z544⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2195 u44 44) u171 171),Z3259⟩,⟨Z701,Z1494,Z2389,Z3645⟩⟩,⟨⟨⟨Z183,Z3959,Z183,Z183⟩,(R u26 Z878 26),(R u101 (R u65 Z1704 65) 101),Z2663⟩,⟨⟨Z447,Z4055,Z447,Z447⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z584,Z4148,Z584,Z584⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2256,Z3319⟩,⟨(R u71 Z739 71),Z1558,Z2430,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3901 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,Z776,Z1588,Z2485⟩,⟨⟨(R u7 Z305 7),Z3984,(R u7 Z305 7),(R u7 Z305 7)⟩,Z940,Z1813,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨(R Z489 u90 90),Z4082,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u71 Z1163 71),(R u121 Z2093 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z631,Z1378,(R u101 Z2313 101),Z3424⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3921,(R u65 Z68 65),(R u65 Z68 65)⟩,Z800,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2594⟩,⟨⟨(R u7 Z339 7),(R Z4004 u86 86),(R u7 Z339 7),(R u7 Z339 7)⟩,Z982,Z1849,(R u57 Z2923 57)⟩,⟨⟨Z520,Z4105,Z520,Z520⟩,(R Z1205 u56 56),Z2164,Z3227⟩,⟨(R Z674 u142 142),Z1437,Z2359,Z3548⟩⟩,⟨⟨⟨Z156,Z3944,Z156,Z156⟩,(R u65 Z851 65),Z1655,Z2644⟩,⟨⟨(R u1 Z392 1),Z4040,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1018,(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4130,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1250 57),Z2205,Z3263⟩,⟨Z705,Z1498,Z2404,Z3661⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,(R u26 Z882 26),Z1726,Z2683⟩,⟨⟨Z453,(R Z4059 u114 114),Z453,Z453⟩,(R (R Z1097 u30 30) u150 150),Z2011,(R u57 Z3013 57)⟩,⟨⟨Z591,Z4161,Z591,Z591⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2264,Z3324⟩,⟨(R u71 Z746 71),Z1563,Z2435,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3907,(R u1 Z37 1),(R u1 Z37 1)⟩,Z780,Z1592,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z320 71),Z3988,(R u71 Z320 71),(R u71 Z320 71)⟩,Z948,Z1819,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u71 Z1171 71),(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z638,Z1385,Z2329,Z3445⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,Z804,Z1633,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z343 7),(R Z4008 u86 86),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z995 u28 28) u148 148),Z1859,(R u57 Z2927 57)⟩,⟨⟨Z526,Z4109,Z526,Z526⟩,(R u120 Z1215 120),Z2168,(R (R Z3234 u64 64) u191 191)⟩,⟨Z681,Z1447,(R u126 Z2367 126),Z3610⟩⟩,⟨⟨⟨Z161,Z3948,Z161,Z161⟩,Z865,Z1659,(R u60 Z2649 60)⟩,⟨⟨(R u65 Z415 65),(R Z4044 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1022,(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨⟨Z573,(R Z4134 u114 114),Z573,Z573⟩,(R u121 Z1274 121),Z2219,(R u120 Z3298 120)⟩,⟨(R u7 Z714 7),(R u126 Z1536 126),Z2412,Z3670⟩⟩,⟨⟨⟨Z191,Z3968,Z191,Z191⟩,(R (R (R Z912 u86 86) u90 90) u114 114),Z1732,Z2806⟩,⟨⟨Z458,Z4066,Z458,Z458⟩,Z1129,(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨Z595,Z1358,(R Z2273 u124 124),Z3351⟩,⟨Z754,Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
