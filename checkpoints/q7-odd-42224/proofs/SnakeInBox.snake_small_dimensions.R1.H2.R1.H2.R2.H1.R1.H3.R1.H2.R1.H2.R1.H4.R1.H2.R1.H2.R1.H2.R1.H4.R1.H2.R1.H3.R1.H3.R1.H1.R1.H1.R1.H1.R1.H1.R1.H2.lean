import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2483619 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 11215841098488869093392) (lf 68725718491165) (lf 3293535)) (node (lf 11879456905) (lf 106115557187765) (lf 127558852591782) (lf 17046757502)) (node (lf 1286173) (lf 125907840344261) (lf 1007699) (lf 109963242962996)) (node (lf 99517413499043) (lf 5839167571) (lf 3244303) (lf 14228774996))) (node (node (lf 11074117765) (lf 11363464596172608782356) (lf 53332690001951) (lf 3285391)) (node (lf 46731190509573) (lf 34638576148527) (lf 860201) (lf 125354526933016)) (node (lf 4228112407) (lf 48933703852101) (lf 720952) (lf 13893025846)) (node (lf 819750800901554310) (lf 12617996333166656897094) (lf 3309863) (lf 123159664394326))) (node (node (lf 110510650499205) (lf 3825655861) (lf 12986944728738600517664) (lf 3539325)) (node (lf 7822230220957683957892) (lf 105015911309471) (lf 8389500973) (lf 138548935098396)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 1711436585126035516) (lf 139650460008506)) (node (lf 129205167038635) (lf 5973401673) (lf 3408183) (lf 129205167038635))) (node (node (lf 647199) (lf 104466222637210) (lf 106993846205060452603936802) (lf 12483354682)) (node (lf 88520954929301) (lf 1153027620231151792) (lf 7449927727) (lf 16912449576)) (node (lf 11476983971) (lf 15906611405) (lf 141304224555201) (lf 14362894422)) (node (lf 8707709976289488437388) (lf 123709622395033) (lf 3244363) (lf 8707709976289488437388)))) (node (node (node (lf 1597573) (lf 3691421747) (lf 123709890928845) (lf 3490145)) (node (lf 7674638256168252833928) (lf 103916399665325) (lf 7047274597) (lf 98966247473176)) (node (lf 85837127663781805736230924) (lf 7822338331541218279556) (lf 679987) (lf 117659824472116)) (node (lf 125905692565637) (lf 1744981) (lf 3227927) (lf 15034081376))) (node (node (lf 13221798021) (lf 103366241058964) (lf 105784551419033653416149022) (lf 3482023)) (node (lf 99516071190675) (lf 69823216672815) (lf 15638233288) (lf 10469310492)) (node (lf 12819112095) (lf 119310502125705) (lf 8389615723) (lf 125356540198966)) (node (lf 31339370061861) (lf 122609976533143) (lf 3326251) (lf 139652339056726))) (node (node (lf 1155085) (lf 3825639449) (lf 141302345490653) (lf 3441023)) (node (lf 84022336846697872777953286) (lf 140200551833775) (lf 68726792233005) (lf 12482723880)) (node (lf 106113677893785) (lf 1925325) (lf 1720444884832075838) (lf 14228652116)) (node (lf 1417261) (lf 5973385241) (lf 3309881) (lf 1417261))) (node (node (lf 1433745) (lf 1548349) (lf 13134568226422340206628) (lf 1695751)) (node (lf 972861642219094152) (lf 1153027620096835744) (lf 1076488969238724782) (lf 12886310956)) (node (lf 29140078338083) (lf 778319) (lf 3227907) (lf 16913031292)) (node (lf 11879702695) (lf 14967087323) (lf 3244369) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 3959873587) (lf 123709890863261) (lf 3391845)) (node (lf 10403111059) (lf 106115557138589) (lf 7047274569) (lf 10201096216)) (node (lf 121508719730837) (lf 98531217785703672605851654) (lf 2072757) (lf 138550545711156)) (node (lf 30239724216359) (lf 12544200349672429731908) (lf 3490077) (lf 16913129596))) (node (node (lf 581639) (lf 11437233557518980268054) (lf 140202833862871) (lf 3187075)) (node (lf 99516339658901) (lf 106115691405471) (lf 1941613) (lf 12886179868)) (node (lf 12819095703) (lf 8560226109437932765320) (lf 8523833435) (lf 12886425658)) (node (lf 32438747504683) (lf 118761685827734) (lf 3178801) (lf 139653010145376))) (node (node (lf 9887797112474236461060) (lf 94902964506261946789871642) (lf 8302034753247350751392) (lf 10201653272)) (node (lf 100615985504407) (lf 106115691421873) (lf 139104127393965) (lf 13422362664)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 140754603065566) (lf 15436611686)) (node (lf 97318390292621) (lf 123709622509781) (lf 3522875) (lf 97318390292621))) (node (node (lf 1187857) (lf 33539064438813) (lf 1062977070777794724) (lf 14362402902)) (node (lf 32437673631771) (lf 1614019) (lf 7449747505) (lf 117659287601196)) (node (lf 55528357437477) (lf 1827023) (lf 3449251) (lf 116561655005256)) (node (lf 12819226795) (lf 68725718605909) (lf 3473749) (lf 12819226795)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 9298154428528259072156) (lf 3539301)) (node (lf 46732801122323) (lf 139101174472861) (lf 7047258153) (lf 13892780056)) (node (lf 8117414157133615890572) (lf 8486466157489704943750) (lf 138553767657652) (lf 12214362166)) (node (lf 88859811120685952352403462) (lf 12544200349672429617172) (lf 3178789) (lf 125358553464916))) (node (node (lf 1630343) (lf 12752183462) (lf 9371950412022486253726) (lf 3416479)) (node (lf 117110136316053) (lf 140200686117047) (lf 68726792478765) (lf 116558702215196)) (node (lf 53328528777241) (lf 647245) (lf 1711436586065690716) (lf 116560715481146)) (node (lf 10994736881380318601250) (lf 53332287348821) (lf 3473717) (lf 10994736881380318601250))) (node (node (lf 95118293049477) (lf 94905178124557991190806554) (lf 9445746396616225063072) (lf 12080021511)) (node (lf 118209782210711) (lf 141300197744817) (lf 1135037413527748780) (lf 14362001448)) (node (lf 2885984291) (lf 14027432133) (lf 140203706269886) (lf 1695811)) (node (lf 6936768500368374268044) (lf 123709622509721) (lf 3227973) (lf 6936768500368374268044))) (node (node (lf 9731940489) (lf 68723570810925) (lf 13208364209916567371814) (lf 15301927012)) (node (lf 102814874558611) (lf 55531042054213) (lf 1657385143260282928) (lf 102266661453876)) (node (lf 55528894341157) (lf 101553310987325458780586000) (lf 3227913) (lf 126457259802696)) (node (lf 1450033) (lf 68725987057693) (lf 3359067) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 106114751783085) (lf 123709890978005) (lf 3318163)) (node (lf 14026940553) (lf 106115557187757) (lf 130857387475110) (lf 85772107743256)) (node (lf 51129237020685) (lf 125908377215173) (lf 1007667) (lf 12080242740)) (node (lf 125905692565667) (lf 6107603027) (lf 3260687) (lf 14362001487))) (node (node (lf 13221601413) (lf 11363464594523139899412) (lf 69825498701855) (lf 3375473)) (node (lf 46732801187861) (lf 69823216705591) (lf 7047028777) (lf 126454038577176)) (node (lf 6375596055) (lf 48933703852041) (lf 6980042808) (lf 116560447045686)) (node (lf 1035923583015338118) (lf 12617996333166656897046) (lf 3408169) (lf 125358687682646))) (node (node (lf 110511187370117) (lf 3825655849) (lf 12986944727638820388896) (lf 3359103)) (node (lf 1237015) (lf 140200551866551) (lf 7315497005) (lf 11543085096)) (node (lf 123705863954585) (lf 1695949) (lf 2089087) (lf 1597632)) (node (lf 129205167022243) (lf 5973401625) (lf 3424567) (lf 129205167022243))) (node (node (lf 647215) (lf 855787295844155546) (lf 57731139264549) (lf 1572999)) (node (lf 720660063086346376) (lf 1153027620231151776) (lf 8523735087) (lf 17046683688)) (node (lf 93469629776035) (lf 14832738445) (lf 141304291885280) (lf 15033983072)) (node (lf 3154468903) (lf 1008925627905638600) (lf 3293515) (lf 3154468903)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 139103322218709) (lf 3514795)) (node (lf 1812127763) (lf 103916399665309) (lf 57731273498665) (lf 100065759117336)) (node (lf 121506572230805) (lf 8412634141899923931268) (lf 1666398938913718322) (lf 123157382692916)) (node (lf 1026915284114751620) (lf 48933972369429) (lf 3277079) (lf 15301640271))) (node (node (lf 73735) (lf 1499191) (lf 105785658223678075989245982) (lf 3359091)) (node (lf 117108257235091) (lf 69823216672799) (lf 1925227) (lf 98966515908636)) (node (lf 10671579287) (lf 114912455598217) (lf 8389615707) (lf 126456051843126)) (node (lf 89464347826477860678582308) (lf 122060287959238) (lf 3440941) (lf 125359358771296))) (node (node (lf 24740957921293) (lf 3825541145) (lf 141302345474265) (lf 3473791)) (node (lf 84023517546408279781031942) (lf 140200551833759) (lf 130307900350637) (lf 1572904)) (node (lf 123705863938201) (lf 1794255) (lf 1720444884831944766) (lf 14362869846)) (node (lf 90673421238059478307651620) (lf 6510288969) (lf 3359035) (lf 90673421238059478307651620))) (node (node (lf 1302663) (lf 33539064504365) (lf 13134550210374361710628) (lf 14227767303)) (node (lf 972865490711134344) (lf 565315) (lf 1144045712696787118) (lf 109962706092076)) (node (lf 55528357404707) (lf 909391) (lf 3252619) (lf 17047249022)) (node (lf 12819243183) (lf 14832853147) (lf 3342673) (lf 12819243183)))) (node (node (node (lf 1597603) (lf 3691405331) (lf 139103322218653) (lf 3424613)) (node (lf 84672462880915) (lf 139101174472885) (lf 7047274537) (lf 13087473688)) (node (lf 6936696433977169445004) (lf 127008023060679) (lf 1876181) (lf 139650057355316)) (node (lf 56628540153895) (lf 12544200349672429731860) (lf 3522845) (lf 17046683727))) (node (node (lf 1122439) (lf 11437260579116744491030) (lf 123710025162911) (lf 3219847)) (node (lf 117108525703317) (lf 140200686117051) (lf 7315742821) (lf 13087506460)) (node (lf 14966841503) (lf 8560262138234951729288) (lf 8523833403) (lf 13087752250)) (node (lf 32438613270563) (lf 999917878962077846) (lf 3375413) (lf 126459138850916))) (node (node (lf 95117487743109) (lf 94905178124558541550665770) (lf 9445746397716005191840) (lf 10470088732)) (node (lf 118208171548823) (lf 106115691421857) (lf 1135037413930598604) (lf 647208)) (node (lf 123705863905425) (lf 5436448837) (lf 140754603065534) (lf 16913006716)) (node (lf 97318390243469) (lf 119311441764553) (lf 3326269) (lf 97318390243469))) (node (node (lf 5435957261) (lf 68723570860077) (lf 1892455) (lf 15033171975)) (node (lf 32437539397651) (lf 1630403) (lf 7315529777) (lf 123156845821996)) (node (lf 55528894308389) (lf 1958095) (lf 3514795) (lf 117661166649416)) (node (lf 12819226791) (lf 51133398294557) (lf 3490133) (lf 12819226791)))) (node (node (node (lf 10000343173) (lf 33538930286629) (lf 9298167940976408625308) (lf 3359079)) (node (lf 46731190542357) (lf 103915996946589) (lf 7047258185) (lf 116558433779736)) (node (lf 2214846487) (lf 1646665) (lf 7047159865) (lf 13087719478)) (node (lf 100617059360931) (lf 990910679573102740) (lf 3195173) (lf 126458065109076))) (node (node (lf 79791760533807327459983364) (lf 12752183446) (lf 1843297) (lf 3441021)) (node (lf 99516339626117) (lf 140200686117039) (lf 8389501029) (lf 117658213859356)) (node (lf 10625473221738958618640) (lf 745549) (lf 1711436586065690684) (lf 117660227125306)) (node (lf 102816082665643) (lf 5973401685) (lf 3506485) (lf 102816082665643))) (node (node (lf 112711552966797) (lf 105015911211163) (lf 6913040483) (lf 12080701492)) (node (lf 7896026205551422750854) (lf 141300197744801) (lf 1957999) (lf 15033172008)) (node (lf 2886000675) (lf 14832771277) (lf 141304359002337) (lf 14227767363)) (node (lf 8707709976289488486564) (lf 119311441666201) (lf 3162439) (lf 8707709976289488486564))) (node (node (lf 10805715085) (lf 68723570810909) (lf 13208337187768711561254) (lf 15436144742)) (node (lf 120409073885339) (lf 55531042086981) (lf 1657385142991847472) (lf 12886376500)) (node (lf 55528357404677) (lf 123709085556937) (lf 3178765) (lf 138551887888456)) (node (lf 3288719405) (lf 68725718556749) (lf 3473755) (lf 3288719405))))) (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 139103322218715) (lf 3342687)) (node (lf 11879587985) (lf 106115557187741) (lf 1908841) (lf 10200875032)) (node (lf 85837127663781805736280084) (lf 117111478853765) (lf 811091) (lf 13893009460)) (node (lf 99517413499013) (lf 5704933395) (lf 3326223) (lf 14362992726))) (node (node (lf 11074183301) (lf 11363464596172608667668) (lf 69825364451359) (lf 3408241)) (node (lf 46732801122309) (lf 69823216705583) (lf 128108608659657) (lf 138548666662936)) (node (lf 6375858207) (lf 128107132035271) (lf 6980042808) (lf 117659958689846)) (node (lf 31338833174565) (lf 12617969311018801217558) (lf 3195179) (lf 126458199326806))) (node (node (lf 110511187435657) (lf 3825655833) (lf 123710025212121) (lf 3383707)) (node (lf 47832446984211) (lf 140200551866543) (lf 68726792429613) (lf 12080021544)) (node (lf 123708011454623) (lf 1679555) (lf 69826438225983) (lf 13423345736)) (node (lf 1053937981860438178) (lf 6510288981) (lf 3522871) (lf 1053937981860438178))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 57731139018789) (lf 1597575)) (node (lf 7969714099905612644488) (lf 9445602264933595480224) (lf 140203773485287) (lf 98967589650476)) (node (lf 1351717) (lf 663631) (lf 3162371) (lf 15301640259)) (node (lf 7449468971) (lf 6376087579) (lf 3342667) (lf 7449468971)))) (node (node (node (lf 1335431) (lf 3557187619) (lf 123709890928797) (lf 3342691)) (node (lf 10134659219) (lf 103916399599773) (lf 860263) (lf 102264782405656)) (node (lf 121506572230797) (lf 8412670172895966150788) (lf 2072805) (lf 125356405981236)) (node (lf 1368103) (lf 51133264076869) (lf 3408153) (lf 15302516836))) (node (node (lf 188423) (lf 11437260579666835947558) (lf 123710025195735) (lf 3252619)) (node (lf 99516339626131) (lf 106115691405495) (lf 16040943787) (lf 100066027552796)) (node (lf 12819095707) (lf 8560262142083443769540) (lf 8389615675) (lf 138550679928886)) (node (lf 89464347790445215167578120) (lf 999917878962077846) (lf 3457325) (lf 126458870415456))) (node (node (lf 24740957888517) (lf 11511025036863824265240) (lf 141302345474257) (lf 3506559)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 139104127639725) (lf 548904)) (node (lf 106113677893777) (lf 1794243) (lf 1720444884026638398) (lf 15033958496)) (node (lf 90673421238057828838834188) (lf 6510288921) (lf 3391803) (lf 90673421238057828838834188))) (node (node (lf 1433759) (lf 33539064504349) (lf 13134568226422339960868) (lf 14228185172)) (node (lf 972865490711117960) (lf 581699) (lf 7449976881) (lf 11543371820)) (node (lf 55528894275619) (lf 1712335) (lf 3293443) (lf 13422420040)) (node (lf 16040468655) (lf 14967070875) (lf 3391829) (lf 16040468655)))) (node (node (node (lf 873787397950718084) (lf 3959840803) (lf 9298167940976811344076) (lf 3457381)) (node (lf 1220629) (lf 106115557073053) (lf 860261) (lf 109961363914776)) (node (lf 8117414157133615939732) (lf 7896134315035445444742) (lf 1876149) (lf 102266795671606)) (node (lf 56628540203047) (lf 12544182333624451366932) (lf 3178785) (lf 117661971955796))) (node (node (lf 1237127) (lf 105015642742935) (lf 140202833862815) (lf 3375485)) (node (lf 99516071190661) (lf 106115691372719) (lf 68726792478821) (lf 109961632350236)) (node (lf 8191210140627843104918) (lf 8560262142083443769480) (lf 8255135803) (lf 109963645616186)) (node (lf 58827831877675) (lf 122060220711062) (lf 3391797) (lf 138553766936676))) (node (node (lf 95118293082253) (lf 94905178124558541550665754) (lf 9445746397716005126304) (lf 327687)) (node (lf 118209782161559) (lf 141300197744829) (lf 1135037413930598572) (lf 1695784)) (node (lf 123708011454617) (lf 5436448781) (lf 140754602934462) (lf 17047224446)) (node (lf 130304007577765) (lf 119311441764505) (lf 3350935) (lf 130304007577765))) (node (node (lf 5436088337) (lf 68723570860061) (lf 61029942616103) (lf 15033491552)) (node (lf 50031738724379) (lf 1613893) (lf 1657385143260479568) (lf 138550008840236)) (node (lf 55528088969221) (lf 1712209) (lf 3547567) (lf 123158724870216)) (node (lf 16040452263) (lf 68725718605853) (lf 3359063) (lf 16040452263)))) (node (node (node (lf 11074084997) (lf 31339638464533) (lf 1826911) (lf 3408231)) (node (lf 46732801155093) (lf 9298010295745849426076) (lf 7047258153) (lf 117657945423896)) (node (lf 2080595991) (lf 44535120453701) (lf 852056) (lf 109963377180726)) (node (lf 127005875298467) (lf 1761367) (lf 3211559) (lf 138552693194836))) (node (node (lf 79791760605864921497911300) (lf 12282282134) (lf 53332690018385) (lf 3473789)) (node (lf 117110136348821) (lf 140200686117023) (lf 7315693645) (lf 125354795368476)) (node (lf 10625756950164884619280) (lf 745551) (lf 1711436586065559612) (lf 123157785346106)) (node (lf 102815948431523) (lf 53332287348809) (lf 3522869) (lf 102815948431523))) (node (node (lf 918828891648401540) (lf 855787295844155546) (lf 7181475939) (lf 12214255623)) (node (lf 1253401) (lf 141300197728433) (lf 8523735147) (lf 15301640232)) (node (lf 11208532131) (lf 14832738501) (lf 141304359002305) (lf 14228676692)) (node (lf 8707709976289488486540) (lf 123709622493337) (lf 3227975) (lf 8707709976289488486540))) (node (node (lf 11879456909) (lf 68723570745373) (lf 130857454854342) (lf 16912449543)) (node (lf 981871590655615122) (lf 55531042021381) (lf 1657384043480219696) (lf 12080144436)) (node (lf 55528894275589) (lf 123709085524113) (lf 3162383) (lf 139651399532616)) (node (lf 3288703017) (lf 51132995575837) (lf 3211615) (lf 3288703017))))) (node (node (node (node (lf 1335429) (lf 97318457409680) (lf 123709890977949) (lf 3408225)) (node (lf 14027202705) (lf 139101174472891) (lf 7047274597) (lf 94568200896536)) (node (lf 85837127663780156267462668) (lf 125907571875973) (lf 811059) (lf 116560312827956)) (node (lf 125906229502117) (lf 5839151123) (lf 3162391) (lf 15033172047))) (node (node (lf 13221666949) (lf 12685058197) (lf 69825364418591) (lf 3457393)) (node (lf 86321931657363) (lf 69823216705567) (lf 15638249700) (lf 139648178307096)) (node (lf 10805829783) (lf 114912455614601) (lf 8523849851) (lf 123157516910646)) (node (lf 31339370061863) (lf 12617996333166656798742) (lf 3309867) (lf 138552827412566))) (node (node (lf 900799099506311300) (lf 3825639465) (lf 123710025212113) (lf 3408255)) (node (lf 47832447049751) (lf 140200551866527) (lf 59930162339885) (lf 12214255656)) (node (lf 88521223381137) (lf 1794253) (lf 1720444884832075870) (lf 1572943)) (node (lf 1053944579064422562) (lf 5973385289) (lf 3178809) (lf 1053944579064422562))) (node (node (lf 1302673) (lf 104466155389082) (lf 13134568226422340206660) (lf 13422878792)) (node (lf 972865490711134356) (lf 1153027620231053472) (lf 140203773452463) (lf 100067101294636)) (node (lf 55528088969251) (lf 647239) (lf 3195139) (lf 16912449603)) (node (lf 7449600047) (lf 104576584825608357357961242) (lf 3211601) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 3557187603) (lf 139103322218701) (lf 3375461)) (node (lf 10403094675) (lf 106115557138605) (lf 7047274537) (lf 12886147096)) (node (lf 121506572181645) (lf 1630279) (lf 2072789) (lf 126455917625396)) (node (lf 30239321546787) (lf 51133264076821) (lf 3490073) (lf 16912449615))) (node (node (lf 319495) (lf 11437260579666835947542) (lf 140202833862875) (lf 3449251)) (node (lf 86321931657349) (lf 106115691405487) (lf 130857723322538) (lf 102265050841116)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 8523833451) (lf 139650191573046)) (node (lf 1400875) (lf 122060287959190) (lf 3522861) (lf 138553498501216))) (node (node (lf 42334217805837) (lf 1531963) (lf 141302345474209) (lf 10200743943)) (node (lf 118207768879251) (lf 9371810785588483047582) (lf 130307497500845) (lf 1597480)) (node (lf 123708011454621) (lf 1925339) (lf 141304358887615) (lf 15302393956)) (node (lf 90673421238059478307602444) (lf 5973286937) (lf 3440955) (lf 90673421238059478307602444))) (node (node (lf 927837191354318982) (lf 68723570860085) (lf 15906709733) (lf 14362001415)) (node (lf 1269787) (lf 811075) (lf 7449944145) (lf 116559775957036)) (node (lf 29140078370853) (lf 1695943) (lf 3326211) (lf 13893173320)) (node (lf 11745452199) (lf 1810525) (lf 3424597) (lf 11745452199)))) (node (node (node (lf 4630618117) (lf 3959840787) (lf 9298167940976811344028) (lf 3506533)) (node (lf 46731190509587) (lf 139101174472877) (lf 7047258185) (lf 10201194520)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 1745077) (lf 12886392886)) (node (lf 88859811084653856798556166) (lf 12544200348022960848916) (lf 3277089) (lf 123159530176596))) (node (node (lf 1368199) (lf 104465886920854) (lf 140202699612375) (lf 3391869)) (node (lf 117108257235077) (lf 106115691372703) (lf 59930565189677) (lf 13892812828)) (node (lf 18144022470681) (lf 8560262142083443753096) (lf 2072701) (lf 13893058618)) (node (lf 10994736874783114616866) (lf 1777753) (lf 3424565) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 94905178124558541550600218) (lf 9445746397715736690848) (lf 1105960)) (node (lf 118209782145171) (lf 106115691323553) (lf 1135037413930401964) (lf 14227767336)) (node (lf 123708011454609) (lf 5167947789) (lf 1153061708313116862) (lf 13423370312)) (node (lf 130303739076749) (lf 123709622509769) (lf 3547567) (lf 130303739076749))) (node (node (lf 5436219409) (lf 33538661785629) (lf 13208364209916567371846) (lf 15301640199)) (node (lf 102815008792731) (lf 55530505183301) (lf 1657385143260479536) (lf 100067638165556)) (node (lf 29140078338053) (lf 5436448841) (lf 3178761) (lf 125357748158536)) (node (lf 16040583343) (lf 68725987057749) (lf 3408215) (lf 16040583343)))) (node (node (node (lf 13221568645) (lf 11363464596172608782372) (lf 69825498701911) (lf 3424615)) (node (lf 29139004465157) (lf 1564735) (lf 860233) (lf 123155503644696)) (node (lf 6375596059) (lf 57729259987013) (lf 852024) (lf 12214460470)) (node (lf 127005875364007) (lf 52232775720983) (lf 3227943) (lf 139652204838996))) (node (node (lf 84122371432581) (lf 31339772813353) (lf 12986944728738600517712) (lf 3506557)) (node (lf 7822230218758660702340) (lf 105015911309487) (lf 7315693613) (lf 126454307012636)) (node (lf 106113677910173) (lf 876623) (lf 14020088513050138345532) (lf 138550948364346)) (node (lf 129204227498147) (lf 6510288983) (lf 3359031) (lf 129204227498147))) (node (node (lf 647185) (lf 104466222637226) (lf 6778806307) (lf 12214919222)) (node (lf 84628054144109948558278664) (lf 869299194305052832) (lf 8523735143) (lf 15435874344)) (node (lf 11476967587) (lf 13758931085) (lf 141304358772929) (lf 14362001475)) (node (lf 8707709974640019669132) (lf 119311307448473) (lf 3195211) (lf 8707709974640019669132))) (node (node (lf 10805715081) (lf 11658617006051033448476) (lf 130857454854310) (lf 16912539772)) (node (lf 981886983952621714) (lf 97926090784102505085681668) (lf 1007715) (lf 13087703092)) (node (lf 88255274378863047984037892) (lf 1008921229322190992) (lf 3211535) (lf 14227767375)) (node (lf 3288702993) (lf 68725718556701) (lf 3244383) (lf 3288702993))))))
set_option maxRecDepth 524288 in
private def p2483619 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x230642e88bf88361b1a42ec241048e1b1a3f0c3bb0f451de610487e08c171b3c3f686a88923182c25184910dbd182e36884930ef1044609d860b02221f063658595848e106a088c1c9071214dc10c82b90abe055417182e70aaa154c2238445086a07b42ca808101da03ac088808d053a156442e80c104ce001c0e2460b827616dc34786850abe0ae42aa82470862203c34e45f381aa03aa2edc82d0aa9165622b8371086a01bc01a803301d515c61db83bb08ae0dc421884350ce201ba2acc3490f8104ee45e813b078a22c436544d781de044a09dc8bd078a22c42db813b0d090f8e246851c827714dc1c481c909ae0fbc45e83c504f204ec0b283e3058e11c417a84c10a8218ec31785ef0732087429044e9878a1472221c5f30c1615021f1c179078a22c436e413b917a0f14458813b06ff14741a2c4950db90c1e1c083a4827722f41e28521048222c436388bd0a6e0e2420b814905720c1c29b8389068a0fbc1e288b1082e09e411d8239058e030c01a80d5019a057400a80af003a00a436a86cd0da6195436c80ed09820e041f18541063618d431b863b0c8a18e431785f50c0e17bc1d183a50a3a2284210830f091a0cc4188837506b6176c221837f0c6201c42ca813a868b0d141a68414860f0f1429b83890392135c183835d117d0c1e13c83c50a42090429b8389082e05240e484d7116210541a7834d06960fa445f82f50ae202541c486c7057208ec11c8559006a035406680d103ea01bc274819d002a00fc18383e301d922fe163847089af0d8426b834f0829106e250851e882f106c1a38416917b21cc12386da90e7147c25086da8a9f153c11045b7879221ca2a7c5b70a9e14f245dc0f9022922e6105826f044522de1208520916b149c2a5414780aa051c08c45d98c5a1762459c2410e2d04ee04e80a3027522c612385208af318b42bc48af877e216a23dc47b0c3618d23f3c2210fce0e4a43ec3f90a7917962f283408357116c24581ab10fa11a2118c2090461205611e823b03e62052194c3af06520ed2456c8a1103e14f2455c26f104122a61488228914f02bc0538014914b140c283853f1147185423448a187ee0e4a44fc31308f9227628083929137082442f47d584de1f5244cc53f112f207c1c9481b8a761fdc27e425d81ee0972270c205040601ba100c20109c2019230ac81b0c29163e305858e912b12ec29d4525893a1492449c3c10a3915fe2bf806491230f34292488f84921492446c3cb10cd222e22d84769113091c291412f825e03fa443c3c90a4521d61e38874910b126c4404883878e148a440c3c70a3917862f0834090ff06bc129487d8c22168a43dc0d5076121e617c849708d921b6048886c90ef035411d4875893e1492439c2490a4121c614f81f905bd21be24a882685430644150822c90db04ac07f426b84d6082c3f0486b81aa08f2434c313094a12020c9c193045920be29682a3105e14ea433c49f0a392196016802f0461218e23484ff0a7506ae24581930355218632285f490bf09e410f485d811e0fac07e485b892a14720c4c1890306005242cc0d3075d215642a851e90af10b41d5485589421aa2429c0d100dd1fa63f485ca87530ea41974851810a07b4037484f81aa2092426c45b08d1212e293853a8fb3082c13782230fb214ea2a7c62f0c7513ae2a784ea87470e041d148498a66094a423c4a30a4915c61fb85710446140c284853d072e207e31d85738c5e17ba2b8c5b70b7615c42b9863b0be6207a422c2a3045d20de1f08836857f06ec03780f7058209820ddc1bb057d210e26f84f49083125429145df8bbe0d0215fc2bf04bd16462b98590907f090428f42c7890a1472162c2c5058e01ba41ec4310aa920ee1e28520907306f4132483782960392158c2af056120d620f854a90670b0c11d48318292052c3a6482f8a961fcc31a482d85760af4037482b855a08ea414c2cb0475209e1dd851c904b0c4c1d848238a4e131429d48218a5a14f240fc3970a0214f240ec4950a3d16b60e785ad0a75206e314863c90330ae42a9481785d20b7c15c856285630ac4037460b8c1618fa40ac12900dd164e15a82368aeb15d42c945ad8c7a18a42d648138c4a184631c8610902309f4138873e8b4b18cc2d2475d8eba0052407c3bb0a412036246851e872b0e041dd83948c2718bc309480b8ab61d32404c3e1100f055407548058d96055436d48038a22200628b879c8b0f18c42c347ff8546152a3fec065068215fc31985de8c13182c30447fb88821fe631b86390c0d1fde3e886248feb1fcc311461f8c5e187a2e2c5750b891fce32286428fe3187c31786488fdf10742a345c38c9218bc2e147ed8822101c1a847eb8aea16f23f4c6450c691f9e3eb85ba8fcb0eec3b947e38c56142a2bbc065007a15f431885768fc305bc10f47df84f21f760bc821e8fb70bd41ca47d98f7e18ea3ebc5730be51f5610582208fa707840ee815f038d1f4631c86368c37191430d47cf8c8a16fa3e6c005001e062a2b5c00100ca159c319857e8ad300042b585688f9711a43e4c5b90f8f18a430a47c5841208822f6c6390bd91f0e00083410ad218b42f047c1869e10623dfc5710b6d16d6296853a8b6318e42da44e18afa18c42d84195832a138423c47978f2a0efc3cb47bd891a1caa3ddc495091a1eca3dcc4950e51) (q (ReplayFast.packedGroup 6 0x3b4073803301aa12ac40787848bb70ab42ed81e30d19176e15687370cc212ac1c485370432014c184446390da039a20ac41b0d9507060e0825e81cb034c1c48537082a03942318203040a176c12482470cae1a1403784ab0a15176e4648205040614dc1c4841500de12ac290850b0f5915c62b182e28a17034411d446381ca0a5406983890a6e118c124850b0ca216dc40b450b88c6091c12480e5052a14dc1c480d30a160b7c2db868488c7232407282950a6e0e2420a80d308c61482285c53707120a5420a82b9095605344394463876e0f143d087ad0c0e035441882df01d6011425540e581ca091c36540e590761d32069c0d30222039437583c711990e2e13d826f0d5d0c2629083c70e690396072878701a621d40f1869481cb034c072871d021b0f1c43340e58a6e0e242b885b70c16034c1f78241041222dc1db83c70ede1d5c08687350a5a09bc45588d10c6a19042088407052a1fb432285d70c5616f428f87d5043e121404a838b02ca142c2318777099611c41848059003e044c43680e4821b0f1c1dd87730412090429b83890b6e0fbc08686b509f6149c2ed877c821b0a0c1e387570cce1dbc0868203040a0ac4465410d878e1dbc3ab87ed04820434265881d0eed04363f681c103ba0a34086460b81a6181c305824110ce1c72305c0d30c0e148218ec43f063a0e82303c3c7078a1dd22b8c0d30e2e1d14120887481a704443e0883701a615c22edc55f056620f22cec20504060a540a7806f056203dc13181c103a21fb40898011001202fa2b8c7870a9f14841e4858483c70f2429040d381a604ce2ca86c281a721740f1820501a604cc29b838907de16dc10185210ae2153c46045718abe15c422385548a9f0824432852710aa13ee13d80a30a9d04ce306859c81a70fbc29b83890b6e078c3ef8205040607e4080813301a6230429083bb0c0e157c2b88375088e155c27d86390c6e22ac2ed44fb89b6189427d841b091a182c27286de8c0f0eec3de40d383c6080c1028133052a0f8429b83890b6e0374303806f114e0bcc29083bb0ec2034c21983ac8c0f0404332860682670f8429b83890b6e0b6430685bf00de04cc098845710120c9c1d686218a42147c1dd84a10db116fe1b8836d08ad078e29b83890b6e0fbc0f186730ab20d0c31082830a420eec46085bf11a2176e33085da91a322ac32085d70b7a215405187d48bb7176c39d45bf84120eec1f085bf0b35188629b83890c4121962ca86e28c0f181c3f6810b0382098a3dec3e107de082446885bf8c6a19142df86430a3e106c242848d0db21b2437186df0a5a211406188c28ce714dc1c485b703c60a5416f459d8a6e0e241a18559105a0ac42cd86410bae16f442a827b014608843ea82090e29166e1f788ab0ce61d0413d834b8a4e14f20f1c60d0a420eec10c85370712014c14f83ef0696078c39087250e2a20b429688ab0e5e18d432286430a92147c26d8485113e1ef20f1c29f07de082446886350c8219142eb85bf0b9616f411688650a3e106c24a848d0d9214b413782530faa087c0ac81e3014a065c0bf859d0c66166a468c8ab119f165436443b386260eca1a5c2190a6e014c3ef82b086870d0c1a5841880a70f842db837d008a022402a8053101203b404680c0919b22dc37348cb80de229e07b8263037a074445381128c4316dc16f45838c42160a464c6750cae231e1e288c58942148a439c56305d120de42e8521078a21ca3d6c3c507921a7a3d0c3c507761e8220ac343069610523c3c24104921a2a186c2f106191cce14182b305c919ce39987ed0d5d181e01a80330ca620dc3284605820210622edc3d70bb514961208524821b043413243a58186035436c8381074a0c7c1c844d78daa0a7c15684ab05aa1b2403c84d704a917ae06680e28b6f05240aa841682230444163c2c7078e165436844ef853e136c2a442c78b2a147409dc49f0da104461f782790982150431b86390c0e18d43228643022204ec16383bb0b2a147436d86e30a4e107c2a384ef087d0cee098806e858f04ec16383c511790b1e1f785b7022204ec29b8389067622c42f586d9058e0f6c189835d082a0fa61f483aa8bd722c4342433b863609e426085410c6e18e431286350c8a190c302833b078a17aa19dc4c10ce61e1c3d887ad0a4e0cea302c3bb0bd7165428e848d0dbd04ee2db858502761f022c2c5950d090cee26f848d0a8e152427a84f7024a01dc0fd80650b0a175430285eb08520cec1bc435d86ba0d6c19648c3862611f41d987ef89b61fba09dc3ef04f213042a0863b0c5e17bc31a86450bea05541f0860d0fbe04ec44d838107761654290851d07261214246809501ce03b40618045074a217436f830f01a201bc23e81f50901226e2ca86d882771f7c306813a8fbf165436a460d806a00cc404413b82220f840aa813b10ba15be06a80eb008a08ec255c2b7056a01ba09dc3e102aa0fbc13c84c10a8219042eb85bd0276230406a80e7012a1f54112823b02de118615686c882770fbc13c84c10a8219042eb85bd0c6a191431585bf0412219444d85210836147c3ef822102ee05a437186cd091a0e2c05180990002149c305856f0a1612ac2ea860d08c104462db813b087604443e0885d08361b543428657100a14841db83c707761b4436c85db8abe10c422b837d0bb5) (ReplayFast.packedGroup 6 0x97a12ec28304060814158825d00dd1566104822e89f7082411644eb8022118215fc28d057d005633a801489a719fc27544b18ca2134a24fc65f096111be331849e88cb196c23744618cda1d72227c67108c91136329846088731a0422743518cae1132185c667087103961b780e4817f0dbc05f401986de0062176c36705da0c2a009c01306a100260048350802300441a840158ec60052275c7690029134e349801489631c6c00a449f8e860052237c6ff002911963b0801488c31acc00a444f8ed60052226c6cf002910e63ab801485e30bc400a442b8baa174a214c5d50b510d0630183408003180c00044178c0618021f3c62d0b3d0ef63168588871f18b42ee438b8c66177a0a3c633028d0196318806486f3175c2d743738c52189a1a7c645069d0db62fd83e6869f17e41f343418bc60d02032c57d00c90d362c08064800315b4000431d877a0c721a3c4a511850d0e1dd8522805700ac2bb4337877e147218cc48910990c5e1088844833300bc0cc40c9805a03220cbc02f032d0c561b4842a86230da421442ff85d60bfa01ec02b007900ee015803a861700c4188430986ca0de2065c02d01950bce1b98850808f00cc02340db806a036a0d1c0370345068601b81a084b31e843cb41c785e20c2a0c4c371087103961798318817f0bcc18a401985e60c5a003c7c1000e006405f80e509ae02fc1dd83c7076e091c42e86d50db215bc36840ef89be116c23c40e5817e03bc1ff80a309ae217407282b9031103961c5851d10ba091c18485270a7a18ec31785ef07260e0436c83e3093e035436f834301c9062642e82470d9222ac31d862f0bde0e4c1c088770db1056644e853c81df02fc069c2470d5102fe42a83ff066d00663e08283082e1f041418019055a0b7a00cc007003222fc2938209004a2152047c58300c900961ff84fa80331f0429083c510ca1ccc2af88bc800f1f04029838904320a5400c815904921e1c16f869901a60a5415a82b70956015408b8119011e02fc07f8007004a0d3c0774159803214841e48606828f159c00040ef838e0762069c29502b20ac200cc7c1052a072402980d30482091c16f829f01de0dc41b686690eb21c8423080190f1211441db83e110ce1dba077c29505be0a7c17482470a6e113442e84ab05720ad415b8055028e045c05380af01de03fc1a3834f069a1f4c00a84eb09a606240ec81af02c20e3c37186c90dbe149c10584df04b215242e686390c8d0066137852d04160fdc1e288ab0c6a190431d86450bae18bc2e585bd0bde095412980ef0032025408a444d852a105e16f82ad10b9034e02980d306e20db429083b7078a11443c4438f88de11fa069c7c1052a034c16f434387b62092069c7c1052a014c14f841701a6082c296838f04de14b410587d50b6619142e5825504a603bc0d7811503b6029c1a140d381a6233a1c7c38f0a41105e069829f052a12c4467820b0a5a09bc29d86410bae16f429087d5071f09bc04a838f022a22ac077864104aa175c2e843998876158a1a2c6450b95034e14a82b1028e029c02a80d30687106c367851f03120d1216bc3c9118905fe283846882b301540698119022e009407c80be80330fdc45c88a1073213a40ac838508ca0064000817f0aca18c42cc425b8c8a1f8a0dfc1bd04bd04460df816281a70a3408b825b03b1014e08880530265030620e83aa80d71284274405381a601ac3e080530182135c29b8389082e080c10282d70686183429080d906530eec1e4869c81b3036411d42d785ae16fa060c219071214dc20b8053040616dc10285bf06860304285806e80a7014c1f7832900a6113429b8389082e0a0c16f844f05c111361f782ad0653135c19b40538a6e0e241a18559082e0fbc2db805305be0b9c141855f089a112c224859b0c7618bc2f7832907760cdc12386d901aa0eba19bc8d10bb50ca6290851d048e121435480a3093e0e4c1cc80e507020bd436c833701aa0ca2072c0e5074b091c36843098dc61d0412388d080a708641c485370b6e03041a1841707de0a7c15c82ad071612ac02983090a4e14f407286350c76091c322862f0d521b442fa86430bde028c1e388b50726147420e8381074a1b641ec83ae86131b8c3be810f848e042e1e388468183002c01a80030066030407140e591a20c2204ec8970a7901ae06980e50f82053c14a810f040608142df806b0fbe0fbc085809d09af092412386848217053c171844b0892182c085806e80d71f7c03541c181aa0eb2035c14f021e080c10285bf052a0704037806b04920b8c26b844b0892042a0e0c66503821982035c295029e043c10182050b7e0e2410c82e308961124306806b021616742ed460d80de04d601a8037046d042e06881350216039a2dfc2d90c1612ac2df86d5076e22c2305c0350066195c1238521076e0f240758650821f0a540a7810f05bd027645586410bae16f43ea809d0c0f106c34245db88361b2226bc68d0d2607060e087ec821f0a540a783ef053e176c124824705d2112c230820b0a5a09bc45586350c8a172c12a825301de06bc3038055021e182c076803309ad181e296811303ba076404a84b102ca1f622edc29f052a053c1f785db041614b413788ab0c6a190432285d70b9616f412a87d501de025404e811300aa181c305c6990ca212aa303c2e90896))) (q (ReplayFast.packedGroup 6 0xcee26282f90b01070e321825f0386127a145c407082216fa0f5c03305d20b8c0f580810675052e054828b029622ea065c08f0b16032a1c7c45b0d8e1b9c245862c863b06040c284d285db171430c41e7848a18da090c3f70a4e14f431a87f30c520ee44308381083e0e8431d8573072218fc304831d106a079c1d1812106d600b4220843f00ea0d341c784df05d9135626a834909b1019614a8064831f0dac336402f805e063a334c3b90cd1123e24786768f4300dc40a479787b6213a3c8c2cb0ce9175e25285d68f130eec1d140e58072039200cc03900311e1e03f80468eeb036c075476f84961dba3b2c4bb097e1d94388476f84921b1205fc039017d1dae25580d900dd1da615682388ecb0a5c372476382f212fc18c476185d20b8415d86808b0314fc31d85730c2616023aec27902f2088a01bc035006e08f2311c4bb0c5613b20c8c4df0976121c0c884f7053e188c11c861b031a11e2329c313113e1fbc1d5421d890e137c329421b87ee086c10e8541103e22820c8c52709760642326c4bb0c6113e626d84f88887026c1ff8443072513ce04d83ff013913c615682e089db12ec18c43bd8a4e107c279862909e213b41de44f38c8e19343e886090a7213cc21f45478976149c2a385388b1f163c06f454789be18d430d847884670844151823288f3116c2438478887b18f41b986350fe6121c26f8843087a151a3acc19d0479006e073801b01d51d5e11f8716861b007c186474384f61d4a35bc52710f9160e35b85828e8307c40f981628e6f09c412a47358a0a119a399c2410a451c6e06a83d507611bfe12483cd0a411b3e25d88a310451ace24d851c8d5f1b2434ec2470d27127428f4681829a04fc03745d790d2175c44f459d85720b8c170867505e515ae249851e897314a425c853a8323121c2ce418f8322063c2b545cd8b9a15222cec5af09be173227dc48108fa063426d859d09f519fe0bf821e8cef12ec0b9884c8ceb049c11d4065829a04fc25580648ce7119c27f85388cdb138c26e87fc8cd30e041fb88ac8ccb1fec29e43bd8a721fe421f4387870e0ef4064457b890e137c44540ef890e03ba032c4e105c10146032857b00a114c629785310ff919861c985ed0bed194e2e686288c8b1c54296872c838b07bc0e2464381f209820e2c161038918e62818548896f12ac11c823b033e214a1d4c4b7075106ae0b881fd097e06aa31bc3c30a4518ce2a387f509e918c6425862f8fee13da316c627098a18ae3e3863d0a7518a620f85468c4f13142e145d783ea06822c0c4670a0a0e42259c4c103fa206a16ac28f05a9035e06b8824826f03c409b8104804f128401343a988ba170a16ec41d11690b5617182e9040a20b2013c0270bc6194434d86990d1e14741db83c70f5a0ca422c84530d2a10cc1be806f05421a2c255823903d20b9a091c11b02461102150c2430a3d074e10882a0804f009c39c85d70d1902b60ce847e804f12cc2f1869b004e115434440278d1e14b405680270976145435040278a3e090c34586990ca214ec31e8373004e0b7416a828f0d0e07f440d84f706ea14741db83c70f5a0ca434a855f01b21a9c11d823909be035c351819d033e12c403780410112008c1d440278a7618f41b986350fe61a64328851d076e0f1c3d683290d2a157c353862705be08ec11c860303f207a406b881b09ee081c1ba84df01021a8c1d4819d05e2009c0148228815b145435084bb04d2147c121868b04e61a1c13a86830ca21a640e980ad0a2a1a8429685370c521a9c2b1851d076e0f1c19486950b02191c3018627853e12ac2a5837d083a11422c0c3c70d2a0ca4121868b0a5a18443e8862b0a72116c31386a30c460c4c0ce8239053e1602315c6110fa2119c1c6c38d0a7118a62af82b90f5a08e41f1819d0d45189e121868b078e0ca41c6869508ce11b422d816503521a8c11484f7062602b426d819d09051836151854883a7046402a84ab03a5182e1e787708c0f13742a4460385be03642704601857208ea0e9c8a903a60b7a0b3c45f02cd17ee04a87da8bf31e2c3b286770ff912ce25986850dc217e412485110d8917e6259868503c61b5a2eec3c90a3912ce25084b28baf092c44344b38bba1a9412588870f390e2e25985d7097a0e2a2fac7910026002400884d28bbb177425085e30d3517be25085e38496147a275c78109d517762ee84a10a3e091c288868888ab135c28f42ab885e1152154c2ab055215fa0b3c16708d1177e250851c815b02b405d84b08abb177c2ae85610f61177e40587548bbb092c0f145d186d60da42a344238a66108c2e845db8a660a9427185488baf12cc23682fb071517560c282288b970a5c2e545d389be151a259c4b308ba11a22e8c2a70a9517363fa84f689d7002427545cb85d20b8c15b84e08b0700242c1459f8e0a167a2e1c17108d116fe39080130012004424f45bd902613da2dbc1f3034516be26f85488b530d341c782ec8b3f004c008800908c916762e185488b3712fc43c45998002169c0db45898232045c05680fe8b07004c008844c89d7004c27545818fe614cc2a484db090515f60d8856a8aef05c40d5456f83fa13f22b6c067040d04ae095809101b5159e27284ae8a170ab414182df0a1613822acc2090ab208842d885c087530ea4228420d841a083c2b445658586) (q (ReplayFast.packedGroup 6 0x8540d98848814b05a40528177044905a62b4820d02d2217a21dc49b11250fc6005800309610e0e2938894813b0fc41c1809c863b05e43674305863a1bd208ec44d033a1afa045c0b7060900a601482f0807f02dc01f402d823a022c016430b81520c2a0adc2110a66056c0a5439785f612f433b405b83fa016a1afc49b11050a2e2a6853080b7122c02d4135826a12aa098c1310b2502fe14580be806300c42ce422187a6213a010c291004107be21d862680470d7c011416183de0582107c505072d026604c820f0441065e061830682b7094c0ad819685d70bac1778466892f125c31546778e6a0e5a155c8b305561b12315c2f9097618ac0e143fd87fa0bec1c8453d87e214f2243c4df090e193202dc171097e016a336c38107760e4a01dc03b035918e6361818503020d42065c0cd047500b601680ca84b70e1412d4627879a1eb434d454d86d60da42a6449389261d322d4c5a90451124e24986270d9613fc365851f093a144c3a7462f84be18bc1324531831e14c42a4462f825a03f22eac0b50ba9189e24986cb0e9213fc41d45f18c7208b2235c17508d5071e05187c48047008c0e344ff84861c5a12ec5f109fe0972235c2fd08d5182e1e283e28c070efc1f145e3806603a22e6c0a900290afe28184ff057d124e3a686cb0926172e03585170e91124e24987510d96172c2478521077e0f2c3a5884f0e89124e3a685cd0d96124c2f180b909d21d222f1c48f0ad5173636585cb00fe1d2c1df85cc8bbb116c245862680ff035407480e700fe0b122e6c4930a3916de2db823c89ab00cc26a40ff81fe04b408945cb876e177c36545c5815202d423745a9830a00522cec3670b51164e033812901c6011e00e804682431b6409086d68b13091c46345678dea0a5436045658a16067c2c944c38986013c0e74519914614ea285c151028201ba270c04501d5136606a882a807f00fc07644d5808a01ba227c62f0a7500461e4860a801300240088013089d1346266821e860b0c141cd41938b3a206202bc19300ad07ae0c981ea896f064c3b540658326019216ac19305a912be0c984b68957064c30144698326172a004c193001100460c9801087d7064c27040138326004a1b8c1930a150dbe0c984aa85db064c41642c583261e82158c193056101be0c9806e857f1f2c10f40ff822604641f580fe803f007c0e3425d8f8e119a11fc49908d1077e124851e83b30f041f141938daa106c121872104961a6412387050a2a145c0c9878d0f0221bc3c241d7898214ea0c9c36f06e2064a0d0c0b1115105860b081a0837f033411e419381aa0ed20a5c2110295058e11f877880b7162418c4057895e016c0de828d001a064c0c081d904ba06f402b81930302058c146805b03b207e40eb81df0e9e06fc38b82af8486106a0dfc565033a1d540c8875083270a3402d81bd001a015c0eb8193051a05940ec825d0589064e1468057037e0a7c0ef81bd00b6075c15786fb05da1d4415f85650556064a266c5b90f7e1f1c31d886285db0a3402b81bd00b6075c157874f095e0bb44598692895f0abc36542ed851a015c0de819d02c6060402d81df0a6e0bb40eb8518855f0a3415782ad037d0abe0de805b051a003417681df04ba07640c082af095e1b5c00386c4895f06f402d828d001a015c0eb825d03b206042ca870d0dee0c9e24c82a0855f0a340068681055e06fa155c7570df5030630d87f30af6174c18780c083bf0c9c1468057037a016c0eb87530e9e1b2c15581df0302127e24a848f0a3d0c9e146800d00ae06f402d81d704ba07740ec818105561c443da83258d3a1b82176c05b05da145c19384a1064a1bec15682a10ded123e12386fa871f091c28f4327851a06fa192c05b0b2a0bb202dc28d00b606fa176c00d037a0bb428b86c5051a015c0de81d70dba07640ae84950d96147c3b4885c85db097436542cf907e1b1a162c6fb02e61d3a15fc7550a4e16bc323861109da1d3a0c9c6fb0e9e1c5c0c9848e85170c9423f80e483af060c0ef84cb0515016e0de800d00ae0a3402d805500260ac41628265025a0afc167874103ee075c25742ab89a21334009428b899e004a0c9c20905da064a0e1c4bb08d9052e151822c80af0a3407d88388043008428b87228043015c01086c680af14543dc84e90e4e1b1c288872d0a2a1ca425d87b90cbe1c840a7855f0ec20b8c16a829f105a0acc15e86e709aa01f404387150c8a05c4155827307de0a2c29d838f114a18d4395834510fe159a010c5150f7213a4393802102ca136411440218a2a1ee426c802100ae178c3454057829e144439685150f721ca402b811510b60edc1e383bb01ce03b438e872510da10b442b832708a1015e397852709761c841f785390c76184c27688790a3a1cac38e83b70776039c076872503d60c4c22483aa8043053c288872d0a2a1ca43dc84d911521cbc29384bb0cbe1c842ee868b00420fbc14585390c76184c43c851d0e3a0edc0768043008a0ac40e14021829e1444396872f0a4e145439484bb0f72197c3908119022a052c01080fb093e06040af86e709aa097c0fe829f0562173402b84db0b89136626c851e8b7b12642ee458989be16f2155c2ab0b11190e1e4885a8c6f0f14314c4990a39171625785be8b170a7c45a4581898a05c42d644d9848e092c37b80b10d15) (ReplayFast.packedGroup 6 0x13541be83348b6f0d4c2db464b84861b4a319c3db06260eaa1b2c7470c660cfc02f806306720cf403083530efe15f41e285a90abe1e4c0bb864b06e60d9428a85f88b970d4c086877e86d70f2c3594141891205021a9c3530b950d962d4878f06d60d9425d849509e918ce1a987028c5f0554073414188b605022e5c5170e050f4e18983d28b6f20ec3bf45a986a61444381457d8a3a1284369457187c2055422c456584e215920adc2a302b5158e29685ca83cb14cc0f2411f8a66047a273c27b09cd0c7613c831c8ac304a433a449387b615f222bc0690925022e1ef808a81c3115c070445188a20382229c45301c1116622c80e082a7054c070415782ae03820a1c14301c105160a280e0885b10b40704407880e0382202c40501c1100e20180e082ab055407043d187a203821ecc3d901c10f5e1eb80e087c30f84070437d86fa0382223c44701c110ce21980e0886b10d4070442f885e0382218c43101c1112622480e088131024070441188220382207c40f01c10dee1bd80e0881b1034070441388260382222c44501c1112e22580e087bb0f74070440b881603822adc55b01c1157e2af80e0829f053c070454b8ac2038223bc31301c90da6124888686cf0da41b583650a4e18ca1a9c5950da509662db86d282830d9c1b5847680af0a0c02b40e18db6128428f86db04b218bc29b824b048e090c34f870b0e9a1c9c14780e107d6050406882b7105215c2070c74d04b20a3c3178537102e054427d836f05c2032c2b18601047203840cd85a885ff0d4c17f854b0611096636d865104b21c9c15786da84b309643a645cd82a211fa12cc8bd0e16173406a85170a2a096442d87aa8b9b1bcc31785cd04e620ac39e45cd917a1c2c28a87ab0de618bc2e6848908b61b6c0b8862d0d9e14b43d888330e7917363d588bd0e16132427286db0c520edc00d85cd01cd196e13c848908b60c7232bc26f0b69194e1ff833a8b3705c42cd46518bde1a7a2bec3130af918be45e870b0a221eba2ebc3d500fd16de123856a8acb05a41ab421f841609b410f44ef85da155211bc0d1046d088e1368222815b067405684ef0471131e13d86b683770b8c0f48127010a01ba02bc50b098e05041f5400f801e06f402b862e8007000c0dd450b80061a62249c003092500a60018028898f000c26344fb8006142a264c0030991064e0018192896f000c25b40658006019216ac00305a911fe001847e88d3000c23443eb80060faa178c00305e10dc60018370800f000c003436f80060dba176c00305d90bce00182f28563000c158406f800601ba273c0a307fe0eec1c087e686af09c41ab435f84860d7a1e9c3d3075511ce1ff80a304f611cc11185bb0f7e1f5c31d889d0a7d11ce28185091131113623985b68443088422644e58eb21132264c56508990ece1d9844c895f194c22644a78f2e1132252c4fb0899120e44f844c8903175c226447f895e113206bc0d7089902b6056844c868f0d1c226447d90d211320cfc19f089906760ce844c86270c4c22643f189ce11321d8c4e508990cce252844c834711cc0d143038906113212ec47f08990396240844c807311f4226403788e61eea01ac47301c900ce23984a6803311cc00c401584ba0e42006c7dd0f921d8a005c3bb1081000e0018521006e090c32b400380720034001803500160edc0198015077e0ec4338403389920ccc1db800d00660fc41e786670606147a019c00d0006002c23783b7006600d440344c986660034001800b08c2197c28f4333876e00dc019800d000600d40058241048a198c32d865101d613240aa8461078a0052181c485007200cc1998303092a19e232fc3b7006a0eec1e386710cce2094246844c899302e42644037806e197a360c2470685075e29681d683770a5c1b881bb0a151afe25d849509a11a8e1fb8820889b1b7c22685950e1d17ce1ed85f28d330ba4171820505610276295809c8adf13042b746818a661ffa0ebc27303ad19ee1e185208cef091440e466d80ce02043ba462b893a0d0a226c44d0dbd189e122851e8bd709140f1444d889a0abc3954491848a1482226c4910f4a11341dd85ea8c1b0ffc336444d84321b7c314844c8bd7145c3cd449189221a8c2f786de8bc7092c34945e1817201fa248c5e107b60edc24845e18ea219ec43b836f02a203540758045003221ea2ecc0a90bd516de00780cd0b6e08ea2e5c2550fd214ea298c7d10c2205c429844b98b2a172c37d43ed8b2a145c37d421589fe147a106c4b9042a08342f0412f87da04ba2bec0cf0761146615c8876898f0ba4170815105610d5e2998255109203c4079857c839f131c0e7835708d9134626882bf0a0e14622e8c5330c1914a6260827d0a8112d629484b50a71152e2ec85e882b317b43e88158874f107c1d3411f854e095408f854a8b3b1f0437d42a5891e1b2a0f2c2a504a607942a441df892a077a2c9c5950df515361e686288a7b186c3f980ef0b5e063414f8238804b08240124531898a218a264c0350bc51246248851c897b1b2c125868e895b185423644ab82ba08e2249c1530a16124a24dc4bb0f31122e1f7846780920422226c7b30a2a1c3a1fdc6c108221eba112c7830449076e0c381da844b1d7c33787fc842b0fec10a41c5895a071210ac4c90a810836295853c82ef1744293878e82d3)))) (q (q (ReplayFast.packedGroup 6 0x11a40994283850604ca0bac37508b1051e19e8175028d0aa60a382a887070184277429787720e42006c269052e0034099437f852e04ca1abc71b0db1041e0a8810681d3039c3c380e8869f12541a7435388361b5a1a7c17908d90bfe20e80c30765097e0b0825e85fb0f5c218856500c20bb212dc3e102aa03b20adc0b9008a056a03bc4f700ee13d2099c1330dce0abc36142138426096a16ac4fb056f13542f941338266177c361420187020f84034804502ee17ec076413382661ba41db83c9078a0ada0ddc1bb05c1049e093806e82671bbc09985170dc901de03b8200858b0f840f942b787760f1c34386f10afa1baa10ec527077a087200bc273070618d4320863b06f2184c00b42b187ba18ba12bc55f0b520b9a128c1390b1e1ada11bc4db089d065e1ec807e82ef01bc26a815302ee03ac187819683e708d40f9806f09aa08da127c0f501e20d4a122c2510a06095a11bc15301d5088e15b823683130624228420f82aa0f74076420d8416088a0f8c52d0cd1078612085588287054c0a1806e81331f4404c820c83bb054c1be80e083b70df422c41d588ee0ecc0c680c30461073e120867a835f090c35441a18a2e1b5a0c7c4950a2a1b7203ac0750881061e28a837e80eb01d421f40218dee00843564129898a04a20bfc0a105fa083c235415b89f603b2094c17909a102962f980d508ae0b1204cc099014903fe1b987c708da0bfc27e405f8a2a017a042c52d04e612ca03ec2b104bd0196202840f09d501461ad80e0802f1fcc1a282730a4e12fc0b881fd093212cc31685810752059c0e7846d0c62141c28280730bb6005c08f818f00a20d5c0a883f50a8a0d3a02fc79900be15fc391405f80be1ce4032807d0e920ab427882e3010a081c0f4823880fb017c39c82810e91017e3cc80650dde017c36b8749064e1c8c0fe817104d2125425f866b0eb60a4414986b90f3a14b40eb85810c5a12cc31d804f00960134283845d08be184c314815108da158c190829f05fe07bc1df80fe80bf017c36b407b842214cc0ad82550b420f9420b831080bf1e6403d874902520a7c127849500ca1bbc335875b03fa207412582430d361c8c15c836f0f3e01c4299805b00fa1ae413885110f3a075c2c0862d0c6a0134283834500bd054607980f506c904a636b881d04960b8c0aa869a81ff21dc3ca407b8e9201ec07f812880fb052417182e9034202c403e847e81ff1e644018533092a019437784bf03ae216c1db83cb087a0efc3b8879502a203fc391415188fe035422b84e0825301ec3cc84950f3e03fc19b87230a321e5207fc2a10dad01f603e87cd01fd01ee0f7885b0f31019640180650a2a126a032c74905aa14443ce828f048a1ce403d83eb0dae0a8439180650282145435c87910f3209d40a8407b8a221e7414782450e720b84174807b04ea1ae4032814f02920fa203dc29f03aa0b54288879d051e091439c852d0a7618d431d83450c2605fc03d82ed025205440ed417f83c207740b28187035e1e640bf8252825304a40f842d589421b5a0eac8030a2a1d2414781d509221a6c16a84fb0576080c17044918f32178c36b43e987d21c8a0eac799092a1d24122873902a209d435c80650e460754313869a83ab0a3c0d0814903aa0ba20a8c79f092a091439c852d0706147c42d84910d3605442b6872282a30a3c0a0815502a210f423f44918bde1b5a032c29b00c90fa634d81ef09210a2618983e883b7076c3cc42458e92015c34d85150e920a2439182450ac10a2615682888ac320743cc42898512142c170856107d516a60a2815700dd15fe40e856d84861b5a0f8c1f100dd1596218855488730f0c3ca43ad87c20eb21c5c4a107150eb606a847d06260eb40cf865087171d5428e8439076e15b42b2838b0bde1a9c2be87a90776144c3cf456d8f6e18a42b2838b0bde1a9c1db84390ada1e7c1dd87a90eaa15f606a815501d601141b788768adb106c12385170e2510e61db8565071617bc353877d07820f1c3d4879f01aa1c6c00c875502aa1394073801b015610e22b2c2af0e5d0e2e2f786a70bbe0edc1e583c5077e1df43cf87a907161cbc121851f093a144c3db438b894e15ac12385e10e250d9e20484030b7d017e02f8564841b017c106435780be0d5a1b2c05f0f8500b602f802c8403017c100402f80be00ba028c05f00a10aa602f82a886a7017c3fe434d80be0e2a1a0c05f06810cfe02f85e4811f017c047433d80be15fa11ec05f069900ae02f802a82bb08f411d82b502b90ce61dd870883472204383415d82ba068a16bc29f054608e437b425982ae0dba112c06d0ad9064e42e852282ef0df4197406580ca050617182e9056e0faa02fc05f0b6d018e1e483e280bf017c369406186fa055c070405f867e0cf419c806300c2017c0a085f9044a096428a87028283089412c870306ca16a43c781410c3a187c30886490bba05dc37687930e8e0a3c0c9422585ae1e2c42d83530efe0cfc19e833900c6018402f83b707760f1c112876d06260eac19f805f00c6018419c833d06a61dfc1dd8225078a0b5c3c584950b521e3c25d843106ce1e4a16bc2d70b961db216bc6d30afa1a5c125835305ae1dfa2dbc71f055e1b4a2bec5b70f060d4c3bf83bb0af916de199831308fa120c0fa86330ca216dc32584a70e3d19461ed843300de) (q (ReplayFast.packedGroup 6 0x98a0c4c24f0575049605981af073503ee26f86350c7a186c3f98373032a174c09285ae801f06240de800f01f6099214bc381052d044e02180af01d90406080829c81fb040407e40638226018a08bc11700c5045608a806285370a6c03142cb8822018a164c40700c504fe09f806280ab0154031405980b2018a057c0af00c502ee05d8062829b053403141498292018a142c28500c50a6614c806285230a4403140a7814e018a058c0b100c503ee07d806281ef03dc03140f981f2018a161c5430599056e2a8815a857b15540ad42bb8aa6056a15cc55702b50ace21a815a8557157c0ad42a78762056a146c2bd02b50a0615d815a84e30b240ad426b8596056a12fc43702b509761f8815a84ab0acc0ad42518572056a127c2c302b5037e13880de82fb05f422c409984f202620b6c17902d900ae13e8652800b00140154085894202120b7c27702dd093625f834e84670ccc1d642278a4e1522094c27902510866123826a84030f842be41dd87c207720e6c28309a1072614784e083770dfc2b3400988160022015c0ab005506ce217815a836308e40dd823a831f1a6c37f870683130a3403141878862056a0bec55b0311054e1f08152823304640314153808a054c07641778d020bfc11940e581ca11dc14f825e805b0f7c01640c98192018a0a5c03f08fd01ee15183170296047c0f285d10d020e7c23a807a82d3067c12e4159879e17bc368413985020b8a09bc25304aa06dc07a83408207004429140a1879210e204bc38105f20f1c23686190c2e0de43eb839507fa0e440508097020607340d981b506c9049e11c823b033e049a085c7230e3a042c36341058d8e1bdc39186c10e4903a61ec843310b1037e12987370362093a032c3c3111d00260328343080a103c00440998b620262064c101077902f638380b58b2a1b5a04ec2ab0829026e3e8889504f601b628b86c4807b02f4031402d816a11fa000c001034100ae06680e8800309a43658293051e0a4414086e100c61b2400080dd00560e741e8402b8db200ac016817d005a0c6c015854301360f2429683ff02721a8c0ac809d0cca19042c685750bd604dc08486c7062a012c02686010bfe030c2bc803d01bd00b608686d08057026c1e4852d07fe056c1a585eb0a3a13cc0ac86350a12191c1a2811f03ca04ec0ad834b0c8215d428e84850db20c6c01583d707c612ba015c13902120414025804d005a00ac128400180020f140c340018d0a1b2c14986e105021b24148806307fe0a3c13482190caa1b34402806d02b60d2c31a863b068a21842b981770d8e063c113847f0db2019c1dd8381101e1834100851d03920e4412680010da2171c0b4831f0b0e0a9c0648306831f1b840ad81770d8e04341f186d1076e0eec2be86d882ef08441ff834b0c6a0d1429682a304aa03cc07a87f30d0205a408f863b0c261954366818f0a3a0eec18885150bfe17f436e856902f60d32036c29305220a3c2af86e100c60ffc1c4806d0a5218d431d88610ae605dc36c843107b20384229835b083204341c186d082ef157c1dd8381021a14741c883e30da2121417a83e1040205dc17683f105ce07a412e440d87ee15021c5c08d0cd90d061a085a6870b20c4031429583d6039a092c12500ed02ce0598062843f0a5403141af881a018a0b7c1fd02de130a0adc38b0dc5053e0a78062823b1abc0b9821e81a709d42da406380c6215205ac06902b5018e03186b901a6145c35540638d521284274806281531284413406390aa06bc42a83850d56018c354824b0d0613bc35d819710d602a405a811c89df0eec2ef86a8844f089c0cb448982aa0dc20d7c1af0d59018e03186b088570dec22c439980ce080213fc27f08560cfa031c063070a1aac28a86bd091213a428e83b707760f1c35d86b50afa0e64356406380c61a0a1ccc48d05421aa21c9c54307310e16069885483ef07dc0a1423f8976225430a823e844b17341b840018146026c0508097049a00042e441c9870a025c1c9406d839201b2099c1c90449015e02b813289c31754099400f801e04ca0a0c1410265000e001813289a3142c09944cf83921f32088c111026507160e481c4826b04d409943eb87d604ca1b8c3710265001e003813280ab015409941d183a204ca101c2030265132e265813280b3016409941bd837a04ca0c5c1c9031501760e4805c840f072410344998fa604ca248c4cf02650a760e4829c830306040994185830a04ca102c20502650a5614a8132851b0a34099429b853604ca147c28f026511ae156876910560a040dd42fd8bda18441c985050b8505f62af82fc82db05b40be859888d30f1439184570a2620743944457877e0f2c12384d70d96217422ac6d9014a1b42221c52f0c0d095e1d48688811b03ac04680ec80db01b415e822504ad110602f8706887f10242fa4199864e1a12072c31301ca120c0c684db0be100ee0cc803a87f70fec34444178a22105a21ec36f05c1105e2c286888827135c20d43fb892a11521f4c37509f10f963d187090e4a149436c413d84fa14c2047c08f0b2e04f21dec4070779060e0c181328707157c2178382843b12ec10e43d186521b6434286e10d520e04260827d08850ef61de840f07f50ef62fa84130b05029606a823b014a01141b740c187a203021dcc76f10390ea62f786c4867b) (ReplayFast.packedGroup 6 0x13c06e80710db219bc384811d04da028c2d985bb0326220c0f087cf0b220edc3b981d309aa0df4044817d00920fbc084811b011d007e0c3801e809f1abc37c404b876e076c0ac404785c60b840a282f2803f007c2914015802a01fc1558237008e012c36383b900020532025c677046d011e11b85e30029007e1db806102b1005603f823700a2015c00a83910e5a0aac128815505ce1b8425f8133064a1c4411c8877047607a43d380c300de021c040804701c2107400f4047876e0cd200fc49d08b203b41f7809501721e741dd878905fa17da00ac05700a201fc11b80150d0a1a2c1288171093a1314155859503fa1a240a6846b04720a44134868d031a04f4314852d03ae02142d1844f0b5a18f40d684db009a012c19182b901fe061c1944015846e015c262805100fe0aac0aa80150d8e094417182e704d200040fc81010d8a007c1c186d70d92014c296849510b6206c1db8174802b01fc02b8051046e013c0238171093a1314155859503fa04f4312856f09ee0dd426d82b9030e0d7c13e815505561bdc39280150262209c22c864500be0d9c31182ec808f013c11b805702e201fc0aa805105561654023801f07060b8c220826905221be429684970e02080419c885a808f011c37b404f846e015c0b884c500a201fc155829f04aa09441ad87150c8a197438c808d008e07f411f85810a0e117422f804d009e05442b14015876e0f741f08441002a1c7202bc05100fe0aac09780570722037c396412f85561b1c34280df82aa04e202bc05100fe0aac11b80570d16083c1fd405780fe08dc09780df011a04bc0aa849d055612ec0b7824703a2050402b80a704d21be40fc83eb0a5a0acc0d8416f825e055409286f7014e0814406847e824b05cc13d86be81bf01fc09782370556087c101808d84a20622028c0df033202341c8807f02aa08dc370849d04860aac0d582ed00a20f7418b87330a2e1c42028c07f0556037c04686e1048608dc0cc81ab05da0e4409281550f3a0bfc31583e103661e9c1448605030e014206fc08d00fe095439f8211059a01c40cc8391024a204414f82370dc2127412187670cfa037c3888801046e02343708391048601fc15582ff0c5607740c387a681bf12fc0b8830d057e173c2d5825302de06d406f4125846e01fc37082ab0456011c0928155048606ac17680c903660bfc3bd879d108e0f7418b41b382aa0aac1f0857108a60dec0d985f4824b1c4412a82cd0e7e08642dc85250f8e0edc12c879d024a0bd4126408d833208ac03f82ab046e0abc3428155038a000417182e9051a0b34043808110b60edc07080eb011a0caa0e2c22b03a20714362432b830e036a18bc317069a114a18bc18703661e9c1e0877b0bea102421542ed854e0aea12cc3b70556043c1dd877b0f4e061c030419980fe08dc12c8199025f0a3c1558155025d0a761be857084b308dc115818983a22072080c2ab02aa094417382e3020204cc415818904b2033407e4295859a0c5a107c28f029904e605383eb0566098a098c2550271007e0d7814f07ba02cc0928459041e0d64195801e808f0a440a780b104520bb414a82e3099e04c4023829c85f302041c542bd829e087c155812e84d70fac159845284cf0a6c1ae40d984d60362127c3c90057216c11b401587fe09f40158501002907160bc82790d7d01fe365859d0a2e01fa0c4c189049e0714133407f8b3a0af427f84bd05f2061c1ec807e85f30e7c3a44015898a0be400a833a857b1a4c11b41f384ea1cc203fc86b00fe21dc0e085c504d606740f9801883ef0c9c11b415b8aba061c0ad845303ee0af21cfc74b046e0e561dd86288723105c352427f8fa209fc2a042fb908208da13fc7d10c2219cc29c84b505f614ac296827e8713207411b4383829e0aac12a828505c504be17482e3051a0faa048c1af07ba02cc092802301da039c08a832b012204bc228411781ee045a011c1af07ba02cc01142e5857a0b9415983ea86df0f5c0eac18703a90d9612a82ba846f1b7411b85950e1909660d982628283050412c8202846f0dbc3a783650d4222343bb8237077e1e8c0528388846f08dc28e436f8e9e0d94350836f01721e6408683830eee1ca411b82010fc214721b7c3650d421b7425083830e52065c28b87a3104e1e6203cc15506de0ab403c806302320b242258462808f0204023429582aa0f8414a825a846f128436e41b1846e0ae20a6c251036104fe0a0813f029a0fac21e420385c20b8c10185a887131ca41c1c2af0db90d962f786dc838b071411c431587b20c521afc25105750d76058822886b71cb41398714869f061c15e434d880610fa1a1c3050e210d0637085890f390c5e15d82e704ba081a182c6e1048e06ee18f851e815f0a3c1828228814f094415582e68037132427281bb0282006c22580a709a601640578118814f132405380e3023201e423f401b81ce006c18b4335863e1472196c38107c2054c0ee8459012a10741f786610f110c7e25086e0862f029c2694023824a008c08c4315830e0382188c52307761e9a0dec35d03790c363df86130cfd056e0c3815a802300441e3869485ff1b843da835f0ef50bb60a7829105d10b36146828100dd0a7607680e307b2036a131c2510579074642e86c504861bda0dec32d061a0cd20cac3c5077e1e5208bc11703a2))) (q (q (ReplayFast.packedGroup 6 0x12cc31d83210c26070a00ec00900ae00b401f80ff00fa05541db80010b2a0a4405880a10452039c07684cf003a07ac0c5804d0256036c031811500ce0d8c02e404d80f212aa01dc2370012000402d81fd02e200b42938057097e09f409e82a10b0212cc31686310b460d54039804d08be138c18485e90af20f9c01d40a18162065c157802080fb002411b8057005a00fc07f800100b61d240fb85bd07761c5c34780d90e9500fe1db802d000208dc004805b0b2a1bec32c86fd04ae005c37c807d0e0e0c9c37b84d90ed220ac384819d033e033423f83bf08ca16a401f407d8002165412b86fb078a0f1c1dd81f70e021c2410086f68003015c000807d0a3a0f1c0d0407d80021b2c004802d0a4e015c11b84bf0d8a05e4094831d04f202dc26681d109ae141c21d885b0dae1d7436c83cb012a0354158400180fa145c00082370dae0216321868480fb00040168057046e1b1426b8128800302e428b86cb017200b402b800901fe1b4436b800104fa09cc03e86c880030f8400086550d9a1b2c0aa8009005a149c11b889510b618d41dd86d904021b1c05084930626040c08284db060606340b080e9010a0eac364842d01fa0992082c237001200b429388950c6a1fcc02b864d10e2089a081c6cb04021b1c1f0802d046e12fc004807d0d920eac20e882e81ff14dc274839300bd02e63658009005a015c11b84bf01721b140bc865b02520c7413c84cd03a2141c42d875d08ae02540a9847e81731c041d28128806b1a3c11b86430e9100b611b8035005a2214401402d846e02e401685e3072100b607f8237001202e402d80350a221dec0fb872d014a1e9c1ca802d0f3903fe01a85110ea503d606c80e1872a1d2a06cc19710d606742e240b98dc2144401ac237006a02e4388888501b1031e02b8880817308dc34e8237110a031a01ac03501721c4437d80e101b207dc37b82370e0216f43448201072a1c22070c0b90d89037e4138708817308dc34e80b9018f023436b40b9806a02e4368823700ae0da41c886c70d960036100800c806b00d40238711018e03662878706818f18dc11b40478d3a08da01ac0c5006a1b1402b8237008e031c37081df082d031e22a84690a39031605c86c4806b1bec11b8057006902e602b883e816f05e413c8496814300242938237112a18d43f9845b0c46121c2d7821302d605ec0ff82a8810b1f3c3f9817680fb0f84148814f0162044c0a982290316057c03e408188020bdc256853e807b02c401e869a80ff1c6c384400b815a0d42004c00b00fe08dc00480850c52020428b81ee8103216c24e83c5077e0a8428b879501021c8a042c23710b601fc28b8009078a1b5a03fc085075201fa042c08500ff002c004823700fe127434e86890d260744128833710ee1c2204fc0ab016e119204bc5110dc1023628786e0810b092400480571121020e10f813e8103094443b407f8d8a015c11b803500110196301870880c309e42064051878a00aa025c25f06260ed2023c8af046d00de0918421074500d640e84570a39002e365823700160374004849d097a2242019c70904421c02005c00b001208dc365868f093a00cc24f80b90bae0cdc3a540338d9608dc24e8214803f21dc06c8271056d005603784d50111002e3a48009046e18dc3654009802a01fc15580470526002c00f826306be0acc02b8009082e08e43b781f5006616a4037804b0a45002603f82ab002a007c13182b306be055405381ed00de021c01a801f00fe055405382ab002a098c159835f03da01bc040808700ae1074005834f046e011c14382930532013c1bf826900121b1437e86590eca1c242208171070200dc14e87010b36025c3e383f30a6a03d41b64037869e1c241dd844501d6030c442832d0e01002603f82ab00160d3c11b8009048e1b5c006c86f0db1002611b801500fe011c1438293009e082c00f80a70556098c159835f03da01bc043805700160d3c29183b708b2002400682ec806b0f742058458803f0054287801f00fe0054023829303a20aac005834f0069007e00a850f00fe0aac0058015082e055417381f9008e0a4c0e88057046e0d3c1bf8037020a0a5400f86c50eca15da00fc2870526013c108800c801708dc00a807f008e0a4c155829f04a20a34166828105a60b4402b81d10016007c02b80850816012c1f281e700ca1bda005c29303a209a415584170016061c1ec81dd01c2056c041840b01d603b408580c3012a0784017c2af0d89002e287829303a200bc36b800b0db100be14382930532105c0e882ab005e0a74030805110ea1c02028c523021e1f92017c105082e07440278405005e18ac0284047802a01fc02385110119011e15580470575023603f825103a201fc1558015059a055c174808704a2143c02b8037010a061c07083d702050216050810503ce0f9201bc08700fe055c00a82ab082e0c5400a841700ae01fc11b81570556041417c83b707c21ccc1f280610c561b1201ac0570142148a019c015081601fc155801504a20d3c01982ed00ae0022019c07f0556098c223844504a20d3c01b8033006a06f4081406188821e543b883c10325015e24a8236805f084406e80710dae11043ca866b0eb6047413685b30b7614943e78591076e0f04117822d03a61dc406280c7011e13541be802f011205f404f848a80a3) (ReplayFast.packedGroup 6 0x32c0df844d012604b40cf80f90585005e0088237001a127434784bd110d0046006800b0002087c0a78015048e090c010801700220ab416f83eb01ee098200bc00d002a091c0058243004208dc00b810d004618a200bc00d002a091c000800b0486008411b824b003612ec0048527093a099c0b280170c1e18d4236838d0c51005e11b800d002a091c000800b04860084125801b093a002444080b10392149c30d801708fe054c4138044802f002411b80ef034e0642008c005001a005412380010016087c1218021028208dc125801b09760024293814f093a009c34883ef0892112c29c827f0a3a18d43238011065214f41d98135062608d414f80170605006e10f81410a960e4438880b104ce02bc066815d0035005620d800d802a003400ec2a50711003600a82370712007436280c709ae00341d2401d8712074400ac6cb0016053c000829b046e125401a80b106ba18e444086d107c2039c06788270db1002e002801d0052002c2ca8706801708dc014849d000a00743ad866b00160024000805f051e152c3ce849b0a4e00b412582430d361c8c0aa84890e7209d406986350c8218ec1a2861b0fe615d430985db02ce013423f807100d2019c10282df053e22d402a803f00ae1dc416a815306fa1e5404a8015084e0124047810880af02041bb81a9103500fe02a80090002081416f829f088622d403885db04ea149c11b803f026e109410b81471149015613a840107ea00fa026c009046e137c27681a508f100fe00485db000201c410282df053e110c145833f01e210a40db8244805b08dc3498029800a1b5c00ec02907fe00242938537046e00fc24e800b00020134147801d000a12ec28f85390a3a00b431a83b700220ca40a0853d00ae0ad415682d900aa0a24302834906c20d8c24c4057826a055c0934055855a0b6c013404d803a00fc026824b048e1a22026c2370d2600fe00e8035810a08da014c01d049e0e4200ec00b001208dc0008155003a0a3c0e48057006a00fc29383ff104e12ec28f851d0a72090c1db83c70c6a190431d87f30aea15cc309817f05d6059c022804d005219bc392848908fe1cec0348067040a054c1be827505be025400a829f072e01242218106809b002411b8547034a13b2022c009046e1c743b980d5032e14f4272830a807f00d400e800b00ae08dc440803f0a220e24121872d014a21bc3d3403f8a221dea01ac009003a002c0008057046e025c29383ff104e12ec28e8539076e0f1c31a87f30da2195436c802908b603ec10086c680530004147815500120c4c07483ab07d610742c582de803b002c11b801d093a147c0e882470a3a2214011c3bb0e020804384401d8016055400e80570a3e1b140008009046e09ec00381f9040a0744243847e803b08dc36284950002002c16781550dc2152c19e400b800a08dc3a486cb01c208dc011845b000a1d24004800b07121b2c24784ff0a221d4c1ff849d07b2065c06a886b0b8a06340cd8143110a03ac3a284d5003a10cc0f981c106960c3c23d4023800a1d2400583890d96123c27f80f5046d007643b886b05820b12005c035000b00141f6800100520f7400e821f02aa06bc059800b012100760028237093a00a428b803f004612ec02a804d00821be400e827501a6207431a863b0c361fcc3098059080610242cf804504b6054c021846500b60c6423f4045800200a428b8237000a008c02a803f0012127425d804d00821be413a80d30c6a186c3f9863b0c26016420184090b3e0fbc2ed86410aea0d1440e865902aa037404a809f00b60c64452847f023e01c4102804506fa023c233808880b70004004823702ca069408880ef03390166014801d046e12ec00483dd0a2e0554002808b08ca016c18c847f033a0df402c405b8012149c11b881d097612740aa81a5035203bc40d819d06ea016616b82dd08a1015612381248047001411b869d004500fe0268237005200fc01184bb0012149c00284a9093a145c38086f90082034c42d863507821fcc38480d5018202b404f82b0809b08dc0008029000a1274244851f008f145c0e8404183a2147a011c517004500fe0238004805300a4002841b049600ee28b8688805b092c121868a8053104c002c6cb00da08dc0168495001205541ee80010a1e1b8425d86550d9a00141c4885d04020dc4364826f0416195c31a86410c7a0d143f987eb06e6047c2ed807709b6137c26e814b003a0d440ce847f044608e418180bf00d208140a9829f002a02542b1884900aa0834079816c803b02ac06682b08017003c0144005846e00b424a800902aa0f7428786e10a4e1b4400e84a90136147c323885d000a10ec1ab80190296002a016c06d0d0a077c11b402982320e6c08a805901f20bc2011c50f0e210076000821f070a008a00bc4db044d000611b80010c5200fc28b803f000200b402b8009046e03fc00e85e30d360ca41e3803b001208dc02b802d007e03fc03e814f0522007400b8273076e000402d86950d1a0c4c0fb868b01ae1da4156819d033e0b7c25884b701760104043822900520cba00bc00103fa08dc0b88009005a149c02b84bf0a3e22542c084b30c5a18c4125864106aa01cc177845d08be138c32783790612005c0e585e70b4a06e200ec009046e015c016803f01fe00040b8852701ba007413e803b112a)) (q (ReplayFast.packedGroup 6 0x42c940038d9600060088009000e1654000800300321c04002810d07c61c1c1e0807e8013000400380090ad5001e000800700060764368400780161b64000848d000600643688007021a1b5a005c0030d0a056400640078e360102001c0110016003c001800703a2080405e8001091a004c12380de80271b641dd800c801f003c00181950019003e00780030022029400081d10ad620ec36b400b8022002a007c0010c160044001818e801b0f8c0004007901a000600680110b3a002c000800f000e005418280150006005c080801b016a20ec242851b005a091c00984fb0982007c23986d90702086a00bc27b000602d40518017005a13a40aa8029014d005e02982250046004c27d801f002e0aac05383e104d5005e1e28521048e1b640f886c8802b1b1400a87010946000c0d1401580061c1c3628023002613ec250801f01bd001e00380250075001e00780010016000c00a802b003a001c1828277016a028c1ff834b0c7615cc306889a800f00ac0aa8003000e1e7437080170f4d001e00180070169007600187070056008200ac00f0016000400e80030682000c13d80b51076091c2538120801f003c00a802580060b1c05a401b89d202d200ac03b001f002c0a480010006003c00f80150f4e1e7438886e1002f0eec00b40158046004c12881490006009400d82ab014e020c1768207002a0a7200dc0250292007c00d83c51162008c0a4801f004a006c1fb83c50026094418d86d90702009c01e84c10c6a18ec31e863f10c215cc1b98609006e228414b809505ea00bc02180e301860344183806f061e01c4018402f847208ec0ce80cd06a1009e0a480068037000c36b801b0f2900960a4801f00061c1c010c0210d89003e1a1800b029200040128027001e165401586d90776001c13c84c1109618d431d88610ae60e6423f4007800e00a6102847e804f0094293800b0002000c00783c507ee0e4c041827911620d2c090863501aa0f6c3f98028804b002c00080030e0e1b1400e802b004302a4384401d8d8a000c0358706802f0c7c444401384ba05a2005c0090016153c12b400b800602f2004c76f09ae1a22000c00d00220024001800b000a005c0e8801d0f3a1cb4370800104ee058c45885b3076e0f1c1dd87cf0ef61e9c01181d48003007418f86e10e5a000c3ce8013038e16cc3e785230776043c3d380010ef5004e3a1826d05561cfc009825d06c90076460827b001e071c2d987cf0412139c20d8521021a20fc36c83b70da212140ea4017800a002c0e881bb0006149c05a80251181004e2d4803280170274002800b03a2000c0048017003a02d42ca8012803b000c011801d0f3a0c7c1b486a50042005415384830621008615581b3053a0b34176401d8b2a000c05a80230d9a1954363852101320eec2e0836f0db1005e00482bc802b0b2416580c900a613aa009c8750da1002e0e8802f0b3a0744004800b000a06ec0018279016a13042ca85210a3e212c36383bb0c6a082436c87cf068a1fcc009807b0d91004e142803480170744004800b000a06ec0a78003016a001c1f580e90006188405a400f800602d2005c00903a2095c0dd814f0006002c0078053004e078c342400f8046000c00987228017053c00181cd001e0054003805305b2002a00ac7230d36073c3ca40138482000c3ce87390d36149c15181cf0f2a0c4c252400f801e0082004c0110071000601180210906007400082a7031a08c4061804b002e004c00480148073074441d800303a20d4a018c03100720cc40fd83e8807b1304030403b8e02000c0868706806b008c072401b877e22c200bc017003617d2019c2ab04aa0a0c172402f8a3e00b6250813a8003060c000402b84660002014c3470001008e199800080431204000401d88fa000200dc4cb0001005e2488000802b11c400040118a2a0002006c50d000100261808000800b00bc37b40038a26000600a823700021b5c34e80150e0e144400a80168003000428b801c800300a40118005046e000c00080090d3a180c36c4009846e0e7438d80190d3a0c6c22a4001804600a400182370d3a19540468237001a000411286af041609b400480050d3a08ac06e83f9098e0dac31a863f0da20d1443087f30c12006c0f2842308aa0efc03a802a8007000428b8005001200cc0108003002214cc0168065001208dc1ea80d50e360ebc187841d0af61fc42e940338a2e08dc0028009001a0fe401680330e120efc10e4033805a1c6c0528018805b001411b806d093a145c28e836b077e00ca015c009000a107c018823d074e0e1c1d04029808e0e22011c0230052001422b802a8053001411b82fb079a1a743424023800a08dc00a80230d36153436b4017802e1102011c03b0712145c3b74021802a200c388400d801a001425c800d0d95006e0028009083a107c1e986d8802f00241c98004801b005411b800d0a22143c383869d0dad00360068001000a00241c98082801b0034363801503420312006c237093a07dc1c7800c802b01440024011846e1444027400d80421c5a005c21f022e0faa002c0050002002c0068749043e053c00880150496091c121869b0e0e1104391803d0392099c0c08461019601e42ec4015846e1a4c008c0050dae00360058009000200340088017002a123c27f8267016206040c2846f019a) (ReplayFast.packedGroup 0 0x110006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483619 : (runProg 6 (evenMask 217) (s2483619,get4 s2483619 0) p2483619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  intro h32 h56 h58 h59 h60 h64 h84 h92 h122 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2483619 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1203 u32 32),Z2349,Z3755⟩,⟨(R u71 Z366 71),Z1527,(R (R Z2644 u113 113) u123 123),Z3938⟩,⟨Z652,Z1750,(R u57 Z2924 57),Z4022⟩,⟨Z895,(R u57 Z2067 57),Z3385,Z4115⟩⟩,⟨⟨(R u65 Z67 65),(R Z1311 u58 58),Z2389,Z3823⟩,⟨Z458,Z1564,(R u60 (R u56 Z2665 56) 60),Z3954⟩,⟨(R u7 Z722 7),Z1829,(R (R (R u60 (R (R Z3075 u58 58) u59 59) 60) u64 64) u188 188),Z4040⟩,⟨(R Z964 u84 84),(R Z2191 u59 59),Z3505,Z4140⟩⟩,⟨⟨Z180,(R u60 Z1398 60),(R Z2458 u64 64),Z3879⟩,⟨Z491,Z1591,(R u56 Z2768 56),Z3978⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64),Z4064⟩,⟨Z1058,(R u60 Z2231 60),Z3574,Z1058⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1496 u89 89) u125 125),Z2511,Z3908⟩,⟨Z573,(R Z1654 u92 92),(R u56 Z2813 56),(R Z3997 u84 84)⟩,⟨(R u65 Z849 65),(R u101 Z1939 101),Z3306,Z4088⟩,⟨Z1128,Z2267,Z3665,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u57 Z1239 57),Z2366,Z3762⟩,⟨Z386,Z1531,(R u60 Z2649 60),Z3942⟩,⟨Z678,Z1760,(R u57 Z2928 57),Z4026⟩,⟨Z909,Z2117,Z3425,Z4119⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1335 u89 89) u92 92),Z2404,Z3830⟩,⟨Z469,Z1571,(R (R (R Z2699 u84 84) u120 120) u124 124),(R Z3960 u84 84)⟩,⟨(R u71 Z739 71),Z1853,(R u57 Z3110 57),Z4044⟩,⟨Z981,Z2214,Z3525,Z4146⟩⟩,⟨⟨Z247,(R u60 Z1410 60),Z2464,Z3883⟩,⟨Z514,Z1597,Z2773,(R Z3983 u84 84)⟩,⟨Z796,(R u101 Z1892 101),(R (R Z3233 u59 59) u64 64),(R Z4070 u32 32)⟩,⟨Z1076,(R u60 Z2239 60),Z3586,Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1500,(R Z2563 u58 58),Z3918⟩,⟨(R Z596 u92 92),(R Z1658 u92 92),(R Z2855 u120 120),(R Z4002 u32 32)⟩,⟨Z869,(R u37 (R u7 Z1973 7) 37),Z3321,Z4100⟩,⟨(R u71 Z1161 71),(R u101 Z2304 101),Z3691,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1248 57),Z2370,Z3776⟩,⟨(R u65 Z424 65),Z1538,(R u60 Z2655 60),Z3946⟩,⟨Z697,Z1788,(R u122 (R u121 Z2979 121) 122),Z4032⟩,⟨Z922,(R Z2138 u58 58),Z3456,Z4129⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1365 u59 59),Z2414,Z3866⟩,⟨Z478,Z1582,Z2753,(R Z3965 u32 32)⟩,⟨(R u71 Z748 71),Z1867,(R u57 Z3117 57),(R Z4050 u32 32)⟩,⟨Z1025,(R (R Z2220 u105 105) u123 123),Z3545,Z4152⟩⟩,⟨⟨(R Z269 u5 5),Z1468,Z2483,Z3896⟩,⟨Z525,Z1634,Z2799,(R Z3987 u84 84)⟩,⟨Z801,(R u101 (R Z1904 u69 69) 101),(R (R Z3258 u123 123) u125 125),(R Z4074 u32 32)⟩,⟨Z1105,Z2250,Z3596,Z1105⟩⟩,⟨⟨Z334,Z1508,(R Z2590 u113 113),Z3924⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),(R u56 Z2869 56),Z4009⟩,⟨Z877,(R u101 (R u71 Z1999 71) 101),Z3333,Z4105⟩,⟨(R u71 Z1169 71),Z2335,Z3712,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,Z2380,Z3783⟩,⟨Z450,Z1542,(R u56 Z2660 56),Z3950⟩,⟨Z704,Z1817,(R (R u122 Z2998 122) u124 124),Z4036⟩,⟨Z943,(R Z2143 u58 58),Z3488,Z4134⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2434,Z3875⟩,⟨Z482,Z1586,Z2762,Z3971⟩,⟨Z771,(R u37 Z1873 37),(R (R Z3179 u58 58) u64 64),Z4056⟩,⟨(R Z1049 u5 5),Z2224,Z3568,(R Z1049 u5 5)⟩⟩,⟨⟨Z290,Z1473,Z2487,Z3903⟩,⟨Z538,Z1641,(R Z2805 u120 120),(R Z3991 u84 84)⟩,⟨(R u1 Z817 1),(R u101 Z1932 101),(R (R Z3263 u123 123) u125 125),Z4082⟩,⟨Z1123,Z2256,Z3635,Z1123⟩⟩,⟨⟨(R u71 Z361 71),Z1518,(R Z2616 u59 59),Z3928⟩,⟨Z631,Z1726,(R (R u56 Z2883 56) u64 64),Z4018⟩,⟨Z882,Z2033,Z3353,Z4109⟩,⟨Z1182,Z2345,Z3733,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1210,Z2356,Z3756⟩,⟨(R u71 Z367 71),Z1528,(R (R Z2646 u113 113) u123 123),Z3939⟩,⟨Z670,Z1752,(R u57 Z2925 57),Z4023⟩,⟨Z897,(R u57 Z2070 57),Z3386,Z4116⟩⟩,⟨⟨(R u65 Z68 65),(R Z1313 u58 58),Z2392,Z3826⟩,⟨Z459,Z1566,(R u60 Z2667 60),Z3955⟩,⟨(R u7 Z723 7),Z1836,(R (R u60 (R (R Z3076 u58 58) u59 59) 60) u188 188),Z4041⟩,⟨(R Z966 u84 84),(R Z2193 u59 59),Z3509,Z4141⟩⟩,⟨⟨Z182,(R u60 Z1403 60),(R Z2461 u64 64),Z3880⟩,⟨Z493,Z1592,(R u56 Z2769 56),(R Z3980 u84 84)⟩,⟨Z791,(R u101 Z1889 101),Z3211,(R Z4066 u32 32)⟩,⟨Z1067,(R u60 Z2233 60),Z3575,Z1067⟩⟩,⟨⟨(R u7 Z316 7),(R Z1497 u125 125),Z2545,(R Z3910 u32 32)⟩,⟨(R Z593 u92 92),(R Z1655 u92 92),(R u56 Z2815 56),(R Z3998 u84 84)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1940 101),(R (R Z3311 u120 120) u124 124),Z4090⟩,⟨(R u7 Z1141 7),(R Z2270 u124 124),Z3668,(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),Z2367,Z3763⟩,⟨(R u1 Z398 1),Z1532,Z2651,Z3943⟩,⟨Z685,Z1761,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4027⟩,⟨(R Z913 u84 84),Z2121,Z3427,Z4120⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1341,Z2408,Z3833⟩,⟨Z470,Z1572,Z2700,Z3962⟩,⟨(R u71 Z742 71),Z1857,(R u57 Z3111 57),Z4045⟩,⟨Z992,(R (R Z2217 u105 105) u123 123),Z3530,Z4147⟩⟩,⟨⟨Z261,(R u60 Z1414 60),Z2473,Z3884⟩,⟨Z519,Z1598,Z2786,(R (R Z3984 u32 32) u84 84)⟩,⟨Z797,(R u101 Z1895 101),(R (R Z3234 u59 59) u64 64),(R Z4071 u32 32)⟩,⟨Z1098,(R u60 Z2240 60),Z3589,Z1098⟩⟩,⟨⟨(R u71 Z327 71),Z1505,(R Z2565 u58 58),Z3921⟩,⟨(R Z597 u92 92),(R u37 (R u1 Z1666 1) 37),(R Z2856 u120 120),Z4005⟩,⟨Z871,(R u37 (R u7 Z1974 7) 37),Z3322,Z4102⟩,⟨(R u71 Z1163 71),(R u101 Z2311 101),Z3696,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1251 57),Z2371,Z3778⟩,⟨(R (R Z436 u89 89) u105 105),Z1539,(R u60 Z2656 60),Z3947⟩,⟨Z699,Z1799,(R u122 (R u121 Z2980 121) 122),Z4033⟩,⟨Z926,(R Z2140 u58 58),Z3458,Z4130⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1367 u59 59),Z2415,Z3868⟩,⟨Z479,Z1583,(R u56 Z2754 56),Z3967⟩,⟨(R u71 Z751 71),Z1868,(R u57 Z3118 57),Z4052⟩,⟨Z1028,(R Z2221 u123 123),Z3563,Z4153⟩⟩,⟨⟨Z285,Z1469,Z2484,Z3898⟩,⟨Z526,Z1635,(R Z2800 u120 120),(R Z3988 u84 84)⟩,⟨Z802,(R u37 Z1906 37),(R (R Z3259 u123 123) u125 125),(R Z4077 u32 32)⟩,⟨Z1114,Z2251,Z3604,Z1114⟩⟩,⟨⟨(R u7 Z338 7),Z1509,Z2594,Z3925⟩,⟨Z605,(R u101 (R u65 Z1698 65) 101),(R u56 Z2875 56),Z4010⟩,⟨Z879,(R u101 (R u71 Z2000 71) 101),Z3337,Z4106⟩,⟨(R u71 Z1172 71),Z2336,Z3713,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1299,Z2381,Z3784⟩,⟨Z453,Z1543,(R u60 Z2661 60),Z3951⟩,⟨(R u7 Z710 7),Z1818,(R u60 Z3072 60),Z4037⟩,⟨Z954,(R Z2165 u105 105),Z3489,Z4135⟩⟩,⟨⟨Z163,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2435,Z3876⟩,⟨Z483,Z1588,(R u56 Z2764 56),Z3972⟩,⟨(R Z779 u32 32),(R u37 Z1875 37),(R (R Z3180 u58 58) u64 64),Z4057⟩,⟨Z1051,(R u60 Z2226 60),Z3569,Z1051⟩⟩,⟨⟨Z293,Z1487,(R u57 Z2490 57),Z3904⟩,⟨Z545,Z1642,Z2806,(R Z3992 u84 84)⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z3293,Z4085⟩,⟨Z1124,Z2258,Z3642,Z1124⟩⟩,⟨⟨(R u71 Z362 71),Z1519,(R Z2618 u59 59),Z3930⟩,⟨Z635,Z1729,(R (R u56 Z2884 56) u64 64),(R Z4019 u32 32)⟩,⟨Z883,Z2048,Z3372,Z4112⟩,⟨(R u56 Z1186 56),Z2346,Z3738,(R u56 Z1186 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1222,Z2358,Z3757⟩,⟨(R u71 Z368 71),Z1529,Z2647,(R Z3940 u84 84)⟩,⟨Z675,Z1753,(R u57 Z2926 57),Z4024⟩,⟨Z907,(R u57 Z2074 57),Z3390,Z4117⟩⟩,⟨⟨(R u65 Z69 65),(R Z1314 u58 58),Z2398,Z3827⟩,⟨Z460,Z1568,Z2676,Z3958⟩,⟨(R u7 Z725 7),Z1850,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z4042⟩,⟨Z972,(R Z2194 u59 59),Z3519,Z4142⟩⟩,⟨⟨Z185,(R u60 Z1404 60),Z2462,Z3881⟩,⟨Z509,Z1594,Z2771,(R Z3981 u84 84)⟩,⟨Z794,(R u101 Z1890 101),Z3231,(R Z4067 u32 32)⟩,⟨(R Z1072 u69 69),(R u60 Z2235 60),Z3579,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u89 89) u125 125),Z2557,Z3914⟩,⟨Z594,Z1656,Z2843,Z3999⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z3317,Z4091⟩,⟨(R u7 Z1145 7),(R u37 Z2291 37),Z3670,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u57 Z1244 57),Z2368,Z3774⟩,⟨(R u65 Z415 65),Z1534,(R u60 (R u56 Z2652 56) 60),Z3944⟩,⟨Z687,Z1763,(R u122 (R u121 Z2977 121) 122),Z4028⟩,⟨Z917,Z2128,Z3433,Z4121⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1363 u59 59),Z2409,Z3854⟩,⟨Z472,Z1580,(R u101 Z2742 101),Z3963⟩,⟨(R u71 Z745 71),Z1865,(R u57 Z3112 57),Z4048⟩,⟨Z993,(R Z2218 u105 105),Z3531,Z4148⟩⟩,⟨⟨Z264,(R Z1415 u32 32),Z2475,Z3885⟩,⟨Z522,Z1603,Z2788,(R Z3985 u84 84)⟩,⟨Z798,(R u101 Z1898 101),(R (R Z3236 u59 59) u64 64),(R Z4072 u32 32)⟩,⟨Z1101,(R u60 Z2242 60),Z3591,Z1101⟩⟩,⟨⟨(R u71 Z330 71),Z1506,(R Z2567 u58 58),Z3922⟩,⟨(R Z598 u92 92),(R u37 (R u1 Z1672 1) 37),(R u56 Z2863 56),Z4006⟩,⟨Z873,(R u101 (R u71 Z1988 71) 101),Z3325,Z4103⟩,⟨(R u71 Z1165 71),(R u101 Z2317 101),Z3708,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1253 57),Z2376,Z3780⟩,⟨Z440,Z1540,(R u60 (R u56 Z2658 56) 60),Z3948⟩,⟨Z701,Z1813,(R u122 (R u121 Z2981 121) 122),Z4034⟩,⟨Z935,(R Z2141 u58 58),Z3469,Z4132⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1384,Z2418,Z3873⟩,⟨Z480,Z1584,Z2758,Z3968⟩,⟨Z754,Z1869,(R u57 Z3124 57),Z4053⟩,⟨Z1032,(R (R Z2222 u105 105) u123 123),Z3564,Z4156⟩⟩,⟨⟨Z287,Z1470,Z2485,(R Z3899 u84 84)⟩,⟨Z529,Z1636,(R Z2801 u120 120),(R Z3989 u84 84)⟩,⟨Z803,(R u37 Z1909 37),(R (R Z3260 u123 123) u125 125),(R Z4078 u32 32)⟩,⟨Z1115,Z2253,Z3613,Z1115⟩⟩,⟨⟨(R u7 Z343 7),Z1510,Z2601,Z3926⟩,⟨Z609,Z1712,(R (R u56 Z2880 56) u64 64),Z4015⟩,⟨Z880,Z2011,Z3339,Z4107⟩,⟨(R u71 Z1174 71),Z2339,Z3716,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1302,Z2382,Z3786⟩,⟨Z456,Z1551,(R u60 Z2662 60),Z3952⟩,⟨(R u7 Z716 7),Z1819,(R (R (R u60 (R (R Z3073 u58 58) u59 59) 60) u64 64) u188 188),Z4038⟩,⟨Z958,Z2170,Z3500,Z4138⟩⟩,⟨⟨Z164,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2440,Z3877⟩,⟨Z485,Z1589,(R u56 Z2765 56),Z3974⟩,⟨(R Z783 u32 32),(R u37 Z1879 37),(R (R Z3181 u58 58) u64 64),Z4058⟩,⟨Z1054,Z2228,Z3570,Z1054⟩⟩,⟨⟨(R Z296 u69 69),(R Z1494 u89 89),(R u57 Z2493 57),Z3905⟩,⟨Z546,Z1647,(R u56 Z2808 56),(R Z3993 u84 84)⟩,⟨(R u65 Z840 65),(R u101 Z1936 101),Z3294,Z4086⟩,⟨Z1126,Z2262,Z3645,Z1126⟩⟩,⟨⟨(R u71 Z363 71),Z1520,(R (R Z2641 u113 113) u123 123),Z3935⟩,⟨(R Z647 u69 69),Z1732,(R (R u56 Z2885 56) u64 64),Z4020⟩,⟨Z884,Z2055,Z3382,Z4113⟩,⟨(R u56 Z1195 56),Z2347,Z3752,(R u56 Z1195 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1231 u84 84) u120 120),Z2359,Z3759⟩,⟨(R u71 Z370 71),Z1530,(R u56 Z2648 56),Z3941⟩,⟨Z677,Z1754,(R u57 Z2927 57),Z4025⟩,⟨Z908,(R u57 Z2080 57),Z3422,Z4118⟩⟩,⟨⟨(R u65 Z70 65),(R u122 Z1333 122),Z2401,Z3829⟩,⟨Z467,Z1569,(R (R (R Z2695 u84 84) u120 120) u124 124),Z3959⟩,⟨(R u71 Z736 71),Z1851,(R u57 Z3106 57),Z4043⟩,⟨Z975,(R Z2195 u59 59),Z3524,Z4145⟩⟩,⟨⟨(R Z190 u84 84),(R u60 Z1409 60),Z2463,Z3882⟩,⟨Z512,Z1595,Z2772,(R Z3982 u84 84)⟩,⟨Z795,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),(R Z4068 u32 32)⟩,⟨(R Z1075 u69 69),(R u60 Z2237 60),Z3581,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1499 u89 89) u125 125),(R Z2562 u58 58),Z3916⟩,⟨(R Z595 u92 92),(R Z1657 u92 92),Z2850,Z4000⟩,⟨Z868,(R u37 (R u7 Z1971 7) 37),Z3319,Z4099⟩,⟨(R u7 Z1149 7),Z2299,Z3690,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1245 57),Z2369,Z3775⟩,⟨(R u65 Z418 65),Z1537,(R u56 Z2654 56),(R Z3945 u32 32)⟩,⟨Z696,Z1765,(R u122 (R u121 Z2978 121) 122),Z4029⟩,⟨Z919,Z2130,Z3437,Z4128⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1364 u59 59),Z2411,Z3861⟩,⟨Z477,Z1581,(R (R Z2748 u113 113) u125 125),Z3964⟩,⟨(R u71 Z746 71),Z1866,(R u57 Z3116 57),Z4049⟩,⟨Z1023,(R (R Z2219 u105 105) u123 123),Z3534,Z4151⟩⟩,⟨⟨Z267,Z1447,Z2477,Z3895⟩,⟨Z523,Z1604,Z2798,(R Z3986 u84 84)⟩,⟨Z800,(R u101 Z1901 101),Z3246,(R Z4073 u32 32)⟩,⟨Z1102,(R u60 Z2243 60),Z3593,Z1102⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1507,(R u122 Z2578 122),Z3923⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),(R u56 Z2865 56),Z4008⟩,⟨Z875,(R u101 (R u71 Z1997 71) 101),Z3327,Z4104⟩,⟨(R u71 Z1167 71),Z2329,Z3710,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1254 57),Z2378,Z3782⟩,⟨Z447,Z1541,(R u56 Z2659 56),Z3949⟩,⟨Z702,Z1814,(R u122 (R u121 Z2982 121) 122),(R Z4035 u32 32)⟩,⟨Z940,(R Z2142 u58 58),Z3472,Z4133⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1388 u89 89) u92 92),Z2420,Z3874⟩,⟨Z481,Z1585,Z2760,Z3970⟩,⟨Z759,Z1870,Z3158,Z4055⟩,⟨(R Z1046 u5 5),Z2223,Z3566,Z4157⟩⟩,⟨⟨Z288,Z1471,Z2486,(R Z3900 u84 84)⟩,⟨Z535,Z1640,(R Z2803 u120 120),(R Z3990 u84 84)⟩,⟨Z804,(R u37 Z1912 37),(R Z3262 u123 123),Z4080⟩,⟨Z1121,Z2254,Z3620,Z1121⟩⟩,⟨⟨(R u7 Z344 7),Z1517,(R Z2615 u59 59),Z3927⟩,⟨Z628,Z1724,(R (R u56 Z2881 56) u64 64),Z4017⟩,⟨Z881,(R u56 Z2023 56),Z3351,Z4108⟩,⟨(R u71 Z1175 71),Z2341,Z3718,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1310 u58 58),Z2388,Z3787⟩,⟨Z457,Z1553,(R u60 (R u56 Z2664 56) 60),Z3953⟩,⟨(R u7 Z720 7),Z1821,(R (R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64) u188 188),Z4039⟩,⟨Z961,Z2177,Z3501,Z4139⟩⟩,⟨⟨Z178,Z1396,(R Z2456 u64 64),Z3878⟩,⟨Z490,Z1590,(R u56 Z2766 56),Z3975⟩,⟨Z787,(R u37 Z1880 37),(R Z3183 u58 58),Z4063⟩,⟨Z1056,(R u60 Z2229 60),Z3572,Z1056⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1495 u89 89) u125 125),(R u57 Z2497 57),Z3906⟩,⟨Z568,(R Z1653 u92 92),(R u56 Z2811 56),(R Z3994 u84 84)⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z3300,Z4087⟩,⟨Z1127,Z2264,Z3663,Z1127⟩⟩,⟨⟨(R u71 Z365 71),(R Z1521 u32 32),(R (R Z2642 u113 113) u123 123),Z3936⟩,⟨(R Z651 u69 69),Z1734,(R u57 Z2923 57),Z4021⟩,⟨Z887,(R Z2061 u120 120),Z3384,Z4114⟩,⟨(R u56 Z1198 56),Z2348,Z3753,(R u56 Z1198 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483619 ok2483619)
