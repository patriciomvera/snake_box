import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (lf 59926403964965) (lf 13758931085) (lf 132506789388489)) (node (node (lf 1243008891927830532) (lf 3514795) (lf 1243008891927830532) (lf 1243008891927830532)) (lf 8855301943827497320592) (lf 119311441649815) (lf 140203773485287)) (node (node (lf 981886983952629915) (lf 139648178307096) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953559197) (lf 123709890928797) (lf 1153058410315186392)) (node (node (lf 88521223381137) (lf 1966192) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 6913024035) (lf 3547567))) (node (node (node (lf 13490069641) (lf 3457353) (lf 13490069641) (lf 13490069641)) (lf 103915728511141) (lf 132505178579145) (lf 7181459499)) (node (node (lf 1252030385236410391) (lf 3178861) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 34638307680295) (lf 136903762043033) (lf 132507192107217)) (node (node (lf 8117288054694580748428) (lf 125356540198966) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823216705567) (lf 12913288357932669026334) (lf 2089087)) (node (lf 6644097059) (lf 127008023060679) (lf 128108474179749) (lf 3326229))) (node (node (node (lf 11678236816) (lf 3195219) (lf 11678236816) (lf 11678236816)) (lf 11879702695) (lf 14698586323) (lf 62129722662957)) (node (node (lf 31337759301653) (lf 3391859) (lf 31337759301653) (lf 31337759301653)) (lf 66524816023607) (lf 9150593986187708924056) (lf 1007699)) (node (node (lf 12819112095) (lf 131954281152576) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 53332555735073) (lf 9445881521099733975230)) (node (lf 1324114368627269666) (lf 110514274869385) (lf 131407143526567) (lf 3522847))) (node (node (node (lf 14026940553) (lf 3359067) (lf 14026940553) (lf 14026940553)) (lf 62125695672337) (lf 119311307415701) (lf 69826572574827)) (node (node (lf 972865490711134356) (lf 3383707) (lf 972865490711134356) (lf 972865490711134356)) (lf 1126004373065261210) (lf 14967070875) (lf 16712130743)) (node (node (lf 53328528777241) (lf 1736788) (lf 53328528777241) (lf 53328528777241)) (lf 11806208974138999439392) (lf 141302345474257) (lf 1157564758318907584)) (node (lf 127555161342088) (lf 1794253) (lf 66527500755017) (lf 3326257)))) (node (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (lf 59926672416805) (lf 1712209) (lf 15638241481)) (node (node (lf 14295441557) (lf 3424613) (lf 14295441557) (lf 14295441557)) (lf 12684927125) (lf 9076770979996205891734) (lf 1144046262788374702)) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (lf 35738356244535) (lf 995415378645057692) (lf 140754200363224)) (node (lf 123705863938193) (lf 11953940561512800755716) (lf 128658297356515) (lf 3293449))) (node (node (node (lf 24740957888517) (lf 3195211) (lf 24740957888517) (lf 24740957888517)) (lf 6936768500368374268044) (lf 123709085524113) (lf 16846266603)) (node (node (lf 12282175639) (lf 3244399) (lf 12282175639) (lf 12282175639)) (lf 11437260579666835947558) (lf 136903762026697) (lf 141303419347177)) (node (node (lf 2214846487) (lf 105565599039546) (lf 2214846487) (lf 2214846487)) (lf 106115691405487) (lf 140202833862871) (lf 69826438225983)) (node (lf 1351717) (lf 1646665) (lf 1062975421309026468) (lf 3293463))) (node (node (node (lf 5435957261) (lf 3375445) (lf 5435957261) (lf 5435957261)) (lf 12819226795) (lf 1794259) (lf 13429720636300764741676)) (node (node (lf 31338296188937) (lf 3252619) (lf 31338296188937) (lf 31338296188937)) (lf 1531963) (lf 8255152219) (lf 679987)) (node (node (lf 14966579355) (lf 116561655005256) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 1585320401457250336) (lf 141304358969585)) (node (lf 126456052433063) (lf 119310502109321) (lf 9076870068535266394310) (lf 3391779))) (node (node (node (lf 7674638256168252833928) (lf 3244381) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460911) (lf 972894631594852500) (lf 69826438324327)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 35738222026797) (lf 53332555816989) (lf 16577781975)) (node (node (lf 35736342700049) (lf 136353804124246) (lf 35736342700049) (lf 35736342700049)) (lf 106115557105825) (lf 141302345375905) (lf 3195139)) (node (lf 32438613270563) (lf 1679437) (lf 66528037642313) (lf 3473719)))) (node (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (lf 59927477723173) (lf 53331750395921) (lf 16712016073)) (node (node (lf 117108525703317) (lf 3359079) (lf 117108525703317) (lf 117108525703317)) (lf 1343636) (lf 119311441764553) (lf 62129856716849)) (node (node (lf 85837127663781805736280084) (lf 131951865233436) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356211759) (lf 53332690034719) (lf 8523833403)) (node (lf 123708011454617) (lf 116561924391109) (lf 13134568226422340206660) (lf 3162383))) (node (node (node (lf 112710479126669) (lf 3342667) (lf 112710479126669) (lf 112710479126669)) (lf 3288719403) (lf 1080978823225868432) (lf 16040943787)) (node (node (lf 118209782161559) (lf 3375473) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579116744491030) (lf 123709622395033) (lf 132507057660081)) (node (node (lf 4228112411) (lf 131953878499386) (lf 4228112411) (lf 4228112411)) (lf 106115691372703) (lf 140202699579551) (lf 1720444884026638398)) (node (lf 1417381) (lf 57729796874311) (lf 61029942616135) (lf 3473689))) (node (node (node (lf 3288604689) (lf 3490133) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 1531274456545771588) (lf 132507057823917)) (node (node (lf 10330428900450345598984) (lf 3449251) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 94902964506261946789871642) (lf 6376087579) (lf 2023635)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356162593) (lf 141302345490653) (lf 141304358904001)) (node (lf 11879637129) (lf 8560226109437932765320) (lf 9076870068535266164902) (lf 3227943))) (node (node (node (lf 1269911) (lf 3277151) (lf 1269911) (lf 1269911)) (lf 11879686289) (lf 52232641470487) (lf 13503521126143666995246)) (node (node (lf 1270064574955225115) (lf 102264782405656) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 1423172670715281436) (lf 53332555702301) (lf 2039929)) (node (node (lf 87046200935750735069642768) (lf 1835104) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1153027620231151776) (lf 9445746397716005126304) (lf 3293443)) (node (lf 10994736881380318601250) (lf 6241755205) (lf 15638257893) (lf 3359035)))) (node (node (node (node (lf 40133852274697) (lf 3342663) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307651596) (lf 62128917192721) (lf 7315742763)) (node (node (lf 30238650343447) (lf 3506535) (lf 30238650343447) (lf 30238650343447)) (lf 31339772796951) (lf 136904298930391) (lf 13577312605488242360368)) (node (node (lf 103914654638235) (lf 1409068) (lf 103914654638235) (lf 103914654638235)) (lf 69823350956063) (lf 69825364451415) (lf 17114816731)) (node (lf 8265006124671624773776) (lf 56630687899719) (lf 13134568226422339960868) (lf 3293455))) (node (node (node (lf 148437157003280) (lf 3211601) (lf 148437157003280) (lf 148437157003280)) (lf 4228243495) (lf 6107603027) (lf 62129722712165)) (node (node (lf 963870386419859607) (lf 3482023) (lf 963870386419859607) (lf 963870386419859607)) (lf 135252682399910) (lf 8265118743802991411352) (lf 9445818464107209818288)) (node (node (lf 6375858207) (lf 117660629778496) (lf 6375858207) (lf 6375858207)) (lf 105015911309487) (lf 1843297) (lf 140204578824415)) (node (lf 1368103) (lf 12101532526851584983048) (lf 13208364209916567371814) (lf 3277083))) (node (node (node (lf 10805715085) (lf 3424599) (lf 10805715085) (lf 10805715085)) (lf 62125695688749) (lf 121510599237843) (lf 1067481769849749676)) (node (node (lf 119307280507017) (lf 3187075) (lf 119307280507017) (lf 119307280507017)) (lf 94905178115550791936065562) (lf 14832853203) (lf 137455464104146)) (node (node (lf 53328528793625) (lf 117661971955796) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238779568176) (lf 141302345490593) (lf 141303956119745)) (node (lf 96768164659336) (lf 745549) (lf 66527500755045) (lf 3391789))) (node (node (node (lf 15944596496389) (lf 3408225) (lf 15944596496389) (lf 15944596496389)) (lf 12953460881) (lf 1540282755446358038) (lf 140203907735787)) (node (node (lf 12550643867) (lf 117657945423896) (lf 12550643867) (lf 12550643867)) (lf 106115557187741) (lf 123709890978005) (lf 206716307046456)) (node (node (lf 123705863954589) (lf 136354743648356) (lf 123705863954589) (lf 123705863954589)) (lf 46734412161093) (lf 6913040483) (lf 3416479)) (node (lf 26941055131685) (lf 14832771277) (lf 136904835915977) (lf 3195197))))) (node (node (node (node (node (lf 17314365444) (lf 3440961) (lf 17314365444) (lf 17314365444)) (lf 59927477723179) (lf 15906611405) (lf 16175145189)) (node (node (lf 1243039678253408260) (lf 3539297) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 3959873587) (lf 9076798002144061571270) (lf 140203773485231)) (node (node (lf 1286173) (lf 94568469331996) (lf 1286173) (lf 1286173)) (lf 12684992669) (lf 123709890863261) (lf 140754200477928)) (node (node (lf 106113677893785) (lf 139654083887216) (lf 106113677893785) (lf 106113677893785)) (lf 55531042086981) (lf 15504023779) (lf 3178761))) (node (node (node (lf 13490135177) (lf 3490121) (lf 13490135177) (lf 13490135177)) (lf 130304812916909) (lf 132506252353741) (lf 109412288176133265261609002)) (node (node (lf 1252047977422454807) (lf 3309933) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 34638307680279) (lf 123709622493385) (lf 132507192107185)) (node (node (lf 8117414157133615939732) (lf 131953610063926) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 69823216672815) (lf 12913288357382577635358) (lf 69827243663455)) (node (lf 3422904355) (lf 14362935495) (lf 1062977070778040516) (lf 3211543))) (node (node (node (lf 1187857) (lf 3227987) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 1745107) (lf 62129722466349)) (node (node (lf 31338296188951) (lf 3424627) (lf 31338296188951) (lf 31338296188951)) (lf 66524279136281) (lf 1794139) (lf 1007667)) (node (node (lf 14966595743) (lf 136352327729216) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 1585320401457348688) (lf 9445881521099197104318)) (node (lf 12282355879) (lf 119310502125705) (lf 135805726941351) (lf 3178785))) (node (node (node (lf 11879587985) (lf 3539291) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 121510330671253) (lf 69826572574823)) (node (node (lf 972861642219094152) (lf 3408255) (lf 972861642219094152) (lf 972861642219094152)) (lf 1126003273486385306) (lf 9224371956933029675162) (lf 17114783975)) (node (node (lf 35736342732817) (lf 123159664394326) (lf 35736342732817) (lf 35736342732817)) (lf 106115691421873) (lf 123709890896033) (lf 1157561459784024256)) (node (lf 127555161325704) (lf 1925325) (lf 66528037642341) (lf 3359031)))) (node (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (lf 59927477755949) (lf 53331750395977) (lf 136905372803273)) (node (node (lf 1286293) (lf 3457381) (lf 1286293) (lf 1286293)) (lf 12617810068) (lf 9076798002144061472918) (lf 1144045712696983726)) (node (node (lf 51129505521685) (lf 117658213859356) (lf 51129505521685) (lf 51129505521685)) (lf 35738356244527) (lf 1826911) (lf 2056315)) (node (lf 123708011454621) (lf 117111747322053) (lf 1876069) (lf 3326217))) (node (node (node (lf 42334217805837) (lf 3244363) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486564) (lf 132505178546321) (lf 15906726059)) (node (node (lf 14429659287) (lf 3285391) (lf 14429659287) (lf 14429659287)) (lf 11437260579666835947542) (lf 119311307448473) (lf 132507057856721)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 123710025162911) (lf 1720444884832075870)) (node (lf 55528357404707) (lf 44535120453701) (lf 1062977070777794724) (lf 3375385))) (node (node (node (lf 2214731785) (lf 3391829) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 1744981) (lf 132507057873125)) (node (node (lf 10330320810210796666888) (lf 3375481) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 34638576115755) (lf 6241869851) (lf 1666398938913718322)) (node (node (lf 12819095703) (lf 117661166649416) (lf 12819095703) (lf 12819095703)) (lf 35738356260913) (lf 1585320401323032608) (lf 141304358969569)) (node (lf 11879637157) (lf 128106595131529) (lf 9076870068535266394278) (lf 3522851))) (node (node (node (lf 1237141) (lf 3277149) (lf 1237141) (lf 1237141)) (lf 16174686383) (lf 990909030104334484) (lf 61030076833839)) (node (node (lf 32437673631771) (lf 3539327) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026781) (lf 51133398294557) (lf 16577781943)) (node (node (lf 53328528744465) (lf 1753174) (lf 53328528744465) (lf 53328528744465)) (lf 141300197728417) (lf 9445746397716005191888) (lf 3227907)) (node (lf 58827831877675) (lf 5436448837) (lf 132506789404901) (lf 3506487)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3162439) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 59926403915789) (lf 62128917192777) (lf 9150666052579048063176)) (node (node (lf 14295441557) (lf 3408231) (lf 14295441557) (lf 14295441557)) (lf 12617810068) (lf 136903762043093) (lf 13577312605488510992464)) (node (node (lf 85837127663781805736280076) (lf 1277980) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356211743) (lf 69825498701911) (lf 8255266875)) (node (lf 123708011454609) (lf 125358017413317) (lf 13134568226422340206628) (lf 3211535))) (node (node (node (lf 112161730035853) (lf 3440973) (lf 112161730035853) (lf 112161730035853)) (lf 3288719399) (lf 1080987069898653840) (lf 15772442795)) (node (node (lf 12282224791) (lf 3408241) (lf 12282224791) (lf 12282224791)) (lf 135802505322663) (lf 136904298930329) (lf 9445818464107210014928)) (node (node (lf 6375596059) (lf 1523770) (lf 6375596059) (lf 6375596059)) (lf 140200686117047) (lf 1008928926708973726) (lf 14093884496544365527102)) (node (lf 15369347237) (lf 44535120437257) (lf 61029808365639) (lf 3490073))) (node (node (node (lf 5436088337) (lf 3539285) (lf 5436088337) (lf 5436088337)) (lf 8781505959783715651750) (lf 1531274456545771540) (lf 132507057627309)) (node (node (lf 10330428900450345582600) (lf 3473785) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 94905178124558541550665770) (lf 6107586587) (lf 2056419)) (node (node (lf 1318945) (lf 131954818023496) (lf 1318945) (lf 1318945)) (lf 35738221944865) (lf 123710025212065) (lf 141304358772929)) (node (lf 15637815463) (lf 8560262138234951729288) (lf 9076870067985174806694) (lf 3309863))) (node (node (node (lf 1728663) (lf 3318163) (lf 1728663) (lf 1728663)) (lf 16174686381) (lf 52232641372183) (lf 13503584177088541573166)) (node (node (lf 1270064576834289691) (lf 105563317338136) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1423171021246398492) (lf 51132995575837) (lf 25233924200)) (node (node (lf 87046201075363972919787536) (lf 139653010145376) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 3318163)) (node (lf 128654538801323) (lf 7315628109) (lf 136905372803303) (lf 3391803)))) (node (node (node (node (lf 1188963496839159812) (lf 3375433) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 90673421238057828838834188) (lf 12396644407632368042000) (lf 7449960547)) (node (node (lf 47830836387863) (lf 3539303) (lf 47830836387863) (lf 47830836387863)) (lf 34638441930791) (lf 123709622509721) (lf 13577312604388730732592)) (node (node (lf 121508719763613) (lf 109963377180726) (lf 121508719763613) (lf 121508719763613)) (lf 34638576148527) (lf 52232909938719) (lf 17114816699)) (node (lf 2617548835) (lf 179226167279687) (lf 128108474425541) (lf 3326223))) (node (node (node (lf 1302673) (lf 3244369) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 6107619411) (lf 62129722712109)) (node (node (lf 1253401) (lf 3506545) (lf 1253401) (lf 1253401)) (lf 135252682399894) (lf 9150593986187843240088) (lf 9445818464106941382832)) (node (node (lf 86441664369572614550798358) (lf 123158187999296) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911309471) (lf 53332690051153) (lf 140203773386943)) (node (lf 56628540137507) (lf 12101532530700077023240) (lf 13208337187768711561254) (lf 3326235))) (node (node (node (lf 11879456909) (lf 3473751) (lf 11879456909) (lf 11879456909)) (lf 62126769446959) (lf 119311307530437) (lf 1080994217999302828)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (lf 138001528627387) (lf 16846135515) (lf 17114800375)) (node (node (lf 53330676293663) (lf 123159530176596) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779568160) (lf 123709890961617) (lf 141303419248833)) (node (lf 127555161342116) (lf 876621) (lf 57731273498697) (lf 3522861))) (node (node (node (lf 46731190542357) (lf 3440993) (lf 46731190542357) (lf 46731190542357)) (lf 16174817457) (lf 1540278906820018198) (lf 140203907735783)) (node (node (lf 120409073885339) (lf 131951596797976) (lf 120409073885339) (lf 120409073885339)) (lf 12685107373) (lf 123709890977949) (lf 206716307046456)) (node (node (lf 106113677910169) (lf 1867876) (lf 106113677910169) (lf 106113677910169)) (lf 55530505183301) (lf 7181475939) (lf 3449251)) (node (lf 33538393350187) (lf 15906513101) (lf 16712016103) (lf 3326269))))) (node (node (node (node (node (lf 872488965) (lf 3473729) (lf 872488965) (lf 872488965)) (lf 33538393350181) (lf 14832738445) (lf 136904835899593)) (node (node (lf 10537345173) (lf 3375461) (lf 10537345173) (lf 10537345173)) (lf 3691405347) (lf 8191327264458147414166) (lf 140203773452463)) (node (node (lf 18143888236565) (lf 100066027552796) (lf 18143888236565) (lf 18143888236565)) (lf 864795044787617948) (lf 121510330736797) (lf 140754200477912)) (node (node (lf 123705863938201) (lf 2031736) (lf 123705863938201) (lf 123705863938201)) (lf 55531042021381) (lf 15772459235) (lf 3211529))) (node (node (node (lf 109961364504713) (lf 3539273) (lf 109961364504713) (lf 109961364504713)) (lf 130304812884133) (lf 123709085556881) (lf 16040960235)) (node (node (lf 1252047979033116695) (lf 3162479) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 30239992635415) (lf 136904298930389) (lf 141303419363561)) (node (node (lf 8117414157133615890572) (lf 1490998) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 69823216672799) (lf 123710025195735) (lf 69827243663423)) (node (lf 6644129827) (lf 15436677319) (lf 1062977070778040484) (lf 3227927))) (node (node (node (lf 1140957193) (lf 3293523) (lf 1140957193) (lf 1140957193)) (lf 16040468655) (lf 14698602707) (lf 59930162339885)) (node (node (lf 31337759301641) (lf 3506547) (lf 31337759301641) (lf 31337759301641)) (lf 66524816023577) (lf 6376104027) (lf 811091)) (node (node (lf 10671579287) (lf 1572928) (lf 10671579287) (lf 10671579287)) (lf 9371810785588751483038) (lf 12986944728738600452128) (lf 9445881518900173848766)) (node (lf 15503581351) (lf 114912455598217) (lf 131407143297191) (lf 3277089))) (node (node (node (lf 14027071633) (lf 3178845) (lf 14027071633) (lf 14027071633)) (lf 11215908654132681342992) (lf 990910679573217476) (lf 62129856897071)) (node (node (lf 972865490711134344) (lf 3441023) (lf 972865490711134344) (lf 972865490711134344)) (lf 1126004372998013082) (lf 1810525) (lf 17114783959)) (node (node (lf 53328528777233) (lf 125358687682646) (lf 53328528777233) (lf 53328528777233)) (lf 106115691421857) (lf 141302345474209) (lf 3162371)) (node (lf 32438747504683) (lf 1925339) (lf 62129454227529) (lf 3408183)))) (node (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (lf 59926672416781) (lf 62127843418185) (lf 16712081641)) (node (node (lf 1745045) (lf 3506533) (lf 1745045) (lf 1745045)) (lf 1540260) (lf 9076798001593970114710) (lf 1974385)) (node (node (lf 51129237020685) (lf 123155772080156) (lf 51129237020685) (lf 51129237020685)) (lf 35738356244511) (lf 53332690034775) (lf 8523833451)) (node (lf 106113677861009) (lf 125907840344261) (lf 57731139264581) (lf 3178765))) (node (node (node (lf 9887797112474236461060) (lf 3260747) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 132506252353681) (lf 16040943843)) (node (node (lf 100615985504407) (lf 3309935) (lf 100615985504407) (lf 100615985504407)) (lf 11437233557518980268054) (lf 136903762026649) (lf 141303419347153)) (node (node (lf 6375612447) (lf 117660227125306) (lf 6375612447) (lf 6375612447)) (lf 140200686117051) (lf 140202833862815) (lf 1720444884832075838)) (node (lf 55528357404677) (lf 57729259987013) (lf 1892455) (lf 3408153))) (node (node (node (lf 3288473609) (lf 3424597) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 46734814781461) (lf 132507057873069)) (node (node (lf 10330428900450345598996) (lf 3408249) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638576050203) (lf 6376087635) (lf 2056439)) (node (node (lf 14966579351) (lf 123158724870216) (lf 14966579351) (lf 14966579351)) (lf 35738356260897) (lf 123710025212121) (lf 141304358969537)) (node (lf 11208532105) (lf 119311039013001) (lf 8781695141208057757862) (lf 3309861))) (node (node (node (lf 1269909) (lf 3162463) (lf 1269909) (lf 1269909)) (lf 132504104607919) (lf 990910679573102740) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 85772107743256) (lf 50031738724379) (lf 50031738724379)) (lf 33539064438813) (lf 53332555767885) (lf 16577650871)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 869299194305052832) (lf 8302034753247350751392) (lf 3252619)) (node (lf 58827831861283) (lf 6241787981) (lf 136904835916005) (lf 3522871)))) (node (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (lf 90671650296583557193433100) (lf 53331750363153) (lf 1925227)) (node (node (lf 14295474325) (lf 3424615) (lf 14295474325) (lf 14295474325)) (lf 12617810068) (lf 119311441764505) (lf 13577312605488510992432)) (node (node (lf 85837127663780156267462668) (lf 117659287601196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823350956087) (lf 53332690001951) (lf 8255135803)) (node (lf 7084274890716363292816) (lf 125358554316997) (lf 13134550210374361710628) (lf 3244303))) (node (node (node (lf 253969) (lf 3457357) (lf 253969) (lf 253969)) (lf 4228259887) (lf 1728595) (lf 9224444023324234498218)) (node (node (lf 14429905047) (lf 3441009) (lf 14429905047) (lf 14429905047)) (lf 135802505322647) (lf 136903761928345) (lf 9445818464107210014896)) (node (node (lf 4228112407) (lf 109964048269376) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 1144037465621479582) (lf 141304358887615)) (node (lf 1876133) (lf 57729796874249) (lf 61029808136231) (lf 3522841))) (node (node (node (lf 5436219409) (lf 3359063) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 1531270608053633044) (lf 1080994218402152620)) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (lf 94905178124558541550665754) (lf 104576584825608357357961242) (lf 2056403)) (node (node (lf 35736342749213) (lf 136352864600136) (lf 35736342749213) (lf 35736342749213)) (lf 35737953509409) (lf 123710025179345) (lf 141303956250849)) (node (lf 15637733513) (lf 8560262142083443769480) (lf 1908841) (lf 3326247))) (node (node (node (lf 115459056910484) (lf 3342687) (lf 115459056910484) (lf 115459056910484)) (lf 106114751766673) (lf 1540282755446358086) (lf 13503584176538450182190)) (node (node (lf 10671595675) (lf 109961363914776) (lf 10671595675) (lf 10671595675)) (lf 12953559227) (lf 12839366271999406604316) (lf 206716307046456)) (node (node (lf 88521357631641) (lf 126459138850916) (lf 88521357631641) (lf 88521357631641)) (lf 1153027620096835744) (lf 9445746396616225063072) (lf 3326211)) (node (lf 128655344124075) (lf 100344827939109294114897932) (lf 132506789404873) (lf 3440955)))) (node (node (node (node (lf 1188989885118226436) (lf 3408201) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 90673421238059478307602444) (lf 12396716465226405969936) (lf 8255299691)) (node (node (lf 47832447000599) (lf 3359083) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930775) (lf 136903762043081) (lf 132507192107241)) (node (node (lf 121506572181645) (lf 116560447045686) (lf 121506572181645) (lf 121506572181645)) (lf 34638576148511) (lf 69825364418591) (lf 16846250171)) (node (lf 2886000675) (lf 179227241021511) (lf 130307497681093) (lf 3490065))) (node (node (node (lf 1433745) (lf 3293521) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 1522266157846528083) (lf 59930565189677)) (node (node (lf 18143619768341) (lf 3539313) (lf 18143619768341) (lf 18143619768341)) (lf 135252212498582) (lf 9150562459341049888920) (lf 9445818463007429755056)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (lf 140200551866551) (lf 53332690051105) (lf 9445881521099734106334)) (node (lf 56628540203047) (lf 12101532530700077006856) (lf 13208364209916567142438) (lf 3391773))) (node (node (node (lf 10805715081) (lf 3490135) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 121510599237829) (lf 1957999)) (node (node (lf 119307817394313) (lf 3416479) (lf 119307817394313) (lf 119307817394313)) (lf 855787295844155546) (lf 14832853147) (lf 16712130791)) (node (node (lf 18143888220177) (lf 125358553464916) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238779502624) (lf 141302345474265) (lf 1157564758855909600)) (node (lf 1044931881714614408) (lf 876635) (lf 66528037642343) (lf 3178801))) (node (node (node (lf 46730922074117) (lf 3473761) (lf 46730922074117) (lf 46730922074117)) (lf 16174686353) (lf 1540282755446259734) (lf 132507192058031)) (node (node (lf 12550660251) (lf 136349643374616) (lf 12550660251) (lf 12550660251)) (lf 12685107357) (lf 121510733455517) (lf 141303956299993)) (node (node (lf 123705863954585) (lf 131956831289446) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 6778806307) (lf 3514795)) (node (lf 59926672416811) (lf 14832738501) (lf 15638257865) (lf 3350935))))) (node (node (node (node (node (lf 1409359877) (lf 3506497) (lf 1409359877) (lf 1409359877)) (lf 26941055082509) (lf 15906480269) (lf 16712016101)) (node (node (lf 1253525) (lf 3391845) (lf 1253525) (lf 1253525)) (lf 3959840803) (lf 9076798002144061571222) (lf 1080995317913796782)) (node (node (lf 15944730714125) (lf 102265050841116) (lf 15944730714125) (lf 15944730714125)) (lf 1564735) (lf 1008927827197264028) (lf 136905708339416)) (node (node (lf 106113677893777) (lf 2080894) (lf 106113677893777) (lf 106113677893777)) (lf 11953868503918762827780) (lf 15772475619) (lf 3227913))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 24740957921293) (lf 24740957921293)) (lf 130303739076749) (lf 132506252353737) (lf 15906726115)) (node (node (lf 10671562903) (lf 3211631) (lf 10671562903) (lf 10671562903)) (lf 34638307581975) (lf 123709622493337) (lf 141303419363537)) (node (node (lf 1302559) (lf 139650191573046) (lf 1302559) (lf 1302559)) (lf 106115691405495) (lf 140202833862875) (lf 69827243532351)) (node (lf 87650737709102135901454371) (lf 15436792007) (lf 1044961022799544484) (lf 3277079))) (node (node (node (lf 2214731789) (lf 3342675) (lf 2214731789) (lf 2214731789)) (lf 11745452199) (lf 1761491) (lf 13429734148749316948012)) (node (node (lf 18143619751945) (lf 3539315) (lf 18143619751945) (lf 18143619751945)) (lf 1405158271937331224) (lf 6241869907) (lf 811059)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 1585320401457348640) (lf 9408965512754617893054)) (node (lf 15503646887) (lf 128107668906181) (lf 135805189808295) (lf 3359011))) (node (node (node (lf 14027202705) (lf 3195229) (lf 14027202705) (lf 14027202705)) (lf 11216124826914795126800) (lf 990910679573217428) (lf 69826572574767)) (node (node (lf 972865490711117960) (lf 3473791) (lf 972865490711117960) (lf 972865490711117960)) (lf 1548349) (lf 53332555817045) (lf 17114783927)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744829) (lf 123709622460577) (lf 3187075)) (node (lf 58827026571307) (lf 15705260236) (lf 66527500738633) (lf 3424567)))) (node (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (lf 33538124849165) (lf 62128917192781) (lf 16175145161)) (node (node (lf 10537345173) (lf 3539301) (lf 10537345173) (lf 10537345173)) (lf 1540244) (lf 123709622509781) (lf 62129856946257)) (node (node (lf 85835946946058649289785356) (lf 125354795368476) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823350956091) (lf 69825498701915) (lf 8523833435)) (node (lf 123705863905425) (lf 125908377215173) (lf 59930162274341) (lf 3195149))) (node (node (node (lf 9887797121270329483268) (lf 3293515) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 1008921229187940496) (lf 16846282987)) (node (node (lf 118208171548823) (lf 3342703) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835849238) (lf 136904298930377) (lf 141303419347121)) (node (node (lf 2080595991) (lf 125356808634426) (lf 2080595991) (lf 2080595991)) (lf 106115691372719) (lf 140202699612375) (lf 1720444884831944766)) (node (lf 1315075282931302404) (lf 40136939708425) (lf 57731273482311) (lf 3424537))) (node (node (node (lf 5435957257) (lf 3473749) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 51132995510293) (lf 132507057823949)) (node (node (lf 10330428896601853558792) (lf 3424633) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 67624193450027) (lf 8255168603) (lf 2023651)) (node (node (lf 14966841503) (lf 125357748158536) (lf 14966841503) (lf 14966841503)) (lf 35738356228145) (lf 123710025212113) (lf 141304358904033)) (node (lf 15637733541) (lf 8560262142083443769540) (lf 9076843046387410583718) (lf 3211559))) (node (node (node (lf 1728661) (lf 3211615) (lf 1728661) (lf 1728661)) (lf 12953460909) (lf 1761367) (lf 69826438291503)) (node (node (lf 1270046982769180699) (lf 100065759117336) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 35738221912093) (lf 53332555767837) (lf 9372063017957162926262)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 1153027620231151792) (lf 9445746397716005191840) (lf 3285391)) (node (lf 10994736874783114616866) (lf 7315529805) (lf 128108608659657) (lf 3309881)))) (node (node (node (node (lf 40133852209157) (lf 3227975) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238059478307651620) (lf 62127843385361) (lf 7449976939)) (node (node (lf 1237015) (lf 3457383) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 123709622509769) (lf 111225344864161882050265136)) (node (node (lf 85837127663781805736230924) (lf 131952938975276) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956079) (lf 69825498701855) (lf 17114816747)) (node (lf 8264866511433774596240) (lf 1630279) (lf 13134568224772871192612) (lf 3260687))) (node (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (lf 7449485359) (lf 5839167571) (lf 1941613)) (node (node (lf 118209782210711) (lf 3457393) (lf 118209782210711) (lf 118209782210711)) (lf 104465886920854) (lf 9150593986187843240136) (lf 8892402629997261095088)) (node (node (lf 6375596055) (lf 116561118134336) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 1144036915530088606) (lf 141304358756543)) (node (lf 15369347237) (lf 12101532530700077023300) (lf 13208364209916567371846) (lf 3195163))) (node (node (node (lf 82209907429036952849055752) (lf 3408215) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622125) (lf 1531274456545656852) (lf 1080994218401956012)) (node (node (lf 119307817394327) (lf 3539321) (lf 119307817394327) (lf 119307817394327)) (lf 94905178124558541550600218) (lf 14967087323) (lf 1859795)) (node (node (lf 35736342749209) (lf 1638472) (lf 35736342749209) (lf 35736342749209)) (lf 96716463925156082222497824) (lf 123710025179297) (lf 141303956250817)) (node (lf 15637717129) (lf 8560262142083443753096) (lf 62129454243941) (lf 3195179))) (node (node (node (lf 1220629) (lf 3375457) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 12617996332616565440534) (lf 132507192090855)) (node (node (lf 102815008792731) (lf 116558433779736) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 12839352759550854397980) (lf 25233924152)) (node (node (lf 106113677910173) (lf 131956697071716) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 1859683) (lf 3350935)) (node (lf 1417261) (lf 14027432133) (lf 16175145191) (lf 3522875)))) (node (node (node (node (lf 10268844169) (lf 3424585) (lf 10268844169) (lf 10268844169)) (lf 97318390292645) (lf 12396716473473078755344) (lf 7449960491)) (node (node (lf 47832447049751) (lf 3441003) (lf 47832447049751) (lf 47832447049751)) (lf 31339772698647) (lf 119311441666201) (lf 141303419363565)) (node (node (lf 121508719730837) (lf 117659958689846) (lf 121508719730837) (lf 121508719730837)) (lf 69823216705591) (lf 12913153249393756520478) (lf 16846119099)) (node (lf 3422871587) (lf 179227241136199) (lf 130307766132933) (lf 3195157))) (node (node (node (lf 1433759) (lf 3342673) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 14430150867) (lf 62129722662989)) (node (node (lf 13745439023113) (lf 3359091) (lf 13745439023113) (lf 13745439023113)) (lf 35737953558553) (lf 9150593986187843141784) (lf 1007715)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 53332689952801) (lf 9445881521099734106302)) (node (lf 1324087980348203042) (lf 119310502125765) (lf 131407277777063) (lf 3522845))) (node (node (node (lf 11879456905) (lf 3539287) (lf 11879456905) (lf 11879456905)) (lf 62126769446957) (lf 121510599237781) (lf 62129856929895)) (node (node (lf 720660063086346376) (lf 3359103) (lf 720660063086346376) (lf 720660063086346376)) (lf 1126004373065261226) (lf 16846151899) (lf 16712130775)) (node (node (lf 35736342732825) (lf 131955623329876) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238511067168) (lf 123709890961569) (lf 1157564758855778496)) (node (lf 127554490237064) (lf 181426532859980) (lf 62129454243913) (lf 3309873))) (node (node (node (lf 46731190509573) (lf 3490145) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607889) (lf 122610110881943) (lf 140203907735727)) (node (node (lf 14698143899) (lf 1245208) (lf 14698143899) (lf 14698143899)) (lf 12953559213) (lf 123709890928845) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 1884262) (lf 123708011454623) (lf 123708011454623)) (lf 46734143692805) (lf 7181492323) (lf 3522821)) (node (lf 24741897609229) (lf 15906480325) (lf 136905372803301) (lf 3375425))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaaa5afc3990b752d760b0854a96b71b3425287590e091ebe46887ae8f6b023423347818f021ed25acc25f058a20223c9c79300712d5e162825f16792d561cc8b538af216da5a8c095051d2d3e20e8039106e23643c84b4d936a0d725a5c0ab00e92d260af8aa4968f01ac1484b4591961bda5a1c1a913dd2d064e986f8967f071c15c4b3d82ce202259dc6f3134a2bda59cc4370df229942294b3780d60a3a59ac5eb0b4929b6209854a909729b44254b3380ee0a42443c2eb110d2cc605a82bc965f06a4148482b90560f7a443c15f06b5212e425888714ed27ee4fd884a94bb15e42c848bf8af210dc22a8a5d1092238445f4b2d8c222cae25a870696530df42f28598964f05b40664b2589de2c7a53bca770b292c8e285854496430df44ef4b1f86fa115a58ec4a10e092c6e2598704963302c415d4b178be2169258ac5e10df120b613d86bc8edf0f7c3b7882c83eb091c0fa4b138df6033446a87b391021eca588c2bd0572025c18380cd06ae26ee4dd87ae93db05f44f64b0f81620af22f7c5830dd20e842f785ce961b17fc3ab870290ab238442a4b0b831a09e41b94b0985ea0a32583c08d08d52c162c1838f0bde169a581c6770b0e1722580c62f0db12bfe135804095fb0ccc39f4afb8c1e1af2136c27f04da0102413c0ab090d1d9e3b3882707bd2be633185130e612bde2bc859295eb098c579c4190d352bc61d385fd07452bbe026804b06bd2bb630b861b0b212bae0a484e10a692ba621b847895cf0ee402783b695cb15e42dc4ae38e220b4a570c6c30e5d2b7e127824503c12136468884c8ad304fc2b44add863e0aaa56dc4e508d52b6612681e095af198c3494ad58dda0aea569c3a109192b460da8acc959f20a41ef4acd81160a4a565c2fb05c12b2619d8040958f0ba44994ac585822a92561c5290dca1d02560c307062a0b84195c71b130d0ca6194832a957f144c3974aaf827a0b84171814182822aba55ec6e105752aee19e82ba9573070c19c82b68c33184455841f1842a087430c81f0956f022c1474a3f866a0cdc02048918d3616ec51f8890956b070c0204ab384d60782558c4b50e112abe12480408f7b23743de4a7981d2025c53c477b8ef6233c3794aad8b2a1de64438779119a1bca555c3a10dd21222554c8d3136e2a62533c43714cd2a9e255838f0112110c2344aa586c22a8e401877b119e1bda404c80906c12a864e68594953f1b7436f83a6953b1b3c2d245698ad2066254dc38f0b4d2a662bc85d90b292a5e17f828c86570cac020488b911622e44274a9183862a4254ac243152705040204a91865e0ada547c269038607823dfc7810f7d2a3642588dd116526964d28886951709a40204a8991662a1e46e8886950b021c14547a985da24ca220c44108cd1dce3b987a895070f541e983f707292a062a58a7f8ef621ea53ec6d7011211a24efc43708a9202640489df0de929ee27784568f6f236c3db47d991ba1f6253cc08d14a929de362845494eb152c516ca2d109529ce532845693b7276c4434a7184de06c40ec4a6f910e29b63bc8a6b919a1be2534c6050e0d1f5e46d87d694cf1154532c9b11199298e4ed87bc94c3221c3bc88b30d35297e2ec86f494bb10dc3654a5b884e0f5252cc5dd0de9295e0498a55888601d2444c8d11111294e0da828c852b06d414a4a5184f61ad2527c0930956038a526c609036a077a525c27b0d7529263038708948f181c3814a45944221da521c093051d290636f84930e0928fe47088b0947b0c7c3974a3b8cca197c51cc03907be1e4c51bc8db1051116e36b845b0b4d28d6280846694671b742f68702946306d44a7487f910221fa517c4ad0e0d28b646e8878945710fc2444a29944222c2513c1b513ff023414848df93fe237a44ac8d11129289630387068fdb1e043f64a2389de059c2a34a2191c2237a50fc2e7143b02341474a1b912a23444724a198c66162250bc8d1119d28562c185f10b95284e4e588ca9423144c2a34a0f8a161caa506c43f090d282e47287e791a21f9a504c1c70572173c2e8858704a21a22503c479140b2394501c8d110b1280622086d893ff23843ff49fd887e120a4fdc8dd0f5927e62ec89f793e2253a4fac08913e7110c23349f1836a27be043829093db063c02049eb880a00ca4f4c8bf0d95279e0a9801501a1279601c801d0f2223643c149e3812a0a4a4f0c44709191e6e40c877780721ddc3cd49df8f02235a4eec37708a9214636d87028efb1df442849db91ba20024ecc4ad0e09275e0da829093ab10b42b849d38fc6232a4e7c1b9139d274622486d8939f06a40ed49cd910a272e470889093931ffc3f1c8e10fc5271e03582bc938b02a415e49c38c1a1c0a4e0c6f9137f0d6c4dec8cf1377234440149b9822e044401480eb0edb000c01c876911b61e4a3b5c0030eda1daa4dbc8b9111526d63c08808936706d42d549b191ba212a4d7c3910b4526b603b8292935701840e481e0935310b413e86ba934f0f7c418877580061ddc3ba49a591ba23323eec03904ce1e4446c87dc93470bfc4d0c1b10519267e0c48179008126762fb81c703c1266e1be8450933316e44cbc6c7055126560de86650b71264e04f85150626264623c86c90555263e20784f10a952636274850d0a8d262e4c589750bba25da4c5c5e30bb225f24c4c087051d) (q (ReplayFast.packedGroup 6 0x313a62fc6c50b753176415857d0ed52a5e14382d8922f026406641b7836e2a5a451c31f0e590f7e1ef88a28cdb19b4396491192220c0c48b4c5b8cc21cb262cc28f051a06dc045890295a71ba45694c578cbe16da610c37518420dc262ac1690ee1314e36087130e2a30cc4184c5185060b52627c31d0555313637383330575312e285872e989305b41ad4c47884615c2622c0970575310e0b2854a98830bac0b3835a987f30b422984f5986613d261ec2370e5930ee2738546987314442a34c3787da0fac22b4c35881e13b42a14c3388a60fc422a44f58ede21ac27a4865985a1dfc3cb886510e2147c21b89df08a60fc427a44d5887203b42758c2d09a930c6616851e985f055c186835a985b10e42628452985710e4273850f09a904b6095812d0e5d303e3888517181d30a622a83850ed12d8e36f8b62984f19742e548339066239231fc63f10553096187872e98470c3c5f44c21866209b260bc4af182d307e17382eb183b0a3c60dc08b122530663208918966f0ae415e8367166d305e2fc8706982b198c395483d883620f43e94c138a921a443984c118872139c2294c0f86421cba5cbc38d172d30365148694981700540694c09861e221a603c21d042e00b40f587670f19120624082bc980b1b843814c03862e0c643b84c01883a1d9c41b4bff877216545feca8710392fee447859497f31c441878abe921b05b40af890c97ef26c45f74bf590aa1eaa5f9ca890d292fc643f88ba97df01ec277845297db1c4455f4beb8b0617b42d24be98e222f6a5f3c5c90b9e093c3444be58e56281423a4be3848a1a1a5f0c4e709da20c25efc711061e0d6446f8bda97bb0e5c1db4bdb8cc61cb25ecc771102e0e72567c5790b752ae62878517147128260f485810f29238626880f091bb190459448db893a1c0246cc039115a19c2468c40f147123262f98702918f1b5c24148c592d612744ab48c383ca1db23cdc79b073d230612f869a917317b42c188b78b4e1694452c3ff0721227e013841500ad2276216874f0ae9225e3bb88749103022405480fd01be2ae4439c01f008121b624284870dd20e92433c0891695218e20183ff08d503f622180a701fa01d22e6c5cd0d9e17423fec6eb14111fee3fe87fa8fc31ff43f047d58ffa1f523ddc7fd0f751e863fe87a08f171ff43c5443d90e610f21efc87307bd00e64398038800721cc001483d90e620f23c4c8730f111f1e46487c68fa323243e847a591921e9240bc8c9102d1e7646d879c90c3236c567476991b61da242ec8db10cd203e46d880e8ff3236c3fc479f91b61e7a3c7c8db0f1d1dfe46c877e908f2364452481391b221b2405c8d91025069e40581a68277202c09d40139016004a3edc80b0fb520ce4688832903f234440f482f91ba20ba3c8c8dd0f211fce46e87f280af220402b484591022172411c88110451e6645c8798908722e445b48419172225a410c8b910411f2e47087ca89ab238426a479591c21e52365c8c50d9520d646386ca9067230c365482f91821b2a311c89f0c451f2e44e862289ab218426a47c990c6135221ec84508791f1e421843c8f83211c21e479d908210f21fac83307e91e6641a83f487bf20bc1ef41a78f96069a3cac7c7034d1e463e481a682771f0409d40578f3a015a01cc79900711dfe3c880388ee31e5401c40138efe004a001c771000526e617689b896e717a45b94b5785de2d5a5c8c60f17212bde2ec8af68ad301942b44add85062b72526c02314992da63aa8b68848f091c0e44b9384962e4a5ebc66315c92f56199875306e52f4e37483a10b912f4621b809d08f12db61d08b6c8f2f1e5c01c4bcf8a3e28de1ef8a3710dd1da63b48002979b0df41dc4bcb8a161d1a5e4c8d3136e16623fbc80b0fed1fc647087f0952b018c54a4bc7816a0aea4f4c8e113d11126053844900e920a61ef86711052236c4534bc59442232a4f5c9eb0e892f0e2858482816f1bb405b82ba978302c42424bbf8046039a5dec6d70daa18d25ddc5dd0de52ee62f386f8976f147428c8a38976b1134228448b891600e23e1c543075611d2245c79111b21f0a242c4850da2122a455c6e90742122a3cbc8ab0f2d14260818508976710dc5c386f6889b1b142268594976310dc2294baf8152037a5d6c1c305712eae35d86bd080618941f34ba98cba1cb25d3c4d909ae120a5d2c3fd07f20f3a507c65d141d2e8e198832f00812a2e13c8a8a8c5f1b9c3a187410c5e0ae40e3868697430d041a18040973f21544654745803e01a23a1c7450d9a1d0a5cec6c108a12e6e13c8040973310dc23d4b978c02168a2f7c1c70bdd2e5637686d8972718c40f94b9184fa2e3e01081e0971b10ec28684748ecb23643b28002902323244084b8b8bc61bca5c4c02303c1233e46788d111691e1e4648786970f29942284a7f8dc619ec2e44859813a058423c854714fe216206dc05d01b60092418c83107bd2e16046846893932d844e4835a97070bf455b4b818c4a1aea5bfc2fb05252df638387050c161d825bdc0d113760d825bcc6d108c92dde20a83ba95270af415d824d15252dd615b81cd05212dce20986fb15032a044674b71886e0df422a888b0b212dbe25a861116db008c1e94b6b8afe16044d34b698c1612bc3844b678d82114a5b2c0990ed929761be8a5c96c712643824b61813a) (ReplayFast.packedGroup 6 0x1b84492897b1b6236bc4b84db18dbe25aa6d7c6dd013a25fc65fc5130cc636ac44c8895108a239465f84789b5b0a0c18f82b09b5715e42eb85b89b530e541e74da781660aea6d2c6111b47008c0f14da18c22367e01081e29b371e5c3dc8a3901e21c4c16a4b018a4e1c643a0405f83b6017c0ef47358572094439a82bd00e6366c58086889b37161c15c87350d1112060e384811a310ec60e382b9057a052c2fd8707198e01ac05a8291051e2cdc0d88d9d1b3607846cf8d190762345a6cfc3c307450ec62fd81c7057a331c05480b5166e0ae4035829103620a3c6ce8d9b03c206d40d4807302960b6c19c86d9008215dc01083a31a321ff432e87551226261c15c8307057a025c47f897112f625ac4ab81610a261cc447188e9150e211443f847d0a920ec41d585949b3b0cf41824d9b838e0ae415e814b15fe02d466385fb0ffa0e8c60b87609b3333b42a14cdb8dba336a660c89511ca226442284750d821caa5f2c3990a26330435f86c517c9319e16086f7062a319a2e8c6e90bfa0e842e84d978e3e0f9a6cac2ed05a9364e22a86c50b2136463638d850df1363e274850f0a8d36360dc81d89b17104c2a14c5d8af631726c4c4e90a1e150a6c3c37d10951d963b2880d070d36164d285929b0702b40724d8181ce04fc0714d7f838e1bac15c4d75830e35d26bec6770b0e2f4a6bdc27b03b535e633b85870b9535de0e683d09aeb05dc0204d7385ce294a025c04f009615226b8c60f0d7529be5378af69adf00841e84d6d91962c526b5ca130b7935a624987069acf09540f04d6582da0d8266cc5fb19b1358e36d874b0e01358636f87029abf00f40124d5d8f0203423d8c9b70f61356e3ac87089ab30e6423e4d5790de14826aac4e51a45354e1808ab69aa302741cc8d5108f61b2436282ad0fd31fa42dd4d5190be216c3f68841055a1b1c2dd4d4f8d9211ea6a6c72f148a151a6a5c09d07322e6251ac09514693036606872c9a93033c6a3c07d0ed1351636f8d109a8728845ed4bfd8b222ff41db4d418db634fe3a489c29263198c4984d3d8da211a269dc9b108a134e61ac836119420c440b78a389a6f1b742f687069a1f198c6874d358db61d344ec4d338db61d343824d318a2a143451c4d2f9082213a696c6e10e2e1c6415c85330e8616fc30686869a5704fc15d4d2988fe0aea693c43b0a32198c1cc8be49a4b0c5c18c8a389a470ddc2354d218c22347e25487069a3b199c3308a38824701c40914d1b8826177c56b4d198bf6174268bc73504a20d124f0c0b513c134560dc85bc9a2702940684cc3998621e2688c49d1939343e5ed8a1b0b7934362ef83990775342e43f87c308a134262eb866316a52f5e2eb8bd696ab198c5aa4d078dc23272682c07708cd340e0d489fe9a030b0437a4cff83aa039267eccab08f933ee209854899f301dc2344cf780d6122267ac3fd0729332e5ed86bf0b6d1a4634888d10e1a1cb23f5c7eb0fce21144728cca945b2fbc5168546940f0ae415e8307012e281c3984cf3874e12741d24cf1838e0af2016c77f0f1a00b2677c0e500d6039a61ac4ed06f230d4676ca2d08a1337e3868cde99d7206440b87771806199c3984ce9886e11d2673cae10551339618b825b06bd18fe31c863e99c710fc2324ce18cc62f6c398870d1571337e3878a3899bb1b142db4cdb8bf61c1a66cc6110749335e387872a91a310644684cd5813a2d84364847899a71b844e14cd1939616da667c5ff0b460fdc122c6bd0d6609143454ccd98921ffc42a8a21199711e43608abe91931b744644cc98c221c0a663c6dd0bf61c0a662c6410d29330e4d88452998316dc44c8895108a239423a8cbf8d8231e253ac41300f605842778a74997b061c65dc27906e9236e36f88da997310dc2298475196f26c442b4cb58efa1faa659c5911117222c2284bf189de104c0b38bf097eb11e45fa80cc996326545b24caf82c20332656c3fd0b5532ae422889897e3152c5f8869a995317ec6024ca788ce0ff41c94ca58b06173a651c0970a1621b2650c313193f056c1ad4c9d8c221c1a64dc35d19331a6c4218804992f1b7c24989fc96c71d2c5b14c8b81f20b8257fc27d15fd1e3e2ea807b191618344c086110bf6181c4ab897f12f61e3c5b88b6312d53256388893296e30df42bc839916e2277c424884f139620842db868f076d1e3e30889570c0e25ec1be85fb12fe15e43068981191601ec2ea87590e9625144c3815f0cc61e3c48c864104be2fcc2c8478f8af21e3c4d08933061e308c38888eb11c626d43fb89b1150e0d7422a84570b22096c13186c9098e13cc31c82d5192703ac51c49a183620bec146478f85ce2682098c111022e04c4017878f0f2532461cd8c8f902e20aa646c60712f5322e03d897102c213bc30686110c0e26044ab897b082629d653a8b1e918b2ec458f88c49913109c1eb47e990821fa2643c6c30e59321621d89a6990720ac28d877099030a143b44c7f871e169c36b846898fb0c044834c7b8e5628a43494c798a261caa63bc27705fe0dd263ac301051d31ce2c886c508a131c642287ea98df1b843834c6d86062ada30dc61b13d128ee34d86950832103c51d4c6b863e0a0c5f68a0b16c131a63a68850863b0c7418d877098cf2f143974c65825204dc2a34c63850e15f44174c618af61642627c2830132))) (q (ReplayFast.packedGroup 6 0x25ec48c816d06ba104c2ef864119311cde3a586db038e33cc44884b9016a111c55e8737091922463a6874b036a06c40e381b9092636ac4ab897112fe25ec48c896b08260e642ef85790c82224255bc6db0e0e283c1484a3b83860d0415c4a0f8e961b6c046806f00d6022c25c8abd07621cdc679848c87871c841e147498e921b6c0e38dd0940f110c035846a918b317c23d4859895e358a428c377081200541e8447785720af40a58d1687930e845e98a0f09050d5618b866f0e590cee0b384ef159103060da8a9a80b723fc308805b067618446ad86e101821a343908dc51ab6184463784af180a1b8469080c11a8a0d54180836707620aec04b897112c20bd4499871112d625fc289866315d2281439543558c22356c3708c6f095e30140608d4514a62adc1d88b3686772514167cc69130d0b2e4d1891884e30c7c5f6405b857e016c6d98d2112c1016e6a2896b057e030419d861110a21b6c64e8a0702da24941e4805b123206c4138828d05220c0c03b8913076213bc4bf82cb12f616ac1118da11b7e076a165c8c50bae0d5442785150a1a210c51d405b82da1b6c64e843706921a340fb8d11035206d44bd8859051e0b9c6bb82fd12662cfc02d897f198615e4442888f136a1f6c1ae821705960b3c4f4405b820607dc0b686110e0610dc1a481c71ba61cd415e82b90b9a090c54a8281012e01c418383970086016c090835d09ca1ffc40088c508a221543ec807d070611dc2868c06967f214c42789b5136e0d746618307167e25fa6bbc91307622fbc4bf884f136e330a42cc08b00d6244c55e82ef060e21621e4c851057e24941a480c1079207dc320897b036a34461468291011601ac6ce8abc879318dc42886110db60afc4928a0702da3274060833b123206c44d0828d052224cc173830300ee244c27782710b5625ec31c88c506aa214c42685150a1a26d443d835d0a960c2c468427183621b6c64e86110792078c0ef82711b7d2fde17e828e940f214430886db0e06280e3a5897090b305b421b835d17ee2002428c0c106921a343088dcd0dc237120cbc08b121d030630880c1032e30146e688fe90671c445fc82831065065e06089451302184438186db0e1212bc6638c0504f621440f08b91079a1aec35e86250d1600fc128819690a336dc0e4842b007e09340cbc37306de0c040cb40c19b760f0c47f8611057e030463789248183184415f885912e2214425486fd12c20cec15f892502da144c1aa84ef122625f406089b506ba220e1738ab6818310dc0b685130c22214c42f888311d62ba423a854917f2025c0608397081224cc15e89df05fa0ddc6bb828c92fb0c3c6e548598eaa12bc637892290a335144b5433b90b223fc4288db90dc234446ea896b06760f0e6e4898086ab151c43b887910aa26c457480c117610cee4c0861118de12bc4b883c30b5a33cc2898611036206d43708d2104aa0ea46dd896112320d3c1aa825704ba25f40e681c3067623a4422887f15d215242a3809b07da2d3a19dc51317da1cc4499865d140610ac020833b1b79280e35b83d1072b0ffc1ca497d8a261b8415e82b91722025c0598ae90082280c19c88e517da24ca1e1c5130dc2348412a861112c210dc4be897f038e267450383c30cba17324becdd312f937563088db918de12bc3708d1110b206c40da885104aa1a346e98b371b5532fe21b8cbe9b57246412f8944997f144c65f86630372281a59bc6e10e9a2cdc4b8898712f625ac4bf81b9197f198c6d58cbf112a025c47282bb060e2be26e9c6110dc21c1c0e381e10786374639a85cc9b7736ec4a24dcf870a27926dcc8ff1ab737346ad885111fe258425486110e0e1b7c36d86d10f6a2874272896b124a25144c3875906020bd44b889131266144c0b087111b71370e18f8be89ab7214447f86111b9e373438386df1b86356c4a24dcf90a223fc257849d1b86373615f89249b87112c4a2874d1b85372e5c18932945b10dc28984ef02c228b2428c8ff0c221c2425484af093a214466486e11b87261c4b5896112e2249421b8513057e2f444a2885713622fbc6d7cd53122521463088850998715e42eb85929593330c2a349838a2621545108ae9053a2afa42cc8ff1b8636bc308825503b6368438188591592260c6e4c749130d260e4a08983057e36fc4914ac98e9a1d5c4c148598c2236bc12a8707095e344469081db1b422b2442c894495930d3c1aa82bf12d63724499829100d624940e18ac9157937264b0871112e2144c6a684ef1b8f306c1484dc39b5e18443468dc30e42371c6e2c7071b8a1c0a6e3cdc31b5e2162505c09d063e36b45058abe90b3184469087031a221d644b589710a26258421b875912e20a34148830106ce244c277806b10b22af44924da79746369a6e1cdaf1992370c4c34dc5895e1d826e1c61104aa076c6d0874d128a0afc6df89249b830c0c1454dbf83862e840208dbd81662af26d3cda7008136be36d89871b5e0afc6d9c6e1124936be308825503b636846d789451b6636ee3ab89809b730c7c6a64db38dba1b8438484af1b6536de35e86bb049e36d6312868a9b5f251436e86e10c2209540ed81b91b4236bc25786fd1b670a3418081c9007e09346d8c19706e536be36f86e10d9e18446ad8daf153624944b8896b0a26258414684370602244c27788589b5f) (q (ReplayFast.packedGroup 6 0x364e1be8d929b6f09ec1b64db38e5e08f43954db1807222b26d5c27b06e9368632585a481f703ec1704827888e209a6cec08f17ed122e327864b07cd05c624581709b2f18346cb4cf7887e33dc39b4d978dbe1c02613c1b9184d194e329864d07cd35f62598cdc9aef329c3804ccf803e037a59bc6dd166d196e3278cce890317ec24043b18dd60ec232ac65507c6196a1e4c6e9079133362898ccc8e6b1bac39a44d58e2a13524d1c5d71345282e3888a0a9a4f1c3c6934b718bbe2dc244fc165113d030630480c096ab175c5aa4a09850e282252ec5db14b928ee3738a3a966b160c59a4d198dba3462615c70f18552e5e3278b96982f1b7460b4867888e219a557c03b155d278637689e09aeb17d46be40fd811203f26b4c71d1b2d1b363668c8a8c6b1b34367824904a218d2644c4b11911315e21c8775103220c41cd8c5693f727ec5f7483596c21fb441a4d6380d603926adc579086e0e641be85bb1a5f34bc22a4d3b80462a0a696c399086e15e42ed837d0b2a2214446885510461df423d83b908aa025c00a807701c534ae36788b69a5334ec40e4d178c1a1c22688c38f08d115a601180e707aa15a40714caf813a32ba679c9bb0199337630687550e11329e36d8986994b32d45b04c9b8af2176c2c94c998bbe0e64648c8551396337423d4bff838e1bac5ff4c5f84f2367a625c37d08a9307e289850f1921301e32082590d292ffe2f88ca497cb22544728be893bb15dc36289dd0b4d2cde2c185c917ce0f8c31289ae959f00f40128a8e93532e8c05b80408673070c19c82b892fb0dbc1b882691ae922962ef866317c911863038a49148e06d44eb86cf0b4e169423088a48f9701ec592408b935223fc045874888ef1b7c6b442db8bb62b3a062c1eb0f95022e04588ff166e1d544d4860d0192016c63784b90dc20e8c3068755130e25c44b58957128a144c0b6808d143a110c14881a9036a06c44bd82db05fa25f4499847717da1c444bf88e91a9a0e642ed8579108a139469180c49403110c2354477838e11dc2e642db8dc218341d88305088628045ff846b07260f8c1ff83f705b52ffe5ff850694030f9438f8a0097ff0f8c43183f905b7162436c82db0572070c0e5868b0d6d022e370860d1ad2258437088ff166e1d544d480c900b6261c4b8894502da111c05a82bd0576071c18383a513c2142c575807500ee022c48984ef1a9a1b0419d4a3f9896123202fc05f147d2f5622386d889031b842408706973710540b7854a96bf176c2bc8b5e96b710541de4b3f853e16ea59bc9a919a61d2447f40c588fa03145ff4b318af2176c1be8d4b0fd2165257ec37d0b292b262898abf0d8211d251fc02503bd26ae15e814b057126a630680c900b61d5c13d8709198e334c4d48a3f0d6a1aec1fd842f007a26aa51fcac90d7a28fc34583e3135610ba564c6250d1628fe01e802515bd26a613d8a3f03c2009401e89a9085a1a2c31286bc947f09ec6db856706e609340e440c99a8203244c04791850615e40dd81e9035616ec3c88892904b11ec317c8450d950f0e32f81eb0c45032636d83c3148e25ec06483c30db61c0c2ea8cc70e0a1a3447f805b12ae25fc4a287491476209455e82b90c5e073c23f8291147e25aa412c5d50db60c1c19e8933183e20944b58499092625c44b0878f12262b2414683031232097c32081d29593073c59848258baa28fc14881cf03620af448c8097104928fe03b8b71011a2582412c39904be19040e98971094a258452e8b990fd3211444641d382da104c64d40c98db60f0c38287030baa331c34688ff148e016c0e980c9060e0cdc196893312ae25fc4928a3f0af20a0c02182791592244c3c78961148212944b589710732027450e8825002a1fa405c81b915fa07623f4c7e9056120960b08413013a0e64686881b104a1f8c42a89cb0f020ac423e8995019606ec28a80790ed92bf636d828914aa04041f28719140316245004ac9860232f24d1c07b16e103261e1868d03a623fc02d80c9078609a41b786db0e0a1c0c47f83011592244c25285318f1e2582064c6db0d1a331c38185d50e422bf4385832b0e2e1c644ab897f124a24cc34383e70af20a0c3a183e90a16268c48c86410a6225ac1cc809d112211f432f866510be215c42d88550fee2a1c410884110ee29742dd896105362d6c4b885330826049c0a183bb06e2006406482e71472151426582d48a631b6c38285310e052bf636d8cc70e0a1c0c2ea87410e7e142c32e895712fe24942bc889112d614c6249853112c201043c78279122635d41b948918732027467e85b683a70ccc36d8a3b0c5e1c0c57e88911aea074c1b94afd8db61c1451d83330c5e155c2968b9b17a922461998891159300f401f82691b61224619986db0e0618bc44881d384f2074c020814d056d2246199862f0db61c1438183731a5622446948d2c91231b6c19983731a5618bc663870515fa1a1c1f2853308fe2af21e1c3c311fd1cde653846887871cdc02d8ac907862244148808d12c21e3c6e348918bf6181c3a5874d0db6073c0d882bd05720c1c035828f05ce2242564c74d0e912ade04a82908e6f1d3402d83c30e6e1d22507c08b05211d2649282bf12891cde36d87070e961d3455b81b503621cdc15e82b9060e283c05a828f07460b9c3a488919b5625144ab897112fe) (ReplayFast.packedGroup 6 0x258c4a6895b01520af40dc89ef035206d44b685790bb60df45508b5e868b10dc1be8d2f16a90cee04184b50dc2342c19d8345127e24d449d88a51b76270a1a2c087095a12d414881b5068a258425a8cec868b39744b0433b894225aa041c08312e105c61ad835900a2095c0b842c78ed21f3c0df42b3944238aa041c0a90106250c685893f067624e42898345010e12ac49b84370046144c14b80bb01be054c159890909de151c43b887b0b62215450b8ae90dee04d416380a10ee61fba159c02301be399c6ce8175156a0acc1838930868b24e44a18935096e17841cc877b01261bcc14888cb036a21544e5893d08ea0b6c36081b91c521cba19dcd0b127e1bb424a849f057624dc1d28935060e2bac2f089090de613bc46588cd144226c451f845308a201dc1be89d71279020e054808281fb21fc46a4083930a342c041897f1cb603f4289896a81fb008c255875f0de617542ec8915056603f41a2833b13e2257219dc33b148a288a1a2c9f1121d0cee21b890717f20cec3d0892e81fb03f44968e6510ed0ace0478e6701be05d47238ab505660d1248acd9d12d6258421b890b922625ec19d87a1836a2cca3afc8cb14422ed46ce896107db235443f8a23122503f64ac8a231215020e72d8d0b017612dc2258093051e0a4417381a9036206d44a8897512fe03f42878513129624544b2890b088629540b380e90de6235c46687bf150e2a6464d837706f60e0431e846b106213943d08083022103f66858e5b096e024c14881b512a21bcc72d84b701260a440da88cb10aa272c51080fd1cd60c1c18782b7125a24ac497824583722d7a07ece5b1196235443f88cd150e288425b8093052206d4685895112ea06a43af8a31060e0c6418b82b70576073c368888101fa054c0cc806507da151c02184e508d60ddc1c98cdf15320f8c4318c15048a25da518ca2110aa255c734896a92eb367472c86f292a328c44a885e712e928c62f085d91461396e68586ed092a127c15d83a515d6396c736c50b13c1396e183896112fe255c48985e109de396c3794aeb811e2baa715c855139611d436086c50e5e38ac2dd477b8bc21dea735c72f0e2224ac4968e6987322b22733c01f0302037a732ca211849398e5748e61973e1bda55acab5056d0d161a2824303c124c62ea860f0de6232c510872f0e621c4449845b190ee21ec42a8a21142e11d439885b10de528fe21a86c1147d397e39683550cd22ae2612c7111849222e2bc837d111616523bdc77b11c939766ce893317f223a44bf8957108a0e647294e5b91aa21fc5cd88cb1442151c2a1872f0e62056c205866f19bd37ee4b58dfb12c139664658a211769395e46586f29cab05540b18770993f0c6464f4e538a2633a2728c8d510fe232c51088550a262afc5648bb30a861c34387839d07d6323a483c90b17f2241a5dac96b17f224ca58fc37d150e26c45da8b1e9c9f056c2a34e4d811e392e173828e99db144c21b891312ae25ec0b384ef06fa33b42a34e498a262fb45028ae881b3071c37582bd135603644ce4d0b838e1bac4e24c41886e238c47489b1108a342a59bc5ed166d237e62088df17f1391e0c08a9295d7111c05a807515d6278206ac1d901aa1222722c01501bd390e1dc8ae70035390601881249c7f071c15b4e3d8e3214bc3a34e3b8e36322a71cc18d02f6010271bc0ab01c5002e00581309c6b0e342d34cff8622096c1ac46758cea000e00188ac933b2bfc4ce406780ce1ad2578c041174202da4a3c0ad0081202e29987468ab30e74405880c890b12cc57880b11a8a31bc38283a5090a156467f894695e3071c4a34395872a1ada2e5c5d315e2172a463c4970bfa0e8446385ce9c67160c36c49539c6225dc2f389529c6317a42f1894e9c5f01dc0674e2d8e9e260253fc5f514fd36fe33f804092e736fc3ac874d12e538ae0dc8e29860e0ada713ca03130d389612f8d649c471c5c1f34e2190ea148a70fc54b098a148a70ec06100ce078270dc60b0e1138664c28971093225aa6cbc7551b2d0fb62a383ed0a9114164b084fd9226141427e83e69c2f17ec36e8a2e8fd7144c3f54a8994ba2a243494e1584be0ba4709c2c106120d62708c16d16b1383e0b7826306c1310e20c8c429c1b0b0c5b04e0b8372025c15b4e098eea2062703c2f51439381617a89889c07110c39b41b383660a323e6cb55139a29720d7c0030f9a06ba680c5e31a01380601281d89bff2cbc2c94dfd873211d26fdc51315d12f3e386870f07de2f3a6fcc6c1182937de2be87949beb025c23e4df38126275a6f8c0a901c537be05584849bdb2a8c1ac4b198dda2c625bfc1b116fd37ae0b78776878f11ac23385a1078e0e4a6f4c1b10515379e03b81a9051536f61418dbc98eb023c63a4de586fa2f2437c4de3950e29726f0c7571809377e2d681c894df17645374ddd858a2d226edc2c506b137660b68dd7937e1bda6bdc603036a35ea6eac86104ae32f612e87929677176459d4b1d8dbe2c72530c5e5082629824bec2f9197a0ca44be4dd388ee347c1d14dd1895e12641d14bf397e6330a6e4c09716252f0e4e58a211a1230541cb8bc2928f1b845874941914a25fa49dc93b128224d44a388a5127d371625084b5074536fe4a3874b127536f618f82a897e7198c5f94db9983e16da1fdc6bb07f61ad26d5c7571b55)))) (q (q (ReplayFast.packedGroup 6 0x294568897b07be07ea052c16d096e26c46eb82e7014a2cac2a5859711b201dc14a897a84cf099c47f4a639a9a143c46588d711aa28844da887f14c5099e0b689851232099c37b8dd7036213bc27684e71196235c46a82e715d628844da878110fe1cbc1af86470a2e30f402689ad01a52bae4c2826709da304a531cb2b187d298604e8cf306bd14f636186c117c20aa4619853d0e6113d627a8b668f2b13bc03d830f02da1e54443483f89de01ec0b68c670f2b2954403887f02da20fc3ca4a559006201c3d7887f182a034a41fc5171656353443c89b116cd1e562a584b70ffe20044018a2113621ebc2cbc0d308ae2d9c61b8596800b0014016461785de0d8453181108b2f0ecc665883e87b71e044d8887f01a6185c22b426782da0b1437b88d510fe12dc4658a2111ae26d42a58267081e191a0fdc3db0e1a15ec39785930a2e179c0fd43db89da2ae4575426782da0b1437b88d510fe12dc4658a21119a26c446b8781136a099c595854b14c201ec53d8c3701a60ecc41f4267858a1bdc46a887f02da152c59588cd1362235c4da84b7119628846eb8c3f0d82295460941dd981607720fdc597089e0e144f280d2814b29840b6835f1892151c289854b165612dc37b88cb11ae23343c089b1107e0f6c1f58c3708a201f436486c10d8a1cb411b82670ee210444f281fb0f4a1dac06887950376029261ecc13187a1f72609c7110e1a1c3c17987fb106120fe20e8839106e21843bf870d0cd9191e1af82631825185e004883e87bf375c25b8a6f0c8e082c2a487310c2e0f7a6b3c2390b7120fe22b854b01a6013c61b83b3083a00743c5c78b107d34e63db879299971cb4665872e99db10e40784ce789da103c2a54c1399ca0d7c6f885171825332e28b8d1c987f099c3964be18d821c3461f4a2f994228ba59fc303131129160478dc0945f375469c4081930e02044b849658cc6272c5108cca915f06e46b347c18732176c2bc882f104a224c59f4621948a3952040c081128915a62f38aec8a7b08ec66f40838eea1f02040c0810106024c31088af095a385c1d3853d0da2046e147890b0236119a29ec9d90a7a28ba08dc619004618442b4811b01cd22be492898512d6144c45781671226367469746218126125421f846908ce18841fe828f0236141c26b8ca292170a440da87368d5b0b046eb462181262594073408192c2251404086210c321ab43b048338dbe3272356c611004612d430c8c9d153e0f5454186ad036a2a72310c08113120b9c6fc8ce712d610dc2898957062a242c4998bb50e220a0c724883311d6310404f87f709de139c57182d50c421eee07887bb17c1242e21b85131b3a33b42c5890a9bf3020c4924ce789421b7c38287070a7b18343b040819312020c4a280bb05ce261449282c1062a375c0b3891305fa24cc69782830a7a020261ac24d05bd2a160d88a8496a7097c3208c0c91831794320841311812c7e2ec8b5291b3179c58f40a3851238da040c3150dee232c51087e311aa21fc46689b111ae26d40518b2b14c20204633831514c22cac154808102ce363c1af88d90a95028e37b88cb14421f8c18a85130146339a040c2a901020aaa595c5171c9d099e1af854b046e099a46cc23304cd028e18a86f7119628843f188550a2622bc05189931ca61cc40b78399047630d446c4aeb89da1cc45f08829173a2caa530c16f06be01542a549c3919a1e7e2f386f28d971df436540a38dee232c51088550fc60c5428989c31ca61cc457085b50551020604084530d821f7c39687a704761e5a040c0a30f461e9c3cf8797010208ec0078aea91bb190412f8a6111b937d636f844701561c1c66c84889947021c22380ab01c6008c4364c6782ce0bbc1ad48d199461cba457c51305820c5437b8c671196235436186c10e1a1c3c3f18855144221fc154899308ea1cc42a4823b0b6a10464688671105222bc208877687bf0fbc1ef494d8cc62532694c5e506fa34a41db4df19a3a337c3964db98e621cbc3878d1c986b1cc439786670d8230d466f4b2b98260d7a3efc437014517e62fc8b2a8d2308cc11b8c870551099e02a80390d221f7c13346478af2176428786f7119a2a1c46b89b5119628844e58a9906fa0e0c6dc872d17b6397c33486471bd705bc12e835e9b731c343918db89a5f32546334cfd8f46028a60ac04f0a95191e5378a9907060f7e1ef8646973b056c6f54aeb973a1cb2550ce09073929561f58450948b1e940514a3f835216522d8c0510b6128c632e81b90b99270e37b88cb10aa28847298abf073a1c343878e51102a13b443048d998ce1cc438688d892ef03e464586d500e925d61be8a9892df097c552496d92762596011895b8126046614881b51c05020e4ad801f010625943688087015201d4070828f027a04640cc496592b6007c041808701522a4c07049639042234a4adc0831275254603b8b20929b272c51085b90d7e305249fc5db12a924ee0438df0926b37e423c492b8bc20e644954931804624b61c7860907a51fbe30787ee92571bcc15988ca922b1b8455e89078572025c0dc8906856721546fa82b2920f2d7c1cc8cfc8fdf10ac1ea47a1810e1d7a3b9c2fb12311d7e37680b101c6038402e8a928b6301542a444b78a1e30ea041c083130d0cee45386728107342c04184a10dc212d4256833b12de) (q (ReplayFast.packedGroup 6 0x188470c4a5b93422e0c5a68611095e3514637891912d6244c492825f02be01ec310c31514c112160528b7d1266260424280a514b623fa242c0a5089625ec5d480c3014a255c3888c2311c623fc47388430cc6175c5778579150e23ac3f689b5061e0df450d8595035224644c4896b148a0b9c36f848512262f7c1ad892504b605543108adc96fb112c5be8ba9895e090447f4b7d93422df466d898112fe2d364ab897b0cc624642ef8b4c96fb12cc47f4b538fda2d8250dcbdb14362d5241ac6f10a7238646cb896a8cb70f8c32d47e7906a1f9c2bb88e517521722487c15718a9240e169819d0381165e36e8d370366374459b40fb9ad203ec1f341b3895e29a20cbc1970366240c17e8c58832f243c17e8197051d004e01481ad002e004c5fd40c38502030c2cb45bd8c1e2bfc2de81c303b5185e05980f500e916f63078aff1b3e0102146c2fd1915030e14080bb00b6255c14080bb0116260414080bb014a016c30b81b50c0e0d243a4829100be06e414682e700ee1b84512872101161ff4162853912fe38642ef8663086e0e645a9830712ca1ffc42489dd0b6e16f46878cc101861c341ae8c3304c6096c5db4b538dc22af4323c2b9012e06e42de46178e42029414083490e9202ec04587fd1302191c14881a9036225fc4bd89190bbe097c30b464785021c8405283490e9202ec04587fd0c8e126463785d512fe25ec3c7866312262e0c636893312321c441878b528c8f01dc4b5897f16e225ea140c0a10c8e029414088ff0966336a140c0a10502191a54ec4370f81191e4c2829f85822492140c8ff014212dc052844b0692088c14f42418c2232740118a9f1505088e6be84b3036a181c51286471b4a2a7454f8023149a090452983d5044610a4140429f853e02942598b7d0dbe12cc22583a712ae184469d4b7d993a255a14fcb7d12d625fc14f80a51afa260214fc39907520294259844b0bbe198c4b288b10c8e0a7c388893312f6177c6968aef03521dcc146429f8bbe0e645ed829f11ce24844208b5496fb02942598df4969b2bbc3208de31165191e0da86070c8d0a7e5ed8d0f11d20a7c4228b989637007c0734aef84be3312050c8ff01422b42575cb4d11ad2b46685897e94c701dc3b9828a94b712cc3d3ccdb12fd028647f80a10f4d24ee5ed8bc517751e9e05287a39276255a391c4f3070611421aac2ef02c61e9a1a2c5ad074e25ec4ab85d90962008c37989ed1196350c4c040a191fe12dc05283450f42178437988cb13960a5c4b5892b0732028435f87230b6d028628e8519073210dc2f086f31196215423d8a2111aa208c39683550cd20e642f087a301411e9e12e835c868b0d144c247a189361e823d1c7a30f4e21843cb837915cd27b63078a5a927712c4486c02312750d1647f80a50dc212cc58d8755090a3274512898112f625ac4ab8d2d03522ccc1a2483f886e37f23fec5fb19b637443fe45f38eaa17cc60243ef8732198c2ef8d270d321a542db83ef082e15fc51c45bd8cc6177c2de47bb8bb6356a3cac92b0bc20e643948d6b0de5191e6958a24896f0c5449280a50c8e23fc4c48307051202a415b81cd038612da323c9ef11fd16f61cc8b99195616f230bc64117e512de4f680de893b134c07940a5814a25c21f6c1690f250bee3f18a211b7a309c396429590fe29b2103c16d00f613bc30b40a5814a1c841a48081040e0a5417d88d902da06a44c286f71bae235c17389b506be08144d6816d11aa21fc25b88d7136a0d7c3c088cb1442034c57783ed09de13b460986470e5e145c61e43ed919a26c45b38a62852b02940d4829512660fb41a48721010223fc3ca8dc687db02940d483490e42020417d828d06921d24390808b13021d8402d8c0508c2331c4ab85d50f1e25ec4bf84131226198c1818c1915110bee1a4872107d90a5610380a503520d243908081051a23fc17d82fd1232244c3c7883f0e92022c3b08c04840f029439083490102081c18a830f060e23642258294840f0c5418783070e4224cc0d4834905220a3403b82e705f60bf447f8925123224344898abd0dc21e3c27780970e061d840458b270f5a1ebc3de8803022e081c1b04481862a2492052c7210692112c04080a515a223fc0b68aeb12661c443ca830f122631b448c82e918921ffc40188070fe228843d7887f176a2fe460784b7093a255c5be84ed09020a0c16982d503d61eea240c72d0cba1cbc0b68925090225fc3348e5f0ede00643d38d1296fb0c3c3888c490ffe2884396865d02da201c43f84b70e5e303c3f887e30f2a152c5cd840b1cbe25fc2408925050636f411d8d9a95d71c841a4844b0102029456888ff134224645c18913107e1c841a4844b014a020456888ff060e0c5449286e10576025c5c1891300f62c9c3d58855016a37ea568c8ff06921d24370805b0116255c4c087610e06291c3c7897b12262374566cc6d123106ce17d81b2893b1b7c24e8b7c940b281457046cd888e02d424340a58d9a029246cc59711fd1b361f68597858a26121f6c08111fd0f7e30786b2814b02040528307062a0c3c14ac985124a24cc37b88cb10aa099c4b58dfb0a26025c1f682bb05fa1b32133c6ed178d07ee5668912814b099c47f816d107e244c4c286f71bae232c46b88cd11aa0b9c51089b50f022a1c43f8deb06be12dc12f82570416) (ReplayFast.packedGroup 6 0x2ed418788eb136a287c62442b3823602ec1a485f30116144c08187a1076224cc4bf89a10732176c48a891905660c1c3ff8c668be71c844c085f3128126664cc894c947f353c5b04a31929e124c36f8cd90e0d28ae18a809d1999285617e8b50935b02d45154999894a25460468118929f124c36f8cf6929b017c4b048df813a1f8c4418a31055d166e2c28da088cb11942cd86d88237261447f87210692237c04084ad0126110c4eb811b08ce24d44ec856501cd046e25680930da22a7c08d493580461cda46fc8df12c1245e2f085d9129d240e04380e091bf017c4c248c78dd633c2455c4971155222e3c3801c91071f8c5108c8716c117ce2f98761198d02de34680b6825304a409686c305551ff61418711120636f2097ca210fc604cc0978ae105551fe621b8c56802701e400947ef8bb6222a3efc5e71bc90f0e31d83c28f3717f43cd40138702004a3d2c5d717e505ae0b58a548483177c5444045896a0902002c04500091e8e3758e3287871c4c1e145f38be61ff23d0c30f11bd1e6e24f8b6c8d9b12846fa453d80421fba28cc18d199d13d637686cc890b1b9471e44018dce2aea19cc2ff1bd10bce54f8dd2818f10041c940b780be261406183ef0dee23344d888d70f0226d44658a2110aa1f8c4c080b709ea0ce4492853d090a01f4063809d1c1a26443618c810a3a1cb43338792818f030c02f89850dee232c3f188d7136a02dc5108781119a26c429e848500fa1e6c27a80a50a72031c04c80bd06be339412f879316ca1e5c3fc8c8110e20bcc15482c90e22068469789e90872147a063c0c300be261437b88d7136a13d428c897f12d61ba44658a210f0223344d8853d090a01f43f182af055606e41428c81018e1f3c12d81c08f370d6c67f83ed017a174664082aa8a7b030c27a80a50a72057c03d864719ca027404c879710e230c43978db909e62d9a242c0c30dee235c4da84f50f02029429c848502ae245a242c6f7119a26c44658a210fc614f424245198dee23344d888cb13961f8c33185dd1276266436186c1037a06ec1558b65013201f46198cde867326041f780b700be261406186f711ae1e044da833912fe071c37582bd012e191c489851911060d62063c05f130a030c37b88d7136a0d7c0ab897f09ea234c42188d5104623344d888cb144202944b5879b0e5e1cc46dc8ceb0d821974619839f0ba2285406389571c6210341dd479b92d625fc29c850b118e255c2f4879b0e5a1a545e786988f3717a44bf865d0cce28543cd886512f6031c5e6451984aa097c48c81b10606076414580151c5d0ce64c083ef016e017c4c280c30dee23344d888d7136a232c51080a50a72198c2ee893b18461cc44b2870f12660e5c28c82e71cda25ac19c8c1c8c8f057c03d80cc8a330d641ad825f02be24643b98be1036226b205bc05f130a030c37b88d3108623344d888cb1442272c42a80a50a720c1c1878315062e0c6449989251afe25fc33185dd016e191c39585190672268448c8aef0b0325ec239c1b51b8d0ce621b86f7119a26c446b87811196272c0af807b13be2c4c0698c3308e600245b585b6816f35fc4bf8663139625ac37680b706720ae402081b9008616e44a687970f2616044388d47186117be4bd85ef12ad0fbe4c088ff07de0b9c60e82ef0b2f0bac2cb893287df1e8449288ff07de017c4c280c3014a14e437b88cb11ae23343f18a21136a0d641ad8cff04be098c48c81b1148a244c0aa8e550f2e1e943e888710f46198c2ee893b0e622594361870f055611cc28f47a391fe165c499871115ba36f414187df0382068441747a191fe0fbc02f8985018602943d0896b086e1bdc46588d7119a28844da89b106b20d6c12f826304b624640d88a45122605543d1872d0e22337c4998a6318651e8e3318ad087df23fc02f898501860294183830f062a0c5c18c8933124a1bdc46588d31396210c1f746478cc60c1c35f87270b72382c49a43ef9afe25fc58c896b0b2e097c1f787a28b2f1dcc4c444f582d2098c1af42238e1a1c3c11144858e5a1cbc333886484471b0427a41978dda2c3a02fc0a5090a065c02f8485014a112c390859712fd06ce5b08c711a95017e24280a500be065e3aa8b6908c1017e2428607014a28fc052848500be065c111896b0c8e260424281b50c0e030c052892512ae06cc36782910b4e01dc1bb895117b61b0c65289de92a3238c4d889de8c8f12040cbc62112ad017e2428607014a28fc4a880bb07521214061819712d6017c0dc86471301017e30381b500bd191e2ef8d511249065e4c0848512a225ac32383990bbe35cc4b287ff090a030c1ad835902be095412f86070b1606d40cb81db126606e43888d0e8c8f191c4c04a3f8dbe12643834951890a0294111c44b0692088c47f46478dc20c1c32382ba906b189c2c447e7947e0a42242c97b014a12146be88ff106a18343aa8cc7180a2da44bf892512ae352c5988857035226c44a882908c4312bc68343ed82ae0fb20d7c37d16520ef42c880170afa06ba242c981090a030c052862112f624cc18787110de2030c05285390e4229844bf86dd0bf61ff466d89251ba2386414184370fce2d82530c9330cc6308c2eb88eb11ce26d44218c0915de246452dc1b11b8d188652d89a10de214e43908b83123225fc489825f0ffa336c0af807b124a))) (q (ReplayFast.packedGroup 6 0x25c039870b0e321c5c42c83e706160fa46a08981021e05b4002891300f6191c27787ad0f5e1ef44d88803022e115c7128e0f001500160b6830d06160c1c55e8097086e040c63689191c4a097c4008803136a2dec3ec87af000a2c9c03b807d052206a410a81eb059a07a44d384e70a1a1f22087c307014a043a039c985060e2af40388097014a35044c0810f02da0684499830b02d6261418380a5021e14e403941a1860e2e0c56589131232191c4dd8e24821f329c15c8abd0a3e25c207dc0a5194e2494188809d1a82260407d8e2702da043c0b5c91300f6191c27787ad0f5e1ef44d8880310f6045c22b8e251c1e263c005410f8612372a07dc3091266216404e83070e82142c5e8885f01e71e0432381dc816f244c2818970805f00bc184830712d6099c492402f92660e540e4802f10b224944b88311062605b405b877305fa389412f8913100e01ec277820710fe05ac2a384d11a7203ca05bc971060e0b840748b831342244c48c825f040d00be42c830712d61b9405b8529005e1d1c4c280f70ee60bf412f8b49122503de34682df0c62092c0d0402f90b20c1c05b8985124a00bc3b982fd04be244c0af8ac4805f0c1c42c86e50a521d1c16f82e10c62092c017807700f6244c07b822301f500be18388590a520b84038868d0dca1d1c16f863104961a1c4558925016e26144ab8307005e057c71d8912805f17a437b88cd1362235c3df878106260c445628b5901a6098c48c80170f2e06c43dc82931836043c01741c983920e564b5830704cd07264c0896b03921b9469f41c9926625ac0e4807b060e07761ca891283930c1c456892506260c444b881c9130a077437b84ed070629ca0eec16d014a2b1437b88d7119a23543c089b1150e21fc0698c11009a1e5c3bf8a390fba21c441b863d0a46152420e83b51b2507264b8816d089623844bd81b50c06166c183898507ce2b1424286f704aa19fc33d88d703921e040ee48e18dca25ec1f080bb036a180c2458b350b4a16ac36b838d12ae13041d2898512fe17846e48488915b21647168ac312d5216638d893290171d2c6544795964232dc41f478d8c22216209ac1350272398a316c4230a0618b20f6cd4701e207b454b462d8e8615c433f899e8a3f1d2c28f8c048b2f1d3c3a0873f0a5a36fa28fc06b0a3d01ce55e8ca71afe01cc0598a0f0db206d42c483e50c5a202a28fc1cf0521127625e83ef95fe0fba1cac2fd1c750b267308ce88447267c02085031c8106866bf868682af01c4172413183420ab205bc74b158502961a2805f058a1bdc46b89b502620d6c0ab815f06b2014405b88cb144223344d887f1014a14e449987110e5a1cbc11b8223121e0fb403e876b0f6e0a1c47082d48263248c05bc2c9016e244c60d8bf6816f0d1402f82c50dee233454389b111ae1efc3c089b5016e057c03d864706b60d840698097060e0c5418c8317009a2494601879710221ee408787dd1afe2b5415b897f12d606e44ef879500120e541c4410f89e630cc24e8110805f1dfc3c687970f7204c401784eb01e6043a25bc28703d22b8a1cac04d1282373a111c22310ca1cba1a2c34507290fbe0108068872b306c725434585d60bbc140c93303fb268448c4171958e24620aac8ff13e202860508960821707e40fe8c9a814325ec05084b711fe0a0448883ef021605540b1ce4d1225055602f82810a721bdc46b89b505020d6c48988cb0fc628840948171167e2462085c05f02aa17542ec85e702c6165c1a2805f06b625fc4ab84b1004627b464483a106ee25ac5d986f70216299a0b1c163068b2a8c02f416385de0d6412a897f12ae12c4213802313da078464485c50729055602f80b70dea232c46b87e3144226d41a2891902aa0b9c542415586b20d6c0b181550d221f721a2c05f0dea23344658a21150e235c4da80b705de0d541ac835b04ae05543cb80390f2621c4456851f068a1cb228fc6bf19be0e0c3228590868b288429c872f0a160d1433883dd0af62bb428f8385086e32044f443459282255c1a284b119450286050892492832974104897492470c3c49949118e420d2404080a511ed12de25b896091073344465483385520aac0de81bb16c9046e2eb811a80bf017c4c247eb813a1faa02fc94d00be28723f5c5130fd50e2e1c583e689031b5c3da411b8cc62bba02fc48105ce017c08d80bb0c22016c4b8894d095231bc4928a2b106625aa240c94d0236017c5b48941090224cc18788831332244460487ff0fc618846a28923122a259a4ccc883090224cc08d805f128212bc48c8303122630243ff8a21184626644bf48838902017c257834903ee0c1451a86d11939120617e891305ce046c0af877300be2da44c0811b00be250412f83610ffe18846a28c17090224944b5897f0cc6220a4ccc6dd1939250602f811b0176016a3f5c7eb16c2281466a47018dba17ec380491585062d8202fc05f1309242e0d889fe91a30bf44f1408b8efe20dc20f405f8116017c5138960913715fc2db47a1813a1f8c42a8a3e81172534518808a8be728843f1871111a22b72159c08d1215022e4ab897b129a046c1a4896b011624943a48481013a0acc4b88a1f19990ace2528cdd19b626044bf83991a12286c44d86c316a5022e4b5895712f6253408d80bb069226644b885f301160acc4898b831266) (q (ReplayFast.packedGroup 6 0x24c211acd1d046a1a5213ac37506e209d4194478d86e20dd413f83288ee710ac01e860f0d7636d407d474b8bfe378239cc43713351c6e37b89bd1c2916863888a3c879716841e587368393072423b466d8dbe2c321c4c4ef058601ec37b88cb11ae233446a8a210f0226c443f80d3019a29ec6088b670a8e1c041d9804f013200241f58389101a204c3bf87670a460c8c336470189de2d7211fc2c30ded087e10f823f03e51a9e1ba837106622a2a242c84d09091a9600f8647810e2eba31ccca70e9a1d02318c015077918b600783888c43008c2fe81de8c17160c58b45f9888e02ac24445f386ea0dbc0c683288bdf1c4416a8ae301d6230a2cbc60b156116060c683748a4312b44ad451f8dea26942c84503863e17ca265c711114512ee2858d58893b10dc4fd83b4890b21ec508447385fa24220d7c6df035d115636e85f8883b204441d43ed88561aea1f0c71d0db10f6e32f889a86c3059c1778360876b01ec65743ad89421b7c512439587c20f9432c43458c821e92186c437154211d2185c47908ea027c5ec42358e561cc411a8cde859b1b9c15c4295895a348439b428d95521bda131ca99125d092e0da860303c502060c78e390101085e1cc85e10b75081e20684171be100c60188b5e83bb36c433941c999b2325a0d9c49303921c046bb83a50c0e253a0d7cd210926069621f82b2834306ac3b54171800a25820b5cc91110905a61418e0c826b1bdc27788d7119a0f6c46a40c984ae081a05ecc630711029637c89d31c19001600280a502e204d449940a5800a2e0c0b54005814a00144c3403194261be2002c0bb017a032401881a5017a040c1d881af017a06940d0816900620e9c277800502be01ec22580bb0f1e0d6c63788011006201c25c89b10f5e21fc22b80d310a2152a0d7c16912e10696002803100f605a40d0897102be24944b58caf13760d6a0d0c1a1017a35140b4803102be00141ad895712e2201c4c084ef052906866a080bc82d302f43a58031014a329c3c7870281f710ac57d40bd817a03ea087caff0d7103ee018815f130a00146eb4031806202f605d81a08063244c07d803118da24640528ca7021e24cc6a0898104be05a44b8816d1c4a200440287d913622a1c42181a5075235144b58473086e25ec60d8641052206a4661821712fe07a405e88c7038e35fc3c2809716222e845bd807d008600720d2c957118216020b4c91301f600c463689191a82260412f800510161884239897f12ae25ec3208a5d13b60d6207dc031122603ec4b8816d124a0014052844b17063504499898105060d6c3ff88011006201440387e3150e1ebc40f884310fe2d84673896b1a8a255c2098a6d09ce05a42d681a512f617941be88c1035e0edc31c8c8f073d06964898b8312660a0c5b0896b1a8a06d445c416999f624941418b6112fe313c1548523037606f443781dd1a8e034a07dc005124a1d2c5c18b630f1a331c499896b12ae03ec4bf410f8e360cf414640fb850606ca018cc1d12260c0c48c8985000a00c4166898081e3075c03440bd9a8e30a2018c68d183a03c437380bb000a244c4c282fd12660c0c48c80fb18360a44239897b086e029437b88cb11ae23343f889b513620d6c1ac8c2f02d205b412b8971021e00c473182c91742025c05e8397085a0af422a8b21039e07341bb81a481f725ac07d898104be0d644018a1717761bec4bf85e90bc617ba07dca3b12d62bc437380fb1bb225c207dc99f0a521d3c4ea824b01f613ec71142338c9e180435940f19226261417e892501e224ca07dc26309f62752018c0fb006103c614180050dee232c46b88cd0fc61fc44da89b105560aa4627835b06b202f4119816907da1ddc3db8c5305aa03c467684cb08a50b3612f8dec84c71cf433c83e70497140c62342238bce1be44d28d92800b02940028986840f01344f241ed8bba16e20eeccfb003203da0e4c61111b506961e88956800b02ec00281a1819223620b5c91305de07f209ac2eb14b503de44b852281e706b42c9407383ee2e4a017c309124900161a28004801702747314005805e10dc183800500161b9c03986f71196235c46681350fe21e0462286471cc6244c07b816d01e503de0b5850b12261b9c18381a110b203dc3a341a1814a0c2c087416b82d2098c552410f93621e4c3bb88651a8e21d414385210e2a134441781a505b103de49982fd01ed03ce552825f159901ce4c0800b0dce03cc36987190e2e0f9c087891300f601cc32387ab0f5a1ecc42a89b111aa2e644ef86f9072e0eb44ab8b9712f629fc2ec897e821f03cc38b871907ce0fa442c830d06161c2c00586e7060e040c07d897102da1bdc55288cb11ae01cc3f887811cc60334068850d009a28e43c987b703d903ee38b871907ce26043738e2d0c5a142c39c852d0576025c574885511961be42ea8aff07f503ce0058437060e03cc489815f00f603ec4b886f714ca2fba07dc6e71c5a1d042858c4517e903ce4c0800b0dce1bc42378307089602ec0188971097605b437b88cb11ae21543c080731cc62e64068850b072e00543a087470d4a1a9c33d83d512fe0e644ab4073860e3112018c9810dce1bc4237844b0b2e38b401d8189085a1cfc580867907ce140c018849d1139002e49283091266027418386f701e6235a002c02f08de0c1c4c280fb157a) (ReplayFast.packedGroup 6 0xfde2d183f70d652c462728570961f0cc405982b692cf149c4b34b0d82fe14ac2b9477384fa1dca557c56f07f215ca514c51312551c760d683810b290b7656b8a2917d1087e30884af0e1104f61b7837115162abc09e871d05ba087c5844b05860e0d941b180e501ce025c1448d8d056126e6148807713712c0e14481e28d4f2e8c0c986a6960303b44d34afb86de0dc40bf8a8a845b0ba4708422b8362071c2fb827303b50506116822b00b20502554c59315ee15dc5544af181b60dd2575c17f03260102395cbc50e552b4e13d895e959b109c1ea4acb8eb631da518c60f14612b0e37285290e810bde57f86ba84eb0bdc13a836f03260ca255dc4af09320e8a488c91117b52ac604987369557138429a4a0f8eb6064c0bf8a0e8e0b12943824aa98dd61b623e4c6770f91259e371896695430e1c408882a952f13fc52c40178732104c41188451a1a11f400b85150ed92a2632e85c8950b12cc3824a7f884615d2539c2c3167129a620986631a36082c34c4a67863e24ea491c6371a3520ee4918c20854b1b1c15282168ccb199412c8698815f125c011819101ca0dcc0578a8a885310a40c985728bf31ba42fc48278936209a240c49109021ba41d0883b174e0e2a531c6bb03a21732530c43f1709296e0da859a94b313e41f34a5591961e7a522c42309fe15aa51fc1b5100528f62b780650ad528ee24787b4946b1b7c519c4990e0928c621386bc92c7258c3794a0f808209b433e86ba92e312c40c8857491c30bb42f7438982c20e223fec31f0ff91bfe3a686fe825304ac09440318bb600c21f7c03b07dd1d863078a0e8c73063447044218e4218e2119c4210465165e3ab8596810300f404045398a721d823aec5390eb9130629c84c0833314e40cc45078a72141a25fc539097d12e629c84b88ec714e43b1442f8a7210ba219c539086514d629c85348a6714e429945738ae625c22b6c56d12e115c62b889708adf15bc4b8456b8ad625c22bac57512e1063e0c789708327064c4b8417982f225c20bec17d12e105fe0bf89708a4b14944b844fb89f625c22b2c56512e113e627c89708abf157c4b84191832225c22abc55712e1123e24789708937126c4b84497892e25c2258c4b112e115862b089708aab15544b845638ac625c22adc55b12e1159e2b38970884b10944b8442d885a25c2214c42912e1109e21389708aa7154c4b8454f8a9e25c2295c52b12e114b629689708a4f149c4b845298a5225c22a8c55112e1108e211897089ff13fc4b8474f8e9e25c2280c50112e106160c28970831306244b8454d8a9a25c23adc75b12e115762ae89708eab1d544b844a7894e25c2259c4b312e11d663ac89708ea71d4c4b84499893225c2252c4a512e1062e0c589708947128c4b84a2b880632b2512c6e90742173a50dc077197112be2578970943325f44994a139bfa2e7c58a4a0f84f62e2217dc31f05f52816394854693f722746e288068e6b1cd440949ed84de0bfc1b749db8c1e368a4eac4830e860e9433d441d87d60e1c20e841a93a71afc6c286f28ba719742e949bd831a2c6a2f9c2f50be526ee13d85f28bf3127c2fc49a1892a256a1e4c5fd0791267e05480871522146471c8ba316ea037a4cec4b514d1266e0e38b911746226a4ccc23d0ce50ff61fe83f907ad262e1fd83e688b70e3c63f845b08d5248e491897f82f609b22fcc3a10bf1259e33d873c92cb26f4680494f84be2bac379494d84b60c441af49318bee1732497c4911001221e1628aa3110d17be25b85ee82bb034c067815d16c9248e610836f065e38e246dc9cb0cc617741cc8d1511b524465e28a58921f071c31047e987322e643f48a5c921300645bb48c590aa272c46248e184f21d1232ac1f70ca917be17685ee90a3160c2f685a6825b145c09685468dff1d5c37f885091bf183c2158d6e91b70e642f086631932025c71489648f5b142c39945ad8b5a1eb23b9c5ad0ee523262d68be2918f16b450c48c3919225fa22ac45512fd182e305897e8c4318844bf42fb85f625fa45ccb0312fd22b646f897e906b16b441a48ab918e25fa451cbff12fd036606c897e913b2cdc4bf489b9afe25fa44bc99d12fd21c671f897e8f471e8c4bf479b8f3625fa2e5c5cb12fd2196569897e87930f244bf47358e6a25fa1d8c3b112fd21665e9897e90a32f9c4bf483b9aea25fa40fcd7912fd204e68c897e901b331c4bf480b995225fa403cd3712fd196e2d6865a900b2fac4bf4803960a25fa400caab12fd07160e2897e8b8b17144bf43a1874225fa33ec67d12fd16fe2df897e8d0b1a144bf46818d0225fa33bc67712fd071e0e3897e8bdb17b44bf45c78b8e25fa371c6e312fd1ba6374897e8dbb1b744bf45f78bee25fa2f8c5f112fd17ee2fd897e8bfb17f44bf46eb8dd625fa2fac5f512fd091e2d682468d0f16b434345d38ba625fa2e6c5cd12fd173e2e7897e8b9317244bf47ff8b5a262a33dc67b12fd170e2e1897e8b8317044bf45898b5a16222c3c58712fd160e2c1897e874f16b41d3468b8b5a1a2a309c5ad0c250e962d683a48bd717ac4bf47dd946625fa377c5ad0ddd1f664f488ca8f93192c35947bd84f6180c35e401194de00442c847b9858602640ac8b1282ab00140aa47b38bd21bca3d7c27906511eb6128868a8f5700540ec445d88ba118c07347a58956))))) (q (q (q (ReplayFast.packedGroup 6 0x10ba30ec26115e5186e31285cc80ab198c1cd8819102e186c56b869500aa103c3bb832519c1186e31d8643183e335c415453f8c861a4a17dc71105f5145e0c8815889c307145c44159810e0a6204cc159064a02621c3c2c302c22dca185c09306150c3617a813c8617064414c414989c20524299425b887e123c233413b8c3a186a097c4370bc62bd41608383070a04bc4a6831104b61a5434d823b0a7e0aa4142830c825f34c41854099813204bc28b813a80130e1c007800901a52116049808081430014050482f86ee2c1a414c43f1475167e2c185a70b5217ac32b459d8c6e167c2ce8a890d252096253895a8fff1d6c1b8836f02fe09b22d9c1c70bfa16ca3fdc75b14611fde0dc8ae5038d1e963d286728fd715e43318d090b220eac34947c3891e338a3d2c23d046e376a2ddc5b70b7608ec0df478386ee28023bfc74f15851dee255896c87c3161c1f04421866610843a187170d0e093c15c45ef8052009c14185ee8ee71d6c57583728ecf2e8c1b3877287df10ac1f747618aba157c1b944e38d761af431285ac828b0514271439390c60e4a398c6eb038e17f415c85b386622e8c5458b8e85af183c16b456d884e15b20c7c18f003e01a407385b3023a15d2361cc33185a1afe4308d5685af008c2588acc85a303b4649419785a21b0c16b40b1880225ac37680b10936065c0e181c70c2e2a4c0208559029e0e945e04617803e063c0724401963225aa15ec96b0dda02c445582bd15aa021c0e1875f093e0e943af849b0162111c30b807513c2051c2708aab08020402338c1cf13dd02260448e028c932eec46788c08c5b071c4e245b58bc227e22d9c9eb0ae916c61bd864517f916be38a843b104916960c884a701cd11ce23984a68b1b15e42ed8afc8ab3008c25880e488e71bcc5e28bec88a7021c28c441189ae14ca1f9c60908b50b260c7817d00810a8e12e82570ee10a7625184270ae90a662588bbe848f109c359403985ea294a000c001063e0c5418385130e421bc401c82a307e6002c47f89451266244c0c1829880170b0c005404791ee23c450a88ec8073000418f8315053a1bdc46b878100722514499896105ea0a3c03b8093195e23fa01cc51300021bdc4658855008e235443f88cd136228841918325086e13bc164824708a2014c2a1803907d6337c417429d80020c7c18a83070a261c84378829d07e613bc5748855128a24cc43b82f5027a151c3ae81531b6d0fce000831f062a25144998e0712c10fc650e896086db2f4447f42a385460bd423942a398fa24a214cc97d06da09ec3ae426388060f9a123c053086e11443e1830a80a7014c2a340e98b061692023c6c9054611e201cc6bf0b6631e2000c00105860b0402380e908de00e400082c305822afc49d88eb11c623943bd87ed150e285c37983a711fe17644fb85d90baa008c12387ff12ba24f413d8761012612ac52789db0372110c2348097035228741bb8dad05ea098a123c023036a1e940f18ad3126d03a601c800105860b04289829701d21bcc46588551442260c41f827115f226043858933128a23fc4ab876105ea377c1238c3481d3000416182c1008e10dc01c80010a262afc47188e9108a2ba472982990b5e20ba01cc00105820b0c01c804785e2251201cc047086e000416082c30a262afc4c188e311d2212443b88cb108a1bcc5748e53053220bc01c843718821564074403989de00e448942f18e2223fc702893281d3114c22885430b1a0fac3164081804612ac073404780020b0c4b088ff00020b044a2808d052206d450e82e708861c8417a897b12661c44141827111d623943fb8a1705aa1bcc5c5879f01d217544c0895700ea008c25580a7010100e647f8c75128900065a287eb0a261f8c42a8a2113222afc3988ae1013e1b04387870d0cba0aa437b8475037208ec46a83970b6a208c43f85cd082217542a180470efe00e41858cdf0f061f4c1f883bd003600040e040478a26288455f86f711aa21fc38787e310aa1cc43868991013e2b84154823b0d8211d42da84110a8615240dc865d072e17342ea88d31086208c46b87db04e20fcc2d8804b02ca05bc02383bd07e220c4414876f0ece20ac3fd869b10d6228427b837d06fe19243b5819b033a0bc410a4049808e01242a4405380a6150a1f9c0350a261bec46588d511a62154510887f10862afc39885b10d821c3c386847508220e742a18815102e218445483f30d3619c25a9c75b03220dca2d8c5130b611a9e13d86a70eb60dba353c75b0d4d24166a9890496a310dc1cc8d2891871d5c4614a518eb629425a6c42307212d265b28d490f2517162e286b6810326ac0404a9b8c122a6a1c9c08d0f6a11ac251839293531bb45d18bad13512cfe21f848f05652726184828313912bb62138baa8d1f0e642bc837d1196233446a885513962a1c411883f17322d7c2db8a5d15ce0edc09b823b15da1a3c0ee4ab38c1e109c1eb408181ce020402049ab838a2aca44bc1c71356225a593c6450c7a2c9a3bac5e706fa16446c9859918c21b142be800d08a21dd427584f310612cde2fb81c7103d2cd610981ab1602044a598c9b1150e114422b843900fe1134593c1ab134d2c6e4d88a8718e52c5e2c8807f18b90a5665382948e370b0438d46178152021473386170081220e2f08b150732220a0c4c1890081) (q (ReplayFast.packedGroup 6 0xf7402583ab11e103de2bc85e70ee21f443bb8875147218f457b81ab037e2d7c2dc86690a45015e2bc85e70de6232c4e587710fa20dec46a887f119a2a1c2a3854909d20eac51c85bb0c7a06ac57b4047805a059c2f386f311aa21fc02384e91871011e2f386f311ae26d4016803718ce0b0446589cb0af21bc402385b70732015a023c5e70de6235c4da802d006e319c02383990e49015e49282bd11b1011e32485e70de623342a0837b006a095c46b89b5005a00dc63382c505820e0454388cb1442272c42a82db008e18f402b8af6808f2184453867315920ba201bc03504ae00b417781670bce1bcc46b89b50a820e041bd88d510fe233454388cb139619242bc834f006e011c64f8937027215241d582db0b6e015c57b863d10c2229c4cc405783560b1a01bc5e70de6235443f88cb139615e40258511006d011e2f386f30a820e0401a825704ba1dc41bd88cd150e28e431e81a115ed00d601682ef02ce179c37988d7136a15042bc88cb1396235443f864906ba24a401a82db16be16e41d583af0a22152444f81390e5203da01ac5e70af21bcc46589cb005a0bbc0b388d7136a0d744948ac5167a15041c0837b11aa21fc3ed80470b1e06ac0df87d10faa00d43b88027113e131410c83af1062187c2db4035860e1bc401a89750801011e2f385790de6232c4e5802d05de059c46b89b506ba24a4562854106f6235443f88cd150e1f6c3248af70c7a044c43087cf114e08e40ce8215004e28e469281391332152401bc3ab0b6d00b62f386f311ae26d42a0820b005a095c2bc88cb139624a4023816d006e0e043f1872511fe0af449281bd055e0aa46408cfc808f1c941af402d841615041bd837d0af2179c37988cb1396235443f88cd150e235c4da802d0b6e16e41d583af02b61f3c099854b009613dc392886b0ede18f457b81ab037e05bc102820f008e015c434879282df04cc5628ca11979056e2f386f30a82232c4e58579005a16dc1d585b904160e041bd837d11aa21fc0ad816f0fa6068c4f4819f0ed1012e025854a83471bcc46a887f03e210f20b7c5e70de6235443f85791196272c2a0837d06f6082c01685b70756056c2dc8381034627a40f8879c82b721740b788610e1a13dc2a5854302b62e7471041f1899a131c2a141a3833e32040df416f899e13242a140498a1e335a016c6490bce1bcc2a0837b04160e041be88cb11aa21fc46b87db136a288402483dd0e4a1e240ad816f02da04cc0ee802d0fae143c387872f069a0d4418781a3035223420d1c9cb0af207c410a81a3033a27a416d84c70756150a3c4c5410bce1bcc4668a8711ae26d4324851106be08141ad472585820b14174c925057a23fa023c35d06be0ba402345118bce1bcc46a887f098a0f742bc88cb13961e243e8851103ba1ca439283150a8e152426383ab13d20b6c0cf85ba8a23179c37988d510fe232c4e585790a2221a42a385490992131c1d589e9033e0b6a3c4c8a9180619ca262cb9b082a012e2628548809319242f386f3119a15041bd820b06fa235443f8a8711ae26d402482e9040a011c02588610ede229c099886b0ce60d7c27b8788809715041be820b0bce1bcc466804905d2011c5438205070215e446589cb11aa21fc46b89b50c7a19a457b81ab041e1da43e7886f02660d7c43487930a46012a434c139062615241d585ba8267056c0b78792808f0b0402340498c92179c379854106f60df446a887f11ae26d4434863d0c92179c37988d7136a235443f85790a820df41bd88cd10d2187c334820b07022a1c57b81ab0ed21bcc46a887f0f9e21bc09985230f26012412e816f00971054025805682671bcc46a887f11ae26d446589cb0fe2056c49b85bb0756152409c81331382065c023c2c5008e249249bc2c1194121a6430876f126e229c435825d0ce613dc5958a388417179c37988cd150e192446588551442235443f8579139615041be837b073216dc5c68b5f0476082c31e8af703560e0446b89b50fc625f428a876904761e4c5cd84f70ed621a24bec39908fa1da416382c113260a9c6f58792841721843b78831114e21ac5ce867309ee281456442058416081457b49758de6232c4e583990b6e08ec42a87e3129a0b044c9876c929b0e642db823b058d24de430876f1062229c4358b9d0ce613dc1ae8789973634922a0c5790bce1bcc4668a870b2a16440d481ad03560824108863d0c8a1e243b4854091db139c22848d191da244c4b0892511a2384c499454182da05bc0ad81670de6232c4e588d5104623344d888d7136a1e143c98e4300360e641de854112520d641608937124a23b615e88f7156e23b249bc4510872269a023c2bd008d24a611e8d668f1315e42f386f3119a2a1c2c88595042208240d581ad1196272c46a882311ae26d4378880906ba2b14162830709a20e642004239847206fa089c4e90225100646c8401124913462dd8e430f121f4a089c5e70de6235443f8b9b1196272c4668a8711ae1efc324816705de152c2a386450c7a15e42f388f1075616540d682130226134459348f18af20b6c2db823b157219cc0ee88a70a222182474c6450c7a179c1be8b30919f1e9c4c24503891e140a450c43909d611420c4c37d08ae214c42787bf136e25d452e81ad035619141098b01022905e60bc818890ef109c5a6406780ce) (ReplayFast.packedGroup 6 0x247c1be84370a260e641db883f0f2a10ec006885b050e022a2f9c6f11a8214422e9cd410de2174c288c5111289174e3ab85bb85ea26ea29dc8f5000a25221dbc58d111a208c442885506fa0e646968437107e12cc1db853b0fdd16ce6ef81e089c7138c1b9459b8c06166a2d8c46319e9029616180a48b3f0b2c0fbc94503ee021c1ae858f92c2001447f456985962512242c4851761150e2c5804481630e140584541836227ba28dc6f10a23017c4c3407d870a01f453b450f98d624ca281c8ff000a2512089c4af022507de0d88290831f07dc0c744f783ee167a13ac275123108ae11589188283050448c44f593da24621cac1f7072913466f4891886730ce448c44cf8ca624620dbc1b7123113365388918806707dc01944c983ee195a113c2271231131e0fb865884df09bc48c41f383ee07ca182c1f7060913163268918844b089448c422184422462139c273123106c60d8891886070c0c48c42ff85fe246209ec2f50be61ebc09e4431893615ba1ecc2510d0d0b5603d8a72845329e416a416f8ae604b62b783f9086104165f28bd681df07640ed80230c2502f6114891880a710e4287870f07b20ba437986671196233446a8a21185626c443f812d02de30444768d8b00a6151c3b8880f0f6e003c082876b017a03ba25cc70d18b511d60c88419959624621cdce1f0a91099671c837280ab15e433188cb11a6272c51088431a122654024839b00aa206440b87e10c7e1a4c34a841904c911c63f18a211b7a1cb40dc85d2887b102c2d8443b8c5e11d2210c25f0bc6202220fc28313d110062f486f887ef109c2fa8a0e87bb1d9c2d943c3836a38d21dec5eb0777193c1fb43b18bea21621d5c6f700bd0e36046836d96fe24621aec90b12310d3e24784f4869b110c6818aa885f3194448c42378d3608dc349419f884e067a0f3c66b03ce188a174c72b0de505ce3cb87c502e50b3624d843f156102de27d80b6855f1b743814271884e25c211cc7f311c61cca091c8f9000a2562042c95711862604209846f0746144c3908209124a1bc42258437113a25ec2f2837d1b3213942778913010a26c45908077060209c40c18123047109c622584b9119d08e60c18e6701be00541de881b144209c4499832905f225da042c4ef1226215c40e8ae906da0ef404b8183010a391210ac27b0416255c10a8513107e215c42d8a87108208e413bc46112f508e65af89cf0b1908562fd860d114a2602107c44b0a26082c4ab8209124a11bc05d8bd10972216c5248d170e1221044bd898116aa17ea105c209124a184430c870911fe016c254809d12c2082c2898ae910be1e043f683b515ba2864489420b8c22329c381418d8c2212d45b78023071a0f54219818d1ac626f2104cd530762082430686111302255c10587590e9a22944c3420b841218444ab860d1302181c4bd899f11fe354c489878f12c20ec43708705114a261c210850b0666241c62642099aa60ec4489899f11fe1b841a48c0518d21d646dd898702c2144c452895700b6347c4b0843700f632fc5fa897b012e294c1b38abc83e319740eec6bb07f606962178e1d007a377a05bc0b707cd068e2bf83c2833f0b242b9419d85060c7c57141718dda120a0b7cdb300a61e4a0adc6250b91005e1cc88231212354404e81bb037a005a099c2771231044e3ab8e1a816315e41be83830ff1027e21f85028137215421d89e9099e37f202bc5790bce015c3bc803480af15e42f38aad00ae0e6401685790bce224c44c89cb150e208c4658591076e2b9c58a8bbb0c8a0b1420f878b1c85015e1cc85e700ae258c573405796be0e642f385790b6e08ec0d5802d129a0b0437c88cd00ae2a1c32085908117208442084d080af0e642bc85e71196233446a885513962a1c41185b70b220edc2b48645190a022c6fe813708f5006e2bc85e704ae006c0d681ab04121bcc4668a870b22179c2bc86f3119621544e58b5f129a0b041cc85b70fc6015c04d809f02760a9423d409f8d9211c43b582ab06261dc204dc39908fa1dac04f877080af0dec642876b190637f442a8a54803702c402b838106f6095c12f83990af2179c3cf88cb11ae233446a8855139626d454388230b6e2bdc10283bb0c7a044c00d809b176e1e940ee88a70a3600da04dc3991bfa11f421d809b1471044e31e837b0f0a1e1c01b8c83087637f2058c5790bce165454389c280af00b412f837b083e20dc423883904ae0e642bc85e70f3e232c46689cb14422a1c2db8af7011618f401b86730a361c3c18c872e808f179c4e080470f3e232c4e58b5f037215e41cc85b7060e249416689870e5224aa023c5e70de2011c37988d7119a26d4543894110120d7456283070801011e01685e70752015c40489c104be011c4b5802d07520e9405886e50a5205c407bc48f13f902c607b802d075225841d2848f124a1bb44d64047874a011c0588307022604cc41289588267126c372852913fa120c4af86d50efd044e49280f7862a261a058c30711de23dc47c80f711f60c5421f89010dca14a43a789d480af0b041628057008f011c05880f791ee123c47c405791de247c4d0891c808f02c447b81a511f100de31e864510c100d62f3871c805b179c32486f31196235c46688d5139626d4543887f0a820dec0168167006a095c12e803718ce0b04023805701ee))) (q (ReplayFast.packedGroup 6 0x40c0cc45078206141a0cac103032900ce08180328203040c08041218242244a181c303122513ee27d891282eb05d4489417782ee244a08ec11d1225047e08f8912830f061c48941818302244a0c1c18312250c061808912811f023c48940f581ea244a07cc0f912251c86390875c8a731c8429c43478e420d1a377c7210ddd14d639085348d171c8434546898e421a2229bc7210a6d1d1e3a389868e7b1cf44c347418e82261a39fc73f130d1d0e3a189868a5b14b44c3474b8ea6261a340c681130d1a0e3418986867f0cfc4c34337866e261a19ac335130d0d061a0898686870d0c4c3452f8a5e261a342c685130d0cb6196898686670ccc4c3467f8cfe261a33cc679130d19ee33d89868e771cec4c3433d867a261a38cc751130d1c5e3a689868dc71b8c4c347138e32261a37fc717130d1b9637289868dcf1b9c4c346fd892228320c4c2ed03110b4617682d08d8b1b143fc45ef85da17ba008c57900211a46191869086c70d9c1b1401b84ba006a15fc2bf13911b5e2fb8a628bdb1bf437f457f89de1b5a154c2830551031638980c4822717b408941e78afe079a1dec5830779067e258819e8e6710e447643dd86660f7205ec1b101791cae13d87fa8bd717ac3e446c78c06296a13ec5f71355050654a814081f709f407d41318d8e04c20d2c99f159d022e0d2808a8e4b1bac59b40a1814225820aac15512c11c7669a808a878718241e1468f8d1e1e7a387c715134d1c3615e88a308de0e8a0bcc17912251c2632e86db9796261a293c527130d045e47e800d11f50446088811700522c02159c7b5056613e457646d780f6058408b42a986120aa2026c04d16b50bf617e891281e70aa44cb80f31901181e3a789868a5314a44c344e784f61d6c303405389ce014a336c2c3047e22b446540bd85fe09bc05e406780ce1aca335c37d117d049609289128cb719f412685cc818b18f4062436397460d8c21686bc8cb302d425f465789162602329c96b0002249205bc0b71225037617a80dc83eb133413781f5017911c636886d70e2211c2328c9e3122519362c789448a4b0bd41b844318a4a10c20b4c31f02d106862c9801303411926363828700261daa086c43706fa1664447888d0fb61df44ef872308a201fc086821b03d307a40f589a68c7f17dc35940b9827e01ac12d80b8895b26c454384ac8c5f1ba41d14623835a2c9a309c93d01422572279c4f307e918463ec86f88c1b01ec5d8460783220dd22ffc7f1033917ce2bd863d0b25135603d84d485a30b4c6ca81e505a102de08180b68ba7017c4a14095812a244a2d6c3991189169621f84911a21150e1368b52896b022c25a8d32895b23a43ba43ad80ee023c5d884ef12250b764b38986831b06ec6fb408b801a260404582dd031a261a0c2c18512250636378805f0b3e2514320818d0eb2144427186dd12d618643e68956831b06342cf864108961bc44b584a10a86255c20988cf0483198c120418d8de2017c4a2858b08960114237836b0109022e16e844b001a261c04584b5094212cc4c0897b06d627ea045c08b075a063410fc759043d063616e83ad001a12b44ce8a9f031912b622580448797007c67743ad8de2261c02f894512f60eb43ac8a48875b261c006898105ba112c4fd8957114a0eb44b5436b92ae22944b542dd92c2261c256800d13021bc402f859f128a26240498e05079624cc467899f0886275c492897b126a0c7c32085d701ce0b741b584130c32255a2cecc7512250f2e3ac870912c2276404986d10b4a0a441e58d3c8b2f00344c040918122244a067c9e5019d140628089128a370b2407380e1003e251a0c5c18b122514463ac8a8489c71d6451a44af91fe25ac48a893289330ddc469884311aa208c5ee859c81bb1d6c06e87fe8877152c2a383eb0a1a2a821dbc5930b2206b40d58764855f2ccc0694277887e24ba138c9651c2509962f18a8713622ca46f38d92842b143461d420b8eb609c2104c24d1bbd07c60068a03095e129455d889c834b1b6c5018a8482b7181c3ac821f148e292436784a5116d044e36e8583100e1f7437f815b1009037619481930f19003600681a50226255a006c0dd128a1d5c68b81f1034a03744a28757001a129424c896104160824107c8ff12d6249403d8b21109221546a5880c8413069424c80dd128a08244b5420b81ba25140d2891303160c046d541f1834a044c06e89450eae09da089c0dd022625120d2c0dd128a082c4b081a503e2230c3ab897b0cda08544b5420b81ba25140f8875712f617fc38484a908c107c606e8945041e258446185790eae290413281a512d6183413d8cd30416144c49289570bb607c4448420f84ca069406e89450eae18341078d6112d5099600688fe834b35044c340dd9a82146a006cd410de2144400685ff1a821d5c2cb88c30e961c2438184b30d9e196c13d81a509c61aec71c80dd15bd00366a086f1001a0a5c306898700be25143ab85971a2e09ec157880d0966099471c827b0b66138c00f842f07c616b41fd42af8eae345c259827b0b2e18340068297055e0dcc06e89ab15be0772157c7571a2e12cc13d85970c1a003414b825103ba0aba006c00d0eaa12cc68b400d9a820034045c51b1289003646180bb1a82174c49985f30eae165c4cf89271242246c38885790bb6345c25684a112c2) (q (ReplayFast.packedGroup 6 0x13e44a280a101b5029e006868d022e00144a1406d82fa076a034c0690d3a1a8c201862502fa076c127806d07ce136c05380db9bbe19ea053c62507ce1a74351817d03b6093c34585c30b822742034c069014e1d6c0e58606814f100c03480db014e039c23a40a7880601a405381cb0e86135c1f341cb952e072a053c40300d2036c053827301cf27c426340a781ce029c201806902fa01b410481da82fb06d426381b081cf036c03484030c06131c2a040db80d201b4201800d01ca1d6c13d80e715d6158c35d860301b6131c12684f481cf071413d875b0832131c061c603036a02a2034c0a700da100c00683e50c52131431380e701ca1d6c13d811f00661424061855f0ab61d84247845f08b21aec14886d903ae1bbc03482b4823f062c1808374818701b432580c312a1039e325840300da030c1f280e7030a157c14f40e788060f94325806d018609ac08f80e7094e1424047828e81cf0224284808f01ce075c145411f88060f94325806d0186029c13586a90d560acc006811f0ae6074420186370ba625544bc852902fa256c4b480e112c2025c3f4411f880618dc253849b12c2142408f829103ae037c04b81d112aa25e43f489688567139c18082b3094e142215ac337066a0102135c06d0c96030c1f2840304d61d6c13d84e70d76156c159c301053f0224284426b80da00344c281d1853e25120e5c1d112c105f64ad8509011d030e006860f038a0394061817c838b183c213875b149505f62588023053216c4559414d91fe0b0c49240e58e9223cc47782c111f9030e0be85650ac60bda053c06d0bee030c072875b0aba15943a488ff014e008c14c85b10671029e3a488ff0796029a072c1cb0c520f9406185f700da100c12980e50d62158c216855b084e029c1ba830112a21422053c74911fe021c07080a7015601041d181c50b9903962fb86bb04f609ac57f874911fe0b241598573029a14ac2ac80e507461b5a159c74911fe129c08e42538bee1b8c39e873f0a9e053c17b41cb8806089c0618403098e09cc2fb81b103b607140e5822b95d610620e5ca97023b02844a240c3836a100c325822705f201b408e81cb0eb61d241f384f912c2030c4f788f2839717dc0ed81c50b06089c35d81cb0ac610b421383730082052c0a380a914ae22da113c60708920b741f3411d8c960be4036840304f609ac57f86af039614b4371811c83971d241f384d709f2258406188f309ee067c1c840ad8c0e02b2054c6bb03c610b4012406d801a01b406c80a900da09ec35380f502a20cc41ee81d5074a072c26b854d0a6e1bb405a8447091107562fb81c703b5072e353806d015205441b28ba3085a1d6c2b983dd001a0e944f084bd08be0a420a8c27b0eb60dcc3b9819302fe070c2de8e0081eb1d6c19983730ee6154c33f8742815303d43538225080602a40da84c6815303d4353840307ca02a42848300815303d4353864b0c4e189431483e504f61d6c06e844305121b6405486ab0ab60aca054c50104f61d6c05486bb161e183c080873700ea0ad43b040f580da003406cc985128a0b1447f40a9839e072c35d406d8806036407a806d036206d41ca8509010e02a40c280e081eb03644b6406d81b201b420184e512c203d4115890f0e4a1c3426340f5857a11bc4cf83a705ae255c1cc81d10c0e0d040a8851b0a16286a06cc06d057a267c20184e50a9a157425384b112c210dc06c895701ea05440e8c0c31289054637383410686010457f801f03c61a7408ec4490e7903d64b081a9036206d43f784c70c2618a431280ad8dce1cf2036c06d015a157c35280a9156902b60a8806d15fe100c05682c90082146c216801f0e8a04742b986a90066089c0f140ad80da02b404b889b057a00344c2846f074e0b5c4ab83990b6a074427c896101ea2e620e8c1c302a201b457f840303a2094c34f81d484a715cc35081d584a618ac1f341d1880606144b6850882a301b444d82bd001a261423783a705ae255c1cc85b50a161534056809708fa03d642a8e56815b185c55a406d857a139401f817d015a21c42ac8957073201b4280896101ea0544285854d197201dc28d406d815a05f4201806d0a9a129c3bb815080db02b443882b702fa00fc28d8d8303aa074403681510aa200fc2a7852d0d76189434543278eb620ec0c8833317460cc4216857309ae14dc3af811f0a12129c0c8875b06662e8c1988327085a04042b988670a6d1dde26e8508899b1b9c19987408673109c2fa83d681b7183c6bd84c70672036c26641698ede23fc492893312d601ec0b48cb517611dbe006898488931c4c37f83e6828b05340a240ff87ce03fc224476795021bda278c64509e200ac1bd87988ecb2c94532879e8ebb17dc41647578f2628e401b8c6087db17d41f647558bc62bba3a9c67b12611bf621f848f0dca14a437e886c8ea3127c1d344418a16025c43242478bea091a048c4a701221404233443389f211021e9c3d3079e00842194735801a071c39a45358912053429a45398116003459686190a72329a23dc43717b211ea1ecc73d07b21d023a6cca712e628ca05fc64114ba2234411837d0bbe0e645b8874d017e0ee23a7c52d00811d3632087e8848b091415c452795fe35c2182c65d0cf615e44414143884e0a74307856b0286149c57f8b810715040e08183048333) (ReplayFast.packedGroup 6 0x9ec4cf8373016e1ef4301842d0ab6294415a832904a20d1c0a580e101e621dc4d940f388c629f42d140b7826e03cc4bd889302a220743f2800d130a00c439589570bce267c49281910eb609ec1b984e70b760b3405b893312c2048c141837d081205763188b0481e725ec449815100621cac079415180621cac4ab827b0eb600344c2855b09361ae43ae896b0cba0e6458f413792f600c4395895709ca26c409b84a70936258439c896a826f00c4395813701e702dc0794137816e267c0c8875b04f60dcc018872b0246153c216804104a21ad42fb83a51bdd048e2a1826d03221d6c01885730d7214a41288041068e063c13a40f383221d6c1368373022a108c07983271249045601885730d72135c29b873a81e709b4018875b03220dcc216804104a21ad415a832912661c44141824d001a26144b583a306ea1394301893108ea25ec4ab80890602258454e80f2816f06443ad827b06e6052c48140ad8062112c05684b10e561932056c44b015a0f8c1f28509084e01a42c580310c1e04541d3872b128a193405081850c0e14a42b940ad8896109c034800d130a17642c584e5016e1be446588cd139626c4056865d163e0e5c091860f0229048e258849711fe18344b54115974a36a2056c031015a181c21383de815b112c2c5803101421cac4a24069801a26142c5803109ca01a44b080ad0cf619dc0508945016e03cc395895681e7179c2568a6a815b01a44b0800d130a162c01884e5015a02844a2875b048e255c08b85e706fa1be446689b1150e114422b84390c461132056c06912c200344c2803109ca181c12389570bce0df408a896b01ee1c4c37f83e707f218fa034c4ff09f20f9c33b80690c0e1bfc12940698a0201a43d482ef01ba2512034c4ff09f20f9c33b803100d225142fb8a5080d300344c284ff09f20f9c33b85f70e4a249418a806904aa37b2034c0310d6a158435b40318d1a18dc20180690ede02b4091865707ce133c4bd80f3128a028428082ef006223fc0af81370e4a249418a813b937e0eaa09bc2ef0bb229bc4e08809035606b418b831904ba1db2018c0310c6e01a43b780ad02461a3432b897b01e62514050860f0946109c01183d706ee04dc2ec85790a3d03ce07380318806048c1f386270c4a18a4346865712f61dbc26780ad00d218dc27281170a0202a44ab85e7128a0bbc37a88cb11ae23343f18a21136a2a1c09d81b901e624943928af7002206ac01840f385de0c54079835906b60d5412b81290f2500c62f386f5119a2a1c46b87811196272c2bc803105b616e42c8896b075e19bc1bb848f087e11a45ca8077012624940ae88fe8277255c2f386f5119a2a1c30a813b0af22bdc008859103560ddc1bd816902a225aa0b4c5790bce1bd446b89b51196215400d8c851bfa220c394835882a3123c530413b8bee24c4317881e826f008c422827d0591048e05684f902aa048c3ad89448247048c09b84d7084e067c01f80a70a4d04de27c80ad02aa02a44a2412389f202b409189610152140a091c4f912c2039c28140ad814e181c20180ad089203da056c0030c0e1dbc03484e5015a135c26d84f905ba0e9c091813712c204ec08a8b3906ee01dc326842709620f3c300828f05220e54112413b8c0e1d0c21385d50d76090c0cf864c8247048c073893882470e9c16b8122826f071400140ad8006109c3038263015a1aec09b827f04da0ad42968742826f18a430382530006109c30386bb074e0b5c21386070a4e14b43a18a950ae6128c32640ad8c1e000e20180030c960f9c3b78151014e181c03484e50986135c26d82dd015a03dc4ab892512d62c542f08b39086e04541cc88cb001e284c1bc885513962dac5cc8883026e0a9409d86be82a3100c001864b03ae0f9a001c76f00d2000c2728637022f255c4bd89610bce0df458d8a6a822b10dc5c386f881ef14a4372873c800713e42018003098a0f9a001c97b0806131c30a86290c4a181c3b780690c6e1a344ab8253074a15e406d896b0062220c537819b047619cc0d6800281b714a437280f681870a0c05240a981521d6c201827b023e030c28482b30c962962061c3e501b502a603480a90186258427c8501080618dc006868d11fe261432b897b12ae0f9c26789170af229bc5dc80130c2a06ac46588d7119a03743f887bf150e24cc3d485910e220dec5808115124a0c7c628411581ba1ea40d484e50522054403b8307022a07fc0cb40c3814e045c3ad827b0185045e054800d022e245c49f8978822f02a403486370ede1be4466811712f502a62fb80a881eb23fc4c2897b12ae1bec03d88cd1362088a073c0a7038902a6073875b014e100c13d81c5023e14241f2817d13de02a2073c75b014e02342fb827b038a04642ad86ba814f039c104864d01ba100c31280e704120f9c27d84d909b6258405384c709ca03d411585830f462744374816884571a2c1278d7a81eb189420180a7098e1a8c07a867f0cf6377c6bd42098c4a072e2018a5881cf100c31280db82fa27ba053c6250806036c0e580e707ce150405381d789f225820e5c2ff0d4d039e07381cb0126290c11282908397251417c80e70d3e01a431b8961014219fc33d897b099e176426b86f9033e233408bcde312ad039e312840307ce13e432640db85f21a8c312869d080601b4127822b07ce)))) (q (q (ReplayFast.packedGroup 6 0x159413f427386fa10dc4d88a87164222843918b16830b25144b0800511fe0a044b0828512f62514150896b030a1b9c156827312ad0ab61be80570c5906160e88925010e0a944ab84b100460a646c08153030a0b24177896f1302181c213867f0a4d0a964b583a90bce0df41d186f900ae23343718a87054a260418285f70b9215dc3f342a58bce1be446686410e3609b413282fd12650a860458984853f19ec2fb86ba85030a044a242858a521b94413428192c200142a088fe81c71b9c071427f8aa60cfc341874284eb178c347427389622432136c40104d723344d88a870ee9038e0e180e284c7071c3a94253894610cc1f3838b09fe11b20cac3430081051629486fd087e123c522825307ce1c4c27c81450ade28f40ca42538dfe19e407b42438e3217d41f683fb01ad08ae19986e7175a2baa112c6e7067a042c15c8097037216b2111c6e70e96062c199837304f62a2c29687410e86088637f88c9113508563a58209994e1c120dbc74b036d080e313862510b107fe0dd8a0883fb0b0c1da41ef84da16020efc2830046368c3108a8b06d206e409380df012e2e64158831b17b1076e0498845094e380a08ac1150ae9075e38c830103060dc41ba833704d9073639d857083830ccc44d41b78cf61aec1fd842d01ad067e0c98cba831b09e415a412582062622085c6e7067a0aea064c0c90c8d038e1a082b881af1b8c15a84490249032606b81811525030617382ef0167023c14540ab801e25842ec86f3119a2a1c46b89b51196008c0d481b114de0a342f980870c8a0e140558a2f134e080c142818c8157235443f88cb10aa02ac06f80e302a6127c10a896a8157025c055896b0a1a2ba2007c023154e293c255809302d225ec221846906ee0a340d48b468013255c18386f111fe163c46c816d01662494017831506260c44195838d001e0304004897b0c12023422d8a2b0216141c26e84d705ca01ce0398746801305b42ec8a5f11ae26d43c0800910120d8417386508013001412e82a3102200240d581ad16ca032406840c1835206d4221808d12f61b6414688c70b120ddc16f83e307ca11ac28382fc801f05b400286cf0da21b944b5809d018206a40da808d12f6176452f8a6f051a2c4c46a863d06ee003c43f8adb087503060b68957153625ec2ec8a5f1626235c03b878105260344173800701922b12059c0b30d9e1b9c06080468167287c15c82bb0386023414889d7016a02cc0d481b112f60e9c020828d12de0ddc46f8980833b102c278417d934e2c0438a8d9482a300c432a413b8a521d02017c02f126504de4a9898112f217944aa4131895e24cc184894481d3160c37180e909921a0437f81298b9203dc1d141258cf61c6439f411b86661d2c1b9410b87e62a6c2c284fc81c3255c4bd80e1149a160c4ab8609144a25ac09188ff147e258432684370e622494161809d0df6046c46587e310aa2f445cc8397073a173c40c86e30faa19b4191872703820a8409889e881c325ec4ab81230372071c49280e112d627c447f809d0216046e47f82c308961be4094864c81c3071c492897b024617e447f81250922125c4b0864d01c2046a092c1c7124a17e447f82c3088e0e840dc81251002193404b86f90253232c3f182ad050600e449941259006073449641238bba049409181c7124a23fc2f489570bc625ec2c185d50d1a28fc0da83c301d2193401c8933036e0a44264806f0c52189436c88590dc6171c4b5831f0cd904962f189f112f5048e2ee85e312f617542f489570d1a160c51f81b50786169c074864d03b6077c13783c10c36132208dcc1b036a0c04145410b947e2582070c2c3093a0e22028c4e11c71011e02f80a10de20d2402388d903a2048c0b482bd094e255c5148ad0808f04ec4bd80a102a2255c023805f0dea234c42188d7136a287c4048359061e04dc49981fd005a046c4c080e111fe057c0cd404782a2255c4bd805f00a20d2c18a830f026e0d44023828080a305444ab805f02761bd44668a87119628843f887e312f602840be815306a601440928093033e249434881290ee21e4c3e887d7021624cc147811905fa059c253410b9b7a067426587fd0376187c08581ee833f25b415e8473110224ca092c0a112f6017c09d815102fa0d4c0a989570dea235c4da88cb0fc623fc624815f0a020254221825b08d625ac0638121024a01c417e8303095e006c455892482fb017c50f89c082a304ec4bd80a1143e0ea402f86f511ae1e04225817d033e05444e0880906320c541878925126607f415188110ef623fc0468291035200261468a6f0c8a00220cfc05f033e12ac4b68845124a054c18a89c0833f05f402f86f511ae26d44658a2111fe066c499830f184a2fa44e08c490a1626040a984a30a0215b20cdc095031f0bf4147417d80be04dc4e0815302a2211404a818e8277017c4bd80a10bb2179c4ab816902fa025450f813b02a621140c7c8ff02da128c28089f282fb017c0b4815102760bac177838d126505a637888d90956048a09dc137027505460a9815f108a23fa09bc307062a03ce44d892481c303cc070897a81e700344c28155094e048c049858b088627bc4c48e0313ea11a427f8a5906ee03ca091c34912da0742079c031084e06a40068985051a17d433b806904421ada070cdf302a902de0c8875b0062) (q (ReplayFast.packedGroup 6 0x211413e80cc811f251400282c112f6006c0fb80ab1302023c003818f1266255c4d0802d0f3e0e8c46587530fc606e4154400792f6006c0fb8005015626044a28961000e249437382bd08de0ab44ab80230c1e225c1d380c91505001e04782c10dee232c46b87e3136a001c4ab80230c1e058c4c482fd1266384c45782a8800f0b0437b88d5104623344d888d7136a02ec2f3837d005a0a94399846f0182191431e8037145e20543c28211073e212c1dc80071c85030616086f7119a26c41be87330bce2a1c46b89b516361f7c63084ed03520304517404588861b8c02240ab92f6001437881f7003619042f180ab128a23fc2c780d902da08b404a8b590df624cc17388cd05262a1c0d4844319860242055c01b000a07dc4bd8641128a097c04780ab143e063c4998271124a1b9c1488b8b134a046a055c08f0bc619044b086f3119a2a1c05589250dce0a4408dc1a9198618b2055c5e30de6234c42188c112ae233454388d7136a232c42a87e3011e190470a82c112660bf414581a9015617cc2cc85f9025e25aa002c0050233165c4c24045865603e436c82e105c60cfc31981f2800b25140fb801b12f6190412f8005130a329c022864d012a348450f88ff124a255c2f288c10232074c4588493060e272c4b58245113500164a2801b000a01144c28095035e287c14782fd126623fc4b5816d057d01160028985012a110c14a4005928a258400288ff12c225140fb801b011e26144bd8045165e23744ab410b98ca145457440cd830205d402040af87062c6a048c32b0dc6112c1f080710a0a348c2ca40718aee15e437186d8803f25ec2f189808037006c3a5801f066608ac08d827b151614b43a182210999007e4bd801b02a21bc43a58925003e042c096807111fe0b0c57d82f512660a0c057896b0dca14a43a087430e161c4c37f83e707d202444b080cd15d60da4342867f024215e44c086f90c8209b44658a6f139627a40d581ad0d8903364b0897b06e62abc13d8497130204dc32080f4815f1d2c57d8151058602740578743019a054c57583690d0a19fc127812113021be432088d714de1e040d487ab01a103363a581510586027405787430cba0dcc12a827b1302178c32086f91196234c4218697081215cc2b884e505aa258425184ff09f2255c0ab83e6815f05443a5850b0a5a2a2c1b9812102a6154c2ab86f91196235c42a878115d211e40668961086a3412038c12d124a05443a5834903222c2c1b9825504f62a2c4c081270a5a02bc2f186410e8625ac32e80711266050c42284b1053225842b7857300ee13942048bb1151a1a5a0a1c2830e86197432085e30176255c0b784a712c210dc139837d04ea22cc37186970e82102420b840d0e1615c4272845119662124429884f0af615f43f887bf136e0b44594831b035205cc4dc410b803e050c00d401f92f6006c0a889250e960c1c1968337056a24cc545819f050604840a282ff003e1b94294882711fe0b0c37c88cb119a1f8c4d882ab012e1bf44b084d50216043647f896100f61bc44bd895701ea188c6c3401f8e960ad40cf82ff028a0b9c0a8833715160484492832d12660a0c0c9830712d6029447f801f02b20f2c0af8957074625840bc818b084a04342168980821b25ac3208275030a1a041f384c3021a06a40ec85bf03c5062e0c986390ae2101401941858dc61cf436985cb0ce217220bcc96b12c210dc17f8151066e2a2c09082b503261d2c285873b0aaa05e435c89810c8209cc42b8479012e114a090c5e3024104ee372813a824304844c041518e960d244c28597042a087c4b0874d12ae25ac0a88223133e202c4d188fe82a305444c283490e9a087c4ab821512c2329c3a5812d0a22083a0a8c98506921d3410f8957042a25843a58333066e0ad40a88a8b041e047a0bcca8b0e8a101c019415f8326129c1e541579932031a048c48f09fe0242096c74b03160c041b840af83220dcc13d8b0b09362c34057812c82a3064c25983ca828b1d2c19b8a8b023d050e3a584f4826319fc0e241218baa17640db410b892e10a2063c6e30dfe1a0439f40b985ea0cac16f40918a521bf405c856e80e30cb429240578d862f4200dc209030a251400d89250dce110c50e80e300ae0d74081832b067a042c36c889b118e055a02bca1d088625ec280809506060a140bc825b08d6128c4b58377018e255c02b812100e222aa00dc9450412024416280bb12f60614123814305de057c0cd8607028a25ac04e801b0946183c21381510bb20e9c37c83d511ae00546ae401b92d60274162819b0c0e02ec4ab83a317720c1446588d70fc621544da81310656006c1ab83070e7e1d0c25d86e28037181c12a801b0501066e21089808287091c0c289450122082416280bb12f6140404a825b04fe2604303819b12ae128c129860f084e11b433c81430d65066e4bd8945030a082404880bb058a140404a825b1772232c3f1819b026109fe04a86410bc6340446588cd0fc62a1c09882fd052606a43c18598848f25140488209030a09fc14b808d06da00bc443893282a3109c303867b048e149c0a8852d0ad5024604888fe850b140404a846684130614104898485030b74371867b0bee22e44c542099c4e082213fc303012a1342048c185094e150404989890886119c2348091126a2a5c22e81030592) (ReplayFast.packedGroup 6 0x313c46a887f119a26c446b87bf0f020bb4277807b0afe003c22b802914de06ac013404d8056001400d897b0ede2604038809b016223fc4c28ca70e06013465389250f1e258419982b9039e27fa026cca719921e3c4b081b30506175c2bc895712d602741cc87910166004c21e804c8167068c44a83da816301c401bc301006e09e454582b502ee0dc2055c76b011d026e499832d061902565918742811f0a0c18e883280c7176c4e587f1050615e406285b90b6e05f41d782a701a1013e30786b50d7a19fc2d98015079a0f1467c80d2806f0c041b78375030e0ad2007c16109de1f2c1da807b14f613540698385006e003a01ac769001d009e17688cd1362235c3df8a1702c213bc2bf807b070604445b3802703ce1db2015c06312f61764378804f003600ac4c08641006a1ecc2098b3b1196233446981a913962a1c4218a5d0d36095407781b916be2584047896a80ff0c040594035809e255a015c005133e25ec2ec804f0af2006c346871903ae16ec4ab8925126600ac1418961011e25ac1cc843d0f2201fc31e8091110a232c01a86f9190a1c3c3e040918c7a0e642bc89cb0136085c58f8037037a0cea047c495011101fe4bd8b431675018e4bd801b000a013c3b7898112ae018c038c7171309018e0318413130a1c7458e896112d613bc5a8406383060c041b8818d06e900b6031836f12fe0dc2015c28305da17642bc84ef06fa12b40168893103a00ac322863d031201fc31189a703d216340dd81a7111d018e19b81ef0569013e4bd804f1302018c5a186411675018e00280631309013e0028023133e09ec38c860f009e023c2d9817b0cfe1ad441a80050e3219fc3a1827b0c1e0fec35a801b072a131c29986ff0dca2f52031c7170c31013e13d87190c1e023c1b9404d8b5e269a017c5790f960df4429884f0f7e26dc2c68591042608442bf402d8872228438a86ca80570df4277857914ba32cc442888f111a222436084390fe21f6c3be8b2500fe00ac0f482d905a600b408380eb125206ac10c804d0ed900ae015840b07e900b610d810705b1002603b84ef0216164c004898d18b900862bc85e30c8205845dd8b3b1196233446a81ab139626c4543887f0b22263c1db80b117dd003e3c2886f003a148c02785448013054c0b2810901be087410d8097046211ea002c945000a07dc00d897b012a002401085e305de059c007802d058200bc48d88c1116a285c3d9402f91360c1c4a7402d84be178c1778b3c8043002400d8095000a07dc4bd89810042255c016867b0de2036401686e30bce0bbc0b38b3d0df6095c12e88d7119a235446989b50f022a1c43f819d18ce0c1c47f889b005e249419583130e8e142c2a3854909d228bc3ab85f307020322010c009003602544bd800503ee0bbc0b3800f0bee19ec03180210c6e191431e8957124a07443cf8ac511ae235412a89b510fe1adc51784090095018e37188971136038c1a18872804325ec00d81f7000a0254004802112c20744049844312ae179c37d88d7119a26d45438c67005e0cac0388dfe804302540e88005003613bc22580950012045a007c02d12ad002600d809512f600140fb80090bc62d5c47f80090d1a0254378800503ee006c4bd80230ec6003c37185fd004225840498845095617e46c089f507fa10440cc850700c61c4c4e881e10b821cf2010c00f00420cac092400f85de059c007842102d22582010c6e305de059c27785e3129e1bcc18388d511a621fc42185470e121d52007c5790bc61904177816709de2eec4a78b3b119623540d581ad139621fc4948c430a8e1dac09c87708013006c04a897b000a07dc4c0809107521bc417781670a062584004867b011a003c01088ff12d6377437b825d11ae26d43c08c67060e226c4928313013a32bc15180d100f2222a010c0e501c60082004c50312c20bbc0b385d9075205a4004409192f6006c0fb8005012a260430783a905de059c01180c112c213bc05586450c7a0244371889703a224943b38aa50d5a0c4c06640c18046183c04988450ef612ac6c089f507fa2bfc0cc850703c200f4215853d072a16cc2e240ab80462604307816709de02ac371867b112e074406040cd84ae09745a740c18dee2a8c46a8c6710fe0c1c0178a2306561b6a048c4ef0bb21bcc46688d510fe152c598840906ee0242055c5d90de6233446a8b1b10fe0ddc2a584090121025600281f7003625ec0608119130a025412f864101562584177816711fe255c2f288c10826074c45888bd11760c1c4da887f1aca15246e6850b143a226c0e48103044a25aa04ac0950a42258204ac25f0c8202544ab40c983560ecc5b280d0818303042818961130a329c69040c18a722612055c44b0a7602562f28bf081230f5c3a883d0811f2b642d9404593ca2d22003c7b9019d00160fb801b12f6001437880ab1302251400388ff0b1e03640b6808f12ae01144928a1f01c600842ec800980122702010c6e7004101160b6823f0122235c46689b5150e0d6c1af82e7158e0814022408f82da179c01686fb11ae23344da8a87011e0d6c18380f301230a5c01782fd01f22b02047c09505ce2b1c14981a908860242010c897113600840ca400f887e12441d8848108d1001e002801b128a02ac4c081f712f6001c00789571342023c01683a304c62492007c023001e))) (q (q (ReplayFast.packedGroup 6 0x1eec1178287058d00d64bd837d0bb215e43ad8043007a00ec0c9842d0ee60c1c01f8591006a18f42858b11031100fe002897b110a22343f8877d11c21b24625403592f617642bc80050e22164454c86370c8a18f40d58201021e2c0432e8239032d0056353875b04f6047c03d872b0c1e0f7431b877306e600fc5488a8f02a616f404b80150352032c3d88af6805325ec2ec85790896001438880bb0eb60b0c141831f0df20294465896b144227a421c810d084e071405684970cba1eb42b54023801e0014023894511fe064401181db12c1008e002800f008e251447f8119000a1d6c2dd89330e2206444bd84e7016e09ec4cf830104162d4c01185f700520e8c32d8347029e052c0a385710846021c07f80750da222e2014c49b086215bc2958101010e111c5a54023816e082c4ab85e70eb616ec499899f124a0a0c2bc802312d610dc3e08610804702dc10583a512ae0df42f3875b0b7624cc4cf8925050609ec5a984e70322126c218857514fe15bc204842d07ce14ac0208023110a22343f1882302b9008e126824904a20df452e8a990c6e06a431a8bbd01aa0a42007c981006a02ec011802902321bc400e804d001e2584492899b1156023432c8e02801f01340b0800512f615e42ec86f311962354469887f1b1e25844928e071266013c0078956809f110c002897b0bb21bcc46a887f119a2a1c50e808d07ba0a4413381a912d62a646aa8a10809b0014161823f11961f8c3f889611c0e1ea4499871105060c7c1148adc806f1c4420f4035804604644b08035003900b62218001005a25aa01ac00511fe267c0498925088600044b58495126a38da011c97b023200a4011807b0eca013401b82c3006a255c4cd8924806b0464011800512f600a401b82c302c213bc03d84850eca02ec026844b0de2176437988cb119a23544e589b1001221fc5f78c110e02151c21a850b006a246c26083a502e2252a01ac925006a26a44b54035800a25ec0218b91180219a43fb402391fe013401481191312267c13d800512f6249401a800112ae25ac01189db093e028a026c0050896047201bc07b02c204d201ac4ef0f3e12b4466402b91960e8400d402998360074180828e803b00140238944803728843f1831f0b422b742388440801f28a40ce800f000a1c444bd882b0c921f1c4f4400f8cd20312004c4ed0c8a02ba003c1b104de0bfc27a8375065a0ad40a0805900ba02f431581f4800b001c1658004800f25ec014898100c6007c01b8005001e006c0048641038223fc4928161058608fc46588cd11aa234c3f18a8710fe210c4c7861d000e255c209804b046e1a4c0158b091266313c3b88a390af60682003c641047e234c421861d02c2235443f898f05860ea40038961003a025c04e827712d5001e11f88d31086235443f88cd150e26c446b878111961f8c161816109de01ec16a800718221ee406981ab035a00d2014c04d0009002601b8005001e25ec031801b0052260400f8008805b125439b40098c8200244b08093005a255c20986f3119a234c5438843046e1a4c148802b835216642f98593070200aa016c5fd010238e413480508013070449286410dc613bc37988cb11ae233446a87e310aa1f6c4d88a87095a2c6c43f895706ee0e141c18c430f3625ac1d68bb100120cac19680b905ea0b840a480728013255c01185fd0f5224cc00481a903be0a2a014c005001e1c6433d85f704f600b41fd86bb01ae01940308b03005100de002800f038225ec031801b006e1c644c0801f009e241400cc30111fe0fc418082c3047e232c46b88cd11aa234c3f1878113622a1c43f88430032001a031c00500e2003c4068984809f1674002404d801e1b8c00d87190cf617dc13d86b507f60e5422484c701ae1cf42c3803b17aa14ca00ec6fb119a2a1c46b87811626034403c801d076e1e142be8768800f190430e8d910fbe16642c9807d0afa001c603823b047a265a003cb65008a001c155812b089e04e42a3402f8cf6255c13d8242805715f433a4029801e1b8c002801b0e3217dc33d827b053e0fec12186b506e610bc2248395066e14644de873d08fe14ca007c04d12f600ac002801b001e260401480218c8217642bc88ff02c200845dd8b3b0826004c46588d511a606a40d587f110fe210c0ce8b0919f6012c30e86930d3608dc3d489330cbe07e45808a390272065a014c01b009a25ec002802b001e2604013c3010c822cec00cc1a903f5003e38c803711fe0064492800f0135006613d85d90e321bc4373833305720aec0718373027e0104032802701f618dc00c402792ae00bc4b0895104ce12fa00cc5d90b7a149c0d4865d15ee27343fb400f8e3200dc2ec88ff04f60584346829705860a0c37c88cb11ae23343c08a87001e258400c8637004e255c048896b087e00a427284e9105e188c54c40298bb215e4009863d0c8a0b0c37c88d70f7e0bb40b08b350bb215e400982c30df2235443f88d70f02232c14681ff0051009e221804e8033176416186f911aa21fc4668a8711ae1e0446587e311a609ec0b087190de215e45378591035206ac0d68377004e255c0ce802909ca018c25f843f08d601dc06980190155018e2368ce300ee32bc4b540298fc60584031876b0cba023c0218415056a0252013c60f03c60054157400f8586176437c88cb0fc6) (ReplayFast.packedGroup 6 0x2036c6c7000101a62f8800080cb182c00040638b06000202fc00507110176428800080b7275c00040598496000202ac2330001014e4d7800080a322dc000404f88ca0002026cd7b0001011e2458000808b2774000404388c2000201fca53000100ee2d38000806b1804000402d8c9e0002015c5a90001009e2d5800080471614000402185f2000200fc603000100760da800080370e3c00040198c12000200ac6050001004e4f880008023289c00040058b160006002800112c100162258004800300041ae400f974e002e29a8482800b001405080010ad1002662f89a8800300041d4800f000a00d4346801f12f6190400e80130de6232c466801114422a1c004800b12c2381c4998711002a249444d81c70dd60d3418386d30e5a1cbc32e850b069e172a00ac9330fc623fc161831f013e12ba005c00b06020992004c005006a003c346801f00021bcc4658a21003a00244b08e071266303c011800f000a1a3401a801f12f61bcc46988430c82104c34986610c3a006446a887f1b12067451c4013803a00041d4800f006a1a3400f897b0c82006c00a801312c1005600a800b035201fa00dc01d00020ea400280350012267c4b08925012600b200cc00f000a00d4346801f009a25ea008c8d31086233454388cb1396003c00280350d1a007c4bd86410fd5002e13586f28003002c00e800112ae2494398803b12f615e4002800f0cc600d4346801f0c822e2c46588cd11a62cec4e58a87108606ac5eb85910d2a1a4c60381bf0706098441e400b803a00040078005006a1a3400f89570016258470389330e220a0c18f830b11fe0b0c05286f5122200ac4b5400b92ae00740008005001e00d4346801f12f6190428b88ff05862e2c00888cb11a617f442a8843003225ac04e800b0042009a00cc8cb006a23fc16180050742006400d81a9161224ca013c2c30f420e5c33640218a3a1ca45cc83230d2a09845ec4019919a2a1c4658a21001e001401a868d003e25ec320859313a615dc0224001800a011c01a800f12f600044a28957124a1cc44cf8021004d00060028047001e00d4346801f12f61bc43208001003a255c390896b007e23fc11f82c31196235c46a88d300aa288404c887f10860e8430e8019003605844998d8f131e0c3468e8235060e301c25c8ab8807f001401a800112d6003c34686f10e4217e409e803f126606a4021404d8cce301a004c00f000a1a3401a801f082625ec320879f11a6210c3498661119a00540298009035606b44d3403b800a00d44bd800f0d1a007c37988d31086233454386410cc615e459d869500761a4a022c497088e0f22008c035001e00144bd8b8b11a6210c4668a8711ae1e0446589cb0fc61a3400f86410cc615e459d8011132a1a543498591035609841f5841b1962011441c83250ba1010e002800f0cc600d4346801f0de225ec3208711063e041460681b904aa03ba01fc00f000a00d4346801f12f6190453783451986096413088851112272c51088b517ae2b5c14d840f19c100d64c28035007e010c2528950808725ec0078985000a017c4a2803f0eb2203404588ff09c6258402180bf12d5010e01a8956807f2614002803512f6003c320803f12ae1794021804d101a17ec179873512490136002805f128a00d44c2803f12ae003c4bd86411a360dac458843f09261b7c5e18e071929010e02f894512ae104c38e81af07460dac70388ff12d624cc2898711141631ec0dc865d102500fe01a896112ae0014007898500be251401a897b082600fc3d3808512d6128447f8a751b5d00fe4bd800f0c820904002403d8e221fd417682d303d607946ca80eb01da239445a82070d36098427982d0806b2614002805f128a087c002805f128a00d44c284a90e3a016c6a28d071c0e25ac47f850f124900d64c2800500be251410f8005130a00d402f8945096a35144b088ff145a25aa01dc591035a098420e403790b2080c512824f0d1100d6002805f1b5e2512011c301143900561be8bc90de5004e2538088801f26040078005008e251413d801512c2004c2fb8023124a1a9c221889b0e4a07541b181cb05120e4a011c00f000a011c4a2801312f6046400a8961006a255c2f380dd1266008c1618283063e01a4052882912d5004e0078005008e251400a8961006a255c011811901ba1d6c13d811f0f5224cc05d897b0af217640098037124a110c59f896b073200ec0bf8aeb0326070c54881a5004a025c03581d912a206a42af8567078e281c4318377021e2a6432e816a8077003c353875b04f6047c002837317460cc4197842d022a00ec29b8571015213fc22f8363006603c4148403b800a0f941ca868b021d00de38882c305060c7c37c80a511961fc401b84b71b2a134c0414035801e1d6c0028427038a1cac07384a3072a189414e856b071605fc3e18536802b003c0028047128a03743ad827b023e1ea4499802301760464378844b002a17dc0148035124a1a9c44d81c70e4a22ac1b2836300da00c453f80b5097900d64bd895706fa179c03d80bb000a1bc416186f9109603d446582010bfd00a606e827b0eb6109c1fb81c50e56266c1b980a70cfa15c40a78346802b003c0028047128a1d6c13d811f004601ec08c80dd12661c443d4897b0af217640148925002a255c009803513522e8c4b587730cd6)) (q (ReplayFast.packedGroup 6 0x1c47f800506661b9c3a580031b5e0aec15c8021012e06e4007898112d6177c1cc85ad109200444b0800900f610dc5cc89df176230cc42d837f09d62dac4208216801300240038daf130a1e3c602400980161d644c2400591fe004400680010016001c1658005003a00e46d7805b1302255c4b08089126601dc33185df130a1c44379893b05d2232c46688d3142e0c8446d89b11086068c61884d500110036005800c801f0004294813b0e861bfc12786868007002c001400d8eb60052005c00b000e1b9c19982bb00d6016a005c00b133e001a005c007000a005c378800b180a23fc0078daf148214c2005c001002e1bc400382cb000a0e941a489571b7623fc0078413001a002c4d889611b5e1e3c277807b0e02115c43e8377108600744918026802f261400b8015130200042ee8daf000a23fc4ab84130022258437980fd0e010056002801d0106013413d801f00b2005435d80610049005e00080070042005c514896a802f001c01f836704cd000e3468002800f005c0038071000a010c4c24017802624940008007002e008400d868d11fe00143a583a5003a006406d85290dca00b401483d900460f8c3128391005500a600080070dca00141d28028805b000400386e50a521d2c00283a501ee00a636a829100d6123200cc001007224cc2ee82c3000a25ac1cc809d1aa206e406183070052197400c8d6c805300743a587430a1614b423e8a8b10be07641b9878113cd006e0018980802f23fc000801b0bba0b0c37d88d50042104c00b887f11961f8c50b8007007224cc62782cb034636bc0b0804b131e28dc1cd401b8002001c00289810e32024c026827b03ba19fc6ef4003800a024c13d80590006357c3b940038e3209ec02c801b06ca000a00dc00515e20a3a003c007003600144c2808b0d9a003a00dc0070036249401c80bb00020bc45338932800f2494014801d000e02244c24007807224cc00d800711d6239c3df88430002006c01480211a36198c2ef84130d3200144c288ff00fa003c2cf847714d208344b0857f1b5d00a6492801b0002177447f803905861bec49988cb1442001a00dc013124a006c08c4021800a255a00dc001000a26044ab88ff0bc200e402682c3126606e45a08dbc802b0054000400f80020dac08c400b8dc2325c21f849308ee002c00784df009d00660008957193225aa001c27b0e96001415a842d011e1aec00181cc8013002451b400d8002177c43c88b311c6000433180490826346c34c86650c8618ec1308ce114722ae40958cfa801330dc29f4005801a087c009801b11fe261400c801d18be0014161802912490016000801b0032007462f82b5007224cc14882cb130a00142ee88ff002225846d7807b001a1bec46588cd142e1f8c42a89b103460084373800901c60aec4b58041012e10dc09386c315d1008647f896100f62494627806f00d600844b5843700ad008624b85290dca121a002c005003700044c288ff002225846d7807b001a006400e80390036260449982910cc6177438886f31276232c4668307063e272c4d88925008a07b40dc806b056d00164c0800d0e5600c4002401b800201b402681c5002b093c3454005801a109c002874b1b5e04c43958aeb005a00cc2b883ef0e9d003601084b51b5e23fc006896100f613bc0b08021002a3514167848512d50036010801505e612a400d8015001a0f4c6908ba516f100860098daf11fe0584010896b130a006400e8c5f0522004403b896109de2ec4429884d0f0221ec0fe8925142200a607186e71b4d00864c288ff08de36bc00489250042017c4b04009803200740044021811a01fa003cdc30001001601a80208003001c0008011000a1154326400580021b742fd801100c61c0c3838029005e00a400085fb0dba1c1c3818085001a00444c0800512c213bc47f895700f6058453688791362115c1bb801d00b900a600e8028805f37142e485ed07c618940294029800217ec36e8028800b00042fd801100c600bc22a8004805f00446d7864c8053017404083bf0e0d000600086eb038e271c02d40078022018c0348005803a0142000c985005e0014008800100261932000c06500d2018c00e803b07fe01543a580070002317c03a84c8800b00bc008804700ce24940088961003a018c034803b06ee019431b8039007e00a449982ff13020a0c18f800502461bcc4658a170fe217bc01e4067802236bc0234029803a018c03480110052014202ac67b0bee181c033842700aa01cc1134075856a031a010c75b084e04cc01086bc80cf019c031867b0c0e01d422440678dc6018c33d8607025100be4c2802f002600de008864c805f00dc0098925007e0c040088961005e23fc27783a9070e019a017c02f000a2602023c155128900de01b8013029900de32986e900ca249437b88cb006e1ba403185f7008e0bec2228087126500de4c080370246255c209801d00f1021e38f86d880cb0074032403780c617f401b407980d2018c04340678dc6018c4c087190cf617dc03c844900ce1cf42e480910a5e0e8a049c01f1301021e03280870075001600280e0800303a400040918cae0002047c7bd000102260ad8000810f1264000408583e20002041c59b000100e601c80008103044c000407f8b4a000203ec005191901e61de800080eb0eec00040738bd6) (ReplayFast.packedGroup 0 0x13006e001c4cf80010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h62 h64 h73 h84 h90 h92 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1083,(R u101 Z1938 101),Z2685⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z3763,(R (R Z461 u9 9) u26 26),(R (R Z461 u9 9) u26 26)⟩,Z1232,Z2205,Z2843⟩,⟨⟨(R Z649 u69 69),Z3959,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u90 Z1538 90),Z2368,(R Z3099 u122 122)⟩,⟨⟨Z795,(R (R Z4163 u62 62) u126 126),Z795,Z795⟩,Z1728,(R u57 Z2503 57),Z3339⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3656,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1113,Z2049,(R u37 Z2719 37)⟩,⟨⟨(R (R Z514 u3 3) u9 9),Z3810,(R (R Z514 u3 3) u9 9),(R (R Z514 u3 3) u9 9)⟩,Z1352,Z2259,Z2888⟩,⟨⟨Z700,Z4044,Z700,Z700⟩,Z1569,(R Z2406 u39 39),Z3211⟩,⟨(R u1 Z827 1),Z1799,Z2583,Z3420⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3699,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u71 Z1161 71),(R u121 Z2096 121),Z2766⟩,⟨⟨Z549,Z3835,Z549,Z549⟩,Z1401,Z2275,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z739 71),Z4075,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1597,Z2450,Z3260⟩,⟨(R (R Z940 u3 3) u20 20),Z1848,Z2633,Z3467⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3733,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1198,Z2158,Z2808⟩,⟨⟨(R Z595 u92 92),Z3881,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1496 u89 89),(R u101 Z2317 101),(R u121 Z3029 121)⟩,⟨⟨Z771,(R (R Z4138 u62 62) u126 126),Z771,Z771⟩,(R Z1632 u64 64),Z2475,(R Z3314 u126 126)⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1891 101),Z2655,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1089,Z2011,(R u84 Z2689 84)⟩,⟨⟨(R u73 Z470 73),Z3778,(R u73 Z470 73),(R u73 Z470 73)⟩,(R u90 Z1331 90),Z2220,(R Z2856 u103 103)⟩,⟨⟨Z663,Z3965,Z663,Z663⟩,Z1554,(R Z2380 u126 126),(R (R Z3104 u92 92) u122 122)⟩,⟨Z799,(R Z1735 u33 33),(R (R Z2537 u81 81) u97 97),Z3357⟩⟩,⟨⟨⟨Z264,Z3663,Z264,Z264⟩,Z1123,Z2055,(R u101 Z2734 101)⟩,⟨⟨(R u73 Z522 73),Z3821,(R u73 Z522 73),(R u73 Z522 73)⟩,(R Z1363 u59 59),Z2263,Z2896⟩,⟨⟨(R u7 Z710 7),Z4050,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1581,Z2414,Z3231⟩,⟨Z864,Z1818,(R Z2592 u122 122),Z3428⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3707,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1169 71),(R u121 (R u73 Z2109 73) 121),(R Z2778 u62 62)⟩,⟨⟨Z563,Z3854,Z563,Z563⟩,Z1447,(R u37 Z2284 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z746 71),Z4105,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R (R Z2460 u44 44) u64 64),Z3295⟩,⟨(R (R Z969 u67 67) u81 81),Z1859,Z2641,Z3479⟩⟩,⟨⟨⟨Z386,Z3745,Z386,Z386⟩,(R u84 Z1213 84),(R Z2167 u122 122),Z2817⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,Z1502,Z2333,(R u121 Z3039 121)⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,Z1646,Z2481,Z3319⟩,⟨Z1028,Z1905,Z2664,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1094,Z2026,(R u84 Z2693 84)⟩,⟨⟨Z479,Z3784,Z479,Z479⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2251,Z2869⟩,⟨⟨Z675,Z3976,Z675,Z675⟩,Z1558,Z2386,(R u57 Z3118 57)⟩,⟨Z803,(R (R Z1760 u66 66) u97 97),(R Z2562 u58 58),Z3382⟩⟩,⟨⟨⟨Z288,Z3670,Z288,Z288⟩,(R u7 Z1132 7),(R Z2060 u103 103),(R u101 Z2742 101)⟩,⟨⟨Z529,Z3826,Z529,Z529⟩,(R Z1367 u59 59),Z2267,Z2901⟩,⟨⟨(R u7 Z719 7),Z4061,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1585,Z2427,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u90 (R u84 Z901 84) 90),Z1824,Z2600,Z3436⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3713,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),(R (R Z2138 u44 44) u58 58),Z2792⟩,⟨⟨(R Z571 u44 44),Z3861,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1468,(R u37 Z2291 37),(R u121 Z2937 121)⟩,⟨⟨Z754,Z4109,Z754,Z754⟩,Z1614,Z2464,Z3299⟩,⟨(R u84 Z1002 84),Z1867,Z2645,Z3501⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z3754,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R u84 Z1220 84),Z2183,(R Z2829 u39 39)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z3944,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,(R (R Z1523 u26 26) u62 62),Z2344,Z3052⟩,⟨⟨Z780,(R (R Z4151 u62 62) u126 126),Z780,Z780⟩,(R Z1655 u92 92),Z2485,Z3325⟩,⟨(R Z1049 u5 5),(R u37 Z1910 37),(R u84 Z2677 84),Z3589⟩⟩⟩,⟨⟨⟨⟨Z159,Z3651,Z159,Z159⟩,Z1100,Z2031,(R u37 Z2710 37)⟩,⟨⟨Z499,Z3791,Z499,Z499⟩,Z1344,Z2255,(R Z2884 u64 64)⟩,⟨⟨Z681,(R (R Z4015 u62 62) u126 126),Z681,Z681⟩,Z1563,Z2394,(R u121 Z3143 121)⟩,⟨Z808,Z1773,(R Z2567 u58 58),Z3388⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3690,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z2754⟩,⟨⟨(R Z544 u67 67),Z3830,(R Z544 u67 67),(R Z544 u67 67)⟩,(R (R Z1389 u89 89) u92 92),Z2271,Z2909⟩,⟨⟨(R u7 Z725 7),Z4071,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1590,Z2435,Z3251⟩,⟨Z917,(R Z1842 u44 44),(R Z2616 u59 59),Z3446⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3719,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1186,Z2144,(R Z2804 u126 126)⟩,⟨⟨Z581,Z3866,Z581,Z581⟩,Z1472,(R u101 Z2307 101),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z765,Z4132,Z765,Z765⟩,(R Z1628 u64 64),Z2471,Z3309⟩,⟨(R (R u84 Z1017 84) u92 92),(R u37 Z1875 37),Z2649,Z3528⟩⟩,⟨⟨⟨Z451,Z3759,Z451,Z451⟩,(R u84 Z1225 84),(R (R Z2193 u44 44) u59 59),Z2834⟩,⟨⟨(R u73 Z631 73),Z3952,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1529,Z2356,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z788,Z4155,Z788,Z788⟩,Z1723,(R u57 Z2490 57),Z3331⟩,⟨Z1077,(R u101 Z1933 101),Z2681,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z3616,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33)⟩,Z1085,(R u101 Z1939 101),(R u84 Z2686 84)⟩,⟨⟨(R (R Z464 u9 9) u26 26),Z3764,(R (R Z464 u9 9) u26 26),(R (R Z464 u9 9) u26 26)⟩,(R u57 Z1248 57),Z2217,Z2847⟩,⟨⟨Z652,Z3961,Z652,Z652⟩,(R u90 Z1543 90),Z2370,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z796,Z4164,Z796,Z796⟩,Z1729,(R u121 Z2516 121),Z3351⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3658,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1117,Z2051,Z2722⟩,⟨⟨(R (R Z515 u3 3) u9 9),Z3816,(R (R Z515 u3 3) u9 9),(R (R Z515 u3 3) u9 9)⟩,Z1353,Z2260,Z2889⟩,⟨⟨Z701,Z4046,Z701,Z701⟩,Z1571,(R Z2408 u39 39),Z3225⟩,⟨(R u1 Z828 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2588 u122 122),Z3424⟩⟩,⟨⟨⟨Z334,Z3701,Z334,Z334⟩,(R u71 Z1163 71),(R u121 (R u73 Z2100 73) 121),Z2769⟩,⟨⟨Z552,Z3837,Z552,Z552⟩,Z1404,Z2276,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z740 71),Z4076,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1598,(R (R Z2456 u44 44) u64 64),Z3261⟩,⟨(R u84 Z948 84),Z1853,Z2638,Z3469⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3741,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,Z2161,Z2811⟩,⟨⟨(R Z596 u92 92),Z3882,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1498 u89 89),Z2325,(R u121 Z3036 121)⟩,⟨⟨Z772,Z4140,Z772,Z772⟩,Z1634,Z2476,(R Z3316 u126 126)⟩,⟨(R (R u84 Z1022 84) u92 92),(R u101 Z1892 101),Z2658,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1091,Z2022,Z2690⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z3780,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2221,(R Z2858 u103 103)⟩,⟨⟨Z665,Z3972,Z665,Z665⟩,Z1555,Z2382,Z3105⟩,⟨Z800,Z1749,Z2541,Z3359⟩⟩,⟨⟨⟨Z267,Z3665,Z267,Z267⟩,Z1124,Z2056,(R u101 Z2736 101)⟩,⟨⟨(R u73 Z523 73),Z3823,(R u73 Z523 73),(R u73 Z523 73)⟩,(R Z1364 u59 59),Z2264,Z2897⟩,⟨⟨(R u7 Z713 7),Z4053,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1582,Z2415,(R (R Z3232 u59 59) u64 64)⟩,⟨Z871,Z1819,(R Z2593 u122 122),Z3432⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3708,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),Z2117,Z2780⟩,⟨⟨(R Z568 u44 44),Z3858,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1458,(R u37 Z2285 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z748 71),Z4106,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1608,(R (R Z2461 u44 44) u64 64),Z3296⟩,⟨(R u84 Z997 84),Z1860,Z2642,Z3486⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z3746,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,(R u84 Z1215 84),(R Z2168 u122 122),Z2819⟩,⟨⟨Z602,Z3886,Z602,Z602⟩,Z1503,Z2336,(R u121 Z3040 121)⟩,⟨⟨Z776,(R (R Z4145 u62 62) u126 126),Z776,Z776⟩,Z1648,Z2482,Z3321⟩,⟨Z1032,(R u37 Z1906 37),Z2674,Z3578⟩⟩⟩,⟨⟨⟨⟨Z61,Z3642,Z61,Z61⟩,Z1095,Z2028,Z2694⟩,⟨⟨(R u90 Z482 90),Z3786,(R u90 Z482 90),(R u90 Z482 90)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2252,(R Z2880 u64 64)⟩,⟨⟨Z676,(R (R Z3978 u62 62) u126 126),Z676,Z676⟩,Z1559,Z2388,(R u57 Z3123 57)⟩,⟨Z804,(R (R Z1761 u66 66) u97 97),(R Z2563 u58 58),Z3384⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3674,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u7 Z1135 7),(R Z2061 u103 103),(R u101 Z2745 101)⟩,⟨⟨(R u73 Z531 73),Z3827,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1385,Z2268,Z2906⟩,⟨⟨(R u7 Z720 7),(R (R Z4063 u62 62) u126 126),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1586,(R Z2430 u103 103),(R Z3237 u59 59)⟩,⟨(R u84 Z903 84),Z1831,Z2606,Z3437⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3715,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1177,(R (R Z2140 u44 44) u58 58),Z2795⟩,⟨⟨(R Z572 u44 44),Z3862,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1469,(R u37 Z2294 37),(R u121 Z2939 121)⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,Z1620,Z2465,Z3300⟩,⟨(R u84 Z1003 84),Z1868,Z2646,Z3505⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z3756,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R u84 Z1221 84),Z2188,(R Z2830 u39 39)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z3945,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,(R (R Z1525 u26 26) u62 62),Z2347,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z783,Z4152,Z783,Z783⟩,(R Z1657 u92 92),Z2486,Z3326⟩,⟨(R (R Z1072 u69 69) u81 81),(R u37 Z1913 37),Z2678,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u3 3) u20 20),Z3652,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1101,(R Z2033 u39 39),(R u37 Z2712 37)⟩,⟨⟨Z500,Z3792,Z500,Z500⟩,Z1346,Z2256,(R Z2885 u64 64)⟩,⟨⟨Z694,Z4038,Z694,Z694⟩,Z1564,Z2395,(R u121 Z3144 121)⟩,⟨(R u1 Z814 1),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2570,Z3390⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3691,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),(R u57 Z2076 57),Z2757⟩,⟨⟨Z546,Z3831,Z546,Z546⟩,(R (R Z1390 u89 89) u92 92),Z2272,Z2910⟩,⟨⟨Z728,Z4072,Z728,Z728⟩,Z1591,Z2437,Z3257⟩,⟨Z932,(R Z1843 u44 44),(R Z2618 u59 59),Z3449⟩⟩,⟨⟨⟨(R u71 Z363 71),Z3721,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1191,Z2145,(R Z2805 u126 126)⟩,⟨⟨Z583,Z3868,Z583,Z583⟩,Z1477,(R u101 Z2310 101),(R u121 Z3026 121)⟩,⟨⟨Z768,Z4133,Z768,Z768⟩,(R Z1629 u64 64),Z2472,Z3310⟩,⟨(R (R u84 Z1018 84) u92 92),(R u37 Z1876 37),Z2650,Z3534⟩⟩,⟨⟨⟨Z453,Z3760,Z453,Z453⟩,(R u84 Z1226 84),(R (R Z2194 u44 44) u59 59),Z2837⟩,⟨⟨Z635,Z3956,Z635,Z635⟩,(R u90 Z1531 90),Z2359,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z790,(R (R Z4156 u62 62) u126 126),Z790,Z790⟩,Z1724,(R u57 Z2493 57),Z3333⟩,⟨Z1078,(R u101 Z1934 101),(R u84 Z2682 84),Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3617,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1087,(R u101 Z1940 101),Z2687⟩,⟨⟨(R u73 Z467 73),Z3775,(R u73 Z467 73),(R u73 Z467 73)⟩,(R u57 Z1250 57),Z2218,Z2850⟩,⟨⟨Z653,Z3963,Z653,Z653⟩,(R Z1550 u126 126),Z2373,(R (R Z3101 u92 92) u122 122)⟩,⟨⟨Z797,(R (R Z4165 u62 62) u126 126),Z797,Z797⟩,Z1732,(R u121 Z2519 121),Z3352⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3660,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1120,Z2052,(R u101 Z2729 101)⟩,⟨⟨(R (R Z519 u3 3) u9 9),Z3818,(R (R Z519 u3 3) u9 9),(R (R Z519 u3 3) u9 9)⟩,Z1355,Z2261,Z2890⟩,⟨⟨Z704,(R (R Z4048 u62 62) u126 126),Z704,Z704⟩,Z1572,Z2409,Z3226⟩,⟨(R u1 Z830 1),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2589 u122 122),Z3425⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3704,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1165 71),(R u121 Z2102 121),Z2772⟩,⟨⟨Z554,Z3840,Z554,Z554⟩,Z1413,(R u37 Z2278 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z742 71),(R (R Z4077 u62 62) u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1603,(R Z2457 u44 44),Z3262⟩,⟨(R u84 Z950 84),Z1857,Z2639,Z3472⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3742,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1203 u20 20),(R Z2164 u122 122),Z2813⟩,⟨⟨(R Z597 u92 92),Z3883,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1499 u89 89),Z2329,(R u121 Z3037 121)⟩,⟨⟨Z773,Z4141,Z773,Z773⟩,Z1635,Z2477,Z3317⟩,⟨Z1025,(R u101 Z1901 101),Z2659,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1092,Z2023,(R u84 Z2691 84)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z3782,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),Z2222,Z2859⟩,⟨⟨Z670,Z3973,Z670,Z670⟩,Z1556,Z2383,(R u57 Z3116 57)⟩,⟨Z801,Z1750,Z2544,Z3372⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3666,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,Z2057,(R u101 Z2738 101)⟩,⟨⟨Z525,Z3824,Z525,Z525⟩,(R Z1365 u59 59),Z2265,Z2899⟩,⟨⟨(R u7 Z714 7),Z4057,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1583,Z2418,(R (R Z3233 u59 59) u64 64)⟩,⟨Z883,Z1821,Z2594,Z3433⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3710,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),Z2126,Z2783⟩,⟨⟨(R Z569 u44 44),Z3859,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1461,(R u37 Z2287 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z749 71),Z4107,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1609,Z2462,Z3297⟩,⟨(R u84 Z999 84),Z1862,Z2643,Z3495⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z3750,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1217,(R Z2169 u122 122),Z2821⟩,⟨⟨Z609,Z3939,Z609,Z609⟩,Z1508,Z2340,(R u121 Z3041 121)⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,(R Z1653 u92 92),Z2483,Z3322⟩,⟨Z1041,(R u37 Z1907 37),Z2675,Z3579⟩⟩⟩,⟨⟨⟨⟨Z141,Z3644,Z141,Z141⟩,Z1097,Z2029,Z2700⟩,⟨⟨(R u90 Z485 90),Z3787,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2253,(R Z2881 u64 64)⟩,⟨⟨Z677,Z4009,Z677,Z677⟩,Z1560,Z2389,(R u57 Z3124 57)⟩,⟨Z805,(R (R Z1763 u66 66) u97 97),(R Z2565 u58 58),Z3385⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3675,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1137 7),Z2064,Z2748⟩,⟨⟨(R u73 Z535 73),Z3828,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1386,Z2269,Z2907⟩,⟨⟨(R u7 Z722 7),Z4067,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1588,(R Z2432 u103 103),Z3246⟩,⟨(R u90 (R u84 Z905 84) 90),Z1837,Z2613,Z3439⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3716,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,(R (R Z2141 u44 44) u58 58),(R Z2801 u126 126)⟩,⟨⟨Z574,Z3863,Z574,Z574⟩,Z1470,Z2299,(R u121 Z2940 121)⟩,⟨⟨Z761,Z4111,Z761,Z761⟩,Z1623,Z2466,Z3307⟩,⟨(R u84 Z1006 84),Z1869,Z2647,Z3506⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z3757,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1222,(R (R Z2191 u44 44) u59 59),(R Z2832 u39 39)⟩,⟨⟨(R u73 Z626 73),Z3948,(R u73 Z626 73),(R u73 Z626 73)⟩,(R u90 Z1527 90),(R Z2353 u62 62),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z785,Z4153,Z785,Z785⟩,(R Z1658 u92 92),Z2487,Z3327⟩,⟨(R (R Z1075 u69 69) u81 81),Z1931,Z2679,Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u20 20),Z3653,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1102,(R Z2034 u39 39),(R u37 Z2714 37)⟩,⟨⟨Z503,Z3801,Z503,Z503⟩,Z1347,Z2257,Z2886⟩,⟨⟨Z696,Z4041,Z696,Z696⟩,Z1565,Z2401,(R u121 Z3149 121)⟩,⟨(R u1 Z823 1),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2573,Z3397⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3694,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),(R (R Z2086 u9 9) u33 33),Z2760⟩,⟨⟨Z547,Z3832,Z547,Z547⟩,(R (R Z1391 u89 89) u92 92),Z2273,Z2911⟩,⟨⟨(R u71 Z733 71),Z4073,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1592,Z2439,Z3258⟩,⟨Z935,(R Z1844 u44 44),(R Z2619 u59 59),Z3452⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3722,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,Z2154,Z2806⟩,⟨⟨Z590,Z3875,Z590,Z590⟩,(R Z1494 u89 89),(R u101 Z2311 101),(R u121 Z3027 121)⟩,⟨⟨Z769,Z4134,Z769,Z769⟩,(R Z1630 u64 64),Z2473,(R Z3311 u126 126)⟩,⟨(R u84 Z1019 84),(R u37 Z1885 37),Z2652,Z3545⟩⟩,⟨⟨⟨Z455,Z3761,Z455,Z455⟩,(R u84 Z1227 84),(R (R Z2195 u44 44) u59 59),Z2839⟩,⟨⟨(R u73 Z637 73),Z3957,(R u73 Z637 73),(R u73 Z637 73)⟩,(R u90 Z1532 90),Z2362,Z3084⟩,⟨⟨Z791,Z4158,Z791,Z791⟩,Z1726,(R u57 Z2497 57),Z3337⟩,⟨Z1080,(R u101 Z1936 101),(R u84 Z2683 84),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3618,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1088,(R u101 Z1941 101),(R u84 Z2688 84)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z3776,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R u57 Z1253 57),Z2219,(R Z2855 u103 103)⟩,⟨⟨Z657,Z3964,Z657,Z657⟩,Z1553,(R Z2379 u126 126),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z798,(R (R Z4167 u62 62) u126 126),Z798,Z798⟩,(R Z1734 u33 33),(R u121 Z2525 121),Z3353⟩⟩,⟨⟨⟨Z261,Z3661,Z261,Z261⟩,Z1121,Z2054,(R u101 Z2732 101)⟩,⟨⟨(R u73 Z520 73),Z3820,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1358,Z2262,Z2893⟩,⟨⟨Z705,Z4049,Z705,Z705⟩,Z1580,Z2411,Z3227⟩,⟨Z833,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2591 u122 122),Z3427⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3706,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1167 71),(R u121 (R u73 Z2106 73) 121),(R Z2777 u62 62)⟩,⟨⟨Z557,Z3841,Z557,Z557⟩,(R (R Z1415 u20 20) u26 26),(R u37 Z2281 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z745 71),Z4078,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,(R (R Z2458 u44 44) u64 64),Z3263⟩,⟨(R u84 Z952 84),Z1858,Z2640,Z3477⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3743,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1205 u20 20),(R Z2166 u122 122),Z2815⟩,⟨⟨(R Z598 u92 92),Z3884,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1500,Z2330,(R u121 Z3038 121)⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1636,Z2479,Z3318⟩,⟨Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2661,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1093,Z2025,(R u84 Z2692 84)⟩,⟨⟨(R u90 Z478 90),Z3783,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),Z2250,Z2862⟩,⟨⟨Z673,Z3974,Z673,Z673⟩,Z1557,Z2385,(R u57 Z3117 57)⟩,⟨Z802,Z1752,Z2560,Z3373⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3668,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R Z2059 u103 103),(R u101 Z2740 101)⟩,⟨⟨Z526,Z3825,Z526,Z526⟩,(R Z1366 u59 59),Z2266,Z2900⟩,⟨⟨(R u7 Z716 7),Z4059,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1584,Z2420,(R (R Z3234 u59 59) u64 64)⟩,⟨(R (R Z885 u20 20) u26 26),Z1822,Z2597,Z3434⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3712,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),Z2135,Z2791⟩,⟨⟨(R Z570 u44 44),Z3860,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1462,(R u37 Z2290 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z751 71),Z4108,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1611,Z2463,Z3298⟩,⟨(R u84 Z1000 84),Z1865,Z2644,Z3500⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z3752,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R u84 Z1219 84),Z2170,Z2824⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z3943,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,Z1514,Z2342,Z3050⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,(R Z1654 u92 92),Z2484,Z3324⟩,⟨(R Z1046 u5 5),(R u37 Z1908 37),Z2676,Z3586⟩⟩⟩,⟨⟨⟨⟨Z156,Z3645,Z156,Z156⟩,Z1098,Z2030,(R u37 Z2703 37)⟩,⟨⟨Z493,Z3789,Z493,Z493⟩,Z1341,Z2254,Z2882⟩,⟨⟨Z678,Z4013,Z678,Z678⟩,Z1562,Z2392,(R u121 Z3142 121)⟩,⟨Z806,Z1765,(R Z2566 u58 58),Z3386⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3689,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1139 7),(R u57 Z2067 57),Z2753⟩,⟨⟨Z538,Z3829,Z538,Z538⟩,(R (R Z1388 u89 89) u92 92),Z2270,Z2908⟩,⟨⟨(R u7 Z723 7),Z4070,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1589,(R Z2434 u103 103),Z3247⟩,⟨(R u90 Z908 90),(R Z1839 u44 44),(R Z2615 u59 59),Z3443⟩⟩,⟨⟨⟨Z360,Z3718,Z360,Z360⟩,Z1184,(R (R Z2143 u44 44) u58 58),(R Z2803 u126 126)⟩,⟨⟨Z579,Z3864,Z579,Z579⟩,Z1471,(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨⟨Z764,(R (R Z4112 u62 62) u126 126),Z764,Z764⟩,Z1627,Z2468,Z3308⟩,⟨(R u84 Z1012 84),Z1870,Z2648,Z3519⟩⟩,⟨⟨⟨Z440,Z3758,Z440,Z440⟩,Z1223,(R Z2192 u44 44),Z2833⟩,⟨⟨Z628,Z3951,Z628,Z628⟩,Z1528,(R Z2354 u62 62),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z787,Z4154,Z787,Z787⟩,Z1712,Z2488,Z3328⟩,⟨Z1076,(R u101 Z1932 101),(R u84 Z2680 84),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z3654,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1103,(R Z2035 u39 39),(R u37 Z2716 37)⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,Z1349,Z2258,Z2887⟩,⟨⟨Z697,Z4042,Z697,Z697⟩,Z1566,(R Z2404 u39 39),(R u121 Z3150 121)⟩,⟨(R u1 Z825 1),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2579,Z3413⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3696,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1158 71),(R u121 Z2093 121),Z2765⟩,⟨⟨Z548,Z3833,Z548,Z548⟩,Z1400,Z2274,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z736 71),Z4074,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1594,Z2444,Z3259⟩,⟨(R (R Z938 u3 3) u20 20),Z1846,Z2627,Z3458⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3724,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1197,Z2156,Z2807⟩,⟨⟨(R Z593 u92 92),Z3880,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1495 u89 89),(R u101 Z2316 101),(R u121 Z3028 121)⟩,⟨⟨Z770,Z4136,Z770,Z770⟩,(R Z1631 u64 64),Z2474,(R Z3313 u126 126)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2653,Z3550⟩⟩,⟨⟨⟨Z458,Z3762,Z458,Z458⟩,Z1228,Z2203,Z2841⟩,⟨⟨(R u73 Z638 73),(R (R Z3958 u62 62) u126 126),(R u73 Z638 73),(R u73 Z638 73)⟩,(R u90 Z1537 90),Z2366,Z3095⟩,⟨⟨Z794,(R (R Z4160 u62 62) u126 126),Z794,Z794⟩,Z1727,(R u57 Z2499 57),Z3338⟩,⟨Z1082,(R u101 Z1937 101),Z2684,Z3614⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
