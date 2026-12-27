import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 85772107743256) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 6510288969) (lf 811059)) (node (lf 5436088337) (lf 62125695672337) (lf 12986944728738332016672) (lf 140203706269886)) (node (lf 102815008792731) (lf 12550750362) (lf 62129454227497) (lf 3424553)) (node (lf 93469629776035) (lf 128107668906183) (lf 132507057823949) (lf 3342685))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 32438613270563) (lf 136904298930377) (lf 1693419988264484952)) (node (lf 15944596496389) (lf 3959873587) (lf 6913024035) (lf 3162371)) (node (lf 990879889489084564) (lf 34638576148527) (lf 136904835915945) (lf 3408183)) (node (lf 88253503491431971867082756) (lf 6241755205) (lf 69826572574827) (lf 3359079))) (node (node (node (lf 92918464454789) (lf 131953610063926) (lf 92918464454789) (lf 92918464454789)) (lf 90673421184014633310388236) (lf 12839492372788972978204) (lf 8389615675)) (node (lf 1237015) (lf 11437512784544503578646) (lf 129757741613220) (lf 3227913)) (node (lf 14966595743) (lf 1613893) (lf 9150666052579047833768) (lf 3342661)) (node (lf 125905692565637) (lf 62128917192781) (lf 1080995317913796782) (lf 3441009))) (node (node (node (lf 95118293049477) (lf 138553498501216) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 8523620447) (lf 2089087)) (node (lf 10330573015638421454868) (lf 136901614297241) (lf 127558852591782) (lf 3522841)) (node (lf 88521357631641) (lf 179227241021511) (lf 62129722662989) (lf 3457357)) (node (lf 10847144912193109418018) (lf 1777861) (lf 141303419363565) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 102264782405656) (lf 1089541) (lf 1089541)) (lf 10920940892388331929608) (lf 5973286937) (lf 991351)) (node (lf 11879456905) (lf 97318524526761) (lf 141302345474257) (lf 141304358969585)) (node (lf 2214830107) (lf 3959791645) (lf 66528037642313) (lf 3195179)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 132507057627309) (lf 3440993))) (node (node (node (lf 1122313) (lf 131952670539816) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 1117015867454455960) (lf 141303956185273)) (node (lf 10182728842672787832836) (lf 3557187621) (lf 13134568226422340206660) (lf 3252619)) (node (lf 2214846487) (lf 69823216672815) (lf 132506789388457) (lf 3522871)) (node (lf 125905424130211) (lf 14027432133) (lf 69826438324327) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 125356808634426) (lf 110512261177481) (lf 110512261177481)) (lf 130303739076749) (lf 139103322218701) (lf 8255266875)) (node (lf 2080579607) (lf 105015777091735) (lf 61029942616103) (lf 3162383)) (node (lf 12819095703) (lf 1459221259950268420) (lf 7449960547) (lf 3375433)) (node (lf 8412526037914533249156) (lf 62127843385361) (lf 1974385) (lf 3539313))) (node (node (node (lf 253969) (lf 136354743648356) (lf 253969) (lf 253969)) (lf 12819226795) (lf 8523603999) (lf 14093884496544902529118)) (node (lf 84122774184073) (lf 136901614182553) (lf 62129454243941) (lf 3522845)) (node (lf 123705863938201) (lf 1646665) (lf 62129722466349) (lf 3244369)) (node (lf 100617059377319) (lf 1613973) (lf 141303419314353) (lf 3391869)))) (node (node (node (node (lf 4630618117) (lf 1277980) (lf 4630618117) (lf 4630618117)) (lf 101716168319113) (lf 66526963769369) (lf 8523800631)) (node (lf 14027202705) (lf 132503030833321) (lf 9445746397716005191840) (lf 141304224751841)) (node (lf 6241361941) (lf 8389042221) (lf 132506789404901) (lf 3244337)) (node (lf 24741763391493) (lf 876635) (lf 139104127393965) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 131952938975276) (lf 22541666230281) (lf 22541666230281)) (lf 129205167022243) (lf 12765696389844770185242) (lf 140754200363192)) (node (lf 99516071190661) (lf 12349513876) (lf 13134568226422339960868) (lf 3350935)) (node (lf 6375596059) (lf 105015911309487) (lf 136905372803273) (lf 3277119)) (node (lf 99517413531813) (lf 15906480325) (lf 132507192090855) (lf 3195245))) (node (node (node (lf 900812294652502148) (lf 1884262) (lf 900812294652502148) (lf 900812294652502148)) (lf 1062944631225090188) (lf 14832738461) (lf 8389501021)) (node (lf 100615985504407) (lf 104465954168982) (lf 108203214782563847118798886) (lf 3293455)) (node (lf 18144022470681) (lf 13490495621) (lf 16040943787) (lf 3490121)) (node (lf 56627600613411) (lf 132505178579145) (lf 62129722499121) (lf 3252619))) (node (node (node (lf 1433759) (lf 138553901154406) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 1843297) (lf 14093884494345342271550)) (node (lf 7969714099905612644488) (lf 1116994424628641944) (lf 66528037642343) (lf 3178789)) (node (lf 1008894837821472912) (lf 44535120453641) (lf 110016824868412175078228012) (lf 3424599)) (node (lf 127005875364007) (lf 120960776175764) (lf 9445818464107209818288) (lf 3506557)))) (node (node (node (node (lf 10000343173) (lf 98967321215016) (lf 10000343173) (lf 10000343173)) (lf 8560118005452542083208) (lf 15101272217) (lf 2039929)) (node (lf 1220629) (lf 3691421747) (lf 6913040483) (lf 1157564759124410592)) (node (lf 121506572230805) (lf 1423205655862738972) (lf 136905372803303) (lf 3473717)) (node (lf 55528088969221) (lf 1679437) (lf 9298240007368015970476) (lf 3424613))) (node (node (node (lf 9740061028098951421956) (lf 131953475846196) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 3288703019) (lf 68725987057741) (lf 1153058409375531192)) (node (lf 10537312389) (lf 34638307680279) (lf 129757943210180) (lf 3547567)) (node (lf 86441664369572614550798358) (lf 140200551866527) (lf 9150666052579048063176) (lf 3178821)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 140203907735727) (lf 3309935))) (node (node (node (lf 95117487743109) (lf 2080894) (lf 95117487743109) (lf 95117487743109)) (lf 4228259887) (lf 1826911) (lf 17181941996)) (node (lf 18143619768341) (lf 101717107974297) (lf 131407143297191) (lf 3408153)) (node (lf 53328528777233) (lf 15369543813) (lf 62129722712109) (lf 3244363)) (node (lf 56628540137507) (lf 132506252353681) (lf 13577312605488510795824) (lf 3449251))) (node (node (node (lf 2214731785) (lf 138555109113976) (lf 2214731785) (lf 2214731785)) (lf 62125695688749) (lf 53332555735073) (lf 140754603065566)) (node (lf 1269787) (lf 105015911211163) (lf 66527500754985) (lf 3309863)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877768) (lf 139104127639781) (lf 3391835)) (node (lf 1035927981531652258) (lf 1540295950055702550) (lf 974947) (lf 3408255))))) (node (node (node (node (node (lf 141839281831940) (lf 92369177608216) (lf 141839281831940) (lf 141839281831940)) (lf 10920940892388331929636) (lf 8120967257) (lf 1666398940256026674)) (node (lf 5436219409) (lf 62125695639569) (lf 12986944727638820388896) (lf 141304359002361)) (node (lf 10604478619) (lf 3959857197) (lf 66527500738633) (lf 3457321)) (node (lf 1351717) (lf 128107132035269) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 58827831877675) (lf 123709622395033) (lf 1693419988264484952)) (node (lf 29139004497941) (lf 3691405331) (lf 13060772241828668530722) (lf 3187075)) (node (lf 990878240020267148) (lf 34638576148511) (lf 128108608430249) (lf 3424567)) (node (lf 88255274414894044026257412) (lf 7315497029) (lf 69826572574823) (lf 3408231))) (node (node (node (lf 110510650499205) (lf 138550679928886) (lf 110510650499205) (lf 110510650499205)) (lf 97318390292645) (lf 15101305037) (lf 8523833451)) (node (lf 30238247673875) (lf 11437512780695877238806) (lf 1062977070777794724) (lf 3326217)) (node (lf 10671579287) (lf 55530505183301) (lf 9150666052578913616040) (lf 3211591)) (node (lf 125906229436549) (lf 53331750395921) (lf 1144046262788374702) (lf 3457393))) (node (node (node (lf 112710479093893) (lf 139653010145376) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 6510338079) (lf 69827243663455)) (node (lf 10330573011789929414664) (lf 101716973658265) (lf 1071984270166769830) (lf 3195163)) (node (lf 123705863954589) (lf 1638599) (lf 62129722662957) (lf 3490125)) (node (lf 96218610196643) (lf 1777813) (lf 141303419363561) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 1245208) (lf 1409359877) (lf 1409359877)) (lf 10920940892388331913224) (lf 8120901657) (lf 8121147447)) (node (lf 14026940553) (lf 132503030849709) (lf 141302345441441) (lf 141304358969569)) (node (lf 2214830101) (lf 8389091373) (lf 66528037642281) (lf 3522861)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 139104127590605) (lf 3473761))) (node (node (node (lf 22541666164741) (lf 138549740404776) (lf 22541666164741) (lf 22541666164741)) (lf 129204227498147) (lf 6376104027) (lf 141303956054201)) (node (lf 86321931657349) (lf 3557072917) (lf 13134568226422340206628) (lf 3285391)) (node (lf 4228128799) (lf 69823216672799) (lf 136904835899593) (lf 3195197)) (node (lf 99517413499043) (lf 14832771277) (lf 13503521126143666995246) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 1638472) (lf 110512261243017) (lf 110512261243017)) (lf 792728653582860428) (lf 123709890863261) (lf 114248139091603012690067514)) (node (lf 3691192343) (lf 105015642742935) (lf 61029808365639) (lf 3211535)) (node (lf 14966579351) (lf 13758963909) (lf 109412288176133265261609002) (lf 3408201)) (node (lf 8412526040113757855876) (lf 62128917192721) (lf 62129856946257) (lf 3359091))) (node (node (node (lf 148437157003280) (lf 138553766936676) (lf 148437157003280) (lf 148437157003280)) (lf 16040452267) (lf 140202833862815) (lf 14093884496544902529086)) (node (lf 119307817394327) (lf 833265998702641304) (lf 66527500755045) (lf 3522847)) (node (lf 123705863938193) (lf 44535120453701) (lf 68726792429645) (lf 3342673)) (node (lf 127005338443943) (lf 14832836805) (lf 9445818464107210014928) (lf 3416479)))) (node (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 6789194545579406164104) (lf 66526426767385) (lf 974951)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 9445746397716005126304) (lf 141304224686305)) (node (lf 85837127537679366701088780) (lf 8389042205) (lf 136904835916005) (lf 3309873)) (node (lf 55528357437477) (lf 181426532859980) (lf 9298240007368016167116) (lf 3195235))) (node (node (node (lf 40133852274697) (lf 100067638165556) (lf 40133852274697) (lf 40133852274697)) (lf 1053937981860438178) (lf 1810525) (lf 140754200232120)) (node (lf 10268876933) (lf 101167217803412) (lf 130307766132933) (lf 3416479)) (node (lf 4228112407) (lf 105015911309471) (lf 136905372803241) (lf 3326271)) (node (lf 95119098552453) (lf 13758931085) (lf 140203907735787) (lf 3211631))) (node (node (node (lf 42334217805837) (lf 1966192) (lf 42334217805837) (lf 42334217805837)) (lf 1062946280693858444) (lf 16980353181) (lf 1711436586065690716)) (node (lf 10604445847) (lf 101167352037526) (lf 108203214755541699262988326) (lf 3326223)) (node (lf 53328528793629) (lf 125907571875973) (lf 130857723322538) (lf 3539273)) (node (lf 30239724216359) (lf 132505178579089) (lf 13577312605488510992464) (lf 3375481))) (node (node (node (lf 11678236816) (lf 139653412798566) (lf 11678236816) (lf 11678236816)) (lf 8781505959783715651750) (lf 53332690051153) (lf 141304358887615)) (node (lf 7969822190145161576596) (lf 1116994424494424216) (lf 62129454243913) (lf 3309861)) (node (lf 1335331) (lf 44535120437257) (lf 132507057873125) (lf 3473751)) (node (lf 819750800968704162) (lf 5973270551) (lf 9445818464106941382832) (lf 3539325)))) (node (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123400) (lf 16711885001) (lf 1693419988264484952)) (node (lf 15944596496403) (lf 3959857203) (lf 7181475939) (lf 1157564759124345056)) (node (lf 121506840682637) (lf 1423205655862673436) (lf 132506789404873) (lf 3506485)) (node (lf 55528894341157) (lf 5436448837) (lf 9298240007367613317292) (lf 3457381))) (node (node (node (lf 9740205143287027277828) (lf 138550545711156) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 3288703013) (lf 53332555702301) (lf 8523849851)) (node (lf 12147990677) (lf 34638307581975) (lf 129757943210148) (lf 3383707)) (node (lf 10805829787) (lf 140200551833775) (lf 9150666052579048063144) (lf 3195205)) (node (lf 125905424130181) (lf 1712209) (lf 140203773485287) (lf 3342703))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 6510338139) (lf 17181941980)) (node (lf 13745439023113) (lf 136901614297269) (lf 130857454854342) (lf 3424537)) (node (lf 53328528744465) (lf 1026932878649892996) (lf 68726792478821) (lf 3260747)) (node (lf 56628540203047) (lf 1008921229187940496) (lf 13577312605488242360368) (lf 3473785))) (node (node (node (lf 3288473609) (lf 139654620758136) (lf 3288473609) (lf 3288473609)) (lf 62125695688745) (lf 12986944728738600517712) (lf 140754603065534)) (node (lf 50029859676187) (lf 12752216234) (lf 57731273269289) (lf 3326247)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 130307900350637) (lf 3473755)) (node (lf 1384489) (lf 1540295949652901910) (lf 974899) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 89464347790445215167578120) (lf 6510288921) (lf 8523817079)) (node (lf 10805715085) (lf 11215841098488869093392) (lf 123710025212113) (lf 141304359002353)) (node (lf 12483543195) (lf 3959857181) (lf 66527500738601) (lf 3506473)) (node (lf 24741763391523) (lf 8560262142083443769540) (lf 139104396091597) (lf 3375457))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 10994520702001000833058) (lf 136904298930329) (lf 206716307046488)) (node (lf 29138736029701) (lf 3959840803) (lf 1876069) (lf 3195139)) (node (lf 990879889489035404) (lf 69823216705591) (lf 136905372803301) (lf 3473719)) (node (lf 95119098552483) (lf 7315628109) (lf 62129856897071) (lf 3424615))) (node (node (node (lf 92919001325701) (lf 139650191573046) (lf 92919001325701) (lf 92919001325701)) (lf 130303739125925) (lf 16980386013) (lf 8523833435)) (node (lf 1677910035) (lf 11437512784544503480342) (lf 1892455) (lf 3195149)) (node (lf 12819095707) (lf 55530236715013) (lf 1925227) (lf 3227975)) (node (lf 8412526040113757855906) (lf 62128917192777) (lf 1144046262788341934) (lf 3482023))) (node (node (node (lf 112711552966797) (lf 126459138850916) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 69825498701855) (lf 69827243663423)) (node (lf 10330573015638421454856) (lf 136901614280873) (lf 130857387475110) (lf 3244315)) (node (lf 123705863954585) (lf 15436677319) (lf 68727060930637) (lf 3178833)) (node (lf 100616656707747) (lf 1810629) (lf 141303419363537) (lf 3309947)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 66526963769417) (lf 8523800679)) (node (lf 11879587985) (lf 132503030849705) (lf 9445746397716005191888) (lf 141304358904033)) (node (lf 2214830093) (lf 8389091357) (lf 62129453998121) (lf 3178801)) (node (lf 55528894275619) (lf 8560262142083443769480) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 139649252048936) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 8255168603) (lf 136904835801273)) (node (lf 99516339658901) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3293443)) (node (lf 6375612447) (lf 11732412989545260630046) (lf 136904835899561) (lf 3244349)) (node (lf 125905692565667) (lf 15906513101) (lf 13503584177088541573166) (lf 3359083))) (node (node (node (lf 756688309946753156) (lf 1835104) (lf 756688309946753156) (lf 756688309946753156)) (lf 1062946280693907620) (lf 139103322218653) (lf 2072701)) (node (lf 3691175955) (lf 855785096552431766) (lf 61029808136231) (lf 3244303)) (node (lf 14966841503) (lf 125907840344261) (lf 16040960235) (lf 3424585)) (node (lf 1368103) (lf 12396644407632368042000) (lf 62129856946225) (lf 3391859))) (node (node (node (lf 1302673) (lf 131956831289446) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 15034212510) (lf 14093884496544902398014)) (node (lf 119309428072601) (lf 1116994424628740264) (lf 57731273498697) (lf 3178785)) (node (lf 123705863905425) (lf 40136939708425) (lf 68726792429613) (lf 3359063)) (node (lf 127005875314855) (lf 14832836757) (lf 9445818464107210014896) (lf 3441021)))) (node (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034123428) (lf 15101272265) (lf 7986798647)) (node (lf 1543675923) (lf 132503030800529) (lf 9445746397715736690848) (lf 141303956250849)) (node (lf 88521223397525) (lf 8388976669) (lf 128108608659657) (lf 3375413)) (node (lf 29139809902597) (lf 1925325) (lf 9298240007368016167084) (lf 3375461))) (node (node (node (lf 40134926016521) (lf 1474612) (lf 40134926016521) (lf 40134926016521)) (lf 1053944579064430763) (lf 68725987057755) (lf 136904768684216)) (node (lf 12147957909) (lf 12148048020) (lf 130307766132901) (lf 3449251)) (node (lf 6375596055) (lf 140200551866551) (lf 132506789159081) (lf 3350935)) (node (lf 125905692598437) (lf 15906611405) (lf 140203907735783) (lf 3244399))) (node (node (node (lf 9887652997286160605188) (lf 2031736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1433647) (lf 139103053652125) (lf 141304224653533)) (node (lf 12215107735) (lf 104465886920854) (lf 108203214782563847118569510) (lf 3178773)) (node (lf 53328528793625) (lf 15369609413) (lf 1941613) (lf 3162443)) (node (lf 56628003282983) (lf 132506252353737) (lf 13577312605488510992432) (lf 3408249))) (node (node (node (lf 1187857) (lf 136355548954736) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 53332690018385) (lf 141304358756543)) (node (lf 7969822186296669536392) (lf 1531963) (lf 62129454243881) (lf 3211559)) (node (lf 2617548835) (lf 99135754527527676485877828) (lf 139104396091627) (lf 3490135)) (node (lf 1035923583082487970) (lf 6375923735) (lf 9445818463007429755056) (lf 3359103)))) (node (node (node (node (lf 13221568645) (lf 102265856147496) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034107016) (lf 14564270233) (lf 206716307161192)) (node (lf 29138736029715) (lf 3557187619) (lf 6778806307) (lf 1157564758855909600)) (node (lf 720662262378037388) (lf 1423205655460020252) (lf 132506789404841) (lf 3522869)) (node (lf 55528357404677) (lf 6241787981) (lf 1957999) (lf 3506533))) (node (node (node (lf 9740205152083120300036) (lf 1490998) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 7315267629) (lf 68725987057693) (lf 8389615723)) (node (lf 12147925125) (lf 11437260579116744491030) (lf 1062977070777794724) (lf 3178761)) (node (lf 10805829783) (lf 140200551833759) (lf 8855486620552901755048) (lf 3227973)) (node (lf 99517413499013) (lf 53331750395977) (lf 131407411994799) (lf 3375473))) (node (node (node (lf 112710479126669) (lf 131954818023496) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 69825498701915) (lf 140754468831452)) (node (lf 18143619768329) (lf 101717107875993) (lf 130857454854310) (lf 3473689)) (node (lf 10625473221738958618640) (lf 1630279) (lf 59930565189677) (lf 3293515)) (node (lf 10846928735012546469922) (lf 1080987069898653840) (lf 13577312604388730732592) (lf 3506553))) (node (node (node (lf 5435957257) (lf 139654889193596) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 12986944728738600517664) (lf 140754602934462)) (node (lf 10404224882845128286226) (lf 12752216218) (lf 66528037642341) (lf 3375401)) (node (lf 11476967587) (lf 110514274869385) (lf 139104127639725) (lf 3490139)) (node (lf 26940786663461) (lf 12618104422856315682838) (lf 1007715) (lf 3506559))))) (node (node (node (node (node (lf 1327236) (lf 100065759117336) (lf 1327236) (lf 1327236)) (lf 10920940888539839889416) (lf 8120901705) (lf 8121147495)) (node (lf 10805715081) (lf 11216124826914795126800) (lf 123710025179345) (lf 141304359002337)) (node (lf 1286173) (lf 8389091381) (lf 57731139051561) (lf 3522857)) (node (lf 29139809902627) (lf 7969930299079227113608) (lf 139104396091565) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 126455112319016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 102816082665643) (lf 136903761928345) (lf 141303956185305)) (node (lf 29139004465157) (lf 1482805) (lf 59930162274341) (lf 3227907)) (node (lf 1302559) (lf 69823216705567) (lf 132506789388489) (lf 3506487)) (node (lf 99517145063587) (lf 100344827939109294114897932) (lf 69826572574767) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 1523770) (lf 110511187435657) (lf 110511187435657)) (lf 130304007577765) (lf 15101304989) (lf 8523833403)) (node (lf 30238650343447) (lf 105015777091751) (lf 61029942616135) (lf 3293453)) (node (lf 14966579355) (lf 1459208065542299652) (lf 7449976939) (lf 3342663)) (node (lf 8412490009117514285188) (lf 53331750363153) (lf 1144045712696983726) (lf 3506545))) (node (node (node (lf 918828891648401540) (lf 131956697071716) (lf 918828891648401540) (lf 918828891648401540)) (lf 11745452199) (lf 8523604059) (lf 69826438225983)) (node (lf 10330573015638421438472) (lf 136901614280857) (lf 1908841) (lf 3391773)) (node (lf 88521223381137) (lf 1884359) (lf 68727060930605) (lf 3211601)) (node (lf 127004935774371) (lf 1810581) (lf 141303419347177) (lf 3375485)))) (node (node (node (node (lf 4630585349) (lf 92369446043676) (lf 4630585349) (lf 4630585349)) (lf 101716705222823) (lf 53332287234073) (lf 1040503)) (node (lf 14027071633) (lf 97318390276241) (lf 8302034753247350751392) (lf 141304224751857)) (node (lf 6241394717) (lf 3557138461) (lf 66527500509225) (lf 3211569)) (node (lf 29140078370853) (lf 8560262142083443753096) (lf 130307497500845) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 1409068) (lf 40134925950981) (lf 40134925950981)) (lf 102816082649251) (lf 6376087579) (lf 140754200363224)) (node (lf 10537345173) (lf 12349513892) (lf 13134568224772871192612) (lf 3326211)) (node (lf 2080595991) (lf 11732696719070832476190) (lf 128108474212521) (lf 3277117)) (node (lf 125906229436579) (lf 14832738501) (lf 13503584176538450182190) (lf 3441003))) (node (node (node (lf 900803498022609028) (lf 1867876) (lf 900803498022609028) (lf 900803498022609028)) (lf 1062946280693907596) (lf 16980353229) (lf 8389615709)) (node (lf 3691241495) (lf 104465954168998) (lf 108203214782563847118798918) (lf 3260687)) (node (lf 1318945) (lf 15369576645) (lf 15906726059) (lf 3457353)) (node (lf 30239321546787) (lf 12396716465226405969936) (lf 62129856716849) (lf 3424627))) (node (node (node (lf 1433745) (lf 136354877866086) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 17047478430) (lf 14093884496544365527102)) (node (lf 6789122479188201341064) (lf 1116994424628740248) (lf 57731273498665) (lf 3359011)) (node (lf 725166411895472272) (lf 57729796874311) (lf 59930162339885) (lf 3408215)) (node (lf 127005875298467) (lf 14564237461) (lf 8892402629997261095088) (lf 3473789)))) (node (node (node (node (lf 4630814725) (lf 94569274638376) (lf 4630814725) (lf 4630814725)) (lf 8560081976655523119240) (lf 16711950553) (lf 974903)) (node (lf 1812127763) (lf 1080961229026328720) (lf 9445746396616225063072) (lf 1157564759124410608)) (node (lf 121506840682651) (lf 1423169371576303644) (lf 128108608659625) (lf 3391797)) (node (lf 55528894308389) (lf 1917132) (lf 8855504637150434525356) (lf 3391845))) (node (node (node (lf 40134926082057) (lf 109963242962996) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 53332555816989) (lf 1153058409375531192)) (node (lf 99516339626117) (lf 1499191) (lf 130307497435301) (lf 3482023)) (node (lf 6375858207) (lf 140200551866543) (lf 136904835670185) (lf 3547567)) (node (lf 99517145063557) (lf 15906480269) (lf 132507192058031) (lf 3285391))) (node (node (node (lf 9887797121270329483268) (lf 2064508) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288719399) (lf 1135030266232406172) (lf 140754468831452)) (node (lf 1253401) (lf 101717107974313) (lf 131407277777063) (lf 3375385)) (node (lf 53328528777241) (lf 13758931077) (lf 62129722712165) (lf 3195211)) (node (lf 56628540153895) (lf 123709085524113) (lf 111225344864161882050265136) (lf 3424633))) (node (node (node (lf 3288473613) (lf 138554572243056) (lf 3288473613) (lf 3288473613)) (lf 26941189365801) (lf 53332555800657) (lf 140203773386943)) (node (lf 7969822190145161560200) (lf 4228341787) (lf 66527500755017) (lf 3227943)) (node (lf 6644080675) (lf 99135754527523827993837576) (lf 132507057873069) (lf 3539287)) (node (lf 1035927981531660455) (lf 1540295950055702598) (lf 1007735) (lf 3383707)))) (node (node (node (node (lf 11074117765) (lf 1376296) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 16711884953) (lf 206716307161176)) (node (lf 29139004465171) (lf 3557187603) (lf 7181492323) (lf 1157563659344281824)) (node (lf 8117288054694580748428) (lf 1564735) (lf 136904835915977) (lf 3359031)) (node (lf 55528894275589) (lf 7315529805) (lf 62129856929895) (lf 3539301))) (node (node (node (lf 84122371432581) (lf 109963377180726) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 12839366271999406604316) (lf 8389615707)) (node (lf 810733705035423876) (lf 11437512784544503578662) (lf 127558718357668) (lf 3211529)) (node (lf 12819112095) (lf 1144019320927797406) (lf 9150634525732254580904) (lf 3293509)) (node (lf 125906229502117) (lf 62127843418185) (lf 140203773452463) (lf 3408241))) (node (node (node (lf 112711552868493) (lf 138551887888456) (lf 112711552868493) (lf 112711552868493)) (lf 7449468967) (lf 53332690034719) (lf 16980476124)) (node (lf 18143619751945) (lf 136901614297257) (lf 1071984270166769830) (lf 3490073)) (node (lf 10625756950164884652048) (lf 6912811079) (lf 68727060930661) (lf 3342667)) (node (lf 10847144907794660253730) (lf 1810649) (lf 132507192107241) (lf 3539321))) (node (node (lf 3288604689) (lf 62125695672361) (lf 12986944728738600452128) (lf 1153061708313116862)) (node (lf 10404369013426501148690) (lf 104466155389082) (lf 62129454227529) (lf 3408169)) (node (lf 11476983971) (lf 128107132035271) (lf 139104396091621) (lf 3277149)) (node (lf 26940786647049) (lf 1777753) (lf 1007667) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21fe21b845b08f9 0x22061e0843b0905 0x220e0ed85a509a1 0x185c065840507f5) (w 0x221e0db8006910b 0x75c2688601057d 0x222e17286349113 0x223628e81ed0435)) (q (w 0x1ca443c1a7110d 0x93a447c16b02c6 0x1f8438642f985f2 0x1fac38b48918d92) (w 0xb0244ac7d51127 0x1fac3ea48978e3e 0x1aba44dc7e91133 0x1d62357c0030d62))) (q (q (w 0xc1c986a70fa2 0x227e2c28396913b 0x1a9a450c7c50f35 0x1b2a353c0030d52) (w 0xc03586a50fc6 0x228e29986308d53 0x1e82452c7f70e3d 0x22a63ca88a78fee)) (q (w 0x18c2455c2e50c61 0x22943e948ad85b6 0x22c620f8632915f 0x1fac3f448b385c2) (w 0x22de2218396916b 0x22c245cc5331155 0x6fc25d48bb85ce 0x1f3430148bd8b06)))) (q (q (q (w 0x1ae43ef47cd8d66 0x187245fc71d0c42 0x1c7e38f86bb0fa6 0x11f2460c17f03f1) (w 0x1f5430e48c3887a 0x1b4a38bc7170d66 0x94a358c06b0d62 0x180416146d380b6)) (q (w 0xad2462c61509a2 0x1f8435e48c78176 0x2326035803d0d92 0x1f2e35d87cb0c05) (w 0x1a465c0b50565 0x1ae438e48cd8352 0x6bc0e180068e3b 0x23460eb84d0919f))) (q (q (w 0x1dc2469c5550cb1 0x235e3fd88d58fb2 0x1c8a46cc1ed09c1 0x236e3fd87238fb2) (w 0x11f246ec4530cbd 0x1db41fc48df88c2 0x229c3e948e18d76 0x23963ec87d691c7)) (q (w 0x1e963d287d90ff5 0x1e543fac7f70fe9 0x1ca635c872891cf 0x1ef2474c0b50561) (w 0x1fac3c348eb8fea 0x107c31a48ed8fd2 0x1e363c7878c91df 0x196a478c5130c61))))) (q (q (q (q (w 0x149431748f388a6 0x23de1f084be91eb 0xb4c47cc14901a5 0x1f8c3ab48fb859e) (w 0x23f603583930d96 0xad247fc7f70f79 0x144c3174901919e 0x241616d86329207)) (q (w 0xfc2483c2e3103d 0x14bc25c4909816a 0x1a1c426490b869e 0x1e663ec8798921b) (w 0x1872487c34f0971 0xba442a491189e2 0x245634886389227 0x1872311c4f10c45))) (q (q (w 0x1a3c31c491789d6 0x246e17188349233 0x14bc48ec34f097d 0x1c263f18708923f) (w 0x1962490c1a5000d 0xa4442949238b1a 0x1f8c3714925905e 0x249e27e861c8dc7)) (q (w 0xe5a494c4030c3d 0x1f5448b492b8a9a 0x71a359c7970d66 0x161c32c491782fa) (w 0x1ad635a8788925b 0x109c31a492f8906 0x24ce2bb83969263 0x1e5a49ac1a7055d)))) (q (q (q (w 0x24e63df89378fd6 0x1e5a49dc5dd0962 0x1ae437447979132 0x24f60f282d28dd3) (w 0x99449fc13f00e5 0x18e620f86389283 0x250e24c84eb0959 0xab24a2c2990559)) (q (w 0x1c5e30582990e2e 0xe341c5834b07b9 0x252638e82ac928f 0x69414481e3042d) (w 0x253648e884e9297 0x18d24a7c943109d 0x6c415749518836 0x25560bd800692a7))) (q (q (w 0x250a26cc4d90d01 0x221c15946b38d66 0x1f6a4abc2e3016a 0x1e6c30e89598d6e) (w 0x245621289148f37 0x8624adc2e911dd 0xebc32b495d83da 0x15fc25d495f8762)) (q (w 0x1b9e3f586e692c3 0xad24b1c58d0975 0x6a410c49658356 0x25a6134807292cf) (w 0x18ba4b5c2290499 0x23fc3d0496d8d06 0x86c0bd821c8f43 0x25be29b895091ff)))))) (q (q (q (q (q (w 0x3c24b8c44d0cb5 0xbea4b9c41d015e 0x25a24bac227066e 0x4ec17e8301027e) (w 0x25de230866c92d3 0x214a4bcc54f072d 0x214a4bdc84f09fa 0x1ca4bec84f0afe)) (q (w 0x196a4bfc3370672 0x16441cb49818d06 0x261632f89838afa 0xcc417d498788a6) (w 0x262e3ab83929313 0x258a0f1c1e30301 0x155432f4963836a 0x263e2d185d2931b))) (q (q (w 0xbf24c4c2271311 0x1cc4c8c1010666 0x93a4cac9891327 0x2d415a49978aaa) (w 0x184419282c09333 0x26760b4884c9337 0x267e2fd85ff0cd9 0x19be33885f70cdd)) (q (w 0x19c62a385490951 0x170c138826b05f5 0x148c1b149a18a9a 0xf2c2ee49a386ce) (w 0x269e24c84aa934b 0x26a62d184610cdd 0x1a8e35187550725 0x12e23aac6050c39)))) (q (q (q (w 0xa3403949ab8ae6 0x26be0d484ba935b 0x136a4d8c5b109b9 0x181430f49b38b62) (w 0x6ec1ac84be936b 0x26e628a891c936f 0x2a435087e10da9 0x23403940a98006)) (q (w 0x1b3c3db87308dab 0x25e61da89789377 0x7160e280050395 0x81a0e5c7f70ed9) (w 0x80a3b6c1d709f6 0x18824dec4ef03ae 0x75c15f49bf881a 0x104c31249c18c2a))) (q (q (w 0x14341e283789387 0x26be28b89ae938b 0xdd42ce835d09c9 0x1e3c36f49c78bb6) (w 0x189407087dd0dbf 0x272e0a181049393 0xc860e98321057d 0x1d6a4e6c06504a5)) (q (w 0x1dfc355c3930d56 0x1dfe0c8820a8eb7 0xb3a4e7c3550981 0x13dc31049d183ca) (w 0x275628b84ba93a7 0x39a439c60710e5 0x14ac31749d7806e 0x276e0ab89d693b3))))) (q (q (q (q (w 0x1bfa4eec31f059d 0x278625889df926e 0x278e38187c50db9 0x1d641c949e581ce) (w 0x279e1e284828eb3 0xad24f4c5110975 0x1f6438049eb837e 0x186c3cb89a68e03)) (q (w 0x27be0f682ce93db 0x1c0a4f8c8af0c41 0x256438146b78d6e 0x256628f862e8e07) (w 0x1aec30b80cb112d 0x225e0a381048d77 0x133a4f9c0bb0561 0x1b2c03549f58932))) (q (q (w 0x1ae635c86e08d97 0x276a36dc7d90db5 0x103c4f346e1881e 0x279e0ab848293b7) (w 0x2246142889100d5 0xb024fbc35f09a5 0x23ea4fcc0cb0c2e 0x73416949fb83ca)) (q (w 0x27fe0cb894493fb 0x280606380c30d51 0x280e24f84a11139 0x109c29b804b0715) (w 0x24be49787d6940b 0x187a503c3c50c4a 0x24fa3f4c7e91132 0x226616982d104da)))) (q (q (q (w 0xfc249fc3c706f1 0xb0a504c447082a 0x10cc4c64a0b8532 0x26f44ef84aa941b) (w 0xb424efc49909de 0x10843174a0f85b6 0x160c2614a118a62 0x65c280820a8987)) (q (w 0x1d7e3af83929427 0x246250ac42907e1 0x229c37e49198a66 0x286617282b2942f) (w 0x1962422c6171089 0x1dc24bcc65b12f2 0x72c3a446b58d6a 0xd7c1ba83f70ee3))) (q (q (w 0x16d426d4a1b89e6 0x1b063e886c0943b 0x1f0250fc0c107f5 0x21423ebc7d70fb2) (w 0x32c0714a2189b6 0x182427e861a9447 0x1cf63e8873c944b 0x1a863f086a10005)) (q (w 0x289e02d81670249 0xfda514c63b0cd9 0x8a40c04a2b88b6 0x694114824a945b) (w 0x28c62a88232945f 0x1872519c5270971 0xf142ee4a358a16 0x28e60e587d2946f))))))) (q (q (q (q (q (q (w 0x1ca51dc61b07f6 0xfe251ec33b067a 0x18144394a3f8182 0x17d41da892a90e7) (w 0x6d425e4a418be6 0x290e457861e897b 0x2702522c5890be1 0xfd42694a478532)) (q (w 0x1b3e3db86ce9493 0xcbc3dbc9bb00d5 0x292e13d82831377 0x19ea526c6a30e71) (w 0x160c25e4a4f8b76 0x1b243f086ec94a3 0x576035815d0ddb 0x1aa529c59d09c9))) (q (q (w 0x119c47e46ed8dda 0x1882234c46914ab 0x2240134a578a06 0x188e303862294b3) (w 0x1d5444dc89b0ca5 0x8b417d4a5b8c76 0x297e3fa87d294bb 0x16ac3ab87e30f65)) (q (w 0x8ac0c047578726 0x298e11482fa94c3 0xa2e149828b00e5 0xab2532c50f0c41) (w 0xb52533c4ab0c02 0x12c42544d989b2 0x18143f4865294d3 0x2344a047e98c76)))) (q (q (q (w 0x168414188fc811b 0x82a4a0c5d30bba 0x142c4334a6b80fa 0x20c4484a6d8a0a) (w 0x1a96352800294df 0xcb2538c1eb04e5 0x4dc14187b78f6e 0x175413d86690baa)) (q (w 0xf042e94a738cd6 0x1b3e367806a94eb 0x134253bc0cb07f1 0x29ee2d18a798932) (w 0x28c253ec1190205 0x99c4604a3184d6 0x266e150899a9183 0x220a53fc4eb134d))) (q (q (w 0x181c48848838c2a 0x281e2848a069503 0x170a50dc6131435 0x2a0e339854d0bc2) (w 0x1aa001c6ad0005 0x1b2403546ad8d9a 0x1ae368806a8d93 0x5e209cc6eb0271)) (q (w 0x1d741c941798dde 0x1b363b183a68727 0x10c21d3c761074d 0x1df421846d18ef2) (w 0x10c63bd84308dd7 0x152a251c7930945 0x1ebc2a546ef8f5a 0x180e3e786028a97))))) (q (q (q (q (w 0x5e2325c7e50c95 0x1fdc37741798fee 0x1d3e3e2874e8ddf 0x1f0a3aec7c50f4d) (w 0x1f141d347618f8a 0x1d463c78750874f 0x1b323b1c78f0ee9 0x1e3c37546cd8f1e)) (q (w 0x1b463f586d08dd7 0x180a3a6c7d90e99 0x1cdc38546038fb2 0x1c1e39b87068e17) (w 0x1b2209cc7370271 0x1f8c36246c98fc2 0x1cae3f1872a8d8b 0x1ec239bc7e30e75))) (q (q (w 0x1f8c352473b8fc6 0x1dd63f1898a8d4b 0x1d12251c7e30945 0x1f4437b47458fa2) (w 0x1b1e3c186c68def 0xa39fc7830e7d 0x1e0c03540038f06 0xe4e3c1839280d7)) (q (w 0x1bea361c7350d85 0x1cd439946fb8e6a 0x1cd61388a828e67 0xe5a3bcc40d140d) (w 0x24cc127477b845a 0x1e0e14c82be8efb 0x3ba3c7c2990581 0xcd417d40ef81aa)))) (q (q (q (w 0x40419982fe8f27 0xa7414f86a68f4f 0x101c205880c8f5b 0xf5e1eb80928f5f) (w 0xd64012859304a5 0x6940f281808b27 0x19d424747b18452 0x16ec2a94675892e)) (q (w 0x1f1602d824a8f87 0x136a3e7c14301a9 0x184415f47d18b76 0x1f860c9820a8fb3) (w 0x1a3c3f1c5190c5d 0x73c0c282068fcb 0x1fde38087c08fd7 0x9fc2ee480d8bba))) (q (q (w 0x281e0e78a009317 0x281a541c6911099 0x103c4e24a0783a6 0x15542ee49c5806e) (w 0x2a1e28c8630950b 0x1b72544c3c111f9 0x236c3354a8b8e9e 0x18440e985a7057e)) (q (w 0x2a3e3838752951b 0x20c2548c68310b1 0x12840bc4831913e 0xc450041798442) (w 0x82a110c0e701c2 0x39a549c0370a1a 0x23f254ac03102b6 0x137254bc45d08ca)))))) (q (q (q (q (q (w 0x7341034a998a3e 0x2a7624c84d29537 0x2a7254fc74d0f81 0x2a8630a81d709de) (w 0x2a8e356874506c1 0x2a9630685a30cd5 0xdd24bbc60f12ed 0x16742ea4aa786ba)) (q (w 0x158c1e2893a9553 0x235c1fb493b84fe 0x9bc2e14aab8cd2 0xaba556c4db09c2) (w 0x191c5524aaf85b6 0x2ace16d86349563 0x25da55ac5130975 0x24e42ea4ab78c8e))) (q (q (w 0x9b40bd81f49573 0x72c36b4abb85a6 0x3040714abd87f2 0x73415982d30132) (w 0x2afe10582090306 0xe5a560c1930955 0x2b162c58ac38af2 0x1d92563c9370e95)) (q (w 0x12aa564c3cf0d46 0x284a565c49909de 0x1d7438c49e593ca 0x2b3e2ce84da959b) (w 0x63c5494ad186ba 0x2b5628f885095a7 0x30416a4ad79096 0x29341a34ad9839a)))) (q (q (q (w 0x2b762bc865e95b7 0x137256fc8eb0ba9 0x71a570c203039a 0xd345194ae3803e) (w 0x28ce12f81e0869b 0x1752193c3270cd9 0x12aa572c5a10aae 0x19a2573c5570936)) (q (w 0x294a574c5a30c1a 0x180c3fd4a53839a 0x191c23283268c07 0x57e376815e864f) (w 0x4b6095812d0cd9 0x1bb642c868510a5 0x98410184a70ba9 0x2162253c27b04ba))) (q (q (w 0xdc1034aeb921a 0x80c006820895db 0x2bc60ac848295df 0x1b2a579c1890955) (w 0x20ba57ac32b0652 0xc7c33d4af784fe 0xfe406082d095f3 0x2bf62c5839695f7)) (q (w 0x2bfe1cb858510a5 0xb02580c27d0415 0x18401343238646 0xac0cc820a9607) (w 0x68e37881a28333 0x1bc615f8a070581 0x281e0c281cf0405 0xfea3bfc02b0efd))))) (q (q (q (q (w 0x12745794b058396 0x2c1e06d820695e7 0xaba584c1af000d 0x15943294b0b919e) (w 0x10fe3ad843e961b 0x20d2587c713050d 0x16ec3404b11860e 0x2c560f082049627)) (q (w 0x2c5e28d81ef09b9 0x2c663ac849d0d4d 0xc8a0d1c6a10345 0xc82191c2a1018e) (w 0x126c25443218542 0x2c7612d87569637 0x2c7e12f825b0405 0x2c86094813508f9))) (q (q (w 0x1a591c49b1581 0xac40118b258356 0x27e2593c2db155e 0xc941508ab711b6) (w 0x2cae2a487ca9653 0x1c9a596c2db0565 0x108424b4b2f8ec6 0x130a598c69507aa)) (q (w 0x9bc0f94b33837e 0x2cde27084db166b 0x19a259cc56d1581 0x72c3fa83f715a2) (w 0x11843344ad18c1e 0x1b6c3c44b3b8c1e 0x167457c82be967b 0x2cfe30a81d709a2)))) (q (q (q (w 0x19a4475c8eb0ba5 0xa4c1e98a449683 0x1ea43b183f6948b 0x2d163b183f89687) (w 0x64c4ef4b478e4e 0xd1c39b86be9693 0x9fc2b189de9697 0x3143544b4d8326)) (q (w 0x8c40c04b4f8192 0x2c8e2ae8b2296a3 0x39a5a9c5ff0cd5 0x1c925aac02b0142) (w 0x2aec5074b578eba 0x27760e689dc9577 0x18bc28c853106c9 0xa544d64b598d2a))) (q (q (w 0x8ce0bf8232852b 0x8ca4d6c19f0559 0xf441dc423384ce 0x9b4137867a87a3) (w 0xc2c593882e96b7 0x222a593c8471622 0x14a44b0488b8a6e 0x2d762bf865892c3)) (q (w 0x1a5afc8a709a5 0x2d8e0d68b618382 0x18ca3c5c74f0f15 0xb6c1584b658d06) (w 0x2da656f8b3a96cf 0x278e10589e301c9 0x2dae22286910cb5 0x3825b6c7630f51)))))))) (q (q (q (q (q (q (q (w 0xb5c4fd4b6f82ae 0x2dce20d862e96e3 0x18ca5bac6b90dc1 0x1c1c5494b77882e) (w 0x2dee2be839696f3 0xad25bec35f1609 0x105c3174b7f82f6 0x32c01b80e29703)) (q (w 0x2e165bd86589707 0x133a5a1cb43099d 0x106c4ac47a18f42 0x2e1e0a0846c92b3) (w 0x176a5c4c5630ba9 0x2dca5c5c3c50a1a 0x14843184b8d8a6e 0x19ec0a6846c971f))) (q (q (w 0x106c31b4b918cf2 0x2e560e583f69727 0xff25cbc4810f0a 0x65c5654b9986ba) (w 0x2e6e05186e09597 0x133a5cec3e10971 0x14c45b94b9f914e 0x32c20283f89743)) (q (w 0x2a261e58a889747 0xac25d2c6450cd1 0x191447e4ba7815a 0x19bc3218a969753) (w 0x17725d5c5a3154a 0x190c5d44a0d941a 0x2a942fe84ce9753 0xdf61be80f0975b)))) (q (q (q (w 0xff25d7c3c50901 0x60c15a4b6d96da 0x2ece0f782d49763 0x194a5dac525097d) (w 0x226c30d4bb78bfe 0x2ee62fc85fd1137 0x27d253dc4e914f5 0x27d6274860d0b46)) (q (w 0x23b632988ed08f5 0x2eee279835f06f1 0xf245dd8a9f0bb5 0x73426a4bbd806a) (w 0x138e29084e2977f 0x263a5e0c1571185 0x2e5a5e1c3c509e6 0x168447e4b97878a))) (q (q (w 0xd7c5cb4bc58b4e 0xd7c5554b978c26 0x2f1e233860f0b46 0xe12112c2250ddd) (w 0x23c1c34bc98776 0x2f363d687ca9797 0x12a45e7c5fd0ca5 0x2f4e16f8b8e97a3)) (q (w 0x269e2af8197134d 0xfea451c2df1145 0x116c47e4bd586be 0x1dc41fe4bd788c6) (w 0x2f6e289863497b3 0x75c3b6836d09a5 0x10cc1f84bdd8c2a 0xdd25f0c34117bf))))) (q (q (q (q (w 0x18c2563c4a9158e 0xba44984be38d12 0x65c4ef49318a6e 0x2f9605783f093bf) (w 0xdea5f3c09b0d4d 0x18ba54fc5dd153e 0x2b7c3354be98d16 0x2fae13681f295bf)) (q (w 0x21c0448a411661 0xe141c6801d009a 0x2906210869507aa 0x134a598c5191439) (w 0x1ca43ae82c30c02 0xfec30a87770ee6 0x1854065840906be 0x2fbe0c184be97db))) (q (q (w 0x1aa25f8c0990561 0x1b72354c1d3039e 0xa0c07285dd0ec2 0x118c4dd4bf382b6) (w 0x174c5d784a70cce 0x1d843c489f906f6 0x1b6c45286b70e9e 0x2fcc07286d70dba)) (q (w 0x32c01b8409078a 0x2fd61af83fc894f 0x5542318abd01c9 0x2f8e2998be2957b) (w 0x13525fbc2910bd9 0x1e5c3104bf991c6 0x2ff61af83f697f7 0x2ffe30384f90c39)))) (q (q (q (w 0x300603e80790901 0x1772601c00f0691 0x2582602c07b00fa 0xa444e649618372) (w 0x11542c2865e939b 0x301e0cb84b08b0b 0x1342604c5110971 0x1ab2605c25b04ae)) (q (w 0x4f407a4c0d8dee 0xb744ae4c0f81ee 0x30463cb84aa92bb 0x1a863508739068d) (w 0x80c39cc7030c41 0x10dc22e847a9827 0x42c0888482982b 0x3066208861e982f))) (q (q (w 0x11ea58cc49b1631 0x117423e4c1b878a 0x30443104c1d886e 0xab260fc5fb0c02) (w 0xa7e0cb829f013a 0x9b6134826d0301 0x308601b840f01cd 0x2aaa36ac13b0da9)) (q (w 0x10042308b430bfa 0x18d2555c35f0c1e 0x940034b438a42 0x6ee0dd88cc9847) (w 0x862612c31310ad 0x19a2613c2150112 0x13a42d1898f08ea 0x1fbc3b087e70fea)))))) (q (q (q (q (q (w 0x2bc20e83f088eb 0x13741c084e49853 0x50e0a180d28703 0x1bbe54485cf0ddd) (w 0x1342615c04b0439 0x1ea2616c49909d2 0x11842d18c2d168a 0x1f9c4538c2c968b)) (q (w 0x30be329860d0b46 0x30ba53dc60d14f5 0x11ea617c55f0c76 0x22d43c686530ba2) (w 0x23b23fec7f90ffa 0x1ff459d85cf0b9a 0x17d22e7c63b08c2 0x11ec32983bb0aaa))) (q (q (w 0x7e23fec7850fce 0x13a425541f991fe 0x119433648ff8932 0x184457a86cb1863) (w 0x30d62af88fe9867 0x3fa61bc6830c61 0xc9455840ff885e 0x2ac634a8852885f)) (q (w 0x30e642c868910a5 0x30ee429868f10ad 0x286261eca9110ad 0x247250cc0b7036e) (w 0xeb41ee4c3f8372 0x13a42d18b689883 0xbf40a182d096d3 0x31160da882e9887)))) (q (q (q (w 0x311e10a801b0435 0xa5e10a8c27052d 0x2042624c3ef097d 0x2f40034c4b861a) (w 0x1e863d085d2989b 0xd7c0658b6d099d 0x88c2a54c4f8c2a 0x18ec33442238b3e)) (q (w 0xb4c0a482ce8a97 0x314623083f68293 0x314e1a183451139 0x27de276849913ed) (w 0x120235ac6b507f9 0x13b454e4c55878e 0x315e0f384dc953b 0x316627985a31555))) (q (q (w 0x2b3e1e28acf1681 0x1fd461689dd1351 0x158c47f49dd914e 0x2e40034c5b8336) (w 0x7a419882ce98bb 0x309c027821898bf 0x316c49c898e98c3 0x118447649398ac6)) (q (w 0xf14207863b0abe 0x263e28b84e091db 0x1752631c4330cbd 0x1372632c56304f2) (w 0x23ac3374c678a46 0x31a60f6898e91d7 0x1766040807f0bb1 0x24c1dc81170205))))) (q (q (q (q (w 0x6c121824505fa 0x12aa121c059004a 0x1bba122c49909da 0x13ec5f646ef8ba2) (w 0xd140cf84ac98d7 0x31ae0eb8c6a98db 0x31be29986950c6d 0x31c61e284f306e9)) (q (w 0x31ce065840516dd 0xc0263aca910cb5 0x303c06a4c77845a 0xde454580e481ab) (w 0xaca545c3c702b6 0x1c1c10141b7836e 0x1db4547837898f3 0x31f60bf81f498f7))) (q (q (w 0x30221ebc05b07ad 0x2ac44264c098afe 0x25a6036896898ff 0xd32418c9831061) (w 0x1a54508434d8b02 0x320616f8b429423 0x29020bcc2a502f1 0x16244e642a58a62)) (q (w 0x2906305861c939b 0x2f1a61fc52f187d 0x13d44d34bc78c8a 0x320e3098b04934f) (w 0x2e8a444c6151111 0x185c1fc4ba38c2e 0x313e2048c4e990b 0x164a545c40f1515)))) (q (q (q (w 0x143449d45938042 0x2ef62868bbc9277 0x2d125eec4fb17b9 0x13ec63d4b458c26) (w 0x2fce1e58bf298f7 0x166a253c507094d 0x2a2a2cac595072a 0xd5c2c9459b8066)) (q (w 0x24ee0c9893a8b27 0x11d2545c2831779 0xc45f944758c1a 0x10941748c6e977b) (w 0x15dc2d8855297e7 0x16244994c6f845a 0x27fc56684d2990f 0x2b3624c861503ae))) (q (q (w 0x2b32644c7290f3d 0x2f742564acd89de 0x1c9449b86b70eba 0x18540eb82c30e42) (w 0x2f760cb84990532 0x28b23f0c5070fc1 0x267c4e04a2d834a 0x12645fd8ac09917)) (q (w 0x32362b9839697f7 0x61c3534c8f8b02 0xdc0724c91832a 0x325620889b49927) (w 0x92a64bc54f05f5 0x15cc25d4c99844e 0x70e0e182b49937 0x39264ec06b0f71))))))) (q (q (q (q (q (q (w 0x19a264fc15b0062 0x94a650c66d04c2 0x25243ef4ca380c2 0x29ae0418a6a9293) (w 0x2ae2652c3a907e1 0x17e451a4ca78b46 0x142c3cc88e50956 0x270c3818a929953)) (q (w 0x172c23d4cab8a16 0x172e322845d0cd2 0x32b6141827b152d 0x1f6260fcc1f0559) (w 0x199c1fb47d9864a 0x72c45389c109aa 0x101c31287d3114a 0x13ec0eb835f0c2e))) (q (q (w 0x32be01a893e8ccf 0x2164658c68b1099 0x19641da865a9967 0x2e3a65bc683196b) (w 0x109c1b14cb985ca 0x157c4f08a929977 0x215c427881f0a0e 0x2786429880b1096)) (q (w 0x217265ec55f0961 0x216a65fc8670a0e 0x216e65f85010a1a 0x322614c8c891381) (w 0x21ac42188710962 0x239c4d44cbf9076 0x209441488270962 0x13a44134cc19046)))) (q (q (q (w 0x21b2661c8251052 0x219a662c4ef0a02 0x330c662886509ea 0x330e132833e90cb) (w 0xe5a660c8651981 0x6ac4634cc58b1e 0x93c2c4877c998f 0x154c138833e8efb)) (q (w 0xe5c1808577028a 0x8a4344877d00ca 0x20f4635880a9993 0x138440f88511096) (w 0x1a6c4bf87c502f6 0x18c41b182291992 0x33264c38cc705d6 0x2164665cc5910a1))) (q (q (w 0x333642688531096 0x1df40bd836309c2 0xcc4039805b0f8a 0x8a466487930f4e) (w 0x33260a280728f4f 0x1f14027894b0602 0x8a400287a7034a 0xc041368cc88f4f)) (q (w 0x1f1611481a50f8a 0x9b413882490aa5 0xc040a28995067e 0x19402d839712fe) (w 0xd8c272494b8452 0x333a668c54d199f 0x33564bf8cd39342 0x202c41e80cb1925))))) (q (q (q (q (w 0xf142e987c90d72 0x207c429884b109a 0x13942ce83ff029e 0x45419a83f106c6) (w 0xeb4049830119a6 0xe5c22883b119aa 0x12d40bd853d19a2 0x93c125877d0aaa)) (q (w 0x1e9c27387c500a2 0x1464a58229000a 0x20f4049c29913f1 0x229440588350f4f) (w 0x212c1e285dd0f7a 0x18cc273884d1872 0xa3c17583df0c6a 0x51466180730cc2))) (q (q (w 0xc7c6638125023a 0x99404682751296 0x33123e2c55500a2 0x8a41804c938af6) (w 0x216c27f8824998b 0x2e0c41e485b8b92 0x1f2435c881f1016 0x10041e2885b0bba)) (q (w 0x26442688531096 0x1cc14782750f8a 0x33140a2828b04ca 0x1f16649855500a2) (w 0x334a42dc63b12ed 0xb1c0c04b8383de 0x1a6c5c1853d0c62 0x91c64987c50f26)))) (q (q (q (w 0x1cc1478229130e 0x33140a2828b04ca 0xf1440647c580a2 0x207c2af84ff1526) (w 0x202c4258857109e 0x60c0d6884d10a6 0xa3c14587c504a2 0x994662814500e6)) (q (w 0x8a44a5805104ea 0x163c4e74051930e 0x14453147c5835a 0x252c145877c80a3) (w 0x8a417d8301028a 0xa3c4bf8cc2939f 0x252c3d8ca2f0f62 0x3dc16487ce9707))) (q (q (w 0x994039808901e2 0x1a6a164c145011a 0x18ba661c8b30f26 0x107c669853d0d36) (w 0xf141af8c7a99ab 0x20f440f88510802 0x334442688531096 0x114407883970052)) (q (w 0x33544bf8a2702ce 0x60c0bd8cc30f9e 0xb24127824b1926 0x252c0a289cf1706) (w 0x2bc20f82fb0602 0x1464c3822900a2 0x2a945c1c8e7134d 0x213c40f88510c76)))))) (q (q (q (q (q (w 0x2ac441a885710b2 0x14f45f4862f18f7 0x334a5f4c31f082e 0x8a4127824b02f6) (w 0x123c04880729987 0x11bc661808d04ca 0x8a417d8301028a 0x49405782ea9987)) (q (w 0xcdc19a8633111e 0x334622384170d16 0x33560d68c9304a1 0x261c6688cc317d1) (w 0x335466389cf088e 0x14420b82fb1296 0x252c0a287b10452 0x14611482fb0602))) (q (q (w 0x694517820f0301 0xbaa107c22912de 0x25ce16387cf12e6 0x2fa61f483e50249) (w 0x254428f8367070e 0x1cc044809112e6 0x92c1368181011a 0x83c1808145198e)) (q (w 0x106c11482fb1296 0x147c1b3497380a2 0x2fa4661c38f070e 0x99403980890122) (w 0xd9a044c41b011a 0x12421bfc37f09ba 0x3104237844718f6 0x310618f841b12fe)))) (q (q (q (w 0x23ae23085a311d5 0x213c41e8c89134d 0x21444298c89906a 0xc7c40f8cd190ae) (w 0x2164475885099af 0x335c3c98853109a 0x13942738c4107ae 0xe5c2a6837f0716)) (q (w 0x261c66183bb075a 0x335418f8cc7139e 0x15544b9817b041e 0xc040a28089049e) (w 0x8a417d894b17d2 0x216a1bfc0510836 0x216442788511706 0xf5e429884d106a))) (q (q (w 0x21c44d488e71595 0x21f441d887710d6 0xc7c1ebc3d710c2 0x23ae0458c4090c3) (w 0x21825c1c447091d 0x23ac2378b830aaa 0x83c044824f06fe 0xc040a2894b19aa)) (q (w 0x261c11482fb139e 0x2186028841b198e 0x209c42d88e71869 0x20944158829105a) (w 0x11bc5c188611046 0x93c1bf88eb063e 0x83c4b981830112 0xc040a2894b19aa))))) (q (q (q (q (w 0x106c11482fb139e 0x208e663898700a2 0x30d414c86bb0f29 0x20a4413881b1006) (w 0x1aee40c88251056 0x25fc19a804719a2 0x331c4e789871046 0x60c1078cd5063e)) (q (w 0x14417d894b12e6 0x1372023c37f0452 0xdfe28f89590e6a 0x25fc19a816705d5) (w 0xc7c63d869a8e6b 0x224127837f19aa 0x25cc0bd8301028a 0xbec4e7894b041e))) (q (q (w 0x14466389870452 0x1aec6448cbe9007 0x59c428885310ca 0x261c401897f066a) (w 0x33542aa8183063e 0xd0466389cf041e 0x11c08b811507e2 0x514044824f06fe)) (q (w 0xbec4b9817b1296 0x8a4028841b0602 0xf5c660882c8d77 0x1cd41c1846f091a) (w 0xd0435d86330c5e 0x11c08b811507e2 0x224127855506fe 0x83c4b9818302f6)))) (q (q (q (w 0xc7c4a5814519aa 0x106c17d8301139e 0x331c114898700a2 0x24dc61a884e808f) (w 0x14631d8aa50ff2 0x21ec437887510f2 0x214402888588113 0x18743cb8a7e80a3)) (q (w 0x144433886d022b 0x1e6c47f405190e6 0x14443b886b10e2 0x146432808910e6) (w 0x206c47f87971481 0x33444128829104e 0x14419a885510ca 0x2264798051863e))) (q (q (w 0x21a443a855f10f1 0xe5c22883b8841f 0xd043c985c50aa6 0x24dc52384ad1086) (w 0x12643e987d5114a 0x20ac41d887117fe 0x244432831f0abe 0x93c0a2826500e6)) (q (w 0x33144e7820f0aaa 0x8a44a58cd5198e 0x252c66a884f008e 0x11c04488530452) (w 0x23cc4e7822919aa 0x213a044ccc71296 0x22440f8835032e 0x331c4a5822919aa))))))))) (q (q (q (q (q (q (q (q (w 0x252c66281450f62 0x9946648cc48113 0x83e4a58a2f051e 0x111c33a83e30249) (w 0x1cc048869f0d2e 0x9946628145139e 0x252c4c38047011a 0x60c02840898112)) (q (w 0x93c125877d0aaa 0x33540238cc70112 0x252c4c3820f0452 0x79c516405194c6) (w 0x83e4a58a628113 0xdfe3ef871d183d 0x17e415f8a351081 0x24dc3ed84ab0c02))) (q (q (w 0x1bf437f86b7114a 0x213c28281970406 0x514145883510aa 0x94413a8555198a) (w 0x7340bd81ef0496 0x11c663822919aa 0x144044820f103e 0x215a128ca63063e)) (q (w 0x23ec19f43d7930e 0xd2c4f043e385e6 0x1f0c1cb83b90682 0x60c0578a7d07c6) (w 0x296a1f1c1450302 0x213c42986758abe 0x1f0c1cb46bb90b2 0x49421984510d76)))) (q (q (q (w 0xf5c42a8a6d07c6 0x514039828b0122 0x91c0468265198a 0x11c6638cd504ea) (w 0x224107881f130e 0x144128818114c6 0x1bc405442478452 0x1e3c6038095002a)) (q (w 0x1f4c3ea88a5126e 0x182c14c8717146a 0x25fc03a884f107a 0x5cc08388590f26) (w 0x155442a8a6d063e 0x60c123877d049e 0x11c53182510302 0x83c40f822919aa))) (q (q (w 0x10fa128c0510112 0x213c60383a110b6 0x1684215824f0aaa 0x1fd449b8a290cd6) (w 0x1d5452d87d30faa 0x41c128863b0c0a 0x155442a8a6d063e 0x1df40238a63049e)) (q (w 0x144044881f048e 0x20d4114820f19aa 0x91c3be8853198e 0x261c42b8229041e) (w 0x1a943b383cc808f 0x18042fc82be80a3 0xb142fd82bc841f 0x94665388fe848f))))) (q (q (q (q (w 0x24d215ec13301c1 0x40419f42c585ca 0xc042a985bd05f6 0x197c22a83970462) (w 0x52462f807287af 0xf8e4a883628293 0x13821ebc9a107ad 0x16f60f3852107c6)) (q (w 0x32dc35dc5bb072d 0x16f416f885707ae 0x17240f3852109ba 0x16f61e08baa87af) (w 0xa5e0d4852d052d 0x158c62d84e91571 0x1ec634188f28e6b 0xe123e1c69112e1))) (q (q (w 0x197c1d883ad0836 0x251a1d6c53708aa 0x106c037826d0422 0xbec080833f12de) (w 0xeb41cb82310602 0x17241b38ccd0a6e 0x16f2108c6610f86 0x24e43ca82790fea)) (q (w 0x213c2748c5b0e6a 0x274414b8075063e 0xb7c0f28c5f0292 0x21342e485a30422) (w 0x11c41788510f86 0x216203ac2c5106a 0xf5c42b80750f62 0x181c3cd8c5a80eb)))) (q (q (q (w 0x1f543aa414989e2 0x30c1614211926e 0x13ac08a426d8546 0xa5e16b82ae822b) (w 0x81a04ac0950585 0x7d416a43ad832e 0x16f60e684e487af 0xfdc15d836d040d)) (q (w 0x1e6e230897707f2 0x1f623d8c2bb07f1 0x6cc65147c38542 0x200e16c8ba68fb3) (w 0x1ab2411c1d7048d 0x23a2360c03b0d82 0xb64158482585b2 0x20a60bf81f2904f))) (q (q (w 0x40a416c1cb1745 0x5642404843820e 0x444085847c90c3 0x21a60a780e490cb) (w 0x84a436c07906f5 0x1bcc0d0404f809e 0xcac53740038006 0x1abe35787468343)) (q (w 0x176a379c3cb15e1 0xd7c638474780fa 0x1094348863290df 0x21ce16f863490e3) (w 0x256a43ac461168d 0xe7424048798a42 0xd4c003487b88fa 0x23ae0b5812491cf)))))) (q (q (q (q (q (w 0x251e2b185011581 0x251a4a5c5010955 0x31bc1cb49478bf2 0xc44408882f08a2) (w 0x24410d49518626 0x26dc630421b8116 0x7400c83f092b7 0xfc200cc1b3042e)) (q (w 0x25c6257801d8682 0x211a4b9ca5d072d 0x20bc3c9897f8606 0x19641cb857d0a9e) (w 0x183c42c8a91196e 0x274606b82a705d6 0xfc24f0cc251021 0x28be05c8a2d86ae))) (q (q (w 0x11b2536c9e10c56 0x29b433e8a2f082e 0xbf44b980070202 0x11c3078859066a) (w 0x1b4a536c9d113c2 0xed41d5824314b2 0x25cc5368119075e 0x2654080800700b2)) (q (w 0xcd43c9804705fa 0x27444f0860f10b2 0xeae59388568233 0xebe42b8311105d) (w 0x4664e883ab0232 0x1b4e0cb855f0955 0x35c153811905d5 0x25ce082811c8233)))) (q (q (q (w 0x21424e8c6171079 0x274252cc83d0c2a 0x1dd208cc11905be 0xd541cb4a6d886a) (w 0x2bc664984ba9573 0x15542b38c451569 0x2e0e2278396968f 0x21425d3c3eb0971)) (q (w 0x5ec47b4be98c26 0x31160bd81f29883 0x21f262fc14305f9 0x215a43ec60f1522) (w 0x216243ec87d0d06 0xcd46214c618c1e 0x464621c64d0756 0x21f606b8c6110fa))) (q (q (w 0x2742638c31f0599 0x2645f0487d90fa 0x31ee09980e497c3 0x2056431844d1029) (w 0x1c7415680a31021 0x17ec0cb84ab0f3e 0x15f440b45fb8bf2 0x17ec4078397061e)) (q (w 0x32d44798555109e 0x310c4e845fb8cb2 0x17ec06b8c6110ae 0x18c4273852111e2) (w 0x4665f4811910fa 0x17ee287850b10b9 0x205e429857515fd 0x23ea431c35107e1))))) (q (q (q (q (w 0x1144517487d83de 0x2bfe04c80e2945f 0xe5a2fcc5f90da5 0x17409246d38b66) (w 0x310e652849680bb 0x2eba08cc11910a9 0x2ae425f4ca388c6 0x329e562890e994b)) (q (w 0x46265bc3a106e9 0x15e426041198c12 0x211c1828810997f 0x330e58888469983) (w 0x1392662c2a710ae 0x268c26e4cc98b76 0x32d45c249a389ca 0x320465d84e0970b))) (q (q (w 0x148429b836499a3 0x2116307884486cb 0x23ba66ac1191015 0x11b43404cd785c2) (w 0x336e01f80f699b3 0x335e08c8cd71015 0x46440586831165 0xfc42c9800699bb)) (q (w 0xcd40238a5d015e 0x27841d7843304ea 0x1f0432985dd0756 0x157c3cc841f0fda) (w 0xf1466e88570bf2 0x213442788531096 0x146428f880b103e 0x17dc66b84e70a26)))) (q (q (q (w 0xeae5f48c610232 0x1a2c08c88b31015 0x334208ccc610756 0x2fa466a81ed0a42) (w 0x17e60f289668757 0x138208cc3ab0231 0x46442a43ab83de 0x1a2e2c684c08233)) (q (w 0x2f924b3c0910bd9 0xa544464be588a6 0x33461ac8006911b 0x1ca08cc11913a1) (w 0x14745fb4cd582ce 0x335e0e084c097ef 0x15ec2604cdd86b2 0x163457b85dc99bf))) (q (q (w 0x182408c4ce18aaa 0x338e28c869a8233 0x339607681671131 0x7c60f8833105a9) (w 0x9d412549939326 0x33a620f885499cf 0x33ae0f6851d09c1 0x33b60e58a3f05a5)) (q (w 0x248a01fc03f000d 0x20c2677cc090d3a 0x1a72418c5750b92 0x23cc678c65f0b0e) (w 0x15d444f4cf388a6 0x2bc5138994913f 0x33c6678865a99eb 0x227c32f4cf787be))))))) (q (q (q (q (q (q (w 0x114c479869d19f3 0x254460d885299f7 0xebc42b8cf50866 0x213442c846119f6) (w 0xd42de820892a3 0xc9c0ae45bd80fe 0x2cec650859d0b7a 0x35c4a888470c8e)) (q (w 0x213442c8461020e 0x3ae0758ce48b7b 0x107442583ff12a1 0x11041c885aa92a3) (w 0x1ac21c8c7810f76 0x2cec6508391064e 0x25444238b110c8e 0x11f443d8481078e))) (q (q (w 0x118428785bd175e 0x41c20e83631096 0x1f4c3fa8619098a 0x1f743c687df0e0e) (w 0x207c41a83ff0c3e 0xc9e674884d10b2 0x20441878cf7105d 0x20d430c832713c2)) (q (w 0x56462a432799d2 0x16f609983f88723 0x213a3c0c7d30c35 0x212c1b18503131e) (w 0x315630d841d12a3 0x339623081ed19d9 0x213467287d318a9 0xc9c0f682dd10b2)))) (q (q (q (w 0xc9e4128ce907fe 0x186a058c0b1000d 0x99c0fa4c558a0a 0xbea676c2d505f6) (w 0xbea67bc2d502fe 0xb3619882cd04ce 0xe5a67eca3907f1 0x33dc6764cff8aea)) (q (w 0x196c2bf869c99db 0x2ff44254cf78cbe 0x1f4c0e58461083a 0x340e600820a9a03) (w 0x11ec096808102b9 0x187a682cca108fa 0x216442688511a02 0x31f2193c32707fe))) (q (q (w 0x31f617d82cf04ce 0x1f4a193c32719d1 0x7345af4b95972a 0x17f433184d096bf) (w 0x33560b08cd48cc7 0x186a674ccfd0c3d 0x2e5627b835f172a 0x2c0a680c78d0fb9)) (q (w 0xa3c0394b038366 0x6941098d078512 0x342e0ba84d29a13 0x1202686c14f01e1) (w 0x149c48740838106 0x1554565884e9a1f 0x3446229865f19ee 0x16344918d0f0d39))))) (q (q (q (q (w 0x541d18ada9a27 0x65c5658943055a 0xd7c4258d13109e 0x17fc321864507ee) (w 0xc7c67643a390aa 0xc3c41783a312ee 0x1c743e987f50396 0x131420184610fbe)) (q (w 0x1f5449b8d111022 0x20d440f885517fe 0x11842018a3f05b2 0x21545ff87d30396) (w 0xd7c1e74d13903e 0x4b4099848107fa 0x1d94398832d00d2 0x10e421a86a30d56))) (q (q (w 0x32845748d050b52 0x1184201885b1676 0x18ec17a82b701ae 0x344c196cc2510ae) (w 0x1e343e987f50396 0xb6441a8bff0fba 0x3302351c81f10aa 0x2ba4429858711ba)) (q (w 0x1f4c3fa864708c2 0x2ffc4238303105e 0x20d435186ab998a 0x1a8e40f885505b2) (w 0x26a432f858710a5 0xc0418f833314fa 0xc3c417822914c6 0x27845ff87d30fea)))) (q (q (q (w 0xb3404380728b0f 0xe12166c0f501e6 0x2ce2398c34f0a4e 0x31f23b2c49909de) (w 0x20bc1d1866d063e 0x13146888811061e 0x1fd40e5883508c2 0x24dc3ef871d0fa6)) (q (w 0x1a8c20186250faa 0xcb442a881f09f2 0x1f740e587f50f1a 0x100c41a86250fa6) (w 0xac442a881f09f2 0x1aac41a432d8d46 0x1aae13e8d028747 0x214c427897d1a1d))) (q (q (w 0x2adc18f8afa9353 0x31543e981cb0fea 0xe8c15988cf109e 0xcb442384610806) (w 0xcb642a881f0d46 0x2cc4088587000d 0x20421d1c835015e 0x211c1828587815e)) (q (w 0xcb405a88350746 0xcb6426881f10aa 0xd36687834d1919 0x19ba1d1c515194d) (w 0x1a8e18f84e50b3a 0x82253ec0af13c1 0x33d41d74afb9802 0x1fd43c68d050866)))))) (q (q (q (q (q (w 0x100c30f87d30fba 0x33ec42b863b08c2 0x2ffe42a80d7020e 0x323667b83e519dd) (w 0xc7c32f8a5d1705 0xab460f899f0aaa 0x213c0cb850510ca 0x1e34187882f191a)) (q (w 0x1f7c3ee87f50e3a 0x1184201861f0fa6 0x2ffc4088c2510aa 0x33cc6604bff90a2) (w 0x33144238303105e 0xcb440f883517fe 0x2772196c84d104a 0x325c1cb49dd8b46))) (q (q (w 0xec466982cb17ff 0x2f944c8865f059a 0x22cc34780af08a6 0xb2e17088ef0a3e) (w 0x2db201fc03f1329 0xb364fb840106be 0x113c1cb877b0aa5 0x20bc4c4865f0b8a)) (q (w 0x1e5447f8c5b0aaa 0x214440f819713ba 0xa6c3018ae893bb 0x12644ee88470c8e) (w 0x2144666852b109e 0x1a3c3268c3b106a 0x118417086350c66 0x40a301c327065a)))) (q (q (q (w 0x1dec52e83010666 0x197c417844f072e 0x20ba4eec811061e 0x27744c18b6d861e) (w 0x20ba165c2cb1022 0xd0449d89dd930e 0x3304425884f17ca 0x180c5ed851f0596)) (q (w 0x193431986351876 0x207c19682e1064e 0xfc07b42cb906a 0xb844ca89cf02ce) (w 0xfe41a89e1015e 0xfc07bc307108d 0x215c459869b075e 0xcb419388350596))) (q (q (w 0xfc17088e8807f 0x10041fb403f865a 0x73416642cb86be 0xb3650782cf0182) (w 0xcb63198ce30c69 0x226201fc03f1099 0x239c1c5451f811e 0x12c16e852f0bf2)) (q (w 0xd3c297838a8bf3 0x6ec4ae46038096 0x2ac00348998a2e 0x239e05980068157) (w 0x12c16e893d01ea 0x1f4c0e58a3f127b 0x17e442784eb0c36 0x11842018b951096))))) (q (q (q (q (w 0xfc193885106ce 0x2264446897a8bf3 0x2544025893d01a2 0x100c67287d30c36) (w 0xc9c42a85f903da 0x17e6426803f05ba 0x3332446c8e10f09 0xb74477896f0a66)) (q (w 0xfc19385f91902 0x13442fe8ae8807f 0x1f6a193c8a70fea 0x1d3e1bb85f98e9e) (w 0x322a01fc03f10b1 0x134244cc8a50fea 0x1d5a49ec7cd0cca 0x1fc041495d83a6))) (q (q (w 0x208c1078a488107 0x22940eb84f91132 0x5ec59a49cf914e 0xd8251fc4e109b6) (w 0x841ad46af8d5e 0x187c2fe8c108043 0x2cd620f8cfa9493 0xf6a4a0c3c51281)) (q (w 0x14442f584b90752 0x19444a04c8b8b06 0x1f6c3b08c8b10a6 0x1674425850f0c4a) (w 0x12c24a0c4350872 0x213c0cb86510f36 0x21441d78a271282 0x72c05782990cce)))) (q (q (q (w 0x1f5449b87df0e0e 0x10cc1958ca10a96 0x1f743c6863b1a0a 0x216c06b8461020e) (w 0x18943e987f510ae 0x23f23cdc84b0a1e 0x331c41786ab1646 0x7c4808007109e)) (q (w 0x231c0768183024a 0x10d43cd883513e6 0x341419584330872 0x215c31d885b1942) (w 0x24dc3c68b350d32 0x1f543ee87f50e0e 0x143c31287d30fbe 0x207c42a884b08c2))) (q (q (w 0xffc01f80d7107a 0x2bc20e841f020e 0xef44ae46ab909a 0x306c3218645057e) (w 0x22644cf866f08f6 0x25063fa88a50cda 0x2ea24aec2e70561 0xafc12f8a278876)) (q (w 0x267c3378941019e 0x72c4528c8512ee 0x250623083910fea 0x33c442783eb19dd) (w 0xc3c432882f13fe 0xc4c333885710a2 0x1f7c38e84610532 0x143c31287dd0f1a)))))))) (q (q (q (q (q (q (q (w 0x33da1f5c85507fe 0x75c4fb466787be 0x2ea42d58b3a966b 0x306c1cb83bd0a8a) (w 0x1184219844f08f6 0x137a645c6b10f76 0x179c2ba85e10466 0x196c32f8cf10d3a)) (q (w 0x213c59a88511916 0x229c41e82fb0cce 0x1f743c687d30fea 0x21541ff850f0c4a) (w 0x213c0c189bc8467 0x27ac4cc82870b56 0x152c4178c1b0a8e 0x215c18a843d0fd2))) (q (q (w 0xfac41a80b50466 0x1ac403587bb0e26 0xc941958329108e 0x1e341c88941063e) (w 0x1f7c3ee87f50e0e 0x143c23086250fa6 0x207c40888551096 0x1aac1ff803f107a)) (q (w 0x213420e8363083e 0xfae52982be8467 0xea2f0c1bd0569 0x1b4033466795de) (w 0x1aae0d5896a80cf 0x1f0a4b5cb53057d 0x75c53c49eb83ae 0x1c8c3fd866e94a7)))) (q (q (q (w 0x2a9259aca470b46 0x1d740eb84f50cc6 0x198e39187fb0e4a 0x191c3e188db0cd9) (w 0x198c3d288888e47 0x1e962d184f5154a 0x198c3d285ff1381 0x1e960a281028cc7)) (q (w 0x19bc33686451789 0x1f0e40b86588cdb 0xc9a331c6631669 0x15e455a43278b46) (w 0x144c51f8b35955a 0x322e282861c96a7 0x1d5c3dd83c30d61 0x243a3abca890b56))) (q (q (w 0x1e941804c8d8a56 0x2d44ae47a585f6 0x329e54c8cd292bb 0x1dea667ca99199d) (w 0x11c00382fb145e 0x945ef865299a7 0xb2417c824b0aaa 0x1841cb822d0602)) (q (w 0x2bc6698007145e 0x227c34e42c9808e 0x65c32884b097bf 0x1e6c1a7884f0a0a) (w 0x1fd468287d5126e 0x1f743c681070fa6 0x18ec23084030c3e 0x1e6e1a080d710ae))))) (q (q (q (q (w 0xb244808025122d 0x1e6c41a82b505f6 0xc94219884707e2 0x1e3442d8d05063e) (w 0x1f543ee87f5116a 0x1184201861f0fa6 0x33ec34c88570c76 0x8cc06b8107015e)) (q (w 0xfc40f8855107a 0x245e11487a48f37 0xfdc3ab88611545 0x190c32280cf03a6) (w 0x273c3c1866f1282 0x22942308977190a 0x1e343e987f50396 0x2186201861f0fba))) (q (q (w 0xf9c4a0c8170cbd 0x4ec34e80f30b92 0xbf417d810312f2 0xc9442383f90182) (w 0x1f4c0e58861063e 0x8cc15382ed0c3e 0x204401f881f107a 0x215420184610f36)) (q (w 0x21441ae83ea81e7 0x273c1fb899f0cde 0xfae45281cb0fea 0x143c28589a91095) (w 0xfaa430c62518aa 0x3c21f5c40308c2 0x1c081801b0276 0xad417d87cf02fa)))) (q (q (q (w 0xc7c192884705fa 0x2d443087d307d6 0x8cc20180f3106a 0xfc40f8855107a) (w 0x1b4447e40f18f36 0x564084839f01e7 0x11f423d832b0a8e 0x1e3442d8b3b1942)) (q (w 0x1f4c3ea87dd0fea 0x1184201861f0fd2 0x3c442b863b087a 0x20f442a879b1022) (w 0x30ec3e140f1807e 0x333a081c64d0cc6 0x1e0c33781cd0b3a 0x1e921f5c8a50fea))) (q (q (w 0x1e6e41786d18ef6 0x114c2278811061e 0xd042aa84b090c3 0x21841f8865f12f3) (w 0x214c28083eb0f2a 0x65c08188510fca 0x214c61d88f48207 0x243c32a83f09353)) (q (w 0x144c5a98363069e 0x172433188511206 0x193440f883d1352 0x237428089788cab) (w 0x1f94660885317ca 0x1fe40eb893710a2 0x40c4238ab70e46 0x8cc32a884f032e)))))) (q (q (q (q (q (w 0x1184078881f107a 0x2b1425c4103807e 0x26a433188510a26 0x226442846558c9a) (w 0x213c4ff871507d6 0x40c04c83e90caa 0x3c440f883d0466 0x294a081c03f08c2)) (q (w 0x126445387cb0cca 0x2634565465589de 0xa6432a879510c2 0x306a32ac325108e) (w 0x2ffa331c4610802 0x21841f8865f0762 0x20f41928847063e 0x243c5e48ce08e47))) (q (q (w 0xc9c66687bd0a56 0x213c4d485c909ea 0x21441b381d70caa 0x5fc65346558c9a) (w 0x1f9417d865f1342 0xf9c1f480070caa 0xc9442387230166 0x20f41198103063e)) (q (w 0x1184078881f007e 0x5fe4ae88348207 0x291a081c0f10206 0x20421f4c85b11b6) (w 0xebc66986558626 0xc94423831f10ae 0x20f442883e90e47 0x40c1198857007e)))) (q (q (q (w 0xfa6078817f103e 0x20bc4f082c91989 0xb2642b87e70622 0x1184164872307d5) (w 0xb9c41a88570c76 0xfa401f883d065a 0x213411980f10206 0x40e1448c9881e3)) (q (w 0x1cd2119c1e709c1 0x15e425d42c98b46 0x2440fc821a865b 0x18d20fcc3dd00de) (w 0x11c003421b86ca 0xe341a581f886cb 0x107c0258537140a 0x14cc47741f985d2))) (q (q (w 0x6940d9800687d3 0x196434e8291049a 0x3304417877b0afa 0xfae1cb8811061e) (w 0xfaa391c517097d 0xc3c4178cf1089e 0xfae0788cfb1022 0x3332338c5030ce1)) (q (w 0x21e448c821b03f2 0xfc1f5841f05d2 0x11458141f981e2 0x1202022c3e1000e) (w 0x19c43ab88fd10da 0xd04668884f0a06 0xebc02380448437 0x1fd442d8325108e))))) (q (q (q (q (w 0x187c18987d31022 0x11653e885707fe 0x21441d780890435 0x24dc0e5884b17fa) (w 0x1f743c687510faa 0x18ec2308ca11676 0x216c19288470656 0x100c30f87d30fea)) (q (w 0x298c003421b90ae 0xfc410d8351075e 0x10cc21c8435108e 0x216c682831f064a) (w 0x1f4c3ee87f50f1a 0x1184201861f0626 0x18ec06b8a7d008a 0xfa4666404590ae))) (q (q (w 0x11442a891310f2 0xfc41e81f901e2 0x2154489896f106a 0x7e401f883d008a) (w 0x3c44ab80f1106a 0x1162628366807f 0x3c60d281e7042d 0x168c45387f51759)) (q (w 0xfe01f884c83f3 0x8ca01ac0350d51 0xfc42c421b8a42 0x8ce46789b8807f) (w 0xfa61d083a50961 0x299a1f5c96902e1 0x164432f4671926e 0x1cd629b88728b23)))) (q (q (q (w 0x1f962be822d0499 0x39236ec75d0db9 0x11541cb475d9802 0xcb6296832c90c3) (w 0x197a361c6c30ed5 0x974268476b8b16 0x226616b895290db 0x1daa46dc2d70561)) (q (w 0x143c105445588aa 0x160c2fa476b806e 0x235e46b899e91df 0x2c9248cc1af0975) (w 0x13bc5604953837a 0x158c12849698932 0x297c31142518326 0x27f454e4979954a))) (q (q (w 0xefc23449a9914e 0x1b6c3808abe877f 0x27f6080828a939f 0xa962108b590549) (w 0x33fa210c2e10c65 0x772502c659196a 0x1bd40ef4a678dee 0x2c6c24e820f0eea)) (q (w 0x287c4d44a7d8952 0x256a4d4c35f0396 0x256e29682e50372 0x39248ac2e91229) (w 0xa240394ab795b2 0x176c1cf83cc957f 0x142c1044ad98baa 0x99e13388289607))))))) (q (q (q (q (q (q (w 0x1e0a010c3b30041 0x4643c743b38232 0x1e3e30989f68f07 0x452414c4fb17b9) (w 0x110c62141158c0e 0x294e2778a5293ef 0x88a49cc4e91271 0x184c5be42238c92)) (q (w 0x7e630681f88c93 0x2812193c60d064d 0xca45464a058d26 0x2af60648abc951b) (w 0xb2a58dc4ef17f5 0x13bc12842cb8c26 0x90e036824284a3 0x294a345c1ad0d15))) (q (q (w 0x156411146158c2a 0x294e2028abc8447 0x2c6a55ec55f1951 0x9fc1284b1b8c0e) (w 0x258e28b896284a3 0x4c4097899f0581 0x25aa097c7f5114a 0x1fd445285a703a6)) (q (w 0x74e0d882b48263 0x1eea4b5c1ed05a9 0x1a545bb47bb8df6 0x20064f98800964b) (w 0x2b7e18f859d15bd 0xe5a5a9c13d01a5 0x18ba5accadd08aa 0x1a543f14b778d22)))) (q (q (q (w 0x2ce0598cda96fb 0x2a6201ac02f0069 0x326c6524bad8b3a 0x2f7621583f69793) (w 0xde25bec41716f9 0x27ba3c5c4810f16 0x16242fa49ef85be 0x2fee05c812497cb)) (q (w 0x133a582c0cb1609 0x160425c4bff893e 0x6e46248b2c8b03 0x27ca60dc52d10e6) (w 0x2b741cb4c4385ae 0x32662298b589893 0xc025d3cba70cad 0x14843174ca58a9e))) (q (q (w 0x32a65a783fa994f 0x21d44fc88d71745 0x235e2958b7290eb 0x34a5b9c31f19a5) (w 0x2472069cced1322 0xe14045804d0036 0x106c295834f0716 0x101423088748117)) (q (w 0x6c417848758196 0x237e20288de9747 0x17ca5cfcb9f0fa5 0x101c30d4ccd8a6a) (w 0x2c642564ccf8a06 0x70e05b81c299b7 0x17205bc0b70bc1 0xe5c44780730896))))) (q (q (q (q (w 0x1e7a02ec22f0462 0x13bc3b2819318f2 0xaf609582bc8463 0x223e1e9829317c9) (w 0x5e24b9c17112e5 0x80a0bcc18503a2 0x17020c2c5010326 0x19625f2c55104d6)) (q (w 0x24ae33d8cb51256 0x2e8e15a8ba30561 0x8fe2ea823f0405 0x12e263cc2f305a1) (w 0x2a822c5c95f0b16 0x2c124afc9c116ae 0xcd449549c18c2e 0x136426b83889257))) (q (q (w 0x1882550c2d50d02 0x6cc01348e391c6 0x17f44a54b058082 0x1a144964b578ca6) (w 0x48c042812099c3 0x339664984c099c7 0x313a677c5331701 0x2f52627c4590b3a)) (q (w 0x66c1224bd58ec6 0x28c65188cd8848b 0x21da66cc35f1381 0x11644704cf1991e) (w 0x2ae42c04cf38dae 0x309c55f82148b03 0x6d41a784c2957f 0x6d465f44c38a6a)))) (q (q (q (w 0x32fe2bd84ba984f 0x9c2c9822d0495 0x24cc3ec402780c2 0x23d22c9c1b3139a) (w 0x32742d648f58d12 0x181c471878e9267 0x4ac63d48e3880e 0x31ee0cb820a939b)) (q (w 0x18241af84f709a5 0x4d609a8782993b 0xf5a67ac17b059d 0xf5e038833d027a) (w 0x1c3408a2f0d75 0x1aee19e814107ae 0x2c4e1638b1303e9 0x20bc67bc30b108d))) (q (q (w 0x4140914cfb90ae 0x331c05b800699ff 0x33ec2298cfe816f 0x4fc19a8a3d010a) (w 0x1362042c0b70176 0x28241b38085170e 0x2160758b530176 0x4fe04780871541)) (q (w 0x14ec34085e30cf9 0xe242368c43027e 0x28240b88087011e 0x3ac5a9841b0176) (w 0x1b4c34f413f810a 0x13226cc45308a2 0x178c1eb8389000a 0x13603685b50bca)))))) (q (q (q (q (q (w 0x48c0bd824915c5 0x13434f88c70cbe 0x19f426c83f1010a 0x50450782d50d02) (w 0x282409e81610276 0x19f2026cc430176 0x2d9c042c68109b2 0x13409f83f108da)) (q (w 0xd9a026c0bb1412 0x23c1c783870a36 0x209c4b9869f010e 0xfc4229811b16ce) (w 0x338a09ec0bb1412 0x5c41ef813f820a 0xcf419a813d01d6 0xb52075c0bb1412))) (q (q (w 0x4744e581471626 0x1c419e89910d76 0x2162238084827b 0x11b4042833519f5) (w 0xe5c00f83df027a 0x11442238453037a 0x2ec46d88c716ce 0x33ea09ec00713e6)) (q (w 0xcd4229813d198e 0x2d9c223846d010a 0x7c4aa413d8176 0x51c0a5811d05aa) (w 0x4f419e80850282 0x21646380bb16ce 0x28c209ec2d7036d 0xcd417d899102fa)))) (q (q (q (w 0x6de46380b719f6 0x14144e187030ed5 0x207c405884b0326 0x33ea124c82f109e) (w 0x7c4754367816e 0x1740a180071326 0xbec17e899101a6 0x6dc1b38335118e)) (q (w 0xb6416b80850176 0x231c0e18b0880bb 0x136075804c81a7 0xec41db8a15024a) (w 0x197c16c82db0176 0x2145ac865b0d0e 0x41400f806681d7 0x285200fc121024a))) (q (q (w 0x196c34382db009a 0x153c3c9801f16b2 0x197c16c83970afa 0x2ec04288c701d6) (w 0xcf409f8a3c809b 0x940e3817b05aa 0x1e4c00f8b53009a 0x3ac1cb857d0a9e)) (q (w 0x2ec463865f16b2 0x17416c82d7010a 0x150a00fc0bb0562 0x13627084e50b6a) (w 0x213c4178193103d 0x21606a80f480cf 0x342206ac52911dd 0x55c46f40eb83ca))))) (q (q (q (q (w 0x11845d7884a81eb 0x4861f883ff0836 0x4fe01f81191069 0x10cc46f41b7816a) (w 0x6dc40581570f22 0x2eca0dbc84d0cc2 0x32c41e81ef0d46 0x2e41fc80070182)) (q (w 0x183c3ff877707e2 0x136c273837a8387 0x19bc336859d0742 0x215a16ac7ff0ea6) (w 0x16742a6854b0cae 0x18ac31684db155a 0x20f416a831f05a2 0xfe406080cb01ba))) (q (q (w 0x1ffc3bb85c90cc2 0x198c21983c50c1e 0x10145d7815b02aa 0x316442884610f22) (w 0xdec1a081c285ab 0xb54640881f0a1a 0xfe406580dd107a 0x10cc42881571022)) (q (w 0x198c1e28c59175e 0x1ddc3a9884b06c6 0x1014230860f0f22 0x19bc12c8ba88387) (w 0x75c46242d58cd2 0x229c45285a309ea 0xd9e2088c5485b3 0xfc405884d10aa)))) (q (q (q (w 0x9fc0c243898cc2 0xfdc0678aa2830b 0x281442943d787f2 0x14ee12e89ba89b3) (w 0x20443d28309108d 0x251c30e43098176 0x178e280879911ca 0x20ba2f2caeb0cb5)) (q (w 0x1c0d5817d0612 0x1e9466043098046 0x3312343c8350cdb 0xf9c3d286a3930a) (w 0xf9c35146bb906a 0x7240be86bb008e 0xc2441a8023038a 0x1aee0d680068d47))) (q (q (w 0xc2441a8023075e 0x20423a9c6a30da7 0x197a0dbc453036e 0x20ba46dcadd15fa) (w 0x204418788eb96c6 0x1a8c3a988db08a6 0x24823a9c309106a 0x21f442848ef8046)) (q (w 0x1c5c08a883d10fb 0x1554427885509fa 0x1c32f81a900ea 0x211c40880af08a6) (w 0xebc1818311061e 0x2640c188ef105e 0x1d4c18488350046 0x23be08c89268ea7)))))))))) (q (q (q (q (w 0x316c42883630435 0x8c00381a5105e 0x1c644508309106a 0x60c16f883d128a) (w 0x20d41b487530132 0xfa4a3c84f0612 0xeaa4aac96d0d22 0x25ce565885106c6)) (q (w 0x19743348cad1505 0x25cc2aa85610b9a 0x33142298c750c8e 0x1adc4508a9315ce) (w 0xab438a87190fea 0x202c17588470536 0x26434380af008e 0x13fc41a83690232))) (q (q (w 0x23cc6624647903e 0x18a43368835008e 0x7140e4817d0c8e 0x8c0c1884f128e) (w 0x191e3a98309106a 0x1d4c25a86290cb1 0x196465a8ac2896b 0x6dc5ba88108cdb)) (q (w 0x255440588db08a6 0x2134336862b1522 0x46404c881f16d6 0x12d43a98309106a) (w 0x191c01188cd0c8e 0x236a0dbc6470da6 0x1a1a25ac6d307ce 0x197c083844f0ef6)))) (q (w 0x1cb442b882f0636 0x1eb42aa855f0ac6 0x12d44278c6d0956 0xab4300829b108e) (w 0x1f7c3ea871d126e 0x6dc42a85090c3a 0x20d408c80990306 0x1b78612))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15717659148632994053505028),(12,574470677118281420653844545669),(14,120960775782469),(15,140200014946461),(16,125357748953229),(19,41875550108572500209479062399088656517),(26,22064925534484117701410825),(31,139653010366582),(34,1630311),(35,102815948365981),(38,631424381959782739940690165926),(39,4056937535863762914958918949142660),(40,237708971094869586091347935236),(46,9408974486415076663453),(51,125355869667365),(53,222654191878160),(58,75262532114492191258148977),(65,12986944728738331762705),(66,7969822202239789465736),(68,1040434329870999715),(69,9187509983536232071320),(70,12819243169),(73,1396149973036736537),(74,93696104699460626340290579),(84,1254504710997364850692),(85,89070979195029),(88,99516675203221),(89,7969822190145161535621),(91,12148121757),(105,15369412765),(106,77380144817418470874783913),(117,55617339989819574940057736),(119,55617303037778584380014728),(120,70126220726139199461548168),(121,69288483996732086858707435071008358416),(122,12987079838376688590873),(123,12483272757),(127,10404391531424638001170),(129,6899870508621260685452),(138,544994935452770340),(140,974901),(144,7140024741123103977690402392907808),(150,14093884496544901898271),(151,124826276879664029095944219),(152,1022576860198437413784872411177),(154,11437409201753074081823),(156,130869688240410236721250326),(158,824258248953725061),(159,139653010587801),(161,10403119255),(164,4464621029227231617069),(174,1697249090063535636496),(175,3541982045879048306704),(188,15237474508084322050083),(191,16711360564),(194,10920981453922304860198),(204,89464348029139843910148101),(208,314461253050871264273196482600),(209,30225064149928122012286980),(219,90719709438025),(221,15369314469),(225,130573175897718410271531033),(226,1026919682631073957),(229,3383639),(233,99517413531796),(241,788223404620939427),(248,1040434330542137494),(252,124826276857169123924820030),(263,1396170314471628838),(264,196271349375080),(269,1121523314097201315),(272,46524764840704485379734106967715774468),(273,126941380505638513257439277),(274,562195986370959680856852267883732960378914),(280,37782732347126299540922406),(281,127008962584757),(287,7464659628803284817345571587432486),(289,4219248810406530747288944932692101),(290,107598382906348209667743789),(291,1396149973036613654),(292,68916151190374851864895536),(296,4685981958111746170921),(307,100067035119783),(310,11437512780695071825939),(325,132503030833310),(330,132503030800542),(331,100617462030500),(335,11363649242107258019859),(338,9187564039926101377176),(350,10330573032681254363156),(354,136901345747107),(356,38387564200851425169113133),(357,1540287703919870025),(358,338952810350571109196035614696289189216329),(362,7748194941032286974245600827260944),(364,124826276857168570947543062),(380,71333670855769177309012108),(388,12148056213),(400,11437512782895236112425),(401,11437512782895235981337),(403,124826276857169123925016614),(406,9335174026812233949348),(422,16175112393),(434,102815948316804),(435,113643491687321268010688537),(446,534850852836411352306643288212),(447,7646768034711021319128903059800084),(448,1071983719471456422),(452,113648177637711845799010345),(456,106389051217824415410790417),(457,222658218901580),(465,139103724937417),(467,128452353245149422426816524),(469,1044962120432017571),(470,89464348029142592689324040),(471,16912842805),(473,1396149973036736550),(479,314470926044028333224708390928),(488,72846488485888830138253452),(491,6936876269129219419150090802413584),(497,136904768544952),(500,13134550210374026240036),(501,1008909131673960592),(528,1153058408301519001),(535,14093884491596093153335),(536,15643388465343460237338),(543,3911142140323983622172),(554,139103590523037),(564,4685950428514630352912),(570,7727912532637671866965966688362585),(593,14499618279578013556770),(595,153825576474970834251205878551478620389401),(602,15369281685),(606,8707908163811694452905),(609,1085493417767968937),(620,16980385904),(625,9187550532425552830630),(655,941353489472430230),(669,4648863265239786045456),(677,14093884498194169970782),(704,1085496168627871949),(706,139104395829405),(707,10268876828),(709,1153060608398893261),(712,139102986543277),(713,8892123372181519573125),(714,1135039063399366828),(717,31435650307131915578294289),(734,12618104422856315625503),(741,63477776521382655778766344296101273688),(743,38388006967742994066374705),(748,13577312605488510410769),(752,99517413359749),(753,15532703507747539623977),(754,139102985896032),(764,3088713),(765,1080973869852729385),(769,8449581673792694198425),(778,13208364209366676987945),(785,1693419987928932440),(796,1153058409375269017),(804,1860043276859023382),(805,122106156919098102325657658),(810,10470006837),(817,12987079847173117673545),(819,49186790657690541945617043362045624329),(822,17181941989),(823,1720444884026638398),(824,1032535084037082625523725926420),(826,38388007003780587983773788),(837,1139536612960870563),(848,2804229396312455528452),(849,125355601207445),(850,216056316706820),(851,218255339962372),(852,16624242828372074685399044),(853,8707705475438841536675),(854,217706389553168),(855,3763460089244863840260),(856,224853215133712),(857,4464643547225368592420),(858,13023932792477925818390),(859,3481897),(860,3547417),(861,125905692565636),(864,21762361988639290457923588),(865,2760969),(866,3219725),(867,3318029),(868,213858098855952),(869,215507366297616),(870,129661279064764051601522700),(871,220455168622608),(872,112162736808092),(873,138553834381461),(874,97318457319579),(877,3449113),(878,2941209),(879,3514649),(880,84628386370159656615223316),(881,3219739),(883,3416349),(884,3547421),(885,15827855906080555753498),(886,141304223744112),(887,562166743172481012388667231381406129405982),(888,6287839149721668752245907385352196),(889,106389641527147773028442129),(891,3252519),(893,3350823),(896,3449129),(897,3088681),(899,3547433),(900,3219755),(901,3547437),(907,4464580470439084851220),(910,3547445),(911,170982179258472),(913,1040457421158686884),(916,3547447),(917,3219773),(920,8892362086603887812806),(921,3350847),(922,1121515067961434281),(923,3219781),(924,1337635617702215768),(925,3219821),(926,3252549),(927,3318085),(930,3252551),(931,111225344864159679268397065),(934,3449161),(935,113945095817803035383988232),(936,3514697),(937,101166143938673),(938,206716709838952),(939,274854729019146898384798203934),(940,217710416576588),(941,191871893323852),(942,7140101456227307312058351917121553),(943,224307486343244),(944,3481969),(945,3514711),(946,13134644787066249257001),(949,89464975092337560468619289),(950,89464311009554755215458312),(952,2810185),(954,216061149134924),(956,4464621025928092917792),(957,112162736808107),(958,1085464278830760076),(959,89464347790447414392070149),(960,1855549574849822808),(961,1396149973036736534),(965,2109610787560398836092710112460808),(966,3514721),(967,1612345298226061350),(969,140200283398314),(971,3088741),(972,3449189),(973,112162736668716),(976,2393604140929220610521119094079558),(978,12550750364),(979,1396215944204165145),(982,218256615301124),(983,109961364316249),(984,103367511432038937604317223),(987,2324550991755692195856),(989,3006759),(993,17181941872),(994,125907840114851),(997,1860053724232958002),(998,1878068122742439986),(999,12215083159),(1000,1148547113166889158),(1003,3088753),(1004,8707655931444424056965),(1008,89464237222574612355031048),(1009,1153058409979633880),(1010,9335110950025614958756),(1012,4686036011203349413976),(1013,89464347821972611783745544),(1018,3383679),(1019,3023145),(1022,560827880870206876951203562046921974186072),(1024,828761847439261720),(1025,100617461932185),(1030,10957874945921974403120),(1034,9372085521654668328988),(1035,16980484208),(1041,11437445230550092947478),(1042,12282405017),(1043,100617461899412),(1044,31133566426172603503026198),(1046,1860039978726645785),(1048,139104396091436),(1057,10604470301),(1058,17047142519),(1069,1720444885033295934),(1072,139103926198429),(1073,990910678767403141),(1074,12986944728738331598869),(1076,10330901809197545078792),(1078,886400735498763035597200678959),(1079,99136086636484344523857988),(1080,1139547610023395481),(1081,1121523865061089449),(1082,4686004472808730976281),(1084,136904701190297),(1085,12986944728738331992096),(1086,828762947690102886),(1087,12986944727089064181789),(1088,106389641527145573267013661),(1089,108203030288100962167349295),(1090,1540284403572727833),(1091,12148088997),(1092,886458763938104537795170590761),(1093,1121515067961417897),(1094,1589835545956778006),(1095,9445818460806594273425),(1096,1807988108998335512592),(1097,3416373),(1098,3088693),(1099,14966800539),(1100,100617462063273),(1101,309521886523486864888958779480),(1102,3911115109376611991556),(1103,16980517101),(1104,3481957),(1105,1153058409979240617),(1106,3383607),(1107,3383655),(1108,2941285),(1109,1153058409375244457),(1110,1153058409375260853),(1111,3088695),(1112,140754199969945),(1113,140754199961753),(1114,3416445),(1115,15705317597),(1116,1153058409979224233),(1117,140754199945369),(1118,1085495068914524333),(1119,1391678813230661720),(1120,126456052408487),(1121,106390084249006641569333277),(1122,886458763938104537794700689430),(1123,12148048029),(1124,21762362033678585266511876),(1125,101167217803417),(1126,125905424130180),(1127,15369412773),(1128,886400735498763035597200613417),(1129,17181941869),(1130,3449175),(1131,140754200338633),(1132,1044962120432017577),(1134,16980476061),(1135,12987079838376688615449),(1136,1860051523599007766),(1137,4464580496830585446438),(1138,3449209),(1139,10872889493),(1140,12349513881),(1141,15369281580),(1142,314474553079768624539298766873),(1143,1693419987928916021),(1144,1153058409308528824),(1145,17181941917),(1146,1148554810352247000),(1147,127558718529700),(1148,12819038359),(1149,101167352037528),(1150,3911115109377417396240),(1151,13134590746619634556964),(1152,15369412756),(1153,1153058409308528856),(1154,1153058408301519029),(1155,101716973527080),(1156,990910678432129177),(1157,129757741654185),(1158,141304359002208),(1159,129757943210185),(1160,1693419988264558695),(1161,101716168220792),(1162,9335174025162698072217),(1163,102815948365980),(1164,1062977070777671843),(1165,101716168220724),(1166,127558718398628),(1167,125907571646628),(1168,95119098552452),(1169,140754468774061),(1170,97318121373740),(1171,1693419988264558693),(1172,206716307161185),(1173,1153061709319463095),(1174,140754468872365),(1175,13909281931324297969696),(1176,136902687924377),(1177,38085295888491165784457232),(1178,101167217844387),(1179,3416421),(1180,38387564200851426981093421),(1181,34155881083305464107999273),(1182,69293270697399284300674629491608666150),(1183,812120101421584147896101642248),(1184,16980344944),(1185,13134626772667739963428),(1186,1387138925356941332),(1188,1697886199932551188),(1189,107598567396306946577735716),(1190,127556839047268),(1191,13135108667723607474212),(1192,8523296574899160555625),(1193,12148121765),(1195,12148088985),(1196,140754200355017),(1197,75264081780615867719270552),(1198,16711590041),(1199,31133566412665653045903401),(1200,1139543212245295273),(1201,1139537714687090857),(1202,99517413482644),(1203,77380144857966264442298513),(1204,13134568225872583958569),(1205,1040435979809530006),(1206,1148557009912398040),(1207,136902688047273),(1208,881479806860929592300569116708),(1210,140200283332781),(1211,1720444884831969342),(1212,38387896323316145659248702),(1213,131956697145449),(1214,139104126632036),(1215,12482682925),(1216,140204713124060),(1217,16980484269),(1218,16980345005),(1219,16979959965),(1220,102816619552941),(1221,111225344855152482161369129),(1222,16980344941),(1223,1040457421292904614),(1226,842273747243344016),(1227,792728653582663789),(1228,12148048025),(1229,1396185707433091094),(1230,88521223381088),(1231,1720444882952634419),(1232,1144046262788399291),(1233,130857387237542),(1234,111225344855152483302244369),(1235,107599010140683813456879657),(1236,1022594089789466192374066249801),(1237,1085496718383685828),(1238,11363649242107861958661),(1239,1062976521021759651),(1240,1085496718383702182),(1241,1085496718383702214),(1242,206716709838936),(1243,127558718136453),(1244,127008962584740),(1245,4648863265240255807504),(1246,89464311135655545251635236),(1247,13872496543862660800585),(1248,1860035029313708057),(1249,1693419987324706841),(1250,99136086609449551411879961),(1251,500950147141096248461446815653474203107376),(1252,36573843362444225194147860),(1254,10330573032681254363144),(1255,69954355694689031828026705914550755336),(1256,1491063),(1257,13872496543862593617993),(1258,1062976521021759652),(1259,84628054328766330044620820),(1260,1153058409174204617),(1261,106389641527147772021833753),(1262,16979828780),(1263,32644797613767974376046633),(1264,16912711733),(1265,2109588490735310581555671108599816),(1266,18777394181725372475888011872353550344),(1267,106389051208817216625811481),(1268,1085497268072390820),(1269,11437553339481406758953),(1270,299617156803705809000379121700),(1271,1121523313560445097),(1272,1400686012485402712),(1273,12349513885),(1274,13208440776058035019846),(1275,9445746394416463216788),(1276,1396149973036711961),(1277,828762948092846232),(1278,8892172913976712339611),(1279,11363649243207575085076),(1280,16624427273292065200537604),(1281,3800475185030400983044),(1283,89464347821974261319671843),(1285,11437512780696078565398),(1286,111230509966011119845376048),(1288,136905372737737),(1289,89464680070535919931039752),(1291,2941225),(1292,1121495824360251525),(1293,34155954856779207206838340),(1294,1148550411701772486),(1295,1540314093608173638),(1296,130857454583910),(1297,10330573028282805157896),(1298,1693419987928916056),(1299,314473948026526950027279179792),(1300,14093884498194169839678),(1301,12618104424505784598598),(1302,990910679035838597),(1303,118761014403205),(1305,10847185470978571690018),(1306,1693419988264558633),(1307,111225344855152483302449200),(1308,3088727),(1309,4464643547774252007446),(1311,8560329690579020873893),(1312,206716307046455),(1313,170982179258456),(1314,9445818464105129156753),(1315,11437445230550093045801),(1316,304569824024164937494312976420),(1317,38085332565780143012126750),(1318,178677753790540),(1319,1153061708111863998),(1320,8892375604548789969065),(1321,531478084424245256),(1322,38387305910391851851169808),(1323,13872496543862459400265),(1324,15436529783),(1325,4686036011203349512284),(1326,129205368479917),(1327,3137913),(1328,1058441031329284259),(1329,104466155413667),(1330,13872496543861586862121),(1331,14646958014196714102818),(1332,92919001325640),(1333,10920940910530273771537),(1334,14499703850169755476044),(1335,2988593241614409072670),(1336,71939609518613187676946601),(1337,4259943249667425820696730748161635561790423081),(1338,111225344864161882050404429),(1339,12618104422856315559961),(1340,108203214782563847118823462),(1341,13208440776058035019814),(1342,32521868193137626719465416350836320351058187894824),(1343,13134626775416653520932),(1344,206716307120231),(1345,141304224751712),(1346,13577871053491303743536),(1347,1153058409979633848),(1348,34156065550755547924774942),(1349,34156213151728635316871185),(1350,38387896287255459245973545),(1351,2695465),(1352,141304224751742),(1353,89464679944432381115793433),(1354,84628386437713650757304337),(1355,38387305919409498479771664),(1356,1121527164602753190),(1357,10921224649951181832200),(1358,108203214751036998446268454),(1359,2292179711696442697310855957446664),(1361,3763460089245669244944),(1362,14093884496544566927422),(1363,99139259480963673854910532),(1364,13577880060690827116592),(1365,4685968447862754517065),(1366,9372026982013452738758),(1367,136901480063140),(1368,141303956119664),(1369,1121523865061089461),(1370,1121526065091354788),(1371,693303852728149318016837033992),(1372,15705350341),(1373,616563659587973295451311218838),(1374,127244054745455832122859556),(1375,70124486718683272657010846),(1376,107598382910851810972770345),(1378,16980484325),(1379,2190757759251544668352068463411268),(1380,33853834064321745101848592),(1381,13134568225872584024105),(1382,31133566412661804620914708),(1383,2587200896837556295347752161039568166642761801),(1384,124830151204862004619362392),(1385,732894658104812587947611463705),(1386,136904835670118),(1387,136904834859080),(1388,7464758664006427647793953608433680),(1389,3911115109379162546180),(1390,139103993372892),(1391,4847968826755652556393751635623984),(1392,732932442903541832069157298212),(1394,111225861386506195044180016),(1395,13134590746069945851940),(1396,14093884496544566927454),(1397,141304223744096),(1398,89464347903035205851840537),(1399,10920940892388331929605),(1400,127558718169252),(1401,13134568226422339739683),(1402,1765480877145907216),(1403,94565583691817),(1404,140754603065407),(1405,58492035665299827393081979990855434257),(1407,10330847766002016632840),(1408,89464347776934416151093256),(1409,89464975272481545563455496),(1410,59243748495756043683463301),(1411,732891936841059273721734422549),(1413,15369437365),(1414,14020088513050473889869),(1415,14905473641656705450000),(1416,12080619579),(1418,402943173672859391269022351191967659212808),(1419,8892402627246401446051),(1420,3726688208735562776580),(1421,36573991003988746660323369),(1422,33854018603831622046941233),(1423,10920972448372451778596),(1424,12986944727638819987479),(1425,13134563722822712401961),(1426,136905372737720),(1427,136901681406077),(1428,572010482949873689),(1429,15237560108917264834610),(1430,1121496924677243028),(1431,2810167),(1432,1148554810352263366),(1433,8892375604548790034605),(1434,5152358512251890443229870006255780),(1435,8560329690579020873890),(1436,107599010100150317097525289),(1437,1720444884832075873),(1438,2892057),(1439,59489240992254490302778614926650261545),(1440,2576168112700828914875934930878544),(1441,1121523315305283753),(1442,314470925933374899177314893846),(1443,75264155698189951728230509),(1444,32644797613767974040477737),(1445,1193495687527440388),(1446,4169428086949006385193),(1447,1697253590914048327684),(1448,1058448727910678691),(1450,84628054184646193965113349),(1451,7708197100478707265417795000934436),(1452,139103590645917),(1453,140754602549415),(1454,140754468872421),(1455,124827752619213018826031174),(1456,125905692565666),(1458,1148557009912266936),(1459,136901480063124),(1460,314473646385435442063948390448),(1461,16980582625),(1462,11543158813),(1463,84628386437707053687554068),(1464,824258248953847960),(1465,972880335460343871),(1467,1139547610493493464),(1468,130870389266233430349479961),(1469,139104127385773),(1470,136905372786913),(1471,99517010829460),(1472,140754200363233),(1473,16980459741),(1474,17181941933),(1476,111225344864159682825420845),(1477,111225344864155832655675433),(1478,140754200109225),(1479,1153058409308160169),(1480,140754603065568),(1481,1153058409375408312),(1482,4464643547224898994249),(1483,34155954870293305160704032),(1484,12618469227620675026966),(1485,84628386370166254490329113),(1486,129757943210201),(1487,113945612425733335698653254),(1488,140754200436937),(1489,9150404815209532424340),(1490,14093884494345342271579),(1491,9445872506202958373081),(1492,4686026979260921790480),(1493,7748194939520871458821082179813392),(1494,1121523314298503279),(1495,106389641527148872540430368),(1496,12147916837),(1497,1040435979809480854),(1498,1121528813735936164),(1499,1711436585126035507),(1500,37783396461468940426248280),(1501,99136086636479396184662024),(1502,2292179711696774774715384676401169),(1503,108205022599515166275854406),(1504,106390084249006641569308697),(1505,111225861386506744732852297),(1506,38387564236874176417480720),(1507,4685981958111075434569),(1508,132506722279588),(1509,65289410742128095838478472),(1510,124836238139509019974737924),(1511,1711436585126092892),(1512,940942028867007175288410570820),(1513,1153058409308151977),(1514,15827837896629580013590),(1515,3911146645022182850576),(1516,12138489076939867340822),(1517,1121523316177961144),(1518,12618104422306761343046),(1519,9482770507296927490272),(1520,118753497489429),(1521,1148554810351878313),(1522,131957436235947),(1523,14646867932857311076356),(1524,1884279),(1525,860287595661549730),(1526,3837386678229071609881),(1527,127558718357541),(1528,12349513749),(1529,1121528813467279513),(1530,103367511472574634463404054),(1531,77380144857966264374894761),(1532,113945612425733335698423846),(1533,990879889488969861),(1534,12618104427804520808521),(1535,108203214782565496453390406),(1536,12986944728738331500553),(1537,1459221259950268425),(1538,13577312604388730216457),(1539,107598382910851808959569961),(1540,1139543212379906244),(1541,108203214755541699262816303),(1542,162181052350480),(1543,7969822189595405746312),(1544,13909331477518141374500),(1545,299617156656059768576068075556),(1546,106390158035981287140491293),(1547,12986944725439259844629),(1548,1693419988264427545),(1549,1121522213579038889),(1550,106390158035981287140098077),(1551,6247281772059056059876542721064980),(1552,84628386370159656816549908),(1553,13221798050),(1554,16911867933),(1555,9335110973116701319337),(1556,990902432094724249),(1557,70125113957525223174865049),(1558,108203214796077944535818278),(1559,38388006967746293205270566),(1560,115457101795695840645857311),(1561,970660447901533819813868453904),(1562,13134644792563942072356),(1563,1148557009912398008),(1564,141303955308656),(1565,141303955292272),(1566,141303955308668),(1567,125907571744937),(1568,1044961022195327139),(1570,819750800968704165),(1571,8560118009301034123397),(1572,139103590645964),(1573,10470006843),(1574,12148031637),(1575,591802740230241978952446304281),(1576,12618144968447705677894),(1577,32040260867454665727688722),(1578,13872496543862459400233),(1579,1071984270166532259),(1580,572019281996030025),(1581,13134590743870720876589),(1582,10872922261),(1583,104466155241623),(1584,2080887),(1585,16980475997),(1586,111225344864159682825412653),(1587,1071983718397452454),(1588,1040457421293019305),(1589,463910897484898329),(1590,107598235323386771469148165),(1591,1085496718316232877),(1592,828762947891413055),(1593,10330613560679719968788),(1594,139104932823166),(1595,129205167038618),(1596,74960411403112717592232086),(1597,89464348029142593159110664),(1598,8486358060652280864936),(1599,141303955193952),(1601,1860043276858998806),(1602,1540282755513245718),(1603,16175177901),(1604,564555670680316749599629361193),(1605,1693419988264460329),(1606,136905037226185),(1607,16175177957),(1608,1787958191875989522),(1609,15906676909),(1610,1693423287000637465),(1611,130307900031163),(1612,16980418717),(1613,1085496718383685796),(1614,13208413748962376884262),(1615,84628386437713650757320721),(1616,14093884496544902397999),(1617,106389641527145572998578207),(1618,130307900006554),(1619,1153058409308422313),(1620,6936876264897093417611273548464132),(1621,36574175336292354722398233),(1622,314470926044037348120745877545),(1623,812120101421584147896101838865),(1624,141304358969440),(1625,141303955308640),(1627,812120101274010199155186147398),(1628,1153058409308135593),(1629,136903761911961),(1630,107599010140684363212816420),(1631,1058473471150235812),(1632,12483526709),(1633,12483723389),(1634,16912957493),(1635,99517413482653),(1636,1148547113099509926),(1637,1035897740867674185),(1638,77380144857950869198864553),(1639,1693419988264460361),(1640,15369543842),(1641,972881985667440797),(1642,95668317429913),(1643,1062975419295572101),(1644,15237474524029119815705),(1645,7220795340956863731536012347850756),(1646,129757741424773),(1647,1058471819668201636),(1648,140204713058477),(1650,125907236135076),(1651,779216205030457393),(1652,545000432406822934),(1653,1085494517078352041),(1654,8486358060652213633174),(1655,1153058409979584681),(1656,1135037413594202224),(1657,1265634098757173270),(1658,855785096552423587),(1659,12483272749),(1660,16980517084),(1662,1697921937013669910),(1664,3088737),(1665,58492035665299827393081979990855417873),(1667,97318390276254),(1669,886400735277397600362400358435),(1670,7969682573058819293217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5a18dc5cd1379 0xb74489883d09fa 0x1c7433845cd8132 0x13f447787df0faa) (w 0x2a0c1d746478132 0xaf40ad806a8ce3 0x1be4338840501c2 0x24c161825d03be)) (q (w 0x316c42889590196 0x1c6445286df1142 0xa644a287150e36 0x191c42a82df107a) (w 0x5cc0d2882f0ac6 0x6dc42581190132 0x1a8c2e6880b03f6 0xc2441a8753109e))) (q (q (w 0x173601180070306 0x191e2e680230d75 0x1b4a338c023000d 0x6dc425890f158a) (w 0xc3c40846878b9a 0x14ac17980af0d47 0x20bc33881a90d0e 0x6dc42585cd0c8e)) (q (w 0x6de18488350ea6 0x464202846114ed 0x6945b645cd8396 0x8c05780071022) (w 0x2502323c309106a 0x8c05f83af08a6 0x191c1848835036e 0x23ca323c0231242)))) (q (q (q (w 0x11c66246718dda 0xc2441a868793c2 0x6dc429885919c2 0x191c01181c9038a) (w 0xe2235dc309096a 0x211c61d829b1292 0xfc05f804711e6 0x46404c864d09b2)) (q (w 0x1aec3438661106a 0x191c40f81c50392 0x213c0db80230306 0x8e1848835096a) (w 0x295a05fcc0d03bd 0x104431041b78826 0x72620f8b64838b 0x212c4288ab112b1))) (q (q (w 0xe2628384ef0a02 0x28c25ac4531021 0x20bc57b8ad289b3 0x1a1e56286568c8f) (w 0x317225ec52d0979 0xd2c1cb46bb808e 0x1cb627e8cbc8da7 0xff23a9c59f17fd)) (q (w 0x26dc46648db88c2 0x1da2490c9b9119b 0x156c32947698e7a 0x318401f49478c7a) (w 0xa0c13d88fc9293 0x25ce422803e92ab 0x7260e488711291 0x32c2ce8af91045))))) (q (q (q (q (w 0x1e5445288a709a2 0x30bc25488591966 0x11c44ae880b0abe 0x75c24c8a590712) (w 0x293a411c83d10a2 0x28b2438ccc917d6 0x1443883970886 0x394679848c800b)) (q (w 0x27dc1f8814f0752 0x33221d4c397116e 0x1400383a916fe 0x274423888591966) (w 0x102401b83630196 0x202c4258c6b10a2 0x20f4172881f12ba 0x32f2002c2b105b6))) (q (q (w 0x1fb43cc83a99762 0x14438c63b0ca6 0x21445be88530abe 0x207c1c4884b18d6) (w 0x20f44ae880b05ca 0x22de42782b105b6 0x21c6427855f10e1 0x21c465989591045)) (q (w 0x11c445b8a1110a6 0xb9440f884f0712 0x7da411c2b105b6 0x8ac0d5818116b6) (w 0xe5c0038b4d105e 0xd2c1a8885310a2 0x32cc0028ba112b2 0xb6c41e847110b2)))) (q (q (q (w 0x213c15882e5103e 0x8ae3ca83a883ef 0x28a403e839d08d1 0x2b9410585dd0262) (w 0x6ac17d8af7063e 0x1f0415a8c2302fa 0x12c43cf87990e0e 0x1fd44cd88471762)) (q (w 0x214c2af822b114a 0x32c42782e5103e 0xb6c41e895d1016 0x212c63588508457) (w 0x1a5415287e30753 0x7da152c81f1016 0x208c21983f10456 0x274440f884f0712))) (q (q (w 0xb9416d883d054a 0x29520fbc95d0562 0x2a4c1a183f90506 0xe6c234422b8812) (w 0x17542e986690506 0x8ac4258a990b3a 0x2a34161832b039a 0x2ec4255860113f2)) (q (w 0x1c1c3cc876110a2 0x22940e587f505b2 0x1f9c3f987ed0fde 0xb9440f863b0ca6) (w 0x20f44ae880b0196 0x8ae427855f05b6 0x229c3f68bb7167d 0x30d43ca8799114a)))))) (q (q (q (q (q (w 0x21445d884990abe 0x2164659800512b2 0x110c1cb85450456 0x7dc1a083f10866) (w 0x207c427838908e2 0x20f4152885313a2 0xac44ae82e505b6 0x145b58856800b)) (q (w 0x235c48183a8800b 0xb6c41e895d1016 0x1415882e5103e 0x15346358a2083ef) (w 0x12ec42583631572 0x18a4467891d097e 0x20f440f800503ee 0x202c15882db05ca))) (q (q (w 0x223446f400592ba 0x204441e81570196 0x1014219845316ce 0x2134230895d1016) (w 0x325c32f41f7800a 0x2ca443a8847063e 0x308a115c95d1016 0xb6c47d8b2d02f6)) (q (w 0xe5c1d8865e85b3 0xfc416c883d0456 0x2a443418c6103ee 0x14426895d10ae) (w 0x8ae0be8c2283ef 0x2044463838985f6 0xc7c0e587851782 0x2ca443a83f9108e)))) (q (q (q (w 0xea6065840508c2 0x6142ea825f1545 0x20bc57b893b169a 0x6ac61144698a02) (w 0xfe42318469056a 0x72c38387c107f6 0x32f43ca879f0f32 0x14042af83411762)) (q (w 0xef44e341ab909e 0x7340fe88511546 0x126424d8cbd17ae 0xc8416183fb07f2) (w 0x1d343cc87610646 0x1fbc45281cb0f96 0x157c5de87e70fda 0x190428080cb080a))) (q (q (w 0x2ef40d544698542 0xea461c855f0a02 0xb6441e89d10196 0x1014480884f03ee) (w 0x25744058005109a 0x190423486528357 0x27e216cc55f0c2e 0x17fc1d4c2c30a76)) (q (w 0x1fb41fc865308c6 0x1e543cc88a50396 0x185c16c8bb1197a 0x32c202855f177a) (w 0x213c280895d1016 0x11a6270885085b3 0xfec0e681d706ba 0x18a445281cb0586))))) (q (q (q (q (w 0x17f425582b10f2a 0x202c06586530bfe 0x14042af861712ba 0x118c30083a88a77) (w 0x72c3cc83f91296 0x14ec3f387ed114a 0x2ef430b82f51762 0x202c06584050abe)) (q (w 0x213c61c850112ba 0x2f5c1a18aa28753 0xfec1fc84990936 0x72c3e583230642) (w 0xa8432987e7114a 0xb641d488470c82 0x30e42af8501177a 0x202c0658405109e))) (q (q (w 0xc5a16cc61712ba 0x2f0457a856d0e56 0x22d43c28c9f0ca6 0x1ddc3b781cb0d72) (w 0x1184594887507f2 0x32c30b82d90c76 0x202c202884f054e 0x2d9c41e42d992ba)) (q (w 0x6ac1f8843305b2 0x24040fb8005109a 0x6ae1f78bb4800b 0x7de4238b291079) (w 0xb66557830916cd 0x20d209fc95d027d 0xc26429868f075e 0x2ec4f9862b0009)))) (q (q (q (w 0x28640034005903e 0x1418a8811058a 0x20bc18483151022 0xa4c4ca40059876) (w 0xe5c3bd8577049e 0xee40a1851e8527 0x162409281230c56 0xa4c1ab8451145e)) (q (w 0x1aec023800700c2 0x2c9c16c883513c2 0xb16344813f0d1e 0xc2611b89250fb1) (w 0x2ac442982c51875 0x164c00342c5800a 0xc7c43a4317808e 0x207a190c41b19a6))) (q (q (w 0x15dc428830918d6 0x1c190884b18de 0x1a3c66289e1008e 0x14162883d108a) (w 0x214c344813f1016 0xc2663f8c391562 0xee409283d307d5 0xe5c1ab84510b12)) (q (w 0x1aec00380610612 0x1a3c66289e1008e 0x2ac44298689027e 0x2dc48b4309800a) (w 0xea605e85e08647 0x20d40fb8323000e 0x1461c8c7f0612 0x1a2409f880b058a))))))) (q (q (q (q (q (q (w 0x20d2002cab110a6 0x193405e80b913c2 0x215c00287c283ef 0x14945c041f783ee) (w 0xa92162c00510a6 0x105c002883d19de 0x1f0c1d742a590a6 0x27841b28309800a)) (q (w 0x7dc00287c3198a 0xb6c191c83503ef 0xa964298b25054a 0x12b21b2c0051165) (w 0x1264566876d06da 0x228435b8507032e 0x21421b6c9ff0e32 0xd9441e836d16fa))) (q (q (w 0x25745f98835103e 0x214c162884f054a 0x152c42b42a58132 0x196c230859d058b) (w 0x28741f6885909b6 0x31ac42885190fc6 0xa94426800510a6 0xd964ae880b107a)) (q (w 0x1fd41b288b9103d 0x2ec4088c730dae 0x2574405836313a2 0x214c41e81f7106a) (w 0x21341b48099000a 0x1b743c741f7854a 0x204442881cd0dc2 0x22b405d851911f6)))) (q (q (q (w 0xa94426809905b6 0x228c40f88b31016 0xc8c0fb800510a6 0x213c0d5885283ef) (w 0x213c292862f0046 0x6ae002885303ee 0x212a0fbcb3110a1 0x2e8442542a58836)) (q (w 0x6ae00288530356 0xc8e00287c31989 0xd9642980051741 0xc5a1b6c0050c5d) (w 0xc221f5c82f124a 0x214c31d87fd0522 0x15dc12743ed800a 0x4041cb877b0516))) (q (q (w 0x184092811d0896 0xc240238169000e 0x214c3e18cc513c2 0x257441a81ab000a) (w 0xfee20d836c87df 0x494091810102e1 0x1841498451111e 0x202c635883d000e)) (q (w 0x214c20f80471096 0xc244f0836d0356 0x105c00287c3198a 0x32a21fdc3fb06da) (w 0x32bc63681d103aa 0x229c3a888a1153a 0x1c5438d87190396 0x12641af84fb0232))))) (q (q (q (q (w 0x20442ba88608897 0x202c63582a489b7 0x22b441e836d12ba 0xfee00283fb106a) (w 0x27fa28fca1d10a1 0x14ee3058505117e 0x60c0cd89250439 0xf861f089028aeb)) (q (w 0x207c1b18c6b03ed 0x214a0fbc84b107a 0x14c45c94593950e 0xfec40f45e190a6) (w 0x81a344c59310a2 0x1a3e27d878f142e 0x1d8c6368caf1951 0x1e8c3d489370ea2))) (q (q (w 0x1dc465746958232 0x1a9c62986ad1456 0x2b2c63684ad0a8e 0x65c08c849909f6) (w 0x26a43ca46dd86be 0x294c34a84cf0dba 0xd7c08c849909f6 0x7440ea844b053e)) (q (w 0x21340cb80370d1e 0x202c635883d164a 0x214440f8835083e 0x149442783ff0b26) (w 0x23e2225c8530d12 0x19fc42c44fb92ba 0x1164230826f0cff 0x33d416682cf03ea)))) (q (q (q (w 0x1494427884d09f6 0x2cb455d8be910a6 0x202c635883d0356 0x112c40f885112ba) (w 0x105c2c9884b0d12 0x22e40d5c5e10c66 0x166c47e41f590a6 0x13242d484350872)) (q (w 0x214c299854b07da 0x28c63942cd8232 0x112e479881107db 0xca419582cd10ae) (w 0x1ca43fd80930586 0x1ddc0e588d50d72 0x2144230835f07fa 0x2f8c5c7884d10b2))) (q (q (w 0x14cc31b83ff082e 0x178442588530356 0x7d441a82990232 0x18e20fac83d0196) (w 0xb3642981ab0a66 0xb3440588a303e9 0x214a0d5c8530356 0xb3618881f587d6)) (q (w 0xfae019815b01c9 0x331442b82cd13c1 0x6ac17288350f86 0x132622c8bf4859b) (w 0x18b465d83fb0a3d 0xb3440f81ab10a6 0xd7c5b9895e89f7 0x213c428884b0532)))))) (q (q (q (q (q (w 0xdb447a85190a62 0xbac1f7897309f6 0x207c0d58853107a 0x278418482a7059a) (w 0xa4a1b6c3230f86 0x2654003805b145e 0xe5a149c04710a6 0x21446378995111e)) (q (w 0xdb4149862d07f6 0x1f0c184832313c2 0xb3440f81ab10a6 0xc2632087ca8527) (w 0x55c072882d0dad 0x11840658409006e 0x204451f88c68647 0x20f463588510646))) (q (q (w 0x14645be884d103e 0x7dc635885910a2 0x20f41b2884b06c6 0x20d44ae82db1016) (w 0x6ac166881f0526 0x332c002c00510a6 0x6ae42688591096 0x70c27087071535)) (q (w 0x143442c81ab06c6 0x202c01b884d000a 0xcb209fc84b027e 0xd8c4c78aad041a) (w 0x24845ed80050b92 0x2e0c1f841f792da 0x243c48e85790046 0x2ddc0d5420d869e)))) (q (q (q (w 0x7de106896d03ee 0x4fc1b181831669 0x7dc40f8b770356 0x142e4896d041a) (w 0x144c29581aa827f 0x1a0c336413f827e 0x1a44343413f827e 0x135209fc13f088a)) (q (w 0xb4a0fbc5a503aa 0x13fc567420d943e 0xfe406c8bae8527 0x1e543ce81cb0f1a) (w 0x17fc2fe82ad0956 0x46414984ff0232 0x1462c885108c2 0xb0c1f580be81b3))) (q (q (w 0x21d4065832b0652 0x207c46c883d0532 0x202c08c8197031a 0x2fe0028c5910a2) (w 0x3642aa83df0cbd 0x1ae438e83ff017e 0x1a6c40581c30e52 0x189c42580050b92)) (q (w 0x11c4330841b06c6 0x2ab42bc8b9c817f 0x189c34d80bf109e 0x316442883630b92) (w 0x198420d884b000a 0x183c47040bf88e2 0x213c2058b1a81b3 0x207c42a880b10a2))))) (q (q (q (q (w 0xb364c1882e8527 0xc8e48f852f1199 0xef4352802f06f1 0xbe65788fd0d96) (w 0xcb613d82830d9d 0x13fc1b2c00510a9 0x148c10c436d8a06 0x18400343df8096)) (q (w 0x31ea1f7c047024a 0x3bc014801b19ce 0x184176811d0202 0x11443bd80070f26) (w 0x7ec1f78447007e 0x141408c82a70c32 0xfa00dc0470156 0x6c0b48cd512ea))) (q (q (w 0x3314188882f0e0e 0x464282861d0fbe 0x32c0f0401b90ae 0x1dac10380e504ae) (w 0x1a9435086f5006e 0x194457981150962 0x24dc38386b907d2 0x1f7c38e8009053e)) (q (w 0x141408c861d0faa 0x2ee42554009832e 0x1cc1e9824281df 0x94c17c82270ef6) (w 0x157c429828b0efa 0x220b4c0610aaa 0xd0432983f107fe 0x5a425584b10bfa)))) (q (q (q (w 0x24dc03081230276 0x1f5445a8311105e 0x14140cb81190c3a 0x20bc0238007029e) (w 0x2344cb40098622 0x1dec20882ff01de 0x46c08b8451109a 0x24dc0048433088e)) (q (w 0x20bc023819718ba 0x141430e87d50622 0x27f442940098232 0x15542af811d049e) (w 0x104400380ef00c2 0x111c228884d0ef6 0x317400483ef0866 0x20bc023801b1016))) (q (q (w 0x1f5449b8311198a 0x141408c88570c3a 0x2ac1f74009832e 0x6e66283af008e) (w 0x31741f740ab933a 0x33446724117808e 0x11c5b0811b808e 0xebc004884f198a)) (q (w 0x984066802e8013 0x128424f820f0586 0x28ac26a84630c02 0x75c1af82cb193a) (w 0x154a017c50f0c12 0x2e44133869f0bce 0xe5c2dd87d11992 0x18c0bd81c6823b)))))))) (q (q (q (q (q (q (q (w 0x2404092804d00ca 0x3b422880bb118e 0x7c1b1811d13e6 0x11c4304803f0c32) (w 0x18e2b684b0809b 0x331c4278067105e 0xfc4003834106aa 0x474228804d145e)) (q (w 0xd8c287802f10a2 0x229441e81fb1096 0x24dc3e988a70396 0x187c3ee87510faa) (w 0x1864238803f003e 0x100c00488350176 0x30a2026c8570c12 0x3ba032c4510696))) (q (q (w 0x19c41785050ada 0x7ec11980b7109e 0x20d430f87d5126e 0x215c30484030012) (w 0x240442740ed809a 0x10cc07688510eca 0x187c3ea89371852 0x215c30484030176)) (q (w 0x20d405b882f009a 0x141403140ed8012 0xd041a7884f00ce 0x13405b882f01da) (w 0x182430f87d5126e 0x2441a885703f6 0xd84628404d8806 0xbc402e874310b2)))) (q (q (q (w 0xe8421a89f30eea 0x15b459184b101de 0x213c03385050eca 0x8dc00488350c32) (w 0x1f5449b87d30396 0x13420186090c3e 0xda4480885703f6 0x17600488350176)) (q (w 0x3bc36583e914d9 0x15b4591827d04ee 0x34c427824900ce 0x212c287803714a6) (w 0x187c3ea893700ba 0x215c00488350c12 0x7ec026880b0806 0x2dc417404d846e))) (q (q (w 0x2441a804d00bb 0x331414883168013 0x69c463404d875e 0xfdc06286ae80c7) (w 0x260442a40b787f2 0xab4493885709b2 0x46438a87d30622 0x2da069c80b031e)) (q (w 0x101423083411276 0x196c42c80bf07e2 0x26405284d91302 0x202c0c78119055a) (w 0x2de24c849d0c02 0x212c0e68aa91531 0x1adc3b08a93030a 0x202c0c780b70e32))))) (q (q (q (q (w 0x21442b1850104fe 0x1a8205bc1cb0932 0xa7c3bf84b10782 0x1c7438389370bba) (w 0x178c3ef87d50f82 0x63c08c89271956 0x12742b1850104fe 0x37c1a0812081db)) (q (w 0x12c442c809909b2 0x1e54069820b055a 0x2dc37e87150f0a 0x18040768855075e) (w 0x9fc405818f046e 0x214205bc5630a02 0x9442ea80d3975a 0xab426c898110b2))) (q (q (w 0x1e643e08237075e 0x9fc549884b0e3a 0x6140e6818f1016 0x249c42a879f0e0e) (w 0x2dc56089370faa 0x37e08c85630a02 0x14041288a3314e5 0x2a4449540ed8ac6)) (q (w 0x3b41d78859107a 0xa7414c86a50dea 0x211c42a80df0bfe 0xc0c0c2877f124e) (w 0x1c1c3e087d5053e 0x1e6449b87f50e3a 0x2dc56087950f3e 0x9fc4058119046e)))) (q (q (q (w 0x1a8a05bc5630a02 0x11c401f868311e6 0x2dc11b83af0232 0xc4442b40df800a) (w 0x157c27f84a881db 0x1a444c0803e823b 0x4ee3e986248243 0x12c20b4c06117f5)) (q (w 0x54407041c78682 0xca40984151818e 0x18fc21a86528263 0x90e18f82c0841f) (w 0x180a124c1210cb5 0xb542ed424f883a 0x12041c88153178a 0x305433184610876))) (q (q (w 0x66c60f4153878a 0x4644b6803e84fb 0x1fc43ce8b5685db 0xc5e52189f885f3) (w 0x26b21f7c7bb0b5d 0x5c25443fb814a 0x56c3ae44e1822a 0x14660df8cde89f7)) (q (w 0x147e609807b040d 0x1502292c8f110a1 0x1444428452f898a 0x14c626285388a23) (w 0x1712299c4c50b8d 0x16d44284539898a 0x137626e88508a83 0x214226fc4df10a1)))))) (q (q (q (q (q (w 0x13142e044e589ca 0x16d626288c08b27 0x214228dc51b10a1 0x131429f45158a2a) (w 0x148e29188508a7f 0x2142290c52110a1 0x147442845178a2e 0x144e28988508a3b)) (q (w 0x214229ec4c50a79 0x16c442841ed83da 0x16ee2dd88508b63 0x21422dfc5bf10a1) (w 0x16dc42844d789ae 0x7be0f788508b6f 0x21420f3c1e710a1 0x240c42841eb83d6))) (q (q (w 0x17164dc88508b83 0x21422e3c9af10a1 0x2b8442845e194e2 0x180e58b88508bcf) (w 0x214231ccab510a1 0x2b444284641966e 0x1a1e5e988508d07 0x2142344cb8f10a1)) (q (w 0x302442844e389c6 0x1a564ac88508d1f 0x2142351c9e910a1 0x2ecc42846af9362) (w 0x1b7655688508d9f 0x21421c0c38110a1 0x22442846fd9972 0x1c6663788508113)))) (q (q (q (w 0x21423aeca9910a1 0xe8c428476390f2 0x1d964d188508747 0x21421d5c3ab10a1) (w 0x2d1c428476d97ee 0x7c60f888508edf 0x33b23b8ca3f10a1 0x131463e477d898a)) (q (w 0x1e3e4a888508eff 0x21423ddcceb10a1 0x3c4428421b8436 0x1c8e391885081e3) (w 0x2142119c23310a1 0x31a442847d192c6 0x1f8e5a188508fb3 0x21423fecc5710a1))) (q (q (w 0x26cc428482392d6 0x21166538850905b 0x2142430c9ef10a1 0x319c42843df87be) (w 0xa4e262829290e3 0x21421f0c3e110a1 0x13140d5485193aa 0x13162628be48357)) (q (w 0x7e243cc52108d1 0x13dc32480c118e2 0x28c5b741f986be 0x1194096847c911b) (w 0x223e28984be825b 0x1652451c40713a5 0x11c3d24595846e 0x8ec10448b38452))))) (q (q (q (q (w 0x8bc0f148b7840e 0x96403d86c083c7 0x291c09989bd075a 0x75c14c81190586) (w 0xeb6019893e80f7 0xf7a360c0cb1335 0x24421efc2dd03da 0x2efc0fc48b994be)) (q (w 0x229c2d184f106be 0x22fe0e684e483f3 0x242a324c0c10c91 0x7e43c048c18af2) (w 0x1e0624e86a083f3 0x137a28ac515121d 0xbc44f948cd8a3a 0x23662bf86a291ab))) (q (q (w 0x270a09dc8a50275 0x4ec4fc48f18a1e 0x23d646788f68277 0xb943f148f78a26) (w 0x19ae31d866a91f3 0x93a481c1cd08d1 0x2b5431a424f808a 0x98e1318c449217)) (q (w 0x2922184c2a10611 0x1da41e6490f8bee 0x30aa1e6c39b068e 0x9ac2f647698a6a) (w 0x6d42c18529049a 0x1d6412f8a66836b 0x13cc3a98a9d099e 0x10245dd426b8932)))) (q (q (q (w 0x1fc38882869223 0x5c402080268e23 0x5a409181010daa 0x157c27e8a5b0866) (w 0x6cc081811b109e 0x7d435d800700c2 0x20bc662804d008e 0x2442c881f0622)) (q (w 0xfc32a864d109a 0xaf461840278232 0x197c5ef865a8083 0x13630c802710ae) (w 0x10cc22980f51021 0x32543ee878d009a 0x9c42b880b10b2 0x9e08c803f109a))) (q (q (w 0x260c32f844f0da1 0x1364ee882f1982 0xf1450d85211441 0x11841a8884b06c6) (w 0xd044d08007080a 0x207c03a8c5d07e2 0x2fc09f884f01be 0x2044479845311ba)) (q (w 0x134181830f108e 0xfc42688591016 0x215400285c90232 0x1a22026c64d004e) (w 0x212a05fc7e3017e 0x25bc05f80df98b2 0x68205fc00505be 0x21d45b48b410652))))))) (q (q (q (q (q (q (w 0x142d184e908c2 0x3d641e884d10b2 0xcac35c83eb1789 0x21d406581c31682) (w 0xdb421a843908c2 0x212c1ff88ed078a 0x20f407a8695108a 0x202c40f8311017e)) (q (w 0x1a6c4268119007e 0x157c42c863b0b92 0x215c0138855000a 0x53c08b40bf809a) (w 0x212c47684a70866 0x202c41e82990642 0x20bc66283070abe 0x215c05f89e1016e))) (q (q (w 0x46401f884d10b2 0x1340138855000a 0x394064895481eb 0x1c1c0a785a11526) (w 0x70c08b8b410d72 0x10cc21a843908c2 0x103c47683c5006e 0x18ec42686951096)) (q (w 0x14280855f10b2 0x1fd43e08a72822f 0x269c2d187950f32 0x331407a82b7022e) (w 0x1404417830713c2 0x157c05f80b7032e 0x213408c803f1016 0x215400285c90d36)))) (q (q (q (w 0x13442b863b004e 0xf8425c403f90b2 0x144c1b186dd0af6 0x3b446b882f0356) (w 0xfc42785c90d36 0x1340138855000a 0xef421c8482804f 0x1362038bfc807f)) (q (w 0x188a05fc41313a5 0x28e445140f5881a 0x24541764117809a 0x1e8208dc537084e) (w 0x9a091c55f0932 0x5c661b86310d22 0xdc1bc85f90c41 0x9a0d0c50f0826))) (q (q (w 0x2132013c6850d26 0x105c42641ab882a 0x7d6349884c8387 0x213215ec4251099) (w 0x106442642ed888a 0xf86226884c8643 0x21320b5c16b1099 0x1a344264415888e)) (q (w 0x1066224884c882f 0x2132212c4431099 0x1214426442788d6 0xf561ea884c8887) (w 0x21321ecc3d91099 0x12244264445890e 0x108e211884c888f 0x2132224c48b1099))))) (q (q (q (q (w 0x58c426416582ca 0x5b60b6884c82c7 0x2132226c4971099 0x1244426446b891a) (w 0x121e249884c890b 0x2132244c48f1099 0x11c4236448b892a 0xf7623883dc88db)) (q (w 0x1a7a1edc47107b5 0x11c434e448d88e2 0x10a62388428891f 0x1a6222bc47108ad) (w 0x11c434d449188e2 0x124e2948a5088e3 0x236a1f5c40f07d5 0x13d40fb44958c1e))) (q (q (w 0x125e27688e283ef 0x2ff2253c6131145 0x103c1d6460f8c26 0x1a263b78004875b) (w 0x21d2097c611025d 0x1844098468d8c2e 0x45e30981168263 0xf5a17cc55f05f1)) (q (w 0x18345ca43d78c2e 0x1a46176865a8c2f 0x72c3074693921a 0x1a6e1ea85f48d33) (w 0x11aa34ec2bd0c65 0x333a34fc485011e 0x9e42ed46bb8c12 0x1f7431246d18b4a)))) (q (q (q (w 0x1b7629488bc8dab 0x1dbe30289f113d5 0x32aa210c4211079 0x142441047e384fe) (w 0x18ac3168ba69043 0x1e40af484d827e 0x57e2ce8a2080f3 0x18ba426cac51099)) (q (w 0x259243ac1c31506 0x2d2c01e48a3816a 0x2a4c54789c4807b 0x2d720c7c18f04fe) (w 0x11439848bd8dda 0xd3c20a8c2891b7 0x15cc115855291c7 0x8ae2d88c9b1356))) (q (q (w 0x2a9220cc419072d 0x85a2b9c63b1172 0x14d434d48b98092 0x23b603783da8d37) (w 0x110248ac3d50719 0x1e5c4a544418eb6 0x194c2fb85fd124e 0x17de2af8abd0fda)) (q (w 0x17c23adca5f0cd1 0xa4410a47978516 0x6c416b81ed0a3a 0x245e1b18a208363) (w 0x301400783730799 0x9fc10584b10bba 0x1c1c49b85630326 0x178c3ef87d50f82)))))) (q (q (q (q (q (w 0x248627e875506e7 0xdce27e83730c39 0x17f41a387371865 0xf141e083cb001e) (w 0x17741058ac10962 0x1fec0988707126e 0x1f4c3ef87d50f82 0x158c49087550bc6)) (q (w 0x4c613f819309fa 0x16bc1a3873f0f71 0x12c41e283c1001e 0x17541058b1f1646) (w 0x1f0438389370bba 0x178c1b987df0faa 0x182c27e85631482 0x16be5a6827f0326))) (q (q (w 0x183a0a3c14708d9 0x75c24b473797ae 0x101c23086168e7f 0x1ee60b580728c2f) (w 0x24ae22c83bb08d5 0x13dc253835f173d 0x12c41e685dc9277 0x195a49fc7611142)) (q (w 0xf541c7465785da 0x6ec2e2438f8a6a 0x2526013848e8377 0x13724a8c1191415) (w 0x304462a49598a26 0x13d424c81930ac6 0x20542f2495f8c0e 0x65405289448bcb)))) (q (q (q (w 0x189c3158170902b 0x38403c80e28c4f 0x24b6013892c80f3 0x2bec041c4610105) (w 0x17742d5496388c2 0x1d143ba87b5074a 0x1d5c1b0847b0e86 0x20c322864307ee)) (q (w 0x1e343b089770cde 0x1f743ed81cb0fea 0x118420186250fa6 0x20423d406980d2) (w 0xdec1d084408103 0x216c0348c0102b2 0xd7426f84e70ea2 0x11ec24081cd0b3a))) (q (q (w 0x97c1fb84cd0eae 0x3214067899f057e 0x22940e5866f0c86 0x187c3ee878d0c8a) (w 0x182c20187f512ee 0x40ef406988c2 0xe841bd80350072 0xf5c5d486bd0df2)) (q (w 0x11ec03486c900d6 0x1e3426f875709ce 0x1f741ae84cd0ea2 0x187c1fb81cd04be) (w 0x1914321859d057e 0x19bc4cf80cf019a 0x72c3fa8c8512ee 0x1184201860b114a))))) (q (q (q (q (w 0x1f4c49440018d1a 0x3132000c60b0002 0x202a01ac2b1126a 0x20d401a8039920e) (w 0x221c15a4035903e 0x2e145b6881080d3 0x19840acc94911e6 0x2cea01ac0350c32)) (q (w 0x213a15fc5fd0996 0x11064a4885316ba 0x72c23082bf07ed 0xae41fc44cb8fea) (w 0x229c265893d0573 0x18943e987d50396 0x182c01a81d709f2 0xd600084610806))) (q (q (w 0x182c01a80cb19d1 0x325201ac4610806 0x100c30580cb19fa 0x20c68145ab88c2) (w 0x1ec235ec4610806 0x182c30f87d30396 0x1d5e000840308c2 0x2ea43ba8b2b05a9)) (q (w 0x12040ae8c150876 0x11843fa837108f6 0xf5c23081cb07ee 0x2bd43ab82070406) (w 0xd4194832b0d7a 0x1e343ef87070b56 0x1f4c0e582b90fba 0x100c23080010c3e)))) (q (q (q (w 0x1fac35246bd8c16 0x7fe0ff82870322 0xa1e194846107ad 0x12043e68a2702b9) (w 0x1a941b8817708f6 0xaec0ff8aef0412 0xa1c1fc83f7019a 0xcac57a86c90e1a)) (q (w 0x7fe23082b90652 0x7fc143c7b112c5 0x1f542d580350002 0x1f743c687df0e0e) (w 0x182c30f87d30396 0x7fe35e840308c2 0x1fd40a9815d175d 0x1f6c3b087dd0f1a))) (q (q (w 0x5720a9c4610fa6 0x1af643d847b0876 0x16862d08bc51512 0x1f4c0e5815307ad) (w 0x7fc143815388c2 0x4194832b08c2 0x1f7c38385ab006a 0x1f4c0e587dd0f1a)) (q (w 0x7fe30584030c3e 0x1414143c97d0cbd 0x2e6426f450b8a16 0x1d0a364c1cd0576) (w 0xd840bb85490946 0x8040e583f70f96 0xd42ce86650d92 0x72c15c87df0e0e))))))))) (q (q (q (q (q (q (q (q (w 0x141427380010fa6 0x300404181ff0a1e 0x187c3ee878d08c2 0x142a0bbc60b0806) (w 0x1dd41e1847b0866 0x190c1fb83610e86 0x11840bb8b3b0c8a 0x1f743c687f5006a)) (q (w 0x100c30f87d30396 0xf5c0ff850f0c16 0x1f4c0e581ff0a1e 0x1184201860b0c3e) (w 0x5de01a80010652 0x11f20ffc8651289 0x139c34140818102 0x199420184610fa6))) (q (q (w 0x100c30f8001006a 0xdbc35e42018c16 0xa1a1b7caa31752 0x140c28482878866) (w 0xa1a1e1c4030102 0xe841d285d9095e 0xd843a1877510f6 0xfdc1b780810786)) (q (w 0x2cec2fe86450c86 0x24dc3c687610402 0x1f743ed81cb0fea 0x182c30f87d30faa) (w 0xca419584610806 0x8062d580350002 0x212a143c039055d 0x139c28484fd129a)))) (q (q (q (w 0x25f4351436f8306 0x246a1d0c853109e 0x15d20acc61902b2 0xdbc1d0850314d2) (w 0x202c40f8159106a 0xa1c27380350cc2 0x16ac0bb82010306 0x2041e58a0c82b3)) (q (w 0xcac23081530106 0x16ac01a80010652 0x1f6c3b087dd0f1a 0x100c30581590c36) (w 0x20e496882e806b 0x20420a9c8530336 0x11040a981ff11e6 0x1f7c38e86191292))) (q (q (w 0x182c30d87dd0f1a 0x255c41a41538806 0x202c330815303ff 0x11842d58159006a) (w 0xff201ac177103e 0x13ac49e82bb099a 0xae445387d50996 0x430f87d30396)) (q (w 0x54e305840308c2 0x4242a383bd01e5 0x230c1c887e908f6 0x18ec2308403087a) (w 0x4264f9880e81e7 0x202c3e980cb11c1 0x244f989070c3e 0x1184201860b1022))))) (q (q (q (q (w 0x3cc2a54159806a 0x1f543ee87f50f1a 0x100c230861f0fa6 0xca4195860b10ae) (w 0x3ce0ac80350002 0x132c26384cd1279 0x229c194832b1546 0x56623081cb0572)) (q (w 0x2043ea80f307ee 0x1f4c0e587dd0f1a 0x118430588350c3e 0x118416280010806) (w 0x187c3e987f5006a 0x215a0bbc60b0806 0x5de01a8177087a 0x32c27d815907f9))) (q (q (w 0x1d62100c1cb08c2 0xafc2a483610e8a 0x20421c84350f9a 0x18ec41a80f302b2) (w 0xae43ee878d0faa 0x1fd42a580010396 0x1184201861f0fa6 0x2440841598c16)) (q (w 0x152c1008039050f 0x1f743fa86b90f1a 0x187c3e987df0faa 0x5dc42b84030c16) (w 0x401a883501e6 0x72c24a403988c2 0x32c64a81590fa6 0x215c01c88e91002)))) (q (q (q (w 0x5dc41a80350806 0x3ce2d5880a8073 0x206040815d08f9 0x2cea0acc03510ad) (w 0x11841e585a11752 0x80606683f882ef 0x204219801b1021 0xcac19487dd0f1a)) (q (w 0x35c0ac83130002 0xe401a861f01e6 0xae6305840308c2 0x89c42781530bc1) (w 0x335440f8291036a 0x20444298009075e 0x198430c8491108e 0x152c2ce8325063e))) (q (q (w 0xae40a7848102ee 0xc4c0408439086a 0x3cc06b815908c2 0x1fd401a87dd0f1a) (w 0x182c01c861f0fa6 0x100c000832b0652 0x261ea85ea8003 0xd621183d50e61)) (q (w 0xe60d583d50899 0xa64305840b062d 0x54e1a880068103 0x5660b6816500e5) (w 0x2dea0b2c1a9123d 0xbb432f41778b22 0xae62a68764836b 0x28ea15dc59d0ec9)))))) (q (q (q (q (q (w 0xafe1af84f70c0e 0xb1602584231229 0x77418bc6fb0ebd 0x71e0c181c6864b) (w 0x1da21b0c36309c9 0x2f2c059436f8522 0x196a059c41d06a2 0x14d41624391921a)) (q (w 0x5360a6846c858b 0x25421d0c5130971 0x83c62943a583ae 0xa7c5798c0715ce) (w 0x14344498937116a 0x75c5a243af8abe 0x18ec2e78b688787 0x269c4548a7a87af))) (q (q (w 0x106c48543fd83ae 0xe261c483f08883 0xf540d588db0465 0x128e36f86d488db) (w 0xfc2257cc4d0569 0xbb40d584c782a6 0x2d44fd8c4c8997 0xb5e16b88870566)) (q (w 0x27d4254836b0ba5 0x7b21b5c4990b46 0x29ca266c1cd14f2 0x150c48b450b860e) (w 0x143c57645478356 0x168657a86f08a93 0x16ae30584f911a1 0x7f436580cf0585)))) (q (q (q (w 0x29bc2e940cf8506 0xa8c04a41fd8baa 0x2c0098206812b 0x18f431f87588017) (w 0x173e0998a4a8027 0x1554259815f0ba5 0x174c12d889082bf 0x15462a884e48967)) (q (w 0x1a421c8c3e10721 0x3c07345d983ea 0x280231fc347002a 0x119409c464382e6) (w 0x2c0a063c0c7025e 0x1a942d0412f8cce 0x249429a85ec8273 0x182c60c44658b92))) (q (q (w 0x8865aa82208b43 0x1de2322c43d13cd 0xcac063466582ae 0x11cc2e940c782aa) (w 0x12ac21c8b1888e7 0x199e155809d01de 0xedc1f884490249 0x2ec1cb83b78762)) (q (w 0x112647988dd08a6 0x2bc0cd87af183d 0x11541db884f0132 0x18743ef871d072e) (w 0xda44178449106a 0x181446e855508a6 0x2154284839110b2 0x23cc0fa88531506))))) (q (q (q (q (w 0x7b40f5833e876f 0x325c65282b9028a 0x15541818245108e 0x91644388c683d7) (w 0x1f5449b81eb106a 0x213c490861d103e 0x181428483b715ba 0x2a0c0fa885510a6)) (q (w 0x23741c888f310b2 0xd6a0f5c453105e 0x9446e83b1096e 0x1dc219fc369118e) (w 0x10a42a181151006 0x205c31585c910aa 0x23cc0c1884f0aaa 0x231c4f98c9911ba))) (q (q (w 0xcfc1f8824506c6 0x7ac22983690176 0x2a4100883c867f 0xd1424e81ed17ae) (w 0x12ac57387650686 0x66c08a8c1f0962 0x167440f8b59109e 0x174c13f828104f2)) (q (w 0x1c7449b87610bba 0x1f7c3ea87db0396 0x14244df80d70fa6 0x189c1e288550852) (w 0x23744798555102e 0xda408383f107fe 0x2152100c11908a6 0x2ebc4938461187a)))) (q (q (q (w 0x24dc0a7878d0faa 0x66c25881250f3a 0x213c010840106da 0x23cc5ac8555102e) (w 0xda4326882f11ba 0xe461a0811908a6 0x8021d8c19b0961 0x20d40f5882f0722)) (q (w 0x1d44bf4201867e 0x193400280b7103e 0x31740578c99109e 0x23742aa8c1e8723) (w 0x21540e287df0e3a 0x213c1b6819b0722 0x2bc405840f1932 0x20d408c82010132))) (q (q (w 0x7160f5882f067e 0x1f8a0f5c4531891 0x203454942018306 0x1c1c2f3433f8ac6) (w 0x1104164884e8723 0x30ec4258af7027e 0x20bc20f88b11522 0x46c40f43b78c9a)) (q (w 0x71442a83b71096 0x10a64f98834876f 0x5ec26e84050785 0x1c2a68a830c52) (w 0x196c46e88590196 0x20f41a888c70da6 0xfc44c0881f1016 0x2ec17282e705b6))))))) (q (q (q (q (q (q (w 0x1409f8835109e 0x215415284291096 0x1bba0bdc453038a 0x31c16a8ba908b6) (w 0x1e543cf83c10fea 0x24e414082790472 0x168c1648c5b0932 0x317426340c78232)) (q (w 0x20f4594884700ea 0x202c05b881f10e6 0x19340908a830c52 0x212c20d80050232) (w 0x260442c884d109e 0x1d641788f308a6 0x31c40f87351079 0x213c4798a8304a2))) (q (q (w 0x106c5b2813f10b2 0x212c002880b0882 0x7144178075076e 0x9f203ac85502f6) (w 0x297c59d40c789fa 0x2943c084aa82f7 0x31c0cd83b1013a 0x24dc2aa884f09fa)) (q (w 0x1f5446e84550e3a 0x9c30f88530fbe 0x161424740a58732 0x29441a4239803e) (w 0x31a11cc6190472 0x15544278a25112a 0x115441a88530132 0x11240fa83f111ba)))) (q (q (q (w 0xd2c1ca84530356 0x23cc032880b0816 0x91446a40c7905e 0x31c11c80a5106a) (w 0x202c205860911e6 0x18640e2882f00ca 0x91440f406580ea 0x29600086710b5e)) (q (w 0x20f400f889f091d 0x20bc42788dd014a 0x7e64c80750c32 0x66c493841106fd) (w 0x464424880909fa 0xec2052c0990606 0xa044d240c789fa 0x614181881c8473))) (q (q (w 0x20f41c081cd03da 0x31c62d834107e2 0x1f7c3ea8707126e 0x91627e861d08a6) (w 0x1e4c12280af0149 0x23742aa8119107a 0x221405440a5909e 0xd7404a8015093a)) (q (w 0x28840e680c70956 0x21c445281cb126e 0x207c3e987d50a46 0x5242d78717124e) (w 0x66c2a6854f014a 0x20bc427859709fa 0x155403a8119020e 0x1984429806511ba))))) (q (q (q (q (w 0x20d4013894903d6 0x19403a8619003e 0x207c0f782b8803f 0x1c5c41e8921022a) (w 0x13f42aa809918ba 0x84425840958336 0x66c04a83f10682 0x13f42aa81ab106a)) (q (w 0x18c490881e812b 0x165c04a80bb0996 0x23744298c99109e 0x7c34985e503ea) (w 0x1d42298107105e 0x71442588f300ca 0x18e16b883c803f 0x1960f7860306c1))) (q (q (w 0x60203ac1310b5d 0xd8c29781ef0aa2 0x2ae41a78359000e 0x25646784bb0982) (w 0x1ee2052c96707b5 0x13e43b740a982c6 0x1ecc22f8774815f 0x97c54b85ad1266)) (q (w 0x31e24c8a9d099e 0x21b20a4c25d03b9 0x8ec53f41c584c2 0x11745d241eb847a) (w 0x136303804c83eb 0x72c3e5842d0c1d 0x8ee52683488423 0x22e211ec305108d)))) (q (q (q (w 0x70c31942458a46 0x19a4219892a84f3 0x1f043fd86530ba6 0x28da13ec63b0fda) (w 0x302c39b42a58abe 0xae6309835f0ea6 0xb2630980cb17a9 0x39216ac6b5175d)) (q (w 0x335c417434980fe 0xdfe21c8b0c8697 0x1fd421a85cb041d 0x1e343ea88b50fa6) (w 0x1f4c52043818fba 0x5660ac848a8763 0x16f21dbc0450709 0x4ac24043c388c6))) (q (q (w 0x14244df442988c6 0x10b43eb8a36885b 0x127c11144498a12 0x11564ae880a8447) (w 0x116e4a983e70569 0xcfa1ebc55f07ad 0x64c283827f078a 0x122e669882e867f)) (q (w 0x20ba22dc45b105d 0x8cc17541ad835a 0x2ae434743e387c6 0xde46018374896f) (w 0x7541e18ba886f3 0x1184193866f0cd2 0xf2c1e081cb0fea 0x186a193c4f50b46)))))) (q (q (q (q (q (w 0xf540ac44f58eb6 0x177412d85d282b3 0xabc01182b084b7 0x153e2c1882e8a0f) (w 0x6ee3ec81bb06c5 0x20bc17681770369 0x146628c882e82ef 0x1a422a8ca45105d)) (q (w 0x4640fc45859506 0x158c4c541f98a12 0x16b613f8b888b2f 0xec22d7c8cf1659) (w 0x13e430a85bd914e 0x182c20586208b97 0x1ce22f2c8a70fa6 0x20ba301c4f90c16))) (q (q (w 0x1ac587467195e2 0x17944f888c48d07 0x13e430580cb0816 0x18922f2c80b03ae) (w 0x1cec35f468f89f2 0x1f41cf812f0ae2 0x2e2c10485d50bb6 0x229c30a884e8ae3)) (q (w 0x1af634787d30d27 0x33a058c0b11201 0x33e305857104b2 0x15c642b8313050d) (w 0x17942b889991069 0x147c12c86828d93 0x8a442346d58406 0x20d4057824d0162)))) (q (q (q (w 0x12ec01386ed0bd2 0x1b540c186c916ba 0x179430585c90b06 0x75c46281330c06) (w 0x229c45284f91112 0x20bc35e868f0fa6 0x3f421a86ea815f 0xdfc18983f51406)) (q (w 0x1a9437280cf060e 0x180c2f280d71922 0x1d843ea88b50fba 0x182c26a86150fb6) (w 0x22240eb88c50266 0x17f430088a509f2 0x229c2d5849f0942 0x3340ca868f0fa6))) (q (q (w 0x229427c81d7118a 0x33e34787d3114e 0x11ec240810f02b9 0xc740ca871681fb) (w 0x2a2410786eb086e 0x1a9c00580fd0ba2 0x292c356872f05ee 0x1e3412c8283065a)) (q (w 0x2bbc06781a2821f 0x3341fa810f0406 0x179406b88530002 0x1f5445a87dd0c06) (w 0x4cc30584d50c2a 0x13e444481d7118a 0x127c25085fd114a 0x1a3c3e988a70b56))))) (q (q (q (q (w 0x9fc11f40af815e 0x1afc600803a819f 0xbc06683f50d4a 0x72c2f280d70322) (w 0x13543ee878d0ea2 0x128445288c50c16 0x22dc3e988a70b56 0x75c301868f015e)) (q (w 0x22f4429402f89f2 0x4cc4dd830b10ae 0x2bc06786bd118a 0x182c28f87db0ec2) (w 0x180c017820304b2 0x13e4453888903ae 0x434787d3114a 0x13e4305871e805f))) (q (q (w 0x13e42de88888077 0x13e41d840af8076 0xbe201802e819f 0x1ea087cce5105d) (w 0xbc2ec400b8016 0xd7c5fc84a680f7 0x214a0cac8370323 0x64442f407b80f6)) (q (w 0x182c2e5886b08da 0x68e01781d709f2 0x1ca4383800b13fd 0x18540cb87ab0e3a) (w 0x1cc4435400b83ae 0x217c21183d50016 0x21dc0d1883b0322 0x75c27c860b00f6)))) (q (q (q (w 0x11401785e501ae 0x238c189881280f7 0x2c433802f10ba 0x35c30581d70322) (w 0x33a0d1c4f90bca 0xf5439880cf8d26 0x212c01785e50846 0x182c27c81d70322)) (q (w 0x1ee03d80450346 0x13e430580350329 0x11401785e503ae 0xbc236403580f6) (w 0x6444254035806a 0xd430584f903ae 0x339201ac0cf10a6 0x20d40df807b869e))) (q (q (w 0x33e57b8a4b060e 0x2bbc2b2807d00a1 0x1c1c06785d50bb6 0x28d43ed87610fbe) (w 0x2bda028c84b0c16 0x81c104818300f6 0xfd442584f500a2 0x213c0c880cd07e6)) (q (w 0x12842fe85cb005e 0xec46281330b56 0x1c1c3e988a709aa 0x2bc3058a350fbe) (w 0x14627c81d7006a 0x6d203dc2830e8d 0x20bc42b884f0b1a 0x14401a802f04fe)))))))) (q (q (q (q (q (q (q (w 0x1f6c30e40518b96 0x1f627c860b0d6e 0x2b62067c4f91481 0x176c1b8812f0d86) (w 0x229c3b084d500f6 0x14406787d30fb6 0x35c0eb84f90c16 0x1f401a802f0bca)) (q (w 0x213c45180b0805f 0x3343568c91106a 0x1f4c45388c50266 0x81c057803b0bca) (w 0x9fc417827b0506 0x13e40eb802f0412 0x18742e5803500fa 0x7a017c4f90c16))) (q (q (w 0xba01ac811130e 0x13c427a403b8b46 0x20ba028c6050b46 0x4dc09a407b8496) (w 0x97c13083b280fb 0x2c6113882e815f 0x164a066c923105d 0x1aac41740cf84e2)) (q (w 0x4ce0188b00825f 0x20ba09ac291105d 0x7044174191851e 0x68e0de882e832b) (w 0x20ba0d2c1a5105d 0x162441741b38366 0x6fe2bb882e837b 0x20ba0e0c253105d)))) (q (q (q (w 0x163c4174203849a 0x17e02f882e8413 0x20ba113c2370469 0x18441742298452) (w 0x8d62bd882e80c3 0x166211fc57d105d 0x8b4417424b846e 0x936144882e845b)) (q (w 0x20ba02cc059105d 0x2594417405b80b6 0x97e4c4882e84a7 0x20ba130ca5d105d) (w 0x1dec41742718516 0xa2e11b8af68513 0x20ba147cb33105d 0x298c41742918f8a))) (q (q (w 0xc76663882e85ef 0x20ba196cc93105d 0x6441743b1990e 0x11e023882e8033) (w 0x20ba1f9c68b105d 0x1f94417446d9132 0x129e3e8882e893f 0x20ba28fcc77105d)) (q (w 0x124c41744c38986 0x15de65f882e8927 0x20ba2bdcabf105d 0x40c417457d984e) (w 0x160e582882e8207 0x19a2c4cba3105d 0x3544174067846e 0x1636530882e81ab))))) (q (q (q (q (w 0x20ba2c7c985105d 0x8dc32340eb81d6 0x12f625e882e8b33 0x20ba0b4c169105d) (w 0x1c6441745ab8eda 0x226044882e8b7b 0x20ba078c0f1105d 0x22cc41745cb9a0e)) (q (w 0x17a636e882e8bcb 0x20ba1d4c3a9105d 0x337441741b18362 0x16462c8882e8bfb) (w 0x20ba301c797105d 0xdbc41741d383a6 0x7e11b801e86df 0x20ba11bc953105d))) (q (q (w 0x308c15a4647970a 0x105405d831d07e2 0x8a43d2431d8386 0x8a462588468453) (w 0xc7618e8c4d0453 0x94c00381a30569 0x215c129c31d0347 0x1794003431d9506)) (q (w 0x211c347c3a90d17 0x10941cb4693861a 0xbb4166865c8d57 0x94e18e825310ae) (w 0x996134826500f5 0xe5a134c30d108d 0x8dc257431d8aa2 0x1c62688628aa3)))) (q (q (q (w 0x163a35ec41b0cbb 0x31ca1f3c1a307ce 0x10f40ab88df167a 0x216422a8857107a) (w 0xad455788110132 0xf9c11b8253118e 0x276c59e8c2084a7 0x1c11488568d7f)) (q (w 0x94c4c080bd0176 0x202a114c45b0346 0x326a129c119036e 0x264610445b8a52) (w 0x1b262e480048d87 0x20d2005c4ef0015 0x13be183830b0452 0x27fc38d86df07d9))) (q (q (w 0xbc415846d58146 0xbc411b82ae8dbb 0x31404d80e0855f 0x1bae57586908dcb) (w 0x20d2087c1ad021d 0x23b42f746ef8626 0x1dac12b86828de3 0x194a341c3c70a92)) (q (w 0x22d41568c0717c2 0x1a7237dc893126e 0xc6c53f469d9962 0x1fc2ee431b805e) (w 0x1a6e09a869a8e1b 0x24dc59c856d179d 0x2d40d14719916a 0x74c0448c4c8e37)))))) (q (q (q (q (q (w 0x1a8e2a786a28e3f 0x2f7421f839d196d 0xf14206837a873b 0x1cbe0ba889c8e53) (w 0x12a40ce818b0d41 0x140c4df418b8956 0x1d44553815e8e63 0xd043ed87610fba)) (q (w 0x95c12c83b282bf 0x782057c0af0baa 0x2c7c5918af307de 0x1f543838937030a) (w 0x7862b181930fbe 0x204212cc50d146d 0x2ec408405d80ba 0x8ae288822a8177))) (q (q (w 0x9621d9c40110dd 0x204212cc27f0ace 0x2a0c13c43ef882a 0xc3c00f881084f3) (w 0x1cde0238810803f 0x254239cc9dd1021 0x61c0e78717160e 0x1f7c35c83ec830f)) (q (w 0x9413241cf8b42 0x1840b483f10152 0x11c24580070172 0x4c3e54169882a) (w 0x10f42c383f08027 0x11d41eb42658866 0x18ec1a082650ca6 0x11cc32942658abe)))) (q (q (q (w 0x1fd43f687c10cd2 0x99425487950f32 0x18ec2af849909d2 0x1a132c5a30c1a) (w 0x1b242384047808e 0x14b442743d78c9a 0xba43b1863704ca 0x14ac06f42e990b2)) (q (w 0x2164132884f0c5e 0x216c21480fc84cb 0xa9414184610802 0x1bec3c387bf0ff2) (w 0xa642af8197151a 0x213c40f84e7078a 0x18bc210884b106a 0x9942e086951176))) (q (q (w 0x216431d80d705d2 0x3f636483d710a6 0x5a6662816913c1 0x4de0e2813703f9) (w 0x7164ae86551069 0x20d40e284150155 0x107c32680fd12ba 0x3f6227879a8157)) (q (w 0xc020e2c24908a6 0x3f412442658f9e 0x3304229812081fb 0x7c0e241218232) (w 0x33020e2c1190242 0x7c16688dd01fa 0x7c16640fd8232 0x215a124ca830cae))))) (q (q (q (q (w 0x2ae0bf80ab01fa 0x43a07ec99d1021 0xa1c40f410f869e 0x1ea143c85502ff) (w 0x212a174c5cb0366 0xf5e41e884f1052 0x214a12cc25910a5 0x96442b428b8516)) (q (w 0x181c4f642599096 0x1574255441589d6 0xf542f944218936 0x11ce4118c7888a7) (w 0x342a1a5c3530695 0x35c3d743538942 0x18140bd892888eb 0x25f4678417b8c76))) (q (q (w 0x99e13385528917 0x98e13186f11889 0x212a2aec2350bf9 0x125231bc8530a1a) (w 0x5c232ac951165e 0x49440846f1909a 0x29605285ea824b 0x154a20bc41710b1)) (q (w 0x6cc0e045eb845a 0x1b603685cb00b2 0x17c1dc81c70381 0x23fc270800280bf) (w 0x13f40b980890932 0xe542c041c783f6 0x138622785908773 0x11e40880b9008d)))) (q (q (q (w 0x2422054c0a91021 0x15e42a945818642 0x1cee00f88348b23 0x4f21b0c23306c1) (w 0xb9440f413d817a 0x2ae34e80aa8e87 0x160a245c4a50915 0x4d406a405980b2)) (q (w 0x160e30386b281ab 0x275a05fc607017d 0x3c01e469d8826 0x10e02180b2807b) (w 0x16b2059c42302b1 0x14042cb41598a02 0xa9627f82a48b2f 0x278227fc5090e51))) (q (q (w 0x184c49d401b8036 0x5a607681688b5b 0x84209dc40b0275 0x8a42c442118c26) (w 0x13d630284f48b13 0xc9a2a3c1c30a8d 0x8a415743278c1a 0x31e27680c6855f)) (q (w 0x2162276c1970df5 0xcd442c46858d0a 0x19de33b8858866b 0x2162339c67310b1) (w 0x16cc42c45418a82 0x16e62dc88588b67 0x21622dfc5bf10b1 0xcec42c433d867a))))))) (q (q (w 0xce619c88588677 0x216219bc33710b1 0x109c42c45bb8b76 0x19ee33d8858884f) (w 0x216233ec67d10b1 0x1a0442c46798cf2 0x11be330846e8d03 0x14ca2e1c6610b85)) (w 0x198429c45338cc2 0x1a5e33086968a73 0x11c2248c6610921 0x4718cc2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69827109330999),(1,15717659148632994053505028),(2,2039920),(4,77380144857966264442232928),(5,272377942209205329481682984984),(9,124836201259531671437934642),(12,574470677118281418454619693100),(13,1135028063115092021),(14,120960775782469),(15,16978976813),(16,125357748953229),(17,1351829),(19,141304224686133),(23,544996034964021289),(26,2072604),(28,9445818454209255964768),(29,4686017992406457573417),(30,2804229396312858165257),(31,106390084249003342296588320),(32,63476316187892401968728827312853950484),(33,7416482931522797707397),(34,1630311),(35,102814336778268),(38,1540297599927173193),(39,4056937535863762914958918949142660),(40,38387896323316145659297880),(44,7231884866604762177580),(45,86321394720812),(46,12147064860),(47,484601307183937184813748476998887064510508),(48,86321126219820),(49,12148088886),(50,1085498364362252390),(51,125355600224293),(52,12148088980),(53,222654191878160),(54,1062942430523858988),(58,4464621028124632916009),(60,5679312400108075778818017776025620),(61,792727003912568876),(62,1396168114978594847),(64,544969643463712793),(65,139104394584108),(66,7969822202239789465736),(68,842266049990410284),(69,9187509983536232071320),(70,12819243169),(73,1396149973036736537),(74,74962256316237807839781032),(82,633898146676459638310974324833),(84,95668316930076),(85,136901546942560),(87,911217564834510622683205902383),(88,102816082649132),(89,77380144785889425058111584),(91,45943350564433459233005609),(93,12147925020),(95,1693419987257597977),(99,3991994022425510356742634630166841823202951184),(102,140754468773932),(103,1080995317913477223),(105,1121506819274825830),(106,9445818459157528125484),(108,1860056471401332758),(111,900789752046608481),(117,55617339971801877559967788),(118,16911867949),(119,7220847340483807024486292795359268),(120,70124191552760394246045740),(121,684616970469646391),(122,13872496541113814622281),(123,12483272757),(126,88520954478620),(127,10404391531424638001170),(129,6899870506421901688876),(132,828761848513101852),(135,125907571597356),(138,544994935452770340),(139,66527366463561),(140,974901),(141,9335174008116509614133),(142,107599010140682713744089156),(144,9482766001494115426357),(145,2535593388461943308978765764886598),(146,990879888884989980),(150,7748752016770491319457928920629279),(151,8707705475438841454636),(152,38387859393792600929837097),(153,89464347776934416151158801),(154,132503030800428),(155,33618529652633358863682985623504063929430149791784),(156,421971238869857301982370894341530389184516),(157,4464580474287509880857),(158,100617462030469),(159,139104932896984),(161,10403119255),(163,14966546529),(164,10846969271807239315490),(166,14966841441),(168,84628054247696038992486420),(169,13490495650),(172,13577312605488040747049),(174,1697249090063535636496),(175,62644676799476307715235160705523646537),(177,88521357631584),(178,125907571646627),(180,138552961400885),(181,88521223315552),(182,88520954880096),(184,1139547610493157429),(187,16979329068),(188,15237474508084322050083),(189,572025880273862753),(191,1134999473195065372),(194,10920981453922304860198),(195,6288279874209117990383371617067033),(197,7220805245384278306742397296812050),(199,279803768023161512760277540889),(200,97318121644076),(202,125905155432492),(204,89464348029139843910148101),(208,36574359835272035051053081),(209,12147916844),(210,92919806844972),(213,14564270176),(214,125905155678252),(216,8892154901776957227052),(217,92919806599212),(218,16980476000),(219,13872496543862459277337),(221,125906363687014),(222,132507057627180),(223,132507057872940),(224,1062946280089681964),(225,16711884896),(226,1157564209166491701),(227,484593164627948672424489397037054044766226),(228,139104932528281),(229,3383639),(231,4464548945241693200409),(233,99517144924204),(240,62642425164782221028437763178713423913),(241,842269348928454819),(243,92919941062758),(245,13134626772667739807789),(246,100616656707686),(247,100616522457190),(248,842273747377504358),(250,14093884494345342296155),(251,108203214796074094030086185),(252,3732416491514145200980609972379701),(254,7464206541842138216476592209985566),(255,11342651444),(256,49872654680116184255635481),(257,1062946280492531756),(260,130307497500716),(262,103369946803119918745845830),(263,1711436585126076507),(264,124825391345892443623596082),(269,1121505170209136742),(272,46524764840704485379734106967984250900),(273,15495773987504701005869),(274,562195986370959680856852267883732960378914),(275,1053944579064422445),(276,16711589932),(277,132506923606118),(278,129205167022124),(280,37782732347126299540922406),(281,125907571744870),(282,130307900350508),(283,12148056108),(284,111225344855152483302219793),(285,3911160153072286081028),(286,12482682909),(287,139104127639596),(289,11437841578103627202582),(290,60755016450748669288915046),(291,1396149973036613654),(292,139104931807285),(293,9298240007368015970349),(294,97318524493868),(295,1031434826929086567),(296,4685981958111746170921),(297,13872636157100175204405),(300,111230473644532901928607785),(301,13577312604388730732591),(303,102816619552812),(304,129205368479788),(305,328071751031882412328530964046446490591329),(306,102816552403095),(307,8781713157802637459623),(308,12483272733),(309,3991994022591603004031852681260750946743681058),(310,11437512780695071825939),(312,132503030710316),(316,139104932528224),(318,571716916104356684868427363999525666357344),(323,1135043456814293020),(324,112162736791596),(325,131944684036137),(327,8892375604548790034476),(328,125907840032812),(329,74961813288092927917875245),(330,132503030800542),(331,100617462030500),(335,11363649242107258019859),(338,111225787599526601201098800),(343,819754649259278380),(348,3992298915592384452258898300190992506280091664),(349,92919873527910),(350,136903761535072),(351,544992185666838550),(354,8892235975916099149920),(356,15827770334387825467417),(357,1540287703919870025),(358,16980484140),(362,2393604136999695115865421817053206),(363,12282405033),(364,16711606453),(372,6272654180269088088108),(374,16980353120),(379,104466155331628),(380,129359674893746038485884964),(388,15237573619715274137655),(395,162185079373900),(397,7221270715977427087477443280576548),(398,9445818464107075084332),(400,14563876960),(401,15369576617),(402,262470491963590266310227189794),(403,1022576860013924956295171547177),(406,15906676780),(410,105015911309438),(411,105015911243902),(412,105015911112830),(413,105015642808446),(414,105015642677374),(415,34155881083305462564462617),(420,84628054220671142223552520),(421,1062975419630788652),(422,16175112393),(425,108203214755541697383669795),(432,1071982617543622758),(434,983152),(435,113643491687321268010688537),(437,61151749790195932987001024692961976393),(438,7047258185),(439,72845197051654290191622188),(441,36574359983906217661931561),(444,6653432566578965880628686281580614),(446,534850852836411352306643288212),(447,14020088513050473930829),(448,933445177628166997062571483224),(452,8117540274417870086292),(455,72845750530552538885849184),(456,1072128013667164069139329654820),(457,222658218901580),(462,465560778689257807523524633425844206354460),(464,1121526064956866662),(465,139103590490214),(466,11437445226701668032534),(467,128452353245149422426816524),(468,12147793964),(469,1044943977483362406),(470,99135754568056224639819793),(471,69288544861294174168352290149648072729),(472,16175177772),(473,12101573075742717714500),(475,8560262142083443753063),(476,132506722279629),(479,314470926044028333224708390928),(481,12618104424505583067167),(486,3542139693309100163076),(488,72846488485888830138253452),(490,132505178546272),(491,68916151235375107366264854),(492,132505178087520),(493,941364485729419361),(494,1080978823225409633),(495,7416415369282788204646),(496,139103053258848),(497,5050894464705914012381962935926886),(499,16980025388),(500,13134550210374026240036),(501,10330613570575056158737),(502,10330613560681330614297),(503,14831845404),(505,1139536612960788524),(509,11363649242107861999621),(510,314474553079777633935093571625),(522,4464598511229095051300),(523,141303418437728),(524,139103926198368),(528,13134563722822712401956),(529,119310501748832),(530,14832738400),(531,122606217838688),(532,12986944725439260123167),(534,13872496543863264780361),(535,14093884491596093153335),(536,15643388465343460237338),(543,3911142140323983622172),(544,136902688047206),(545,122610379268192),(546,122610110832736),(547,141302076940384),(548,36574359983910066019967024),(549,84634253245453817249964057),(550,9445723876418527690848),(553,77380144857964063338397792),(554,16711589912),(555,1135028615823720545),(557,1085496718181867684),(562,77380144857966262361595948),(564,127556637737062),(565,9445732885817342951520),(566,100617462030380),(567,14966571135),(568,1157563658806485089),(569,74960411403112716518473830),(570,109959283679257),(578,9445732885817342558304),(579,9445732885816805687392),(580,8191345279406278180960),(581,130307496837232),(582,1157563659344281697),(583,1157564758855909473),(584,1157563659343356001),(585,1085493417432391724),(586,12618144956902229458966),(587,544992186539253798),(591,9335110950025614884908),(593,154489504727128),(595,1139536611148349484),(599,12148048034),(601,61146779985817826300984902916254187536),(602,16980353052),(603,1139543212581232742),(606,9187541524126652244012),(609,1085493417767936044),(610,131957435752551),(611,990910678767517844),(612,103371385356389055682125846),(613,1139521217516175456),(614,886420382720331309042683936869),(619,131407277252710),(620,1139532205316579349),(621,1139543212782493724),(622,130857454321766),(623,1071984267951915110),(624,16980221996),(625,9187550514281664790630),(626,130855172620390),(630,69290390590285014679730980349404397609),(631,16711131195),(634,38387896323314496458965080),(637,871594416043372474616028250129),(639,99136381829425519143714824),(643,1507509),(645,34897455101276050864788056354160162675326743650345),(648,132506789388390),(649,136904835899494),(650,129757741654118),(651,128108473950310),(652,1058471819668267052),(653,132506789159014),(654,132506788896870),(655,129205166882860),(656,136904835407974),(657,128106594902118),(658,1153058409173942374),(663,9150666052577034305639),(664,9150666052578913615975),(665,1076488965479981159),(668,1080995313886421095),(669,36573732681992429199761428),(670,8855486619451510816871),(671,9150634524630863642727),(672,132507191197798),(675,72544330853996859556151392),(676,89464975092333711976595481),(677,14093884498194169970782),(679,132507057823788),(680,12148031532),(686,129207985283116),(696,1134973633060839465),(697,38388007003783337366839358),(698,574459795051730768537810542629),(699,1058473471150161964),(701,70124486700667224745820204),(702,9335110973116701286444),(704,990899682308989024),(705,544992186539212836),(706,16980582496),(707,10268876828),(708,819754648185503788),(709,1153060608398893261),(710,1058437182904361004),(711,16980344876),(712,1139541563380900010),(713,1080995317913337959),(714,1135039063399366701),(715,13577312600538829135913),(716,89464679944435130163339289),(717,31435650307131915578294289),(720,1693419986854797337),(725,77380144857966260213563436),(726,544996034964373577),(727,1121522213579038868),(728,132507192090726),(729,132507192090750),(730,100067035111527),(731,132507191599206),(732,132507191599230),(733,131407411134566),(734,1085496715362746412),(735,131403384602726),(736,1153058409174204518),(737,1080995317913337983),(738,125907571605606),(739,1062975417483550822),(741,97318121750572),(742,15237582615366771056665),(743,38085332565780143012126743),(748,16980516960),(752,71938096822548198619160678),(753,15532703507747539623977),(754,12550692908),(755,732932442902969873816969617444),(756,1085493416425758764),(757,1071986469458370604),(763,37783396483985288825479204),(764,3088713),(765,1080973869852729385),(766,129757741097004),(769,77380144857966262831267884),(775,1540287703718494281),(778,13208364209366676987945),(779,572023680042541129),(785,1693419987928932440),(787,1157564209167015989),(795,131954817966121),(796,1121526064956604518),(799,802269773511268712308472545305),(800,8560181062994285052006),(801,49265756498323575217979396),(802,106390084249003342497554457),(803,17181941804),(804,1860069666144845897),(805,122106156919098102325657658),(810,314466089676554483768788041750),(811,140754468831328),(814,990910678767673506),(817,12987079847173117673545),(818,36574175444402937182527513),(819,32519805391902110371276338178368155942203129241604),(821,14093884498194169970750),(822,17181941989),(823,1720444884026638398),(824,127558718095404),(825,141303284752510),(826,38388007003780587983773788),(827,131406606360702),(828,140753462083710),(829,140753461821566),(830,140752388079742),(831,1153052361390276734),(832,130856783429758),(833,402914429279697448053262926548351267880985),(834,141304224686206),(835,1153058406086811750),(836,9187509965939146596454),(837,12550438956),(838,572010483151200281),(839,12550840364),(840,17181941856),(841,99514191282205),(842,140754200109158),(843,1157563659344281727),(844,1860043277261799497),(845,77380144848939819505287212),(846,84629271813875194875027476),(847,9445732885817342435424),(848,2804229396312455528452),(849,1085493415284359212),(850,216056316706820),(851,218255339962372),(852,16624242828372074685399044),(853,15705284704),(854,217706389553168),(855,1085496718383169638),(856,224853215133712),(858,13023932792477925818390),(859,3481897),(860,3547417),(861,206716307021897),(862,1121517266984673442),(863,279803768724151291762180300820),(864,1396185707433091097),(865,84630304939647306456891417),(866,3219725),(867,3318029),(868,2040049),(869,215507366297616),(870,129661279064764051601522700),(871,855784545454309478),(872,111225344837137533896089645),(873,15705120965),(874,30528955861346805629558809),(877,3449113),(878,9150404815209196880020),(879,3514649),(880,84628386370159656615223316),(881,3219739),(882,10330573015638689914899),(883,3416349),(884,3547421),(885,16979574880),(886,141304223744112),(887,12080619549),(888,1139547610493526069),(889,106389641527147773028442129),(891,3252519),(894,1153058405952594022),(896,3449129),(897,3088681),(899,3547433),(900,3219755),(901,3547437),(902,111225344855152482161270801),(904,14610325736477352624161),(907,4464580470439084851220),(908,126035128849273411609141289),(909,12147957804),(910,3547445),(911,842272647462830124),(913,1031432078150107238),(917,3219773),(918,107599010176718108034105380),(919,32039854976015955489079300),(920,13872496543862459473993),(921,3350847),(922,1121515067961434281),(923,102815276302364),(924,16978903068),(925,16980017197),(926,3252549),(927,4464575992129567252521),(929,136901614280744),(934,3449161),(935,113945095817803035383988232),(936,3514697),(937,108203214796076295335501894),(938,206716709838952),(940,217710416576588),(942,1121527162589200486),(943,224307486343244),(944,3481969),(949,89464975092337560468619289),(952,8560181062994285076582),(954,216061149134924),(956,4464621025928092917792),(958,7010605021756537356391),(959,7010605022307299950695),(961,1396149973036736534),(965,2109610787560398836092710112460808),(966,3514721),(967,7379458829088432398438),(972,3449189),(976,2393604140929220610521119094079558),(979,1396215944204165145),(982,218256615301124),(987,2324550991755692195856),(989,1085476374129746022),(993,17181941872),(997,1860053724232958002),(998,1878068122742439986),(1003,3088753),(1008,89464237222574612355031048),(1012,4686036011203349413976),(1018,3383679),(1019,3023145),(1022,1071984266005733478),(1030,10957874945921974403120),(1034,11363442076524398977029),(1040,7379454300749256532008),(1042,12282405017),(1043,100617461899412),(1046,1085496718383431782),(1048,139104396091436),(1057,10604470301),(1058,1153058408301404262),(1062,139104932896953),(1064,1062975417483559014),(1069,1720444885033295934),(1072,1121500773102198886),(1074,12986944728738331598869),(1076,10330901809197545078792),(1082,139104932921440),(1084,1121505170209161318),(1086,828762947690102886),(1087,12986944727089064181789),(1088,106389641527145573267013661),(1089,108203030288100962167349295),(1090,1540284403572727833),(1091,12148088997),(1093,1121515067961417897),(1094,84628386437720248095547414),(1095,1121522214451314790),(1096,1807988108998335512592),(1097,3416373),(1099,14966800539),(1101,309521886523486864888958779480),(1102,3911115109376611991556),(1104,3481957),(1106,3383607),(1107,3383655),(1109,1153058409375244457),(1110,1153058409375260853),(1111,3088695),(1114,3416445),(1119,130855172096039),(1120,1139539913710575785),(1121,106390084249006641569333277),(1124,21762362033678585266511876),(1125,101167217803417),(1126,8892402609102311964774),(1127,15369412773),(1129,17181941869),(1131,140754200338633),(1132,1139543212245155942),(1135,12987079838376688615449),(1138,3449209),(1139,10872889493),(1141,15369281580),(1143,1693419987928916021),(1144,1693419985244069913),(1146,127558718529717),(1147,1121522215860740198),(1148,1121515066619142246),(1149,101167352037528),(1150,3911115109377417396240),(1151,13134590746619634556964),(1152,15369412756),(1153,127556637212711),(1154,1153058408301519029),(1155,101716973527080),(1159,37178933551661625973080100),(1160,99136086636474997667995656),(1161,101716168220792),(1163,130857454600294),(1164,1062977070777671843),(1166,127558718398628),(1168,38387859393792603681300521),(1170,97318121373740),(1171,1693419988264558693),(1175,13909281931324297969696),(1176,136902687924377),(1179,3416421),(1183,578498801301793609075912408209317337104388),(1184,16980344944),(1185,13134626772667739963428),(1186,1387138925356941332),(1187,1711436585059000412),(1189,107598567396306946577735716),(1191,13135108667723607474212),(1192,1396146124611698710),(1194,34156065519222651804262430),(1195,12148088985),(1196,1121527164468248678),(1197,75264081780615867719270552),(1198,16711590041),(1199,36574175471429483755839529),(1200,1139543212245295273),(1204,13134568225872583958569),(1208,881479806860929592300569116708),(1211,1720444884831969342),(1212,38387896323316145659248702),(1213,131956697145449),(1222,16980344941),(1235,107599010140683813456879657),(1242,206716709838936),(1243,127558718136453),(1245,4648863265240255807504),(1248,1860035029313708057),(1250,99136086609449551411879961),(1252,36573843362444225194147860),(1254,10330573032681254363144),(1255,69954355694689031828026705914550755336),(1260,1153058409174204617),(1263,32644797613767974376046633),(1265,2109588490735310581555671108599816),(1266,18777394181725372475888011872353550344),(1276,1396149973036711961),(1283,89464347821974261319671843),(1289,89464680070535919931039752),(1296,130857454583910),(1297,10330573028282805157896),(1298,1693419987928916056),(1301,12618104424505784598598),(1306,1693419988264558633),(1307,111225344855152483302449200),(1315,11437445230550093045801),(1318,178677753790540),(1325,4686036011203349512284),(1330,13872496543861586862121),(1333,10920940910530273771537),(1337,4259943249667425820696730748161635561790423081),(1338,111225344864161882050404429),(1342,32521868193137626719465416350836320351058187894824),(1344,206716307120231),(1345,141304224751712),(1346,13577871053491303743536),(1349,34156213151728635316871185),(1352,141304224751742),(1353,89464679944432381115793433),(1354,84628386437713650757304337),(1355,38387305919409498479771664),(1359,2292179711696442697310855957446664),(1361,3763460089245669244944),(1365,4685968447862754517065),(1369,1121523865061089461),(1371,693303852728149318016837033992),(1372,15705350341),(1378,16980484325),(1379,2190757759251544668352068463411268),(1380,33853834064321745101848592),(1381,13134568225872584024105),(1386,136904835670118),(1387,136904834859080),(1389,3911115109379162546180),(1391,4847968826755652556393751635623984),(1395,13134590746069945851940),(1396,14093884496544566927454),(1397,141304223744096),(1401,13134568226422339739683),(1402,1765480877145907216),(1407,10330847766002016632840),(1413,15369437365),(1416,12080619579),(1418,402943173672859391269022351191967659212808),(1420,3726688208735562776580),(1421,36573991003988746660323369),(1422,33854018603831622046941233),(1424,12986944727638819987479),(1425,13134563722822712401961),(1427,136901681406077),(1428,572010482949873689),(1442,314470925933374899177314893846),(1444,32644797613767974040477737),(1446,4169428086949006385193),(1447,1697253590914048327684),(1448,1058448727910678691),(1450,84628054184646193965113349),(1455,124827752619213018826031174),(1464,824258248953847960),(1468,130870389266233430349479961),(1471,99517010829460),(1473,16980459741),(1478,140754200109225),(1483,34155954870293305160704032),(1485,84628386370166254490329113),(1493,7748194939520871458821082179813392),(1495,106389641527148872540430368),(1496,12147916837),(1500,37783396461468940426248280),(1501,99136086636479396184662024),(1502,2292179711696774774715384676401169),(1504,106390084249006641569308697),(1505,111225861386506744732852297),(1506,38387564236874176417480720),(1507,4685981958111075434569),(1508,132506722279588),(1510,124836238139509019974737924),(1512,940942028867007175288410570820),(1514,15827837896629580013590),(1515,3911146645022182850576),(1516,12138489076939867340822),(1523,14646867932857311076356),(1526,3837386678229071609881),(1527,127558718357541),(1528,12349513749),(1539,107598382910851808959569961),(1543,7969822189595405746312),(1547,12986944725439259844629),(1549,1121522213579038889),(1550,106390158035981287140098077),(1551,6247281772059056059876542721064980),(1554,16911867933),(1558,108203214796077944535818278),(1562,13134644792563942072356),(1567,125907571744937),(1568,1044961022195327139),(1571,8560118009301034123397),(1574,12148031637),(1575,591802740230241978952446304281),(1577,32040260867454665727688722),(1578,13872496543862459400233),(1580,572019281996030025),(1581,13134590743870720876589),(1583,104466155241623),(1585,16980475997),(1586,111225344864159682825412653),(1589,463910897484898329),(1590,107598235323386771469148165),(1593,10330613560679719968788),(1594,139104932823166),(1601,1860043276858998806),(1602,1540282755513245718),(1604,564555670680316749599629361193),(1605,1693419988264460329),(1606,136905037226185),(1607,16175177957),(1608,1787958191875989522),(1610,1693423287000637465),(1614,13208413748962376884262),(1616,14093884496544902397999),(1617,106389641527145572998578207),(1622,314470926044037348120745877545),(1625,141303955308640),(1633,12483723389),(1634,16912957493),(1638,77380144857950869198864553),(1644,15237474524029119815705),(1645,7220795340956863731536012347850756),(1659,12483272749),(1660,16980517084),(1664,3088737),(1670,7969682573058819293217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2042247c661091d 0x114440841018202 0x2b6056881088a3 0x20420b3c1671021) (w 0x18440840b98172 0x16e02d881080c3 0x20420b0c1611021 0x5ac40843e187c2)) (q (w 0x58e0b1881082d7 0x5ba08fc11f1021 0x41c22b416f820e 0x115e2028bd4820f) (w 0x1502330c4110ccd 0x12642d6453f8a7e 0x17d2333c59d0a82 0x6ac22285f10a7e))) (q (q (w 0x14fe2dc867a888b 0x3332359c1bf0c05 0x2b5c2f346fb852a 0x1428086b71526) (w 0x19ec0a686788bcf 0x7344068204829b 0x141e2836309ca 0xdc364828b06da)) (q (w 0x1952102c84b1016 0x222c41e88350196 0x246232ac4050e6a 0x190413785c30a9a) (w 0x144c36484691442 0x19e4067867c84df 0x6143fb8158819f 0x11a451081cd0b3a)))) (q (q (q (w 0x1ca60d980068d6f 0x111c4ec41a5834a 0x106c48e802307e2 0x106c1db852b069e) (w 0x41a1dbc52b069e 0x247401183f1076a 0xd3c29583b7191a 0x202a083c41b027e)) (q (w 0x1cd408d883d07da 0x5643a1411b8836 0x20f21dbc0050452 0x244c170881f0016) (w 0x20d2005c61901ae 0x1b5c3de83ed076e 0x101423080cb01b2 0x111e17081c8876f))) (q (q (w 0xcd432d82611705 0xab42ff8a731522 0x1e7c38e823d060a 0x65c08c84e91596) (w 0x143df81590ff2 0x20f4223880b0146 0x14ae548865882b3 0x10cc0ab8cad08fd)) (q (w 0x14ac469865f1506 0x155c2aa87870ba2 0x202c00281590ac2 0x1e8c30a883d088e) (w 0x117c21b843088ff 0x6d42ff86ad01f6 0xa7c15686a7113a 0x12b43cf88a10e3a))))) (q (q (q (q (w 0x212c20d83870682 0x2a4c1dd80290062 0x11fc2ed8a130332 0x155c2b0880b0146) (w 0x20f40ac84470aaa 0x18541ae81d103aa 0x1427484cf09a2 0x1e8c0cb81190932)) (q (w 0x8f207dc7bf0dfe 0xc7c523883d066a 0x16742d18a910cf6 0x3ee390800501f6) (w 0x31d20acc4b51319 0xb3400284b504a2 0x2a0ccc4b50cbe 0x2a0c27481c91556))) (q (q (w 0x252c4698a910b46 0x65c0cc80fb126e 0x44a005c0050932 0x147c35080f90022) (w 0x55c15686bf053a 0x2c40580a3053e 0x138432f83970866 0x234c2aa85611506)) (q (w 0x8f44a58c5b095a 0x3ec3738893126e 0x126400284e90332 0x244c0e4400b832e) (w 0x56447f40118c32 0x36436b87950236 0x101423080cb1096 0x44405800518b2)))) (q (q (q (w 0x3e6548800b103e 0x3ee002873501bd 0x2a4407d80f91079 0x18ca07cc00b103e) (w 0x3e4323411b85be 0x2a4432340f9803e 0x31640ccc01f02b3 0x106c42580050386)) (q (w 0x207c41e811b03ab 0x19ea08dca910016 0x1c9a218c67d189e 0x10c418f80930592) (w 0x139c24c883d106a 0x211442782df05ca 0x102409f86330c5e 0x202c5488b8d1096))) (q (q (w 0x141c41a445f8022 0xc7c393809308ff 0x102441e84310592 0x202c5488b8d1096) (w 0x117c31684e70022 0x1484296884f0932 0x46c16b88348863 0x14b44278431056e)) (q (w 0x75422f411b8a42 0x2a4408d88ab106a 0x16ec5c1865a83ab 0x7560ea8a910cf6) (w 0x24c39386df0895 0x20d441e81d5063e 0x46c31888ab05be 0x44405845f0386)))))) (q (q (q (q (q (w 0x31ac47b411b9522 0x2a4409f88d71096 0x20d422a811b103e 0x16740a641d58332) (w 0x2a440e183c50bae 0x115454987010f82 0x14042b186c90516 0x46c033881f000a)) (q (w 0x213c0cc88350452 0x55c25a414d83aa 0x38c04c83f105da 0xdc065840913c6) (w 0x1b7c2588341029a 0x2a4c37f8705126e 0x19c364828b08aa 0x158c08d881f0a02))) (q (q (w 0x20d411481d5109e 0x1a520a6c0050332 0x158c0a6884b1692 0x8a414581d5109e) (w 0x143648199106a 0x53608d881f1522 0x2414427800b1069 0x2a4434a841b13b2)) (q (w 0x53441e811b103e 0x1a4405b81588333 0x46c40f8a91000a 0x213c0a6883d088e) (w 0xd7c0c780cc82b3 0x4fc42681c30a4a 0x2a44002883502b2 0x111c40581991096)))) (q (q (q (w 0x46c40f814d107a 0x56616d820c819b 0xb2c2ce84590cf1 0x229c0ac81cd09aa) (w 0x184c48887490396 0x202c01b852506be 0x141e2890507fe 0x135c102415985b6)) (q (w 0x19c29e856311f6 0x22b413c8159109e 0x18dc066822905b6 0x20f422381991096) (w 0x2a4408d881f029a 0x1a42066c0050d92 0x207c1148005067e 0x1a4208dc4550dfa))) (q (q (w 0x334002811b18b2 0x1d0c283411b909e 0x10145a281d7029b 0x33400280cb0d22) (w 0x241441e869508aa 0x213c08d884b0836 0x944445881e8237 0x213c11480cd000a)) (q (w 0x43411041598836 0x904503831910ca 0x1ae438587070f0a 0x1cac10f87770396) (w 0x2a8c57a82fb092a 0xcac1948bbd108e 0x1a340658b29063e 0xa9c3268461080a))))) (q (q (q (q (w 0xb6c1458501107a 0x23e4220881f00ce 0x1b24425841b02b2 0x213c2b18455019a) (w 0x46c54180050452 0x8a419f8004821b 0x46c541884f08aa 0x23da086c14d021a)) (q (w 0x106c0e1884b18b2 0x334002810d027e 0x20d428986f0821b 0xcfc39c411b821a) (w 0x1408688350daa 0x18a432341599096 0x56440581c9003e 0x148440f811b109e))) (q (q (w 0x92456a810d106a 0x56641e810d106a 0x12d426c81570d7d 0x1432f818f8866) (w 0x111c405810d106a 0x212c290881f02b2 0x2a0c32b419995aa 0xcfc2c241998332)) (q (w 0x72416681988393 0x212c0ac84471016 0x142908ad5103e 0x2eba0acc11b109e) (w 0x24dc3c48ae7195a 0x1afc36c86db0876 0x28c0ab8b9b13ca 0x103c01b81970a02)))) (q (q (q (w 0x213c06681c90e72 0x1408688350236 0x17941b186408333 0x111c00f862f0242) (w 0xda40cc880b083e 0x7ec0ac810d106a 0x4340e288348243 0x210a0ccc84b0d2a)) (q (w 0x2e0c130851f0666 0x7ec175858f096a 0x66405b815902e2 0x43441a80050242) (w 0x1ce20e2c11b109e 0x4340e4c835047a 0x140908199016e 0x46c427810d106a))) (q (q (w 0x173406640b7838a 0xb7c41e80111016 0x5640b880b7103e 0x2242090c10d106a) (w 0xdb41e285dd003e 0x13ec3de811b109e 0x1e1423084050196 0x1434683290656)) (q (w 0x12d432f8555019a 0x20f4008880b07da 0x5c405b881f05be 0x1b5c086883502b2) (w 0x5d44b841998242 0x38c0ef8099093a 0x212c55188c90caa 0x1be42aa86270332))))))) (q (q (q (q (q (q (w 0x12d4035865f0cb6 0xfb427d832b0652 0x32c230868d080a 0x1c543c2879507f6) (w 0x46c42781210dae 0xa64008880b019a 0x2dc40f82df107a 0x43441a815902e2)) (q (w 0x7f2035c15910ea 0x12d43de865f0aaa 0xedc195832901b2 0x118434684050196) (w 0x66c00284e90b46 0x20f4008880b01f2 0x213c005881f01f6 0x3342c2810d106a))) (q (q (w 0x37a008c06b027e 0x2c40f80050a6e 0x16140868835109e 0x2e035813f019a) (w 0x20d4005801102e1 0x106c06f400b821a 0x33403585850016 0x1e145d7400b800a)) (q (w 0x2f5c47e81cb02aa 0x47410783430572 0x13cc24c855f054a 0x1f435a84288023) (w 0x2c444dd406b8f06 0x256c41a878300d6 0x1e743a98011109e 0x1c9c3d487f10f8e)))) (q (q (q (w 0x207c2cd81cd03b6 0x31ac0658bed0592 0x107c40583ff107a 0x184c1e2800b10ae) (w 0x212c62c835f09e6 0x1ae0e180050836 0x1f61bc8bd717b1 0x167417e81470d01)) (q (w 0xcd403e85650ba6 0x1d4c00884ef108e 0x1ea43f887c70f3a 0x215c20f880b07fe) (w 0x13cc30983c50016 0x106c4258c5906be 0x1d0403581c3000a 0x166c30984570d62))) (q (q (w 0x106c42584f306be 0x70c20f880b000a 0x55423182d48023 0x157c25e884e80fb) (w 0x96c1a0881f0aaa 0x1ef41d989c50da2 0x1f40088c830e92 0x215c20f880b07fe)) (q (w 0x184c0e183c50016 0x212c1af800509e6 0x155425e40118836 0x8ea03ec6d104b6) (w 0x1e345158753007e 0x1ef43e381cb114e 0x3c06e881f00fa 0xecc48889c50682))))) (q (q (q (q (w 0x215c20f880b07fe 0x184c0e183c50016 0x212c1af800509e6 0x176a03ec84f0836) (w 0x229c3e084d504ae 0x2de2d287490e9a 0x169405b812300f9 0x70c1e2800b10ae)) (q (w 0xd7c00284f30c26 0x2e5a03ec41b1096 0xeb44888bd701ba 0x2de1af84f3078a) (w 0x28ac269872f1869 0x1d2c0e588a7126e 0xd142cf80b70e92 0x157c56387a10686))) (q (q (w 0xd7c27983c50932 0xcd434040b7818a 0x3665938459019b 0x1d343c4843908f6) (w 0x56c06c878a81bf 0x316406f88fd0066 0x28ac03e80c900d6 0x1d2445387530396)) (q (w 0xffc279861306be 0x107c405800b10ae 0x70c20d884b078a 0x255419240d9800a) (w 0x13542ed84a10aca 0x3642ce84cf0ba6 0x229c3e08a2b0ea6 0xffc3a4874d0396)))) (q (q (q (w 0x70c1e2800b10ae 0xd7c00284f30c26 0x1ac15b841b1096 0x1f420f880b0192) (w 0xa741a982ac81b3 0x1e4441a88a70e3a 0xde401f8c1b0f0a 0x36c40f87410d4e)) (q (w 0x1ac4356802d01ba 0x3641d68911138a 0x31403e80b7109e 0x202c1ff80110192) (w 0xf140058857083e 0x1427986130386 0x1ac20d884b06be 0x157c344884e8023))) (q (q (w 0x1ae0058857000a 0x148403ec9b7000d 0x4420d83630436 0x3661b6884f016f) (w 0x2184238867309c5 0x36e364868703da 0x106c1b1801110f1 0x1d8406c825a81bb)) (q (w 0x106c42583c50e4a 0x4403580050386 0x7344a8847e80d7 0x4406d883d01ba) (w 0x2c20d81c306c6 0x9743c140d980d6 0x364172883512a2 0x2c06d883d00d6)))))) (q (q (q (q (q (w 0x4420d83630386 0x15541d0884e80d7 0x2c42b825b054a 0x70c20d884b078a) (w 0x223a06cc011000a 0x284c105884f0306 0xdc002850d0022 0x107c405841b1096)) (q (w 0x23dc3f0884e81bb 0x1c1c06e88350452 0xdec1a080d90f92 0x207c286803704f6) (w 0x107c40583ff00d6 0x70c20d884b078a 0x96a06cc011000a 0x2c42b836d0abe))) (q (q (w 0x70c20d884b078a 0x9ec40f40df800a 0x215c12d85db0d12 0x70c42583c50016) (w 0xd8c510859d000a 0x37c42785130836 0x1ac40f40df8022 0x1d343e080df0c6e)) (q (w 0x1ae20d86c901b2 0x213c40f821b00f9 0x1b24273836d0c6e 0x4420d83631096) (w 0x9643fb859880fb 0x223c47b8195106a 0x2c00286c906b2 0x202c20d884b0386)))) (q (q (q (w 0x11a206cc011083e 0xd8c00885131882 0x36400340f98836 0x2dc40f80d981f2) (w 0x137c31688fa816f 0x734354859d107a 0x174c00a809d02aa 0x38c072820706f6)) (q (w 0x1b6437f874b0f7e 0xffc0cb8bbd075e 0x440e183c506c6 0x2dc427855f00fa) (w 0xdc002800b10ae 0x107c405841b1096 0x27605d82b0802b 0xa2c0c98b790f91))) (q (q (w 0x5441a822904b2 0x106c42580050d92 0x213c0e1841f1016 0x27200ac00b016e) (w 0x8a43a180e3862a 0xfac21489ba81f3 0x1f1c2e686b90f1a 0x16742e987bd0f92)) (q (w 0x254404981cd09c6 0x55465140fb878a 0x1e342ee83eb1122 0x1c9439387610dbe) (w 0x20d418884ef01f6 0x207c06d883d01f2 0x2dc427855f002a 0xd8c1ff806b00fa))))) (q (q (q (q (w 0x2c42b841f1016 0x70c20d884b078a 0x19f200ac011000a 0xb4417e862b028e) (w 0x1ae3db885b066a 0x1f241a0870701b9 0x9ec06f8a9f00fb 0x1428683c507fe)) (q (w 0x20f406d881f006e 0xd8c00880150196 0x106c425800b0386 0x28da05bc41f1016) (w 0xf141ff8a9f00fa 0x207c01b80050a1a 0x54065883d01b6 0x2c0e183630022))) (q (q (w 0x107c405841b1096 0x1ef43fa806a80fb 0x25641d7884e81bb 0x81c03581cd0ff2) (w 0x1ab464880370e0e 0xa0c06e85d30b3a 0x31442380b700fa 0x14341e280c10192)) (q (w 0x32c41e80db103e 0x4420f880b002a 0x70c20d884b06c6 0x1ae002800b10ae) (w 0xcd4066814705f9 0x167403587ff10b6 0xa0c3db80dd0ba6 0xf1442b80b700fa)))) (q (q (q (w 0x36c40f850d0192 0x1400581c306c6 0x44423841b1096 0x54065883d0182) (w 0x213a035c41f1016 0x14035855f01b2 0x20f406d881f10ae 0x107c40580150196)) (q (w 0x106c0e183630022 0x2c42b83070016 0xa2c4e787c080d7 0x20d411482db04b2) (w 0x207c286803700d6 0x54065883d01b6 0x212c1b1880b0022 0xffc20d841f0386))) (q (q (w 0x4600580050d92 0x12c421980bb0039 0x1bfc49b8719062a 0x763f08193002b) (w 0x1704659836304dd 0x441b4801d109e 0x2c42b80050ace 0x8a4364828b03f6)) (q (w 0x54105406b85b2 0x212c119884f00ce 0x142b3801100d6 0xa2c0fd800b10ae) (w 0x154a00ac2290d92 0x1b4c0be838915be 0x2ec1f886bd056a 0x1fbc32983150866)))))))) (q (q (q (q (q (q (q (w 0x1844185893f108e 0x213c2ca80670c76 0x212c34a82331966 0x5401b80310056) (w 0x115400882d9107a 0x2c42b80050ace 0x8a4364828b03f6 0x22142f38772802b)) (q (w 0x441f886d30b76 0x8a40c9828b08aa 0x1b24005869508e2 0xae22082db107a) (w 0xac018c3150175 0x215c00286b706ba 0x2b5400a82290016 0x17540e680d28057))) (q (q (w 0x1c6437f87bf030a 0x142b3802b0866 0x2c42b86c90516 0xdc00e402b8452) (w 0x1154008802b1096 0x2c42b80050ace 0x7611486c90516 0x1c1c1a08bef1525)) (q (w 0xf1420787c9153e 0x11544258259006e 0x2c42b80050ace 0xae11486c90516) (w 0xac035c3e30115 0x7442785131566 0x7ec4ae8011002a 0x7618a83ee802b)))) (q (q (q (w 0x213a015c4091445 0x18dc2808ab300d6 0x14364801509ce 0x560fd895d0022) (w 0x1ae48081070175 0x1f64258c6b08a9 0x2c045c31510ad 0x1f441e40b78452)) (q (w 0x1ac05b80bb0b5e 0x2d3441e406b802a 0x1f416d80e280fb 0x1400a806b109e) (w 0x534114800b10ae 0x4f45b88006802b 0xe5c080851e80d7 0xfc402c845100e6))) (q (q (w 0xd7c2008ac70682 0x2e403081b30206 0x157c24c84e90022 0x141e2800b10ae) (w 0x309466280ed0d16 0x20d4008800b02d2 0x322203ec84b002a 0x215c00283d70b9e)) (q (w 0x2de00a88350016 0xb84064cc5f0ef9 0x28dc31a80b7066a 0xc1c42381691786) (w 0x14f456587990f82 0x1b24425807d103e 0x129400a88350022 0x2c42b855f09d2))))) (q (q (q (q (w 0xcd4064407d800a 0x173c1d240b785d6 0x129441e8c8913be 0x20d45658795114a) (w 0x2c42b855f002a 0xb8405b40c9800a 0x20d418380c9108e 0x207c0058857002a)) (q (w 0x211c06483350efe 0x5441a881f060e 0x142a05bc00b10ae 0x2dc31d83fd0b46) (w 0x1e543cc87f50f82 0x20d408c881f1596 0x215c2af84e9002a 0x2e3205bc0050016))) (q (q (w 0x44364816908e2 0x2dc0058015106a 0x8943ba40c980fa 0xa140ec870f0e12) (w 0x229445380af185a 0x13a42ea84990232 0xaac01e80e681a7 0x1b5c3ca8c350952)) (q (w 0xf2c23b847901a6 0x13a418884990ba6 0x194c1bf820f060e 0x2b6c254403d8abe) (w 0x34e38a879507f6 0x215c2af81190f96 0x20d414c80050016 0x1f2c3de40d9802a)))) (q (q (q (w 0xdfc06c859f007a 0x7ec1b484990232 0xa6427489311016 0x32cc1078735107a) (w 0x5441a80110c5e 0x1f405b85370abe 0x324002800b10ae 0x24c1e1832e81b3)) (q (w 0x4643af8733080a 0x1241ee40db8c7a 0xd0406ec38b070a 0x174c3df89370952) (w 0xd7406d83990782 0x72c4538883099e 0x12642748119114a 0x29d406940df8abe))) (q (q (w 0x126427480df0f7a 0x18f414c83690abe 0x37602280dc81bf 0x34c25483990682) (w 0xda424c86c90f2a 0xa6427489311016 0x32cc1078735107a 0x20d406480110c5e)) (q (w 0x2dc29b855f002a 0x36431e800500fa 0x372069c00b10ae 0x443178cb30d92) (w 0x32403e80b70a6e 0xa14363871281f3 0xfec2ee807700aa 0x1e6438e86cd0f82)))))) (q (q (q (q (q (w 0xd04254879f0f3a 0x10e41e08c2501f2 0xc440fd84990732 0x37c2d2829909d2) (w 0x157c183820f01b2 0x20f4064862f1966 0x14dc498880b0e6a 0x5441a807d016e)) (q (w 0x1b2400588570022 0x22940e580db000a 0x36406f85a501a6 0x20d43648307041e) (w 0x24c4405855f002a 0x20f4002800b10ae 0x443178cb30e6a 0x32403e80b70a6e))) (q (q (w 0xd1c39e801280ab 0xfec3f383690232 0x24c440587f30e3a 0x2dc39a883d0532) (w 0x1e64254801100fa 0x20d427480550fda 0x215c2af8499002a 0x372009c0050016)) (q (w 0x12a41a080130732 0x32cc02a87ed0f32 0x2dc29b80c90c5e 0x13a424c855f00fa) (w 0x215c00880050d92 0x131417d40138016 0xfc202ac335019a 0x19ea03bc58707de)))) (q (q (q (w 0x1cdc003407d866a 0x3262ae868a816f 0xe5c55c845107e1 0x4c42780110192) (w 0x20d40768cc5184a 0x3b4023800b002a 0x20d40058c25198a 0x2e40034013802a)) (q (w 0xd7c20483768193 0xbea069c341019b 0x94092807b011a 0x54c1ad80210172) (w 0x331407685e5045a 0x5441a800b184a 0x5144214025872a 0x1ee116851f05f6))) (q (q (w 0x36619b833503e5 0x1dc2012c3e50049 0x1c1b185c70756 0x36e00985130c72) (w 0x144c06d854d122d 0x941ac834f0026 0x36e2ce81fc804b 0x309466280ed016d)) (q (w 0x2de00a88350016 0x9405b8357072d 0x33140768046804b 0x441f880b7984a) (w 0x940058015106a 0x51417480d881bb 0x1c18082fb00c2 0x17942dd875d01b3))))) (q (q (q (q (w 0x11c42288289072e 0x5a46128cc501da 0x2c364869501ba 0x4c00a88350022) (w 0x5405b883481bb 0x36427240b78016 0xbe43c686630b76 0x213c174881f032e)) (q (w 0xd8c2ae8061028a 0xe5c144830105f6 0x17942198451000e 0x331407680b707e2) (w 0x215c0028169184a 0x5441a80110016 0x37442580250026 0x2c2b888548017))) (q (q (w 0x2628d80088023 0x116442581ab0d3d 0x72c3ee8c85036e 0x32c30586d70dbe) (w 0x4e00588550816 0xd7c0e685411199 0x207c45289c1048e 0xd8c0db80370fa6)) (q (w 0x102c065860b1096 0x146a00ac00b10aa 0x17cc37d856d0526 0x6ac34f86770d1e) (w 0x20d400980e5002a 0x2154065840b0626 0x53c41e831f0016 0x202c0b5808f011a)))) (q (q (q (w 0xce419b807302da 0x176442b884f066a 0x2c51288548027 0x34407480ea804b) (w 0x2de1878834811f 0x215a068c587016a 0xb4a06cc8530bb2 0x239c0f280d1011e)) (q (w 0x16c4052408f85ba 0x12dc2bf85110b16 0xd0c1d340a58bb2 0x14e2b7843b00a6) (w 0x237a068c92f0c3d 0x1f5462a40dd9a02 0x226a06fc5050e32 0x105c33c40e98c76))) (q (q (w 0xed40df839681f3 0x215c07dc3ef062a 0x8409241078bb2 0x46e17b8c4c821b) (w 0x196c32f8831091d 0x4860d382b4823b 0x12c04241238996 0x2160d582e3016a)) (q (w 0x74a08ec4b50239 0x2adc2a4411b8236 0x13841cb413d806e 0x5161cd8ada827f) (w 0x536323848f02ed 0x31b2086c10d00ed 0x2c417d41538c02 0x5b6612883a82b3))))))) (q (q (q (q (q (q (w 0xdc0db87030fc1 0x16ec13384e482e3 0x13fc2fc88f082fb 0xef40294185806e) (w 0x6562a0867880a7 0xa3a0ccc4a316a9 0x18920cdc527069e 0x376201815701ba)) (q (w 0xbf20d3c05b00e5 0xcdc0ac41018202 0x40619c81008367 0xb420e1c33b059d) (w 0x22bc16141c5866a 0x182c20580cb0c42 0x1674017854083ab 0x1560a38054805f))) (q (q (w 0x17940a3c061000d 0x3f41f78587024a 0xc842c3810c83b7 0x6cc039410d87de) (w 0x7ce19a826083cb 0x5860b3816103c9 0x59e2d981bf0aa5 0x2ca0dfc6490389)) (q (w 0x6f41cb40b3884e 0x81e2138486840b 0x1cc105c3370a7d 0xe0c010811e841b) (w 0x18bc21381db020a 0x161c03b8485089a 0xaf465980fd07de 0x2aa082c8550622)))) (q (q (q (w 0x41441a885505ce 0x19341f7801a8157 0x17441a410581fa 0x43210dc10503b7) (w 0x209c41e410d81fa 0xc4403a8835043f 0x214c20b80388443 0xfbc2c3810d0442)) (q (w 0x3f4427881f0436 0x69c09240ab8156 0x1ca0d3c1010366 0x2c42a41b38202) (w 0x2bac1f0865a8437 0x191a112c82b0443 0x8ee42b822995d6 0x18241b942418156))) (q (q (w 0x86c0558877048f 0x906375884f0482 0x47c039820b112d 0x121401083d9084e) (w 0xc8403b8039089a 0x90420b83ef0b0e 0x86055822501fa 0xd8c2a189030a91)) (q (w 0x13b41fd81ab0d42 0x2bcc25583e90c02 0x1c1c49b829f0e5a 0x193c3ef87d50e3a) (w 0x65c47785f7022a 0x213c2af85050c32 0x202c10d885303b6 0xc7c3d340ab8042))))) (q (q (q (q (w 0x1504452867b00fa 0x94c20a87d3198a 0x105c405884b08ea 0x1acc1028602823f) (w 0x5ac03985b90417 0x105c01c83d502c6 0x109c106422587de 0x105c226848507b2)) (q (w 0x6841af8194841b 0x83422284870776 0x7920cac4170c32 0x9d40ca816302d6) (w 0x1c1c183876b108e 0x47c12985550fbe 0x65c1f782251096 0x202c427821b0232))) (q (q (w 0x2ae42b80ab0042 0x76a032c54100c9 0x214a055c2210156 0xe443ef411f848e) (w 0x1c1c45f8548832b 0xd8c30481b70fbe 0x212c23a8b1b0a82 0x202c08f856d0326)) (q (w 0x17cc13a8194841b 0xa4c205851b0c42 0x5ac03985b90c12 0x8341ea803902c6) (w 0x15b408f841707de 0x141430c80ab0326 0x84405884f0436 0x2ae11088568043)))) (q (q (q (w 0x215a010c81f0042 0x58e377811f8dd6 0x17da038c0710165 0x2ce427821b1762) (w 0x212c1b1873f02f9 0x8c20cac83d0436 0x17c435981d704ea 0x6541ea80710012)) (q (w 0x41c41385b3107a 0x10941cb80b310a6 0x840b180b50866 0xdcc0d14009909e) (w 0x146c24c830880e3 0x23400985f3108e 0x101c42583d50072 0x1e5449b87d50c42))) (q (q (w 0x1c6c0c9856d0962 0x141441e802f0cf6 0x16041a0807110a6 0x213c10d80b50c12) (w 0x58c05a8009104e 0x182403840098042 0x2d4004841710a6 0x213c01081630436)) (q (w 0x1c19a82f68013 0x211c1d4850705e2 0x2c3048373061a 0x4e429821b02c6) (w 0x1c642780210012 0x16cc21384430d65 0x10941cb85b30cf2 0xdc5f8802a8167)))))) (q (q (q (q (q (w 0x82a083c7df0d72 0xf5401c846b0282 0xbc083884b0356 0x202c005883d05e2) (w 0x19ea017c0b30436 0xacc2a084e5058e 0x192083c237022e 0x41c05e8007022e)) (q (w 0x392032c84b0436 0xeec0a781a107ea 0x19422c846b090a 0x182431087df0d72) (w 0x213c10d85050816 0x1112032c84b006e 0x41e21382710762 0x194083866701f1))) (q (q (w 0x2cc005884b06c6 0x102c3048621005e 0x202c038821b0a0a 0x8442781630012) (w 0x196359831c805f 0x15043698045070d 0x5bc04380650b66 0xe601c846b0282)) (q (w 0x2cc01781ab07aa 0x1c40108009062a 0xbc20b8012805f 0x47c42780210012) (w 0x1cc1ec80648013 0x4e33d833b067a 0x1f32004c009103d 0x8608c82a90c9e)))) (q (q (q (w 0x6ca017c6090435 0x2e403080590206 0x2f440c18341000e 0x211c39b821b01de) (w 0x36c33d4065860e 0x7ec1098029139a 0x1cdc3944071863e 0x49c1e489ba810f)) (q (w 0x1c413a85cb0bba 0x27e40ea81cd010e 0x104c423884f09fa 0x2e409240718436) (w 0x1cc02d816b000e 0x1cdc1f7825f0202 0x26ec1e4870c8167 0x172a05cc0e5139a))) (q (q (w 0xcc10989bb024e 0x73404380b90052 0x104c4fc81d50196 0xa643ef86b90436) (w 0x211c059883d015e 0x1f4c45287db0ec2 0x3960d581688173 0x2cc17780b91096)) (q (w 0x13f44938307108e 0x193410d800b0abe 0x2ce40588350232 0x73433f84c91199) (w 0x75406580b9863e 0x3e608c829913f2 0x199c07c80131079 0x1f4c45281cb06c6))))) (q (q (q (q (w 0x212c23a8503036e 0x2cc4298417044a 0x86c00481051016 0x4e41a8119109e) (w 0x212a059c1e90385 0x13ac1b6854108a6 0x3e620b821b09ce 0x4e41a83130025)) (q (w 0x241c465410380ba 0x41e00481fb020b 0x182c15180c30485 0x1c41e81c705ee) (w 0xc3442383a908da 0x1f4c3ea88a5126e 0x47e10d855f054e 0x13f408f86090c39))) (q (q (w 0xc7c00a41418436 0x1c04c82f70056 0xda442383a903a6 0x27e405c81d4802b) (w 0x229406580150542 0x1f7c35c87d30396 0x199c304840b0c42 0x561b483630436)) (q (w 0xf5434d80fb0071 0x20f400a884b0356 0x249420b80f900d6 0x41c405814110a6) (w 0x240098887109e 0x22a009c23b0206 0x2ec034401595d6 0xc4405cc8350073)))) (q (q (q (w 0x4c42b800901f3 0x2207dc6910013 0x4a004c0fb15d6 0x5434880090116) (w 0x792004c0130012 0x2ec2c440138202 0xd042c0401588da 0x64c49b801d0962)) (q (w 0x4440f401d8ada 0x20d418a869281f7 0x2400582870626 0x126c526863e8203) (w 0x3bc25884ab0872 0x83c49b87df0d72 0x104431287d5116a 0x251c0a28bd08207))) (q (q (w 0x165a083c20f0906 0x40442b41418ec2 0x5160b081a68203 0x19620b0c7390201) (w 0x214c376865b09b6 0x209c41e807502c7 0x213c0b0873b015a 0x2b6405821b0202)) (q (w 0x301c35084031101 0x24dc3c6877915e6 0x42c04f80a70222 0x187438b87d50fba) (w 0x20d40cb81190dda 0x27e323821b0a0a 0xc6c053c5bb0bd5 0x1f7c3ea8707126e))))))))) (q (q (q (q (q (q (q (q (w 0x1bb45c1823d0c3a 0x86c28286470cbe 0x27c2aa81970232 0x7cc1cb409f906a) (w 0x20f4270823d0217 0x213c0048835013e 0x2b440581010e36 0x44637687c2813f)) (q (w 0x213c10d883d00ea 0x2dc05a88270202 0x27e40580ad013e 0x20f202ac05505f9) (w 0x223429d80c1038a 0x20d417980a3047a 0x18943ef86b90c32 0x2b6208850501ae))) (q (q (w 0x227456d81890959 0x10cc5c187790a8a 0x1a720b0cb190a0a 0x60c35082b50132) (w 0x1554579894b0952 0x1b9458c81610cbe 0x24dc3ef86b910fe 0x1e3444081990faa)) (q (w 0x104428286250fba 0x40439c80ad02ae 0x86c04f8009109e 0x5863768646815b) (w 0x782056c101015a 0x18943e085d500ea 0x9fc2f1895f0ac6 0x104405681110a0a)))) (q (q (q (w 0x24427809f0436 0x51203ac81f0202 0x16204fc7790866 0x161c003801306a2) (w 0x4a416040598e6e 0xa64057815d0256 0x2b403e883c815b 0x27c2e9807f0b3a)) (q (w 0x1644258449078a 0x1f4c452858709fa 0xc1c42387db0ec2 0x157c405802f124e) (w 0x123437788350436 0x16642b800b0b92 0x59a03fc5870289 0x1fc22883970512))) (q (q (w 0x20d44058cc510a6 0x215c41a831300b2 0x1fe443810480b3 0x1660fd880b00b2) (w 0x20f4177829900e1 0x96c2e9859d00fa 0x13f40058075078a 0x1f4c45280d70abe)) (q (w 0x1f6c3b087df0d72 0xc4c17a884f11de 0x1c6004821b106a 0x55404fc4b30bb9) (w 0x2b6c08383c102b6 0x2f440778947002e 0x157c10784fd0822 0x167409381fc815b))))) (q (q (q (q (w 0x734043867b0af6 0x7ec09d81d5063e 0x40641e85230436 0x2b6c31e859f0079) (w 0xfec08084990952 0x20f41778299015e 0xc4c06b84fd0016 0x1f7c38e87d3114a)) (q (w 0x10e4425855f041e 0x1e343ed8761015a 0x1f5449b88b50fba 0x7ec10d883511de) (w 0x13340c88244807b 0x21c2ce80130b26 0xf40f9807d04be 0x331445380711096))) (q (q (w 0x46418988ef0fa6 0x215c03a8059106a 0x123410d884f09fa 0xf6004800b0b92) (w 0xf4312811f0029 0x86c20880d709fa 0x213c004807500b2 0x16d4027403d90ae)) (q (w 0x704101805b00c2 0x4c0368006809f 0x22d449b80650aaa 0x104408c861f0faa) (w 0x86c41a83130e6e 0x8540e681d480c3 0x19628e82990436 0x1f7c38e8661183d)))) (q (q (q (w 0x46430f87d5126e 0xec4027406d8822 0xc4c036818300ca 0x20f414c83fb06d2) (w 0x46430f87df0e3a 0xbbc06b821b0822 0x18432884350016 0x17a027c83501ae)) (q (w 0x4c1cb81bd07a6 0x10cc328804f03e6 0x187c3ea893700c2 0x20d418984110232) (w 0x124009404f8436 0xbbc1cc810a8093 0x3bc00b857515b6 0x24dc005820f17a2))) (q (q (w 0x212c02488530a6a 0x187c3ea88b5128e 0x5e10d88350232 0x2c17787290439) (w 0x16c22883d080bf 0x7cc00983970da6 0x249400b855500be 0x12442985350e6e)) (q (w 0xfec03640179096 0x20f417782990aea 0x187c3ef871d0016 0x86c41a84110232) (w 0x6f41e8405f81ae 0x4c1cb86d300b6 0x194402f401383e6 0x5c21984350026)))))) (q (q (q (q (q (w 0x13c42585350092 0x35c49288530822 0x5e10d88350626 0x4c17780870439) (w 0xe5a009c0490016 0x16f4425801308a2 0x5c27384eb06da 0x215c41a8313198a)) (q (w 0x214c10d805901ae 0xdc40634013924a 0x41a00bc03f078e 0x155400b8103001a) (w 0x22409780e70c16 0x11b40038099107a 0x251c42383a9056a 0x55c1868bc10c8a))) (q (q (w 0x22d43c68015087a 0x1f7445386b9126e 0x18943e987df0faa 0x249410d841101ae) (w 0x1ff4257400d910e 0x3427384eb0a82 0xf44298013110e 0x213c10d885700b2)) (q (w 0x29a006c0750012 0x6941ef4013847e 0x5e39c800c802b 0x8f4009c013027d) (w 0xf64058957106a 0x167c1c9864b0f99 0x8441d985ad0686 0x1f743a887d50fa6)))) (q (q (q (w 0xa6424c8403144a 0x24424f8396807f 0x60c1a0838707ba 0x126410d81150952) (w 0x239c686847c8093 0x8b42f28bd704ca 0x197c2198b830de6 0x1242aa85570ac2)) (q (w 0xfc425841d0096 0x172432682f509c2 0x1e343ea8937005e 0x20d415b80450fba) (w 0x229c24c888312ae 0x13f42018a250fa6 0x255c41a823d0436 0x12619a8054807f))) (q (q (w 0x9ac10c81730e51 0xd0c29881cd0052 0xecc1af8c9d1776 0x2c1b483c50422) (w 0x229c0fd802f0b92 0x28943ee87510fa6 0x213c24c821b0806 0x1a017c83d05ba)) (q (w 0x2cc03980eb0086 0x212c20e804b181e 0x124423829b005e 0xfc41e808f05ba) (w 0x20d400b803d008a 0x24427880b12ae 0xbe2e4800d00ea 0x31cc41a809903a5))))) (q (q (q (q (w 0x28943ef86b9039e 0x11ca01ec21b0822 0x8f444683350182 0xf441e846d106a) (w 0x28943ef86b9002e 0x35c0058075109e 0x86c004802f0822 0x30c2aa81c6807b)) (q (w 0x2645c180e10cbe 0xea415a800700f6 0xfe41a88870436 0x28400186a1129d) (w 0x75463986e503b2 0xfc42382a10592 0x3403a81fb039e 0x24dc3ef86b909fa))) (q (q (w 0x1e340ab88810faa 0x104401e86230fba 0x213c10d8009005e 0x12411e4003802e) (w 0xc41e846d106a 0x242e4803d002e 0xe006816100ea 0xc03a80f910ad)) (q (w 0x3400f8002801b 0x22a006c0750172 0x5e00680030222 0x2c62017c30f03fd) (w 0x1b94639818b0142 0xb5c440887f107a 0x1f7435c89370f1a 0x20d451287df0faa)))) (q (q (q (w 0x202c2088157061e 0x13f42b18369005e 0x2442780170436 0xf6006800300ea) (w 0x24dc3b081eb0bb9 0x140c07a87d50fb6 0xf1410d884f0ac6 0x190c003403f9096)) (q (w 0x1a404c80bd1392 0x1a0418f8a7d068a 0x174c12d84590b3a 0x1e343b084810472) (w 0x1f4c3ee87db114a 0x19942d084370876 0x140c0fd82d7107a 0x202c0ab83c50ac6))) (q (q (w 0x1034017830f106a 0x943ea89370436 0x212c2068017007e 0xc006821b007a) (w 0xe004884f00ea 0x5540ad8479013d 0x44c04b80fe8013 0x1d9c36286e300ae)) (q (w 0x2c84083856b079e 0x1ae43708a951392 0x66449b87df0dd2 0x10f43ea88b5061a) (w 0x1e3432281571186 0x104428286250fba 0x5e0008002801b 0x4e2012c01f10ad))))))) (q (q (q (q (q (q (w 0x181414c8187102a 0x961888024805f 0x12d44a0403d906a 0xe401e403f90ae) (w 0x13e30c82870087 0xfe01f864d06ca 0x87a02ac0f3100d 0xd9440580b5002e)) (q (w 0x41b24057807a 0x16601e80630006 0x152437081d117cd 0x250c2b7875915b6) (w 0x16e2828b2312d2 0x1b9421d8adb19b5 0x14140cc836901ba 0x1f5449b87df0d72))) (q (q (w 0xd9c3ee878d183a 0xc0ab8605109e 0x2a5c337405f8822 0x4f413b8b1d063e) (w 0x17c425817100a6 0x307400b883d00b6 0x24dc3c681331646 0x1f6c3fa86b90e0e)) (q (w 0x1f4c3ef87d50fba 0x207c28283670332 0xc302884f00ce 0x15c0ab83650822) (w 0x36401fc059007e 0x15e4ab803c80a7 0x15b402b80670229 0x14c3648855109e)))) (q (q (q (w 0x20b40a5837c80b3 0x1dc24486d308de 0xf5421180fd07de 0x207a02dc0b50a36) (w 0xc5402d405f8a0a 0x14c01f8059007a 0x1f5435d40598006 0x207c02c884b003a)) (q (w 0x2154405805700be 0x213c029803f007a 0x484149401d8d92 0x15b41f780bb098e) (w 0xf4029801d01ae 0x1b24427803f0356 0x1aba02bc053062a 0x131c1f886d316fe))) (q (q (w 0x6ac01e83ef0176 0xc5402b851b007e 0x4cc5a7405780a6 0x10ac40f83f91942) (w 0x10fc4438345093a 0x108425884ab07d2 0x1c1c49b82b50306 0x1f7c3ea81cb0fea)) (q (w 0xfc05d86bb0fa6 0x140c074803d0c76 0x14c2b680030c0a 0x11d44258315109e) (w 0x1b24029885500ae 0xf3200ec853003a 0xfe254819d0502 0x2a8a00bc0170435))))) (q (q (q (q (w 0x25dc11c83f70786 0x72c3fa87610b4e 0x243c3e987db09ea 0x14e2308403144a) (w 0x7400181310435 0x158c0294057909e 0x64c2e4897b0c0a 0x86c00e800304a2)) (q (w 0xfc2e94053909e 0x168c24c84150baa 0x1d843ea89370ac6 0x17244bd861b0fb6) (w 0x86c302884f003a 0x169c632403f8006 0xf4031881e80b3 0x21400bc053002e))) (q (q (w 0xadc01e881f1096 0x2d442e184dc80a7 0x2f400381e703c6 0x211c29181230046) (w 0x229420586c1007e 0x14c405861d0fa6 0x86c2e4897b0c0a 0x207c4258017003a)) (q (w 0x18c01e800310ae 0x213a011c03d103e 0x7410d860506e6 0x5e01180170006) (w 0x25ec427856306d5 0x74001821b0b92 0x1f5449b87d3114e 0x1b02011c7db0ec2)))) (q (q (q (w 0x77c136403f914a 0x1b2c35686a50dee 0x25ec02c884e80a7 0x74001821b0b92) (w 0xcc016805280b3 0x54400381730056 0x1a404c80bd0176 0x1ae43e988a5107a)) (q (w 0x1d8402c80230fbe 0x202c209861b0fb6 0x5c40f803d12ae 0x181400e85c912f6) (w 0x207c16b80030436 0x5043ed4023807a 0x2484015c731078a 0x181442780170046))) (q (q (w 0x5e00e80030436 0x2e2011c3111069 0x5c40f8311062a 0xdcc201821a805b) (w 0xb442780030c0a 0x2c52029c21b003a 0x2b6c3ba800f0dea 0x9fc02b802b0702)) (q (w 0x2bcc3ef870704a2 0xfa43968b230ac6 0x17244bd87d5126e 0x16400b80df0326) (w 0x14c62a87db0ec2 0x1814427802d003a 0xb41b980030436 0x213c00e821b0c0a)))))) (q (q (q (q (q (w 0x2c4139400f8006 0xc4c05485b70662 0x1eea00bc00f01ee 0x2f343ac401d86c6) (w 0x1fa42b5860f08ce 0x31b41af85a9073a 0x20d442583130b5a 0x72c49b875108da)) (q (w 0x186c3e987d50fba 0x213c007849909d6 0x202c23a86050c76 0x364429801d0006) (w 0x211a00ec00510aa 0x1f4c015c83d007e 0x20f2016c475136a 0x11d4425803f99b2))) (q (q (w 0x734623800680a7 0x20f4281829903aa 0x4d4427884b106a 0x202c66180890a3a) (w 0x15e42a82ef001e 0x3c001871f0055 0x26d402987d280b3 0x14e001880b08ea)) (q (w 0x14c02b871f0059 0x21540078853003a 0xc40580d9000a 0x119c18b8148803b) (w 0x19ac268866902ea 0x156c2b585ef0b3a 0x24dc4a184a90aaa 0x1f541a088a70fea)))) (q (q (q (w 0x11430d83850fa6 0x18ec427849909d6 0x1a029c0030c0a 0x22461283ef0032) (w 0x6c40f6883501ee 0x4d42ec840b00a6 0x6ac1ea880b001e 0x215400e82b70a6a)) (q (w 0x6642980d9000a 0x20d40148aff03a5 0x3c02280e5071a 0x1f7c35c80cb0356) (w 0xc41e840b136a 0x1e404c84c6808b 0x3094195832907de 0x1ae406581ab0126))) (q (q (w 0x26d43e988a50fbe 0x14e001883d0816 0x14c02bc5511069 0x1b0442380450112) (w 0x102c4da87d3114a 0x640078003107a 0x202c00e83d50a6a 0x1442a88530bb2)) (q (w 0x76189810c8033 0x6406c807f106a 0x1f4c5af8216808b 0x13ac2c1861d0306) (w 0x3c400340538932 0xd741a0835100a6 0x14d402582c5071e 0x181400c8321008a))))) (q (q (q (q (w 0xc427813510aa 0x164298005001e 0x207a00cc00f0d1d 0x4dc5744005800a) (w 0x3c24c85a30ae6 0x229c27e855f0c76 0x1f6c3b087d30fea 0x213c0018605124e)) (q (w 0x12e0a38124808b 0x7c4198814305fd 0x1934662800f0162 0xcac06d85e080a7) (w 0x14c41e8093063e 0x2a412a824d0162 0x11404480c90096 0x20d4189880b198a))) (q (q (w 0x1f6c21988a50ec2 0x3c4938a5b0fa6 0xc302855f0c9a 0x14e002884f09fa) (w 0x11b4405804500b1 0x3c42789270fa6 0x14c0018605000a 0x3c0bb40458436)) (q (w 0x116022805390ae 0x255c41a801d00a5 0x1934072801d808a 0x22402b404580a6) (w 0x1d54472827d0b46 0x13f430281ab001e 0x193434b884f0abe 0x15e30c80030b92)))) (q (q (q (w 0x15c02cc26903b5 0x140078053008a 0x1640f821b003a 0x31b412b87ad0e21) (w 0x3c3b585490d3a 0x18043ef87070d72 0x14143ea8937032e 0x1f7c38e82ad109e)) (q (w 0x151a00ec84f032e 0x10ac27686690b3a 0xfa44a5843f0c02 0x157c18989a715ce) (w 0x18140fd85c90bee 0x1f4c3fa863b032e 0xc3aa87d5126e 0x116002884f0a0a))) (q (q (w 0x141a02bc00f00b9 0x6402c405b85e2 0x14c189800f0dde 0x17402288348033) (w 0x11600c8053001e 0x74462984670099 0x16b424b80cd0b52 0x213c28280030932)) (q (w 0x6402b404d806e 0x20d4326816880af 0x12a02cc05300ae 0x214c1f7887d002e) (w 0x64007861905e6 0x1d4438e829f009a 0x2643e981cb0fba 0x1dac13a8045003a)))))))) (q (q (w 0x6ac4258549039a 0x1f7c383880b00b2 0x181402981fb1916 0x15c41a81970006) (w 0xba00bc84f000a 0x5c41e80cb0692 0x6ac42580370ed6 0x65c14f805907fe)) (w 0x1ae43838057106a 0x1f4c3ef88a50e3a 0x1414302880b1916 0x160018005109e))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69827109330999),(1,1867902),(2,125354527105120),(4,61146779985817826928372359805983268889),(5,249),(6,20771641883030450121980265123543195668),(7,1867821),(8,138544975093801),(9,1139513518518485036),(10,7416415369282049589292),(12,15301607453),(13,1135028063115092021),(15,16978976813),(16,15385147561309498679333),(17,12080619565),(18,434221),(19,141304224686133),(21,1860088912900251673),(22,7379535399078593503257),(24,99515802558509),(26,2072604),(28,12148088860),(29,4686017992406457573417),(30,1474605),(31,15237830316647026073625),(32,63476316187892401968728827312853950484),(33,11341766684),(35,102814336778268),(36,8855279429124673560673),(37,8117297063542699425820),(39,1134973633060773916),(40,38387896323316145659297880),(41,15301836896),(42,6715299459800746434584),(45,1116992775294091416),(46,12147064860),(52,12148088980),(53,100617462030488),(54,170161290224663237835772757653945254617092),(64,544969643463712793),(65,139104394584108),(68,842266049990410284),(69,16911802397),(70,12819243169),(74,74962256316237807839781032),(78,12349513756),(82,9445872508951535878246),(84,95668316930076),(85,69277554835484),(91,12079964189),(93,12147925020),(95,1693419987257597977),(100,10872856604),(102,99135754595077822269825032),(103,9445813958307618996327),(104,36574359911843675285094432),(105,99139185693995624883757064),(106,9445818459157528125484),(110,38387859353258007743143961),(113,101167217483821),(116,314474553374993096960436306008),(118,16911867949),(125,138549740183605),(126,88520954478620),(129,20771641873127836649874594309058330649),(132,828761848513101852),(135,125907571597356),(136,16979574896),(138,544994935452770340),(139,66527366463561),(140,974901),(141,855786745685680172),(142,9335169463830119284764),(150,7748752016770491319457928920629279),(154,132503030800428),(166,1139547061273747500),(169,107598235323373026231607301),(172,104466155429932),(175,62644676799476307715235160705523646537),(176,139096677548076),(177,139096677548060),(178,125907571646627),(180,138552961400885),(182,138550545711133),(187,16979329068),(188,15237474508084322050083),(189,572025880273862753),(190,71335294218790557849731174),(191,1134999473195065372),(194,36574175444392491486617625),(199,626464457199337177318804496409),(204,299612924825183629035866103813),(205,1085493417768034348),(210,11342749740),(213,14564270176),(214,125905155678252),(218,16980476000),(221,125906363687014),(223,1022594996521017138113663402057),(228,139100704636972),(229,3383639),(233,99517144924204),(246,100616656707686),(247,100616522457190),(250,14093884494345342296155),(251,108203214796074094030086185),(252,3732416491514145200980609972379701),(256,49872654680116184255635481),(258,132507057864748),(259,77379369959565393478533216),(260,130307497500716),(269,120),(272,139096677416988),(273,15495773987504701005869),(275,1053944579064422445),(276,139096677417004),(277,132506923606118),(278,129205167022124),(281,125907571744870),(282,130307900350508),(283,12148056108),(293,9298240007368015970349),(295,1031434826929086567),(303,102816619552812),(305,328071751031882412328530964046446490591329),(323,1135043456814293020),(325,131944684036137),(328,125907840032812),(330,132503030800542),(331,100617462030500),(343,819754649259278380),(349,92919873527910),(351,544992185666838550),(356,15827770334387825467417),(358,16980484140),(363,12282405033),(374,16980353120),(400,14563876960),(401,15369576617),(403,1022576860013924956295171547177),(406,15906676780),(410,105015911309438),(421,1062975419630788652),(422,16175112393),(432,1071982617543622758),(439,72845197051654290191622188),(462,465560778689257807523524633425844206354460),(465,139103590490214),(466,11437445226701668032534),(472,16175177772),(473,12101573075742717714500),(476,132506722279629),(479,314470926044028333224708390928),(493,941364485729419361),(499,16980025388),(503,14831845404),(505,1139536612960788524),(509,11363649242107861999621),(523,141303418437728),(524,139103926198368),(534,13872496543863264780361),(535,14093884491596093153335),(557,1085496718181867684),(562,77380144857966262361595948),(566,100617462030380),(569,74960411403112716518473830),(570,109959283679257),(581,130307496837232),(582,1157563659344281697),(583,1157561459783229537),(584,1157563659343356001),(585,1085493417432391724),(595,1139536611148349484),(602,16980353052),(609,1085493417767936044),(620,1139532205316579349),(622,130857454321766),(634,38387896323314496458965080),(648,132506789388390),(650,129757741654118),(651,128108473950310),(652,1058471819668267052),(654,132506788896870),(663,9150666052577034305639),(665,1076488965479981159),(668,1080995313886421095),(672,132507191197798),(677,14093884498194169970782),(679,132507057823788),(680,12148031532),(686,129207985283116),(697,38388007003783337366839358),(699,1058473471150161964),(702,9335110973116701286444),(710,1058437182904361004),(711,16980344876),(712,1139541563380900010),(725,77380144857966260213563436),(726,544996034964373577),(733,131407411134566),(735,131403384602726),(737,1080995317913337983),(738,125907571605606),(739,1062975417483550822),(748,16980516960),(756,1085493416425758764),(765,1080973869852729385),(766,129757741097004),(779,572023680042541129),(785,1693419987928932440),(802,106390084249003342497554457),(803,17181941804),(814,990910678767673506),(816,3969702806628675582431193625289062292580900868),(821,14093884498194169970750),(822,17181941989),(824,127558718095404),(826,38388007003780587983773788),(828,140753462083710),(833,402914429279697448053262926548351267880985),(834,141304224686206),(844,1860043277261799497),(848,2804229396312455528452),(849,1085493415284359212),(853,15705284704),(855,1085496718383169638),(860,3547417),(865,84630304939647306456891417),(871,855784545454309478),(872,111225344837137533896089645),(878,9150404815209196880020),(882,10330573015638689914899),(885,16979574880),(887,12080619549),(899,3547433),(909,12147957804),(910,3547445),(911,842272647462830124),(913,1031432078150107238),(923,102815276302364),(924,16978903068),(935,113945095817803035383988232),(936,3514697),(937,108203214796076295335501894),(938,206716709838952),(944,3481969),(954,216061149134924),(956,4464621025928092917792),(958,7010605021756537356391),(966,3514721),(967,7379458829088432398438),(993,17181941872),(1003,3088753),(1012,4686036011203349413976),(1018,3383679),(1040,7379454300749256532008),(1042,12282405017),(1048,139104396091436),(1064,1062975417483559014),(1074,12986944728738331598869),(1076,10330901809197545078792),(1087,12986944727089064181789),(1088,106389641527145573267013661),(1091,12148088997),(1102,3911115109376611991556),(1106,3383607),(1107,3383655),(1114,3416445),(1120,1139539913710575785),(1127,15369412773),(1132,1139543212245155942),(1138,3449209),(1141,15369281580),(1144,1693419985244069913),(1146,127558718529717),(1150,3911115109377417396240),(1152,15369412756),(1160,99136086636474997667995656),(1179,3416421),(1186,1387138925356941332),(1187,1711436585059000412),(1200,1139543212245295273),(1212,38387896323316145659248702),(1213,131956697145449),(1242,206716709838936),(1243,127558718136453),(1248,1860035029313708057),(1296,130857454583910),(1306,1693419988264558633),(1330,13872496543861586862121),(1333,10920940910530273771537),(1344,206716307120231),(1346,13577871053491303743536),(1349,34156213151728635316871185),(1355,38387305919409498479771664),(1372,15705350341),(1378,16980484325),(1380,33853834064321745101848592),(1413,15369437365),(1420,3726688208735562776580),(1448,1058448727910678691),(1450,84628054184646193965113349),(1473,16980459741),(1485,84628386370166254490329113),(1493,7748194939520871458821082179813392),(1495,106389641527148872540430368),(1500,37783396461468940426248280),(1504,106390084249006641569308697),(1505,111225861386506744732852297),(1506,38387564236874176417480720),(1507,4685981958111075434569),(1508,132506722279588),(1547,12986944725439259844629),(1550,106390158035981287140098077),(1554,16911867933),(1567,125907571744937),(1574,12148031637),(1583,104466155241623),(1585,16980475997),(1605,1693419988264460329),(1607,16175177957),(1610,1693423287000637465),(1634,16912957493),(1659,12483272749),(1660,16980517084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x3f438d801b1069 0x14c326800f000a 0x1610d801907de 0x305c22e8a6b1591) (w 0x5e002800310ca 0xc42784fd0ce9 0x2c6435084a88033 0x4002401b909e)) (q (w 0x54c1fd401d8006 0x19440108114805f 0x1464a84990faa 0x2062010c84f0006) (w 0x7441e4045855e 0x20d405d81d2803b 0x136002800f02fe 0x11942ce84610a95))) (q (q (w 0x1814002800f1096 0xa029c5550006 0x1674002885702f6 0x186400184910b56) (w 0x15e007800502fe 0x1f4c3fa861700a5 0x186424886050c3a 0x13ac002817f0006)) (q (w 0x215c2af885300ae 0x15a029c84f0aaa 0x139c4bd86af040a 0x14007817f03da) (w 0x6c06280e080af 0x40c0c6819f0556 0x10443f48439086a 0x1f5449b87df0d72)))) (q (q (q (w 0x213c0018005192a 0x2f1428e88528037 0xc7c046866b042e 0x304014803308e6) (w 0x60c02080e101ce 0x6c017806d0cc2 0x324025814f00ae 0x1c7435c89370112)) (q (w 0x10cc21a84390fea 0x1f4c3ef87d5198a 0x202c2088c950fd2 0x18144278619001e) (w 0x14c00188570c76 0x5fc0f6804d054e 0x13d200dc01d000a 0x100c230878f0576))) (q (q (w 0x3c0f6801b002a 0xc42b863b003a 0x1fa200ac00502fe 0xc40584110042) (w 0xdbc429401b800a 0x118430b80511096 0x60c00d82dd0806 0x3c0bf8015022a)) (q (w 0x18ec00e8005109e 0x134029800310ae 0x3c0018619023a 0x5a00ac21b000a) (w 0x26c44e81890d06 0x2d540688c1d025a 0x3c0ab8411001a 0x141421e80190c76))))) (q (q (q (q (w 0x1c1c35c87d30fea 0x322c3ee878d0fbe 0x1400180150c0a 0x3a44a3839f109e) (w 0x181400a843d0c8a 0x1e343ea88b50822 0xc0028c950fba 0x207a006c84f0a0a)) (q (w 0x202c007800d08da 0x5463180dc801b 0x213c236881f0a0a 0x3c4188003000a) (w 0x214c00688571016 0x662478646802f 0x3442b80170b92 0x140078003106a))) (q (q (w 0x62006c01d0c32 0x3c0018c250106 0xe30c8015000a 0xc41a4005801a) (w 0x86c002801d104a 0x2ec002c9010007 0xb438f8044801b 0xc46785c501ae)) (q (w 0x7ec1788b0a801f 0x3e00180d7001e 0x560188069103d 0x540fd82f101c5) (w 0x3e41a80d7001e 0xd542a085bb0495 0x6e442884bf1442 0x42200ac0030a2e)))) (q (q (q (w 0x8cc1b1801505e2 0x56001805d01ae 0x2ec00a81fb0db9 0x1de4425401581ae) (w 0x19c200bc157087a 0x6e00188cf0a2e 0xc5400d80d7055d 0x215441a800f002a)) (q (w 0x23ac001400f90ae 0xee413184dc802b 0x14442a785410d46 0xc4002401b8006) (w 0x14444678bc8803b 0x2d400240218006 0x3c41a880b0053 0xb61a78002801f))) (q (q (w 0xa017c5290005 0x12ec00140318982 0x10625c80028067 0xa022c3550005) (w 0x6bc001404d8412 0x14e0d4800280a3 0xa02bc4bf0005 0x8d400140598af2)) (q (w 0x1864db800280bf 0xa031cac50005 0xa44001406592c2 0x1a61d1800280cf) (w 0xa036cab90005 0x30fc001407187e6 0x1d6261800280e7 0xa03bc4930005)))))) (q (q (q (q (q (w 0x35400140798aee 0x1f6467800280f7 0xa03fcc8f0005 0x144400140838e46) (w 0x21e2e28002810b 0xa044c5c70005 0x145c001408d90a2 0x24646c8002811f)) (q (w 0xa049c24f0005 0x23d400140978bd2 0x26e11580028133 0xa04fc34d0005) (w 0x14540014095812a 0x29e0b280028143 0xa056c66d0005 0x6b400140af8a32))) (q (q (w 0x2ce19680028163 0xa05ac5fd0005 0x230400140b9894e 0x3062be8002817b) (w 0xa061c10f0005 0x6ec00140c58646 0x3463518002818f 0xa06ac45b0005)) (q (w 0xd8400140d782be 0x36e2c8800281b3 0xa06fc48b0005 0x157400140e18696) (w 0x3961dc800281c7 0xa073c19b0005 0x31340024003814a 0x2962c68396800b)))) (q (q (q (w 0x7bc02880e980ce 0x8bc2e180d881d7 0x6040758cf716a2 0x84002805103de) (w 0xe5c026803081d7 0x317c36740ef80da 0x3642df8227066a 0x3c60f780510302)) (q (w 0x3a407885bb01b1 0x3ac002805103de 0x3c41a8857104a 0x1b402b40058016) (w 0x17ec410400f80f2 0x23406b805680a3 0x35e029800680f3 0x214a06cc08f001d))) (q (q (w 0x69406c40e980a2 0x1534022824a81d7 0x15e047808d00ae 0x2a2046c0010435) (w 0x204025831f02b2 0xc4c02383ef0e6e 0x11d44da87d30056 0x5410d883d010e)) (q (w 0x234076880b10ae 0x5a2015c005107a 0x36407d40478642 0x20600280ed000a) (w 0x202c0d280a3050d 0x1f7c38e8311128a 0x100c040861f0306 0x20f4002811910aa))))) (q (q (q (q (w 0x12c06588688103 0xdc66287370192 0xfbc23a884b103e 0x18743ef86b91016) (w 0x21c08c80d900a2 0x14068808110a6 0x141888005184a 0x12e00a883d10aa)) (q (w 0x12a017c02f10a5 0x12e32680050622 0x299428780370e9d 0x20dc0c2883880a3) (w 0x163a040c819100a 0x236166803107ca 0x28e4a284d90b1d 0x206c41f8b9b0e71))) (q (q (w 0x1f7c38e86b90146 0x28405c8835192a 0x8dc0c1880b059a 0x215416681b5011a) (w 0xcc02c806c811b 0xac036c083011e 0x23c03080068107 0x7c419405380a6)) (q (w 0x14e02980828147 0xf14041ca850061 0x20e440c834104fe 0x3460748081106e) (w 0x61413f83410105 0x23c43eb8083878a 0x440d883f1082 0xac04880e9011a)))) (q (q (q (w 0x14e02a8053010e 0x234000c0010145 0x14e029807d0056 0xbb402ac0630cbd) (w 0x21540158053010f 0x35c04780788057 0x215a029c08f00c2 0x1c400340798096)) (q (w 0xf9c05a80810682 0xb3405080b90036 0x207c0c7858e8037 0x2840b0801b1096) (w 0x28200dc2cd0172 0x1a14001408181be 0x12e025808110a6 0x14c40c820101a1))) (q (q (w 0x142431287db0ec2 0x6c2018837078a 0x14e034804b0b92 0x212a036c88700d9) (w 0x1f6c3b0881f0106 0x189403e85c901d2 0x1a4029806d01d2 0x12c2e4801b0806)) (q (w 0x1bac405801b003e 0x6e42a802b00f2 0x214072809b072d 0x7bc05880a48057) (w 0x54018404b80ce 0x163c16683e5002b 0x25403e809080a7 0x6c41a8067818e))))))) (q (q (q (q (q (q (w 0x18c033406d80c6 0x2d4025800680cf 0xe5a00dc01b0166 0x3b400d404b809a) (w 0x136036801b800a 0x134029c01f00a5 0x224003401b8036 0x6e005801a809b)) (q (w 0x11c00280eb01f5 0xd8a036c0050036 0x15a03cca21018a 0x23c030807901ae) (w 0x1b4002802b01f6 0x16002801b008e 0x6e071804b0169 0x20d400c80270005))) (q (q (w 0x141f382cd0142 0x14009800502ee 0xc1f381c88007 0x1840264003800a) (w 0x4e0028063011e 0x1200cc0690009 0x601080030002 0x14000848f0159)) (q (w 0x12000c005010e 0x1640be400380aa 0x4c001844f072e 0x4002801906c6) (w 0x20d402980048003 0xc03380048007 0x600588550002 0xfc2001c01b000d)))) (q (q (q (w 0x6ac1f780c30192 0x10bc0004005805a 0x663be80008027 0x1a00dc0cb0749) (w 0xc9c2ed400781c2 0x18943e987db0ec2 0x427885a30822 0xb3403880068043)) (q (w 0x6940194007805a 0xce189816c8057 0x2eba023c6990001 0x2eac47e8a970256) (w 0x1b442b485590502 0x7d41e28bc30bb6 0x12e000860d0b46 0xae1d8802f0055))) (q (q (w 0x13c45d7800908f5 0x1dd2004c001078a 0xafa026c6f50aca 0x7dc1df40538196) (w 0x24440238a8b0ea6 0xdc2d188a706be 0x6c41a40478002 0x6e000883d103e)) (q (w 0x172441a80270f85 0xf6c0378532804f 0x1d402280d50bda 0x1ec03b81a5026a) (w 0x42e4802f0762 0x8c2e4802a808b 0xc441d8801480ab 0x207c01b80cd0682))))) (q (q (q (q (w 0x186c3ee8751106a 0x11d4306884b09ee 0x154000821b013e 0x9c42b40559016) (w 0xe202ac055004f 0x12440228057862a 0x11610d86190c9a 0x1ae442586c30569)) (q (w 0x55c3ef823701ce 0x207c0bf861f062a 0x104402a860d008a 0x4326880b0436) (w 0x16625a8cf8808b 0x86c27c843301b9 0x207c02c8cf90002 0x202c02a885700ca))) (q (q (w 0x25c02a4045808a 0x176442b805500ae 0x34c0184057808a 0xec4000803709ee) (w 0x1f743a88055046e 0x212c27b860d0c36 0x86c405809f08ea 0x740008057103e)) (q (w 0x1142ec805510ae 0x214c2d1817a803b 0x1ce442b821b003a 0xfc00040378002) (w 0x97402681dc807f 0x13541ce84a11772 0x2f1c1af85ad0ea6 0x18ec4bc803f056e)))) (q (q (q (w 0x229c3ee87510396 0x86c27886230fa6 0x212c000860d0b46 0x7ec01b800508ea) (w 0x215c10d801d10a6 0x86a01bc80b0e72 0x7e401f404582fe 0x13c43aa87d3106a)) (q (w 0x11d442580010436 0xdc1798045000a 0x86c30c880b10a6 0xf402e8739003a) (w 0x20d41898005801a 0x340a68856801b 0x3610d801d0c32 0x214c2d1817b0435))) (q (q (w 0x46c42340378002 0x69414b883d0026 0x1fd43068573063e 0x86c27887550fa6) (w 0x214c00083e710ae 0x36a006c01d001a 0x97c20c8539045a 0x211c323858f091e)) (q (w 0x20d41898857060a 0x86c01d883d0c32 0x212a009c00110a6 0x13c43068475008e) (w 0x197201dc0010436 0x6ac06180af0d56 0x1f743a8803b005a 0x215c51a80370fa6)))))) (q (q (q (q (q (w 0x86c429860d07ce 0x3440f80010026 0x36002801d1016 0x11d4425804b010d) (w 0x13c440580b700e6 0x1f4c3fa87db0ec2 0x215c10d87dd0f1a 0x3400e8853062a)) (q (w 0x11d43128001000a 0x1400680b700e6 0x7442984f11016 0x21a009c0010436) (w 0xc5414588570042 0x86c4298013103e 0x34002801d1016 0x360158852800b))) (q (q (w 0xd7c02883410029 0x202c04f84751096 0xec400588550c0e 0x214c0068001103e) (w 0x4e0df8846801b 0x21540028163009d 0x215c18a800d0016 0x76002800d0222)) (q (w 0x4005805310a9 0xa5405482068043 0xdd41dd85f5051a 0x13dc20b80410682) (w 0x212c1af800b10aa 0x1fc00083ef013e 0x214c04f8475005e 0x1400588551016)))) (q (q (q (w 0xbcc18180128057 0x40058005106a 0xc42ef86788027 0x26408b807d08b2) (w 0xd0400980bb07e2 0xfbc015881f00a2 0x1d441af87d30c0e 0x8441e80bf0fba)) (q (w 0x105c04f84751096 0x21540068853003a 0x4002880b0016 0x140888857062a) (w 0x14067400d801a 0xd041d940138002 0x17c0008031003b 0x11ec32880088043))) (q (q (w 0x1d44010801308b2 0x1f6c3b087dd0f1a 0x202c20884f10c4a 0x172424681a503f6) (w 0x2c42a873910ae 0x34062884b078a 0xa1a004c0430002 0x260058009006a)) (q (w 0x2e0c3bc80bd1095 0xc4c42b858f0866 0x860ab800b10aa 0x5c015c0a70aa1) (w 0x8441a83e710ae 0x20f2010c00b10aa 0x13c431287dd0592 0x2154039884b0822))))) (q (q (q (q (w 0x20d416b80010016 0x6a010c021061e 0x20d418288470092 0x18943e988a50b92) (w 0x2c42a841109e2 0x4a00dc0010042 0x2f040168459015e 0xf9c2468857002e)) (q (w 0x1f743c685c90036 0x215420884f10c4a 0x202c00680090016 0x16a009c001000a) (w 0x5e444e40178016 0x447287d30446 0x6c02488468037 0x1ae42e4887f0dca))) (q (q (w 0x1f743c688810fbe 0x13c431281570332 0x400588550822 0x4c1878835002e) (w 0x140048021103e 0xa004c80b001a 0xe18388470e6e 0x94009c73910ae)) (q (w 0x20d200bc039106a 0xc4405540138026 0x2400288350026 0xcd462f80188027) (w 0xc2c423809d05e2 0x4c110885700ba 0x240058005002e 0x8a442b86ef0027)))) (q (q (q (w 0x1baa00bc009000a 0xc3c00b4005800a 0x1f4a00bc013106a 0x2154303861d1382) (w 0x66000835f0016 0x212c00c806b1079 0x13c4405802b08ea 0x2c42a8017001a)) (q (w 0x2bc07740198002 0x3a00dc237005a 0x172400c801b0a5e 0x5c11b800b001a) (w 0x14045400d8002 0x1600680130012 0x440f80931095 0xc41a4009800a))) (q (q (w 0x8c32688350066 0x3600888348007 0xe00280290005 0x302007c853004e) (w 0x242c78b83003a 0x440f800310ae 0x10b43ee8751004a 0x20d400086070012)) (q (w 0x7400a4003801e 0x1d44003884b0002 0x3454082cd0fba 0x6000800f0006) (w 0x441a801f0019 0xa400588550006 0x5a441a4001800a 0x21c00280010642)))))))) (w 0x280290002 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h32 h58 h64 h73 h96 h105 h107 h109
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u43 := (R (R (R Z4071 u32 32) u96 96) u107 107)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3939,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z991 u28 28),(R u43 Z2228 43),(R u57 Z2927 57)⟩,⟨(R u7 Z343 7),Z1198,(R Z2460 u64 64),(R (R Z3263 u123 123) u125 125)⟩,⟨Z628,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2660,Z3510⟩,⟨(R (R Z859 u89 89) u113 113),Z1852,Z2791,Z3749⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,Z2266,(R (R Z3076 u28 28) u58 58)⟩,⟨Z451,(R u57 Z1248 57),(R u57 Z2503 57),Z3317⟩,⟨(R Z701 u94 94),Z1564,Z2682,Z3574⟩,⟨Z885,(R u37 Z1910 37),Z2808,Z3784⟩⟩,⟨⟨⟨Z179,Z4046,Z179,Z179⟩,Z1099,(R Z2354 u42 42),(R u57 Z3112 57)⟩,⟨Z493,(R Z1364 u28 28),(R (R Z2592 u113 113) u122 122),Z3353⟩,⟨(R u71 Z740 71),Z1712,Z2698,Z3641⟩,⟨Z909,Z2025,(R Z2855 u103 103),Z3828⟩⟩,⟨⟨⟨Z290,Z4151,Z290,Z290⟩,(R u7 Z1149 7),(R u43 Z2388 43),Z3211⟩,⟨(R Z569 u28 28),Z1430,(R (R Z2644 u113 113) u123 123),Z3439⟩,⟨Z785,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2765,Z3675⟩,⟨(R Z943 u3 3),(R u106 (R u105 Z2145 105) 106),Z2887,Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,(R Z995 u28 28),(R u43 Z2232 43),(R u57 (R u43 Z3002 43) 57)⟩,⟨(R u71 Z366 71),Z1209,Z2475,Z3295⟩,⟨(R u30 Z655 30),(R u30 Z1508 30),Z2664,Z3519⟩,⟨Z868,Z1867,Z2795,Z3760⟩⟩,⟨⟨⟨Z141,Z3995,Z141,Z141⟩,Z1054,(R Z2274 u107 107),Z3096⟩,⟨(R Z462 u42 42),(R u30 Z1293 30),(R Z2562 u58 58),Z3322⟩,⟨(R u7 Z710 7),Z1571,Z2686,Z3579⟩,⟨Z894,(R u101 Z1932 101),Z2817,Z3791⟩⟩,⟨⟨⟨Z186,Z4059,Z186,Z186⟩,Z1121,Z2369,(R u57 Z3123 57)⟩,⟨(R u43 Z500 43),Z1373,Z2601,Z3382⟩,⟨(R u71 Z748 71),(R (R Z1737 u33 33) u42 42),(R u37 Z2712 37),Z3652⟩,⟨Z914,Z2030,Z2859,Z3832⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4155,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1169 71),(R u43 Z2401 43),(R Z3232 u64 64)⟩,⟨Z574,Z1440,Z2648,Z3458⟩,⟨Z797,Z1818,Z2769,Z3691⟩,⟨Z948,(R u106 (R u105 Z2152 105) 106),Z2903,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3965 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1010,Z2242,(R u57 Z3012 57)⟩,⟨(R u71 Z370 71),Z1221,Z2484,Z3302⟩,⟨(R u30 Z671 30),(R u30 Z1518 30),Z2674,Z3547⟩,⟨Z876,(R u37 Z1885 37),Z2799,Z3764⟩⟩,⟨⟨⟨Z158,Z4013,Z158,Z158⟩,Z1067,(R Z2299 u41 41),(R (R Z3100 u122 122) u123 123)⟩,⟨Z480,(R (R (R Z1337 u89 89) u94 94) u122 122),(R Z2567 u58 58),Z3328⟩,⟨(R u7 Z720 7),Z1590,Z2690,Z3610⟩,⟨Z901,(R u101 Z1937 101),Z2833,Z3811⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z4074 u32 32) u96 96),(R Z191 u67 67),(R Z191 u67 67)⟩,(R Z1127 u94 94),(R u106 Z2373 106),(R u30 Z3178 30)⟩,⟨Z525,(R (R Z1390 u89 89) u123 123),Z2616,Z3388⟩,⟨Z759,(R u106 Z1753 106),(R u101 Z2742 101),Z3658⟩,⟨Z921,Z2049,Z2875,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4160,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2435,(R Z3236 u64 64)⟩,⟨Z594,(R Z1445 u96 96),Z2652,Z3488⟩,⟨(R Z809 u96 96),Z1825,Z2778,Z3719⟩,⟨Z961,(R (R u106 Z2169 106) u122 122),Z2909,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1020,(R u106 Z2262 106),Z3052⟩,⟨Z440,(R u57 Z1239 57),(R u57 Z2490 57),(R Z3313 u96 96)⟩,⟨Z685,(R (R u30 Z1523 30) u32 32),Z2678,Z3568⟩,⟨Z880,Z1905,Z2803,Z3778⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4030,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u30 Z1078 30),Z2343,(R Z3104 u122 122)⟩,⟨(R u106 Z484 106),Z1353,(R (R Z2588 u113 113) u122 122),Z3339⟩,⟨Z728,Z1595,Z2694,Z3632⟩,⟨Z905,Z1957,Z2841,Z3824⟩⟩,⟨⟨⟨Z285,(R (R Z4078 u32 32) u96 96),Z285,Z285⟩,(R u7 Z1137 7),Z2382,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z547,Z1423,Z2639,Z3433⟩,⟨Z773,(R u106 Z1758 106),Z2757,Z3665⟩,⟨Z932,Z2057,(R Z2883 u64 64),Z3861⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4165,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1186,Z2450,(R (R Z3258 u123 123) u125 125)⟩,⟨Z599,Z1487,Z2656,Z3505⟩,⟨Z833,Z1843,Z2784,Z3735⟩,⟨(R Z969 u67 67),(R u43 (R Z2193 u41 41) 43),(R u57 Z2920 57),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3940,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z992 u28 28),(R u43 Z2229 43),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩,⟨(R u7 Z344 7),Z1201,(R Z2461 u64 64),Z3291⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R u30 Z1505 30),Z2661,Z3512⟩,⟨Z864,Z1856,Z2792,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3992,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1032,Z2267,(R (R Z3077 u28 28) u64 64)⟩,⟨Z452,(R u57 Z1251 57),(R Z2511 u33 33),Z3318⟩,⟨(R Z703 u94 94),Z1565,Z2683,Z3575⟩,⟨Z889,(R u37 Z1911 37),Z2811,Z3786⟩⟩,⟨⟨⟨Z180,Z4048,Z180,Z180⟩,Z1103,(R u106 Z2366 106),(R u57 Z3116 57)⟩,⟨Z496,(R Z1365 u28 28),(R Z2593 u122 122),Z3359⟩,⟨(R u71 Z742 71),Z1724,Z2699,Z3644⟩,⟨Z910,Z2026,(R Z2856 u103 103),Z3829⟩⟩,⟨⟨⟨Z291,Z4152,Z291,Z291⟩,(R u71 Z1161 71),(R u43 Z2389 43),Z3225⟩,⟨(R Z570 u28 28),Z1434,(R Z2645 u123 123),Z3443⟩,⟨Z788,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2766,Z3677⟩,⟨Z944,(R u106 (R u105 Z2147 105) 106),Z2890,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3945 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z996 u28 28),(R u43 Z2233 43),(R u57 Z3003 57)⟩,⟨(R u71 Z367 71),Z1212,Z2480,Z3296⟩,⟨(R u30 Z664 30),(R u30 Z1509 30),Z2665,Z3534⟩,⟨Z871,Z1868,Z2796,Z3761⟩⟩,⟨⟨⟨Z155,Z3997,Z155,Z155⟩,Z1056,(R u37 Z2278 37),Z3097⟩,⟨Z477,(R u30 Z1305 30),(R Z2563 u58 58),Z3324⟩,⟨(R u7 Z713 7),Z1572,Z2687,Z3599⟩,⟨Z895,(R u101 Z1933 101),(R Z2829 u39 39),Z3792⟩⟩,⟨⟨⟨Z187,(R (R Z4067 u32 32) u96 96),Z187,Z187⟩,(R Z1123 u94 94),Z2370,Z3129⟩,⟨(R u43 Z503 43),Z1384,Z2606,Z3384⟩,⟨(R u71 Z749 71),(R u106 Z1749 106),Z2722,Z3653⟩,⟨Z916,Z2031,Z2862,Z3833⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4156,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u71 Z1171 71),Z2418,(R Z3233 u64 64)⟩,⟨Z579,(R Z1441 u96 96),Z2649,Z3467⟩,⟨Z799,Z1819,Z2770,Z3696⟩,⟨Z950,(R u106 Z2154 106),Z2906,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1017,Z2243,(R u57 (R u43 Z3013 43) 57)⟩,⟨Z386,Z1224,Z2485,Z3304⟩,⟨Z674,(R u30 Z1519 30),Z2675,Z3550⟩,⟨Z877,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2800,Z3767⟩⟩,⟨⟨⟨Z159,Z4017,Z159,Z159⟩,(R Z1072 u69 69),Z2329,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u106 Z481 106),(R (R Z1338 u89 89) u122 122),Z2579,Z3331⟩,⟨(R u7 Z722 7),Z1591,Z2691,Z3612⟩,⟨Z902,(R u101 Z1938 101),Z2834,Z3820⟩⟩,⟨⟨⟨Z267,(R (R Z4075 u32 32) u96 96),Z267,Z267⟩,(R Z1128 u94 94),(R u106 Z2374 106),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R (R Z1391 u89 89) u123 123),Z2618,Z3390⟩,⟨Z762,Z1754,(R (R Z2748 u113 113) u125 125),Z3660⟩,⟨Z922,Z2053,(R Z2880 u64 64),Z3858⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4161,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1177,Z2437,Z3246⟩,⟨Z595,(R Z1446 u96 96),Z2653,Z3495⟩,⟨Z811,Z1831,Z2780,Z3721⟩,⟨(R Z964 u67 67),(R u43 Z2179 43),Z2910,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1021,(R u106 Z2263 106),(R (R Z3073 u58 58) u64 64)⟩,⟨Z441,(R u57 Z1242 57),(R u57 Z2493 57),(R Z3314 u96 96)⟩,⟨Z693,(R (R u30 Z1524 30) u32 32),Z2679,Z3569⟩,⟨Z882,(R u37 Z1906 37),Z2805,Z3780⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4032,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u30 Z1087 30),Z2344,(R u57 Z3106 57)⟩,⟨(R u106 Z485 106),Z1358,(R (R Z2589 u113 113) u122 122),Z3341⟩,⟨(R u71 Z733 71),Z1597,Z2695,Z3633⟩,⟨Z906,Z2011,Z2843,Z3825⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u7 Z1139 7),(R u43 Z2383 43),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨Z548,Z1424,(R (R Z2641 u113 113) u123 123),Z3434⟩,⟨Z776,(R Z1761 u97 97),Z2758,Z3666⟩,⟨Z935,(R Z2059 u103 103),(R Z2884 u64 64),Z3862⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4166,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1189,(R Z2456 u64 64),(R (R Z3259 u123 123) u125 125)⟩,⟨Z603,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2657,Z3506⟩,⟨(R u65 Z840 65),Z1844,Z2786,Z3738⟩,⟨Z970,(R u43 (R Z2194 u41 41) 43),(R u57 Z2922 57),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z993,(R u43 Z2230 43),(R u57 Z3000 57)⟩,⟨(R u71 Z362 71),(R Z1203 u32 32),Z2463,Z3292⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R u30 Z1506 30),Z2662,Z3514⟩,⟨Z865,Z1865,Z2793,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3993,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1044 u5 5),Z2268,(R (R (R Z3078 u28 28) u58 58) u64 64)⟩,⟨Z454,(R u57 Z1253 57),Z2541,Z3319⟩,⟨(R Z704 u94 94),Z1566,Z2684,Z3577⟩,⟨Z891,(R u37 Z1913 37),Z2813,Z3787⟩⟩,⟨⟨⟨Z181,Z4049,Z181,Z181⟩,Z1109,(R u106 Z2367 106),(R u57 Z3117 57)⟩,⟨(R u43 Z497 43),(R Z1366 u28 28),Z2594,Z3373⟩,⟨(R u71 Z745 71),Z1728,Z2700,Z3645⟩,⟨Z912,Z2028,(R Z2857 u103 103),Z3830⟩⟩,⟨⟨⟨Z293,Z4153,Z293,Z293⟩,(R u71 Z1163 71),Z2392,Z3226⟩,⟨(R Z571 u28 28),Z1435,(R (R Z2646 u113 113) u123 123),Z3445⟩,⟨Z791,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2767,Z3689⟩,⟨Z945,(R u106 (R u105 Z2148 105) 106),Z2893,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3948,(R u1 Z38 1),(R u1 Z38 1)⟩,Z998,Z2240,(R u57 Z3010 57)⟩,⟨(R u71 Z368 71),Z1215,Z2482,Z3298⟩,⟨(R u30 Z666 30),(R u30 Z1510 30),Z2666,Z3545⟩,⟨Z873,Z1869,Z2797,Z3762⟩⟩,⟨⟨⟨Z156,Z3998,Z156,Z156⟩,Z1058,(R u37 Z2290 37),Z3098⟩,⟨Z478,(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3325⟩,⟨(R u7 Z714 7),(R Z1574 u32 32),Z2688,Z3601⟩,⟨Z897,(R u101 Z1934 101),(R Z2830 u39 39),Z3801⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4072 u32 32) u96 96),(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1124 u94 94),Z2371,Z3158⟩,⟨(R u43 Z509 43),(R Z1388 u89 89),Z2613,Z3385⟩,⟨(R u71 Z751 71),Z1750,(R u101 Z2729 101),Z3654⟩,⟨Z917,(R Z2033 u39 39),Z2863,Z3835⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4158,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R (R (R Z2430 u103 103) u107 107) u109 109),(R Z3234 u64 64)⟩,⟨Z591,(R Z1442 u96 96),Z2650,Z3469⟩,⟨Z802,Z1822,Z2771,Z3716⟩,⟨Z952,(R u106 Z2156 106),Z2907,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,(R u106 Z2260 106),(R u57 Z3014 57)⟩,⟨(R u1 Z389 1),Z1227,Z2486,Z3307⟩,⟨Z679,(R u30 Z1520 30),Z2676,Z3563⟩,⟨Z878,(R u101 Z1892 101),Z2801,Z3775⟩⟩,⟨⟨⟨Z160,(R (R Z4019 u32 32) u96 96),Z160,Z160⟩,(R Z1073 u69 69),Z2332,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u106 Z482 106),(R (R (R Z1339 u89 89) u94 94) u122 122),Z2580,Z3333⟩,⟨(R u7 Z723 7),Z1592,Z2692,Z3613⟩,⟨Z903,(R u101 Z1939 101),Z2837,Z3821⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z4076 u32 32) u96 96),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1129,Z2375,Z3198⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z1393 u89 89) u123 123),Z2619,Z3412⟩,⟨Z765,(R u106 Z1755 106),Z2753,Z3661⟩,⟨Z924,Z2054,(R Z2881 u64 64),Z3859⟩⟩,⟨⟨⟨Z334,Z4162,Z334,Z334⟩,Z1182,Z2440,Z3247⟩,⟨Z596,Z1447,Z2654,Z3500⟩,⟨(R u1 Z814 1),Z1839,Z2781,Z3722⟩,⟨(R Z966 u67 67),(R u43 Z2188 43),Z2911,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1022,(R u106 Z2264 106),(R (R (R Z3074 u28 28) u58 58) u64 64)⟩,⟨Z443,(R u57 Z1244 57),(R u57 Z2497 57),(R Z3315 u96 96)⟩,⟨(R Z699 u94 94),(R (R u30 Z1526 30) u32 32),Z2680,Z3570⟩,⟨Z883,(R u37 Z1907 37),Z2806,Z3782⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z4035 u32 32) u96 96),(R Z164 u3 3),(R Z164 u3 3)⟩,(R u30 Z1091 30),Z2345,(R u57 Z3110 57)⟩,⟨(R u106 Z486 106),(R Z1362 u28 28),(R Z2590 u113 113),Z3351⟩,⟨(R u71 Z736 71),Z1598,Z2696,Z3635⟩,⟨Z907,Z2022,Z2845,Z3826⟩⟩,⟨⟨⟨Z288,Z4110,Z288,Z288⟩,(R u7 Z1146 7),Z2385,(R (R Z3208 u94 94) u125 125)⟩,⟨Z551,Z1428,(R (R Z2642 u113 113) u123 123),Z3436⟩,⟨(R Z779 u32 32),Z1765,Z2760,Z3668⟩,⟨(R Z938 u3 3),(R Z2061 u103 103),(R Z2885 u64 64),Z3863⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4167,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,(R Z2458 u64 64),(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z620 u5 5),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2658,Z3508⟩,⟨(R u65 Z843 65),Z1848,Z2788,Z3739⟩,⟨Z971,(R u43 Z2195 43),(R u57 Z2923 57),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z3943,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,(R Z994 u28 28),(R u43 Z2231 43),(R u57 Z3001 57)⟩,⟨(R u71 Z365 71),(R Z1206 u32 32),Z2466,Z3293⟩,⟨Z652,(R u30 Z1507 30),Z2663,Z3515⟩,⟨Z866,Z1866,Z2794,Z3759⟩⟩,⟨⟨⟨Z87,Z3994,Z87,Z87⟩,Z1051,Z2269,Z3095⟩,⟨Z457,Z1288,Z2560,Z3321⟩,⟨Z705,Z1569,Z2685,Z3578⟩,⟨Z892,Z1931,Z2815,Z3789⟩⟩,⟨⟨⟨Z185,(R (R Z4050 u32 32) u96 96),Z185,Z185⟩,Z1115,(R u106 Z2368 106),(R u57 Z3118 57)⟩,⟨Z499,Z1372,Z2600,Z3378⟩,⟨(R u71 Z746 71),(R (R Z1734 u33 33) u42 42),(R u37 Z2703 37),Z3651⟩,⟨Z913,Z2029,(R Z2858 u103 103),Z3831⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4154,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1167 71),(R u43 Z2394 43),Z3231⟩,⟨(R Z572 u28 28),Z1436,Z2647,Z3452⟩,⟨Z795,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z2768,Z3690⟩,⟨Z947,(R u106 (R u105 Z2150 105) 106),Z2896,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3960,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1001,Z2241,(R u57 (R u43 Z3011 43) 57)⟩,⟨(R u71 Z369 71),Z1220,Z2483,Z3301⟩,⟨(R u30 Z668 30),(R u30 Z1517 30),Z2667,Z3546⟩,⟨Z875,Z1870,Z2798,Z3763⟩⟩,⟨⟨⟨Z157,(R (R Z4002 u32 32) u96 96),Z157,Z157⟩,Z1060,(R u37 Z2291 37),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u106 Z479 106),(R (R (R Z1336 u89 89) u94 94) u122 122),(R Z2566 u58 58),Z3327⟩,⟨(R u7 Z716 7),(R Z1577 u32 32),Z2689,Z3602⟩,⟨Z899,(R u101 Z1936 101),(R Z2832 u39 39),Z3805⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4073 u32 32) u96 96),(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z1126 u94 94),(R u106 Z2372 106),(R u30 Z3168 30)⟩,⟨(R u43 Z512 43),(R (R Z1389 u89 89) u123 123),Z2615,Z3386⟩,⟨Z758,(R u106 Z1752 106),(R u101 Z2736 101),Z3656⟩,⟨Z919,(R Z2034 u39 39),Z2869,Z3837⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4159,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R (R (R Z2434 u103 103) u107 107) u109 109),(R Z3235 u64 64)⟩,⟨Z593,(R Z1443 u96 96),Z2651,Z3477⟩,⟨(R Z805 u96 96),Z1824,Z2772,Z3718⟩,⟨Z958,(R u106 Z2158 106),Z2908,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3980,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1019,(R u106 Z2261 106),(R u57 (R u43 Z3015 43) 57)⟩,⟨(R u1 Z398 1),(R Z1232 u96 96),Z2487,(R Z3312 u96 96)⟩,⟨Z682,(R (R u30 Z1521 30) u32 32),Z2677,Z3564⟩,⟨Z879,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),Z2802,Z3776⟩⟩,⟨⟨⟨Z161,Z4022,Z161,Z161⟩,Z1076,Z2333,(R Z3103 u123 123)⟩,⟨Z483,Z1341,Z2586,Z3335⟩,⟨(R u7 Z725 7),Z1594,Z2693,Z3620⟩,⟨Z904,(R u101 Z1941 101),Z2839,Z3823⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z4077 u32 32) u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u7 Z1135 7),(R Z2379 u109 109),(R (R Z3205 u122 122) u125 125)⟩,⟨Z546,Z1422,Z2627,Z3432⟩,⟨Z771,(R u106 Z1756 106),Z2754,Z3663⟩,⟨Z926,Z2055,Z2882,Z3860⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4163,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1183,Z2446,Z3257⟩,⟨Z598,(R u30 Z1450 30),Z2655,Z3501⟩,⟨(R u1 Z821 1),Z1842,Z2783,Z3724⟩,⟨(R Z968 u67 67),(R u43 (R Z2191 u41 41) 43),(R u57 Z2919 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z3984 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,(R u106 Z2265 106),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨Z446,(R u57 Z1245 57),(R u57 Z2499 57),(R Z3316 u96 96)⟩,⟨Z700,Z1553,Z2681,Z3572⟩,⟨Z884,(R u37 Z1908 37),Z2807,Z3783⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,(R u30 Z1094 30),(R Z2351 u42 42),(R u57 Z3111 57)⟩,⟨(R Z487 u73 73),(R Z1363 u28 28),(R (R Z2591 u113 113) u122 122),Z3352⟩,⟨(R u71 Z739 71),(R Z1604 u96 96),Z2697,Z3639⟩,⟨Z908,Z2023,Z2850,Z3827⟩⟩,⟨⟨⟨Z289,Z4112,Z289,Z289⟩,(R u7 Z1148 7),Z2386,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z557,Z1429,(R Z2643 u113 113),Z3437⟩,⟨(R Z782 u32 32),(R u43 Z1773 43),Z2764,Z3670⟩,⟨(R Z940 u3 3),(R u106 (R u105 Z2144 105) 106),Z2886,Z3864⟩⟩,⟨⟨(R u7 Z342 7),Z1195,(R Z2459 u64 64),(R Z3262 u123 123)⟩,⟨(R Z625 u5 5),(R (R Z1497 u94 94) u125 125),Z2659,Z3509⟩,⟨(R u65 Z849 65),Z1850,Z2790,Z3746⟩,⟨Z982,Z2223,(R u57 Z2925 57),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
