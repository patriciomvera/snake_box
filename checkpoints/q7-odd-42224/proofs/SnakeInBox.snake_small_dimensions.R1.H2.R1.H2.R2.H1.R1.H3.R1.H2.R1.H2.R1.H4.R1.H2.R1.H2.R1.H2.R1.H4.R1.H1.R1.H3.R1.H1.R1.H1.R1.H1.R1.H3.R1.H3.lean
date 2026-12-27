import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080414772) (lf 286739) (lf 286739)) (lf 98967322140834) (lf 1859779) (lf 16846119099)) (node (node (lf 1695903) (lf 17046683727) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 1744981) (lf 3326247)) (node (lf 12282224791) (lf 9002857884217955877012) (lf 9371954918371161129118) (lf 3408231)) (node (lf 10671579287) (lf 12953559197) (lf 13503584176538449985582) (lf 10201096216))) (node (node (node (lf 2483134469) (lf 12482797626) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 1646665) (lf 1148555360443678942)) (node (lf 1543675923) (lf 35737416622121) (lf 6510256201) (lf 3424565)) (node (lf 720660063086346376) (lf 9076626847213796245654) (lf 1859683) (lf 3473785)) (node (lf 106113677910173) (lf 69823216705567) (lf 1007715) (lf 10469531676))) (node (node (node (lf 1237127) (lf 12885721152) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 1044949476249731208) (lf 3350935)) (node (lf 83418980840614172431630340) (lf 3959857203) (lf 14967070931) (lf 3350935)) (node (lf 837756402579759250) (lf 864792845361676440) (lf 108203214782563847118798918) (lf 11275395112)) (node (lf 8264866511433774596240) (lf 140200551866543) (lf 1859795) (lf 13087604776))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 1400875) (lf 1712335) (lf 3178773)) (node (lf 117110136283269) (lf 6863008549520194945170) (lf 15101304989) (lf 3244363)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 57731273498665) (lf 14228185172)) (node (lf 8338730055520019054755) (lf 11806492703664571285536) (lf 17114783927) (lf 647212)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 55531042086981) (lf 2007229)) (node (node (lf 2214731785) (lf 126458065109076) (lf 2214731785) (lf 2214731785)) (lf 7449468967) (lf 990909030104334484) (lf 3457321)) (node (lf 2214797335) (lf 11437260579116744491030) (lf 6510338081) (lf 3211631)) (node (lf 14966579351) (lf 35738356244535) (lf 140203773452463) (lf 13892780056))) (node (node (node (lf 13221568645) (lf 13893058618) (lf 13221568645) (lf 13221568645)) (lf 127005875364007) (lf 4899512329) (lf 1148553160883421374)) (node (lf 10403094675) (lf 35737416572945) (lf 5704851481) (lf 3359031)) (node (lf 828750302635262088) (lf 101717107974313) (lf 7181492323) (lf 3219847)) (node (lf 123708011454623) (lf 106115691405495) (lf 2023669) (lf 13892812828))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824393) (lf 876623) (lf 3514795)) (node (lf 99516339626131) (lf 3691405347) (lf 9224371956933029675162) (lf 3506497)) (node (lf 15944730714125) (lf 105016045559979) (lf 128108608413863) (lf 12080701492)) (node (lf 2885984291) (lf 7084410014100092207262) (lf 2007253) (lf 116559507521576))) (node (node (node (lf 10470137988) (lf 123158724870216) (lf 10470137988) (lf 10470137988)) (lf 10994736874783114616866) (lf 1712209) (lf 3326231)) (node (lf 7822230220957683957892) (lf 1387141674136125460) (lf 69825498701915) (lf 3277151)) (node (lf 2214846491) (lf 35738221912093) (lf 7047258185) (lf 1106020)) (node (lf 55528894275619) (lf 7121298999747529801888) (lf 1056873) (lf 819244)))) (node (node (node (node (lf 1335443) (lf 12214460470) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 117111478853765) (lf 70927023726655)) (node (node (lf 10805715085) (lf 139653010145376) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 1098999269653250196) (lf 3309867)) (node (lf 84122774184073) (lf 11437512784544503480342) (lf 8657838113) (lf 3342703)) (node (lf 53330676293663) (lf 35738356211759) (lf 16040927409) (lf 126454038577176))) (node (node (node (lf 11074183301) (lf 126456320278586) (lf 11074183301) (lf 11074183301)) (lf 1384489) (lf 110514274869385) (lf 70927023611969)) (node (lf 29139004465171) (lf 12953460911) (lf 794649) (lf 3522871)) (node (lf 50031738724379) (lf 101717107875993) (lf 55531981545509) (lf 3408255)) (node (lf 106113677893777) (lf 106115691372719) (lf 2007219) (lf 126454307012636))) (node (node (node (lf 92919001325701) (lf 14228676692) (lf 92919001325701) (lf 92919001325701)) (lf 97318121808009) (lf 1794243) (lf 3227913)) (node (lf 99516339658901) (lf 12550840499) (lf 123709890978005) (lf 3195205)) (node (lf 85837127663781805736230924) (lf 9224227824150620029082) (lf 9076870068535266394278) (lf 12483354682)) (node (lf 11476967587) (lf 1581121) (lf 1040503) (lf 139649252048936))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12483649698) (lf 15101206673) (lf 3490077)) (node (lf 87421443301523) (lf 103915996995749) (lf 140202833862875) (lf 3490145)) (node (lf 4228112411) (lf 106115557187765) (lf 15638257865) (lf 17046757502)) (node (lf 55528894308389) (lf 869299194036617376) (lf 8523833435) (lf 102266661453876)))) (node (node (node (node (lf 1089541) (lf 12214632502) (lf 1089541) (lf 1089541)) (lf 100616656707747) (lf 12027628456416746422278) (lf 115457138711704186097745982)) (node (lf 14026940553) (lf 16040583343) (lf 135254830104726) (lf 3260721)) (node (lf 101715094462601) (lf 135802505322663) (lf 123709958095008) (lf 3375481)) (node (lf 53330676293657) (lf 69823350956063) (lf 130857454665904) (lf 98966515908636))) (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 10920940892388331929636) (lf 936859236700815496) (lf 3227907)) (node (lf 29139004465157) (lf 12953460881) (lf 14967087323) (lf 3178813)) (node (lf 120407194837147) (lf 106115288604825) (lf 1603336999258325028) (lf 10201653272)) (node (lf 123705863905425) (lf 140200686117023) (lf 2023603) (lf 100066832859176))) (node (node (node (lf 110512261177481) (lf 1597540) (lf 110512261177481) (lf 110512261177481)) (lf 8560081976655523119240) (lf 663631) (lf 3244303)) (node (lf 117110136316053) (lf 12282388643) (lf 121510733455517) (lf 3227975)) (node (lf 121508719763613) (lf 35738222026805) (lf 9076870067985174806694) (lf 13422878792)) (node (lf 12013854883) (lf 11806492703664705601584) (lf 8523800631) (lf 12885426220))) (node (node (node (lf 1695889) (lf 819279) (lf 1695889) (lf 1695889)) (lf 11068262641749675245580) (lf 14698586323) (lf 3359011)) (node (lf 10671562903) (lf 6936804533563976614036) (lf 140202833862815) (lf 3424613)) (node (lf 10805829787) (lf 12685107381) (lf 7449960491) (lf 98966247473176)) (node (lf 55528357404677) (lf 811075) (lf 2056411) (lf 12080242740))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 92370051022980) (lf 1613893) (lf 2056413)) (node (node (lf 1695919) (lf 17047347326) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 5704933445) (lf 3375401)) (node (lf 6715326495144419672198) (lf 9002857885867424645268) (lf 1843297) (lf 3424615)) (node (lf 12819095707) (lf 12685058205) (lf 17114718439) (lf 13087473688))) (node (node (node (lf 2483200005) (lf 13087752250) (lf 2483200005) (lf 2483200005)) (lf 100617059360931) (lf 4899528773) (lf 1148555360443678910)) (node (lf 1812111379) (lf 35737416605737) (lf 794709) (lf 3473717)) (node (lf 828750302635278484) (lf 9076653869361651826838) (lf 6913040483) (lf 3506553)) (node (lf 123705863954589) (lf 69823216672815) (lf 1007667) (lf 13087506460))) (node (node (node (lf 1368199) (lf 126456722931776) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 647245) (lf 3416479)) (node (lf 86321931657363) (lf 3557187619) (lf 16846151899) (lf 3375425)) (node (lf 981871590655615122) (lf 1531963) (lf 108203214782563847118798886) (lf 360455)) (node (lf 8265006124671624773776) (lf 140200551866527) (lf 1859763) (lf 109962437656616))) (node (node (node (lf 24740957921293) (lf 13422420040) (lf 24740957921293) (lf 24740957921293)) (lf 32438747504683) (lf 1695943) (lf 3211543)) (node (lf 6641530511650192507012) (lf 1482805) (lf 14832803997) (lf 3457357)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 7047274569) (lf 15033171975)) (node (lf 1351717) (lf 106115691421873) (lf 2023655) (lf 1695788)))) (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 30239321546787) (lf 55531042021381) (lf 1810621)) (node (node (lf 3288473609) (lf 139652204838996) (lf 3288473609) (lf 3288473609)) (lf 11879702695) (lf 1098999269653364884) (lf 3522857)) (node (lf 1677910025) (lf 11437512784544503578662) (lf 8657838173) (lf 3244399)) (node (lf 14966841503) (lf 35738356244527) (lf 1144045712428351662) (lf 116558433779736))) (node (node (node (lf 10000375941) (lf 116560715481146) (lf 10000375941) (lf 10000375941)) (lf 6715398561535624495238) (lf 99135754491495030974873608) (lf 9408965512754617893054)) (node (lf 10403111059) (lf 11215841098488869093392) (lf 696345) (lf 3408183)) (node (lf 1269787) (lf 101717107974297) (lf 6913024035) (lf 3416479)) (node (lf 88521223381137) (lf 106115691405487) (lf 2056437) (lf 116558702215196))) (node (node (node (lf 79790579942186610048679940) (lf 1597519) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 101716168335497) (lf 876635) (lf 3547567)) (node (lf 117108525670547) (lf 3691405331) (lf 1810525) (lf 3522881)) (node (lf 85835946946058649289785356) (lf 105016045559963) (lf 127008828350631) (lf 12214255623)) (node (lf 2886000675) (lf 9371810785588751483038) (lf 2007221) (lf 123156577386536))) (node (node (node (lf 647185) (lf 13422592072) (lf 647185) (lf 647185)) (lf 10994736881380318601250) (lf 15101206729) (lf 3195163)) (node (lf 1237015) (lf 1387137825643986964) (lf 69825498701855) (lf 3318163)) (node (lf 2214846487) (lf 33538661785629) (lf 7047258153) (lf 15435874311)) (node (lf 29140078370853) (lf 869299194305118384) (lf 206716776923240) (lf 15435874348)))) (node (node (node (node (lf 1597587) (lf 13893025846) (lf 1597587) (lf 1597587)) (lf 56628540137507) (lf 109964384813188) (lf 115457138711704186634747998)) (node (node (lf 14026940557) (lf 15435874404) (lf 14026940557) (lf 14026940557)) (lf 12819226795) (lf 14161600663) (lf 3391789)) (node (lf 101715094462613) (lf 101717107859607) (lf 106390194929471084095471648) (lf 3482023)) (node (lf 35736342732825) (lf 35738356211743) (lf 16040730801) (lf 139648178307096))) (node (node (node (lf 13221666949) (lf 139650460008506) (lf 13221666949) (lf 13221666949)) (lf 26940786663461) (lf 114912455614601) (lf 8657838145)) (node (lf 46732801122323) (lf 106114751733905) (lf 598041) (lf 3359035)) (node (lf 10404368998033204142098) (lf 106115288703145) (lf 1603338648727339076) (lf 3441023)) (node (lf 123705863938193) (lf 106115691372703) (lf 2056439) (lf 139648446742556))) (node (node (node (lf 110511187370117) (lf 15033172035) (lf 110511187370117) (lf 110511187370117)) (lf 128105521160357) (lf 14631420098) (lf 3326217)) (node (lf 117108525703317) (lf 12148170915) (lf 15101305051) (lf 3227973)) (node (lf 103914654638235) (lf 9224227824150619963546) (lf 8781695141208057757862) (lf 12886007872)) (node (lf 12013838499) (lf 35738356162593) (lf 974951) (lf 12080021548))) (node (node (node (lf 1187975) (lf 14228774996) (lf 1187975) (lf 1187975)) (lf 26941055131685) (lf 1008921229322158224) (lf 3522845)) (node (lf 100615582834835) (lf 103916265447573) (lf 123710025195679) (lf 3514795)) (node (lf 4228112407) (lf 106115557187741) (lf 15638257833) (lf 85772107743256)) (node (lf 55528088969221) (lf 869298094524989600) (lf 8523833403) (lf 105565196386356)))) (node (node (node (node (lf 1409359877) (lf 126456051843126) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 12027736546106338197510) (lf 115457138711701987074490430)) (node (lf 11879587985) (lf 8781505959783715651750) (lf 135254024700054) (lf 3309873)) (node (lf 88520954912905) (lf 7010591510958326464662) (lf 1013431976714698912) (lf 3408249)) (node (lf 53330676293649) (lf 34638576148527) (lf 1007735) (lf 100066027552796))) (node (node (node (lf 319495) (lf 13893107776) (lf 319495) (lf 319495)) (lf 10920940888539839889416) (lf 8560226109437932765320) (lf 3252619)) (node (lf 46732801187861) (lf 864788446912512144) (lf 14832853203) (lf 3195197)) (node (lf 102814874558611) (lf 864792845495992472) (lf 1603338648727093284) (lf 10469212167)) (node (lf 123708011454617) (lf 105015911309487) (lf 2056419) (lf 102265856147496))) (node (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 8560118005452542083208) (lf 647239) (lf 3260687)) (node (lf 99516339626117) (lf 12282388627) (lf 14832853149) (lf 3342663)) (node (lf 121508719730837) (lf 35738222026797) (lf 1908841) (lf 1105999)) (node (lf 15235080355) (lf 11806492703664705601568) (lf 7986798647) (lf 548908))) (node (node (node (lf 1302663) (lf 1695844) (lf 1302663) (lf 1302663)) (lf 11068316686594672459788) (lf 14295916691) (lf 3211559)) (node (lf 12282175639) (lf 9002857885867424759972) (lf 17114587355) (lf 3457381)) (node (lf 10805829783) (lf 12685107357) (lf 1957999) (lf 100065759117336)) (node (lf 55528894275589) (lf 1614019) (lf 2056379) (lf 13893009460))))) (node (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 98967120789636) (lf 55531042054213) (lf 2056381)) (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449485359) (lf 5704818709) (lf 3408169)) (node (lf 1253401) (lf 1499191) (lf 6510338141) (lf 3457383)) (node (lf 14966579355) (lf 864795044787683484) (lf 16040911023) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 109963645616186) (lf 10000343173) (lf 10000343173)) (lf 127005338427555) (lf 40136939708425) (lf 1148555360443547838)) (node (lf 1812127763) (lf 26941055115281) (lf 6510256153) (lf 3506485)) (node (lf 828746454143238280) (lf 9076653868811560468630) (lf 7181475939) (lf 3539321)) (node (lf 106113677910169) (lf 69823216672799) (lf 811059) (lf 109961632350236))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 876621) (lf 3449251)) (node (lf 99516071190675) (lf 3557187603) (lf 14967070875) (lf 3408193)) (node (lf 981886983952621714) (lf 94905178124558541550665770) (lf 108203214755541699262988326) (lf 1105964)) (node (lf 1335331) (lf 140200551833775) (lf 1728691) (lf 11274936360))) (node (node (node (lf 24740957888517) (lf 13893173320) (lf 24740957888517) (lf 24740957888517)) (lf 32438613270563) (lf 1827023) (lf 3227927)) (node (lf 7822122132367603810436) (lf 33538661720085) (lf 1008927827197329564) (lf 3539277)) (node (lf 8117414157133615890572) (lf 35738221977645) (lf 7047274537) (lf 15033491552)) (node (lf 29139809902627) (lf 106115691389089) (lf 16577781943) (lf 14227767340)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 97926090784102505085681668) (lf 137455329837244)) (node (node (lf 5435957257) (lf 15033204832) (lf 5435957257) (lf 5435957257)) (lf 12819243183) (lf 1098995421161226388) (lf 3195179)) (node (lf 2214797333) (lf 11437512784544503578646) (lf 6510321697) (lf 3285391)) (node (lf 1318945) (lf 35738356244511) (lf 1958097) (lf 123155503644696))) (node (node (node (lf 11074117765) (lf 123157785346106) (lf 11074117765) (lf 11074117765)) (lf 8486285992611741450374) (lf 114912455614661) (lf 8658083937)) (node (lf 7748434236364146507923) (lf 106114751783081) (lf 794697) (lf 3424567)) (node (lf 32437673631771) (lf 106115288719529) (lf 15504007331) (lf 3359103)) (node (lf 106113677893785) (lf 106115691405471) (lf 2007267) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 1695939) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128105521160359) (lf 12175328519692063703106) (lf 3383707)) (node (lf 117110136283283) (lf 3959840803) (lf 53332555816989) (lf 3547567)) (node (lf 85837127663781805736280084) (lf 7010609527555859234970) (lf 131407143297191) (lf 12214919222)) (node (lf 87650737709102135901454371) (lf 9371810785588483047582) (lf 16443416757) (lf 11275108392))) (node (node (node (lf 647199) (lf 126457259802696) (lf 647199) (lf 647199)) (lf 11678343330) (lf 123709085524113) (lf 3244315)) (node (lf 30238650327059) (lf 11363464594523139899412) (lf 12913153249393756454942) (lf 3342687)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 57731139051561) (lf 15436144742)) (node (lf 55528357437477) (lf 869299194305118368) (lf 2056315) (lf 17046683692)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 116561454579844) (lf 115457138711704186634747966)) (node (node (lf 10805715081) (lf 17046683748) (lf 10805715081) (lf 10805715081)) (lf 12819226791) (lf 135254830104774) (lf 3440941)) (node (lf 88520954929289) (lf 105015642841255) (lf 123710025212065) (lf 3359091)) (node (lf 35736342732817) (lf 69823350956087) (lf 1908945) (lf 92369446043676))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 57727112241189) (lf 128106595131529) (lf 3162371)) (node (lf 29139004497941) (lf 12953460905) (lf 6241869851) (lf 3391803)) (node (lf 10404369013426501148690) (lf 106115288703129) (lf 1603338648727339044) (lf 3539327)) (node (lf 123708011454621) (lf 140200686117047) (lf 2023651) (lf 11274649640))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 6789194545579406164104) (lf 5167947789) (lf 3162383)) (node (lf 99516071190661) (lf 12148170899) (lf 123709890977949) (lf 3342661)) (node (lf 121506572230805) (lf 9224218816401005428890) (lf 9076843046387410583718) (lf 1597575)) (node (lf 15235063971) (lf 70922862583857) (lf 974903) (lf 12214255660))) (node (node (node (lf 1302673) (lf 15033172047) (lf 1302673) (lf 1302673)) (lf 26941055082509) (lf 1728595) (lf 3178785)) (node (lf 10268893331) (lf 103915996881045) (lf 17114603743) (lf 3375461)) (node (lf 6375596055) (lf 12953559227) (lf 128108608430249) (lf 92369177608216)) (node (lf 29140078338053) (lf 565315) (lf 8255135803) (lf 13087703092)))) (node (node (node (node (lf 2483101701) (lf 139650191573046) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 15503794375) (lf 115457101795695841518534718)) (node (lf 14027071633) (lf 1450033) (lf 135254830006422) (lf 3375413)) (node (lf 101715631349909) (lf 9076653869361651925158) (lf 123709957996704) (lf 3424633)) (node (lf 87046200935750735069642768) (lf 69823216705591) (lf 974947) (lf 102265050841116))) (node (node (node (lf 581639) (lf 116561118134336) (lf 581639) (lf 581639)) (lf 10920940892388331929608) (lf 1044945627757707400) (lf 3260675)) (node (lf 46732801122309) (lf 1466419) (lf 16846135515) (lf 3244349)) (node (lf 120409073885339) (lf 833265998702641304) (lf 1892455) (lf 10470088732)) (node (lf 123708011454609) (lf 105015911309471) (lf 2056403) (lf 105564391079976))) (node (node (node (lf 7379382255801213173892) (lf 15436636262) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 778319) (lf 3293455)) (node (lf 117108525670533) (lf 12550824099) (lf 15101305045) (lf 3490121)) (node (lf 6936696433977169445004) (lf 35738222026781) (lf 7047274597) (lf 1695879)) (node (lf 12013887651) (lf 96718788228421268288176160) (lf 17114783975) (lf 1597484))) (node (node (node (lf 1433735) (lf 15435874383) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 1794259) (lf 3227943)) (node (lf 100615985488019) (lf 9002857885867424759956) (lf 14967070879) (lf 3539301)) (node (lf 12819112095) (lf 106115557138589) (lf 69826438291503) (lf 102264782405656)) (node (lf 99517145063587) (lf 1630403) (lf 17114816731) (lf 116560312827956))))) (node (node (node (node (node (lf 1204357) (lf 102266795671606) (lf 1204357) (lf 1204357)) (lf 98967322140804) (lf 55530236715013) (lf 2007261)) (node (node (lf 1140957193) (lf 14227898452) (lf 1140957193) (lf 1140957193)) (lf 7449468971) (lf 1098999269653364932) (lf 3424553)) (node (lf 1677910037) (lf 34638307581975) (lf 6510338129) (lf 3539303)) (node (lf 12819095703) (lf 1564735) (lf 17114718383) (lf 10201194520))) (node (node (node (lf 11074084997) (lf 12482895930) (lf 11074084997) (lf 11074084997)) (lf 127005875298467) (lf 4899528713) (lf 1148555359906676926)) (node (lf 10134659219) (lf 35737416605713) (lf 696393) (lf 3522869)) (node (lf 828750302635278472) (lf 106115288719541) (lf 6778806307) (lf 3187075)) (node (lf 123705863954585) (lf 96114251522628260181950494) (lf 13651140118577370775602) (lf 10469629980))) (node (node (node (lf 1122313) (lf 13422362691) (lf 1122313) (lf 1122313)) (lf 101716705222823) (lf 745551) (lf 3482023)) (node (lf 117108257235091) (lf 3959873587) (lf 16846119067) (lf 3440961)) (node (lf 1286173) (lf 94905178124558541550665754) (lf 108203214782563847118569510) (lf 12080021511)) (node (lf 2617548835) (lf 140200551833759) (lf 9224480056518695862450) (lf 13892911144))) (node (node (node (lf 9664831620) (lf 116561655005256) (lf 9664831620) (lf 9664831620)) (lf 58827831877675) (lf 1958095) (lf 3277079)) (node (lf 7822230218758660702340) (lf 1387141674136125476) (lf 1826911) (lf 3162463)) (node (lf 1302559) (lf 35738221977629) (lf 57731273269289) (lf 819207)) (node (lf 55528357404707) (lf 106115557171361) (lf 2023607) (lf 15033172012)))) (node (node (node (node (lf 1335431) (lf 109963377180726) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 97926681115941660810297348) (lf 2089087)) (node (node (lf 3288604689) (lf 126458870415456) (lf 3288604689) (lf 3288604689)) (lf 16040468655) (lf 9003002017000365523092) (lf 3244331)) (node (lf 88520954929301) (lf 11437512780695877238806) (lf 6510223393) (lf 3309935)) (node (lf 35736342749213) (lf 69823350956091) (lf 1958065) (lf 10201366552))) (node (node (node (lf 13221601413) (lf 12483067962) (lf 13221601413) (lf 13221601413)) (lf 8486322024707295297670) (lf 128106595147973) (lf 8658083905)) (node (lf 1220629) (lf 11879702697) (lf 6510157849) (lf 3473719)) (node (lf 32437539397651) (lf 106115288719513) (lf 126459072495778) (lf 3383707)) (node (lf 123705863938201) (lf 140200686117051) (lf 2007251) (lf 10469802012))) (node (node (node (lf 84122371432581) (lf 14227767363) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222821) (lf 1794255) (lf 3211529)) (node (lf 86321931657349) (lf 12282405043) (lf 53332555702301) (lf 3178821)) (node (lf 85837127663781805736280076) (lf 9224227824150620029098) (lf 9076870068535266394310) (lf 12482723847)) (node (lf 11208532131) (lf 9371806279240076607646) (lf 2023543) (lf 126455112319016))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 12483674283) (lf 14027399313) (lf 3391773)) (node (lf 10256524826167014998022) (lf 1387141674136010772) (lf 15101321435) (lf 3440993)) (node (lf 6375612447) (lf 11658617006051033448476) (lf 7047028777) (lf 17046683655)) (node (lf 29139809902597) (lf 869299194305052832) (lf 8523833451) (lf 100067638165556)))) (node (node (node (node (lf 873787397950718084) (lf 123157516910646) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 1630279) (lf 115457138711704186634616894)) (node (node (lf 11879456905) (lf 139653412798566) (lf 11879456905) (lf 11879456905)) (lf 16040452263) (lf 122059885166742) (lf 3522861)) (node (lf 101715631349911) (lf 105015642742935) (lf 123709958095056) (lf 3252619)) (node (lf 53330676293661) (lf 69823350956079) (lf 1712305) (lf 10469343260))) (node (node (node (lf 73735) (lf 109964048269376) (lf 73735) (lf 73735)) (lf 10920688686960707141640) (lf 1044949476249747652) (lf 3195139)) (node (lf 46732801155093) (lf 11879653521) (lf 6376087579) (lf 3522875)) (node (lf 102815008792731) (lf 101716973658265) (lf 13134550210374361710628) (lf 10200743943)) (node (lf 106113677861009) (lf 140200686117039) (lf 2023635) (lf 98967321215016))) (node (node (node (lf 110511187435657) (lf 819267) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123428) (lf 12249052440094493409292) (lf 3211535)) (node (lf 117108257235077) (lf 12550856883) (lf 14832853205) (lf 3211591)) (node (lf 103914654638229) (lf 1548349) (lf 9076870068535266164902) (lf 13422362631)) (node (lf 11476983971) (lf 11806208975238779502624) (lf 8523800679) (lf 12482723884))) (node (node (node (lf 1433745) (lf 15034081376) (lf 1433745) (lf 1433745)) (lf 11068316686594672508964) (lf 1745107) (lf 3277089)) (node (lf 100615985504407) (lf 134702322458773) (lf 15101321375) (lf 3391845)) (node (lf 6375858207) (lf 103916399665309) (lf 15638012073) (lf 10200907800)) (node (lf 55528894341157) (lf 581699) (lf 2089211) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 105565599039546) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 8486430125394151096454) (lf 140203773386943)) (node (lf 7674638256168252833928) (lf 35737416622125) (lf 1108007568218308758) (lf 3391797)) (node (lf 6789122479188201341064) (lf 9076653869361651925142) (lf 123709823778976) (lf 3449251)) (node (lf 88521357631641) (lf 69823216705583) (lf 974899) (lf 105563585773596))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 10920940892388331913224) (lf 1044949476249747592) (lf 3293443)) (node (lf 83418980732527781374738436) (lf 3691421747) (lf 14832853147) (lf 3277119)) (node (lf 120409073868947) (lf 864792845495894168) (lf 61029942616103) (lf 11274616839)) (node (lf 7084274890716363292816) (lf 140200551866551) (lf 2056371) (lf 11274838056))) (node (node (node (lf 7379454313395251101828) (lf 17046683715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 909391) (lf 3326223)) (node (lf 117110136348821) (lf 12550824083) (lf 123709890928797) (lf 3195211)) (node (lf 8117414157133615939732) (lf 33539064504365) (lf 57731273498697) (lf 14227767303)) (node (lf 15235113123) (lf 11806492703664705503264) (lf 2089207) (lf 13422362668))) (node (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 1728659) (lf 3309863)) (node (lf 12282159251) (lf 9002839869819446395028) (lf 17114587295) (lf 3359079)) (node (lf 14966595743) (lf 12953559221) (lf 13503516619794991923246) (lf 105563317338136)) (node (lf 99517145063557) (lf 1728707) (lf 17114816699) (lf 123157382692916))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17543d987b10f3628243d689f90c661e7c1da89758bee25d2504c8b50ba61ec42e887b30b9e281e27a8583140717dc31048b58f521e8c2f588b50f6618bc316879f0f5a280c27784529407280c3d584dd0a32145c0dd846b0ee6281625987a4940712ac253877314061e9245ac8b50bd5280e23581bb0a392806235851693ff1eb427889fd8f521e8c22948b785720ac404248b58f521e8c45a87ad094618cc25887ab0f3e1dcc45b84fb08a527ee2378084916f17dc23b85df0f521e8c24c862501ea0ebc4f888b70992114a45ac5df09ea1ea43d1873d0bee18843128587116a146428b817d08e20212147c09b051e02124fcc9f909621dca4fcc5eb0b9e174c2ea84a3095a1ec43cd87ab0f4a11dc07d841d093527de160835905cd27d6291853493e71ca431b49f18306050230dc41d12de17042aa4619830a1314280459b8c36166c30c49ef8be60d124f6c59f0b46185a4f5c53713d3230c17349e78b0e0abc2cc49e5835a06bc41f49e3852e0a3c12e49e18bb20e7418649df83760fca4eec137077a0d424edc29504b927662f3831e93af107424f49d58dbe1132338c41d0bc61552324c6490ce1274e1b2877693a315dc12e49cf900e0d7c3ea49cd87820f0c04249cb9086258c42049c989ea177c31249c7873a21124e2c4a30ff9270e1ad87d2938316f424c4967870e259a4dfc0d3137b138c2e489bb88ee122a4dcc37b06a125661d58958936f1f544cb87d8936b05e44c749b386ca1e5a4c7c35106aa05f44c749b186f618324d7c3bf063d1936326872d0c2d26b61b483670fa526ae1c189a98bee18324d3c5f7134b172427183810c1912d625b84b50a25268e0338160934311ac0d784e10a3d267e4b98962933b0d941ac87d693370edc1dc8084933309740e7825e932f0ea418f499584320c824c9c21d01092646157825c931f0a4c042498d88ee177c24d498b89ea12724c1c5d51305262645285ea930f14dc37dc6fb0c8e1a8c177498589461f224c1c5eb114a25924c0c5d3083a1f3a337c72b0cdd25fe1f0897d92620bba4bdc5170a3e05fc0df49798bc20f1c18f49778442096a4bac5830c4525ce37d85eb0e43191c390497187120f5a4b7c41d0bc6126a4b6c6cb07c125ae18f85b306a125a610c82d90641259e2fd835092cb0afc17549638a46157429b4961876a1784311495f9286005a4aec2eb12b7230c29b4959875a02124abc21d129b25341d889558b720c8a4a9c28d12a305f4042494f855e02124a6c3b10635252e156821d04b919ce2308463087d192e325867292930ab404246f78e561bda4a3c25f04ba073c102494583fa0bea4a1c3fb07fa10f24a0c479091524fe20a843c927b107421f48db8bbe1262365c6cb11b617aa350c41d0aa919ae33187290cd51a4e39586928d2b1a54350493b8b960dfc17e493985aa24de06282fc8d2b1c7c34a4935856a1f62499c7f3123a20f2498c8a30d8924be06381248d1b1ca4346492d8aba24ae31985ea90a3214400b492988d610fa493c76110e60212492c46b0a3d1be634a871f0df1248e4118751002d24860dd8126923f0cd419b87bc923b0364092491b856a1662468c38911a124663548682922f06140a1491590ca212430689138bf2114a488c39d0c2d243e038844d0cae1ca436f490d88061232485c4df09152426271860c920f13742454905872a233e46783d88de31bcc37849038d860f62480c477093523fe16a80cd05f923d636588f50c2d1c0e38f87028d63192c35848fd8e5e1cb247dc5fb0b8d1c7638f871c91f31bfc38c40ab830202ac08148f789ce184a47ac64b0e6923ce23b849891e31ccc356c71f0d5923be10885428d4f192c35348ed88ee1252475c58d0a3523a6063847b091522a60dc80848e2b0ed445445a78e2a169a473c2b5034a0fc2472c13706a1238e06f83008cbf176c2a185a5061d190603886410cbd23860f582e691bf07dc17348dd835206f404248db8c961c92454c33907720ad40428055115123660f882e6916311c428d46438c8616a445885830b5e1d644328849083e1252321c5df0c8522f61bf833307d5190e45885830eb22194424841f0b0e189432188bd0c1a16341bf838306f2114c46c880f078e11f4264849f0156050246cc305079205f40c1851b099221a423c869e91af128c43448d58bb6148c0f682110a6a234e2a186f50dff1cbc37f48d18bb60a8c10883d7119f0c2c466c6c30d531cbc35448cb800e23260088202918f0f6c38e88bf8e3e1b1a032c151029a0194097812d1167000c03886370e52195a321c6250c861fda31dc0030c7318ec31c4643916622c42c1886d0c86203c15f88bd0c1a22fc1ab886b05ce148c462c53511871a8c460c7130df522f64328849116a22dc434869f8946219a321c8b10b0621b42e988b30b0e1d6443283b5077e0f1c41b8825010a0b041ac88bd0e36190c34f82e7117f1f7c0fb886a917b219442485eb0c6621a445a84710a2d22ee15f82e89173192c36548b789ae114a459c8b10b0622cc43648b589a6114a459c55d10d522c62ef8620915f01d403b83c8915b1024455c003089a18e438b86e09153097412f81cf045d191632286a0914f11c415b8598914b1c6c451c72b0d3d22862fe8452913f06cc0d18084913b15742b5886d04421f0a44dc5730442097244cc1d104d9) (q (ReplayFast.packedGroup 6 0x1b8e42680168d83212c00b445188a2005a1fec3fd002d0ffe1ff801687f70fec00b44018802005a340c6c10d0119a636086688ca71b0432940718dd601c2001c6eb000518f6386863c8cfb1c5c33e46658e2e199236cc7170db11b7639489d48c6f1ca431b46d18e521b4235dc7290d75195639386548d9b1c9c373468b8d9a1a2a34bc6cd0d2d1ad639586b48cf31bcc36e46598e26196232ec7130e09073639781cc88af1b9422b46598dc6115a0e6c679039901c632e80708cab1954038463f8cb201c2001c63f000518f631e800280cb0d8c03249938662264a51aca9d155124162ec8904889b117c22649b58ba228d24a1c081136923461ad88d0927f250c49f48d58ac2235230dc5e30c3525ae16b896a925b174c49648e78672239a548c57715212a6e2ee8a9a95db06ec4924a6388f2298a575c55d13e9278616389e092970cb44a5489d8ad2227210bc03b042d085601d82148b03117c2c0457f88be15fa276c45d09d910361fa840c881f0fd4207404d806e0132025c0370095106e01e841a883300f420c40ef807203ba549c5c9120d2a062b98a928c570efc315428f88ce0a3a4fcc5c913f123fe2e688fe80bf00fc02f405d807e0172239c46108e5040e0208102845b010c116422b808608aa117c043045d1406232850088270fec209452f880214ba2c5c4670b15107e1fe841e943b00fc540415582aa287230cc4650c3102ae02080aa95d3148c2a14ae7876a0fc2572c4f50a312b8e2f1841d0a9d196e32d807093e7000c4f986628c5717842ff862a8c6f18dc00146b78d9a1ada570c34705ce1a74359c72f0d65254e04d89528dbf16ec2a846998b4a14d2326c4e70c9919b62d282ea8b4f1cbc2d34639800618e4336444d889a15fc36f87290e1119de34c870d0ced26de16b87d9065e0c142f380fb136d2b7e2f38101063d2b762df8624897b12f425c862495b703ec24b48a19052228256cc77503e21e3a56bc3b506452b4e2ae8840957f0dcc5698abe83b307642e34ad5875e189a569c5ff075e0dcc15888b7026e0d341a882dd04d919d633a807091af129c46b4ad18ad21f0a33ac6550e4e19d2567c07700ea0f3a566c0f909ee125a24ec46508c2147224bc4970b6e1272565c5e3083a1272505c0470241196e386865a86a7160c5058a88869b0d4c2df834c949b17445264ac9894612ac3c64ac783c60962562c1f10fd12b0e15f8302958312f425f835095532aa4229441587f6105255fc3af07dd2af62b885830b312aee19c83f2938327043124993863e0c7407b89929573061c0424ab7897612e424a4a3d8ba228f247bc57b11ed2ad61d983b101092ace1b9879a9563119c23288130f8e21fc313838706052abe0fb81eb0f992ab615f88e0955716f4310498b8bbe262a554c3fb07fa10da553c7410ade1d62552c5df09ea189428e8621053222a24a4c2b312912a8e1e283c701092a86236851c953f03ec093493d80b624f2314c1f70f1d189e31485b30c4d2a7623384610b312a6e10f85890aa12a66075849891431d4404248238bfe208c4504a9781d6139c24c4a958bce171a09dc13b02bd2a4e2d485ad043e16142a84a91856e2a3e02c825c8c6b1c9c31a80028da71c5c3694a8d85020c2a545c05b04b9194638b8650951317742c1854e950f177429685c6950b16f41ff85af0c1a12ec2294957865a255a541c49b093a11f42804a81812a009408d805c94ff02ec4454a7d86fe29ee19982f894f31ecc1b3884494ef211453ac3650fd929ce23b848c94e323341ed4a6f84120c92536c5230ac22884524853494d70b041ac82e894d30afc1874a6789c6122a532c0b506c20ba2531c4d709912546190831f052a2542530c5cd091a171418044918b9a0bfc2e2848c891312242d7849094bf07c44b24a5d880a291a52dc0eb09ce127a52cc1f11129195e32b807094af0dfc52ac0d905f9294e06f82fc8e4306140a246898e421a22528c0fb0249191e3238688917f088418e471f917e08fa343c71f0d0d22fe45f8686949f03fc1904a4b86ba292a526c5d510391b86370844c9497064c1ed4a498dee1a12523c5230a6529162de85b3148703ec24d4a41841208e251fc0fb063d28f62e98896947703ec198831e9473256c4fb4a37822a0952489c5f710c2220c4894a358ba6175444b881d146703ec4b74a3184320c72517c35b07b128b61048544873708341cd830a945715ac44a4a2986be289e16088e09153069c4544a2581f60c82181c5db04220c2a17cc2f90b620c0a511c03900760c3a510c561042208e2482c2bf06ca24122b3c2110ace08ea50fc7a9114b229417349f989ae27e2103c2d707520d42100c2010012081a50ec0a9097e050a35fc1b705660ce41f843a780e20e9c32d870d0d7d286e04d8084817f000c05f86350e4e19824fcc479091d22d61bf860c8f5322d43d489f8943313d43104a0d89ee282607c84988f5322d450687ad0f521e8c504841d0bc6114c50bc4ef08fa1252507c479090d1cb6174872d0e5e1a72506c8b5141a1e9425184b10f561dcc5078a08942b035c2464a0f88ee156c3d1873d083a178c4b780f51422005c29685550436283a509c56b0f5d284602984110879283e3d7856b0f29283645a85690f5d282e2dd862294131ec42ae87ae93f31ebc2b487a4916b22d42e785d10ba6) (ReplayFast.packedGroup 6 0x17aa5fec303042216942a14bfb857e0b9a5fcc20d041622ca5fbc403090d2fd635486ff061e1514075841709352fce492851d097228d21a9c58306a62a242ab852d052a08aa5f8c0df12152fbe368830e97d70afc45c86a70d622fac1ec4bed83ee1f5a5f5c30b04660b9a5f4c6f717bd1a6634c82e695bb05ec0bf8adc97cf0094018825a97cb00a401a825a97c71264190829503160f2a5f0c5c10b6a290a5efc4030a652b7656e831e97bb0b642f2822706492f6e23b85c909ba2e5a5ecc49b092a0624053810297af125c24d8a830b8a062c56f4bd38bde2f4a5eac477090d2f4e2f8890e97a3034417e4bcf81d6125a5e6c0d7091a00a40924bcb89ae122a50ac411142927d60f889f491b30afc46c4bc98bf2135c3064b5f90522ef45af4bc783620acc1f94bc586fe2d125afcb5f0c192f0e2698afe9483191c5204bbd90522ef25e0c6c707ad2efe0ff81fd12452ef626b8afe977703ac273884c8e3f1c7c1f04bb98b8a122a5dbc393176b06441ed4bb3824e04940d580e897630a5414b8622975b0a445d64baf83f60baa5d5c5d901762eaa5d6c1d704d9253e15b894e97570d9c1ca88d097530afc1ca830c974f00c4072499785ae265a5d2c4e7031a14625d1c17b02052e862358440973f18bc5cec98905d12e6e26f80d3091528362e285b914192e6632e86ae972f121c245803308252e2e19780fb171624825cac5d5072a18bc1868b938b4618525c8c2cf06560c825c7c5e701f624025c6c2d905b60fea5c5c32f0376015c55a83f08da30b241658636885310a400f84b10946013420686d10c9d2e260f68a6c970f13d44764b85842208f25c1c29704552e0607f847f12dd2dfe2e88b7a96fb019c0b24b7b912224944374525883a21a21c6c525164d05a61c6816907b51a3634687090afd05a60b4834687370b1c1cd4b798e761e8448742a185420e5c1ec4b778ae22dd62f2852d044e15425b9c2c706052dc61ce861496df12cc4334a2394461d2a5b4c87910ae1d9c4874b6196c22da25b6c3b513912da63e484ab0ee92cfe59f88b58b9622d24ebc5e313ad2ce619383f316720fb25b0cb610f1612cc2588867124a22125b2c4e70c2d1d76439875c96c312ac5b3877d16ca2da42e885eb0e4a22e43538b6106fe2d343bf4b698efa2d942e885eb0e4a1a9c5b48b6b8c1a2c062fc878900162c025b4c5cb16c12d965b2879296cf15ac3c74b6595ca2b225b1c59d0bd52d863bc8a290eed2d7e2fc8afe96bb17e45864b5b8bf22c4e43d801500162c4a5acc46b0a352d5e51787d296ab17543f74b53874a0e8c32b4b51859e0c9c17d4b4f89561df2537c38714dd2c063c485f916012d36517877696970b041ac834696930d7406dc19707b5007611c801d0479032606480db0e5528be1c78a2e968f0dfc1c1879e968b0b3c19382fc96870e0c3cb4b4187fe10042e3467b8c6e19ea1c5c2a107160f620b6c16d02de185a1d0c5f309d60e8259fc5f916771f1c59d4b3186b22cc259ec38f0c2d2cee005801500261baa59cc3b3116d085e33e821687430e8430b4b378a6a08e429082090aa12cd649882e68ebb002c3ae4a4b871e292a599c3830c192c3641d8b0c966329ac1c78b2e958b07ac5624b2f92620f6a58fcb1f09352cb632e86a292ff07ac4bf4b2b872e0e6431f4b2990522bfa587c7fb161d2c9e0f68534964b06640c987ac9647204c00a800b00261ca2590c6f70a692c7e080850109292c7614a822c93eb15844fa4b1b880a14da58cc5db042215842918544962f07542e34aff80162bfa295c183031613220e6c2650a56073258ac2a500c609ea335c7e3001619aa589c0130e092c463fd860d0bf22c3e00a801300161c5a586c0150026002c3934b0b8d8a228c4704b09816e0ba2583c0eb13c12c1624b8499008a11f423f801507fd1a46001869104d119ae00980150dcd04ce099866b01dd2c0e2e08494945f0a8c5174b01802a004c3954aff802a004c491475d802a1d7257ec26311652bee57c879706b61e7257cc35d06d21f5a57bc1ed047d2bd62ec830a95e722342b587ca95e31f143df88b295df214c43a87631165092e104830f01d60484125812295532194256887694c7205c258877a93ab12c44484943802e12c439548d1857e1e8c174886191461aaa42ec601099121663c984b310dd215642a878d096621a242ac4b110a312b43c2484d892e12642f1841e90970b7c16e8450813f015c237809e90930b0c162863a906b174451e82270de51d86300876106a1203616b83bf0feb17fc1a747dd8b62171424747c18f2a07c43d747a3857e0c323c1c2bf0615154e2a985b50aad1d8609f84508ebb004c39e4715876e1c523adc07b12851d5616388d0802f1d9400b472b8e721caa394c74d0e511c9e3a987268e2f1d2438b473d8ec22142389c76d0e251c3639e870c8e0b1da438246f38ee21bca375c7410dd51b9e3a286e68dcb1d64372472f8bf2298a229c75d08a51b063ad86c087fb01141fe441f88c6107a371c75d0dc5106e22d841a8833116c20c441b87ee106a20cc3f70831114e3aa8452802b0054229400b8016114a009c01308a5005e42a80168e571e0c00b4729901a005a393c835002d1c5e3fa80168e27217400b470d8f46005a382c859002d1bce43080168dd71f0400b46e78fba005a372c849002d))) (q (q (ReplayFast.packedGroup 6 0xf4e02c825e84ff066c1e98345039209fc4594aab89e217f43124aa585b2089c1904a4f80be049a50dc123004a049a4efc549083d261e004822c92ef00a420a495585b20ff249bc0bb016a1e2a450c2db149d0c6e4aa831a9047172c599475182f2286a2abc5e30aea155a391c08101060f3a31cc46308ca119c2ef8aab093d14c616a8335126d10ae1b1834685c3114c009801507fe0ff4298424b802a004c005845305c22d02025c8290ea2012c40f824b12ee20b4215862d122620cc15a84ad096220943be857710461c5435f88e70bbe188c2c388a0885710ac125804b103e1c8c3be8339130e175431c8806930f261c2f587250d4e277c4c385eb0e361bdc2d28bed0a691c8e4bb872286470ce415982ad156a021407b832294b717ac38d89fb8dee07dc57549df97da0b9a4c3c977105a092c025881f028e20a43a8855b0ad215744128831056a262c40384b10efa0ce402d898704ba1a74104821f0d521e0c1c386bf11ce02124c5c2b5065a08842f2889b1522016c55a83f1064605ec0e046398b9e174c2e888311066088407d8ad6826b18e409a4987856a0ce402d825f1136078c5fd880690472af42c1846f104525de125804b103e0ad4025881f12ee262c12588290ea227ec4188523130e1df419c81bb13be0fc43eb8357070e07dc590882b0176129c412805b1716049c40380eb11a1261e4c584ab105610ac23b8bed130d07a62ee81e893f720a43a8857315fe134c4fd88dd037616143be8c09096620924fdc4ef0a31262e025881f0496262c2f4897710521d444fd85ea9317092c025881f10521d444c589fb8ab615a42ae8825106211ac15a8c090b0a2bfc46e84d30a3d262e38d86f70e4a1a9c3eb836b03ee1a62125c7bb0ad607c4125877d096220b40a382e3096612ac412882b0b9213742158477130e122c2438523082220c407180a712dd25de2ea85d1100e20cc4898b6c84971eec1258825094e20ac2568bdb1059092e025881f10521d44125882d12ee18b441989751062148c0f8856b094620ac2e4842b08ee2ef449149758bee300c2ee8975116e0edc4fd4977849620b42b58977131519b6243848b080602bc3368536931717ac5ff84a31062308441549778ad607c438d86f7085624f660d853488570dac3eb424b8096207c4148bc315d907a62c483b70c45012e414875116be092c41584a3105a012c3178833122611ac2558aa50ef9012e125882b127a20c42e9855d0176012c1b3874f1042209c2f587250d4e0bbc17481f103d207ec15e82bf0f7610ac403838709561df42f38a3a927b092c41580bb16be0d9c49e87bb0ad607c417788a30e36128c255882d0efa10744bb89830bd6201c2e880fb131620ca49ec24b10562d3c5af805b0aea092c41584a3127a20b24bbc62f182924f620e892884972fb412548c5866225da215c5d30bd61c9445c836708560f62327c20904b1092e025864f118a193c5af804b028e1574418824b0efa2e7c391c4b11059092e2ae88310ad61eec2ad86a31182016c391824b127a308c416493d8d3a23f4354893d083a11bc5c788a1100e087c52d424b80b61a743548751184e201c15f824b018e035c4af821b01f2186a613c33101ee049a610c5d5180a201a391c55d10621c8c6104c258662226a610c56b0f76016c2ae88310ab63084611cba1080614e2610c3d1105a070c237893c8e4705fc20e85e311d9092e3a8882900b61c8c40385d50242092c075830d072a20cc2c185dd0aaf10742ab4c1f825205ec09247238662088412e8129024a05ec4a7464f96be012c1b3814705c620a43a882e705de0af415f80af016a201c3be864f0ab615ac2ae87bb10620cc4110805b0bca0c8412e80f7129d193e2cf864f105a18cc33cc6790bd5193e2cf87230c9d2d7e0258367104a15a45f684a7095a20ac4168b2188ee261a327c5eb0e361bdc29b84030c9d261e2e484dd1247122c24380af0806261a391c3d10c5e0e142e484dd1226183233ccb210e35193e26e84888a6313d42ef84948857174c1b385eb0e321c9437f88b90d4e0f6c0c78195085618fc31d8849182110ae14282810a85106e11085e506620c72025c3670e9e20842d2859d0a46149c4188b5f124620942b48c1f183617ac392872311721a9c33c82e905ce02c405a80b90a6218dc36b864f0836012c0ca808b07c1106e20d842a983f18cc3178913105a20cc60bc5830bba2862491c523106215c429188310a420d9c60b882d0c66306c3dd84a3096220ac3be85e3083a15544808a11043603d44914c1d8bba25d260dc59d0b4a15ac0f88c19914a17aa60bc523173e20c260ac8291066244c2c185dd0c4213c457f4b9f9052305249ec4b1127a1df25afc52310622e7c1e8814705c620944148b5f1056128c4168c158bc6107450b8afe96bf17241c28b5e973f11a42ce85a506ce15a425384ad105620b423b85c909ba145c24584f5015e2e7c4194c1383d207ec4248637182302c41744c0f85ce169429b4c0d83d218ea5cac1f10a7506860d881a094b7178c2a985550af6160c2e088330c5e0e545ca8a5b0b35302e2e48b5e8343068404248238bba208c4cd8622981311ac2cc4c07933a1fc24fdcabd180627ea55dc1ad15752b761da85e107da0fac56e828e980b10745c74c038b061774600c6210316188a5ffc5d30aca) (ReplayFast.packedGroup 6 0x2bac3178972815320ec2fd85230ba615740ee87fb05a2172c1aa834903fe1b8c05482fd049e094c54e43498b96020418081550c1907760fb83650a6a1bf437b86a70e362fec2f588130c5e20344414103889e020c130866b162609bc1368bad002207740e881df02061be43e38c8b10fe11942338c8706ea0d2441d86270c5e220a643c5fb08ce321c41d862f0c66220c50c8876990f00442fd844f01021184232846718f22b543fd888303ee18b457588770dfa31ec35389fd02860dac1038bfb10251be623184670df2323443f46f983da1be4643883b05461194233862f110629b43158812990f07b42fd8463089e0204230846508ce2b544418aeb0c5a1bd443b86a918f6050c1a88207070e204c10882bb979e0c22081c103190d01e6041807908c2119c15d8598990f1f1c0f68c8f192221fa37cc35706ea0de441d87fb13ea1be46434c918f8e2bac37b871b17fd323e2318467191b178c2ac4103820621fc645c57318a5040e081855b0aee219434a87fb0b960de417d833714b712cc3c446958ba6296a31cc97315d509de34a827682071184233891b002217ec04180810ba615742f5871b0dee2bac0fb87fb0b960de417d830106520cdc0818c8b06a218e41e64c8b889e02040a180df15fd322643984ab0f11321e15181eb04ed3216232846715a92bfe43984a715fe2192641c1f113ea320646189f698ff07c44f489f498fb136c00a4c7b836a138428d4c798666172c4a24c3b8412233a5e3c373178e256461d4c77900215ac3db4c75926222ea48cc91914410c4644981f110050c26188859f06112f762f2822717ba044c18e4c738f9215ac4434c718dee27d2637c5a50b3a0c2a54bca970c2d085e10b8b2a98db1bdc4b148a594ca0afc4524c6b8bf631a62e4890898c7057c0b1809100cd2db61ce8af495c30b4417e4ab989ae2c8a4e7c36707c20f6c17782e705522cac472c0b910911fd61d787f4800f001c0da81ad14c50a362df8b5e800f0a343a6881311ca057c003881d157e201c40e87d5051a244c5918ab90c1a206426287ef0b5207dc4e782c10c420b9c2c186a31036268e4608aea91cb02bc3ea828d0e9a204c40c8b230bf22ae430687ef0b9207dc40a8007103a2afc4e782ef0d462304575881b12ea024e253880e800f0a3459185f90c1a172440a800705720fbc3078acf027a0584049851f098f128c40b40078faa0a343a68813098e02bc4728807000e0e1c4cd881d0be6206459185f915721fbc4e782c103ee0bac34e86b3068e04ac5704007851a1d3440983ef116e001c0048b2300ce04e40b0400790261d3445b84c7051a001c394802b18d20582003c4c7051a001c05489a291cb1d3440989590e9a204c2fd83ef16da22dc16e88e495c305840158066898f0a340af812b02ca1f543a6881300ce001c63588b707de0e1c4cd8959103a201c0a28c630be6131c55c88190fde07dc1608ae098d70a340af8c6982722c8a633c3f307da0ae44cd4c658c0204f41a84c6386ae318c4e78b230fde17e426d88b498c700245b6c5fb1646136c09e860d0b622db41a84ab9916a0a3626d8b22812f00fc1f983ed051a025c55c413b818a0ddc0d7813a98c322541ca8818852730d418e81e105260f2a0f2c1ef03ca18ea0f4c5dd0aa6153c2dd852d12c207a41154653809a194c36d4c5f865e0c7a33ac67503392f063438bc098bb27b41814af78ada2bda62dc8c113e92cb62b08b2c98b31ac437e4ba98bb22ea2628c35503163142596c5230bb6084452f8b2d0a89315e09e816290bb04f442e4c3f8b5a30fa09fc00d027d2a4e23b8a9298ab010c022855298a7118c233855291ef178c47b4b2196662c825fcc03b17f12ff62ed8bfc973f0cb45cf4c3f8b8230fa5e1c5cd1785310e1968c4286a717741a94b798f4e2de258fc5e7163d2bc639f8af092a330ac4a84a658baa17aa52ec2c114c9073616681cc827f180409f455f8abe297257fcaff0ce530a62f08c289433177c50c4a438bce290a41ac83514991d6e03a875a9143179c4504c378bce30da064c0d10191277e02189de883f011420f4c459106002c6224c5185260f3253cc1bb035e29e2627c0a7024d313612f828b045d312e06a81ff05fd299e0698a669893006c05f4a7194e21e0a623c1f70fd93116441801500261bca5cdc5b70b522e6a5dec5230abe14d23b0c18b0982140216fc3ab11320d5209fc13f05be00440038761177a0d52620c2b307a52e7e2ba85e5044210745cf855505660ab46204b9f844215d435085c30b6a08842ba8b9e988730ec5e38ab49883170c55a8adf010930fe243848b0066029c2004c3d8b8a125261dc3eb07da0ab40d04c398a5a086c2a84c3788fe03fc24f4c358642061c18e458b8b161662619c5ff077e188a618c47b185e171417f4c2f83fa07fc1ff4c2d88261232615c04100860c82614c21d078a0c72611c257004e0972518c2d9146130861108320973f2e7c18e825d00b22ad247bc41d15c623dc24a40fd81fa25e260ac1fd03fe1bca4a2c2d312892fb62fd82d106f20d4221dc41508750df61be8b449787122c24380cd07f52ef6149826c973f00fc021825c97170ea41f54b6d875609b41aa4b5f876e2d3e2c386229667119c2328620964302144cd83f102fe189257fc46108c625dc21b4aed86f20bea56bc05b04bd)) (q (ReplayFast.packedGroup 6 0x1d42191c07906450b8603c82e0849701e41254a9d80f2310a4c5c07913152a1603c8bd6834301e40d0497580f225d24a7c079129d2a0e03c8b38801701e4005401380f2004a52dc0791609005603c801494a701e455a495380f2254a524c0791545273603c89cc933701e44cd4a3f80f22afa4c9c0791325254603c8950947701e454149e980f22a1245bc079116d22a603c88a891bb01e446e498f80f2263a4acc07912b11c5603c8714810b01e4042489f80f2227a4d1c479188925ce26d866a82bb05740b284bf0289257630c8498920b12a4437490389a627f2472c37b18d5238e24380330915233e1b287d4917b130c2e348b38b3a167c243848b015e100c4ae43139026107448083130aa9220e23e885c90ff107443dc57108d610da43bc48b00662e32439c59f166a0f82432c4e309ae27f241dc59d0a6920361c7880c90530b5c19048138a5a170420e896f11da2c7c02084b9187d20361ac83da8ff70d6c3f14673870619ca3f1c38907b11f1e2f382d714751b6636c84188f130dac45d4723838e22ca37cc5cd11c50b7e16f83508dc70cd452a469591ca0bba339c5cb01a2118231cca490475184623d83fe8c07035417c44678b9a294a232c71d0bd5118e0f582ee88c30b3c19582fc889f179c51f437d87122d2206dc36701b50aee1bc82fc84a70134328863e849b2c0c2ac4247833619020f4c2110611042e1638b6c8207037c2e6837c8153172c1bf8b51174e2d12040c5cd168901e603c808110f602a441d87e303da21ec2ad846308ce0a8c085810310ee18cc2f586390e4a1c6c43f868b0dee08e459382090a4215642ee85e50575040e151846108ca040c43284a7049a21ca081c10b08c211942b8887f0a2e29b431c8603102618bc081410b8b9e174445e8882815321ec03c8081089e1184232866b021602a443f857110ca129c439824d155102a605488830ba207b423084650c7218b443b8517048e1374644410b90f607b42ad8231102617540f488830ce6094c432857110fe0844575863911aa1bd437e86110d521a2c12383090476042c3c44253894e094c43946738baa07b443b862d0c7221fc2b88aa88577178c15d425389ba094a15dc883102617540f6846308ca21fc1088aeb0c72235437a86110d520aea0f4c8bd0bba21fc0f485d798b22baa129c46108ca145a0f4c813190a2ac416388288153119423380a880f3020403c825310f611842338599053a1f8c0f681e90bae21fa0f4c87b0fc607b42b5823108c6119c0f48c53110608242e882390d1217aa2ebc87b093b174c31c425390f615ac23084670b320a743f181ed093a21fc57586fd0d1608fc12980470ce62aa224ec23108c6119c0f488830c5a21dc129c46108ca2bfc126c4dd0a2d01e6040823100f1091e0dd849c83bb07c411d41038e46220a054c3b50c4d020e050830e81031f1c12987e3020611842338083010220ec15a859910f6156c2b98577048a21fc054882903ba1fec0fb82c106be25ca0eec5cb06fe0bec2df81dc8103094c081887b07a2020c3f180810bae1a543fd4083849a091c54e40818106020423284671106244c45e86270e4617741e480a910fd1a560fb82090ba218bc31c887f0ae6088454e8813053a24122ebc44f0b961a5454e85d704820d5c1ad82fb05a22ca234ac5cb07a2118c23285730aee091443f886501521a5440982cf04320bfc37c8c370dc51be607080d510e612a43c445d7953a0a7412085d7117a1be4231808308ce170c16782d30a9e08ba37cc8830c5e17442e583d10412020c04082fb05fe0de441483cb071e1be44098219063e029c37180e115fd1be616388ce8baf090414e85cb07a20824041808108ca119c2dc85cf05f60de441485e710260f241c482c70c4e0c2c44186a90c5e240a1a4c2bf072a2bd2129c7e3191621fc081844f162602a412983490d2a204a1a4c6f91052094c41d8c8b10fe20342eb83490ff525ce173891b93461a8a45ec5f71665175e2e58329059e0bf44a282fb064200c42eb480d8b7216a42e785e1110618bc31c81e303ee1fec19482fa8c73157431c46f99052094c41d8c8b10fe020c040860506921fec34a881306520b3c37c87238bc22cca37cc3cb0bce0c7234ac55d105220ec1ad8083010211942338305058e0e241e48627110617cc3178a650e321c9438d86b311721bdc1a2862b87b209cc57543498a4607dc2ae8c810a69094e4148c8b10fe148c230846712360ad42ad857704a60d5c1bf87fb058207dc12742539052094c2e583490ff5094e414852303ba16fc2d985f70c56094c3fd462b98f20ccc45e82fb05fa1c8c0ff83210baf029c37141dd90ca20a41a487fb117a07742dc82cf16661c8a1a4c52304a70b040fb835f049f27a429a41dd98f20ccc17d81ff0dc614c452d40a9810217ec12781dd0ff60b442e58355015222d4199815505f902a62fd81dd0ff60b441aa834903fa02a20eec1f70bf6148c227846108ca119c2ae85350dfa1a9c0ee883b12362b542bb888310ca1a54316887718f627f4129860d09ba129c43942538bf616c42e4834f10e60ea405d89651025077629181f70aba14d437e86a706ca2fec0ee8812849f148c231846106ae0dd41bc883b0ff607dc0ee881317f61a8c46085390a6a2ef4201855b086e21920eec46508ce18ac44185d70aba) (ReplayFast.packedGroup 6 0x22cc25485d506ae29e4543881715be2b96251881495bf26fc59c879a950f0ed41978aff15b929e645984a90baa02642e7877b076a04060808a5b8016005464b49b589ea03ec46d85bd182d131e2fe80148953131c25488b30baa173c2fb84f50c4216244da804101f622a45728a0d89a62c8a4dac4f511b611f40058a5a849f15ac12744c7898e21040f8856b0baa202425488b3136a27ac2018a0d107a101456f8836941b17dc23b8b8f0b92123406b80c707fa255454349b5898e20fc25489b5136f128c41e49b58baa20244df879f18aa0dac4db44c7936a12a42ea84c7046222cc50684a315e622340f889eb080a21a42928a7895bf107453ccbe1151128361b284a30fcd26d62548231116617542cf8a79141a206440a881703e226fc31982e718d619140cb86c71369283645985cf01f62834442847709322afe27d8c7a941b08c42cf8633157e28346358197095a22cc2cf886b03e230741738387165d28360a384ad14192afe459859d0b3e10745c78be1173e093c4434a798baa0d943ea84a911660d9453c8ba7192529e64df87e4941b219c4df87a4936b2afc1ed487f83560482254c8b301320b8c4da84a9178e1e2a254c099136a16743c7856b04622b6450686fd0a6e100c254887f0f0926d604c89b514eb2b243c54a0d813217543bd877f11661a9c4fb8ba70ef926d604c85d50ef6253645985cf08ee253442a80ff0b0610745bb88ed0e5613ec005494d92de2152459c5d10132173c5268793116629d43e848b39166174404c8793149a03ec3b885cf195a22a453c8229112a15ac0f889eb08062534445840510de26d420e85c10b8a156414c8324929b293407d85cf08ee126428a8489023a035c65348b3949a174404c879311660cbc07d8771024e25343e88ca300aa294a4a6c5d101321e4c52688b3065e03ec50d8123194e222c0578127008e1dc42cf8b7f141a22542b581f105d61a8c32388c1047612a4104886f129a29ba506c32f0766283456f4ca7949a03ec2e78b8f018e255441a832096ff174404c8793149a03ec2e7832f11222a1420e8ca89167174404c8793149a173c53a88b30fa129d607d8771066208842b9883b194d22ce2e8889503e215ac656884501321e4c52680fb1166222c5bf840514ea27aa5bfc5030ba229344378b7f0ae22e0430d84d3001620d2656c5d1195a2242652c57310763292656c5d1195a32be251888a995b174404c8793149a32ae23b8a33195312b44374ca791420c8416c86f2994b2a144aa832099470cc4110831a957b11bc55e4ca181ee25e2080c5fd0201327e27f808486470884191825c993b06dc0d28084993700a4616499781f6265a64cc5fd09f6188264bc0130e5530363ab884710c621ac606863e85c3002c1704c9580a2226e4a7889a954322a45504c09844e15525f3c1f70eed264e6158a4913252dbe03b81c293d716742cf89ea963730ac524831d063e08a407b808484ff064413f4a6f80ae021251ac4db188921ce1b3819710e520ee028833104420c6c1908a6317ce254c08f456d80a2286c09289530062095211bc3d914de08da254c59d0ada2c6a080c4fb0c49026625485d3192212a42e985d51036026451e84f51076173c23b88ed1652126420f81010aee11ac4a7851709a228d2482c577181112a604c85cf120a2dbc2ea88150952203c20e8a1716452dbe4828a4d05c604145e380988dbf160c36f4a0789562dba36fc5730dbe2862482c0990b9e281c2e889130ba202642e789050ba21dc404c85cf09ba172423b887717aa238c29683fb17022e5a482c88b120a107450b8c4498ab3154649c36706b21e72648c4ab11112b762fb8adc991f20fc1b287e6991b0d943f54c8b8442160c2ab4c89907a0d644154c55903e0d843cf4a9d87022a7259cc36b0fa9298e2e182210aaa308c4aa49d580162d0204cc5d3167204142ea8a63107627542b9858318aa0b8c2e7822116ea15442dd8b050c420adc27d85990132002c643c20504b1321655c848a99030efc16b832498fb100c4fc4813843a0212350c8130d41255616d8954916713742e48477116521de26e84770b8e21dc5ea4c7b8026002c00a801698d71f0450f4c678ade15ac4354c5988a6314e009801507f525862c189609887189427d8c3780260054005871297af0ed460e4b3589ae311241dc83b166a12ac08282e317ad26be16b89ae97af174c2e785f709ea18845eb8bc78b922f1a5ebc58311112f1e2fb84f508ee137454988db11c6183428c80a702ae038a5d6c0a701c520ee41d84b1095622125d3c3bf18392a262b88a88973f156c5444b6d882212224c0c0150dc920ee41d810510a920ee59a85cf1076260423b849509f62cea41dc5d310762ce6258888e9077175459a84770b92167c20e896f167212c444681f11166138c3d680b505d61a8c460883a9673156c2b58819183a160c18b8552966b17443e889d50ba22cd4255888a966b174423b85c909ba22540f8856b116527562e889d49667059c2804b298082011424d4b059492189431184ff1607161c0424add95ba258257fc04100860c6a484c91312112bd644884e10f652b5627d875c957f0e1c60e4ab58b061542127c1f1049d2abe5578ac50f6901e603c8c7c956301e45e3409780f2025a554c079173d252603c8948954701e4633475180f2)))) (q (q (q (ReplayFast.packedGroup 6 0x270c20f47178f82231c1dd871701ae2eca5dac35d17692ece2f380fb08ee09bc5f1831e8e2f231c29e87168f831f0446380d7018e0eec4e2c5fb0b920b5c2f380fb08ee20a46158b4103b626ca463cbb3138a0eec251882b0be60e3c46382cf0ce631ac43f8c07925a221a463c8c70ff92ece29e83bb15db0b5c2f380fb150a30ac58e8829063e107c00880090446073c1de808514de2ecc4fac5cb15d927161dd89f5138a0b3c32649f58f8218c425187c903de2ffa4e1c05312a91f061dd82d70c9b179c07d8125024602544a843bb87760cac3f987bd0c5a2ffc38d86f713ea21021ddc63109460cac1dd87c10226231c3fe87f101a617cc1c7879917ae179c23b86c30c9a1262463c0af0c62231c3dd87c91662034c0cb8794918f02bc3188bff08c71c943538a6b08c51f06251832b0a7a1f043fe871781f61c5a3e0c0fb094614f43e087170f911f061dd8631094614f45ff81ef0e2f17242f3890108ee107c24c848b091a12e4218850102fe04820f7c7250d4e22e438c86b30c6232240f743bb89460cac1dd87fd0f82044c06980d7018e1e6438b81970c6217242fd82d70bce11dc2e3849903b6077c30c832510020d541c3892d06ae231a3e0c0fb06560eec25187c10ff925fe1b48b2e8f8317242f384770932122c25c8b0e87770b5c31884a307761f243e0811301a6035c06387950dd6065c1b385e708ee25fc4d9c5fb0b92171a4bfc1db0f9a0c944968387118d1f0625183bb0f9203ec2e485e708ee122c24c84b916750eee25183bb0aca18c45ff87250d4e1a2c4bf88b9015e18c44d982ef03d61f040cb83db05d21f841f087db0e860b14603497f820a051c069884f0fca0d944bf43bb81f60eea4bfc2a303d6238411f82ef05860b1401b8c48877725fc318856517fe1c9445c868b07761a9c4e14a0b90ca1eaa4e1c631138525fe29e805e87770a8c0f5897f05230a4411f4237854607ac4bf823705230634505405f86f60b5c2fd89dd0bce017c51d8291008a0eea231c7d70cc2118a65aca290fb1261e154863e83af0b5c0eb429186f60a4243fc6310e321c9447e88b90c2e14241ed43bb877a0eec0428a6f10fd09be2e289551485078613781e092ff0d94597419f92fe203202fc0fb0bce107c5218a3b092e171403f8075033e1d840908325130e017a659c577129e2662658c94f04b92dbe0be8b6f079532b60fe81ff002d329e1ed83d9011e0a7c33a4c9f83fa07fc3824c9783fa07fc39e4c9583fe105213fc02306b20b041c785f30c621c6439286b311720d1c406827f07b1204e57f881306352cf62f98b3c99270de43dd4a558b9a2952635c5cb06ae0bf406c87ab06d21f9262ac60d1813136c63d4b1d85ae20a458e831e852317ec16b829093730f641ed82a90ce90e9e3f3838b8c5e0d941518b7f03d62cbc1508399047e0226044867482d317cc1608359101a0e2c0b48675071e023c1ec429193720a42107c72511721a9c34587ed0aca18cc1b282a314522dfc0f58b2f047206440cd820f074d075e0eb8290980f079450649b98bf6301c4dc4a6f807e29ba0ebc32503ae0d3a03cc37b00f2301e09e801497af065c5a483db176b31543f84adf95be2ed45e3c7d306d21e625dacb7f174f0d9c3cb4b9f89b6057a5bfc36516af0a8c1ec4291864a0d3c148822c967303ec5c84aa18e4a22e42e5846106f22a843f34b2f85460f8256fc3d907b60a8c0cb8796954b031406a8b40954328bc4164a878f3e0dac3ec4a0d85522caa504c18f032a18fa0f2c1e50d2927ae0f8888c939f0e645da46958d2a0b9a4e1c7970e861f6c3f08197155e273a4d9c367136507be3e48871109e1d7c41582c10be60e3c40689f714d60d1c1ec81ef04fd26d62f28aa4932b2d5c3f84661980e0d644e146358c6a198215dc5cb057525fe49889f692bb0a8c4bf48b38bca08a41dd832480f301e40af487386ce0bba36fc5cd05fe07fc61640ad85b611fc07f895d01590a4e1948221059e14b40fe8292862314b4604424f81be26f204cc5cf0132174c2ea824f147a1e4440d80fb0622223c27a8497083e13d407d84990b7a125c0228a0313920a645508a488623093c2e985d5103602643c880fb147a173c18883b5065e317c57f85bf0dbe255c4b046df8ba6093c2ea881b01321e4407d83110b9e28f41da8c5f065e0b642df831b16be08b2188c24f0ba6173c04c87910baa206c18884a90b3b0cc407d8b8f083e016c497812501ae25544ca87128623174c12783110953128c4444311849e174c3e782e30622210c12780990ba61e4431989bf0f6221cc15187ea849f175404c85cf1166093c254859d0ef61ee43a684f50b0615cc60b86df114e189c2de8295141202122cec5cf116612a42ce82210dbd1676254824f116602644da8774895322cc2ea85cf095216724b0c6bf0b3f327c312459d8b06326459144a9916617dc4b0859d1166173c07d84a90b3e0cc411088a10642170c2d885c505b228cc4a68a0d11660f1c4f584a306621cf40028c9493d7323c4428869111a10144f58a7983ee1f9a506c55b1569253607d8b8f179a0ff22cfc8b3049e173c2c18c991675167604c8a750132253213fc0a304fd12a660e88b2849f12a4459824f0baa0264543877b09ea06ec5068518849f17542ce859f14f22a1c1278818950f22cc5eb84a894f3) (ReplayFast.packedGroup 6 0x2b7a4e2c395057e26d43f349c385a20aea4dac36516162dfa4cac5ed0c2923ee09e8b9e90fb15542a781cf170515f616882c9060214840f1853685930b4447d401d8dfe1aa41ca8211060621f40f48bfd05920b2c0ba857d01de198c333801d0c6d2536009800b0dc924ce205853690fb1aa447e8c5c877715941ca83ba8f830e541c788068c2310144b143bb8e4a1a2c38c88fd0dfe1aa43188211060607a45fe8c6f0a8a0b2c4f6803908be15f41fb84eb01de198c33386d1003b196c154801c841f30b401a848c809f013c10787710776013c308820f112232a402d83310bce03ec5c787c112d2231a05fc023038e02fa107c611041e208619582cf01b21932107c04f100a013c308820f19562242107c04f0fa2013c44b804f060a2114448876f110218cc1078bfe8c23013c308888a8e2f07dc1774611809e033e251889081870b3c19880e9019e09fa027c0c30e2e013a074c05b00a200fc06c85cd05fe07f43088c2c809f179c027833101d2016c41040e981860b3c027833101d21794110876b10f909fe06c85cd024a0bfc625804103fa30bc1fd848c81d3179c02783310186033c19880fb0f8203a44b4827e819f031407981248187013c06787650776033c3ff883f009e030c3d6894d0b9224ca4a6c3670c5e1d94198888511ae02ec07d805b024e0634598882d0f8e0e1c4a983db0d8a1b1c451871d05de17ac0f1855b04bd24ce19885e701f61f0423b8969018e2532061c04f0bce030a497c71d1259231e49780d707f9033e02780cf0ea60eec463804e91f3172453348c78662179c074841f118e17244db48c78662179c07d805b12d2231c4db487d986a226a067c04f019e0cc42f2876b077708842f2833101f63292067c04f077616c42d485af0b920cc461580fb0f8203a424c831f0642107c0c5821d00b60214093809d01362652061c3310f82030c06743bb8bce0eea414c57707150eee0278331077603ec43e805b024e20a4104893312d2231c07484170c6223e24cac57704be1104018841491f312a4291855d0bd623e42a2482990522dbc18d43bb809e21f402d83310776033a4bec015168124ce027887d00b60cc407d8969118e23d62518886918f03ec23b892f129921f602783311043107c07440cf866203ec3e080e912d2033c1fe476b8082010c03d807d15fe20a41e543bb81e6030c092438b88de10fa074c0fb1509013e074804f111e1c5c027883f0c5e0e2c57985ea87171ffc41f862f0f961d8c4298875020a1c9445c86a70d160eec3f3883f0f961d8c43a8af307151d86245874f89ae2c3238bc32b059e179407d864d150a26d4231c0c504ff03541fe404f809e03a4421827f095a301441b431381a61724271848b08f22c3213fc04f136d02b645c86a70775017e1b281eb12fa2dfa027c0e9009e017c3e7827f0656031406a80ac84ff017c3db80e90f9e179402780af0c62128c3e480d301ae031c3ca86eb032e0b642968b310f7611dc4d9405f809e03a402f80c501aa036419584a3111202b62f280fb150a26d41fe405f809e02bc31880e90bce03ec05680d301ae031c480847704de0ff424c84e700be09fc18987a9176a2f5c36186c511fa228c30b89ed0be60ba43f843138c621c9418988b917ad09fe1c3838f17ba20c202fc631136614b440187b11126017c2b587250bd502b602780af0c6209fc39288b9015a118c4ca427f8c62128c38b40ad81d21c9425187fd1112017c3d5837b015a08de2568866809f013c07487cf09461f242568c050f8507be39286a704fd013e1de863103de013c074823701f6179c31884ad09461c5c4de8477180a1ea424c8825032e2ed427385f3071e23d41ed471798e617aa0f7c1ef077b0b3c195864c83df1c9435388b9009e18c40f78147032e2ed45eb83e1139e0a841c782a9104e1d3c41087f103ca18fa0f7c04f062626fc0f743138e4a1a9c3cc879d0f421cec3d3827f94d609fc4fb41ef809e128c0f787fc809f0b5c1de80e9009e1c5c31884a30bd608dc2f2855b05ae1934639831318cd1c5e392805f1006179407d84a30ffa240420e854b895a1fda02fc8b9032e18c4251836707b60e1c02f83a70bca0b5c07d8325120211dc2a589b2874f1a9c45c88710ebe213c1dd405f8d4e22e43b5885b10fa0eea027c05f009e1ea2056c41d148a02b211bc5eb035715ac449405f8e4a0b5c31880e9009e1ec43cc85e501f61e5c1b2805e82d3120423b85c91416122a056c0fb05ae28cc565861900f31d841a8405f8d1622e411b404f86f60b5c2fd89dd0bce03ec056805f147622cc022808503560484027807907f903a607487cb107e18bc0b4882d17fe1c9445c8a2f0fcd05a6074883f02d21f2c1d387ff0656036429e8aec82d318bc3e5876310a621d40828717105a05a43ff8bff0c5e2a820b4c62f17fe1c6439286b311721a9c1dd81688e2f1f2c16b83a70ffe0ef619582ba874f18bc2b2876310a621d40828bff0e4a22e4353868b074e0eee1b3822303cb07941628c1084470a8450483db141a0f82074c8c70e2e1ef41dd853d0bce03ec542841f01d2088c06c89b68447207c31687f317fe1c943538cb481d303ec2f387530a7a0b5c4148b1d063e00440048223077a02145378127035603a417184a3126503a64e280e8918f0eec29e87c18bce03ec542864d024a)) (q (ReplayFast.packedGroup 6 0x211c4e7885b125a215a0a6c631072a036c36186a9175203ac052847702d204140b38637007e016c331884d166603ba05fc2bf0e761e843d48a1f0e321c9435486a706922ea405f88ba826b02941b38365137e1e5a05fc0a1017d00860528169009e233c2e4863108ee26fc3cd8197095a203c02d8a1500420e641cb87c10faa04d439285eb081e031c39488190aba30bc40d41359022202c3a588b90d4e0f8415388190cae18fc6098694804312b4407863101b61b0c36286c711fa228c38e85eb0ab6103c05782e9004214144f640218c62036c36288a305d20b14161819716620bbc36486f10d8e1c74337880b0e960e8427484eb02a205340108134881f11dc2e48c84874318c42898469087e107440c892d103507be38b87d4833704a460f809b038504ce0288124814b2b7c0b4862d094620f41ca84ad10ce02942e58a9706ae0e0c1bc87ab105617cc5a4887f0d8623f430b84e7163a221c4968888814b05a425184ad10ce016c41e8adf072a21c4427875f0c5a04143fe81670f5604cc1ab837b014a20aa0b3c395020a051c0cb836701b629c436186c50d8e082435488a30e3a2ea45fd88bb14ca03ac05081e30046071c057855b024218dc12c8663013603bc0b381c28267128c3fe8169095a219c02d883d15be0e54438884f0ebe18b4082813310563224052c0a503de1a743618a6513ee20343f1855b03c6142414e864f11e104ce25187fd095a219c41e8adf072a21c4427875f0c5a05a409980eb0f461aac35786a90d5a228c36187330fca0d940cd8bfb176e0f6c1ec81f503ee09d4284850d0a1e0a7c30b864117a61b542078658826717ec3fe805b107a18b403c88890fca271460340a586b217cc15f83950d521acc47e8ba9068e0e8430b80a5096e04ca563c0bd175d2a5e19b894512721cf464b86029477172c19b8bd093bf117c22e859a938b0d942bb83950e321c9435488b90d4e0d241ec8bfb04120a7456348fb86f623ea4c4c33700a2312c12f8255154a15dc4ef4761866e031423f80f5024a016c42642bb866e172c1bc82d1128a0aec62580c50e51124e0cb824d86d20f6a0b4c1690fce05a441f862f049a1d843ff87cb009e205c1ca89890f5a282c363871d092526262e68a6708f231ea249caf314c90a461b288e0849b05a4082887510a61d8c02788170f9620fc442801d111e0934579883f0c5e17ac38c88fd0d520e544e788d6849b05a402788170f9620fc31783950ec21ffc12680d10f5a2bcc51d85ea849b05a4082887510a61d8c02788170f9620fc00e888f0c5e223457985eb0e321c9445c868b072a09343f382a303da0a441ef424d91fa1aa4075849304990076317856517fe1c64392868b00391d860b4883f0c5e1f2c02789c5102d08de35488fd152e1e8a0b4c2370b9205a423b89890fe603643b04bbb9776185a615c5e310852626615804f02d21ef43168989101130be2f18b6e93132a1c4c44c2d88ee17243b04989908215ac4c488d8985705a4189823683070d3c0c1835497af0b4c1fd4b6f8a5a0b7616e89b29617122c23c866a939f25bc20e8b0a82d308dc23b8bd70b9205a43db80d90916135c59d43cd89ae2c4a1ddc077079905a602782370b9211dc5eb8631020a2dbc1ca83bb02d2273c2f58c670ad631dc44980d90bc625bc20e848b01f223b426b8500939f065c4df85c908ee18c4392871b11721bdc5a48a0b07b60d5c4e780d9091a100c3f585e30fd21f5c2b5857c939f18c44e74169937e1e6406c816896df26fc318879b032e20642b58b6f0bd50eee31883ba982315ac2f54bd7846e11dc0278631137e2f5c3dc8795072a065c1b383db095a1b0c36387c30d521c745d480eb12de1f3c49687cc97af013c11b89bf18220e543188bd7032e0d9c5388beb07b61c9436288a317f608d42f54bd7809e08dc4df8bd7182318c43a5880b10221e6c05687250bd615ac40c4be397c600445224be38bf60b441bc8a4505f607540e885c7069e0d5423e81838306050a5eec5a306052f5e1ca8631057e26d43cb48f18be6042c4788616979f0dec2fd860d09b61d724dbc3830fa508de11b89b6976b08442b285470cbe105c5e74ae984222ba25d9c211021508de11b898497270a041428b9306151a6e038869b05552e7e1b380bb170731d41ed4237846e065c31684a318e617ac39288b912fe1f925b7c725117225fc3ea4237846e128c3d54b5780ea019a11bc2371309066e0cd82a707bd2a662dc8a98926724fc21ec035087918660f98932846f186456f84a3020a18b45ab80d1072a0e0c63988870bd61c6435488fd16de20ac2f989e10c2e03ac2738acb046d2dbe2f587190b960e54168830103c62dbc2738237163b23f43548b1c96df17ac38d86f70e3223f430b85a10a692d5e1dd888895330af42e28a9906192c7620e8acb161703ac1264619930a186456f4ae58ac22b0c29186ab11461bdc52f84850a6d186631684a318e62b942f543bb87762ffa126c5e306120c3410485a313da1854273857b049901e6565896f0c32171403c4aed96fe1fa2572c3950e4a22e43fe8b7f0fc92b7e0278ae4954b16e461e4aa189ae31ea522c2d10bf62a9415d4a3b8e4a22e450587e6941b0aa40ca83de94170a8c1b483d8848f02ec45d41918322091a01cc03900760c224eec35716ae2d0a4e7c7251172) (ReplayFast.packedGroup 6 0x179458d4a638b72298a2cec5e70b3920a602c882897a30cdc62542c98b960b224cbc32f132d24262e489089797010461f47a381321e8a3c1c0990f05198e2f38662838f140c0e34bc789ba2a82459c2d711652ede2ef8c98975f178464049af8bc226ba188c5e506212e461bf8c78913303244e1472386f21f4a162c0b3058a0ba21a7c67305ae17ec2e5837917da0cac230834f0e462bfc36a80d503a211440a1807f113128b60ca83e081131c6439286a911721a9c5d483db117628b45fd4037806e0222512c5e714492606009800b13012cce2fc89fc897f0e1c3e085fb17da183425f8b22963b2a1c5e348619586218446c4aef91822e5256fc5fb06f21834569c4d314b52a1e27084e894ef10dc4bbc977087d05be0b7867494eb0d14533c1cb042929061fa83f90a6528b60b580a080bf0a8c02f81eb070e0bbc18e8a410d45090610e82410b15287e2bb894f07a6087412b43d38aee253c1e9808493eb016c528429b804e04a2138c2710535217e02d8ba1192a016c2b9825f04b6253c60f80d510bd273e6268be4938b016c2bb8ba1192a26c62bb805b04b6097c145894f115203e40934987870a1832467c5cb104a0de449c89450dc9118e16785e701f61934467896908c50f761b4819507b924fe33985cb059e179c07d876b063e2e445f1829511520f2c09384f715b62466219851c919f0b3c2f380fb0c9a290c3b5896901aa03141ff43dd854e0f72464c577125122fe20b8a2c90ff1794110876b0ae621fa441c6f70a6521fe2f382cf186a22844a784eb04ad217e3a6821f043622a4627872890b701fc13646eb8dd617ec0e8834e90931e540ff870c901b148c2b08b268067179445f4025804a00cc5d047618f6a07f40ff86e68e470b3c07989390b520c7a126c7ad164a093236ac2d113e9141630783d10a09198e23f80ff09311966024856f047d195e2f383248c9f00c446480e48c6f073c101463185aa1b9a301c2cf06520bf22a4c56b0fd1143e30685fb0fad14362fc866a8a13136c44140c98b960e0c4a280c88a0b008456444eb83fa07fc39544e98bf626c2207c1f70f5d0d2626d8a5a846b008411a827f9592221211ac021038d079642482e6838f12c453a40a180461e8c05081c6817f036449c82f905fa1714169820f142a1bca027c337128a24e460a86030de50086010804f100a02fc06c81e4838b256c5fd40cf92320c0a027c04f004220744228891038a033c4458a77046a1ecc0cb85c90c661dc423b84ad10de016c50a83490c8a228c363871b07c2299414e855b03ca031c4af8999022609fa1a4c8bb015e079213fc96f112e24b444a42358042033c4df888a83cb059c62240cf8042033a0e3c3d907b61e0c04782810e45071601088451122013c05f8a770fa218cc40e888110be1dbc4df87b3032e07141c98391038e1c945158a64838f22e435383e103ca261a0e2c1970c66036c5f58a710d8a1c944518a65046a2fea05fc021195e2242052c2910fd900860108169038a1ffc05f80a4838b05a4207805b014a008441f862f009e205c13f8c8f0f5a071c2ad888d0aba13a444682e3072a1d8c43a82310fce07dc5fd869d0c8a1aa4363834907b20f6c104829d05020a9c0c782590c7e081433e81c5042913a606b841115421222207c02110d220fc0278817014a323c13f87ad038e15a444641c78c5e0afc1ca8a65114a1c6439286a911721a9c3d1834907b20f6c17480a1038e0a040c7808f01722bba13fc0d302ce31ea052c021110a20fc0278817072a05a4317840f0ffe0cdc052882d058e235c2bb805b09d21eb41ae827f127e205c052882d058e235c317888d0be6107444785230aba299438c871b0b4e1bdc241853289d30cdc2e580d1070624e425bccad05f1029619b85cb0149103e010840f009e205c15f8885107e18bc44684b70f5a02ec5d5836705d203ac34e88a30d521c6c1a48a650412156c2ae861b111d12de010883f009e205c1ca876310ea04140a387e706ca07dc5fd869d0c8a1aa436387a308d30f6c0b58ca6881f00841d0c8d711090e6616a80c505fd09fe0ff805104be096c14e8c3a829b24e400b40a586f20b444a289391896005a010c0a5029a00840cdc0d918590536010814d0fe5059e2e484791795053605289bf08ee013c010880902d218b40cd814d015e031c06b8727150e22ec256869d114620dc35488fd0e36016c2f5855b04fe0e7440f839904b6086c0b3439988ee075442082dd0aba30aa13fc9cf02cd066e0278021101218b405289bf08ee05340578113150e22ec25688a3106e1c6c4b785eb02cf2b4c421414d804230b405241358b9a30c2010c021014a05a405fc33701b2172423b89bf091a122c26b80bf026a05340b385b905a62a9424c8b2907f604540ff8a150336095420f854904bd059e19b80e904fd05360068760826b05fc28040bf866e03640948123007e014407480f517ad00860278169014a008409a86310fde0e5405f8799032e0f6c36186c708ee1aa447e871d095a1fdc4e78803125a200205fc021017e029209ac5c906ae04d406c833705fa17141688a6715f504d65e380bf8b92299c23c8b0e804302944df8477026a00841ca85c90c62120408284ad017e065c06d8a710d861b14363803b0d5223f4451871d17f622ec0e380af016202e424584d7029a))) (q (q (ReplayFast.packedGroup 6 0xf641ed82c5094e07ec0fb85a3032a063c25f8615050a303244ec62f03e22dfc43984a710ff1f7c4d0879690e702ec439439790fe22743db87490662129c3fb857700b60e5c57f8ba1196600d4102489d8c1e0f4419584a7127e183c1e884630f8521fe38d86f70e4a22e42b5887f113a1e644d087f70fa610140f6853a913b172c33984a70f4a22741ab8bb50bf6240c306489d8c5e0f6415184be90ff1c9445c862f14161f4c39288b90c5e282c2e5887f097e0d5c1ae834f0a1d21fe39288b90c5e282c25387de9077078c24e44bf8c5e0f6c0c68925069f134c33542418bd6156c2ae856b0ad2179c12087410f9e1f0c155ca330b5e0d3a120c55b06620aac3b5846b00b60e5c57f82411961106e2e8804d1896140c31787370f0e1e3c20d8779097e1c6439288fd11721a9c328877706ca07dc33bcca707b60b9c2d1816c8ca324dc5f34527917218bc5bf8776897f17ac2ae85690f22179c3c2841d142e296a20dc5d10c5e183c1e88adf0efa1ddc2f9835b083617ac38c87250e3623f445c86f70c2a0f64517857b053a1dd41d387910abe24143c2441b8aba15ac3c88775074f0ca443f434f8bce28cc5c0841d0b8a16f423e831113a90aae19885690aba156c44e886d01f622844b4883b0dc9067615586770339088e00680050e5501361c3838f072a0134415881505ae088c3d5837b18ca1d72111c04d070e0e5440a878b071e20ac1a787fd0ba218bc62487c70bd61f241d38724809b0e541c38c4b0c1e01343bd8c610f82088c3f781ef0f360dec54385b118ca2c8a0f7c5d10c5e02ec253880f03de1c942f5855d0ad6206c3dc82e580b6107446441ef86ce1a9c0f742238f820e542e584be809b0e3c1c38c4b189a30fc026882f0fe2012c3ce89a1042f129c412404d98960e1c1c78c4d187e174431782d7009a1d9c42b88791002088c3d784a710d611ac3e387cd015a1c942f58bff0ab6085c449422386f63194589404d85ae312c1c3838f189a30fc20d804d0c221f1c55789a10f2a15ac4d685d10c5e17ac392871b0d4e1bdc607404d8ba20e1c317804d01760d9c23587c7155e0bbc451871b0bd6156c2ae856b0f9e085e45982e4809b10841c3838f187e1fe43a387c70f6e31dc3e983690c5e17442f587251172088c3288a2d0d16085c0f682a30816013411f441b85ae0e1c2938611083626b61b289ac883718bc2e8841b0bd61c6c37b87250d4e0b5c60781f71359303e1778485181d26b65f1866b18ca1e5a308c79906f631945874527935a18bc2e88387083617ac39286a70a4e02ec25382ef03ee1f7a293c38708361fe43a387f7080a149c3db82170fa5149e1c387c6842f18bc2e885eb0e4a22e451682230ca218bc2e885eb0e361bdc392868b072a07b415186110a6e08e42938216987f0d3c61f4c4d8ba20e3c1c38c4b0c5e0f443c7877d15be0b5c3bc8c4d0ee624dc253878517ce1c942f5855d0ad61e443ba8ad3883a2b4c57b4be786ce1a9c5f382ee989b0dec6328a5a9897174430783d1004214143c548b381f613dc20e88b314de10fa624c7c718e5106e16b855d0ad615a4436841b0f8530fe3be8c3d859e0cac22744df8b922dbc26f4c3b978e1832618c5bd0bf230be4718c59090d30ae2e0852d1215309e29785c695ef11ac414897a86ef1f4c1bb8796809301241ad8af6984307c44fb44678706119a5e0c00b08252bde1518bc115ed304e2fc875c980f135c58744bf86f212fa5f6c2d117d92efe0f68bbe97db0ddc37c4beb81c2033400b4b83832602d41b38b828197032c2454bbb91fa1aa42f98bbb13c12efe151871e9217238c5e144df89be242c065c48711c6032c1fd4b6d924a069c08e8cb295ff069c6134a7581ae2db2516c2a9145924c601a83fa872f0cc44d84217872e085a39ac0af02cd1bb64988bfa81bb032c06e872a8d6f173406f84e30706122c2e282fc8d030384066872a807700f401d85448c232ffc38d86f70aca148c30c87250d1622e40f682a312fe184411f8195009919fe14486c307ba0f6c1ec818f053e190403886ed0e2219fc22587350d621adc53a444b8c2a185c2bf844b09d90a2616386a90d6623f408589ef0c2a0a242bc8a750afe1a0438849d98652179461040ff865227642f382fb05fa251457f80ff00622d020efc1df0a5d276619489d892fb002c4be4a3b9476034419b82d50ec20be25becbbf05f11bae1bd82d1147504ee2e58800826f0dec27081af0f6e0b442e580d1026e04ec0b28301005a1baa1ddc16b02da168c186413786f60b442e580d102ca0c040af802d026e0eec5be4a75858e17cc53a810a97cb0b442e5833717a224e44a286e685770aec3f74be386f61e5a5dac67315f50b9607d8aca82df0f6c1ec808f02dd028617280a08afb0de42be42458bb62ed2120c24504810c8e2f2832290ef179c43b4adf8b962b7a478c5d911e120ee2f2883a8ac3176c2b049938bc2264a4cbc5e7132d08de04c82368afb172c2be4241844209024c4c1ff131125862ef896097af172c5f140bf8b9a02fa191c32d064521de2e48876979f17245cb4a71813229c2231c32b08c523c61ce88f092bb0d944ae4a458b962912149c5e5052515b6002856c960b1784582483b800a20ea542c5e71509234604c88d095d323945e745618ac22ba2074c33701d1264e19889929637) (ReplayFast.packedGroup 6 0x172c54b83791056007440a803910ce016c4648045138900e616385f30ba218bc2b485eb0e321c9438d86b3051222e437b89ef07b209cc5de401d8f92183c1e8846280070004443804d0ba218bc2b585eb0e4a22e450587e48003312c000878f048200043f4800102de206443c88570ece17440268c4b0c5e0da400188010112091c2f58645094e156c363828110d5000e0008c4b0f1e000c3e68769066e12fa001c00102de206443c88570ece1e3c2e8804d189618bc00e8a0b11261b1c38e85eb0ab6319c235841d10f610fc0298414800305bc0268c4b0c1e0f441618003000200e41ab80710f6a024c3e98359026e138428787d70cd616c42d585af027a21746288c64826f00e462580010c1e05bc02682c3000601c43cb409386ae28ec5f28afa80e30d5c1e8836506b601c404787990cc22c7427085fb0b6216bc3088b0f027a314442e408f8b960cdc49c8945011e1bac0688b7c811f1e7442486d480e31e5409b87ba80730004038804d02de000c16185d11896140c3178093007217ac3d4856913421f7a01cc5d10c5e1c6439286a911fa22e401c89df07b20f6c047816d0776168c546867481270004038804d02de000c16185d11896140c31781ef012617ac3d4855b0aba15a40d784e1134221b428c851f0eb213bc27b84710bc602142c28c391299024e31787190d5223f401c89df012507be2e885030c5e1f1439f87950126268456885ea8127174431787190e4a1aa447e88b907b60eec6534001809a05bc00182c300020d5c1b3836915f21ed45f287d2800301c4026816f00060b0c2e88c4b0c5e000404985eb0ab615742b481ef0fbe11ac02d843f083a1faa0f7c7cf050a1f0a049c7190e4a1aa447e88b903dd0006038804d02de000c1618c4b0a0618bc11984a701260004235857700b610fc10a82810d8a228c15081f710e50a8620e8802850311ac15042158aee11ac02d843f008a0cdc4e240018ba218bc431875705ca07ec3fb82bf01762e7c5d588bb031e1a7432286a90d8e0c2c1ec82811412199433e80ef000208520fdc33703f50b962e8862f0be619fa0fdc8cf104a03544e140938ba218bc2ae85eb0e321c9447e88b90d4e07ec1ec83db07ba0a7414f818d031e024c235857717e5024e31785d10aba17ac38c88fd13be1aa401c871b0dee14f43fb8847083e172c19b80930c2e139c4c48497160e233a119c7c50e7e1efc25387c308d608cc2ae82850f9d0a861ec83db053a06345f942858bc6107450b8b3a8467174431785eb0e321c9438d88fd11721bdc1ec83db07ba0a7c0c6818f0a3a024c5b2419d91761a7432286a911fa1b1c0f7416d811e18540b68285033907be31789df007217441ec83db032a063c5c9869a812716845e984090a6501c6026816f00060b0c62587b90126174431781ef0fde0aec40385f300e2185439887330dee1c742f582330ad2206c172880e80e307bc3f783370e9a01c42ad855d0ad2206c42f880e80e307bc15d88070be61f541b487ef0e96204428185d10c5e17ac38c87250e3623f445c86f707ba0f641ed8285031e196c03886e90e1e112c119c3370e9a157c4e2880e80070b0c2e88c4b0a0618bc2b585eb0e321c9438d86a911fa22e4353868b0dee277c001809300720a8407687db046618542cd85a30b4217bc2f885f3061a0c2c30c820b069e0dbc0f88a5f0a6e02cc456434f82ea1ae436684ec84671744625862f0ad617ac38c82c30006140c35488fd0e4a22e4345809301da1f6c37f89df00720e5c150871b0dee08cc2d185a10bde17c42f9830b041a11342bf84090e1214dc35d81f106dd08ce31785d10ad617ac38c88fd0c2e139c62585030d521c9445c868b00060b0c04980ed094e0d3a076c62f13be15ac2e881ed054608e41ef823f041a0eec01b40938f3626840494003989618bc2e8856b0bd61c6447e89df0e4a22e437f86a90a06282c50687d500720e5c00186150b36168c2f8830d061605d4106865b0dd213b2001c41b0c5e17442b585eb0e321aa401c87251172283447e89df0e361bdc2d185a10bde0c341858619041a082c2bf87110e1e19040c780ed07be000c11983f50a6d106e31785d10ad617ac38c84a70e4a22e450588fd0c2e139c1a7c7df08d60d3c28b4397803a0fdc58c42a1807218bc4ef85d105420f6c1dd89b88587312c281862f0e6e1e1c3bd82c3072e1dcc270877708361de41b281f717f61a7432286a90d8e11a43d1441b9602208a1cbcc4b0eea174431783d1028e0e5c392841b0ca21de220dc3d10c5e17443ba8147072e1c6c37b872511721c643598adf0efa2be43bb85f3058e0a2431589ee872f17ac2ae85690f222b4c3c242c38ba2312c317856b0bd61c9445c85270ef22b7c5a6877c84831ebc4d0839682df0f443078c4b083605bc026824105861f3225fc9c5072f129c43542c386621da4253886b0bce03ec23189b112d227d4155c031040909062e8862f05561c9445c82410f5e19cc576880085571da42f58bff0ab6319c1558892848318bc45c8a0b0fd105be20d85d1009a312c317860f07a2090438c872511fa22e43538397113a07ec253816f06ca21fa0b7c16f097e1f7a0b7c5d10c5e0f641ed808f058a277c28181f7053e0bbc17380af017a168c16189ed02da05bc5788757066227d20fdc5d10c5e02ec1b3887305d2)) (q (ReplayFast.packedGroup 6 0x1a5650d8a4e8d230dfc1f9467f836e0fca30ac30f061605cc0774025804a1e420e4c287004627bc1a386150af207240518690821f043c0538ba28cef0a1417346718822314a336c5c1185d198e26e85c90cc6199622980150016004c1fd83ff090d198e26e846b09de145a32bc5c902ce122c22ac5b702dd09ee13d84550a75137e1af82c118fd0e9e59988650c190cfe1c084e318d216f42fc8bc1091d0bb61c08b5b18d10b762f98b708527160c6194185939a0b84312818506a104261ce88d08113256c176405f88de1662012c0030a9a18bc2e887390f0e1e0439b80890b92137401285eb0e4a04243ba805f0ee602b43bc8c2b160221da02fc1090006153401280890bca2a4c3ba862f00060f4405780dd01be0b643bc834113a6017c3bb41098006153431785d1004a17ac39286a70112179439c8477152602bc149810909be1de4535877c85271ce400185c90a9a137423b88e301122f545c68a93044218bc2e880250bd61c94353871911fa17941e8860f0ee60cfc008852d05ba0a4c071433f815e000c23b862f0e722f0c3958779014e198c1b3865709ce0ba41c389ec804b000c2a684dd0b9202241e8860f0ab60cfc3bc80250ce20e9c5ba8676874f137439c8585113e249219fc3a70c550096001854d0c56156c1e882e30f1e15a43c28a5b004a059a044c7390ba21dec1ca833f0c5e000c2a6866d0e3211dc5dd877d0bc61e1c3c0873715262dbc26f86810ee61de41b38088867f19b43bd83950c5e17443c387810e6e0cfc33287788cef03744dd433f800617342a6866d0e4a137419f868113750cfe001854d11721dec1ca862f05a60cfc3bb80030cee0d5c1b486f90ee519de00184dd0c5e0f6c0c68924867f0f440fe87770eea0cfc50586b70ee519d62f184770b8e0b4c485466d8c5e17442f5854d0bc619b420e86718f0a15a43c7466d800611dc5ec8a928a9b000c30786710a9a178c23b890117b223b40c481670a0119964e980888a9b2154001860f0cca15d4110854c8ccb179433886650ef218bc2e880030c1e1dd44768477163e12e43c78ad90ad617ac392871b0d4e1bdc2e4866c8ce3107442a466590aa000c30787390ca317342f18477083a25bc47681890a02130c25c890b18560b4c2e3454d8bca1a82012c46b004a1374071892512f62bdc008809b012a229c2a68c86833b0d9c1ca819c8c572d9c3ba42418bc2090230cc2c103ee0d7c17343e1832e0da41f0461189e2280a1cfc55d133d0bde198878d10aa0cc44968c8b0f210aae26b8a5a846b178418e8a911491080604c85f70469056e100835705ee1fcc05781e31082056c17786a311822bac2b9884282b70bdc15581d5040200c40ad839f0be3034c2f7c4b10efd0e7e28187f3002202640718385004211dc2ef82dc82b70bdc3f982ab03aa073c2e4820106ae00c405781e30df620fc008815b09ba0e7c2d1c477179d0e7e3a9805b16d9056e3bf80e302b612cc41b8bd5080619c44e542ab85ee0aaa100c5c905ee168c1004287873e0d1414386148b4717bc3bf85a3096220fa2f7c2f70fe6210404c8031015e078c06380d30e4e1e7c0e781d50fb20dac17786a3118217bc2d180208bdf2bac42185278ae6177455a42f785ee0bd429345ab8bf61832293c74f0a4d168e26e852796ba183227cc4dd090d13b627884d311610abe1578bb104a900a601489ce898f177426344d590821f640f687bc898f160c2ac444d87122dca0b2c15f02ca11340168b56897f138c2e689aa828b05e40a2449f8e261574382446989621e42231c4c7162d113623d8479028905d60ba87a2889706e464e802088370b3c193831c821b07c411f410988ee17345f84107820e042408688d0820f0eec1ed810718e9102626c8c5687bf13ec39743dd83ee2fea1ddc3db119a1e8a1cbc92f0ddd03fe2e582d701fd0dbe1a78ba70fa50d3e1b483650f31058e26a84528123058c048815e869711f427d849885cb172c40142e1810a27345a742cd89721392161c4f108a502f62f08a4901790a864e484f50bbe280c14c8c1705420a041e48273030e107c24f85c508fa05ba150c4f513920b84269847d09920d2c30641398bbe13a41258bb708fa13ec26485870c4a04e41e44285857e0b04403428182fa0f22139c46b09ea1472132c30317322c62120c3bf0639085610a88908467244c51a8822842b134c62241ef83de18320fac60d097a05be229816e83df27242ef84bd09c905be009897c826f272409b416d89f6142209bc5df01db2afc31240bd8c4a188c27c8b028127131448b40718bfe1804622404d859a09944f740398652287a00ec0bd03ea0bba001c0010f16000c3d5801d0f9200e43fe804d06ca1f92026c0010fca00043c580030f5600743e480390ffa221c3af8871009a312c28185d10c5e07dc4d088670ad217ac38c872511fa22e435386768073172c1c18a96803b00043f2862f0002221c2e8856b0bd61c9434588b90e3223f435480030f561e2c0268c4b0a062dfc07687fd0ce62052001c0010f16013462580030f9200741ab836706d22be45f287fc803b1f9444387c9109e1d7c43885d10c5e183c1e8801d0ffa07dc01c87250bd6156c2ae85691112219c02d807105021bb440a40718662179c3b58aff113500e645c86a707b20f6c34a829f1411007644387c9066e) (ReplayFast.packedGroup 6 0x23ac313426d8d1a1e4423b84b310da00b4447876d0b921374384848683df17842fb83b50c4907262f981c8827307ac452406180b60ce412f402d8002200c449802d0f9e07c409c884301321db40f78831058209b43d8836105ce1a9445186490e3615ac25885eb095a128c288850b0f2218b44368889112e244c2ef84770b922d7c12b8c9d0572027c030814f02a204ac05783df10f509b609c884309520e043908c6883630dcc13081b1034225643ed426187da09841f941ef83de23942544261857225620f7c13910860dd43d8813910861db413682b904c20a6c44b818503dd098600088030272210c3f5836b0eda22dc1d682b1053a224c01687cf03e20fb43a88c9d02f60d343c8896b04c202d440d827714bd09b63d8813910861db4136889705361a6c234429b85be1e4414d85c919210b7e0008803112600b43e781f10272210c04c832f103615ac31685eb13061c9405d86a71112129446c429b8bf61184306426d8272210c0f783af0bfe16c42d487f506a22d7c3128093002209b20f7c5ff0ed617fc09c8843075e07ba0c2c5ff0b6216a40c2402d8002200c016829b0eda04e4421802d06ae0ad42748831095a21b455882df07de28fc150895889d300b400084e91005167e19c869a894b0d5c000880311ca17ec2e487b10c1a0dac1f2c4d70cd50b7e09c8843067200b4281800110060f942cf84a505be20c4274c35f0fd50b7e0168357108e16c416f84e88b3f1db409c8843005a000440181a105371ec41b587ea805b00b423442578bbe266c2cf402d805a15dc14d402d8272210c15a8339005a18b448988970eda1c541f88c9d0b0e21da016c02d10360004401813910860ad4449809909621e4419c825706ea20c43f5861911461c6c2f584a3095a156c444886d0b9211dc2cec05b081328544a342578672000440182bf046202643b6869b07d60fcc41881b7193a266c14a88970be60a2434e871905ce17ac0f1855b04ad0b961c08aba85130e74144402d805a11a2150c46f00ee15dc2c5402d8272210c19682b50002200c04c876d05420ed452983b10766112c02a84ad10da15dc620809f196600b2150c29b0eda04e4421832d056a016c2bb894b193a0fc2016c02d04090a3619682b515ce178435f8c9d051a264a14dc4ad10d9075e1ba8b8a827304e40008c8d100506ae1df85ff0bc20dec07d87c703ad04e614d81ab0e4a1a9c09c881b0946222425887910b3a1f3c3f584a3111218cc0008803054607ac1f082ef0f6202bc4de41ab8272206c3198001100602640d5429b8272206c319800110060264363871d0357128c2f5888909621e442ce81ab0f9d04e60008803053604e436288a311260f743f5429b87a21bb209cc30500020f4444b84a3111217242fb829b0f62138c09c429b8bee0004401863301b60e1c2ef8c42817b102409e802d18c50006171829b108602f4172887f111e1c3c44484ab0002225c48982a0913b1c4c4d4470f952603643c884dd0e1d21fe17182e50eda12c425684a30f2221b444480d908ee059c43dc67109191d5e2f98910894b01dc03f81c085bf136c61b429b85360cd416f879085370dfc14d4461986e135c252429b85360b7e258846082ab0b444e186d5075a055416f4461911e1184389c4d3186d118639088b485370b8c17287910a6211843ab888f03760a6c44481bb0eda129c4368713116e0fca389c1bb030e13dc5668919024d0a6e06c82f905fa0b4c14d87128eaf14c43b684a31112036417c82fd0b8a0b4c498848c88c31db43ab8461111d1d5e43d87910eae1296252888890f70fb43b687db193921de2ef86228fb70ac41f547578e421d5c45a473781c20be2398c3f307da0ecc4a44637864e03cc062805b12ae327408f446187d60fb415888dc817b11843c88c91017a0dfc31b80e1019a1c4c05e84770b9a179c19382cf05f607542e387218bf230da31bc0bd0b9a2f12230c2e305ca02f416783270bce03ec190837f08c224e417d80d50e6e18da276c37f16a102f63ed888909561e443908731111e1db42fb80bd037213b461b47db8e4212fc2e68731111e0b3c26e85f70c1a0de461b85f70bc213c455584790fb51c86398888f0e4221dc2558889019a11ec25588890b9a241a43bc721112e1cc444788430f22000c2e684dd11d11c8644b88430e42222442fc4ab00011c86167876d10be038406c87130e420ca40fe821910ee287c2f38c3490ef1e44259886c8e43210c42f80d90f221c843d887cf0326225c3178a3d0fd6224c4bf856b0d95217e3988a93111d211e6328c368e631cc4376c60f0a061bb2398c843112e244c23484a90b960cac33987b10e62065c31980d90fd6211c3e788930ad62efc0238a50908f0cac16780d905fe17843b6813503fa309a3edc5c7078e1cbc297801102811dae306875789ae30da39fc8cb07311cde5e881fd0e251cc61b487ea84e7120425584a7000621b413988968e43037c068868d911212ac3c842698d1a09a2387c5cd0eda12cc4368bd50e13280427786708ddb28f4447802108d11bae02d83310bce03ec5c78969118e0492374c09908fa125450b84fb00411b362628720805f00bc20a46bb91ae128c4b7888e8d73026416085f30b4d1ade2b98a6300651a8623f80f509351a6e1f983eb036e2562096c5f3068e27bc096812f15f9))))) (q (q (q (ReplayFast.packedGroup 6 0x142c247f5800a25223f5c00515451d4600287508fb700145904571800a15c20d0c0050341153e002854e8f9f00144a747b1800a2d023c8c00515051dc6002884a87f700141fd4401800a1002228c00508a11db6002895e87ff00141ff476b800a21323b4c00514a51d9600289528eb300145244753800a27323a6c00513351d260028a3e851f00141474745800a22da3a0c005131d1ce60028958858700141614085800a0212395c28b045504b61b1812c8e4309bc07d832f1435001e40480070f3500b600287150e560f44228860f0ba20084016870f8b921c3a38ac10509f11c4e1bc85aa8e1f140c5e386648c230dfc19983f289f3001439583fb07fe12ac4a1873d0b9213e229ec587076e189a000c61100010a8629e82a0835714f40d541df8a7a077a149c2930001194632880008a9b153400046758cea000235bc6b70001149e2938000805314f40144709984a0002376cc2b0001162e29e858a8d9b30e400046a593b20002019c03300011a365b780008cf321f4000407980f20002324cc050001186e58d80008bff2af400045e5913600022f1cca300011776544800086230c440004323864600022c4cacb0001161655480008b07275c000457591ee00022b9ca330001155e2ab80008ae3262c000455995c600021a9c3530001155660e80008aa723140004551980600022a7c975000114be5c080008a4b1494000452d96ee0002285cb37000113a65408000898f2a6c00044a58c360002230c96f000108961128000845308a4000421f843e000210dc21b0001089e1138000883b107400044538b0a000220fc58900010eb6296800084430884000434d8bba0002190c5e300010b0e29e871484ef15cc000422f8aea0002116c5e50001088e2b8800082c714f4116415d8a7a08ba03ec559000101ee2a9800080e7154400040678aaa0002022c54f0001010e2c18000808314f4297403f8a7a107a007c3af0bfe21da006c2bf11be07dc48d4005801e0034002803f09d21cf422984d30946005a01fc34d007e1dc43168765008a010424b84ef08a500fe2fb8067069a0c84182807d00f6003c002800d007e1c9c319876500861d242e589a906f2114c0a083c909e22aac2db84c88087003c0068005007e1c9c190876900ce1c341b380730e8215ac46c81f10d4623040214073800a0034007803f0e4e0d34319876500fa01ec0398045008212943ac84a7131a249a01fc5f7000a003c45a820502ba1d04230803f0eb212cc111415d864217dc45a8749057e1da43a28005001a003c033870d06d6237c35188c103ee15ac021c321057e01140218c7f0a6a1db429084c680cf0d340078005001a019c00b86330c5a1d4c37989a708d1019e0b1815d075a0d34190830500fa01ec0078005001a019c39383c90c5e1bcc161827680cf142c0ae83ad00e6003c002800d08a6019c2fc8161134a1b3439e8b59094e1d620aec3ad02ba003c002800d0bf62394411873d01ce129c4d087588a170dec190800f000a00341a6830500fa01ec1c08648875b01f403d8073001e06bc11184ab124e198c1d6415d869a0c84182807d00f6003c002800d0a160574324c727079218bc37985f713910576285807b00e60014006838100ce057201fc043007e0ad419c82548c2317742c186108c2f05ac1ed45118b7a05ba285c8fb08a513a626b84528953244c45a4461808600fc2bb8460893f0ad41f74461856a09621b9c2bf04e50d361908045007e003c0028041001a0dcc39286a708c21cf425184ab0eca1ce424b84f50ee20d343a9892103760cd419c81210e921d040578a5f0ed111861b987250d4e0c8402280410b92118426e849f0eb212cc39c8901152603642d980af0e9222ec1ab860c893f0dcc2308769093e12942b58740893f0dcc230871b0dee13742e4804108ee2f544b78403148e0002230c5c90e361bdc03d8045001e0014020800d002e12b43ac84771202125c4b785df0a02000426b8bd508061da424f8a4686e70c842ea8043001e0014020800d0bd6156c1b98017095a1d6430d849e86e701cc03e807b064217542f58461124e0dcc25287590ad21da2252c045007e2322230c55b008a00fc25184a70eca24a43ac4373864217542f58663154d0c863a685e708c20dcc3a68043001e0014020800d0e7a129419085c516511296007832f0956088a1b9c00f000a00343938373005a1186022804112010dce0078005001a1bcc3a6804508c21d94252873d09560dcc39c44a5801e001400686f308c21d940228b8688c3003c002800d08c211a6251873c88c31d340228b8f0a06003c002800d12850eb6259875886e713d456d434d801e0014006802d90be1cf2000c02d111e1c4c000427381322e72136c56b183619e2000c02d111e0004421826d037609cc444892506e50b7e19c83750d360fb4159895880030004139c02d111e13742e4876d186e11e42438709179d0006444826d020a000c44b80010bf609ca000c3d104da0414016888f00020b7c2d4834d1112000c44b889d070a09b4016888f13420dce253886c869b16cc2d484dd1736261a16fc001100620c43f5826d005a223c04c876d186e224c269861903ee1a7447e829b112e18bc2f9838f033e2e9430b429b89a613c430885870b1a22a428d427384da00b4447876d04e622a42c38a1884ef) (q (ReplayFast.packedGroup 6 0xca440b85cb025620b405585fb1366223c2ef855d112218bc1ca8a650e4a22e412687e681570de416980110b6a16ec1d681df06aa060c05584c511e504ae3d6888d019620fc255888504620d0c1ae812b040e224217ec0cb107e1e34118802f0ffe172c17e894505a607f41ab8379070620b43d683df1122121440b812b1119121610c85e7186a213442a43df805e1ffc2e582fd128a0e0c1bc878d09562214103c5f70022177c63d83df09f6081a17ec78d0956221401787ff17d604d414442eb84ee15542a884c707910a263c684ab110a00bc3ff85cb178e21b2095c5d50c5e17cc52586c30d8e0a2438e855d14c9032e01787ff06fe0ccc5c880cb110a04ac564814d805e1ffc2e580d5029904ae01787ff06660dfc2e582fd05f20b5465640cb91fe005c6568736805f00bc0658c7b0fce20fc17587cb08f2135c2fc85c9013218344d2835706ea22343d6882d03ee0b0430c869d0d461aa435988fd11822bac202856910d2153c2b88891102e17cc1ce810b085627bc095826304ce299c397867d09ce1c2c2bf861c880b2fdc29d42eb88f2135c2fc87e7107e1724118860d06ea2234579882d1452121c351840315dd081e4f8862483af0cb42fd837503ae0ea410383ed055a1d42174c5c9178e30ba0edc5b503b60c72096c04d02590a46418812684030eb411682d90b8d06ae375803f171d05b6160836105cd032e01780cb0f96172463d87e7111a2bcc5578bc708f20d942438923080616945ca88c30521032e01780cb0fce0d942e4888d0a4607dc2ae8bc718f6046623c8922819700bc1e885c901320b8c63d8bc708f2032c08c802110aa238c0b38bad08c104660218bb681971f9c44681f718f611e45e385c911ca20b44fb869d11fa032c13b83d10132086c1d685271122008431785f30aea2152017c02f107e04643e5816d040206aa146c5550aa21d4c123c7cf0bfd06ae44280990a0a2244255878d03560ba435188c10fce31ec4468bb703ee2bac0214201805e323a0d5c2bf0582205c41683bf0f8d05b644280bb0f5a02bc04c802f107e14144488201111a05b4416837b18aa181c1bd8c7b027a02440c2416d8fce221404c8505112207dc30c86a311822bac0218bb718f504660178885023202ec3d681ab105a221404c883f0a0a22440b68c7a83572214118883f111a2bcc61086a3090a2bba08cc9eb005e221404c883f0a0a2244255878d0402177c08c896514d621cc40b882d0f5a06ac1494119813220fc28288910232235c25384ab0ec621d434e86a30d5222341238803102e102c2aa85250b11091e460878d08de015c1238aeb0445091e62d8525087d04661188af2805f2214255878d005e1f2c19c8885056a0b9408c8247102e0a3417586bf11ce03ec40942eb86720ad42b182eb105a0b0417287ad01761da402a8709054221a44468523080a22722b1c6b907d60ec441842eb86ea167a146c2b50672156c14688690ac60c8c35b80550ed10a3615a833900b615c44a582a11062095e3b483f0848f0ce415a82e50f5a095c08c8891110a091c34e86a905d60dd4416810b04120a32175c2b5067222141f983eb10620a54146c8d700b6274212bc35706c21a6c4164119910a0ad417287ad01760ce42fb8119102e177c5af88311036095c3f5838700aa0d5c46880eb024d04661da828c80f30dac38b402f8f1a01e444685f70bbe2d7c418825705720bac40b89eb110a1aec2a7809f08de015c0178439082e0462175c32f15cd046658c8b2d0e021214636407993d608c43c683d1110a1d8c43a8891111a2bcc35d842105d60e044f286b9102e22a445383ef070e2b94292889f044617ec03c873902320e2a453c78d07020f444f286b9102e27ac35d88910ec621d414e87450fce03e4453882d0bf629b403c48a7914e28a2454c78d07a2279435c88170ec621d40d8889f905a229c30c87e68d730cbc241c3ed07e60ae43b442eb84621e34579888513d6223435d842111221d8c43a87ad01760bac34e86a31182227c41688a7102e0cbc07d8a850a4a258c29184830d71229e34e86a90842042c4f0840b041203ac11184a4913f1e344f5809904622bcc44287ad01760bac35188c10d3a1aa444686bb08421d8c43a85fb06ea265c40b82bf0816088c2928079064203ac187853504121484033440b8d462304323869d0d52258c205825285d7259417588170582265c41646bb894e21a22c4c2bf0bbe235c04c838706161e8c10480eb0d7616242e0861f00f9185e07b831a8143185c050489d86ae29e4044489b8c1a0a2e2fc8c7a850703644dd409b87da0a2c0bd809b0109094e10882bf01320c3c561817314420774141808b04a5225e2e48893866a295a447c4770642171a371c5cd0dc51cc60fb849c800b00143984889800a2a7216fc00505bd0a6e002829a836300140d84261800a09820c2c0050309167e002859e84af001412b428d800a0a3231bc0050c6d112e002844a8ca300143284675800a19d2338c0050ce108d6002823490ff0014498469b800a1a6a170c00505c1032e00280ca90fb00145dd4039800a00e2376c0050dd921ee0028cb287a700141e9486d800a242a426c005143d212e0028bd6826b001409a4847800a2912421c00515b920c60028c9c8bcb00142f2481b800a2582401c00516090c8e00283228b0b) (ReplayFast.packedGroup 6 0x117e269801688b7134400b41bb8376005a212c471002d0f7e236801687af11ac00b43c58a2a005a1d0c4f7002d0d76279801686ab13c400b435389ea005a0d7c1af002d06ce0d98016836b138400b4109836a005a007c7490342161c00740018212005c31788810002049217ec2eb10c60a2c43882fd02120c8e331801685fb0bf443842df81320b7a17ec5c900421f1404c88790ad617ac38c88fd06460bf426b81248647117422f85ed0bee184c44042fd813200843e282df8ad617ac38d86f703e218341ab893c8537217c4384125802a004c00586c0821318cc41c862d0a9e2202010c109002e0a2c1758863045e0b7c4088125107218cc010882707120a6c1be87a709621e1c25189bf10e10a6e175886305161b0c35487830f46082414d402185d6218c08481250516008417e85550bfe1d4a17ec55507861f3a092c125104e0bdc3c381090962005a17bc375056a167a092c2df1022042400b828b05d6218c117845d0a9e0ad4440862d11e212c410481250f0d0b7e14582eb10c6161414582210212005c43c82eb10c620e401085f705be209c17e84b110060bdc54842fd85160bac431822f0e4a1a9c4fb84b103c61e1c02d855285bf0424010828b055f0efc2aa429b81d61292084c29b05160bac431822f05fa016c1578323067206ec408892102520b7c3f080eb015e209c1af810885fb1e1c25588710b921374190841d08ee2a4c48088e3036e029c18886c0855f20e414d828b020a000c2e484dd05fa16dc1168b9b091620443d380af057e0abc1b3872c85fb0bac4318503068e137453a85c911d21b0414582e305f90d1e2de85f905d10bf626e85c90c1a1c3c23c868d11f20e12178c321083a019a14dc2eb10c6198c438888105160d3411784ab0f0e016c5d0829b00161052175c421095a129c00b8bdb10e10a2e145852310f10a2e3f088790aba026414589fb0e010b3615a8124855f18bc1ca89de8517116c22f8540851324243d940218512005c04c80210bdd0a2600b84b1002e18cc04c80210f2615343bb87310f1d09fe2e9839f0ace109458c424d8022002407142079062087451b895683bf2bac2ff41b7864210745ec409181221d040af40a1857e02642f588a504e61c6439286a91172028418641958aee2b5a0c7c2cf06520bfa0b4c3ad0436149a0a6c7eb07d606dc3a6412b86e21a6a092c339151503a61a680430c45033e07b8694809321fc246402f8706242200bc1251812012441f80e9005e1ffc1bf80170b961f9c0678817064e2d443c88121119602a2090c56301db06943a240cf819e03b409280e9110a235c2108120824b012441f802f0ffe0dfc2e5889a81db005c3e58049107e03a44428ac9111a00bc3ff833506fe03b2090c52506422adc27240ed83da20341088a6d0dea0a74354869b021620b2067c0170f9603a4448891301da223463d80cf11aa15ec5db40ed809220fc01784a90ffd03a6145802f0ffe012441f837f0b9630ea024c0490fcd02ae20e86a08093223400b87cb005e1ffc0248817015603a43d680ed024222143c6832b06d20b3c0f6856b0546049411c868711ae1b1c2278387078a0f1c1eb8a6f031a2a7a092c78d0bc2082459c41218092205c01787ff01da1e3419580ab0bc20b3c00b85cb01b20bfc465802f0ffe172c63d847913f2118c43f40ed8092205c05580e90f5a0da42f085f7002e1f2c1518b2502420f5c1c380ec8243005c3e581ed0ad61b1436386f70d0e1964434880d0086088c28540e9805e1ffc33984bf04fd02ae00b87cb0ad60f4401787ff112218bc2e881690bd614143c68725110a22e4517882d06f202ac5f680df09c602f463d40ab8f5a2c944bf404987a200bc3ff85d501561eb41b4804911220084282878d110a2c940ef40498156012441680170f9607b41518a6d0c1e00bc3ff83790bf6172c2d5812b019f0d3427284b90197010c31040ab805e1ffc2e58049105a17ec1bc8c54809300bc3ff80ab0f1a12ac4428049049e2c92024c0ab0f1a12ac44280170f960a8c16381ed0712033c1ad8305005e1ffc02481df10d21494448822306a502ae00b87cb05460b1c0f68389019e0d6c1a185d5060a15ac1e8802f0ffe1d8c4298875004217dc1a685550086154445783c90c4209f406583830f5a048418680eb0156011c11f86830d0a1a1c35986930dee1b1c074412186b607b415186ab0d521a4c35a86f70d8603a613d838d07ae063c0ca890f0bea04c41a340cb8bee183c01787ff0b9626a40958c55059902ae1c181c302420bcc0934017815600bc3ff814d002e0bc465682f5066e032c07a8124819703a402d83a0802f02ac01787ff0b960cdc10382ff01b22214065883f020a312c44888d700b6177c01787ff01560cdc2e58399040e2f4400b80cb107e0bfc06c8105189622444428913082a0abc25388690aee0f4c22084ff1332164c3104207805e1ffc05583370b960e640a683790196170c2dc85bf059e0b4c40b80170baa014401082af05d6057412a825b0f9e1644600414d805e1ffc19b85cb128a24e40a684b681571e342558885015611dc14441df8baa183c317839507b61b1c38e85eb10aa1574328412b805e1ffc2e58891154226a2055c78d0956221401787ff05a607f405583830df102ae01787ff111a0b4c065883f0f1a12ac442847705fa))) (q (q (ReplayFast.packedGroup 6 0x20543ae87190e4a1c6c26d84bb0d661a5c37b87ab164e14842d283210b961d7c42782c90b8e20ac169839d06c61cf458a8019025914de0a68ad5019504f621d85cb029a304c2ba837f107a000c09e888a8877172c29b8553029a16d4445837f087620f22dac5f7027914de08281c6827b04f4065414d829a071c2da883d0a6e219c2c9888b07ae0d4c28f846c835306a41d080168b6b05340e385cb0b6916ee2c686268b270f4421dc5250b25053629b8867087611bc2dd82cf029a1f242e78993111505362dd832b0b82222c2f6814c8b7720542dd87c90b82222c2e1807f029916ee29b8867087616ec44383370ae220f43198597107606522e7c105000615c441e443b820a14dc433843b1116000c41e83350b821f242bb805b056a0b3403089990b32325c4f1863702b917062dd862d110e1f940f6849c8877170403f843b0f92170c40a82cf065632822e1c5bb110e1f942e7883d1062170a2e7c1ed054624b43448a208877170403f85bb0a6e219c443855d0a46174c2bb833700b6173c15a883d0c66177412d82090bda20540ae8a6500121c6437f8545082e10ea2f6c2cf1941177602d8337192e031460f45cf80b60cdc2bb807f032a266412e8c9702ba0b5407989788b8314dc43388870aba148c2e9814d0f9215dc19b805b0f9e17042cc825d04be02142bd820903c6234c0ef45c38b76170c41e833506fe1faa2e1c7e5110e07b42df414d8fca221c0f685bb0b7e20f419a874506fe05322dfc633093916ee082853710ce1f941eb85bf107a000c44585bb031a069c0dc80850b0e17043e485cb122615d41bc882b0eaa20542f087590c4517062bb89e68b7714dc43383d70b7516fe29b886707ae06ec2ddc46b002e12e43ae45b586fe154e60985748a6f14dc41e84210aa514de210803f096612b4001888b0bbe0d4c24a847d0eb914161048a24880f07e42038536826315c43c5412f825e04c428243cb88a6010c1e54397838e0e5a2d9c321083a2ada2cfc1a9037a02122c9c0030eba281c258859187ae1626231846c820f18bc1ca81068aeb147c30645718b960dfc54b456787ae10fa2a9c867095a281c3c585530ac7118c3ae45538376147c238454d8b6616e41b8826107d61d6c3a245278c4204f61aa875c80b3016412c40918c0204f4048452588be116228fc45f0eb9146e2e780990a3620140dc82cf065603ec4a840cf80ea033a28dc0990a36201228ec0fb065e06ec093872100ae1da4227449181b2173419a820f0252326c248451b949a0b3c1958a2501f6193450d80c5106914661eb8517844610744bb831089cb06f40d484e483ff11dc190841d092a088c0ff45158956222c285c10509620c8c42c40cb869a032a0a1c14310b6060a037c32108ee01ba261c40d0da6130a050c6c70e3a1b1437b8b630a6d000600080a0825b0004096440b8002102a129c00104a5141600088aa806f000401b40ad800202b20c8c0010321140e0008bf88a03000459544ff80022d4a27bc0010db913c6000864089a7000432d44d180021952261c0010dc11306000863e80cb00040324217842e20aa22ec7ab16121dca22ccb0d005b004c00a800b0059038e0a380e28243048435c4449898222f2223c4ab0eed110e1a98494886f06a4042439786a611b2188c41d086d0bf61eb843685d716b4376829b8642107455b8670851711e433841ff87ae118c20e8671086d074e23b8b96813b10943a6406f883a1252035c471013a11b2000c1d300d601bc41c800106a6220414d806b0002118c0bdc47705d10006035806f00020a2c3fc85cb08e211b404e83d7007e125c0bd81ff08ee093c24580d9037d07fe035846d07ae218c253887083a701ac268406f89e201ac000828b0ff20dfc2e584d280db07fc06a8a7a80d7000414587f90b961124223844300de01b4035845d08b2074c31984a3096221c43c389bf01b22de44dd81970996144c1cb887883a7000414587f903a620e2092cbc708da0f5c2c68bcf0b6e1882010c55d1625000600082eb10c500062618839024a1fe417e84810956000c224806b00de01b4221844716d2130c41c8001024a1fe401087c505fa12ac3c38881062220442b581f1114a0d943f04311883a2f842ee41258642088c09284f710e2183c2e5841d08ee126c47681890a021e1c27f80e1019a06dc188871489ff059c27f848a8a03172c06c89bb02ce13fe2548bc689ef130c41c84f58902217a092c88109ea107424a84fb024913d62e0841d0bb913ce376867489e317e409244d389a21832261c4d30ff20dfc2e581d309ba21c425587870376134445a84710986049226ec3471875074e1bf85cb0962128c3c3887101b2225c19a853108ee0be424681d310fd134e17e84d309b913be1eb846d08d605fc0de84e5810a1d14270c4530b31137625184ab07ae1e1c0dd846a89a70bf425184d188be0492096c3630259131e2ec887c850f17cc14340bd89b202f225fc1f115c9081e19c820682430cbc090408f8462023a166c57705990b762ec82dc896f17643ab4005865a00121eec36507b9112e03b844a8383140c0e041c38a06070a239c50308e512a62818500802f147400b44858a36005a238c519002d11b628b801688d7147c00b41b98372005a0dec1bd002d068e0d18016834f069c00b41a98352005a231c4ef002d) (ReplayFast.packedGroup 6 0x28941078295031629ba0dec1bd086e0fc20dec1bd07e10a464718bad091509be0c084c884b70cb41d987690fea2a3a06bc57701ad07861d681e084a30e240d5424986aa117c2424123824620844454123894601d428d84a7024621ba10ec317052a0214537824882470cac16785e7187a2894107829514dd01d661e832b059e289403a8319031603dc24c4075865617b407b8075059e16dc4a8831f031608741288123024e036444584a315b610cc00b4251865603dc16785b700ea2544067421d81ee0b3c19585b700ea254408284ed024506ae36583da81af016c2b340518662035c512822103560874326811b026601442f380fb0ba6083c4d784a305f9035e06b80fb06620c542b6826e843b035c07d8331024e286c02d805504de289410e822104b60212099c0d70bce03ec198813304de289410e822104a2254404285c104b7062c01f8ada84a30154124c1b9024d04ce06b85e701f60cc450d856d03720c544a840d78bce03ec198844f0b8a035c137849914360e840dc881281af03ec2f183310636082422785c500a2035c29185d30aba24ac38c86ff0a8a105c52140d781f6178c0d588f480a3045419885e701f625a4128872704b620dc09980d7107a014409382490ada05f410e8085094206e2124c0fb0662113c2f185c50491096e1988051153e04cc01885e701f6096c22785c5093205fc426425b86621d940ca4251826604542f380fb06620b6c063883d04a2016c54f8951094606e2128c3311142088423f8249807e290a099c3310bce03ec4b4811502661c9c16d864c826703ec1988132848717cc1c78b4a840f08640fe825a822b0cc41248243040e094408a85b4849303ec12442578766185a124c33112ae0a42121c2070662090c02a87690635081e1248331040e0ab4093424987c6081c19880550492095a2e0c05b024d0ab61f1821d05590f8e1038005066217043fa83e30c2d0ab607b83170d7e0212103c2ad040d17061988255040e16d602a82568b2706e40d380848aeb11ec1ff45718956120400189128a830efc63242818bbe04dc310806b050211c229bc5c918750a063ac875305320a021efc1b907be005a293c2a7053e130210dc3ad04360bc2285c5c9000513b606c800288970cd42e5837f12721e545c8870d1092035453e42ad855a20c20a1c013002a050a21dc3750b562b045894415923e1dfc199877487330e643f843d58ad21fa21e2c3750f160aac2d543998ef21edc17b87f286cf0de41bf881e811f023c3b988990ef90aa60dd83f084bf0aa45c24233906204a2061c09914d1013e1198805009e22543f680c306ae0e041bd884510660b040fb82e711461c6c04c8569014a17aa061c9090185013e027886e831f0f5c0c7404f922628d402783d7031e1e4c12f84ab111631a40ab84890513059c338425f946a013c0d7c3d708d5063e0d7846a809f28d44898823100a2254251888b134a013a078c4b10f25013e42280a50fda07dc24e84ad096221bc29b8792806b14543c940118b9a00444364029949a17aa004c029111600242858792805300242558792801303c4437804f1116128c2e5805b066e15dc12f83d7082a10fc004803501aa10740c7802884bf15dc1eb8440841f2a7c07d844b12a1070e10f899082b3172c27640f1809e030e253888a809f030c12f85cd01b20cdc09a820f149a0a2412f8c150b9a013c06c833700b6247407888e90252056422581c3178d0a262e6837f009d097e2e6804f06ae036419b839905fe063c15e82d105a6207441986f300a20a2412f825b149a0a74104836706fe21121b3c38906161aa43618971031a04a2144c5cd01b20cdc09a839905fe0b4c3798a1510de014413b803f095a122c09483c51549029644a8c4701490716253888b02332f1c2d140a58bd202943e886330132046444584ab094e1e4c43783d70aee016c220843f0fda100c20b841d06ca258c29186f5038a28e437f881d1066151419882d70a09046648985c9178e18341ab8c4508f2059c20280af0df5029648986331456029452c88950a460a2444585c9178e18341ab811918890a2605288950c66296428a8793094e0a245bd81af0f66246c43942898c660852052c6331456029440e83d1045a14543c989130a82222c2e48bc711d2311423c88e3040210ec3d840a5814a228c14440a5857e0292144c3050a2a1e4c1e883d5112a07c4293854106ae0d9c144888a87ab1a14355821115860f5452c82388a4f20745fd869d0d461aa432385270ae208442b28ac307aa08e22b8c81d17f61a8c46083d10a4e14543198793112a15ac2a0888b0b922f1c4d184048a83129c4378537864210743748c448a4f207452c8a2b114910ee16c82db0de5108e17e84230876222c26fc4b1000510ee0218bb70eb9108e2da859311150bf600c87fd1056026421d863309be1f94293857b110e1574291861903ee1a7451c86ff0806150420b842310ce15dc17e45278a6e10ec317888b0bee18cc29345378fca10ec317888b105600643fe83590bc22054006888689bf20ac3e480190ffa1f9426f8886887700643fe882b0132221c2ae85eb0e4a1a9c30c87e4836706cc042413d89b6208a096c35501950066609813d08761e2c2e5814d110e1f9429b888b0ba2000c316883d0ae20dfc45a87c918e6048429881ed0bd6)) (q (ReplayFast.packedGroup 6 0x1fa405e87d90a9e148c08185c908ce01d43ea82bf0cd6182c63f84790f6a121c20185330dfa1a9c17381e3017a1f6449a857700c21ddc2588022818f06740b6855b0b92183c05e87d902061fa42b587b5039611dc0dc821b0b66059c47180c708c1072e5e384ee83730c84139419d87ca0c640dc87250d4e06720dcc0750faa17542f5862d068d06762e480750faa22ec0578b0a82cb0c8411b402387ae0d4c011846c828b0f7c3a940bd80ea1f540ce8165090212ac00187ed0fd2092405e87d7028a0d5c5f180bb06e61574134414582ca120425580030fda111c05e87d70bf605142518164833b059405e87d70fa6172c389866b0333128c22f416582ca1f920c2c0d908fd059605e87d711ca1e5c2e485fb049201d43ea81650fda1fa433584d70c1a1c8c16f87350339059605e87d70b92119c39185fb04921fa4335860b05be076c23c87b50fbe0594146892d0aba148c38d8be9090d059610c8124828b0f8c4d481650372061205ec1450686066457d899d017905160cc835706862bec0a2866083330b6c03a87d503320e2416385d50d861aa418588fd0d660ba40e587ed04d3010c5db866a83970b1c16e828713de15e40e5826885d318cc31789130fda086406542db85b60926319862f12261fb4335845f04910b6e03a87d503321754363871d020617aa0ccc0750faa0e2416d863305221e5c17485c909c602f41ac83db03320bcc3bb43d589621dda05ec7d301be26dc24080bc85d30b6c25187e485b70f8c16d85bd0ae217e417487e485b70f543f682db07aa1fb431780750faa0e2429b81db06ae1f7c1ed818d035d0f562fb866b04930d541e8828082cb26a42d4866b06aa09242c68620828b172c3f28571094606d430640bd83b61f7c05e85cd07aa0c0205ec7e5017a1f4c06f85cd09c6059c244848b082211ec631814502c902f605e87d287ab298416982d508221b9a1d4c0d10fa6034c3da837d8fd20c6e03a87d50fca128c25384bf0a321f7a165c1ad06721702148c63306f9096e1698630840316c45dc41db8842168c2568bc68047116c335401b8036008c11d40838596020a0dec29d0479033e2ea856511dd031e05386e681030dfc2e58b4480eb020403a84ab0946080204dc09b07d5020606387d300ea033c04085e70835020603a80c70fa60dfc3f280c70fa6173403a832701022d440e7831a82db0f543ef41038aba1fa2067c0c70fa601d41d487e50b9a0c9c08182cf06fe225c04088ff0eee076c18d40c78fca031c067831900ea0ea43eb83b1037a1ed43f68075013205b42a485eb0c5a2f1c2cf81ae82db01d439286a7155e05b428689a50f2d06f603a876907660ec43fa81bd08de15dc2c541bd844208bc12d40cf80ea0b8c3f283d10b92033c08a8935065a22243bb847709622f1c0de829112ad0dbe0dd81ae819f1ed43f280c70fda033c2e487e906de18b428683e505bd0dbe5e3834787ae0cc623684630cd5033e03a87df019e0cbc19840cf8fbe0d1c03a836f0e8a0cc403a81a5019d0dbe03a83f109661ddc25681ba868f01d408a833189661dda139c477066107be2e4837503e904b629e859f0909031e03a81ef09f619aa03ac7d900ea031c1a3862f0c6602942fb82730fae1fa43358c8302590d1e3f48075018e1f6404c856b0bd61c943538c210fae1c6c37b81f106de128403a80c70fb202642b585eb0e4a1a9c61087d70e361bdc0f8848110e6000c3cb87ed0d320b5c1ab8346894301d406387d9013215ac2f587250d4e30843eb871b0dee07c4255836f8fca1a64171836f0b922ba21a3c5410cd509ce2fd862f0c6602942f083bf04e5031e1a384470fca1ddc063807505c612c423b85e7094219ac231885d0932172414844a189622f1a1a3c0510f69031e3da80c70fca014422340c78f6a031c028877685e719ac0698940818f01d417187d9018e18bc31980a5122614dc5e385e1070a19ac1aa86210e5e16340a98484818f12c406387e884e7189410cc3550cd5031e5e385c900ea1f5c16082e30fb2198423b83470916031c057855d04e502f605e8bec80eb1f4c03a87e5043220843bb4219843212cc3ef421d91061c6a10cc7d90fa601d43f2821d04321ddc2e684b1178e0d1c23b848b05e6183223fc1670cd5119e1f289a888670f5c23642198fca08643bb85cd059e119c219847f05fe1b54070871503b712c45e3834708ee179c2e381db0cda27c4231872e88ff1ddc3f285cd059e12c45e3834708ee179c58b886c889f088c17844338b9a033446582fe84331ddc2e6821909622f1c4dd42198eee038406687150432174c11ac22f0435086616783290eee03340708715043208d42588432846b18bc11a87ec88671ddc2198b4303260de43eb8357178e0d1c3f4844f045a17842ae87ed071e06aa227c21906521734167831d09e60e1c21bc55d035510ce19485cd128a0c6c301421d90421f4a03ac7d309460b3c223832b0fb2129c02887df089e289403a821c87c7117c3354201894e1ddc28e87de818f0f94100848b11c61b9c0638777096614bc3ef4331883a118419888ec86ef18b424e40bd85c6051c1bb80df017a19aa198c18909510c6e47f80e10dcd0c66335831789ae11e45e7431589ae283a17ecac502d90b6e42f87e4855b0f5c00b420f81f62e3c2f38477007e2f3424c8955089e) (ReplayFast.packedGroup 6 0x17dc1bc83bf01fd00e61e3803905da1e1204bc46308e100be0178793004a1dfc17981b70ef20a441ba877d00461e3c0fb80970eea28a435188c1040a0f5c2358aeb046509362e4831484670f5c11184e4840b0bcc3c284a70b461e2a04bc02f0f2600943bf82f3036e1de4011878f03ee0a441ba877d07020d5c04c82b50c321a7435188fd118208cc3c28569094e1e2c23b85c90916238c4918287049a2874291859f07ce081404b4233804a1dfc15a85f307ae15dc2cc857b15d613942c2848504661dea148cb010a6e1e2c14883d7094e1e12148c2f30b12296a0dbcb01116900be17985f714b60d54017860d0a6e16a4310858d036d00be52d835508da296c1aa85f7084a163431086270bc21d343bd802f0efd06de1798396805f00943c983050c12182c52d878f06261e2c18c8479005e1c944968317036e2502017c0250f260c4c18c878f004622e435383dd0ef200bc1bc82908627128c189429185221df2189ca5b0c16009418987928633296c3c585f706aa0492189c355094e10cc3c24311925a1c6c37b87250d4e15740fb83650d310bce22f8a5a85db12b42fb85e114b60d5422f862500d61d62174c1f700450b962e885d305bb1e4c16dc043176e296a165c35301950aee1118558851b1734447421d869226a2012c50b0006009420182ab17a90096012862f0ba21e3c291855d043a17aa143c1af03a50a0625387fc83670f5c0d9427386a60a02134c0510fdd09960dd84770921096e400813b05a210ea12ac85f18e5092610882090492014e2b5855b18ce1e3c11b832105e201ec35084a5075a114c38280f900a60e2c04242498422319c25881ff0a3108de20e8c668467139c1ce861c84370054005801307f90866255878e83cb0eb420041db8bb62fd20aec99902b907562c28784839706d44fe41b38b26005a0d8c8010ad21fda0d1c71914c90686163839d13dd067625884ab0ffa12cc19187f682db17245e38bd50bbe0d4c476842d08d905862ec83a509fe140c5f7415f96e61fc20a2c1450c49055e36c84c082ab2354011413387ae04ca09fc3d70a762bac201813384460c42097c37f066a06ec1f640e7846225140734129968e1e64081c6190045039e47f88490e6e1c3206ac841110e0bb43d740bd894e12b429185d30ad2108407387190e4a1c6c37f88b90d4e1bdc01d8b2f01aa25b40d582a7096602f206ec5f7026d02f61c3803f020602f43dc80dd072a1f4205ec03f02060e1c05e80dd8bbe0d4c24a85bd026d02f609480dd103a14041c7812f017904a61ee839500122012081c387060a037408181330f16179c23b88ed06a604a43c987790a0204be0fb81e482530ca41678a310d021b7a081c775171e1f22073c5d30bd503763df880b02661e0206ac569080d02f63dc877b0576201a049c7750f2a26fc3e4402f8f161de4017877280c30d8c2f9842b009a04ba015c1a30365003e013800f00560e0441b8381185a01842718157035d01861c085c909c617c44dd402b801e17242718c3118d1003e41e802710ce008c0158093110e00643fe81f715d6127437e862d0d4e222c30c800f105500ae1c0886700562054090878b09621462015c86700460c140308c73056a0b943c584b1056a0b942a78019070206d4084855307ae127c27484850eba062c26283cf02be058409f802b01cd0186433854f111600643fe809900c217ac3168093836a04240d74061860a221c00c87fd03ee1c94353861912ca20ac05781b115d20184082833d09d21d740d088fa804f009c41e84ad036a04242b1847080c302bc3c581ad11f61d72013c027070212cc189877e804f018421080270125025e10f82548127172419f402780c2009c4d285f9002a034c25780dc80eb17ec417406196ba31a2013c5c909c630c429b4023833a0c6403087e5088e025c3cb802306ae02f43ec80750faa024c08187d7058e0d843e985cb01aa14c40f1876104621fa401385d70605009e03080750642107411186791266075401386e6820717ec049809700c2008c1ab80bd0fb20bdc3f487b506361f4c45a8335109605542a640938cd60e1c03087e50332008c1ab87e908fa17e408280970f2e01843f28421017a1f6403a87d50e86183445a85b10b521f4c1b080bb0fae0bdc1a8813f0f6a2abc049856b14be1254205841c812f008c1ab80bd0fb201d43ea850d0cd6136c30685b1012e0e1c0948c650eee1f5c0d6839d07de1fb42c78876812f02f43ec806102da1f4c0818777039603e41be809706721ed20e5c66b017a1f64011835709b601843f4816d0fa6143430685a902061ddc23e80750faa0afc165846109361ed420b8264825301840814097817a1f640d6802306ae0fcc04b83ed0fea04a41c383a880c3008c1ab80610a1a31a2030c02306ae1e5c2e481db00c21f4c1b081cb0fad076e3cb85c900460d5c05e87d903b61f5c1b087d3112e0f5426e41db8b92008c1ab81cb87ca16aa011c023033b1f9425180bd0fb212ac3bb81bb094e1f7c1eb83e308d505b64b980bd0fb2143445a410389561f9206ac0bd0fb20cd42e5837f05f20bec06a825a80470c6401183d706622f1c011c0230fa6040c05e87d900c21b8c1ea41038fa602f41bf87d8818f16cc0dc40618b8a018412d4057866a036402b823280c3173420880e10919008e06387ed0632)))) (q (q (q (ReplayFast.packedGroup 6 0x175406741458036032400b83530bee04dc2ef86210532164c2388387042215942ea8083019f1abc32e8547082e2a9455b816e81070d4c2ef81e9153203ac1a5816e802f005c00d8083019e05340a281bd02aa0e5442041458c5e207c2e585250e25033e04182c702560c0c357865d019e020c09581bd0a4605143178840828b148c44a412b8712271a041c0170192006c108856503760cd404186af0c8e1a4419a829d047a011c09380f90e89020e00b801b0192020c19a81bb0462051409582b90e8a03e434a412b866a06ec1188305055204ac1c38acf03d203ac34a4145866a0f5c0d48745055204ac1c38b73105d020e0648017003605140418264828b032400b8335003606ec1e88019094e020c4378bb306ce098441240838192006c0dd82ad0036118c0648017066a06ec1bf83f30cd60a745c44017807a032400d85d502be15840aa87070e061ac43998083100a18bc5d987f30fe206ec2fd83750a6e047c25387f707ae005c0d484e70e8a0fbc1c38bdd0c39020e0af85610e0e1ac401e80c90036177c1a980830fe611343f885f7028a09cc3fb8bc70501020e0dd808282bf00f4400408386a611c40418387075e057a041c5df097a2c3a01ec0c9003608442b285d5057e0644041803d02e618bc05285df06a606dc357865d0a8e105c24a86e9154a068a0dbc303070e03720b9c841007b06dc44a81730d56228c01e81579452008a01ec5d50aca08440b986af0cba151c20b86ab1146032400d81bb007a005c24b842507ae03e4042874502ae0fbc1d58c0b042d055e1ab8aad004500f600d85d50aca08440b986af0cba151c01e80cf0b421ab439980c90376139c1d0861d0e8a0e1c1d183a502ae0fba0b9c0c9003606ec15f82110baa0c14511830f060603ac0b983870746055c1f7874505620e840d9803f092d055e10885650baa0d5c01181eb155a1a7435186ff0c8e151c11c823b0116109c0ab41b78192006c0dd82bf042217542ef835308e206dc187830301d60e1c4e041b786a6177c2b286af0cba151c20b8aa5092a2adc0d1c5af0a21064600d85650baa06dc0aa8a650e321bfc47e80cf048a168427383530c2622520aac565032215820a6c1551129047e00c87fc8037128c00d8887029a1ff4041c56118e21c0200dc1a30c5a047c25680c90aca175400d80eb03aa00f41fb841708321b5c04186af0cba158444a85df11da13ec5894083823e08442b285d5061e0c2432f80c3058e1b441c387070e02020c34586f703e608ec00f896283ab08442a387070d621a2c18783090186075415e82c7070e177c2fb81d70fe617341b381f483af17dc2ef81ef112e1fc2041c84104b620ba00dc477034618b408f84ad0946032410885650baa020c2a387070e021ac434586f703aa236c27d8b13020a15942ea81d7161e0c1415f8a230035075e29185650b9a03645ef848c83ab041444a88450ede006c402833506fe02fa00dc211165a07c400d8252810711dc0828211082e106424d81d50db616e42ef8669112a158444b8707100a1a9c35882bf14be020c30a41a3894608442b285d5036e068c37f88fd019e15842a3865f0b42105c075824509ce184c443898d1129075641e898d1089068e2b281a2837b06dc2b281bc823f159431981b7023e06f65fe81918dfe068a08fc633042215942ea811f037a151a08fc6330aca17542f5863303221c94345811e836f15942ea86a9036d06462b285d508ca1bba08fc4ad08321b6c1c9803d072213c42b2825f011a064431985d5023e06f637f81b78e3217aa08fc4ad0aca18cc25180c9019e158453285290e321aa408f851309ce091208fc4190dae0fdc08f84f7099e040208fc4cd0203221c4df87ae81ff047c1f480470379032606484b1095612cc0aa8887064621aa064c0c90d5e197408040c981921de40db85d504220afc18780eb005e159453284ad0c5a071c3c287930bbe11dc1a585c9055619c424340c98baa03fc064877e8183006c0418635018106de38c86ff020315843c740ff94b62c0445a84d701fd03f607e877481ff1e2c251802e81fb0dfc1998b9111fe1a042758a7c807300943bf4005805e071c3c782ab000a1dd42e480390efe00bc07e835706fe0dd430287790efa0b0416f8c7f0c5a0b7207ec2ab0b922daa02cc2ab036d001601c877f03ae1df4196802f000a0dfc3bc80230f1e07dc30c86a31146230438d82b500b218b43c9891305da2d7c3c281df0fb5016617285eb0aba15a40ea4005805e00e43bf832d10860ad41f580050ed20ecc04a85e50542214201cc0250f2603f43be80390bee00bc3c780250f260efc311857b0c4a0a4c16b83d105ca0bb4496855d0a461e1438c871b0dfe1bdc2a18209175e09040c483410f9e0b842bb81df03c6016207ec0390ef20b9407f80fd0c5503fe01786330bd61c9435389f70c52008a07ec0250f2617dc3c782ed0aba1e142aa8551048e1d6201cc2e500721dd4064c0250f2603f43b98023005e065c1518369019103f62e58383043903260128793005e18cc4b6856505b500e616785cb004a1e4c017863305ca0ca4614802301fe1df41ad80c90ee6065c01c82ff09d61e3c07e80850f9e0bb40808785070e10dc2ff4039805e172c0128793040a0bd401c8100840b0ca430189450d02071a064c3290b960e0c064860281ff) (ReplayFast.packedGroup 6 0x1a9c17382ef0b4a02bc3d7801d0f5614e463e89fc80671e7c00e87ab0b9a00cc3d4871911fa02041d682d3011e1e54194827702d21e6c52687b306420e5431786cd0af62654447408f8046020416983ad003a1eac3cf808f0bf60a32047c79d15f602541c3838f0aaa1eca040c01d0f56022c00e87ab0b9a21944dd4033804600cc3ca879f01021e7457d8095070e0e3c1c487b30f360d34167808f0639025615187a90e4a22e41ec86330c5e244c3d989ff0195023e167879f00661e5415187a90e4a1a2c00e87ab0b9a0824113808b05fe078c50982388117036406680e10e2a1a02040c2a30f521c94345801d0f561734168837914aa23fc57082fb0ee603840f1871503ca19640e7844f0f4900ce00e87ab0b9a039c1bc879f003a1eac2e682770f3a02043cd822d059e00cc11086a5030e0f2c43286ed00e5021e23b8460810300743d588650b9a020406c8135091502062ea8389058e1ea438c86a9061a03ac00e87ab0ee611dc2308a0480bb08bc02d823501561db201bc1e50089007600e80370f3601743cf83750242059202ec01d006e1e6c0aa84f5055e1eca01bc7a90e361bdc00e8155090200dc3d7856b064201743d9885f0f3e0dd44f480810f320b240118521164d02060aa84810f5e01743d9885f003a00dc2b585d50f521c6c37b87250d161a5c353871911fa1aa41a187a10e760afc46c8a5f158e07c405b80b301020e8c1d2808b01860584105863b0d1e1af41b6838d054a09ac086808704f1022e0f8830701de077411c86670116134a040c7830f46082c106863b0c7a1af4385866706da03bc1c680c70afe18742d08b2680bb055400e85fb09460b2a026c5cb0e2500de3d7803709561e5400e83430ee6023c3cc87a9028a1c9201bc795003a1e7c17b8164803b00741ab8481009a1e645a3885f0f6612ac3b9857116860dfc3ce81550f521c6439286a911721a2c02e879b0baa0e24163830b061a03a42a883c90f5e09f404087950546277412481ed12e218cc11f816b006d02060aa833704ee070c02d817280bb0074240804d0f322d1c42f87b309561dcc2e58155059e0cac30d807700ba1e54352822117a203cc38681fd03c101760268799003a2d1c255877306560b3c3d487250d162d0c151805d0f5e15ac282823880bb2d0c0f687ae809b1ebc081879c803b1e7400e85cb0f32040c3d7401d82aa05dc3cf879d02b21ecc01180810f3600743cc87af0f521c6439286a90d16278408580eb041201342b581ed09561dcc19a805d07e60a7411f8047024d017625181ba809b1ebc3ca815f04ee0ad41998c2304ba18441f5809500ba05f40e08232803b0b1c1ce81550f421cec1af87a90e321c9435486b30d4e042c0d0804d11c2007416282630cf6299a040c1770f3e008c3ce808102de1e62040c1770f3e04840aa8481059e2d140548081014e1a920acc1550bee05620bbc155090215c442f87b302b3032c0ac89a882ab128c0aa408f866e0de4047415582aa1e7c3d4871b0dee120442f87b30f5e27f42af845f06aa10cc3d2417591be008a0b9c4a70f4905be1af82c109021ea439286a708ba289c08a879482cb12ac3b9415f8f3a112c3cc81038f521c94353810282ab128c25584a70ee61e940aa836e82b312e44fe408187a22d1c0ac80810242193a0aec6a70dee1a620abc3d1057e0a14559800682ab117c0e5414d86e2053434d82b90e7105361f680ed0d350516353812f87ba008a095c2bf18fd04461b2802282130d5459d40ff82ba0972078c01501e103e610c888681e3004c00584f881bb0364340409189b60242064c47702c9031e0bb817480cf031c3dc806709462054256880f09621dec0648ab90b9202645ea881908060ba41cf40c98c5a18cc40e8913101215dc2ef82c316be206a063c0670946205423b84b10ef615942e489bf0f36206429181f1018e248c1ab836b06c2143a063c4a315722052033c4a3102a11dc256880f09621dec20e832108c202ac07c80c90e520794033811114de0894178807d086a107c063848880cf12c43bd84ad101e0c8405581e5044612c43bd84a3102a12b4407847708c203e4190841d087e0114033829708de0212067c3210156107402d822f046a28443b640c98b922852060c80900a21ef200dc5650baa006c2f54065833a1de201ec79f094626fc41e401b807a033c2ea856504221c64354810b0e4a1a2c32586a701ba1ecc00d82fd04221aa4085888b0b920b1c181812b020a1bfc064830f01d60e1c1828a230736201419a889706fe036429885c505a6008c07f82f910fe06340f1848f0472073426582a50182019200dc4a30035037610887190d52042c02740cf8036084438c86a9021603c401ec719058e1aa41818387002e15ec01e40c987ee0fe42a2403d8bee21da00dc2c70e321aa418183870422042c39286a70686005c2bd8231007a033c064801b0f2629744898805042a22d2067c38701ba04aa064c01b0f66244c57a8109134a2d82041c04f0f6500f639286a702ae0b1c38c86a906060e1c108810b007a04ac0978804807b0b1c38c86a9036d006e1a98626802f006c00b85df06a600f42b087070d6217dc09b838703d203ac24c85af028900f601e813b0036005c2ea85f7026e0e1c041801b0192005c1a981370bbe188414c859308e200f409d82110aca)) (q (ReplayFast.packedGroup 6 0x3ac4358087110d02f61828801057e26d409c838718c215942aa400f910e037c1ab800f06b620bc168809181222c4a059c887014b128c010409d8c5a008203cc335029901ce15883eb00bb114c14a807a80a700842b2856b064208dc2b7886b0ab6128c25888870f1e014c23b85c9037202ac50885f903ca0764382403f89b60072017c4d9003900ae50384b1023100a61ce84c6804300a4017802b140e008422f85908053008400181bb005100ae2e4802108be0c8c0e94003818601cc032805d013a002401580c300e61fbc1ca802108be200431785f9000614dc1ab80bf0ba20c5c1eb81af031a164c01f81aa80e70274004805d0c5e00842fc80030a6e0d5c01184790b9200ac22f8073005e23a418b894111c611440d780af023a046c0c681a712ba21ec3e687b900f20dca039c09d0012017431780210006008c015807310321cc425981ff101d01ce2fc853706ae041a02ec0210bf2000c29b8357004611e42e4802b08be030c05f88410fe620240fb82bf05ce1a8c46080b30ad215ac41b87bd07ae06bc01f846d1282164c1ae815b06760f4a001c02b0042027400480c3014a000c3f9883d00ba00ac04e80090042030c001883d095600ba001c62f0006217c21187fd102a0e545c1801d08c61422035c7f7017a200201fc55b0aba1382015c02108c611f42f3802b005e03ec24c402b80d6008422f84630bf211f426485e708e211b424a802b02a60f5c01f8453045218342ca85ad00e501ae082802108be118c2fc847d099201ac23840c38042030c22f84630bf211f4264813d00520414035c17900d606fa061c5cb0042117c0178283013a002400180190042117c2538591106d017602e8022817f008422f85970b1102ee08789ba815b18bc056872517fd0296420885f110d011e2ae85650f990086023802116260054005801307f615a409986e480430084023c0150016004c27c80150016004c1fd83fd07fe2c4c011817b0eba129c4c08a4302660f5c06b84391646148c59d8047164e07b41088638813b0d4c05280bb025a02742dd40bb81760d4c21980a588be005400580130bbe029205dc3530bee049432184a70a3e09ca008c53710460de40088140814b0ffc1fe8442812f02645aa40898112324c04b87c9014a12b43e1847709621dd406c85cd05121232052c0970f922f1c05280950b9a0d5c14187750966064c3e1816d00121f34317838f00f206aa052c5cd0ba2174c48984f2812f1204044885f0012177c25587750ae2128c25383530f86188409b8299036502561c1801c81130dfc3de408386d2008a03cc5690f86157403c81ff04a901e600489130212032a02ec1f70012120442f805d01760dac04184a307ae01e43de80c10aee016c01a82bf088215742918403011101e6240885f0176020c25181f70ad601e435188c1027d020e253883680bb0024240885f003a128c2538837036a063a01ac321083a0174374800a8067034c00e4009806a0024011402988be025a004c009100a00a41b580828053225405f888b0012201404a87d103d600cc15f82e711461c6c25383050ad6128c01480a5108a06ec10a8b7a817f02543e8803300122014240889503e215ac01180a911b21a8c4608477166a02ce2e4840481530d9405f4095812a00cc0048805057e2254054884503760ce415a83f307e20d5c011838711be1a7435487a301d617040e2886e8153025444a80330012201418280a50152228c38d80290ab615742b4886f07ae0854236846b02fe164c3e784e0815300cc004812f10090176190805c812b22546578009100a02540528845056a0ce42e484ad10de016c2bb8477081102562408009100a025439286a7015202cc1e88023017f0dac007801c816700cc0048805025e2112054c0950e4a1a9c0198009100a0afc0ba409580660c1401484ad0aba033c4374033806a00cc3e880511039023e188802280672074019808f108a14543c980a90166025444540b3978e17241b781d28153002440285150f26023c422832f0132128c256888b10de17241078648812b129c28e886e811f002405288048067020c40e8009100a14543c9808f0e4a1a9c44a81f1012a048442288730066222a04ac08f0e4a1a9c004880503e20d5c177803314fd023e0048805013228ac2f54009806a002443784a7001221bc44580d9095a2f1c48982010cad013e4bf802280130024422837f006a023c4458009009e2112047c009108a172c1bf89130c1a0664622404f866a02fa004c02300122254047888b09561e4c091881d0fa215ac0f682a3009e18cc1eb80950dfa1a2c510823f0446011c20e843e812b2254027863300121f440f6856b027d013e00487d10546023c44584ab0f26048c40e856b00521c9445c87fb1066244c1688379009e00744bf83e1141606341eb838712ce11ac5608142811f00d40c2808f0c660c8a047c0090fa2048c40e82a303da15ac532872511721a2c510804f003a0f840ff40338a2a1e4c11885c9006620144898b3505bd00ce2e482cf0246224c422401d803a023c3ce83750065023e3d787a90e4a1a9c01983d10252007600e87ab0b920e9a040c57700bd015e03b8056806700743d588650f5e00cc291855d0f521c6c37b8533080600743d585c917a900ce3cf80330f32008c2078799069e1ea438d86f70e4a) (ReplayFast.packedGroup 6 0x43c09b872f096223cc0c0801080df0f340774061826a04940a6404f80860532012c2b907e1000605a83d100020092016c5c910ca056c3064025862e1162000c021012200940168061016a00041e880ad032e1724317806f125a020c39280511172013c3db406f88ee28540aa806f01560c843b881e50891020e05a80010fde0e541e880ad032e1744317855d010606aa000c3d1015a065c23b80870162023c3a58000811f11dc04740b1811e202a043c1110ba218bc1ca810d010e06aa047c08f0ae500061e880ad032e019c088862f072a000408680878aba03ac04340ad8b9200cc017845880c3009440080b509020f4408080cf032e044442b8767020a18bc05687cd00a220641ca8001020e036c29f82130d861b1401186a911fa228c3c4859b016202e406389f301bd00b605a85c9004a12042e8862f005a1d9c42b8801105e0444160838f0be604040cb80db08ee047409186c3117202bc05c86b311fa26ec2468243068a072406984cb08060524133850708ae0182016c0b50ba218bc1e8802d016617ac4968c77019f055420e83210dd102ce31785d1016a00b4059838f0b921c9445c8b49019d038e4968648819f219401989ba81671fc43dd811103e209b2016c051005a1724059803309160a2c24440b38f8217443178af9032e06ac2ae80ce813f124c010402d87a2135c22c4025805a009403fc4b1004100b605a80d902ce00b203ec819001e210203dc127001101de03a812711d901ce092816080d30b3c54a405d827e04f4042404582522c4a00ac125026a054a009c027008604b44898009026e009c021812d1226053409e81350016086c009801503ca011403e8277045500de25180a8804f009c02e837506fe01a40398077044608b4005821b002600da03bc6050c120c84125407380d201cc02e815906ea009c11180770e8a017c2cc8609010a01fc059809f00f608940438bcb057502ce059821f0aad02ce2fc82230642107423e807b041202cc27384948167008431680b3014e012c16f88f10f71029e251811e80ff08a429683b104e101de2fc807300fe11f403b407f88fa01fc013409f885a093203fc4fd0b0501a62c6806880ef0624137406980e601741bf8159004e182403b80690cca059c126841101c6029c043406980ee163c02e86090c0a114c0398159004e29d441880690cca059c04f8479010a14ac1f88113010d01de28b802680e7182c02e403185f624ec465803101c90176013841d0642009c111805d0b5a01140b9817680bb05d42fc81730c1a00fc25d817902f605f402e80210242071a02ec02704460084115872b00ee01fc039805d07de057408b846082fb0eb40ec417b82f205cc013821f02f620a4042417b856a00840bd817d07e60ce40e3417b8042239c0e3417982e6009c111807b02ef163453b4175802a004c005817308d200820b9c027004205b40aac08702aa01ba0b6c5c91791009e0b985c9004e2f240b68020819317246038b10804f0084013837f0a95009e01180210c5a02640b985c909020f4405480c918ce07ac2f587250e361a9c37b82ef14522ab434c886b105e2064013837502420f12064c173090202a42e4802102ee07dc0ba87c3019205644328914819318b4258878505ee045433b804b101e1a742f9839d019105de01084ad10d505ce0b98175895a00820b9c69f004105be19c801d07e505b6256898080bf088c02f4169824e01d447941658042029407385c902ca21042b581f102d20b7c3168b0d02d704b40218137001105a604c85fb1226207c31682c118310596052874f01cd00be017894082c304bc0a64155831205520afc1330299051e0a3838482bb051c0e040e5828e0392034c14700d100760d6801c82b70dec00e4159870200720aac60f09510026310800882a71894004414d8c4600220a2c6270011050e1e0800882830f0c004413f8772002209ec3b7001104e61e38008826f13ec0044135876a0022099c5870011010e02180088263187c004412f877e0022096c34d001104a62fe8008824f177c00441258bc20022091c62f033d04763178b3082370fd426141198ba60e7a087c5ad0cd9043608883ba821304444524107822229c2040c2b70101040e194820681e704c407340ef8b9a0a0a074c32f04ad02ae19080aa81cf030c41e40e18c76149a001c4b107a2000a04dc327059e106c04d831e81bf03bc5d440d782222fea069c5d11679034625180c28197174c2b282a312d9030e01180c30f9231cc06580b7016a00242aa811f08460d9409c83bf1029030e4438023018602d4004804301a2205405b88870046213c3af85f70aaa047c2118551070e1d4c1b287cf000202042b4886681a3008c44380b500121784010811f08460c4414940cb910e008c061c0210622047a05fc5eb0e4a057438d40bd98e21c6a05bc633004102d626f8020812312c4012407586a60022029c37f05f1009e05a80b7004e0072007c00f00a60082007c35706d20d6c1b2801d105e200400782d10432034404840538c660a8c05f882f00ea030c0298565069a02f402185cb0c421c4c25c8b1281870a8c05f86330272200409d882f05a20de403a8231095a128c435888709621e3c23b824f0506036450a84d70602080c46581d1030502fe31985d5058e006c3f183890d861aa418684ad0946))) (q (q (ReplayFast.packedGroup 6 0xdac0064009801212b43e14011802a000c010800f002207b419a8913116a0dfc0348019164612e401583ed07d605140d2828e80330dfc19a8a6d09460a7400c83eb00ae0172008c011000600540108b3f1676135c4c2402b827e00c402e40158006004400a802b004a003c0018021005e1fbc10881ed0aba148c29a86f509461ff4064812708ee0dd40ed82c7005900be010836b00ce04ac007402b8006004400a80250f6e0dac007800d0f710096012813312260182012c32f026a049441880250056021200ac00300220074082802f024a04d41978014805f000c0108159002e006e06480a6802f000c010800f02ae128c0548c7f012500561f88745056200aa008c00f0006016c19c81150a460ad42bb82cd032a004410481e307d615742e98aeb0dea1bfc2a2841706fe016c21e89468013007419c815907da01140b740038042000c004800b895a20da004c003001201fc3bf40098042005c00180090b9608c448f805b0946039c06c891d08ee307c53980f5142a21ec1fd400980061fcc00b8035001e005c118802300061fcc005836b001a0302001c003002a008425180e7062e03c2001c0150042003c001800b00460da40cb8017066e244c019812d04ee010c02586cd0012211c0c587cf003611cc02a802f115d00ce31984ad0aba174c0fd825100990056010800f0006002c01180170842244c25180e7002a15dc09680430d9a022c02840158c660da40cb85230aba174c496849d12da06ac38c87250e3607e413a829f054e005437f864b0dee132c267803b0a66103420186cf008e13440578171029500562e9855d0a4618cc1b48197125a06ac24e87190e4a1c6c0f381f904ea1bfc32586f7029e054401d8a4102e2028c070401193b603fa001c0210c66003c0058023002201940018015000a013a008c017122600840688633001e002c0118369032e00cc13480c90baa051c01f812d0086012c0088387028206ac3e7808500be06c201fc01704d217543a3802101a21204319800f0016008c1b48197095a148c2ae892d00d606ac4b687190e36016c2bb839107260a7415386ff0dee149c27886d30e2216fc0f181f904b214cc104840d0a8611142c040338c66010400ac1f71226035c08486450aba1b1c0258387013d002e010800b0bde002c0198913002a00fc07840338042002c0078023122603c403286330e6205aa005c021001600f2017c04b02721792005c02101a2172443280331226011c01784131282002a017c033005e19c2028c5cd08ee0aec175848c809f000c3bd404d80a2203a023c5c913f21f7422a848e808301440334017802e1ef400180170f7a244c010800f0eea008c023804d009e1edc0448040809f0da40cb8633013207dc188804b070e036c0d586c50d8e15a4451871d0f86035c07187b8809b1204049404781a21ef2020c16d1675005e01084b10042003c00b8023054607b4020819706d218cc2b584ad094625fc38f86c50d92028433786930dee1bc400f827b071a10a408d8063011a133425a814e808301044898021008e219400a40478946039a020c01700460a8c010800f008e065c1b486330ad603444b6809900821de2025c12d009d011e00780171226008431980d10b92219416f8779161e00cc0174005824a0012020c633032e25b425685d30082025a00bc00f00421dfc02387d9002e02940cd80e6802f1fcc1b584a302ca039c00b8809024a059429180990ad62c9c63f86f5057a0b0437f881f01f62e3c09788bf0649005e1b5891310c2005c1c3857b024e0532023c021007a1dfa020c6490fed00b602587f0805703dc074816305b2317a00dc04304ee166200ac5cb012a1832008c0710286057a007c0151082004401080d1016e008c00089131002000c3c7811100fa003c40c8041028e065c09780730086032c3e387cc801f005442080110042034403e800f028e0102007c023002a210400787cd0022008406880b70002244c400802d032e12b4435812708ee006c1c381410286043404280eb010204c424c401b802a21040008127122600ac0a940158022005401084b10f1e0ce425188870b9211dc58982b50035010601080410042128c080404189621e3a00dc01b062d005600888010fd21f3404c8041008e0dd4302882f1452228c38d85eb009a2064010862d162604dc00a404d8f9a0104008880101321fa40238375105e28a4451871b0bd61814010862d162601bc09b807a808f0084251807d110d01060238012803715dc2ce40118042006c00884a301a9006e008884105c604ec00980750036027448988b5162612ec02687cd1722010409385c6809b00444208913116a0dfc58984d7110e12e4034881900de12ac0a2878f027e017419a80318e8a19fa00dc0111082004c03b87cd0062206400d882f009a01e43c78b130956135c44340318022210403a837f05c604ec0908327006201f60b68b1280ef01d4008884106fe0b8c09d833312760bec64f80c5019a03e203ac2d505a61c142e282e30276128c25884ad110e1e3c50a886a80df15ec00b804280d304d4092809a808b0acc02e401180220294061402b826e2c4a008c01100de1e3c00083cd0b9a00ac25889bb02d201dc03a8bd5011610bc218842d020602ec242401180de1e3c00083cd0b9a008c1e887cd00fa049423b804500d2) (ReplayFast.packedGroup 4 0x20343db4007820a003c002800300021fcc009855d0ba218b42f587250d161c6437f80070f6e07b41088b191442046413f800984761064152801f0ca5001e0028003020a003c00087f3002615742e8862d0bd61c6447e86a90a4608c41cc85f313c20b1c08584b701d6169c10484e708ea0b343b54005800600141b5800f03ee18b42e880070012002a003c005000e0dac001862d001e07dc2e88009817e000c007855d004d001e001800506d6003c0fb862d0ba202fc007855d0ad6001a002c005000600043f9815900360082002c005004200340048012801b00240018001006e0592004c00f0006174431680bd182100160108009000a000c0138003001712c401c40098042003c00181f706ed001601080050006009c003c00300021ef401a800a800b001400381570042003c2ae80030ba218b425185eb0e4a1a9c05488de800f00741978159090500160018001007a0082001c023000a004c0014005800a002400180210962244c45a82ab038d0016007802100060024003800509621de2002c4b106d60014006877a800f0194258815907a200140038037001900260018009066a0dfc01583eb01da0fb2004c011004200242a5823100060054012802e802b000c0ac8231020a048400b40098006003c0088021001212b43e187f7009a)) (q (ReplayFast.packedGroup 3 0xc000862d001e002420a87750e7e0042004c55d03da084453281190e321c9437f868b04fe2c640048a2080230cd42e587c9112e036423b82d30092014a006c00b000a128c2e580030002039c01c84d50f7a03640068011001e15ac06c80030c5a299438c871b08ee03bc19086f7091a100c14d857d0052207a006c00501b20032008c3bd10110036001862d001e046423b890c8017001425185cb0006000411880f3082a002c118837f172203f403688ff01ba15d41fd848c8017000c0008005094603cc0cd8038800f0dfc002c021000a01940078005000600043f980130aba174431685eb0e361bdc00387ef022a) (ReplayFast.packedGroup 1 0x23004212c400284a300160034004800700060004013400980b21e2a003c0050946001c171811f02da048459140018b96))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h44 h58 h60 h107 h118 h120 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4028 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z912 u86 86) u114 114),(R u101 (R u65 Z1704 65) 101),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z331 71),Z4130,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1135 7),Z2117,Z3506⟩,⟨(R u107 Z538 107),Z1339,Z2432,Z3786⟩,⟨(R u71 Z742 71),(R u126 Z1542 126),(R Z2830 u56 56),Z3946⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4051,(R u1 Z41 1),(R u1 Z41 1)⟩,Z952,Z1818,(R Z3258 u128 128)⟩,⟨(R u1 Z389 1),Z1187,(R u44 Z2234 44),Z3566⟩,⟨(R Z594 u108 108),Z1391,Z2488,Z3862⟩,⟨Z787,Z1569,(R u57 Z2923 57),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R Z1870 u108 108),Z3328⟩,⟨Z464,(R u57 Z1242 57),(R u101 Z2313 101),Z3613⟩,⟨(R Z646 u69 69),(R Z1446 u124 124),Z2615,Z3900⟩,⟨Z806,Z1594,(R u121 Z2942 121),Z3986⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,Z1023,(R u101 (R u71 Z1988 71) 101),Z3412⟩,⟨Z486,Z1282,(R u126 Z2371 126),Z3665⟩,⟨Z702,Z1506,Z2651,Z3922⟩,⟨Z859,(R Z1632 u28 28),(R u121 Z3038 121),(R Z4006 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4035,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,Z1729,(R u126 (R u118 Z3202 118) 126)⟩,⟨⟨(R u7 Z339 7),Z4135,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1148 7),(R Z2165 u108 108),Z3512⟩,⟨(R u44 Z553 44),(R Z1362 u28 28),(R u44 Z2442 44),Z3820⟩,⟨(R u71 Z749 71),Z1554,Z2850,Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4055,(R u65 Z65 65),(R u65 Z65 65)⟩,Z961,(R u44 Z1833 44),(R Z3262 u128 128)⟩,⟨(R u65 Z418 65),Z1199,(R u44 Z2238 44),Z3572⟩,⟨(R Z598 u108 108),Z1422,(R u57 Z2499 57),Z3868⟩,⟨Z794,Z1580,(R u121 Z2930 121),Z3970⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,Z1002,(R u37 Z1880 37),Z3337⟩,⟨Z472,(R u57 Z1250 57),Z2325,Z3618⟩,⟨Z657,Z1475,Z2630,Z3904⟩,⟨(R u1 Z817 1),Z1600,(R u126 (R u121 Z2978 121) 126),Z3990⟩⟩,⟨⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z4107,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,(R Z1046 u5 5),Z2011,Z3430⟩,⟨Z491,(R (R Z1311 u28 28) u58 58),Z2385,Z3754⟩,⟨(R u7 Z707 7),Z1514,(R u60 Z2661 60),(R Z3928 u114 114)⟩,⟨Z873,Z1653,(R u60 (R u44 Z3069 44) 60),(R (R Z4011 u86 86) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1753,Z3220⟩,⟨⟨(R u71 Z362 71),Z4152,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R Z2169 u108 108),Z3524⟩,⟨Z574,(R Z1366 u28 28),(R u44 Z2454 44),Z3825⟩,⟨Z768,Z1558,(R u120 Z2892 120),Z3955⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z970,Z1848,Z3274⟩,⟨Z446,(R u120 Z1217 120),(R u60 (R u44 Z2242 44) 60),Z3579⟩,⟨Z609,Z1428,Z2551,Z3882⟩,⟨Z798,Z1584,(R u121 Z2934 121),Z3975⟩⟩,⟨⟨⟨Z181,Z4086,Z181,Z181⟩,Z1008,(R u101 Z1898 101),Z3353⟩,⟨Z478,(R u121 Z1268 121),Z2356,Z3633⟩,⟨Z678,Z1496,Z2642,Z3908⟩,⟨(R u65 Z843 65),Z1606,(R u60 (R u57 Z3000 57) 60),Z3998⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R (R Z1074 u69 69) u86 86) u117 117),(R u120 Z2057 120),Z3456⟩,⟨Z520,Z1319,Z2411,Z3762⟩,⟨(R u7 Z719 7),Z1527,(R u120 Z2679 120),Z3938⟩,⟨Z879,(R Z1657 u128 128),(R u57 Z3117 57),Z4018⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4044 u114 114),Z35,Z35⟩,Z945,(R Z1787 u43 43),Z3235⟩,⟨(R u71 Z367 71),(R u71 Z1175 71),(R (R u107 Z2219 107) u108 108),Z3548⟩,⟨Z580,Z1385,(R (R Z2484 u108 108) u128 128),Z3858⟩,⟨Z777,Z1563,(R (R u120 Z2910 120) u128 128),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z992 u28 28),(R Z1866 u108 108),Z3321⟩,⟨Z457,(R u120 Z1228 120),(R u101 Z2304 101),Z3598⟩,⟨Z629,Z1437,(R (R Z2566 u54 54) u58 58),Z3896⟩,⟨Z802,Z1589,(R u121 Z2938 121),Z3982⟩⟩,⟨⟨⟨Z186,(R Z4092 u114 114),Z186,Z186⟩,Z1019,(R u37 (R u7 Z1962 7) 37),Z3385⟩,⟨Z482,(R u121 Z1276 121),Z2362,Z3645⟩,⟨Z694,Z1501,Z2646,Z3916⟩,⟨(R u65 Z851 65),(R Z1628 u28 28),(R u57 Z3012 57),(R Z4002 u86 86)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4120 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1099 u54 54),(R u121 Z2096 121),Z3477⟩,⟨(R u107 Z526 107),Z1335,Z2418,Z3778⟩,⟨(R u71 Z733 71),(R u126 Z1533 126),(R u37 Z2716 37),Z3942⟩,⟨Z883,(R u37 (R u1 Z1678 1) 37),(R u126 (R u121 Z3137 121) 126),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z913 u86 86) u114 114),Z1712,(R u126 (R u118 Z3192 118) 126)⟩,⟨⟨(R u71 Z332 71),Z4131,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1137 7),(R u44 Z2119 44),Z3508⟩,⟨Z540,Z1340,Z2435,Z3787⟩,⟨(R u71 Z745 71),(R u126 Z1545 126),(R u120 Z2837 120),Z3947⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4052,(R u1 Z43 1),(R u1 Z43 1)⟩,Z954,(R u44 Z1820 44),(R Z3259 u128 128)⟩,⟨(R u1 Z392 1),Z1193,(R u60 (R u44 Z2235 44) 60),Z3568⟩,⟨(R Z595 u108 108),Z1392,(R u57 Z2490 57),Z3863⟩,⟨Z788,Z1571,(R u57 Z2925 57),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R u37 Z1873 37),Z3331⟩,⟨Z467,(R u57 Z1244 57),(R u101 Z2316 101),Z3614⟩,⟨(R Z647 u69 69),Z1447,Z2616,(R Z3901 u86 86)⟩,⟨Z808,Z1595,(R u121 Z2943 121),Z3987⟩⟩,⟨⟨⟨Z261,Z4103,Z261,Z261⟩,Z1025,(R u101 (R u71 Z1997 71) 101),Z3424⟩,⟨Z487,Z1288,(R u126 Z2374 126),Z3675⟩,⟨Z703,Z1508,(R u60 Z2655 60),Z3925⟩,⟨Z864,Z1634,(R u121 (R u107 Z3039 107) 121),(R Z4007 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,Z919,Z1732,(R u126 (R u118 Z3204 118) 126)⟩,⟨⟨(R u7 Z340 7),Z4139,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1161 71),(R Z2166 u108 108),Z3515⟩,⟨(R u44 Z555 44),(R Z1363 u28 28),(R u44 Z2447 44),Z3821⟩,⟨(R u71 Z751 71),Z1555,(R Z2858 u117 117),Z3951⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,Z964,Z1841,Z3263⟩,⟨(R u65 Z424 65),(R Z1205 u56 56),(R u60 (R u44 Z2239 44) 60),Z3574⟩,⟨Z599,Z1423,(R u57 Z2503 57),Z3875⟩,⟨Z795,Z1581,(R u121 Z2931 121),Z3971⟩⟩,⟨⟨⟨Z162,Z4083,Z162,Z162⟩,Z1004,(R u37 Z1885 37),Z3339⟩,⟨Z473,(R u57 Z1251 57),Z2329,Z3619⟩,⟨Z673,Z1476,Z2636,Z3905⟩,⟨(R u1 Z823 1),Z1603,(R u126 (R u121 Z2979 121) 126),Z3992⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4108 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1049 u5 5),(R u120 Z2054 120),Z3443⟩,⟨Z493,(R (R Z1312 u28 28) u58 58),Z2392,Z3756⟩,⟨(R u7 Z710 7),Z1517,(R u60 Z2662 60),Z3929⟩,⟨Z875,(R Z1654 u128 128),(R u60 (R (R Z3074 u28 28) u58 58) 60),(R Z4012 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R (R Z1761 u102 102) u114 114),Z3232⟩,⟨⟨(R u71 Z364 71),(R Z4153 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1169 71),(R u107 Z2211 107),Z3528⟩,⟨Z575,Z1375,Z2459,Z3830⟩,⟨Z770,Z1559,(R u120 Z2895 120),Z3959⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4064,(R u65 Z70 65),(R u65 Z70 65)⟩,Z971,Z1851,(R u60 Z3283 60)⟩,⟨Z450,Z1225,(R u60 (R u44 Z2243 44) 60),Z3589⟩,⟨(R Z621 u5 5),Z1431,(R (R Z2562 u54 54) u58 58),Z3883⟩,⟨Z799,Z1585,(R u121 Z2935 121),Z3979⟩⟩,⟨⟨⟨Z182,Z4089,Z182,Z182⟩,Z1011,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3359⟩,⟨Z479,(R u121 Z1270 121),(R u126 Z2358 126),Z3635⟩,⟨Z681,Z1497,Z2643,Z3910⟩,⟨(R u65 Z845 65),Z1614,(R u60 (R u57 Z3001 57) 60),(R Z3999 u86 86)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1077,(R Z2059 u102 102),Z3458⟩,⟨Z522,Z1326,Z2412,Z3763⟩,⟨(R u7 Z722 7),Z1529,(R u120 Z2680 120),Z3939⟩,⟨Z880,(R Z1658 u128 128),(R u57 Z3118 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R Z1791 u43 43),Z3236⟩,⟨(R u71 Z368 71),Z1177,(R (R u107 Z2220 107) u108 108),Z3550⟩,⟨Z583,Z1388,(R Z2485 u128 128),Z3859⟩,⟨Z778,Z1564,(R u57 Z2919 57),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4069,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z994 u28 28),Z1867,Z3322⟩,⟨Z459,(R Z1229 u86 86),(R u101 Z2307 101),Z3599⟩,⟨Z631,(R Z1443 u124 124),(R (R Z2567 u54 54) u58 58),Z3897⟩,⟨Z803,Z1590,(R u121 Z2939 121),Z3983⟩⟩,⟨⟨⟨Z187,Z4093,Z187,Z187⟩,Z1020,(R u37 (R u7 Z1971 7) 37),Z3386⟩,⟨Z483,(R u121 Z1277 121),(R u126 Z2365 126),Z3651⟩,⟨Z697,Z1502,Z2647,Z3919⟩,⟨(R u65 Z853 65),(R Z1629 u28 28),(R u57 Z3014 57),(R Z4003 u86 86)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4121 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1102 u54 54),(R u121 Z2100 121),Z3500⟩,⟨(R u107 Z529 107),Z1336,(R u107 Z2420 107),Z3780⟩,⟨(R u71 Z736 71),(R u126 Z1536 126),Z2806,Z3943⟩,⟨Z884,(R u101 (R u65 Z1692 65) 101),(R u126 (R u121 Z3138 121) 126),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4033,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z915 u86 86) u114 114),Z1726,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1139 7),(R u44 Z2132 44),Z3509⟩,⟨Z546,Z1341,(R u44 Z2436 44),Z3789⟩,⟨(R u71 Z746 71),(R Z1547 u86 86),(R u120 Z2839 120),Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4053,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,Z1822,(R Z3260 u128 128)⟩,⟨(R u1 Z398 1),Z1194,(R u44 Z2236 44),Z3569⟩,⟨(R Z596 u108 108),Z1393,(R u57 Z2493 57),Z3864⟩,⟨Z790,Z1572,(R u57 Z2927 57),Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R u37 Z1876 37),Z3333⟩,⟨Z469,(R u57 Z1245 57),(R u101 Z2317 101),Z3615⟩,⟨(R Z651 u69 69),Z1469,Z2618,(R Z3902 u86 86)⟩,⟨Z811,Z1597,(R u121 Z2944 121),Z3988⟩⟩,⟨⟨⟨Z264,Z4104,Z264,Z264⟩,Z1028,(R u101 (R u71 Z1999 71) 101),Z3425⟩,⟨Z488,Z1305,(R Z2377 u102 102),Z3679⟩,⟨Z704,Z1511,(R u60 Z2656 60),Z3926⟩,⟨Z866,Z1638,(R u121 Z3040 121),(R Z4008 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1734,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨(R u7 Z341 7),(R Z4147 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1163 71),(R Z2167 u108 108),Z3519⟩,⟨(R u44 Z559 44),(R Z1364 u28 28),(R u44 Z2448 44),Z3823⟩,⟨Z758,Z1556,(R u120 (R u118 Z2888 118) 120),Z3953⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,Z966,Z1845,(R u60 Z3270 60)⟩,⟨Z436,Z1213,(R u60 (R u44 Z2240 44) 60),Z3575⟩,⟨Z602,Z1425,(R u121 Z2529 121),Z3880⟩,⟨Z796,Z1582,(R u121 Z2932 121),Z3973⟩⟩,⟨⟨⟨Z163,Z4084,Z163,Z163⟩,Z1005,(R u37 (R Z1888 u5 5) 37),Z3341⟩,⟨Z476,(R u57 Z1253 57),Z2333,Z3620⟩,⟨Z675,Z1494,Z2639,Z3906⟩,⟨Z833,Z1604,(R u121 Z2982 121),(R Z3993 u114 114)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4109,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),Z2055,Z3445⟩,⟨Z505,(R Z1313 u58 58),(R Z2404 u43 43),Z3757⟩,⟨(R u7 Z713 7),(R Z1524 u62 62),Z2663,Z3930⟩,⟨Z877,(R Z1655 u128 128),Z3105,(R Z4016 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,Z940,(R (R Z1763 u102 102) u114 114),Z3233⟩,⟨⟨(R u71 Z365 71),(R Z4157 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1172 71),(R (R u107 Z2217 107) u108 108),Z3530⟩,⟨Z577,Z1378,Z2465,Z3833⟩,⟨Z772,Z1560,(R u120 (R u118 Z2897 118) 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,Z974,Z1860,Z3317⟩,⟨Z452,(R u120 Z1226 120),(R u37 Z2285 37),Z3591⟩,⟨(R Z625 u5 5),Z1432,(R (R Z2563 u54 54) u58 58),Z3886⟩,⟨Z800,Z1586,(R u121 Z2936 121),(R Z3980 u86 86)⟩⟩,⟨⟨⟨Z184,Z4090,Z184,Z184⟩,Z1017,(R u37 Z1912 37),Z3382⟩,⟨Z480,(R u121 Z1271 121),Z2359,Z3641⟩,⟨Z685,Z1498,Z2644,Z3914⟩,⟨(R u65 Z847 65),Z1615,(R u60 (R u57 Z3003 57) 60),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4118,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1088,Z2064,Z3469⟩,⟨(R u107 Z523 107),Z1331,(R u107 Z2414 107),Z3775⟩,⟨(R u7 Z723 7),(R u126 Z1530 126),Z2683,Z3940⟩,⟨Z881,(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u107 Z1799 107),Z3237⟩,⟨(R u71 Z369 71),Z1182,(R (R u107 Z2221 107) u108 108),Z3563⟩,⟨Z584,Z1389,(R (R Z2486 u108 108) u128 128),Z3860⟩,⟨Z780,Z1566,(R u57 Z2920 57),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z995 u28 28),(R Z1868 u108 108),Z3323⟩,⟨Z460,Z1235,(R u101 Z2310 101),Z3601⟩,⟨Z635,(R Z1444 u124 124),Z2594,Z3898⟩,⟨Z804,Z1591,(R u121 Z2940 121),Z3984⟩⟩,⟨⟨⟨Z189,Z4094,Z189,Z189⟩,Z1021,(R u37 (R u7 Z1973 7) 37),Z3388⟩,⟨Z484,(R u121 Z1279 121),(R u126 Z2367 126),Z3658⟩,⟨Z699,Z1503,(R u60 Z2649 60),Z3920⟩,⟨(R u65 Z854 65),Z1630,(R u121 Z3036 121),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4122,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,(R u121 (R u107 Z2102 107) 121),Z3501⟩,⟨Z531,Z1337,(R u107 Z2421 107),Z3783⟩,⟨(R u71 Z739 71),Z1538,Z2824,Z3944⟩,⟨Z892,(R u101 (R u65 Z1698 65) 101),(R u121 Z3143 121),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4034,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z916 u86 86) u114 114),Z1728,(R u126 (R u118 Z3201 118) 126)⟩,⟨⟨(R u7 Z335 7),(R Z4134 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1145 7),(R Z2164 u108 108),Z3510⟩,⟨(R u44 Z550 44),Z1358,(R u44 Z2440 44),Z3792⟩,⟨(R u71 Z748 71),Z1553,(R u120 Z2841 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4054,(R u65 Z64 65),(R u65 Z64 65)⟩,Z958,(R u44 Z1827 44),(R Z3261 u128 128)⟩,⟨(R u65 Z415 65),Z1196,(R u60 (R u44 Z2237 44) 60),Z3570⟩,⟨(R Z597 u108 108),Z1421,(R u57 Z2497 57),Z3866⟩,⟨Z791,Z1579,(R (R u57 Z2929 57) u58 58),Z3969⟩⟩,⟨⟨⟨Z141,Z4079,Z141,Z141⟩,Z1001,(R u37 Z1879 37),Z3335⟩,⟨Z470,(R u57 Z1248 57),(R u101 Z2322 101),Z3616⟩,⟨Z652,Z1470,Z2619,Z3903⟩,⟨(R u1 Z814 1),Z1598,(R u121 Z2945 121),Z3989⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z4105,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),Z3427⟩,⟨Z490,(R (R Z1310 u28 28) u58 58),Z2382,Z3750⟩,⟨Z705,Z1512,Z2657,(R Z3927 u114 114)⟩,⟨Z871,Z1644,(R u121 (R u107 Z3041 107) 121),(R Z4010 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4038,(R u65 Z26 65),(R u65 Z26 65)⟩,Z924,Z1736,Z3211⟩,⟨⟨(R u7 Z342 7),Z4148,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1165 71),Z2168,Z3521⟩,⟨Z573,(R Z1365 u28 28),(R u44 Z2453 44),Z3824⟩,⟨Z761,Z1557,(R u120 (R u118 Z2889 118) 120),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4059 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z969,Z1847,(R u60 Z3271 60)⟩,⟨Z440,(R u120 Z1215 120),(R u44 Z2241 44),Z3577⟩,⟨Z605,Z1426,(R (R Z2537 u114 114) u117 117),Z3881⟩,⟨Z797,Z1583,(R u121 Z2933 121),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z178,Z4085,Z178,Z178⟩,Z1007,(R u101 Z1895 101),Z3352⟩,⟨Z477,(R u121 Z1265 121),Z2344,Z3632⟩,⟨Z676,Z1495,Z2641,Z3907⟩,⟨(R u65 Z840 65),Z1605,Z2999,Z3994⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u120 Z2056 120),Z3452⟩,⟨(R Z515 u43 43),(R (R Z1314 u28 28) u58 58),(R u107 Z2409 107),Z3760⟩,⟨(R u7 Z714 7),(R Z1525 u62 62),(R u60 Z2667 60),Z3937⟩,⟨Z878,(R Z1656 u128 128),(R u57 Z3116 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z943,Z1765,Z3234⟩,⟨⟨(R u71 Z366 71),Z4161,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1174 71),(R (R u107 Z2218 107) u108 108),Z3534⟩,⟨Z578,Z1384,(R (R Z2482 u108 108) u128 128),Z3854⟩,⟨Z774,Z1562,(R u120 (R u118 Z2901 118) 120),(R Z3961 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4067,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z991 u28 28),(R Z1865 u108 108),Z3319⟩,⟨Z456,(R u120 Z1227 120),(R u37 Z2291 37),Z3596⟩,⟨Z628,Z1434,(R Z2565 u58 58),Z3895⟩,⟨Z801,Z1588,(R u121 Z2937 121),Z3981⟩⟩,⟨⟨⟨Z185,(R Z4091 u114 114),Z185,Z185⟩,Z1018,(R Z1931 u54 54),Z3384⟩,⟨Z481,(R u121 Z1274 121),(R u126 Z2361 126),Z3644⟩,⟨Z690,Z1500,Z2645,Z3915⟩,⟨(R u65 Z849 65),(R Z1627 u28 28),(R u57 Z3010 57),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4119,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u54 54),(R u121 (R u107 Z2093 107) 121),Z3472⟩,⟨Z525,Z1334,(R u107 Z2415 107),Z3776⟩,⟨(R u7 Z725 7),Z1532,(R u120 Z2692 120),(R Z3941 u86 86)⟩,⟨Z882,(R u37 (R u1 Z1672 1) 37),(R u126 (R u121 Z3132 121) 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,Z1814,Z3257⟩,⟨Z386,Z1184,(R u107 Z2222 107),Z3564⟩,⟨Z593,Z1390,(R (R Z2487 u108 108) u128 128),Z3861⟩,⟨Z785,Z1568,(R u57 Z2922 57),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z996 u28 28),(R Z1869 u108 108),Z3325⟩,⟨Z462,(R u57 Z1239 57),(R u101 Z2311 101),Z3610⟩,⟨Z644,(R Z1445 u124 124),Z2601,Z3899⟩,⟨Z805,Z1592,(R u121 Z2941 121),Z3985⟩⟩,⟨⟨⟨Z190,Z4101,Z190,Z190⟩,Z1022,(R u37 (R u7 Z1974 7) 37),Z3390⟩,⟨Z485,(R u121 Z1280 121),Z2368,Z3663⟩,⟨Z701,Z1505,Z2650,Z3921⟩,⟨(R u65 Z856 65),(R Z1631 u28 28),(R u121 (R u107 Z3037 107) 121),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1132 7),(R u121 (R u107 Z2106 107) 121),Z3505⟩,⟨(R u107 Z535 107),Z1338,(R u107 Z2427 107),Z3784⟩,⟨(R u71 Z740 71),(R u126 Z1539 126),(R Z2829 u56 56),Z3945⟩,⟨Z904,(R u101 (R u65 Z1703 65) 101),(R u121 Z3144 121),Z4027⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
