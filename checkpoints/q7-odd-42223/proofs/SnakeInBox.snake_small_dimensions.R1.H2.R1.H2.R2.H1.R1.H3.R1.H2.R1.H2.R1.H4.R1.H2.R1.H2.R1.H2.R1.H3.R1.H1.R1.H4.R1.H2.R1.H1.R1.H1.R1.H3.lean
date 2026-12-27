import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478410 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 15101206673) (lf 17046757502) (lf 9518817198302440767492)) (node (lf 10268893331) (lf 13134550210374361710628) (lf 10268893331) (lf 10268893331)) (node (lf 792726454291169416) (lf 111225898279995991730552880) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12684992669) (lf 3162383) (lf 12684992669) (lf 12684992669))) (node (node (lf 1122439) (lf 990910679573217428) (lf 11275567132) (lf 1122439)) (node (lf 85837127663781805736280084) (lf 7047274597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819243183) (lf 1693423836555182168) (lf 12819243183) (lf 12819243183)) (node (lf 499761) (lf 3424597) (lf 499761) (lf 499761))) (node (node (lf 1433759) (lf 68725718556701) (lf 17047027838) (lf 1433759)) (node (lf 123705863905425) (lf 16040943787) (lf 123705863905425) (lf 123705863905425)) (node (lf 132503030800529) (lf 141304224522429) (lf 132503030800529) (lf 132503030800529)) (node (lf 125908377247941) (lf 3252619) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 945840594210685075) (lf 123710025212113) (lf 15302656100) (lf 945840594210685075)) (node (lf 11342749829) (lf 139104127393965) (lf 11342749829) (lf 11342749829)) (node (lf 1126004373065261226) (lf 1056895) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1794253) (lf 3408255) (lf 1794253) (lf 1794253)))) (node (node (node (lf 1335443) (lf 1745107) (lf 12483493946) (lf 1335443)) (node (lf 1237139) (lf 1062977070777794724) (lf 1237139) (lf 1237139)) (node (lf 1044931881915941000) (lf 9445818464106941382832) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1564735) (lf 3522845) (lf 1564735) (lf 1564735))) (node (node (lf 11342520453) (lf 122060287819926) (lf 15033663516) (lf 11342520453)) (node (lf 12819095707) (lf 128108608659625) (lf 12819095707) (lf 12819095707)) (node (lf 12819226791) (lf 17114833147) (lf 12819226791) (lf 12819226791)) (node (lf 1614019) (lf 3457381) (lf 1614019) (lf 1614019))) (node (node (lf 10805715081) (lf 139103322218709) (lf 125355869110316) (lf 10805715081)) (node (lf 11476967587) (lf 68727060930605) (lf 11476967587) (lf 11476967587)) (node (lf 1540260) (lf 1139548160517701820) (lf 1540260) (lf 1540260)) (node (lf 1468216364241534982) (lf 3449251) (lf 1468216364241534982) (lf 1468216364241534982))) (node (node (lf 10537312403) (lf 9445746396616225063072) (lf 126459138850916) (lf 10537312403)) (node (lf 15369347237) (lf 69826572574823) (lf 15369347237) (lf 15369347237)) (node (lf 4094124077) (lf 8658067569) (lf 4094124077) (lf 4094124077)) (node (lf 1053962173398220994) (lf 1245191) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 4630814725) (lf 1728659) (lf 1695896) (lf 4630814725)) (node (lf 972861642219094152) (lf 108203214755541699262988326) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1053937981860438178) (lf 2056419) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12819325103) (lf 3359035) (lf 12819325103) (lf 12819325103))) (node (node (lf 11342651529) (lf 15101272217) (lf 1597608) (lf 11342651529)) (node (lf 1318945) (lf 132506789388457) (lf 1318945) (lf 1318945)) (node (lf 7583703087) (lf 17114816747) (lf 7583703087) (lf 7583703087)) (node (lf 1613893) (lf 3424615) (lf 1613893) (lf 1613893))) (node (node (lf 14027071633) (lf 139103053717709) (lf 1835203) (lf 14027071633)) (node (lf 1351717) (lf 139104396091627) (lf 1351717) (lf 1351717)) (node (lf 12819161239) (lf 115457138711704186634616894) (lf 12819161239) (lf 12819161239)) (node (lf 14564253833) (lf 3375485) (lf 14564253833) (lf 14564253833))) (node (node (lf 10268876933) (lf 15772459235) (lf 139653412798566) (lf 10268876933)) (node (lf 11342766243) (lf 8855513644349823500462) (lf 11342766243) (lf 11342766243)) (node (lf 4094009373) (lf 141304358904033) (lf 4094009373) (lf 4094009373)) (node (lf 647239) (lf 11543830572) (lf 647239) (lf 647239)))) (node (node (node (lf 13221666949) (lf 12544200349672429731860) (lf 15436284006) (lf 13221666949)) (node (lf 981871590655615122) (lf 1044962122311188646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 6936768500368374268044) (lf 1040503) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1144019321196232862) (lf 3227975) (lf 1144019321196232862) (lf 1144019321196232862))) (node (node (lf 95118293082253) (lf 15101272217) (lf 15302197348) (lf 95118293082253)) (node (lf 123705863954585) (lf 16040960235) (lf 123705863954585) (lf 123705863954585)) (node (lf 97318524526761) (lf 2072701) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295867589) (lf 3457393) (lf 14295867589) (lf 14295867589))) (node (node (lf 10134659219) (lf 17114603743) (lf 1835215) (lf 10134659219)) (node (lf 125905424130211) (lf 132507057823949) (lf 125905424130211) (lf 125905424130211)) (node (lf 1360022) (lf 8658083965) (lf 1360022) (lf 1360022)) (node (lf 1044953874094915720) (lf 3473789) (lf 1044953874094915720) (lf 1044953874094915720))) (node (node (lf 14295474325) (lf 8634112179769926238370) (lf 14295474325) (lf 14295474325)) (node (lf 15503515811) (lf 62129856946257) (lf 15503515811) (lf 15503515811)) (node (lf 12685107373) (lf 3227907) (lf 12685107373) (lf 12685107373)) (node (lf 1958095) (lf 1695879) (lf 1958095) (lf 1958095))))) (node (node (node (node (lf 1335429) (lf 16174948497) (lf 10470227996) (lf 1335429)) (node (lf 10671562903) (lf 1062977070778040516) (lf 10671562903) (lf 10671562903)) (node (lf 1044931881915957412) (lf 111225898279994892218925104) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16980091053) (lf 3211535) (lf 16980091053) (lf 16980091053))) (node (node (lf 1237127) (lf 972894631594852500) (lf 94568469331996) (lf 1237127)) (node (lf 85837127663781805736230924) (lf 7584161895) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11745452199) (lf 8523849851) (lf 11745452199) (lf 11745452199)) (node (lf 11806492702015303843872) (lf 3375461) (lf 11806492702015303843872) (lf 11806492702015303843872))) (node (node (lf 927837191354318982) (lf 123709890978005) (lf 102266124582956) (lf 927837191354318982)) (node (lf 725166411895472272) (lf 1941613) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 3959840787) (lf 1153060609606910172) (lf 3959840787) (lf 3959840787)) (node (lf 125908377182341) (lf 3375481) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 1220629) (lf 9445746397716005191888) (lf 15436873830) (lf 1220629)) (node (lf 15369314469) (lf 9298240007368016167116) (lf 15369314469) (lf 15369314469)) (node (lf 1126004373065261210) (lf 8658083953) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1794243) (lf 3441023) (lf 1794243) (lf 1794243)))) (node (node (node (lf 1597587) (lf 14698586323) (lf 1245251) (lf 1597587)) (node (lf 1302679) (lf 1892455) (lf 1302679) (lf 1302679)) (node (lf 32438747504683) (lf 9445818463007429755056) (lf 32438747504683) (lf 32438747504683)) (node (lf 8523341883) (lf 3211559) (lf 8523341883) (lf 8523341883))) (node (node (lf 92919001391241) (lf 1777753) (lf 125354795368476) (lf 92919001391241)) (node (lf 14966579355) (lf 132506789404841) (lf 14966579355) (lf 14966579355)) (node (lf 16040452263) (lf 16980599019) (lf 16040452263) (lf 16040452263)) (node (lf 1630403) (lf 3539301) (lf 1630403) (lf 1630403))) (node (node (lf 11879456905) (lf 123709890928797) (lf 13087752250) (lf 11879456905)) (node (lf 15235063971) (lf 62129722466349) (lf 15235063971) (lf 15235063971)) (node (lf 1540244) (lf 1153060608667254972) (lf 1540244) (lf 1540244)) (node (lf 1892551) (lf 3473785) (lf 1892551) (lf 1892551))) (node (node (lf 117108525670547) (lf 1859683) (lf 131956697071716) (lf 117108525670547)) (node (lf 15369281669) (lf 62129856897071) (lf 15369281669) (lf 15369281669)) (node (lf 8389107771) (lf 1056881) (lf 8389107771) (lf 8389107771)) (node (lf 14832738501) (lf 1245319) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 10000343173) (lf 14698569875) (lf 14228324436) (lf 10000343173)) (node (lf 972865490711134344) (lf 131407277777123) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1417261) (lf 2056403) (lf 1417261) (lf 1417261)) (node (lf 17114325179) (lf 3522881) (lf 17114325179) (lf 17114325179))) (node (node (lf 24740957921293) (lf 1777817) (lf 1376335) (lf 24740957921293)) (node (lf 2214846493) (lf 15638241449) (lf 2214846493) (lf 2214846493)) (node (lf 3288702993) (lf 17114816699) (lf 3288702993) (lf 3288702993)) (node (lf 55531042086981) (lf 3457383) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 14027202705) (lf 1826911) (lf 15436636262) (lf 14027202705)) (node (lf 55528357404707) (lf 139104127639781) (lf 55528357404707) (lf 55528357404707)) (node (lf 12752044182) (lf 1153061709118554334) (lf 12752044182) (lf 12752044182)) (node (lf 1044953874766020804) (lf 3391869) (lf 1044953874766020804) (lf 1044953874766020804))) (node (node (lf 14295441557) (lf 15369789603) (lf 14295441557) (lf 14295441557)) (node (lf 127004935774371) (lf 9372026984762365821102) (lf 127004935774371) (lf 127004935774371)) (node (lf 8389107757) (lf 141304224686305) (lf 8389107757) (lf 8389107757)) (node (lf 909391) (lf 12483354682) (lf 909391) (lf 909391)))) (node (node (node (lf 13221798021) (lf 12544200348022960848916) (lf 16107372656) (lf 13221798021)) (node (lf 981886983952629915) (lf 1071984270166769830) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8707655931444491223180) (lf 974951) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 516157) (lf 3178833) (lf 516157) (lf 516157))) (node (node (lf 9961593105864873607174) (lf 6107586587) (lf 15436415078) (lf 9961593105864873607174)) (node (lf 88521223381137) (lf 15906726115) (lf 88521223381137) (lf 88521223381137)) (node (lf 132503030849705) (lf 14020102025499227553852) (lf 132503030849705) (lf 132503030849705)) (node (lf 15369609413) (lf 3482023) (lf 15369609413) (lf 15369609413))) (node (node (lf 10403094675) (lf 15101321375) (lf 17046683727) (lf 10403094675)) (node (lf 11611185315) (lf 132507057823917) (lf 11611185315) (lf 11611185315)) (node (lf 1531963) (lf 70927023841393) (lf 1531963) (lf 1531963)) (node (lf 1044953874766020744) (lf 3539325) (lf 1044953874766020744) (lf 1044953874766020744))) (node (node (lf 14295408773) (lf 1876069) (lf 14295408773) (lf 14295408773)) (node (lf 97318121824421) (lf 62129856913489) (lf 97318121824421) (lf 97318121824421)) (node (lf 12685107357) (lf 3252619) (lf 12685107357) (lf 12685107357)) (node (lf 1712209) (lf 1835143) (lf 1712209) (lf 1712209))))) (node (node (node (node (lf 1597573) (lf 1728595) (lf 1376408) (lf 1597573)) (node (lf 10671562903) (lf 1062977070778040484) (lf 10671562903) (lf 10671562903)) (node (lf 1044928033423917192) (lf 132507192107217) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16980091037) (lf 3244303) (lf 16980091037) (lf 16980091037))) (node (node (lf 1368199) (lf 122060287918230) (lf 102265050841116) (lf 1368199)) (node (lf 8117414157133615939724) (lf 7584161893) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819226795) (lf 8389615675) (lf 12819226795) (lf 12819226795)) (node (lf 565315) (lf 3391845) (lf 565315) (lf 565315))) (node (node (lf 1187857) (lf 139103322218715) (lf 13087637548) (lf 1187857)) (node (lf 2617548835) (lf 68727060930661) (lf 2617548835) (lf 2617548835)) (node (lf 12684927125) (lf 1153060609606910140) (lf 12684927125) (lf 12684927125)) (node (lf 8412670172895966150788) (lf 3408249) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 10268876947) (lf 8302034753247350751392) (lf 16107962480) (lf 10268876947)) (node (lf 125905424130181) (lf 8855504637150434525356) (lf 125905424130181) (lf 125905424130181)) (node (lf 1126003273486385306) (lf 8658067569) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925315) (lf 3473791) (lf 1925315) (lf 1925315)))) (node (node (node (lf 1597603) (lf 14295916691) (lf 1597592) (lf 1597603)) (node (lf 720660063086346376) (lf 108203214782563847118798918) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 32438613270563) (lf 1007699) (lf 32438613270563) (lf 32438613270563)) (node (lf 8523341871) (lf 3227943) (lf 8523341871) (lf 8523341871))) (node (node (lf 10268844169) (lf 14564368537) (lf 11544100908) (lf 10268844169)) (node (lf 12819095703) (lf 15638257833) (lf 12819095703) (lf 12819095703)) (node (lf 16040583343) (lf 16980599003) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 3359079) (lf 1728707) (lf 1728707))) (node (node (lf 14026940553) (lf 139103322218701) (lf 15033909306) (lf 14026940553)) (node (lf 11476983971) (lf 68726792429613) (lf 11476983971) (lf 11476983971)) (node (lf 1343636) (lf 2089087) (lf 1343636) (lf 1343636)) (node (lf 13356277897) (lf 3539321) (lf 13356277897) (lf 13356277897))) (node (node (lf 14295408787) (lf 6913040483) (lf 138553766936676) (lf 14295408787)) (node (lf 1368103) (lf 132507192090855) (lf 1368103) (lf 1368103)) (node (lf 68723570860077) (lf 141304359002353) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906480325) (lf 10470088732) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 11074084997) (lf 1744981) (lf 1835160) (lf 11074084997)) (node (lf 10404369013426501148690) (lf 1071984270166999238) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 90673421238059478307651620) (lf 1859795) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 17114325167) (lf 3547567) (lf 17114325167) (lf 17114325167))) (node (node (lf 24740957888517) (lf 15101272277) (lf 14228455508) (lf 24740957888517)) (node (lf 2214830097) (lf 16175145129) (lf 2214830097) (lf 2214830097)) (node (lf 7583703085) (lf 16846250171) (lf 7583703085) (lf 7583703085)) (node (lf 55531042021381) (lf 3375473) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 1204243) (lf 140202833862875) (lf 16913031292) (lf 1204243)) (node (lf 95119098552483) (lf 139104127639725) (lf 95119098552483) (lf 95119098552483)) (node (lf 1556646) (lf 1153061709118423230) (lf 1556646) (lf 1556646)) (node (lf 972891882010476680) (lf 3416479) (lf 972891882010476680) (lf 972891882010476680))) (node (node (lf 10537312389) (lf 15772475619) (lf 10537312389) (lf 10537312389)) (node (lf 11745435815) (lf 9372022478413690945710) (lf 11745435815) (lf 11745435815)) (node (lf 8389107741) (lf 3187075) (lf 8389107741) (lf 8389107741)) (node (lf 1695943) (lf 1597575) (lf 1695943) (lf 1695943)))) (node (node (node (lf 319495) (lf 12544200349672429617172) (lf 16912679036) (lf 319495)) (node (lf 981886983952621714) (lf 1908841) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8707709976289488437388) (lf 8523800679) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 516145) (lf 3244369) (lf 516145) (lf 516145))) (node (node (lf 1302673) (lf 14967070875) (lf 16107503728) (lf 1302673)) (node (lf 123705863938201) (lf 15906726059) (lf 123705863938201) (lf 123705863938201)) (node (lf 97318390276241) (lf 14020102025499227422780) (lf 97318390276241) (lf 97318390276241)) (node (lf 15369674949) (lf 3359091) (lf 15369674949) (lf 15369674949))) (node (node (lf 14161191059) (lf 9371954918371161129118) (lf 15034122324) (lf 14161191059)) (node (lf 15369281699) (lf 139104396091597) (lf 15369281699) (lf 15369281699)) (node (lf 94905178124558541550665754) (lf 8658083965) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1044953874766004360) (lf 3359103) (lf 1044953874766004360) (lf 1044953874766004360))) (node (node (lf 7822122132367603810436) (lf 13134568226422340206660) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 92919941079177) (lf 111225898279995991999184976) (lf 92919941079177) (lf 92919941079177)) (node (lf 16980091067) (lf 3416479) (lf 16980091067) (lf 16980091067)) (node (lf 1513254010252525584) (lf 15436144742) (lf 1513254010252525584) (lf 1513254010252525584))))) (node (node (node (node (lf 1335431) (lf 5704933395) (lf 11543969836) (lf 1335431)) (node (lf 1253527) (lf 1044961022799544484) (lf 1253527) (lf 1253527)) (node (lf 1044931881915957384) (lf 9445818464107210014928) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1135011022429847708) (lf 3195163) (lf 1135011022429847708) (lf 1135011022429847708))) (node (node (lf 1630343) (lf 118761350283414) (lf 13087506460) (lf 1630343)) (node (lf 12819112095) (lf 15638257893) (lf 12819112095) (lf 12819112095)) (node (lf 16040452267) (lf 8523833403) (lf 16040452267) (lf 16040452267)) (node (lf 581699) (lf 3424613) (lf 581699) (lf 581699))) (node (node (lf 10805715085) (lf 139103053766869) (lf 15033794604) (lf 10805715085)) (node (lf 11208532131) (lf 62129722662957) (lf 11208532131) (lf 11208532131)) (node (lf 12617810068) (lf 1153060609606779068) (lf 12617810068) (lf 12617810068)) (node (lf 1630279) (lf 3424633) (lf 1630279) (lf 1630279))) (node (node (lf 117108257235091) (lf 9445746397715736690848) (lf 16913268860) (lf 117108257235091)) (node (lf 11611185285) (lf 1957999) (lf 11611185285) (lf 11611185285)) (node (lf 1548349) (lf 1056893) (lf 1548349) (lf 1548349)) (node (lf 1925339) (lf 3539327) (lf 1925339) (lf 1925339)))) (node (node (node (lf 873787397950718084) (lf 1794259) (lf 1245263) (lf 873787397950718084)) (node (lf 972865490711134356) (lf 108203214782563847118798886) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102815948431523) (lf 13651140118577370775602) (lf 102815948431523) (lf 102815948431523)) (node (lf 8523341855) (lf 3522861) (lf 8523341855) (lf 8523341855))) (node (node (lf 11342585993) (lf 1843417) (lf 12483625018) (lf 11342585993)) (node (lf 14966841503) (lf 16175145189) (lf 14966841503) (lf 14966841503)) (node (lf 1450033) (lf 16980598971) (lf 1450033) (lf 1450033)) (node (lf 1859779) (lf 3408231) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 123709890863261) (lf 1597519) (lf 11879587985)) (node (lf 1017906985415508131) (lf 132507057873125) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 12617810068) (lf 115457138711704186634747966) (lf 12617810068) (lf 12617810068)) (node (lf 14027382921) (lf 3219847) (lf 14027382921) (lf 14027382921))) (node (node (lf 10537345173) (lf 15504023779) (lf 131956831289446) (lf 10537345173)) (node (lf 1324083581831888902) (lf 140203907735787) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 68723570860061) (lf 141304359002337) (lf 68723570860061) (lf 68723570860061)) (node (lf 663631) (lf 1376391) (lf 663631) (lf 663631)))) (node (node (node (lf 11074183301) (lf 48933972369477) (lf 15302066276) (lf 11074183301)) (node (lf 120409073885339) (lf 1071984270166999206) (lf 120409073885339) (lf 120409073885339)) (node (lf 90673421238059478307602444) (lf 16779067602) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 17114325151) (lf 3227973) (lf 17114325151) (lf 17114325151))) (node (node (lf 42334217805837) (lf 123709622493337) (lf 1835176) (lf 42334217805837)) (node (lf 123705863954589) (lf 1080992019110461608) (lf 123705863954589) (lf 123705863954589)) (node (lf 7583703057) (lf 9372081034554964132026) (lf 7583703057) (lf 7583703057)) (node (lf 11953940561512599404548) (lf 3408241) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 5570256915) (lf 123710025195679) (lf 17047249022) (lf 5570256915)) (node (lf 11342749859) (lf 139104396091621) (lf 11342749859) (lf 11342749859)) (node (lf 1556630) (lf 1148555359906676926) (lf 1556630) (lf 1556630)) (node (lf 1044949476048404616) (lf 3441021) (lf 1044949476048404616) (lf 1044949476048404616))) (node (node (lf 117108525670533) (lf 15504007331) (lf 117108525670533) (lf 117108525670533)) (node (lf 15503532199) (lf 1974385) (lf 15503532199) (lf 15503532199)) (node (lf 68723570745373) (lf 3195139) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827023) (lf 1105999) (lf 1827023) (lf 1827023)))) (node (node (node (lf 581639) (lf 990910679573217476) (lf 17046896766) (lf 581639)) (node (lf 1286173) (lf 62129454243941) (lf 1286173) (lf 1286173)) (node (lf 7449468967) (lf 860249) (lf 7449468967) (lf 7449468967)) (node (lf 516129) (lf 3391829) (lf 516129) (lf 516129))) (node (node (lf 1433745) (lf 1810525) (lf 16912810108) (lf 1433745)) (node (lf 123705863938193) (lf 16040943843) (lf 123705863938193) (lf 123705863938193)) (node (lf 132503030833321) (lf 14020102025498287898684) (lf 132503030833321) (lf 132503030833321)) (node (lf 15369543813) (lf 3424627) (lf 15369543813) (lf 15369543813))) (node (node (lf 14161207443) (lf 123710025212121) (lf 126458065109076) (lf 14161207443)) (node (lf 11611218085) (lf 139104127590605) (lf 11611218085) (lf 11611218085)) (node (lf 105016045559979) (lf 8658083953) (lf 105016045559979) (lf 105016045559979)) (node (lf 1679555) (lf 3383707) (lf 1679555) (lf 1679555))) (node (node (lf 10268893331) (lf 13134568226422340206628) (lf 10268893331) (lf 10268893331)) (node (lf 128104447402149) (lf 111225898279995991999184944) (lf 128104447402149) (lf 128104447402149)) (node (lf 103916399599773) (lf 3547567) (lf 103916399599773) (lf 103916399599773)) (node (lf 16175079633) (lf 16912539772) (lf 16175079633) (lf 16175079633))))))
set_option maxRecDepth 65536 in
private def p2478410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11be15282a108dd 0x11bc23482a308d5 0x11ae0de821e88d3 0x52c0708065001d) (w 0x794007446f8292 0xaac07b810683cb 0x35c070800e88e7 0xf4c1ea83c488eb)) (q (w 0x11e6192833a88ef 0x11ee122824d03d1 0xe4a1cfc3d5073d 0xeec1d4439386fe) (w 0x41bd837888fb 0xdee065827886f3 0xf4a1d6c3df0759 0xef4187447f87aa))) (q (q (w 0x12060608042877b 0x882241c2410679 0xbca033c067041a 0xa6414d8275025a) (w 0xa5a179c0f702aa 0xf1a242c26f0552 0xf7c1ee43c78792 0xec61e483b087bb)) (q (w 0xeda243c3dd0769 0x92c110448988fe 0xacc07181048917 0x112c1f9800e891b) (w 0xe9e1e483a687e7 0xe1a225c0650295 0x35c0a44387879e 0xe92237c46f091f)))) (q (q (q (w 0xf561db83a587aa 0x10a1bfc37f0711 0xe2609080a7814e 0x3c0d481ab03b1) (w 0x9b4150828083b3 0x124607881588503 0xf62249c1bd050d 0xb3419d44958776)) (q (w 0xf1419044978646 0xca41a1437d86fa 0x7b40f583428933 0x7b60cb815683d7) (w 0x126e06f813f0211 0x41224ec2d70509 0x2f4049449f81b2 0x3d402144a18472))) (q (q (w 0x12961ee83d08947 0x52c0a4806908e9 0x3d40c88152894f 0x12ae0c981568953) (w 0x532256c25906a9 0x61425344af81c6 0xe861e483a0894f 0x2ae055823d04b9)) (q (w 0x9fa11ec3230675 0x72c11444b184da 0x20604082248967 0x87a09dc13b0085) (w 0xb4418344b58416 0x11dc19d44b785de 0x12e615282c50642 0xe041ba839b03f9))))) (q (q (q (q (w 0x129419e43758076 0xa9c14c438186a2 0x5621cdc26f0396 0x2e424044a5810e) (w 0x12060df82868173 0xc44138847b0685 0x12ee076829088f7 0xc2a25ec0f102a9)) (q (w 0x21c0ab44bf856a 0x130e04382268983 0x55c03080a90135 0xc4c0a2847500fe) (w 0x11bc253832f065a 0x26e194840108ae 0x522237c08902b1 0x129e0c1847581be))) (q (q (w 0x662262c0f702a9 0x55408080830242 0x1c400780f102b2 0x26c018814d00ca) (w 0x100422b832f083e 0xe4c0d1409b8652 0xca404d84408243 0x1006136828c8137)) (q (w 0xcea1c1c3830075 0x12541d44457858a 0x125624483028753 0x88a186c30d0431) (w 0x4a405341cd839a 0x53a053c15902ae 0x83c12e414f82f2 0xc5a113c2270452)))) (q (q (q (w 0xf041cb425d84ee 0x5040178106872f 0x13261578282898f 0x99a265c0870125) (w 0x65c02144cd8402 0x6c40e944cf832a 0x1346173834e83a7 0x71c0e944d38312)) (q (w 0x55404184a283a7 0xdf41e944a382ae 0x7160d481c486fb 0xcf21a8c32306a1) (w 0xb6c14443d388ee 0xc6c15183208513 0x8c012815285b7 0x135e043822889ab))) (q (q (w 0xf0a26cc08b02ad 0x7fc13244db87ba 0xcd40b044dd8472 0xef61ef83bc89bf) (w 0xe42027c04f0711 0xddc000438987be 0xa560e582948003 0xa3a186c30d0679)) (q (w 0xdde174828f84da 0xbd2055c1f70155 0x6bc13c42f583f2 0xdee0d7837a84f3) (w 0x7f20fcc1f905e1 0x7c0e441fd83de 0x6960d281b6803f 0x1232077c01d01dd)))))) (q (q (q (q (q (w 0xa8425841b78062 0xbc61b684b68393 0x11ea1c8c2b5098d 0xe1401d43df835e) (w 0xc3e1df830e8077 0xee21c2c3bb0765 0xf2418743b38776 0xe3e1ca838e861f)) (q (w 0xe62000c3cf0001 0xf041c643958782 0x6be0d7800e871b 0x3a0d4c1a9001d) (w 0x6b400741df83be 0x6ae0d5800e835b 0x3a0f1c1e3001d 0x11140074399889e))) (q (q (w 0xeee218800e8773 0x3a1dfc427001d 0x103400743c188a6 0xf3e22a800e8793) (w 0x7a2007c451001d 0x140f4400b8016 0x3600681e8800b 0x7a0f4c3f503d1)) (q (w 0x6aa00fc1f1034e 0xfdc1cc41a7804e 0x7a61fc81e88357 0xeea0f8c3f10771) (w 0xfb41df439987de 0xeee1fe83c08773 0xf3a1dfc3eb0791 0xfec00743c187fe)))) (q (q (q (w 0xf261b284b8801f 0xefa138c271062d 0xd3a1e7c00d0016 0x340d643ed87ba) (w 0x894013820f0422 0x1a40a543ef8452 0xfd606d814887e3 0xd3a1fbc26d0521)) (q (w 0xc9c1fcc31d05d2 0x24001807c87f7 0xf561ea82fe8007 0xea1fec2b903f1) (w 0xd1a1ffc18d031e 0xb4c1a4440d830a 0x121c17f44278656 0x6ee0dd84c88863))) (q (q (w 0xc5a222c18b07f5 0xc020d7c1ad035e 0x11920f9c1ef03e6 0xefa227c36f06da) (w 0xf3a228c06900ea 0xf3e208832b065a 0x114e034807507e5 0xf3a22ac2d70685)) (q (w 0xcb41958411000a 0xc0c08f8374879f 0x50c1bc411f85fe 0xbbc19883528607) (w 0xc940b7848285df 0xa26074828882df 0xbf619d848905f9 0xdd623e83d90675))))) (q (q (q (q (w 0x5240a580db08a5 0x5cc0ba8443084a 0x122417f442582ce 0x88a229c23d0887) (w 0x11ee0de8287062a 0x52223ec1ff03b9 0x4ea243c0df02f2 0x334088413b8282)) (q (w 0x5ac21240cd8246 0xac6158849c8247 0xfce07080d707e5 0x87a212c2c705fd) (w 0x2bc26c44898412 0x89e1148227015f 0x12360ea81b104f9 0x11aa1bbc29f06ed))) (q (q (w 0x125419f449d8412 0xfe41748430892b 0x122e03c848a8863 0xa5a258c3a90479) (w 0x412176c2ed04ea 0xfb2025c1030096 0x8f422983d1033a 0x416191831d05d2)) (q (w 0x5620cec2530701 0xbc08440f981f2 0xbd615c82f48703 0x9fa1f6c181028d) (w 0xb1425bc26d053e 0x87c03681a88973 0x12c425c44c78442 0x5cc24b44b1858a)))) (q (q (q (w 0xcbc0be81628993 0x114e162845282c7 0x422270c0e30925 0x8f2271c02901ca) (w 0x3dc0ac44e58592 0xb141ba84b889cf 0x12e6068814c86eb 0x13a6011802502b1)) (q (w 0x8fc13e83a9067d 0x13ae11182210362 0x13b606b80e10359 0x552277c20d029a) (w 0x552056c159015a 0x11b20c8c0f50322 0x3840a6446d8592 0x1bc22844f180e2))) (q (q (w 0xd8e1b1844488a3 0x138a0ddc2d90375 0xacc27044458566 0x12c61ad84b089c3) (w 0x114a053c4e9014d 0xd6c082445386b6 0x740f9811e820b 0x7940f18336823f)) (q (w 0x4940cc41f3835e 0x4960568155019e 0x137a040c2110101 0x81410c4337857a) (w 0xd6e17483d4840b 0x12da0bfc17f07e9 0x644021435b86b6 0x5f40a44191815a))))))) (q (q (q (q (q (q (w 0xfd6074814e87ab 0x135a25bc17d0295 0x116411881f503ee 0x1bc0a541f58822) (w 0x1292208c18103ef 0x9cc270445981e2 0xe361c683fe89bf 0x41a0fbc18503ed)) (q (w 0x882026c04d00a6 0x892083c21f0032 0x7d402140ab8156 0xbce0fa82f28087) (w 0xf7a05cc1f50171 0x7d405343df83ea 0x128e0fa84a2814f 0x13a267c1f5099d))) (q (q (w 0x7d4006404f83ea 0xfbe0fa83ee801b 0x12005c1f50015 0x7d409d400583ea) (w 0x89e0fa82268277 0xc5a0c8c1f50321 0x340d441f584e6 0x704270c1e90016)) (q (w 0x3400741c18386 0x70e128800b000a 0x9c2128c26f062d 0xdbc1a942718662) (w 0x110c19d43318652 0xb601680428887 0x128a24fc0f1093d 0x1332251c4e9099e)))) (q (q (q (w 0x4ec23944cd8172 0x138e00583be88e7 0x119a0f6c08303d9 0x3427144f386ce) (w 0x133426744e3800a 0xdbc19884ad025a 0x8941898229004e 0x4b612c80870462)) (q (w 0x8a6036807b035d 0x5600a801b03ad 0x3dc13b80d70249 0x22405580608037) (w 0x3dc25240618422 0x19403881ae8157 0x6be0be832f0296 0xb20ebc32709a1))) (q (q (w 0x2ec04640218042 0xa841be402d8056 0x41c580ee8177 0x35c070800e8003) (w 0x1c4248800e8663 0x4e409e80428717 0xcf206ac0d50202 0x12405344ad86fa)) (q (w 0x1260438091011e 0x1940d3c071034d 0x89e0438226899b 0x1346032807f0121) (w 0x494067c15f019d 0x49607884bd04e6 0x1241138491034d 0x8cc21b84d1010e))))) (q (q (q (q (w 0x13b40d4822282bf 0x534278802301ae 0x57a048c0730122 0x2420afc4370062) (w 0x8120d3c03109a2 0x21c024822500c6 0x3ac06e8398840b 0x70e12381c281bb)) (q (w 0x89e03280710731 0x83c054c0a90131 0x32418b816102ca 0x5f40d781490196) (w 0x240d740cb865e 0x2a40b240cb8196 0xa8420040a982c2 0x2460188090835f))) (q (q (w 0xf02107c1670295 0x112c007440181c2 0x13d6032814c89db 0xcc40a344f7801e) (w 0xfb603783ec89f3 0xefa170c2e10691 0x114227dc0d701c2 0x22411244fd82fe)) (q (w 0x13f420340898422 0x100c0b98123041e 0x3a40a4412382ea 0x36c0f940e982f2) (w 0x5240a583f1002e 0xf54204420f8302 0x57c20a4211883a 0x121c20243d5869a)))) (q (q (q (w 0xfc60c58409080e 0xe6227fc07f02ad 0x36e21680e701b6 0x37c06b80e103e1) (w 0x52427f80db81b6 0x101a073c18907e2 0x13020f8c40902f2 0x39c0f883f18312)) (q (w 0x131420c40e78316 0xf5c1d381c98392 0x38c20b8497059a 0x6240a480d1080a) (w 0x81c04a45018336 0x6423e40958476 0xfdc20c42078026 0x7c0aa80ed01ee))) (q (q (w 0x86410d831f034a 0xe5c1ca8387012a 0xdc01983ff0706 0x62405180a1006a) (w 0x67c0c7818d0316 0x101420783e90336 0xcc031814c8067 0xf6c1bf83d1075a)) (q (w 0x90419e83d70742 0x39c280817b0806 0x66c191818b0812 0x105c16681c88067) (w 0xcc068840501c6 0x90419e83d7074e 0x1024280817b0806 0x39c0cd818b0312)))))) (q (q (q (q (q (w 0xce0c484c10646 0x23201bc0e301b9 0x12a407e80958172 0x99a050c07f02a6) (w 0x842051c2650682 0x376019818b07e2 0x58402d80c9077d 0x5f41978163002e)) (q (w 0x16e204841d096e 0x35c07080a10781 0x51426a817d087e 0x3f407a80948143) (w 0x10bc1f9807f02a6 0x13540c581450142 0x3240b040958312 0x28621f8399065e))) (q (q (w 0x58404c80410221 0x7940f1832f02c6 0x1bc05080d70782 0x100421f4017802e) (w 0x5c25b8155018e 0x10ba00bc4ff09aa 0x25427f801707e6 0x6241ea80dd00b6)) (q (w 0xcc07381130316 0xba414f8452802f 0x100c074820e8067 0xb141208407082e) (w 0x48c082833d0592 0x13a41918339069a 0xa8c1fc83e108fe 0x9f2020c323002e)))) (q (q (q (w 0xeb41d3829103a6 0x9b411e83d107ae 0x10c12d808880b7 0xa401781f3012b) (w 0xb34203849b090e 0x3b407880f500b6 0xad41178339069a 0x13ec081405b83fe)) (q (w 0x266056846f0276 0xad404c82a100b5 0x9040ce808880b7 0x1144103840300fa) (w 0x16c20b80e3029a 0x8bc15a809901e2 0xf5410a812309d2 0x2541df405b8646))) (q (q (w 0xa61178029005e 0x5c020805b0835 0x72c1794041880a 0xd3402dc2f7055a) (w 0x2861558098812b 0x3dc27480950836 0x10620280410832 0xd6c19380d10421)) (q (w 0x25609a82c70862 0xe54135801f0519 0x7f4159839d050a 0xecc0d18301016a) (w 0xb0c1658393070a 0x10c41f383e50806 0xc9c1fd8169030a 0x105c07182110292))))) (q (q (q (q (w 0xa8c1748135012a 0x10742538407002e 0x75c183401f880a 0x9f406882c30422) (w 0xec41d283e30502 0x71c0d88291075e 0x3d401481db08fa 0x13a404c80ed01e2)) (q (w 0x9b415a81ff045e 0xdcc20280170542 0x10420e801f0836 0xf7c158402987aa) (w 0xa420b80e305ae 0xf5400f841b06e6 0x7e020841d080a 0xa607b84e90141))) (q (q (w 0x1064014805b0835 0x7e1a68405003e 0xc8c08281a10861 0x10b420884208053) (w 0x16e0ba84828083 0x10404ac17309c9 0xc8c1fc83e108fe 0x26606f83ec8083)) (q (w 0xa2050c42b0892 0x6da014c29f058a 0x1bc03283b901e2 0x284071814d09e2) (w 0x16c04a80410052 0xc8c1fc83e108fe 0x10611884d68053 0x135c0ac81c70975)))) (q (q (q (w 0x94c050c239010e 0xf441d683dd06a2 0x36a064c26d07aa 0x1bc1f6808f00fe) (w 0x10b42108239017a 0xf54064805b0992 0x10e415084390646 0xa1416783ee8193)) (q (w 0x1240dd803700e2 0x28413580870102 0xeb41ee835104a6 0x206157823907a2) (w 0x534047807f006d 0x16c21080bd00de 0x10f411c8081006f 0x324014832307aa))) (q (q (w 0x1082040c017003e 0x8fc12084dd017a 0xe841a88253040a 0x8e41e883d707ba) (w 0xc7c21e8239006e 0xc8c1ea80c90102 0xa600b801f0052 0xde24880710359)) (q (w 0x21c024822509d2 0x206115803109a2 0x21c02480370449 0xc40ed84d1004e) (w 0xa7423481ff0472 0xd4412980810642 0xf441eb83dd078e 0x1c41dc40278516)))))))) (q (q (q (q (q (q (q (w 0x21c02484910942 0x16c11c803109a2 0x9e19183d5004e 0x6dc24f802503b1) (w 0x19411c80310566 0x9c07184f1029a 0x7c00b83d50052 0x9609981a2802f)) (q (w 0x124403880650359 0x21c02484c309d2 0x73c05140278462 0x24c12d81490082) (w 0xe6405c8199018e 0x1c403280cb0252 0x124274815702b2 0x10fc0fb8239010e))) (q (q (w 0x92014c3d5069a 0x1332012c171016a 0x21c02480270922 0xf5401480278462) (w 0xfe426d82da8053 0x7c00b8028806f 0x12407c8226802f 0xf5421d8231010e)) (q (w 0xf3200bc01f002e 0x9c1ea40298242 0xf5401380168083 0x4d42124017803e) (w 0x5e1b08016803f 0xad409d83810085 0x9c07a8102804f 0x71202dc2b50276)))) (q (q (q (w 0xe34077406583d6 0xddc1a7801d018a 0x4c40f783ad07ba 0xcc17e83d1026e) (w 0xb14191823d0962 0x9e2019c29f05d2 0x37c0a340818576 0x8c04580428143)) (q (w 0x22e12481c28047 0x352051c35d0991 0xd7404a4007800e 0x2d62748190812b) (w 0x49201bc35f006d 0xc6400b40b981b2 0x2f606f814e802f 0x31e03880eb0299))) (q (q (w 0x32603d806d077d 0xce1ae831d0065 0x13ea065c22d034d 0x101a06ac4b700da) (w 0x5ac0b9840907ea 0x36e16e83ce81b3 0x1ae0358077077d 0x1de03c84ef0915)) (q (w 0x3a06ec107098d 0xa0a036c07b00da 0x5e4211407b85b2 0x6e427040e782f6) (w 0x8a2074c107043e 0xa1c23d831104e6 0x3ae0de82b301c6 0x3be197817d0691))))) (q (q (q (q (w 0x61420680db0695 0x10d4020841281b7 0x13f42044041802e 0x5cc0b58403080e) (w 0x36620e80d902ea 0x33207cc2b50205 0x49c0fc40fd8582 0xad414441058582)) (q (w 0x44610184be820f 0x4d400f846d05fd 0x1ee0e0807a8243 0xb6a091c0c102bd) (w 0x182092c36507a6 0x3c400340618456 0x18412480dc824f 0x52a030c20d0456))) (q (q (w 0x101a098c48f0192 0x33c00d413382fe 0x1314064814504ee 0xcd418b40cf81ee) (w 0x90c271818704ea 0x88411181b900c2 0x13bc06f84fb01ae 0x1dc09880cf029a)) (q (w 0xd341f5822b080a 0xc32030c4150082 0xcfa03bc39f08fe 0x12aa067c2c902ee) (w 0x6b410f4131810e 0x34002800b0352 0xbc0ea413783d2 0x18603084188277)))) (q (q (q (w 0x128a0a3c477067d 0xeea016c07f005a 0xeea0a9c4f101ae 0x1bc01680d701c2) (w 0x8dc0d3843a805b 0x117a06bc4630832 0x5e23880d7002e 0xac27a81270775)) (q (w 0x128c27880df007a 0x35e21d8419002e 0x112c0a481530875 0x35c0c340e18832) (w 0x106400b813101c2 0x534016843a81af 0x106400b80d700de 0x106400b8463025a))) (q (q (w 0xb61b68498802f 0xad418482f50221 0x132a01fc203007e 0xea422b406f8466) (w 0x38614582b681af 0x9e2088c26f002d 0xa2c1bd412d8516 0x58e149801682a7)) (q (w 0x5a0b4c299002d 0xa6c00b4171852e 0x5e614581f882ef 0x5a0c6c2a7002d) (w 0xaa400b418f855a 0x66615580168323 0x5a07bc0f7002d 0x72c00b419b84ee)))))) (q (q (q (q (q (w 0x3ce0798016833b 0x5a0cfc39b002d 0xbb400b41a184ba 0x6a614a8016834b) (w 0x5a0d6c4b3002d 0x11cc00b41b784a2 0x6ee24280168373 0x5a00dc01b002d)) (q (w 0x139c00b41c1898a 0x20614580808387 0xff200bc0ab002d 0xa2c08240ab8516) (w 0xfe145803e820b 0x10411b808b026d 0x57c0ef81e303ca 0x4de27483bf069a))) (q (q (w 0x133a021c4e90085 0x13a402741c589d2 0x72627481d8809f 0x6e20e5c4e90451) (w 0x13a402d41b989d2 0x37627480dc80b7 0x3aa013c4e9004d 0x5fc05440eb89d2)) (q (w 0x552004c009021e 0x22c07440a989a6 0x3a603884ec8117 0x5fe07880ad00b5) (w 0x123c22580e909f1 0x13c422c800e81d3 0xc82007c41509ea 0xa61b581350052)))) (q (q (q (w 0xb7418b82130015 0x113c178830b02a6 0x2c4028802908ca 0x624268808d0456) (w 0x55c01580fb01fe 0x57c19484a302b2 0x1fc0e1831b0542 0x119c0c1844702ce)) (q (w 0x10540748331028a 0x10dc00780e308c2 0x57c098844c801f 0x13da014c00f064a) (w 0x1ba03fc0c701c6 0x6c411581d500a2 0xa4413e8321038e 0xa84136831b0056))) (q (q (w 0xf5c1d683a7078e 0x1184166833b07a2 0x3dc25180f100fe 0x111c0b980ed086e) (w 0xa4007833909e6 0x1202014c15f094a 0x6740b440518566 0x53203fc19b01e6)) (q (w 0x8ac075406d80da 0xa60148414811b 0x12200bc31b002d 0x8ac26880870716) (w 0x1132058c4150062 0x1dc1928063029e 0xc8412083c5095a 0x424036829d08ba))))) (q (q (q (q (w 0xf409e802b024e 0x5d427980df0946 0x2c4014833902be 0x3e20a8017001e) (w 0x5e09e81390085 0x3c21480990051 0x76a007c437082a 0xcb404540298456)) (q (w 0x3a036c3130656 0xdbc0074077846a 0x2c61b9800e8133 0x3a063c249001d) (w 0x97c00740e9846e 0x2fe05f800e81d7 0x3a079c24b001d 0x93400740fb86e2))) (q (q (w 0x4c6127800e824f 0x3a09cc259001d 0x95c007413d84aa 0x54e130800e829f) (w 0x3a0abc1ff001d 0x8e4007415f8402 0x66e117800e82d3 0x3a0e7c243001d)) (q (w 0x2dc00741d3848a 0x306060800e816f 0x3a0ebc269001d 0x99400741d984c6) (w 0x3e133800e83bf 0x22a036c07700d9 0x78403d408b80ee 0x600e800080f7)))) (q (q (q (w 0x103a00ec13906a5 0xd0a0d3c433034e 0x22e045806d05a2 0x69a0f1c13905dd) (w 0x64414241a780ee 0x6aa0c8c11101c6 0x10422d407180e2 0x57c0ed41a7834e)) (q (w 0x2140d5c0430042 0x216119819d035a 0x21411980af0355 0x67c08881a90256) (w 0x1c2042c18d033a 0x103c04380490922 0x1260cd80890866 0x1260248139034d))) (q (q (w 0x4da038c15f03a9 0x16005800d000a 0xea005c0f70375 0x11aa006c3790092) (w 0xd5201dc20b039e 0x66c0ec40498272 0x7840f382e2815f 0x4de13583168257)) (q (w 0x5b423c418d84fe 0xfe0a0803e82db 0xd0a05fc0bf0085 0x2b40dc4141818e) (w 0x48c05341a781ee 0x1be018806f010e 0x48e0fd82f90919 0x124a037c06f083d))))))) (q (q (q (q (q (q (w 0x39402841a98566 0x100c099806a80a3 0x31c033406b8812 0x55c0eb406781d2) (w 0x5a404940e580ee 0x35c13e40318062 0x9b41b482c5064a 0x30404940d7853e)) (q (w 0xc2015c02b0127 0x21c0b4802b014e 0x23c03980408057 0x20c01e80a702d2) (w 0x24a018c1ed0882 0x54409480430042 0xf612384b48043 0x82041c1a101b9))) (q (q (w 0x8626084a50062 0x101c018c1690056 0x23e13981a8810f 0x122203fc18f00fd) (w 0xa3c07b409380ee 0x1dc01d40a781da 0x30607d81e28077 0x5b205bc0b7017d)) (q (w 0x7140aa40bf859a 0xc6405d849681bb 0x3dc05440bb86b2 0x82c235400b8016) (w 0x4a618d81ae8153 0x1012099c0c70691 0x127402041518322 0x10220c8c0c70456)))) (q (q (q (w 0x5d4043806b017a 0x842035c17302d6 0x1074020840501aa 0x2f619384090646) (w 0x1413e81b10079 0x4cc17082c305aa 0x2a400240d5818e 0x4cc21380a985be)) (q (w 0x5f4063832f0456 0x3340aa41ab8082 0xe940b0833701aa 0xbfc21883b70312) (w 0xb0c13682a305d2 0x1012066c32f0266 0x6be04381ad894e 0xd8402080cd026a))) (q (q (w 0x1840d584170456 0x6ba05ec17d017a 0xa8c1748361003e 0x3340c88416819b) (w 0x62c1fd83e50766 0xd8402080bd0812 0x23402040bd80c2 0x1ac019408d880a)) (q (w 0x10740468417080a 0xce0308041017a 0x3440a6817f0191 0xcec1eb83a704fe) (w 0x106c1b0804100d6 0xa8413683230066 0x3c4064406b80c2 0xad406f814d0206))))) (q (q (q (q (w 0xb34043813f0082 0x1ae019841b00d6 0x88c06480b9091d 0x1ac20b81bd0412) (w 0x10741158041069a 0x53c045406b880a 0xfc10481d90186 0x2c406d80e502ae)) (q (w 0x1841158041069a 0x101403580330836 0xce0358041018e 0x140d880770079) (w 0xb0c16882dd04fa 0x9b402080b10282 0xa8419083c5074a 0xf6019831906c2))) (q (q (w 0x21c0be807701a9 0xba41b1801f0812 0xe941d9803d0836 0xf0c1e283cb07ba) (w 0xc6413682a10642 0xf6019804106c2 0xe9403b813701a9 0xd841528321078a)) (q (w 0x1410580330632 0x4cc16a80c705c2 0x21c0c18041010e 0x63406484b8807f) (w 0xe9402082090342 0xd841528321078a 0xfc16380330632 0x1dc041403f807a)))) (q (q (q (w 0xb74002820b007a 0x106c058814105a2 0x1602080c7007e 0x10201ec0b108a9) (w 0xb4c054403f80ee 0x1040638005082e 0xdc0a8403f807e 0x3bc20483270316)) (q (w 0xf420d8033007e 0x1040638005082e 0x2a002c04100da 0xf241e8841707ba) (w 0x5cc1918095006e 0xc640198361080a 0xec271400b8316 0x3dc0d2811100f6))) (q (q (w 0xc540e6403b8332 0x5c40bb80c903a2 0xd3c173801b034e 0x105c05183d107ba) (w 0x1041a680f70076 0x106c0cc815b0646 0xc641b084050016 0x2e002841d0316)) (q (w 0x12bc0a48079030d 0x2c05d841701c6 0xcc020815b080a 0x1420e81730226) (w 0x12bc04780c88017 0xe4405a403b81c6 0xf2405d841b01ee 0xc64202803b082e)))))) (q (q (q (q (q (w 0x5cc19180330082 0x1420e800b0812 0x21c0f884748017 0x106c09f80f88077) (w 0x32400d80f1006e 0xec243814d0316 0x2c043840501be 0xd34002841d0646)) (q (w 0xefa002c0330082 0x134237804b002a 0x3dc03f818f01ba 0xc6420f8405033a) (w 0x49c271400b8636 0x29c080401583a6 0x110c06883ad025e 0xb141ba802f07a2))) (q (q (w 0x2c20d80e108ae 0x12a00dc2a104f6 0x772019c0f7031e 0xde017810900a6) (w 0xeb404383b5003d 0x13c02381290236 0x3c17380ab020a 0xa8c194809906a6)) (q (w 0x15c0ae400f86d6 0x3140008143077a 0xeb400d829105d6 0x441e880370712) (w 0x35c1ba84570362 0x3c20e832502d6 0x6540c4840b04da 0x57c00581930812)))) (q (q (q (w 0xdac0e280330546 0x10140cb805b0836 0x127c0df81c88003 0x420b82b303ba) (w 0x71c0af81390112 0x60e28405005e 0xa4419081c70051 0xe8c1d283ad078a)) (q (w 0x6c40cd81dc801f 0x3dc136800f0502 0x30400a400f81da 0x2c418283528023) (w 0xb44271813d0652 0x2c4057401b85ba 0xb44271813d0036 0x46008802d05ba))) (q (q (w 0x4400dc005083d 0x6e04c801a8023 0xd1c00a82b90039 0x1404d841f068a) (w 0x7d4064401d8036 0x24a00fc209095e 0xaec00f82e503d6 0x31c0a08209062e)) (q (w 0x6b4002809b0022 0x409d401f8036 0xafc1a9815301d6 0x70c040812d0686) (w 0x26c03283bf00b2 0x514002841f038a 0x614202801f0006 0x1c2014c01b003a))))) (q (q (q (q (w 0xd4c07580018002 0x71404d8015057e 0xb600d8005083e 0x12c09c816306a5) (w 0xb41a1808101ee 0xc01480190026 0x7140c2809b028a 0x101400f8005083e)) (q (w 0x32014c01b003a 0x2cc085810d006a 0xe3c0d18115022e 0x63402a83ab0726) (w 0xa40a680d109f6 0x26c1f4840b062e 0x10240c2840302ce 0x101409a836b02fa))) (q (q (w 0x740c481c5008a 0xb1c1528005083e 0x21c008841b082e 0x3fc007400d835a) (w 0x17c0ac815f005e 0xa9400580d109f6 0x66c00081c4801f 0x1741df80130032)) (q (w 0x3c0a681850006 0x71400f8417001a 0x106c1b58005083e 0x600e84050022) (w 0xc5402e8051077d 0x101400f84af0006 0x138a001c01d030a 0xd0c1a982df027a)))) (q (q (q (w 0x9c40db801502f2 0x440ca80010006 0x6c002809b083e 0x1404d841f0092) (w 0x46404340018036 0x36015841a8007 0x21a007c181010d 0x44c0c3401181be)) (q (w 0x5608e80868027 0x21a00cc10f010d 0x1c043401b8072 0x7608980fc800f) (w 0x21a00fc107010d 0x5c04340298142 0x260048086802f 0x322016c0310805))) (q (q (w 0xd9c05f403580e6 0xa841be816c8073 0x110201dc31b059a 0x3cc016403d80de) (w 0x860108404807f 0x8601081690809 0xf2023c0790059 0x3ec01e40498272)) (q (w 0x13e0c9803c809b 0x14621a802b0825 0xb2029c17b0059 0x5ac06b4055816e) (w 0x16617d812280af 0xf202ec3330079 0x65401e405f832e 0x1961aa803c80c3))))))))) (q (q (q (q (q (w 0xb201ec3570079 0x1a4016406b812e 0x1b603a802c80d3 0xb200dc01b0059) (w 0x3c016406f8262 0xb6052802c801f 0x4a039c09f00f9 0x13c01e4013813e)) (q (w 0x1ac0b2407580ba 0x2607380190012 0xc8200cc01b0059 0x4c0a4402d828e) (w 0x1e6247803480d7 0x10401080cb0009 0x19602480648083 0x55203dc031082d))) (q (q (w 0x13c03a8161003a 0x55200ec05300ba 0x174004405380c2 0x18603683be8013) (w 0x14a03ac0010839 0x17c26c405381ea 0xa94162802c80bf 0xa440e3807080fb)) (q (w 0x9b413e80ed0362 0xcc1d683a70202 0x8ac1e883d7005e 0x5d4120807d067e) (w 0x2c16282a506ce 0x27400c407180ea 0xefc271800900de 0x1b4034812b057a)))) (q (q (q (w 0x6c01480150006 0x10c038800f00aa 0x4402f8053002e 0x14403d802105ee) (w 0x14c01340038062 0xc006801100be 0x2cc08f40038042 0x62414881a3004a)) (q (w 0xb9c02c803d038e 0xecc13e81210366 0xf641d68393074e 0x12541e883db07ae) (w 0x4d41b4829f019e 0x1ec1368173059a 0x17403540098482 0xc3c181839c802b))) (q (q (w 0x6d410b81fd01a6 0x12541eb83750366 0xe4192803b00ae 0x740ef8409047e) (w 0xb341f4840b00aa 0x2c03a836702e6 0x6609a826d0542 0x3400c80150011)) (q (w 0x1140af8033005e 0x17c27d804300b6 0x66c005808900a6 0xc01880750092) (w 0xe028802100f6 0x84001802b0001 0x8c01780068007 0xd40788491015a))))) (q (q (q (q (w 0x1e008814d00a6 0x2601f80470441 0x13aa005c0790295 0x12f413580350542) (w 0x17402783170382 0x1dc004800b0026 0x1c16681730412 0x1ec018841d06ce)) (q (w 0x242003c0030042 0x1c000806701d2 0x182001c0210006 0x104001400780d2) (w 0xa004c2b30007 0x6fc001400b81c6 0x462228002801b 0xa00ac0d90005))) (q (q (w 0x12bc0014019803e 0x760cf80028037 0xa00fc1a90005 0x137c0014021810a) (w 0x96164802c8007 0x8420280f70039 0x7e005801e803b 0x8600e82a30049)) (q (w 0x7c18881cb0299 0x106a001c00b0006 0x6609281b10032 0x872001c0030809) (w 0x6c03180150032 0xf5c1d08241064a 0xd9c001805102de 0x3c000841d03e2)))) (q (q (q (w 0x74202800b0292 0x22400880728033 0x17c00b80190456 0x52400780030092) (w 0x101400d80050016 0x8c004804a801f 0x6c003849101e2 0x101400280530016)) (q (w 0x106c0268064800f 0x90402e804f0042 0x5418d80070026 0xd9c202800b0292) (w 0x3c0028001083a 0x600e800300a2 0xbc00680f10391 0x22402180370096))) (w 0x8ac024805f0012 0x101400580530002 0x31000a 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2478410 : (runProg 5 (evenMask 217) (s2478410,get4 s2478410 0) p2478410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h32 h48 h58 h60 h90 h91 h100 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u20 := (R u60 (R u32 (R u28 Z1412 28) 32) 60)
  have u12 := (R u60 (R u32 (R u28 Z1413 28) 32) 60)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u100 Z2055 100),Z3938,(R (R u1 Z18 1) u5 5)⟩,⟨(R u107 Z523 107),(R Z2565 u58 58),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1017 u92 92),Z2884,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u90 Z1543 90),Z3382,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2166 u122 122),(R Z3960 u20 20),(R u71 (R u65 Z115 65) 71)⟩,⟨Z675,(R u60 Z2649 60),Z675,Z675⟩,⟨(R u71 Z1163 71),(R u60 (R Z3073 u58 58) 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z3710,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩⟩,⟨⟨(R u71 Z330 71),Z2348,(R Z3998 u20 20),(R u71 Z330 71)⟩,⟨Z802,(R u101 Z2742 101),Z802,Z802⟩,⟨Z1227,Z3200,Z1227,Z1227⟩,⟨Z1755,Z3854,Z1755,Z1755⟩⟩,⟨⟨(R Z436 u89 89),Z2463,(R Z4147 u48 48),(R Z436 u89 89)⟩,⟨(R u90 Z904 90),Z2799,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1495 u89 89),(R u60 (R u32 Z3271 32) 60),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u101 Z1891 101),Z3882,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u107 Z2093 107) 121),(R Z3944 u12 12),(R u65 Z31 65)⟩,⟨(R u107 (R u91 Z535 91) 107),(R Z2593 u122 122),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1022 u92 92),Z2910,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1553,Z3458,Z1553,Z1553⟩⟩,⟨⟨(R u100 Z183 100),(R (R u107 Z2221 107) u123 123),(R Z3973 u48 48),(R u100 Z183 100)⟩,⟨(R u71 Z745 71),Z2677,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z1172 71),(R u121 Z3132 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3780,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u71 Z365 71),Z2367,Z4011,(R u71 Z365 71)⟩,⟨(R u65 Z843 65),Z2768,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z3209 u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122)⟩,⟨(R (R Z1787 u36 36) u43 43),Z3861,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩⟩,⟨⟨(R u90 Z472 90),Z2487,Z4153,(R u90 Z472 90)⟩,⟨(R u90 Z908 90),Z2811,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u32 Z1502 32),(R u32 Z3279 32),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z3895 u12 12),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u107 Z2106 107) 121),(R Z3950 u12 12),(R u1 Z45 1)⟩,⟨(R Z596 u92 92),Z2618,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1072 u69 69),(R u121 Z2939 121),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u91 Z1590 91),Z3589,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u100 Z187 100),(R u107 Z2256 107),(R Z3986 u20 20),(R u100 Z187 100)⟩,⟨Z758,Z2686,Z758,Z758⟩,⟨(R u32 Z1191 32),(R u121 Z3142 121),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1712,Z3787,Z1712,Z1712⟩⟩,⟨⟨(R u71 Z369 71),Z2372,(R Z4090 u48 48),(R u71 Z369 71)⟩,⟨Z864,Z2781,Z864,Z864⟩,⟨(R u91 Z1384 91),Z3234,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u100 Z1853 100),Z3873,(R u100 Z1853 100),(R u100 Z1853 100)⟩⟩,⟨⟨(R u90 Z480 90),(R u121 Z2519 121),Z4161,(R u90 Z480 90)⟩,⟨(R u91 Z945 91),Z2855,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u32 Z1514 32),Z3298,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z3902,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2140 u58 58),(R Z3955 u12 12),(R u65 Z70 65)⟩,⟨(R Z647 u69 69),(R Z2644 u123 123),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1123,(R u60 (R u57 Z3000 57) 60),Z1123,Z1123⟩,⟨(R Z1603 u96 96),Z3645,(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩,⟨⟨Z287,(R u100 Z2267 100),(R Z3993 u20 20),Z287⟩,⟨Z791,(R u101 Z2729 101),Z791,Z791⟩,⟨Z1209,Z3158,Z1209,Z1209⟩,⟨(R u100 Z1749 100),Z3829,(R u100 Z1749 100),(R u100 Z1749 100)⟩⟩,⟨⟨(R u65 Z415 65),(R u107 Z2414 107),(R Z4119 u48 48),(R u65 Z415 65)⟩,⟨Z894,Z2791,Z894,Z894⟩,⟨(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u60 Z3265 60),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123)⟩,⟨(R u100 Z1868 100),Z3877,(R u100 Z1868 100),(R u100 Z1868 100)⟩⟩,⟨⟨(R u90 Z485 90),Z2537,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u91 Z958 91),Z2862,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u90 Z1531 90),Z3321,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3920,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z2056 100),(R Z3939 u12 12),(R u65 Z22 65)⟩,⟨(R u91 Z525 91),(R Z2588 u122 122),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1018 u92 92),Z2885,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u90 Z1544 90),Z3384,(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2167 u122 122),Z3961,(R u71 (R u65 Z125 65) 71)⟩,⟨Z678,(R u60 Z2652 60),Z678,Z678⟩,⟨(R u71 Z1167 71),(R u57 Z3106 57),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u32 Z1630 32),Z3775,(R u32 Z1630 32),(R u32 Z1630 32)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z2356,Z4001,(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z805 u96 96),Z2753,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u57 Z1254 57),(R Z3205 u122 122),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1758,Z3858,Z1758,Z1758⟩⟩,⟨⟨Z440,Z2482,(R Z4148 u48 48),Z440⟩,⟨(R u90 Z905 90),Z2800,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1496 u89 89),(R u32 Z3273 32),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z1898 101),Z3883,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z2096 121),(R Z3946 u12 12),(R u65 Z32 65)⟩,⟨(R u107 (R u91 Z538 91) 107),Z2594,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1025,Z2911,Z1025,Z1025⟩,⟨(R u32 Z1557 32),Z3500,(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨Z184,Z2223,Z3974,Z184⟩,⟨(R u71 Z746 71),Z2680,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z1174 71),(R u121 Z3136 121),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3783,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u71 Z366 71),Z2368,Z4052,(R u71 Z366 71)⟩,⟨(R u65 Z847 65),Z2769,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z3210 u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z3862,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩⟩,⟨⟨Z473,Z2488,Z4154,Z473⟩,⟨(R u90 Z910 90),Z2813,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u32 Z1504 32),(R u60 (R u32 Z3282 32) 60),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1936 101),(R Z3896 u12 12),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z2109 121),(R Z3951 u12 12),(R u65 Z63 65)⟩,⟨(R Z597 u92 92),Z2621,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1076,(R u121 Z2940 121),Z1076,Z1076⟩,⟨(R u91 Z1592 91),Z3619,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨Z261,(R u107 (R u100 Z2258 100) 107),(R Z3988 u20 20),Z261⟩,⟨(R u32 Z761 32),(R u100 Z2689 100),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u32 Z1196 32),(R u121 Z3144 121),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1729,Z3789,Z1729,Z1729⟩⟩,⟨⟨(R u71 Z370 71),Z2382,Z4094,(R u71 Z370 71)⟩,⟨Z871,Z2784,Z871,Z871⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z3258 u123 123),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,⟨(R u100 Z1865 100),Z3874,(R u100 Z1865 100),(R u100 Z1865 100)⟩⟩,⟨⟨(R u90 Z482 90),(R u121 Z2523 121),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z947,Z2856,Z947,Z947⟩,⟨(R u32 Z1515 32),Z3304,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3908,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2142 u58 58),(R Z3956 u12 12),(R u65 Z71 65)⟩,⟨(R Z649 u69 69),(R Z2645 u123 123),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1125,(R u60 (R u57 Z3001 57) 60),Z1125,Z1125⟩,⟨(R u32 (R u28 Z1607 28) 32),Z3689,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 Z2294 37),(R Z3994 u20 20),(R u7 (R Z317 u5 5) 7)⟩,⟨Z795,(R u101 Z2732 101),Z795,Z795⟩,⟨Z1215,(R Z3180 u58 58),Z1215,Z1215⟩,⟨(R u100 Z1750 100),Z3830,(R u100 Z1750 100),(R u100 Z1750 100)⟩⟩,⟨⟨(R u65 Z418 65),(R u107 Z2415 107),Z4130,(R u65 Z418 65)⟩,⟨(R u90 Z895 90),Z2792,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1447,Z3266,Z1447,Z1447⟩,⟨(R u100 Z1869 100),Z3879,(R u100 Z1869 100),(R u100 Z1869 100)⟩⟩,⟨⟨(R u90 Z486 90),Z2541,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z997,Z2865,Z997,Z997⟩,⟨(R u90 Z1532 90),Z3322,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2011,(R Z3926 u48 48),Z2011,Z2011⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2064,(R (R Z3940 u12 12) u20 20),(R u65 Z23 65)⟩,⟨(R u107 Z526 107),(R Z2589 u122 122),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1020 u92 92),Z2888,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u90 Z1545 90),Z3385,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u107 Z2219 107) u123 123),Z3964,(R u71 (R u65 Z126 65) 71)⟩,⟨Z702,(R u60 Z2658 60),Z702,Z702⟩,⟨(R u71 Z1169 71),(R u57 Z3112 57),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3776,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z334,Z2358,Z4004,Z334⟩,⟨(R u1 Z814 1),Z2764,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u90 Z1331 90),(R Z3206 u122 122),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z1763,Z3859,Z1763,Z1763⟩⟩,⟨⟨(R u90 Z469 90),Z2483,(R Z4149 u48 48),(R u90 Z469 90)⟩,⟨Z906,Z2802,Z906,Z906⟩,⟨(R Z1498 u89 89),(R u60 Z3275 60),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u101 Z1899 101),Z3884,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2100 121),(R Z3947 u12 12),(R u65 Z33 65)⟩,⟨(R Z593 u92 92),Z2615,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1028,(R u57 Z2924 57),Z1028,Z1028⟩,⟨(R u32 Z1562 32),Z3501,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u100 Z185 100),(R u107 Z2253 107),(R Z3980 u20 20),(R u100 Z185 100)⟩,⟨(R u71 Z748 71),(R u100 Z2683 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z1175 71),(R u121 Z3137 121),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3784,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u71 Z367 71),Z2369,(R Z4058 u48 48),(R u71 Z367 71)⟩,⟨(R u65 Z849 65),Z2771,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z3211,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122)⟩,⟨(R u100 Z1848 100),Z3864,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R u90 Z476 90),(R u57 Z2490 57),Z4156,(R u90 Z476 90)⟩,⟨Z917,Z2833,Z917,Z917⟩,⟨Z1509,Z3292,Z1509,Z1509⟩,⟨(R u101 Z1937 101),Z3898,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2117,(R (R Z3953 u12 12) u48 48),(R u65 Z64 65)⟩,⟨(R Z625 u5 5),(R Z2641 u123 123),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1098,(R u121 Z2942 121),Z1098,Z1098⟩,⟨(R u91 Z1597 91),Z3620,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z264,(R u100 Z2260 100),(R Z3990 u20 20),Z264⟩,⟨(R u32 Z772 32),(R u100 Z2692 100),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u32 Z1197 32),(R u121 Z3149 121),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1732,Z3826,Z1732,Z1732⟩⟩,⟨⟨Z387,Z2411,Z4100,Z387⟩,⟨Z891,Z2788,Z891,Z891⟩,⟨(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R Z3260 u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123)⟩,⟨(R u100 Z1866 100),Z3875,(R u100 Z1866 100),(R u100 Z1866 100)⟩⟩,⟨⟨(R u90 Z483 90),(R u121 Z2525 121),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u91 Z948 91),Z2858,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u32 Z1516 32),Z3318,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z3914,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2143 u58 58),(R Z3958 u12 12),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z651 u69 69),Z2647,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1128,(R u57 Z3010 57),Z1128,Z1128⟩,⟨(R u32 (R u28 Z1611 28) 32),Z3691,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z2317 101),(R Z3995 u20 20),(R u71 Z320 71)⟩,⟨Z797,(R u101 Z2736 101),Z797,Z797⟩,⟨Z1220,(R Z3181 u58 58),Z1220,Z1220⟩,⟨(R u100 Z1752 100),Z3833,(R u100 Z1752 100),(R u100 Z1752 100)⟩⟩,⟨⟨(R u65 Z422 65),Z2432,(R Z4133 u48 48),(R u65 Z422 65)⟩,⟨(R u90 Z899 90),Z2793,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1470,(R u32 Z3268 32),Z1470,Z1470⟩,⟨(R u100 Z1870 100),Z3880,(R u100 Z1870 100),(R u100 Z1870 100)⟩⟩,⟨⟨Z488,(R Z2562 u58 58),Z488,Z488⟩,⟨Z999,Z2880,Z999,Z999⟩,⟨(R u90 Z1533 90),Z3331,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R (R Z2033 u36 36) u48 48),Z3930,(R (R Z2033 u36 36) u48 48),(R (R Z2033 u36 36) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2074 57),(R Z3941 u12 12),(R u65 Z26 65)⟩,⟨(R u107 (R u91 Z529 91) 107),(R Z2591 u122 122),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1021 u92 92),Z2906,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1550 u96 96),Z3443,(R Z1550 u96 96),(R Z1550 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u107 Z2220 107) u123 123),Z3967,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z739 71),(R u100 Z2676 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z1171 71),(R u57 Z3118 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3778,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z362 71),Z2361,(R Z4010 u48 48),(R u71 Z362 71)⟩,⟨(R u65 Z840 65),Z2766,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u90 (R Z1335 u89 89) 90) u92 92),(R Z3207 u122 122),(R (R u90 (R Z1335 u89 89) 90) u92 92),(R (R u90 (R Z1335 u89 89) 90) u92 92)⟩,⟨Z1765,Z3860,Z1765,Z1765⟩⟩,⟨⟨Z470,Z2486,(R Z4151 u48 48),Z470⟩,⟨(R u90 Z907 90),Z2806,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1500,(R u60 (R u32 Z3277 32) 60),Z1500,Z1500⟩,⟨(R u101 Z1901 101),Z3886,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 (R u107 Z2102 107) 121),(R Z3949 u12 12),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z595 u92 92),Z2616,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1054,(R (R u57 Z2929 57) u58 58),Z1054,Z1054⟩,⟨(R u32 Z1563 32),Z3534,(R u32 Z1563 32),(R u32 Z1563 32)⟩⟩,⟨⟨(R u100 Z186 100),(R u107 (R u100 Z2254 100) 107),(R Z3983 u20 20),(R u100 Z186 100)⟩,⟨(R u71 Z751 71),(R u100 Z2685 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1182,(R u121 Z3138 121),Z1182,Z1182⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3786,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u71 Z368 71),Z2370,Z4083,(R u71 Z368 71)⟩,⟨(R Z859 u89 89),Z2780,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),Z3233,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨(R u100 Z1851 100),Z3868,(R u100 Z1851 100),(R u100 Z1851 100)⟩⟩,⟨⟨(R u90 Z478 90),(R u121 Z2516 121),Z4158,(R u90 Z478 90)⟩,⟨(R (R Z938 u20 20) u27 27),Z2834,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1510,Z3293,Z1510,Z1510⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z3900 u20 20),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2119,(R Z3954 u12 12),(R u65 Z69 65)⟩,⟨Z635,(R Z2642 u123 123),Z635,Z635⟩,⟨Z1102,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z1102,Z1102⟩,⟨(R u91 Z1598 91),Z3635,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩,⟨⟨Z267,Z2262,(R (R Z3992 u20 20) u48 48),Z267⟩,⟨Z788,(R Z2695 u124 124),Z788,Z788⟩,⟨(R u32 Z1202 32),Z3155,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1735 u36 36),Z3827,(R Z1735 u36 36),(R Z1735 u36 36)⟩⟩,⟨⟨(R u1 Z405 1),Z2412,Z4102,(R u1 Z405 1)⟩,⟨(R u90 Z892 90),Z2790,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R Z3263 u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123)⟩,⟨(R u100 Z1867 100),Z3876,(R u100 Z1867 100),(R u100 Z1867 100)⟩⟩,⟨⟨Z484,(R u121 Z2529 121),Z484,Z484⟩,⟨(R u91 Z952 91),Z2859,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1520,Z3319,Z1520,Z1520⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3919,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2164 u122 122),(R Z3959 u12 12),(R u7 (R u1 Z101 1) 7)⟩,⟨Z652,Z2648,Z652,Z652⟩,⟨(R u7 Z1148 7),(R u60 (R u28 Z3072 28) 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z3708,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩⟩,⟨⟨(R u71 Z321 71),Z2329,(R Z3997 u20 20),(R u71 Z321 71)⟩,⟨Z799,(R u101 Z2738 101),Z799,Z799⟩,⟨Z1221,(R Z3184 u58 58),Z1221,Z1221⟩,⟨(R u100 Z1754 100),Z3837,(R u100 Z1754 100),(R u100 Z1754 100)⟩⟩,⟨⟨(R u65 Z428 65),Z2462,Z4135,(R u65 Z428 65)⟩,⟨(R u90 Z901 90),Z2796,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1475,(R u60 Z3269 60),Z1475,Z1475⟩,⟨(R u101 Z1890 101),Z3881,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨(R u91 Z522 91),(R Z2563 u58 58),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1000,Z2881,Z1000,Z1000⟩,⟨Z1534,Z3339,Z1534,Z1534⟩,⟨(R u100 Z2054 100),Z3936,(R u100 Z2054 100),(R u100 Z2054 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478410 ok2478410)
