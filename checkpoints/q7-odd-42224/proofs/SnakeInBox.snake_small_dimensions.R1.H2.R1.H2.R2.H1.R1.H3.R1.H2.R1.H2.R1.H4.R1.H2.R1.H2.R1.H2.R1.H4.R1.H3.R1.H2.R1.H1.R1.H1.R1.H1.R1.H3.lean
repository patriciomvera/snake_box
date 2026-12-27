import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2456845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 57349) (lf 57349)) (lf 29139809902597) (lf 106115691405487) (lf 62129722662957)) (node (node (lf 112710479126669) (lf 10470227996) (lf 112710479126669) (lf 112710479126669)) (lf 8560118005452542083208) (lf 1630279) (lf 141303419363561)) (node (node (lf 117108257235077) (lf 126455380754476) (lf 117108257235077) (lf 117108257235077)) (lf 62125695688745) (lf 1522266157645053970) (lf 140203706269886)) (node (node (lf 121506572230797) (lf 15301640259) (lf 121506572230797) (lf 121506572230797)) (lf 101717107974313) (lf 59930162520101) (lf 3391797))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (lf 99517145063557) (lf 9371810785588751483038) (lf 132507057823949)) (node (node (lf 1302663) (lf 16912679036) (lf 1302663) (lf 1302663)) (lf 26941055131685) (lf 1044949476249731208) (lf 811091)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 14832853147) (lf 3449251)) (node (node (lf 6375596055) (lf 16913072252) (lf 6375596055) (lf 6375596055)) (lf 11585104749883086422042) (lf 128108608413863) (lf 3350935))) (node (node (node (lf 11074183301) (lf 11274616839) (lf 11074183301) (lf 11074183301)) (lf 88858040197222780681601030) (lf 141300197728441) (lf 69826572574823)) (node (node (lf 11879456905) (lf 126454307012636) (lf 11879456905) (lf 11879456905)) (lf 103915460010125) (lf 6241755205) (lf 25233899624)) (node (node (lf 828746454143238280) (lf 139650191573046) (lf 828746454143238280) (lf 828746454143238280)) (lf 3691421747) (lf 139103053652125) (lf 3178773)) (node (node (lf 4362346527) (lf 15302557796) (lf 4362346527) (lf 4362346527)) (lf 103916399599773) (lf 62129454227497) (lf 3195211))) (node (node (node (lf 92918464454789) (lf 1638535) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707295297670) (lf 1630403) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 647239) (lf 16980353213)) (node (node (lf 120409073868947) (lf 13423345728) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 778333) (lf 3227943)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 35738356244511) (lf 7449976939) (lf 3375461)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 106115691372703) (lf 68726792429645)) (node (node (lf 112711552835717) (lf 12215058486) (lf 112711552835717) (lf 112711552835717)) (lf 10994736874783114616866) (lf 8486430125394151096454) (lf 132507057660081)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 122609976533143) (lf 141304224686273)) (node (node (lf 6936696433977169445004) (lf 16107044931) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 101717107875993) (lf 13134550210374361710628) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (lf 125905692565637) (lf 35738356162593) (lf 132507057627309)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 59926672416805) (lf 876635) (lf 2072789)) (node (node (lf 7895918115861830975622) (lf 105565330604086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106114751766697) (lf 8389369947) (lf 3383707)) (node (node (lf 12819112095) (lf 1753167) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 1071984270166769830) (lf 3473729))) (node (node (node (lf 1105927) (lf 12080021511) (lf 1105927) (lf 1105927)) (lf 100616656707747) (lf 7121298999747529801888) (lf 69826438291503)) (node (node (lf 14027202705) (lf 94569274638376) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 100344827939109294114897932) (lf 8389615675)) (node (node (lf 32437539397651) (lf 13423296570) (lf 32437539397651) (lf 32437539397651)) (lf 3959873587) (lf 1135028616763637916) (lf 3277079)) (node (node (lf 4362346513) (lf 17047388286) (lf 4362346513) (lf 4362346513)) (lf 106115557138589) (lf 128108608659657) (lf 3457357))) (node (node (node (lf 92919001391241) (lf 1753095) (lf 92919001391241) (lf 92919001391241)) (lf 10920688686960707141640) (lf 117111747322053) (lf 1974385)) (node (node (lf 29139004465157) (lf 139649252048936) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 1695943) (lf 14093884496544902529118)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (lf 11437512780695877238806) (lf 6376005665) (lf 3408169)) (node (lf 87650737709102135901454371) (lf 69823350956087) (lf 15906726059) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (lf 95119098552483) (lf 105015911309487) (lf 110016824868412175078228012)) (node (node (lf 918828892453707908) (lf 1597592) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 110514274869385) (lf 9445818464107209818288)) (node (node (lf 7822230220957683957892) (lf 13087703092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416572945) (lf 14430027926) (lf 141304157569216)) (node (node (lf 8117414155484147122316) (lf 17046683715) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115288604825) (lf 1892455) (lf 3473719))) (node (node (node (lf 4630814725) (lf 3383707) (lf 4630814725) (lf 4630814725)) (lf 8412526040113757855876) (lf 1441187619047604256) (lf 9298240007368016167116)) (node (node (lf 5435957257) (lf 10469531676) (lf 5435957257) (lf 5435957257)) (lf 103915728511147) (lf 1925325) (lf 1745077)) (node (node (lf 88520954929289) (lf 12214460470) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 68725718491165) (lf 3326221)) (node (node (lf 14966579355) (lf 15435874383) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 1908841) (lf 3178821))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 127005875314855) (lf 9445602264933327044768) (lf 132507192090855)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 14832738501) (lf 2072701)) (node (node (lf 102815008792731) (lf 14362820666) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856932) (lf 8523603999) (lf 3391773)) (node (node (lf 106113677910169) (lf 16913186940) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 128108608430249) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 15435874311) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10920940892388331913224) (lf 117111478853765) (lf 62129722695761)) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 7583965261) (lf 14093884494345342271550)) (node (node (lf 10478164982626875818004) (lf 139650862661696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 105015642742935) (lf 663585) (lf 3162411)) (node (lf 93469629776035) (lf 69823216705591) (lf 62129722712165) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (lf 125905692565667) (lf 140200551866527) (lf 139104127639781)) (node (node (lf 647215) (lf 1753240) (lf 647215) (lf 647215)) (lf 837765199746654370) (lf 936859236700815496) (lf 974947)) (node (node (lf 87421443301523) (lf 14228553780) (lf 87421443301523) (lf 87421443301523)) (lf 91880723694654925561987088) (lf 6241869907) (lf 3252619)) (node (node (lf 2214846487) (lf 1753288) (lf 2214846487) (lf 2214846487)) (lf 864792845361676440) (lf 108203214782563847118798886) (lf 3440955))) (node (node (node (lf 13221568645) (lf 1245191) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 141300197744825) (lf 9298240007367613317292)) (node (node (lf 9731940489) (lf 13892812828) (lf 9731940489) (lf 9731940489)) (lf 130303739125925) (lf 1053962173398220994) (lf 974903)) (node (node (lf 101715094446217) (lf 125356540198966) (lf 101715094446217) (lf 101715094446217)) (lf 132503030800529) (lf 139103053766813) (lf 3260687)) (node (node (lf 8191210140627843104918) (lf 16913129596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 7584161895) (lf 3342661))) (node (node (node (lf 1630343) (lf 548871) (lf 1630343) (lf 1630343)) (lf 127005875364007) (lf 581699) (lf 140203907735727)) (node (node (lf 5570224147) (lf 11274936360) (lf 5570224147) (lf 5570224147)) (lf 4228259887) (lf 14832738445) (lf 208915598884956)) (node (node (lf 120409073885339) (lf 138550948364346) (lf 120409073885339) (lf 120409073885339)) (lf 169328347742228) (lf 140202699579551) (lf 3391779)) (node (node (lf 106113677861009) (lf 138553766936676) (lf 106113677861009) (lf 106113677861009)) (lf 9298010295745849426076) (lf 132506789159081) (lf 3514795))) (node (node (node (lf 9887797121270329483268) (lf 16912449543) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128104984289445) (lf 125908377182341) (lf 13577312604388730732592)) (node (node (lf 86321931657349) (lf 11543371820) (lf 86321931657349) (lf 86321931657349)) (lf 8781505959783715651750) (lf 132505178546321) (lf 140754603065566)) (node (node (lf 88521223397517) (lf 1736771) (lf 88521223397517) (lf 88521223397517)) (lf 101167352037526) (lf 6778806307) (lf 3457325)) (node (lf 29140078338083) (lf 69823216672799) (lf 59930565189677) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3441009) (lf 286725) (lf 286725)) (lf 55528894308389) (lf 106115691405471) (lf 68727060930637)) (node (node (lf 112711552868493) (lf 11275534376) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123400) (lf 1468216364241534982) (lf 141303419363537)) (node (node (lf 117110136316053) (lf 131952938975276) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446959) (lf 14832804037) (lf 141304359002353)) (node (node (lf 88521223348365) (lf 15302418532) (lf 88521223348365) (lf 88521223348365)) (lf 101717107974297) (lf 59930430971941) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (lf 125905424130181) (lf 9371810785588483047582) (lf 132507057823917)) (node (node (lf 1433759) (lf 17046896766) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 647245) (lf 811059)) (node (node (lf 118209782161559) (lf 138550545711156) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 14967070875) (lf 3482023)) (node (node (lf 6375858207) (lf 17047289982) (lf 6375858207) (lf 6375858207)) (lf 94905178124557991190806554) (lf 131407143297191) (lf 3375425))) (node (node (node (lf 13221666949) (lf 11275395112) (lf 13221666949) (lf 13221666949)) (lf 88859811084653856798556166) (lf 106115557105825) (lf 62129856897071)) (node (node (lf 14026940553) (lf 131951865233436) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 7315497029) (lf 8523849851)) (node (node (lf 828750302635278472) (lf 105565599039546) (lf 828750302635278472) (lf 828750302635278472)) (lf 3959857203) (lf 1135028616763703500) (lf 3227925)) (node (node (lf 35736342732817) (lf 15436775526) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021037) (lf 7047258153) (lf 3244363))) (node (node (node (lf 92919001325701) (lf 1105999) (lf 92919001325701) (lf 92919001325701)) (lf 1384489) (lf 1613893) (lf 9372026984762365821102)) (node (node (lf 84672462880915) (lf 126455112319016) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 778319) (lf 1153060608667254972)) (node (node (lf 981871590655615122) (lf 13893107776) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579116744491030) (lf 6376103969) (lf 3309863)) (node (node (lf 2885984291) (lf 138554572243056) (lf 2885984291) (lf 2885984291)) (lf 69823350956091) (lf 7315742763) (lf 3391845)))) (node (node (node (node (lf 1106053) (lf 3391859) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 140200686117047) (lf 68726792429613)) (node (node (lf 112711552966797) (lf 12483493946) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318601250) (lf 8486466157489704943750) (lf 9445818464107210014928)) (node (node (lf 7822122132367603810436) (lf 102266661453876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605713) (lf 14899929286) (lf 141304291885296)) (node (node (lf 8117288054694580748428) (lf 16107724912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703145) (lf 13134568224772871192612) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (lf 8412526040113757855906) (lf 175926223028272) (lf 139104127590605)) (node (node (lf 3288473613) (lf 100066027552796) (lf 3288473613) (lf 3288473613)) (lf 11068262641749675245580) (lf 12175328519692063703106) (lf 2072757)) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 97318390276241) (lf 68725718605853) (lf 3211529)) (node (node (lf 14966595743) (lf 1753295) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 127558852591782) (lf 3506497))) (node (node (node (lf 73735) (lf 12080701492) (lf 73735) (lf 73735)) (lf 127004935774371) (lf 9445602264933595545776) (lf 110620845065368920025317422)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 14027432133) (lf 8523833451)) (node (node (lf 50031738724379) (lf 12482895930) (lf 50031738724379) (lf 50031738724379)) (lf 3691405347) (lf 1135028616360984732) (lf 3195163)) (node (node (lf 10625612834976808796176) (lf 15302574180) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472885) (lf 128108608659625) (lf 3227987))) (node (node (node (lf 110511187435657) (lf 1753223) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331929636) (lf 125907840344261) (lf 62129856946257)) (node (node (lf 1243008891726479364) (lf 98967589650476) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 16040468655) (lf 1827023) (lf 14093884496544902529086)) (node (node (lf 18143888236565) (lf 126456722931776) (lf 18143888236565) (lf 18143888236565)) (lf 11437512784544503480342) (lf 761937) (lf 3424553)) (node (lf 11208532131) (lf 69823350956079) (lf 16040943787) (lf 3359079)))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 99517145063587) (lf 105015911309471) (lf 132507057873125)) (node (node (lf 139271) (lf 1638552) (lf 139271) (lf 139271)) (lf 102816082649251) (lf 128107132035269) (lf 9445818464106941382832)) (node (node (lf 7822230220957885309060) (lf 13423247412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 62126769446953) (lf 122060220711062) (lf 3162371)) (node (node (lf 8117414157133615890572) (lf 17047249022) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 864792845495992488) (lf 61029942616103) (lf 3522871))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (lf 1368103) (lf 175926222913568) (lf 9298240007368016167084)) (node (node (lf 3288604689) (lf 13087506460) (lf 3288604689) (lf 3288604689)) (lf 97318390292621) (lf 1794243) (lf 138553767657652)) (node (node (lf 101715631349911) (lf 13893025846) (lf 101715631349911) (lf 101715631349911)) (lf 132503030833297) (lf 12839492372788972978204) (lf 3162383)) (node (node (lf 12819095703) (lf 16107044943) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 62129454243941) (lf 3195205))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 100617059360931) (lf 9445602263833815416992) (lf 140203907735787)) (node (node (lf 3422724115) (lf 11274838056) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 15906480325) (lf 68727732019293)) (node (node (lf 120407194837147) (lf 125356808634426) (lf 120407194837147) (lf 120407194837147)) (lf 169328347856916) (lf 12913288357382577569822) (lf 3490077)) (node (node (lf 88521223381137) (lf 17047404670) (lf 88521223381137) (lf 88521223381137)) (lf 103915996946589) (lf 132506789388489) (lf 3342687))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 128104447402149) (lf 125907571875973) (lf 13577312605488510992464)) (node (node (lf 117108257235091) (lf 11543273516) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 7583965201) (lf 141304358887647)) (node (node (lf 10478164982626875817996) (lf 1638467) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 855785096552431766) (lf 1585318752055590944) (lf 3195179)) (node (lf 1351717) (lf 69823216705583) (lf 68727060930667) (lf 3309933)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (lf 99517413531813) (lf 140200551833775) (lf 130307900350637)) (node (node (lf 9961593105864873607174) (lf 15302066276) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053937981860438178) (lf 8560226109437932765320) (lf 974899)) (node (node (lf 100615582834835) (lf 14362771508) (lf 100615582834835) (lf 100615582834835)) (lf 91882494582086001678942224) (lf 6241869851) (lf 3260675)) (node (node (lf 2080595991) (lf 15302459492) (lf 2080595991) (lf 2080595991)) (lf 1531963) (lf 108203214755541699262988326) (lf 3522875))) (node (node (node (lf 10000375941) (lf 1245319) (lf 10000375941) (lf 10000375941)) (lf 56628540153895) (lf 141300197744817) (lf 1957999)) (node (node (lf 10805715085) (lf 14228357148) (lf 10805715085) (lf 10805715085)) (lf 103915460059277) (lf 1679437) (lf 8523800679)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132504104607889) (lf 139103053717709) (lf 3293455)) (node (node (lf 1318945) (lf 17046683727) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 1122313) (lf 1597447) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 680003) (lf 140203773485287)) (node (node (lf 82814444134824463330082835) (lf 13892911144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 15906480269) (lf 1711436586065690716)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (lf 12416622757) (lf 1144036915530088654) (lf 3178789)) (node (node (lf 864779649745649808) (lf 139653278580836) (lf 864779649745649808) (lf 864779649745649808)) (lf 1564735) (lf 1080992019110461640) (lf 3539297))) (node (node (node (lf 86321394720901) (lf 16912539772) (lf 86321394720901) (lf 86321394720901)) (lf 6789194545579406164104) (lf 8412670172896167502018) (lf 132507192107241)) (node (node (lf 99516339658901) (lf 14228488236) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 1080978823360118984) (lf 140754603065534)) (node (node (lf 121506840682651) (lf 1736899) (lf 121506840682651) (lf 121506840682651)) (lf 855785096552431766) (lf 6913024035) (lf 3178801)) (node (lf 55528894275619) (lf 96114251527134608856825886) (lf 68726792478765) (lf 3309935))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 548869) (lf 548869)) (lf 55528088969221) (lf 140200686117051) (lf 68727060930605)) (node (node (lf 95118293049477) (lf 11543969836) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 127008023060679) (lf 141303419363505)) (node (node (lf 99516339626117) (lf 138550008840236) (lf 99516339626117) (lf 99516339626117)) (lf 35737416605737) (lf 14295802005) (lf 141304359002305)) (node (node (lf 121506840682637) (lf 15435874371) (lf 121506840682637) (lf 121506840682637)) (lf 106115288719529) (lf 13134568226422340206660) (lf 3473717))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 9371806279240076607646) (lf 139104396091597)) (node (node (lf 1695903) (lf 92369446043676) (lf 1695903) (lf 1695903)) (lf 59926403964965) (lf 745551) (lf 13651140118577370775602)) (node (node (lf 118209782145171) (lf 139650057355316) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849705) (lf 122060556427418) (lf 3514795)) (node (node (lf 10805829787) (lf 1736783) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 130857454854342) (lf 3408193))) (node (node (node (lf 13221798021) (lf 11543085063) (lf 13221798021) (lf 13221798021)) (lf 88859811120685952352403462) (lf 106115288670369) (lf 69826572574767)) (node (node (lf 11879587985) (lf 138548935098396) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 7315628109) (lf 8389615723)) (node (node (lf 828750302635262088) (lf 12482797626) (lf 828750302635262088) (lf 828750302635262088)) (lf 3557187619) (lf 995415378645057692) (lf 3326229)) (node (node (lf 2214830097) (lf 16107864176) (lf 2214830097) (lf 2214830097)) (lf 139100906021021) (lf 7584161833) (lf 3293515))) (node (node (node (lf 110511187370117) (lf 1736711) (lf 110511187370117) (lf 110511187370117)) (lf 26940786663461) (lf 1459208065340948484) (lf 9372026984762097385646)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 909391) (lf 2089087)) (node (node (lf 981886983952629915) (lf 14228652096) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437512784544503578662) (lf 778321) (lf 3326247)) (node (node (lf 6644080675) (lf 139654083887216) (lf 6644080675) (lf 6644080675)) (lf 35738356211759) (lf 7449960491) (lf 3424613)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 140200686117039) (lf 68726792233005)) (node (node (lf 918820095555379332) (lf 12886147136) (lf 918820095555379332) (lf 918820095555379332)) (lf 102816082665643) (lf 114912455614661) (lf 9445818464107210014896)) (node (node (lf 7822230220957885309074) (lf 105565196386356) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 62126769446957) (lf 122060220711062) (lf 141304291885248)) (node (node (lf 8117414157133615939732) (lf 16912449603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288703129) (lf 13134568226422339960868) (lf 3408183))) (node (node (node (lf 2483200005) (lf 3539325) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 175926223028256) (lf 130307497500845)) (node (node (lf 2214731785) (lf 102265050841116) (lf 2214731785) (lf 2214731785)) (lf 11068532859376786292772) (lf 1679555) (lf 1876181)) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (lf 132503030833321) (lf 8389369933) (lf 3227913)) (node (node (lf 10671579287) (lf 15301640271) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 1071984270166769830) (lf 3522881))) (node (node (node (lf 188423) (lf 12214255623) (lf 188423) (lf 188423)) (lf 100617059377319) (lf 9445602264933595545760) (lf 110621361578709332567638062)) (node (node (lf 1204243) (lf 100066832859176) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 14832771277) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 13893058618) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3691405331) (lf 1826911) (lf 3244315)) (node (node (lf 88521357631641) (lf 15436791910) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 132506789404873) (lf 3244381))) (node (node (node (lf 110512261177481) (lf 15301640199) (lf 110512261177481) (lf 110512261177481)) (lf 10920940888539839889416) (lf 112713432342661) (lf 62129856946225)) (node (node (lf 1243022086335799300) (lf 100067101294636) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 11745452199) (lf 1958095) (lf 14093884496544902398014)) (node (node (lf 51129505521691) (lf 131954281152576) (lf 51129505521691) (lf 51129505521691)) (lf 93696104730988573316399126) (lf 761889) (lf 3457321)) (node (lf 11476967587) (lf 69823350956063) (lf 130857723322538) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 125905424130211) (lf 140200551866551) (lf 139104396091627)) (node (node (lf 647185) (lf 1245263) (lf 647185) (lf 647185)) (lf 129205167055019) (lf 128106595131529) (lf 9445818463007429755056)) (node (node (lf 1237015) (lf 12080242740) (lf 1237015) (lf 1237015)) (lf 62125695639569) (lf 1794139) (lf 3195139)) (node (node (lf 1302559) (lf 1638479) (lf 1302559) (lf 1302559)) (lf 833265998702641304) (lf 61029808365607) (lf 3359035))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (lf 30239321546787) (lf 106115691421873) (lf 9298240007368015970476)) (node (node (lf 5436088337) (lf 13423050780) (lf 5436088337) (lf 5436088337)) (lf 130304007577771) (lf 1925315) (lf 1040503)) (node (node (lf 101715094462601) (lf 14228570166) (lf 101715094462601) (lf 101715094462601)) (lf 106114751733905) (lf 139103053766869) (lf 3211535)) (node (node (lf 14966579351) (lf 16107823216) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 7047274597) (lf 3227973))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 127005338427555) (lf 1597507) (lf 140203907735783)) (node (node (lf 5570207763) (lf 13087604776) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 13758931085) (lf 1711436586065690716)) (node (node (lf 102814874558611) (lf 126456320278586) (lf 102814874558611) (lf 102814874558611)) (lf 1387137825643986964) (lf 140202699612375) (lf 3522845)) (node (node (lf 106113677893785) (lf 126459138850916) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 132506789388457) (lf 3408225))) (node (node (node (lf 42334217805837) (lf 16107044871) (lf 42334217805837) (lf 42334217805837)) (lf 97318121824393) (lf 117111747289221) (lf 13577312605488510992432)) (node (node (lf 99516339626131) (lf 13087637548) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 132505178579145) (lf 141304358756543)) (node (node (lf 10478164982626875768844) (lf 1638595) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 104465954168998) (lf 6913040483) (lf 3309867)) (node (lf 29139809902627) (lf 69823216705567) (lf 62129722712109) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 140200551833759) (lf 139104127639725)) (node (node (lf 1302673) (lf 15436284006) (lf 1302673) (lf 1302673)) (lf 1053944579064422562) (lf 1044945627757707400) (lf 1007715)) (node (node (lf 118207768879251) (lf 125356405981236) (lf 118207768879251) (lf 118207768879251)) (lf 97318524526761) (lf 6376087579) (lf 3293443)) (node (node (lf 4228112411) (lf 15436677222) (lf 4228112411) (lf 4228112411)) (lf 11585104751532957909034) (lf 108203214782563847118569510) (lf 3277119))) (node (node (node (lf 11074117765) (lf 10469212167) (lf 11074117765) (lf 11074117765)) (lf 56628540137507) (lf 141300197744801) (lf 62129856929895)) (node (node (lf 14026940557) (lf 14362574876) (lf 14026940557) (lf 14026940557)) (lf 130303739125901) (lf 5436448837) (lf 8523800631)) (node (node (lf 720660063086346376) (lf 131953610063926) (lf 720660063086346376) (lf 720660063086346376)) (lf 8855234388183685070992) (lf 121510330736797) (lf 3326223)) (node (node (lf 35736342749213) (lf 17047347326) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 7047274537) (lf 3293511))) (node (node (node (lf 1188959098322862084) (lf 1105987) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 8486285992611741450374) (lf 811075) (lf 140203773452463)) (node (node (lf 10134659219) (lf 14228455464) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 8707854109071898083468) (lf 208915598770268)) (node (node (lf 120407194820755) (lf 12885450816) (lf 120407194820755) (lf 120407194820755)) (lf 12685058213) (lf 1004422578034032798) (lf 3227941)) (node (node (lf 864779649745617040) (lf 131956831289446) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738356244535) (lf 1049465172316979368) (lf 3309923))) (node (node (node (lf 95117487743109) (lf 17046683655) (lf 95117487743109) (lf 95117487743109)) (lf 8560118009301034123428) (lf 8412634141899923931268) (lf 141303419363565)) (node (node (lf 117108525703317) (lf 14362705964) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622125) (lf 941365585509941392) (lf 140754602934462)) (node (node (lf 86322065875085) (lf 1753155) (lf 86322065875085) (lf 86322065875085)) (lf 104465886920854) (lf 106993846205060452603936802) (lf 3326257)) (node (lf 29140078370853) (lf 96114251522628260181950494) (lf 68727060930661) (lf 3342703))))) (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 29140078338053) (lf 106115691372719) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 12080840756) (lf 112710479093893) (lf 112710479093893)) (lf 1400875) (lf 7896134315035445444742) (lf 132507191877809)) (node (node (lf 117108525670533) (lf 139649520484396) (lf 117108525670533) (lf 117108525670533)) (lf 26941055115281) (lf 120960574849172) (lf 141304358904001)) (node (node (lf 121508719763613) (lf 15436636262) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719513) (lf 13134568226422340206628) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 1581121) (lf 139104396091565)) (node (node (lf 927837191354318982) (lf 94568469331996) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055082509) (lf 876623) (lf 2072805)) (node (node (lf 118209782210711) (lf 102266795671606) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 1810525) (lf 3547567)) (node (node (lf 10805829783) (lf 1736911) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 130857454854310) (lf 3440961))) (node (node (node (lf 7231862348606289805445) (lf 11543830572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 96218610196643) (lf 141300197630113) (lf 69826438324327)) (node (node (lf 14027071633) (lf 139648446742556) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 7315496973) (lf 8389615707)) (node (node (lf 1269787) (lf 13087752250) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 1135028616763703452) (lf 3211543)) (node (node (lf 4362346525) (lf 16913170556) (lf 4362346525) (lf 4362346525)) (lf 106115557138605) (lf 132506789404901) (lf 3342667))) (node (node (node (lf 110512261111941) (lf 1736839) (lf 110512261111941) (lf 110512261111941)) (lf 57727649128487) (lf 1459221259480481796) (lf 9372022478413690945710)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 1712335) (lf 69826438225983)) (node (node (lf 981886983952621714) (lf 14362869824) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578646) (lf 778273) (lf 3375401)) (node (node (lf 2886000675) (lf 139654889193596) (lf 2886000675) (lf 2886000675)) (lf 35738356211743) (lf 16040960235) (lf 3457381)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (lf 88255274378863047984037892) (lf 140200686117023) (lf 110016382146554406048989228)) (node (node (lf 918828891648401540) (lf 1245251) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 128106595147973) (lf 8892402629997261095088)) (node (node (lf 7822230218758660702340) (lf 12080144436) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62125695672337) (lf 14899929238) (lf 141304291786944)) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101716973658265) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 1441187619047604256) (lf 139104127393965)) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786243596) (lf 1794253) (lf 1876149)) (node (node (lf 101715094462613) (lf 13423263798) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766673) (lf 8389369885) (lf 3195149)) (node (node (lf 12819095707) (lf 15302516836) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 130857387475110) (lf 3547567))) (node (node (node (lf 319495) (lf 12214919222) (lf 319495) (lf 319495)) (lf 127005338443943) (lf 9445602264933595480224) (lf 110621361574202983892762670)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 15906513101) (lf 8523833403)) (node (node (lf 10404369013426501148690) (lf 14228602938) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1482805) (lf 8523604059) (lf 3326235)) (node (node (lf 106113677910173) (lf 16107880560) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 132506789404841) (lf 3211615))) (node (node (node (lf 110512261243017) (lf 15301927012) (lf 110512261243017) (lf 110512261243017)) (lf 10920940892388331929608) (lf 125908377215173) (lf 62129856913489)) (node (node (lf 86321931657363) (lf 102266124582956) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 1712209) (lf 14093884496544365527102)) (node (node (lf 51129237069845) (lf 138551351017536) (lf 51129237069845) (lf 51129237069845)) (lf 101717107859607) (lf 6241787937) (lf 3522857)) (node (lf 11476983971) (lf 34638576148527) (lf 1941613) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 99517413499043) (lf 140200551866543) (lf 132507057873069)) (node (node (lf 647199) (lf 1736856) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 1044949476249747652) (lf 1007735)) (node (node (lf 1252017190627065862) (lf 13893009460) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 62126769446929) (lf 6376104027) (lf 3227907)) (node (node (lf 2214846491) (lf 1736904) (lf 2214846491) (lf 2214846491)) (lf 864792845495894168) (lf 108203214782563847118798918) (lf 3391803))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 106115691389089) (lf 9298226494919463764140)) (node (node (lf 5436219409) (lf 10469629980) (lf 5436219409) (lf 5436219409)) (lf 95119232770189) (lf 1925339) (lf 974951)) (node (node (lf 88520954912905) (lf 14362787894) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607913) (lf 121510733455517) (lf 3244303)) (node (node (lf 14966841503) (lf 16912449615) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 57731273498665) (lf 3293509))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 127005875298467) (lf 565315) (lf 132507192058031)) (node (node (lf 1812127763) (lf 13423149096) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 15906611405) (lf 208915598884972)) (node (node (lf 120407060603027) (lf 131953878499386) (lf 120407060603027) (lf 120407060603027)) (lf 1387137825643986964) (lf 122610245099679) (lf 3178785)) (node (node (lf 106113677893777) (lf 131956697071716) (lf 106113677893777) (lf 106113677893777)) (lf 139100905906333) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 9887797112474236461060) (lf 16107233392) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101716168335497) (lf 125907840311429) (lf 13577312605488242360368)) (node (node (lf 117108525670547) (lf 13423181868) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 132505178579089) (lf 140203773386943)) (node (node (lf 88521223397525) (lf 1597519) (lf 88521223397525) (lf 88521223397525)) (lf 104465954168982) (lf 7181475939) (lf 3326251)) (node (lf 55528088969251) (lf 69823216672815) (lf 68726792478821) (lf 3244399)))) (node (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 7084410014100092207262) (lf 139104396091621)) (node (node (lf 1433745) (lf 16107372656) (lf 1433745) (lf 1433745)) (lf 1417261) (lf 1044949476249747592) (lf 1007667)) (node (node (lf 100615985504407) (lf 126455917625396) (lf 100615985504407) (lf 100615985504407)) (lf 106114751783085) (lf 14967087323) (lf 3350935)) (node (node (lf 4228112407) (lf 16107765872) (lf 4228112407) (lf 4228112407)) (lf 11585104751532957909018) (lf 131407277777095) (lf 3326271))) (node (node (node (lf 13221601413) (lf 10470088732) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 106115557171377) (lf 69826572574827)) (node (node (lf 10805715081) (lf 125354795368476) (lf 10805715081) (lf 10805715081)) (lf 130304007577765) (lf 7315529805) (lf 7986798647)) (node (node (lf 828750302635278484) (lf 138550679928886) (lf 828750302635278484) (lf 828750302635278484)) (lf 8855301943827497287824) (lf 139103053717661) (lf 3358995)) (node (node (lf 2214846493) (lf 1753300) (lf 2214846493) (lf 2214846493)) (lf 139100906021045) (lf 7584161893) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 1638407) (lf 84122371432581) (lf 84122371432581)) (lf 8486322024707362447494) (lf 1614019) (lf 9372026984762366017742)) (node (node (lf 10403094675) (lf 14362673192) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 663631) (lf 16980484285)) (node (node (lf 120409073901723) (lf 13087801408) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 1144036915530023070) (lf 3211559)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 35738356244527) (lf 1925227) (lf 3342691))) (node (node (node (lf 95118293082253) (lf 17046757502) (lf 95118293082253) (lf 95118293082253)) (lf 8560081976655523119240) (lf 8412670172895966150788) (lf 132507192107217)) (node (node (lf 99516071190661) (lf 125355869110316) (lf 99516071190661) (lf 99516071190661)) (lf 35737416622121) (lf 1080978823360118928) (lf 1153061708313116862)) (node (node (lf 121506572230805) (lf 1753283) (lf 121506572230805) (lf 121506572230805)) (lf 106115288719541) (lf 1876069) (lf 3375413)) (node (lf 55528357437477) (lf 106115691405495) (lf 62129722662989) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p2456845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aee18c89f993f2026a3f3cabb0fcd2ebe2fe86d6975b1e9421647358e6a026a5d5c5750b2d0d5e50b8356975306c40b34ba78f4e1e3c5b94ac7958e1db2391c7230ed92e9608e80e2974713d434a4ba184a20dd23b5c8150ed52e7e0928378973b1ae44a047c38f8612aa5cdca990ed12e660918510972f016c1384b7f81c22dfa5cac12306ed2e4e1ed837497231adc4f04b8f82460e241bb4aad955a284a5c6c3370d2904c6098827a9717176434a4b898d6e1ae44f08b3b12812e1e1248374970b278408a8ac49707022c16843ef846e0fbc1b24b8185da07bc14e4b7f835a059a390c7830f0a1c8439188270fce2df636d869d0b0d2dee1e18291059d2de61a18a4496ef048c1bc4b75890a17242d54b738d7e08ec1b24b71809a013c1b44b6f8b0e2db634e86d696d716dc11d826a96d306b40b14b67967e2d964fd835084630ffc1d5422b8456003c1184b6381be14840b14b6183b20cd41c8845087fb026c1fe879d8e721fe43ce4b5f93fe1b5a5aec1ab16b703140534741801203ac389881d0e812d6630a868a96af19442d24b55823e029a5a9c3e90855293e5278794905f20bc418877e96a31e2c4104b4f864a029a5a5c5930dd52cfe59f88b51176220445e8b4b118216d45a6c6ad117d2d2e2d888b3107e1214562811d169200742d5824b114a1ab42e188be96930194238849c968f195412885a6968b0cec19380a6968713e40534b418d6a1b02175c0c505d6029a59fc8810d821adc35c88c1117a22ac59ec8b51677048c5624b398aea161a59bc81f0e292cd627986789667122c2e8848696630eac2918700965f1b0c36b4b2d86860d5c51b86d6965720544134b298bce198c17b82f107512c9e05780ad08611bc60d885230abd1bbe37886970ddd2c96367839c96471a6c34f86ec964301fc5874b1f8d3a1a7c58ec5891637285c1a84b198cb20c943494b1785ea0bac1414b15834e076a589c6bd07e20d9a588c69f0db12c3e3a980a7161b054420983aa8ea70a343a94b0b85e60a0a584c6410ce52c1e2428512960b05540714b038f8212aa580c3bb07551d4e20883a88e4b1c943a94aff882e10640534afd87e225c257dc28f075d2be61ed83aa955310045544af7834a2b7257ac5b10d812b761d583af03522b72579c31d014d2bc620a83768e531ca441786ec95df09342088372855f03f409e428b85560abc2f1828a95db2b2455a4aeb881a103c0534ae9850607ac1424ae787fe0dda572c24d014d2b8e14782c895c30c941414adf865a087c1424add85de029a56dc21505012b5e35c8ad695b327ec3604ad78d8227ec55b4751904a1d4256ac43315060d62569c21b065a0a12568c41d06ed2b3e1288280959b19640534acb8caa1bea564c7e70d822b1e3918816958b12142884ac38d862b0630586d6957f1eb42194abd8d921b6254ec2af153a1b5a55dc80710512ae61248378956f0d041aa4ab58aea16d42c44ab388161bea558c01d155f117c230849c955b285c2c44aab858e0b2426d808c9553100c0534aa1849a2a82553c24906e52a961748aa38352029a550c40706e52a7e191824d05051d5639187848e4f1c9c3aa4a9d90521de6403877893fb093c05347e393fa1f8a54dc323014d2a6641287e2952f0a1414181eb045d2a5620283aa9527127c24e84cb08fd2a46242849e947716fc3608a1d08611eb63d68a3b0d812a3e24285aa8e971d1c40f874a951b1764196827e95170ca410d838b04f52a265448329065a25b2544c8f1066e240a543ca7712c91d7e14487730ebd2a1610f85d704fd2a0e3c087a4950303cc0a04773903e1dca53fc38f0722243253ec5b50d8125ee4bd801c94f716e43604a7990ce269c05347e5902a1f924a3c94710a6007253bc103028129d61c6838f11a129ce35586b1138d29c61b48a6f8f161d9a536c1b102c529ae1f886ec94d3190c31e8a67813612ac39a881f0f81299625b854882530dd41bc81b30251298e51083668fb328ac21947d78fb21f5a411c823104a1f52530ca2910011ffe52f87fe94a7294c41747938e4e1e4a52fc831105d297640a881294b71fac4074a598a9a1ba252bc8350f1f20543c74a5584761662529c8310f452946311833305a202f434a47898e4e1e22527c831104129360f982849413102c504480990121a92525c33703a21142524c1510755291e35f85990d460da239ec07f05a11c7e04d871f0e7929160fe8350948701fc0654a4184120d4251fc069112528f60f7826094771c9c40d4a098722103c19b80a700d2282251cc20306a128de5038826946b0d0c1a94a3380b6032a518c2d1059a07b414e4a2f945610b2516c6d914571e94514c8251045289e3c5880e944b0e2c2254a238b321f843f5c8310fd528863d1878b90621e2a50fc42d143b204c40a87a69437002404d8715103e1cd238cc0090e2f1c6438b4a198b0e285e3c28a15900e1f9a509c34306a128461a08352941f1c9c3d64a0d822a0d9a505c00909561c5c40687c294130a0c14281eb04c1281e3908782940b1b2436b4a038dae280636089ff904627f6412881093f720443c0c8250f0127e6399881d0ef527de1e083a7059927d62e78251050512d625a801c93e708ec2cc86a306c927c611f86430b3127be4f689d50b72275a4f6c5bf0b6a27724f5c9390b7e24f24f4c30d0855) (ReplayFast.packedGroup 6 0xa3c148801110b7006440f484b807e0232423cbd50e321d6c3e18609041d210e16682c70c2e188c00d8011045920fe4b182910022258c14782910032201a41dc40d141120c63838c0e904b0f0458740a58d922cb2050c0a10149007643b801c903b21ec40e480d90762032405c84f1015201e42b8806900b212c402481f90ce25ea3fcc86b0ff11fb643987ec8fbf20fc3ef47dd90de1f723e8c87f0fa11f2e42187ca8f93211c3e447c590c21f123dec4e916651e8643187bc809301243d0446180b2118222ac85d08a912e602b8a3c891713a4245448789d2121a244c4e90911120e27084590905006e00d84b88023004425c4019803212e200ec98b003920764c7801c901b224400e480b925a0072403c95f00392016488801c8ff325fc00e47ed930e00723efc8b300391f764c1801c8fa3264c00e47cb91aa00723e4c8f500391f164ba801c8f7b25dc00e47a190b60072259c4b300391186230801c88ab115400e44ad895a007222fc45f00391e7e3d0879e8efb1e843be47778f421dda3b2c7a10ec91d3e3d0874e8e8b1e843a247318f421cc2255c7d10955026e3e8809a80131f4400447b78fa21eda3ddc7d10f791c6e3fc871a8a0320342804761901a1d823aec80d0eb91d0e40687428f6720343dd47af903e2c0a38ac81f0e291e5e40f87b28e5f207c3974733903a1cca3b8c81d0ee11dbe3d7876e8d4b209435241e9904a07a23acc8250f2d132640384c88e7f201c402473b900e1fb206dc83101b51a9640586a48afb1f742be47378fbe15f2280c7cb0a0113263e484c889571f1425541e98eb207a206dc73f01b5026e39d809a8e671ccc04d471d8e6e026a004c71d00111c6e38d800896430f045ec4ae587122b923e0c4e50f812bde1e08b2089db13b45944aaf8d6a2e22052c0a515ed2a4e5578a9298f31adc53d4a7d8d6e29f24f8c6bf13e1292e1c88a4a97bb17645ee4b7b8c3a2dea63bc5b516712cce2308b3297bf031c58a4b1386922c4a56fc5d515bd2a7e1c28a9e848b013c1224241809e0902121c04f0485140622d85008afb11742be464d89ca1932325c4e50c95193e272864e8aa7138c2a9446588ae1192233c45708cd0176025805c890701442414117809a045a5aec5cf17bd0bae27682ea89fb13ac5ae407180a601c2273c4e709f913fe27384fe89f7139c27d412b80aa04aa51ec2ed1479097e02b825e84bb015c12e466189da198212dc05704b5098602b82608abf13ac2af447b88be11ea23ec45f08f9197e276865e8cc713b4331466589da19922aec4eb0ab9156e275855a89171184245448788c2121a333c4ed0ccd1226230848897cb0bc45f24b6382fe2d8a378c4eb0de131d6205870708a131ce2ba859898e312142d24bb9890a2ee239cc73901352cde08b8009166e1d1a637c347068a080438c4c6d849e0be238ac715001131ae030827a98d317bc1644c678b8617144eb4c658a9a1c023cdc7af0f35318e513836498c30e7c62fc77f0f2b20c43ca4aa5818a2a9262ec6a30b0d1c4e004820f0e2620743ad47298a9a1ca262dc6a306a9316619580a6901320c4404432186660c840534c578bd60a72521c28f07511d360358a428e2f053400487170e991f06255864b0f82207c3fa4c5594be203a629c3a7058d31462a6850a989f049c1bb4c4d8a3e1bf2625c4d709b20b32624c1f3058d1436091850c988f015402b8372965725345954c458b8a2d02621c3c118830a441d44c3f8ca61bea61ec6c3168227fc36a4c3b9106080c44d4c39899a135c3484c378406275a61ac0c1008d30ce311858e8bcf179c37d4c0f876e303c20283b714922d12618c233050530be38386550d191d5e072813c8397026c0e58733103a1d5a616c623043e163a615c63b0d19109604f809d084930a632d86fa984f1b0c36c4c25822a308e02d813c8f3b0fec3ce809a8e731fe439c4c218662075c5214b9d8d6a2e7260fc1f304fd307610188fe9837135c2a14c1986822dca60bc5210755305635c8936948713e45214c1380fe06225f4c6c306822fa223fc45f08fd30461da8c0f880a113a606c5cd0caa1a4a605c39108a5302608e850e980f048c2874ae586ee0dd408f8ae4980b048c09f4c03849a0dd23c1c6c30f05300628f850a97231ad45c84bff89a2133424b4a598c7629625fec409080e029a5fdc3b711552fe610481fd11c12fde1a08a4497eb235c2de899c95370cd454d4bf3883610740534bf18246050a548c06f15212fbe03480ca97db182c30289d697d7093c32e85a68a97171436045478a9612bc2a34be98f060d4a595c853014d1e0e3c18b2b0db12f9e08a854d0a1d2f962f5829a97c7084414782c697c30a3c0f84bdf849e195c2d34bdd867201b41414bdb8d861bb25ebc07f17ad2f665878b2117af074c0c94bd5903a1c4c00447b5901a1ed240ac06f0505204e409881510051cb6406872c97a719542d24aa1870a2a825e8c32908952f3e3648bcd8a5e1b625e5c38b06bd1f1e3e384aa979328842164bc78d2a179c3494bc584660df25cdc5750b6e2dac5cd858697870d041b44aa386f20ddc1798aa297830f6c1be4bbf87920d7a5dec69f0d461b6c5ddc7e70b0d2ee6037849c976f016c5db4ab786820d423b6c203156d1d563aa876c976f08cc1374bb594c219e25d9c1d715512ec6197831f014d)) (q (ReplayFast.packedGroup 6 0x36be6d48dad92aa1b0435c892712a2222c59d89489b57195437c81b70df536a635b85bd0d81369e2778692974b0cb4346477b87ca0f9c38f87330ef62e94294852d1ae21f1c18d8da58d8a17ec36b4ba58e661dec36c86dd0d8a1b1c5d28a670c1a0c6a618cc3106d1368e2d98ba69b4323bc30589529b3f1f9c5974d9d862e2e963018ba49b3714a429687ae9b331e2c3f583690b3604542408510996f2a642c24ba7993e190465b464784760fa435e86c30682218c5d382650f1a20b441b87810dae1b643758bdb0226291426286470a2e33f2132c341141e1e243c982650855323e35e85ab0b4a08cc31d8c8f10c5365e07e85069b2b297c64f4d9383aa03f409f4d918a52363e36386d89b1b1b6436b84c50a521f0a132c36504ca0d426c5c56317b5362621584331a9e0f946c3c1c914cd361654c8d609b070c440e484329b031a742c24d7f98ba0d4259cc5fd04062ce26bec1a706ed1b2e0eb81cf17fa1b2a5dacbb50db935ee2c28d798d3a1b526bbc5f70f852c7e101858d163e34b26bac5c1040609aa6b9c3eb07da299a6b7c5f31add35c61818ba514ce35be36286d698df0d6463783529adb17a414e4d6b8a1e0de417981b7084135a62d986bb0c822eaa6b3c5270db1359659783e9145d358e24c8d6188c616126aec25706f91b2e5d8844a8bff1b2c6ae45f18be217fa6afc641193e1bbc3658c969abb1b345334d5b8d9a1ba2646c4f31919324e1018c929ab3071c2b94d578c0219d2089c34114710436086800d02252e9e18983e9174e2d4a6aaca57193d354e49386c9127d35461d883a9076e058a6a7c3e71a9b07042164d4b86d20d9438d819f0e92045a6a4c1430282074c0884d478e7e1ea26a2c30d0c0a10bc51586d685370bb414d4d4382aa0eaa14dc1ef05352d3e19c8b4e9a830d041f483669a7f120c3d987c29a7b2b641a94d3b8d3e1baa5aac38717fa0dd41bb825916a9346e2fc8d1a9a730e0c1bc4d3783fe0c243008b9a9a6b0d2c1a687148fb31f6436e4d33965e298653086749a630cc41e6844e9a5f348c3058d2d942a20a436b4d2b8bfa080c36b8d29946e0d42693ca371579349619883c708a5348e3058ca89a430bd412d4d1f844e30ca68ec39f01ae05361ce839f0bc605343a787c69a2f0f1c68b4a698cf219d427984f114d11cf6197873c9a3715dc6544d198a9a2f6a68bc44d08a60cbc575419787c2065c2164d158ee61fd43254d1385c60b6c1354197832e0e7a688c2db0f81343e2bb858487df0d241f74d0d8f8615e438c4d0b85fe0fac2154d0984ae169a67fc34919fd341e0fa87149a0b0d245b94d0387c62f6a680c3f10dd533fe1f883a299fb183c25587f299f7102c1bb4cf983360e7a67bc19f03360e8a67acb711099338e2bc8ce299e728742154cc986fe114c664844c99e30d241b34cef810a011a676c27103c209ba675c24504dd33a61bf8c9588160dd24dcc63b0bd9269e4dc801b0022006440e485b934e216a4d7c9af0c57187c31589b5936a006c0088019003926be4eb89af0c4a006c0088c9499cf1ae44844ce587f20fdc39a4ce383ee161a670c3db1789337e1a1839e99bb071c216402584d6009413740f581ea04144064cdb99a20d2449543d587960f544574cd989be139433b4cd785f609aa66ac2ff07be10aa2cac59504dd334e27284e30dd1334622d845d10110fd6367855107e9333636783f30c8a1baa46dc8db1999333e112835e8bff17fc3e14ccd8022006c00c87ca99970f8c6514c91879e3242529ca53085933262048b44998f0f6c2244cc58ec20912661c6410d761ba2660c5f10aee161a65fc6770ad21bba1fac3f50dd932f60418a30997709ac11985a69973028c04e833e996f1ffc33a4cb595060d4242dc01110b532ce1ed8cb18c761bea648c453089a10245d8496392c63242656ca3507c632b2657ca830855320e0088c82983b07f460e4cad950610b2093c1270a211cee39d878499570fac1f6871c992715d42db8586922f245c6494ca983fe161a653c9330036004400c880a824f049c2af850a994b0bcc12e4ca38d9e327a650c6cf07c610ac5298c9f8d7619043754c9d8d7e08ec2db85750b35326e1e78c998c4e1b8a64bc54f0aa2299a64ac0190fb9324e00d801900222012648c01b003200444034c8f94ae1baa3e9c74f0fa532362788a6699171794004c0090eea0a22644c0d70e9705343a58116990f0c142154c8594be1baa641c01b00321f7a42dc01b10b53206184867898ff1af41b24c7d8cb6169263dc52f038e05c2607c1ad01c204aa5ecc3c100fe0b1a5d2c3030be6299a5c4c23306d2045413bc13d04ee04fa599c3c10e792cb632d85ec8eaf04543ab4b29851e084412481f0961f03cc08d811902762bbc03480a696070ffc1da838708922ec408f8376947b0ca41c8844888f311e4022863105a1282662080189327141c4c7c0df0755262e3c0878c930f0ed41d3843b0599260e20a83b092ff01ac27c80ca92f703cc5d242bd857a0ae40234977868a0d1c38c49758d6a2e4412b87d092bf054420983ac925b10541d4491180c2032a47ac3b5063e0cbc45948d591c217f447241198232056c07148b39552029c0a883ac91231b7436b852b0a621b143e148778a420eba437c8a5040622fa433c34106cd218e1a0836490c30584259485d934e) (ReplayFast.packedGroup 6 0x324c2c485ef08c61a5425082fb172d39361e083aa9c971e4c3f44d418d7a3502724c6290c2e269a723c1590321375614886170ca217b26b8c5e9076134fe1c880690275159635d856488f311d423c4b0f80262c3a31cc4591a7d18ce31984b10c71336618b8d7094d333645344c978b9e375223cc03f08f11b2e1e686ca991b137c64649f38d7e27ca587c389161d138e2718c969a7f138c69f4b398b762ce23d8c4570f6122ce1db88b29547385c5514d8f8b96363a6fbc6b90d8136e620e8d7c9b6717246d94c6b865631aa64dc7071bed1cf61e6873c92eb25d45ce40a1813a0282315c5cd1b7103d607d80f48c33186431545a18e12326a08cc0f30231015e02b85a09097135442547bd80b21ef2245c0590915122602c84889c6f10ac21983df03921c724dec9bd002238da722c1ef04b9390e2dd831304d5390614683a88eab1d541a84e3f8ede09aa71ec291075d38ee01187409a0f131c0b94bc986a60d440748d068fcf2f2443146db8fce1b6a71cca370db904ae04e80690256050a71bc9bd003600643e84b1f8bfa2c7a6a8c3b1035a354271ac3351bd538ce1ff837498d708746354d618bde3582718c2510ba22a3a69fc54f1a7d04a670b8128890f01642434c4f97fa313c0534e2f849a10441ba4e2d841218046f84bd1879e2f42715c24b0b4d38a61e081550321389e5668d8c9c4b0de40d983749c4717bc3464e218d861ba270fc4150df53876229844b081a36d270dc03904f50d5e300820906ae37c270cc7e70db9385e02a805706f13856126841b06e934b62fe8d2d1be5384e19580611c2308741424e0f83f21c6252cc48518e229642854e0d8d760fac32486ea9c17088c1424da38d8617f46d14e098bfa34ca703cbe50e01381624d84d308fd380e4b3830d11f938064b2830d11f5367e2fe8d9f1be537fe3be87c69bfb112417c8db49bf71c7c2fb86090f8d37e61ff844a9bef10346fac6590df537ce2fe8df099cb1af467287350aa21bb26f8c5750b66161a6f7c3d306bd37b603782849bd701b41424de9839210a41ce81e305aa286a2b2c8290e7e208452f85b30c822c242b286e89bcf095c1bc4035827e00d40a145a18b4212226f2c03908fd377e00680170459376e13e80c1050131661748c589b971b0c5e64d8f8446085423085aa99071e0451483510d3e1b6a45cc8b919053436189842a98c30d0c3648c6106a12d6e0d28b5a8b5b174424285ac85e70bbc17981f097ab23b40fe88cc959b1b142fb86d693fb15dc686494d88c6141a428c391066a0c8c5fe80a706f7047c1bd483b82362a02390cbd513fa21444a1852f1bb620ec19b832912ae23bc2fe82090e422ef41a8483b9bb614bc41d89570bfa363c36e483b93fa21444a1888b1bb620ec2ec894890a707ec10680e7108d20ee6e5852f1b1e253442986dd0db217bc361895b0e0e20ec3468b6114962b326e5c52f0b9e372c6c7c82714ba363a6edc52f13fa21444a185b10b6a16fc4a4895512ae0cdc6e5882d0f12222c19b839100de0a144fa81f3156e249a6e5c6dd0db217bc3618c2f12b536b65dd8ac29b1f1b0435b8dac8a5714ac6c74d7786b20d4407380e90d3e0d1458887190dae14ac2988d769b5f082430583510d3e1b5a4fec9fd119d316e23180e518b616224fec5c3040627f45eac9590d52253a3d8cbd50f6211924fec52f13f92cae4ff8b2e95232b1c13849fd9b5e206c40887891452252e5888350928f1f8c2c34851929e25244a6885310a225146e581f3040608240fd820d119e23bc4a389550ba2222c0378ddb159e249c1a08ddf06a603940738719038e252c36085bf152225444ab84f9090a0cb4285851104fe06d44fe494b959e249c428894b101e206c3c58a0f1a9e10b421983db07d20f9417d895b0e3a09fc0548317049e2e245958957035619543804ddf8ba2376c3c088110d8216fc6ef8956959f0e2456749478d6e372c10188cf041a07ec0f9894910a225144a581c714fa203c40d878b141e1e24216843307b60b6417d888b00de25444a389270682353c1a980e70e321c6c38e8749062e045c4ab83691bc717646f0c23304fd251e0378389024605045408aa70202251a6e5c9491b961e044088de11bc629f44aa4de38f0220443608ddb111537864a4888b0b7e255c2da89550b86233c2d88ddf9bbe2544548848509f22cac12785aa9bbf25440908ac49bbb0e2408f81429bb71ae44a88b3b124d376632a85a69baf05140d381409bab0e241288283028a05040d38b4e9b9725246e5894d10a621444a2835106b20d041a2834701d2249c5ea888b0f6237542d885c30b6a16fc467895512ae0e24128806f06f20a0c08f8b4e9bab1a6c3608811153216242c384c308c9374e3b0871c9ba325dc6e14dcf85b60b5c2cc4dcd84a20e241ba4dcb929215d44aa8dcb0ba237244674dcb8aea25546e488cf129e254444584850b5614445a4824b023a251a565c7031595372634c86a30b86080c6e3cb650d812a464a88a91111537160fd820d12ee1c546e1c0e706a537061a886a30b1136f61018dbc9b7f07ec38c4dbd84120c6a6ddc2030b190a7616882c70c2e0a726dac1d71b6936e63288c709b6f19442d34db5839e029a6d9cb751a4231c25a1cc0d1b562d0a605c1d518150bae205844d089635f41754db18b8e2f4a6c0cd810dad))) (q (q (ReplayFast.packedGroup 6 0x239c49189df1b5215d440788110f162a6460c8589127e118c49686650bda006c29e84dc9ce30f043548bbd176239c25dec3db1d3610542dd8bbd11c2239447188cd1be21f8c6fb4bbd9cee2ef4749896c977b16ec5de8527032603947508e9f12422b5c49e4ea1923e2b5c49d4e9f9b523a7640d8a0f1a1939de73b88e69d3716ec6cf8b911d2e278c4ec89df159237c274bcb911d2e275c4ee8e998d821f8c63b4e979d2227544b58e959a1a10943d34e919d2a25c474689249ce316ec1e086a907fe0a945548453072a03f45eb8527172235944f189d913be31e43f18df09acb1b044088a9914521b5434e86c30b0e276a5d9c3c1002a10e414782c504321ac45528e71059a0b1c42185ef03e6191e5d981bb07b6191c57f841503a6220c44f8d6513aa25ac49d86b91d2d359645085bb16723a442b58bbc8c8f367c2dd81a903760f6c74c81d3014e104473b8e9b0c8e3a544b58d6512753a6e4f28e9b13cd3a666cf88a11d32279474dc971124a3a344f04e999b3e16ec44f8e9513aa25ac5c88e97862628ea74ac6c3193e2e9c4198313153237cc4b44d9f91c2239c47288e91b3e238a749cb3912d5191e4d989e512422624323896c9d232ce418986791a8f351c2154b39921a25a44948e1d167139de4b789e3062639da747c9d5123e1db449d464793ba191c49e461b91c223944748da311c5086610c861b059d3a3668687a30f4a297c54c8b3913b63a2e3618c9e977b16ec7458e8d177a239c18989e2977b1b74416878906a20d045de89389d1b248418988ca9d1739dc743891d1212232c5cd891e9d0f10ac64187a49cef239c49f89d91736277a739c28f07820ea41d781af058a005421c83211ce2210a725c28f07820eba30dc61b1c950b16147801508720f04045807f00362aa457f83af035e209421182f305ee0b142f64e71851e00541e0821117b20ebc1798e6f835e029a317c62f0c3a006a421c2cd0c52210a725c62d003531a61748c688b77392c73789d50b76275a737c5b70b822772725c8e111ca16cc4714e1d8682392c5b94c6991ea108a58fc8d7163e267c2e0899a963f221c44d8b1f113d2f562fe858c978f149c6414afb8d2e1b5a548c4e50e6a026c38a87fb004a0c4c3264a6587e231fa4fbc78114522c441a9493389622992427c433085a0d641a8831119561e66074897688730f040ac8afa884b17143f28a5d0b0e1a642a542a5880a0ea20bec4010759020673b808082af1a4c267868c81032a44040833102ae0a94224817d056f2424358893482fb0d3c49a82b7011602140be8bc7031905f604280f702fa202c14783ac856f064c07e810701ee0e545f1880a854b055c04083311522213c4998aa900fe063c4fb81590c52185c6534157952239c40c681470102064c03f89270b4224fc0ab89090686354c198884f12660adc69884490e0e250449a8e73101e206c40887950f1228a41d083510dae0a1c15242b7828e0d0c1ed81af073e029c3cc879505de281c41083510dae0a960f98c6882af2a440408331109e24cc7468e1d08921094737884f1266064c0c68bbf011602140d782b7042e0b14053880b05ee055c2f68ca681030a944a087071d0e2a447388193031a24cc4278831124e0204745893f0676113c1ed8e1d028e2f5421c4e8d871a3186358889697ab1c1c5ea8c609d17249c4a0870711da2a443718e850d4e17bc65386ab1272148c484820906861be41a886550f0a24ec730ca1518ed0a967438a911ce2064c040818d06761b94152893f0e123a142278ca702b21092152ca911ce206347438193017a02e404088ed1d1a0a9421cce6112110a963618147152201ec49a8e73054a249c21c8bc6854b0d0c407881b10221e543c48a2907420d4415286d69ce71b945ce86c111120e4446686ad0b8624e25e3c1591ce6329a21cc6e5173a0cec21c842502b2329c74586c10b622f1a746c14511113a2e4088a291d152f565ea8c0b11113a2e56189390d5a24d2744ca07104e2b0a743ce711d0d2a7630581ff15393a1e54881931d1213547434e899522064c047803f1d0f141c49a4e858c2a1b8a548ca91126938763838e1d1cda073c5a24e83810a0b4273fc6ed05ca1ba2548ca911cfb1ac44844e7b81361fea14ac401052939b6229844d06762baa548ce771cf624d45488327089e103473e4a919cda39dc7348527109e24cc54880a7168a39fc73e85ef0c2e184c41886dd11da24e4493882d06863a063c48a40952339dc7388e8105f60cdc19888cd17aa222449b8121125e04f4562805b127636a42de8a909d0339ec73b844f081e39f273fce7b1cd20cec73e86530d2213e44974e7d9cf639b4734852712822e746138827111224dc52e8c0b125e1b04466862b0b7a24ea73dce6d126a39a43838b9d12821b0c29386d9104e29743608937125e18ac49d85b51cf31ab449c4295852a0ea273bc1d5111139d614a83ac9ce7350c1d48297101539c649a80fd111139be08489349cdb24fc29f89349cd718ac49d4e698a7a14dc6534e67851a0b1a732c1590755398e2f483a880f7075c03d81929cc30e344444e5f8d5224d223dc47b008d39763048e5b8a5a1b7272cc6c3159a2cbc36c86090a52299a72bc20103ea1c6272ac6210c26269a729c38706ed39465918b7297c308445f04e4f8b6e15d41018723142a) (ReplayFast.packedGroup 6 0x2f9e0ea8896972f3a54548c3db148529be14782c507820b3400a84390036290c5968c68946717f41d483db1d2a25924dcc4d7031d1fce351869906c91d9e5f386ec8c5f2dac5378c188ad310e42b487670c5e39244f147678ad20a3c16283c1059e085c0938e73138915a609383c108720a3c1628219138200542b4828f07820ea457f82c508322bcc49681270872271c31782cf059a07cc10b82fb154a032446e85bf0ece206c3b447678b7e1d9c54c88110ed337dc49a47678ede1e2448c85bf1522006c596893516d6270a387c26b046607c22efc2cd058e17bc0f9867904e213bc5194569878210e414782c50432077c5cb85df17c60b3416385ef0c5e07cc43c89b713b2279c47385bf0d6a2d04189880f1036204440b8a5f141e1dbc54c873f04e209ac5d98df10cf219d434e8569016219141f48cc51955177e3b48669078210e414782c504320a7c17d8767057e31642e289b913b226b44c089db0d6a2d041d4880f102e0f6c52f873f0bbe006c2a086118e1e1b8a2efc5df0bda18ec37586750cee1b3425f84ab0fe618424dccb9718b2171409383c1002a10e414782c505f61d9c10b82bf042207cc3b48669139224644e38b41101e206c40888170752297c507878915321cfc1ed8aa505d210c419f80c9152226e262cc1270ece084446e4767824e0f0421c828f058a1d9c1674b978ed22d8e09389649523150426e8c5b03251da609383c1002a10e414782c511ea0b343b3c62f138d049e1e08439051e0b1410c81df02d21ac43548a9117c2316473883db0ece07c40f9812710861da449189d913c6170c5b189e71682204454c8dc9176515a63768313086215a433c4b638b86263443c82a5125a25bc49f83130d7237dc56b880f10361e2c3b7886704e2033c71d47698782005421c828f058a08645488be118b21ac409388431ce21d9c0f881f3059a17bc63383db0b222e5c490898913ae1da437286c30d6a1b046b2880f1036204452f876f15322f6c3758d13176636ec28b857709821f023b4c92118ce0f6c4f28b63125a25b43b4893c972f0f0400a8439051e0b1410c8a9117c231643588127108639c43b381f103e60b342f78c6707b632fc48e8b2b124a0a944968aff121a242421283130d7237dc40186791476206c27781bb0ede2e5c0654cbf878210e414782c504322a445f08c590d62049c4218e71059a17bc63383db197e1ad45a08c3d101e297c2b08bda997f2a445f082c518b200541e0828f087208643588e710ece07c40f9812710860b342f78c6707b6077c0b48b63197e24b467989691272343450e8df699e73a5442a895d12521ae456b854b101e20443c58a9910ce36ec067802f0e8132fe4ed8e9512e12d8e15283ff15522e744a081d71aca28b456b4b1f8f0228a43b686d5145b03942938192824f0a3c548876703e239c45f082c518b21ac41e080150872086417d88f5057e2a941748e4b035e029c19080c9197e319c0f881f307b6049c0c985270a7a28b4596801a945b2c7c5168b6313b6343450e8b40945b27943618a2d08552d8e2fe8c3d1d0e249258fc97112d225b4094c5fd1879049e0d7801701fa2d8c0938b2d003613742318469163d049e1cc84230252049c2428892997f005473882c5051e2a4447a82fb07b62f8462c86a9078210e410c89d912de170c73b892d13ce33cc5a049b9803626e465f4e778d520a3c00a8e71058a2a9472581af15222f8462c83c1087208644ec85c30d62248c3b381f1057e07cc634893f165a2b5c00d80e50a7a064a3b3ce7107b62a445f082c518b21aa435883c1002a10e41478219046607ac12a8257058e0b3c17d88f50bde392c0d780a706421d9c49189d9127e278c35c8d7514de218a3b3ce770ece25a44eb89390b8a1da635c8df704ca206a3b3c5c3040609ac3b387690e461e2c54c88170b0e1a8c34c83650a9624f273bc91d1212170c35c86c1101e20443c58a2906ca1a7c36a88870a4e03f45eb4e718782290a162c3c1058a290a5f0c24b17c131661e0801508720a3c10c86a911ce39c462c81511c9539c635888cb0d52239c1e08439051e086447082cd058e210c2f781f311ca16fc7388b2b11d139c649688cd1cdf37dc1a08b6498b323841e082fb11ea0c8446888e511aa16fc59588e9125a0ea446683db19e637da595cb2b16812bce00a8be306562bca548c3c11522290a5d9c2cd058e17bc0f9858695230b143548bb318b22a441e08439051e08643588e6f059a0b1c42185ef03e62ef4152870a9cdf2a4400a828f0d521ac447a8e730e21316616283c1002a2f8c19582e91cde392a548c2c50782005472581af152231645f14a918d620b141e086a91c9639cc0d7801508720a3c10c81df0b7639c40f982c705f60ba447a80a7015230dc1ed863d11c6234435b87ad8f5a10aa31ec3db1cee2124487891d1246243448f8da30d6e36a42ba89251476203c40d84150f161fac3b7890916e627cc4f8823b069a18f41b58199152139de1018e9a986f239461b89209ce31ac416283c10d522ecc7258e73035e005421c828f04320f6c73885ef059a0bec47a8e7711ca25b44ee8cf31b5139de1e0801508720a3c16282190bde0b3447a83db1cee238474dc9691d3e275273bc3c1002a10e414782c504321ac47258e730bde0b340d782e9014e03242dd83db0bfa)) (q (ReplayFast.packedGroup 6 0xafc4af825f1522043a179c9c10bfa271212fc3210c520b32087c3c1058a0a3c09c895f15e624b415f84b10ad2049c00a8439043216ec32f810f04be085c16382cf05f617bc4e289c90d862e9c4e1425f8da20f041798d9f04be17bc16682fb097a25a44b589711b4625b225ec9c50bfa12f448e42f3878207cc61b82c705f6186c31e8b3884bf16ec3688e971b3d043e1ff810e82730afc2588569024e0f0400a8439051e0b1410c825f11ea0a945f182cd058e312c2f7862903e6085c32f810f07b62aa40eb819301ca04e449e8b1f127104e646e8139123a275c4ea834106aa1c3c3bf41398272248448f89250c8237c435f86c3190a1f8209cc76d0efe1e2c60c89c2821f0a3c1e082c5002a23d4163821703d60afc16684cf1896049c00780171bfa0be44598db50196064c09c810e84bf0afc2b483c1002a10e414782c50432097c73882f3154a18bc1088af3059e05444dc462f84be33ca179c28f17c60b3431482f311c9186e17d83210c35097e1e0825f0c5e290a12fc25f057e15a409383c108720a3c1628219059a0b1c31481f3042e28cc490462f84be098c15f83c1002a10e414782c504320bec55286470c5e0b3c2f784d70c52064c4eb89dd127a03ec61b8b9a8c5f0bec1ed825f078210e414782c5043207cc10b8e730c5d191e00a8aa505f60f6c12f82bf024e0f040078439051e0b1410c80170c8e0b3c0f98217021e18bc0c481510641191e31489c484bf098c1e0828f058a191c10b82c703e20b9c12f46478782005421c828f058a086432385df167219941018e868ccb247449c83a907b634345108c188c8f0f0421c828f058a08642b48647059a17bc332831314762e5c49c89d504760d043aa8e428ccb2a4474946478782005421c828f058a08642b48647148512f613186690b763a3425e85fd13a9191e17d8a3b07b62a947498d0d0f4a1e04514835106b228b458842bf8ad20f0400a8439051e0b1410c801b14860ebc1ed815115e60afc16782cd0bda07cc10b82fb11ea0c84174863b0c8e25d42dd8665125a18bc3d48e928c5f277449e89d70c5e24823d4ca3b1a1a1e943d487810e7e0d4433a83410bfa24e251dc91d123e24242fe8b9a92eb0afc14783c1075e05443598a6e8c8f0a3c1e0801508720ebc0a882c5057e0b3419082cf042e2bcc5218569043223941798cc511950afe1e082c5051e005421c83af02a22bcc52183db0ad2086415f864712ea238446888f5054a316416388e911c607cc51d4975858a0a3c1e0801512ea085c16388f5057e2d8a4bac3c1058a0a3c00a843900360ebc0a88af30c2e0afc3238bbd04322ce44ba4bbd878210e414782c5043216ec2e08c5912d12ce61e081f3058e23d44b48203121925d632382bf0bde0f0421c8a4307b615a414782c5043225d44868cc512d63a444968b3892eb191c00a84390bde0f04162828f14860f6c2b481270432077c47a82a518b20ffc4ba8aa8963f24ec4a08a3b9be61b0c6ca87e092eb25d448e893913aa276c60c86c31aa925d60eb89751be2270a4bac7e114be25d448f8e8b124925d63f487890fc21c3c49d89e11d1e1b0c58f470f94be1e2c60c8e8b1281191e15f80150872006c30b85ef07820b1414783af02a22bcc52183db0432275c4b688e511ea31641ff82c70b76277449e81f3042e15d44908e1d0b0d0afe21c801b0c2e0afc09389c4857f0f04162828f075e05445798127057e2372179c8e111c60bcc0f982171be6232c3f487891a5a1a7c1a842f387b60a3c16381f105e60bec12f892d0c3518f62ef8e8d123a368c49245df93aa080c48f44bd884e3a4474a89d4857f0afc1898427002a10e400d86170bde0f04162828f075e05445798a430ad21b4409382190bbe12f43238aa51891177e30b85bb0bde0a3c1e083db042e07c4179825f125a0c4c007801712ea1b0440d8817141e1cfc2188679139215bc61e44bd8b760a3c1e081df177a07cc19f80a90c790afe00a84390036185c1e08a4307b615a414782c5043235746348e77057e2bfa1b5c5691aba19a462c8be1078210e414782c50432085c167833f057e39da1b1c36b0d360d8a15fc5fd062617040ef86b91bee28ec407881b1022205c0dd878b0ede2a6439f85df0cf20afc0f8870f0466081463187f306d60d342c2804d097a1ec273bc1270d6624d2634cc5917c20b1414783c11cee31a419f4e87824e246219fc2c703e20b9c19f4c69998a049c6344e7787821acc62c809f013a35962118a429abb049c1e08439051e0b1410c89c098c7319c35c8c631bed33163598c590ad20f0421c828f058a08646ae8d6503e6080c1678969127217bc1a08a91198935961e0828f08720b1410c81270ad231643598d5d1aca28ca725c785140e28544138b6e9467319c737893d146624e26b2c34f1ce535765f08cf3824e2372662c2c703e20bec119842b0f461e943c58a2915f60d92634c21712311ace1e08439051e095c0f88217058a15a4368812704321aca62dc2571aba04bc1ba4b1f8682170407281930a4e0b1c0f982cd0bde05a436a8b1f104e1e343f28bd51766115c017869919ea0d9c067874098b3316400a8127001e005c14783c1058a23d41638217087215a43688c5b0326043c58180e517c207cc10c8c69197f23742e189c098d3246456b893498b7312c2a14c59824e) (q (ReplayFast.packedGroup 6 0x3bbc56589690b86080c6b3896f06a22c745038463104e1b64293852f12ca365c4574d67959634a6354896495972b2c7778eb504c61ae434b869b1b2a34a449c8935127e170c1018351163a281c231882709d21b647768ea29a53098c34d8b3b132e359c751869b133626841018d2909d1359e07e8ea10d2e1a6c4cd89a104060d4458e8a0708c6209c6b385069b2b1b4456586b91dfa365449a4efd9d6a3bee59d8ef98d52265a565ceef1d6a272c56589be9b4715040084acb8406170c34b869b159627441a88b1d140e118c41384e90db23bb445e4acb8406170c5ce869b06a22c7450384630f4e3b0445e81c71b4610b418983db1596273a77bc0f900be3bd60e9813c9de71ab44b24eef9d6a1ae477786ad126a3bc659d89969ddf1ab44df4eb5912e3bbc44c8b9d1d6a227c5e988929d6b098c33486a91d693bbe35688969ddb149c6cb4b9d8d6a274c4518b9d1dd72cec4d14ee9871209441b94c0d89f23032773c11f15a1214612888509cef01fc73b4ee58ab2029a771c33b0d293b86128885105052eee5dd86d69dbf15543804edd83b207440534edb80d6050a573c12315cd3b6603581449daf04840534ba58b9e2e9276ac5550df13b4e08e81409da303e46774ecf80322032766c13f028a048403480a69d970f94181842a9d93074c0534ec781a21d02762c0110032006c3ee4b2d85222cb2761cb4f13e93af61c48ebc9d8314fc6cb474d8666074c3a64ebf8d1603243464ebd9c2e2fcc5724adb84922b6a58ec6990d362c7275dce1717e60dd41bb8259023e029a75bc06b1d6d37a60e08de89d7301ac0534eb783a605122aec55d0e01298653086d69d6b220c450889f1d0e226a6d1c1c71b453ace1c4825106f100d6031803502822a94020827a8ddf18ec2d18bc10ddd33862158ce104d13ac62f08d109d5f03bc4034ead8aaa1bf22d3c5af0f7a169a755c5cf0caa16a2754c6b7139914ee29d899e9b2b1aa449f453b8b7e266a0eec53b1b29069e0c68191034e02ec0ee4ea7878a0eaa752c0110032006c3fc4ea390de2d9a750c5c313352ace60a8ab3139d3a7e00c801b08bd2ace383865515653a6e00c801b1d3300443f64e978fc616225e9c48517a539c629e8e709c97392c1a84db1938626fc4e284851b612f4e2e68bd29d2b16c45e98c669d2711c42834e918c4a13d43454e8f80aa3a3602c851085d70bac5594e8b81ca31462318c509d0f1a5c34d8d2a9d071a9c4e34c518a4e141a60ecbf9183a23225e6c48518a113a634b8bcc843313a410c413989d204e2087c4e9021d0afe27482be998b13a466246b389d21aca54dc4e91535210e27488429cdb13a4736456989d215a2093c4e9024d0b1627482c496b713a45ad485189d22142627c4e9189d1b2e27486ca968713a45a14c9789d2325a6dac4e91b69345e2748d1696ab13a45aa4b4f89d22d3a664c4e9199132462748c90802313a4008401989d20062504c4e914112c3e2748b0e976313a45d848f589d223d200dc4e900352c0e2748b0297fb13a45fe4aa589d22a925f9c4e917e52bfe2748afe95d713a4575483189d220c2572c4e915c90c862748320954713a45514b2189d22c825a2c4e916892bde2748af695bb13a456e482589d22092554c4e91551029e27480a6943328641a84e778312064c29081669ce71bc42874e71820e398623a85069c8725342c54039807211f270ec0c301920a0a3c1c78306a10dbe242851106de16aa6f9c6991be537f62e085869be718042e08ca88a6b12dc29a8d949b471a6c65accb50865367e35389c09b2b271c462853d0a6e269a29dc53f0a6a14ec45c4d6587c610b26aec30d1aab0f742154d3383920c5c2194cf383aa28f265cc1231ca532161c2837498ff1e545078a29073e10ac0cb86d90a363362634c5bf1bed318e18686051a653166352857b041d286e0f08a1a9893180c72d4105820a2f8e0428190977f180c29886dc977b27ec2a54ba78c0a1b5a5cdc1d508911e663cc8358972f203c3604b6381f62efa59cc1ef04b52c9e08d8378963f07f41ac4b1b87ba3372579c05d0e5a1c72548c02f12ed29be0e4871e94cb08ec1b14a3b843a3a0a519c21b179528b61a48a6494430ffc22649b98d6e1c3a4d5c6e50e1925d6101826c92bf033c1b448b38616299a275c34107d231fa274c4e909d6142c4d547a98f12284a3aace610f091c3e2da8e988ccb20446d4465f8f6a1192323c82714ba36a231ec34914ca18be51386c08c371adc501443984062c6c649436b96be36a219fca9910222d0212fc5b90d6e2b2471642199c4a38bc0534139821e33141e08015051e0b1415f82190752106412f833f1242085c16382cf154a135c09c433f824e043c662891907820a3c093810f17c231641d488dd07b60dac4b24219821e33143598c5917c20afc1e08439051e0b1410c833f097a085c16382cf03e218a41738cb91ac9138e63388e4897b24742e188ca867f0cfc3348c69021d0cfe0878cc50d6631645f083c1002a10e414782c5043215a415f84bb067e2424424890f123a232c490890d124a18a412f884307d21b0c35e8df7059e054417d880f103620440f983ad14be283c3b78a29154a2f6c3758271031e344c59385270daa17dc271433f842e0b1c16784d70c520cfc0628139913e03ec0c9410f87820a3c09c8015058a) (ReplayFast.packedGroup 6 0x248c62a8bda9b17023c6d3870d091e233c46e88e707c6237c091850f0d5a15344708bdb18aa29f2247cda911f2362c091848e9b172044514881b141e203c52f8bc193a2309c6c58950891f36a44088a2910361e24507880f14be205c2de85910a22120424486ad17823b3c61385271b16141c4a98957091e12347274ecf92b2276473fc2031425369e6d38e3b8d5223726d3c08f1b521aa447cc81b0f12283c40787951cfd023e1c1808f11f2048c48d48f98706023c46585bd123223e44918da9101e1fac52f891b0a221204287854d17b60f6c1be82330b3615d4356891c91f30e0c047810f8d522462047c08f11ba23e407280fd114a1aa4473852f13ee204408748f9811e237447c88a5038e237c09186a90a1e1c34473854d0d8614bc6e58821105a209c4158a5f141e29743eb8e21198610cc36085730c76239417d85b11b4d23e604788dd0d52239c46f81230b223a3446488f9104e2974087ca7d021d23e6561810f8d5a2382047c5910b7a36a440d8811141e1e243b78a29011e0394097810f11f2342c772884f06a60d64458883d116e0d141a382010e2a360c39a48f98b2216f46d4881b0f121dbc0878a0f01ca0d640fe8ce1038e10b41ed841106a623e421988f3108a0d1c783410f82d203f44bc8cf9021e32ac47d408f9b522044514881b0f12283c04781231c7630ac760c84f11793a9623880469c7736a44088a2910361dbc3c485bd02d230ac4df89d112fa309c65585271ba33b3c47e4cab860a07f4522827106b20d141a3804b1c7530ae35489be858b17a4752408f9b522044514881b0f12283c04782c50e1a213c45e8da91036283c3c48811145230ac427c1c7085a10cc1888dcb136e263443c884f195608046e887ba985736a44088a291036283c4078a5f0b7a22ec46288b50a221b0c1b58c27090217bc293856d0ac22f0428384331c42230c24782fb18553ad640d8a0f101e297c5ed842d038e2312162c08f0b7a36a440d8a0f0ede0b143c48eb5137e22f44d4886912fa071c42782031d453ad62c8812707861d4c20883db082614442448eb9027a06ec2164ce18d5222ea093c6a911f5023e2de8da91036283c3b782c5102228a440787eb0b22023c67089bf133223f44e88cb9024e309c3fc852708e2365a670c5911e463a3467088fb06fa144411984810d5a166c2ba88fe9d1b0f047918f0319c33a3477a42c5860a07f477f82c504e1308e18281fd1dfe3384162c1bb1845023e40d8a0f078a09744df8eb5133232e4760853f027a11c4234819300d61fe4162808e84bb3c8c288825d00b23bd23a8c3110e3910461e18f028057071c1ed8413082210b405387a30f4a02a452f87510f0205d41a9835900561a7c59189771c1a154438e425d878a0972793c80f1036297c50786ed1e4b159c2164ef5882610440538eb91de93ad60dd81d31dfe359447e8951021e3ad2541ca831ac92f0632087eb14be165c2ce869d04662f0464f4f2389122e62790c7f50c993c7e108827b063a3c7619580a69e37093413d4f1988262a9a78bc2130442207a78ac21304421fe2789c0f101fe207a788c06301f23b2409d81cd014d2b2e016834307c61b3c407881b0f2a283c1cf8d65159610aa764c06903a604ea69cc1cd1d9132966528d388ac7158c2164f0f8c463c3619082d09e170de465283769e130ea41ba82ed1c89361e6d28d871dfd3c160e681889b4714e46d1425d9e0a097211cc5bd060a2de464381fd1dfe09ac0e081c904720ff2781cf0304b93c1e3dd8eee9e0b0f147814eb980a63ae2009c01302aa304c0534f0386fa07bc1d4425d86fa0ea4176825c9e030bdc2d34eff860a10ca77ec42d038e22ea777c31119553bb60de81c30e391eee72b87988ec71eec3b14ee587da353275ac82500263ad23ccc79906a1362e1f18d8b1ac939fe73f88dc800300040754ecf81fa32e40938b211d6b002c3fc4e87810a207a73fc9a512f221944a783430d9e0f8c6b28a13146a0e7c2158201159537a607e8cf88a83150404381929a5739fc3e086e895072a0c5094d1d81de03e43fc4cf981de03e440f4cb982362c1223bc477008d31f617d82c6982b0964208837c97a733e468e4125824a39cc071469b92360bae1758ea90d6e1ae449d889d0d36270c58ec38902462e64244806f150205040808ab90fd91a6e35b82eb13860bac35b88e317a627542e1834f0bbe227434b869b0d52277c1a88b1d140e118c41384e90db23bb44604bd385d61adc5cec6ad13852ace35489de85d71ae460a8b9d04a20bac559812307120de25ceccb905d70bac5ce889911be0e241288c9517a530565ce8c1511120bac4668c7d125d329e77286fc98fb121403785d1177231f424f84cb194e15542854cb995660bac657cb3b11ad2f4e55982eb173a259c46f8bd307b610544a8899904a20e2403785d1159e0a0c0f982fb195e284a5e9c2eb1b9a237a565c0d11bd12ace1758883113238c444942eb85d62e7435c8ab3182a24fc49a86ad12723a1c5e94ab39d6a2b2c5ce840b197226fc17589d10d2e1a6c5658b9d156634ac751c6ad13952f4e49e8bd3125d0bae35c82eb1b2a397c5ce8acb081632e26cac6a9112d359e008801b1d9d0bae5ce8acb0e0a1a6c60a8ab31132102c1c38c4705d60f3c47e8a450f0a28546f986a713952b2e75a86970d36))))) (q (q (q (ReplayFast.packedGroup 6 0x5fe0bf842114b513b612885cb1b1e2b3a210c0590712385c01a821984a20e2445e891b038e108436089990b6201bc567828303e60bec5418ad512a2039410c80c50289108640d8a0f172610b20bfc05914b60e2470b803504a2169c712837505ee029c210806903a60f14761814509da198c30885eb02fe0eba01ac2510712048c5cc8b9f1dd22ae401a846094b71a9c3548059071227044df812317320de4240823314b528661c4872901de2862565c06f0bb22d3c5a48aca975b01bc59ec46f0bae127257ac5d90ddd2b2e5748ab094b7270c2ba85b50d82296c2cd4a198712048c3948b99157203e423048b7823603bc0a0484f8d3e1a7450c47bb885a1e8c3d28a5f0f022c8c1a846ef89f2127a323c3131941158e1c181230e5214446f380f1011f03fc230405980b2023c4b5896716762582063ca0f0f12031a02cc0590ac6191c08188dc8c8f023c2b188e300b20394465864711ce237407e810101e622943e581c70a5e316c4fb83db1759191e71d856380b2023c2b1838301e203fc08189c3137e048c2888de708c1158e02c80e5011e2bd42b1884f0d8216c42e18acb01fa2cfc0e386470f761bbc48f484f909e22dc07e88f88ac7158c36085b10b862b2c07e8b3f16421eee0e387bb1d461bbe079810102461444230850f0a9a342462d86ef07b6294a3ddc9df0f76308a565cacb137d158e40d8811109e283c3c48a29167a03f408080f3118a340c3ef8c2718b60f6c2b18eb4967b213c45d88111452206c507886512f226944e38cf9165e309c09c8d0b1dca13142948b3c95eb32ac60a8cab00b2206c657891b01fa2bd445e4d0390e226144d8891f018e2302657c9bf19571aa40478acb9de2270a02cc05911be01640478caf11c50dbe40d87891595016602c836f182b26fc36085c31d450dbe02c808f02460974360836f17832b144cb4059982a2044514881b141e203c52f80591a0632ac5e04d03901e297c02c808f024632ac287854d1a92242c68189229a93203c52f81230a1e15346a48b3b10361e244a4885f132a25cc5654d4993be340c4aa4cab8d5232aa45bc81b0f1222a445688b1107a22dc565ca351596284a655c05911f323e448c405980b230561c18729150d2cf66c388fa950f1ac44df4059811e016459e8b210d8209742e18c15150e3a8c1b7c5b106de1ca2543c9c7150e308e4168dca982b170c77d8504967b2cf4427c8111452213c6e58922909f2044514881b0f12283c4274b3d90362bd4590c91f1236048c288848512252bd63548a878f12283c4d2886512f2031a3ddc789141e21c44c289b1018d0166047805904ba1b042e1850516761acc4cb436f86de1ace3568ea08a0b3a8c4df425d8d82170c092cb9d13a90166047805911822cf445e4059902228a440d8a0f024a212448789151236048c12e89231dca342c5978c270a4e14a426285111b0e016459088ea824b023c28288111452206c5078125135221a44be89d1137e2cbc6138ee51a16149c29484c51b0e3742092c81114522a6440d8123024a1eec60a8af5150e309c29386b30a0e14442318059090a1ab459088ff183a3a8453ccdc90b111ace47d86b307822f5c40f8a79010a07340c94a87982a21ec48286b307822a1a57ac76f141e308a543c81d010a3bdc0538a1d82a23c123ddc123102228a440d8a0f10e226144d889df1d1a2cbc6138ee51a16240429484c51b0d1416615825d878a2c34091825d0a22305402c80a703a604f405c8e730311031e06382538f760d1c6e140c79a163bb42168eef0865023e06389670a0a031c468808f0b22048c288848904a628740818964943b03944868da910361e2472742538246234442b859106f23c2c1bb8017001e094c20980a71d72050c0e98a87115e039448681110d5236a44b788110a5e27da282c0c7011e123e3948966818f031c50e808f091e039408180fd0a0a22f40e3864792a232b448d4505824635ac1bb448f818e28740478d490e1a1ca4358891b091e237a063ca1d195603f404785911a92031c46f86471b4d031e07e81230a220de470b83771e161224287825307b6104c2a680a71d72050c063850509423ad457a4d238aea16dc6914cab811e1ca450e8d4911be1ac46554da793a2372c45e4cab8e5236a440d8811141e1e245148cab1d82246a655cda910361dbc3c485bd0e5205a44cc89d112fa246c75b86c31e4e32ac1ed88fd188e20926a4c6a9143b3bd46a488dd129e369c2de83e301f61b0450e8efc9b3f29f46cf4da79b4e24626a4cd49011e26fc091837707b623744e385bd0d863c9c3604d498b22023c4df81230a22385c785837906ee122400b800f04a6104c0538eb90d56352277ac08f1d9f26fc394c123028204fc05f8aa2811f023c46889651b522044514872901fa22bc3548dcb12dd393e51a89428e53023c4688383121a36a440d878912ca1ca44a1834306a2080c6c5c6ad12d11ca604788d11b52204451489650e5225bc6e58591115e259c4b781231d1a1ab44788ac312d11ca60478d28825f130c3d8408f8706023c6c5812f1b4e246448580fd0d9e0f8c454891b19ba1e8c394850e9b4f03946d388cf11ba32b407e81c71149369e0728da91036204447c8a0f0f1228a407e8a35115a1aa44274d8b811e0e0c6c588cb1232242c1f1891b0246143c354854d1b52) (ReplayFast.packedGroup 6 0x16c452c893a89931b0c79384c90d822cbc61385830ada15843dd47b99272149c7348c27104e29743608a7d1cd627aa2b1c341107a22c459f8b67101e206c3c5878909d6350450880cf0ac51e6635482a68f231cd438e8dc50f310a9e01582a7126a25944e385ff8d860fa42b4c4c90db215842b68a5317b514765328139100d1326410882d14be283c7928bda88cf29644b542a980c60502153c6d114e601544cb806f12ca29bc1f489a512f2219448c843111760a9c1e282a888630fa40b481c719ba1f9c3d187a50f4e08cc3c5878114ba350455b8a111bee045406781f3005a078407285b1027a1c5413f8747018a045c0ca81da854f246402a899700de259453783e9134a25e443288bb054e0aa64a7851d06de1dfc3d18df7142635946aa85b103e6159c17d8de114ad0a9e48c8997137e259453783e9134a25e4432805514ca10c408a88670f1a1e443c5878f0f021e8c41a856911f62cf455b8d4f085a10ac103820905520a9c2b3856d0ae20bf4376871f0bfe1ee423384c88ad301bc3688569103e33e410e8085008e2dec236885b02b214e4540443194ca2464037896507d22b144e1843111f627a46cf4bab842a207a4f4c3e91036307c50785d913d22712218c6d108621e9c3538a5d14fa2702218c569103e33e40058063043a021477b813d0376073421880a705f6399a3a5c5b517551476367834107d21e2c3ca8a5f1a820e7c1fa86ed01ae14743a54c1f87d2203c40d878b141e1e24275842b156e08cc17d8c1e99430c7473348f991f236a25f4c96f01fa2fa429788ae97d303945f447678f16297c3b3886691f3289c60c40558056015447c88d11252328440d8789195e333e358890c995f1ab408989689943234436085c31b1509964c686c319a106be1d481af075d015647c826500aa1ac448d405584ca23e402a8a918d62232a02acca111f2099401580551cf92a0e358892293e7071c29789f280ab1ac402a83e91246247c35684bd0d82203c52f8bdb0a9a2a0c489426580562a4465088df126e09944e84a91805623e46508a91119a239c1f486c30d5a23846578a7d0d82238c2d888d7198b12146474caf8d860fa47934a9195221ab41328cae982b170c360426587d23054132882d0ac2309a657c9d91957170c1018e6e952321344958931127e1b0c35689390b86080c6e486c11406206c40885f70f122a645148d8d06a20d64548858899431aa447c4c9988e6163a639c78d10ce04542874c5b87ae32620d7c1af02c5308e07f8cce94af1b3c5168a570dd930561f48265106e2f6a5f1c61510b52f060aa8e3d003123e647c8964973f08ec63948f991f22372582cd3b06c92b8e10b8ae291f323e453783e902d22c144e38efd1456372a582ca6f160a26fa47cc8bb137e23e446e4b3d83920c2c2184b2395262b56022849c91f323e453783e915aa2c144e386af197e1b044078a5f16462f6a582cad50d4e32fc360880f07d22c14591c54d132e2a0e52f878b15052c16360880f14be1e2c5918367022a2f0256ac05513852a0e2428b07022a2a0a47cc8f9137d2b2e171836491f323745658a6f11f201541f48919138e270c4cb86c3090a17246474acb91ba29bc35388f9997e23e4360405580aa36a2541c36306ce08cc34f86eb0c7616ba540c0f917c523e61f4880f0f16251c40d8789141e01544bc891911f227044e18d4110c6321c532876d046a23ec0678741198a007c40f405380ca014a537c02b126929960778738945f07cc5b54a19838229ba4f9ca2f184d251e026804f06c511f634e8946807f00fc23e48b781f23aba39cc11d160918462d585a503d634822a8c78b14be394202ac5bd07d20152047c3e907c6249a02ac81b0ede203c52f87eb0f1608ec5b98a6513e61fcc2cd834d16460134272864908b2154408b87470e9234d439c8311004900ae015808f00aa268c4e985cb80de0e240918b990e522ae43084563805a07843a04055811e00ac02a838302061ca44e94421979e256a11ccd9b0e690156015892500aa00ac77589d284330d140bfc3470e8101560158971011e274c1b088e910fa26ec4f08da910361e243b78a0f0472241c4c881230a1e1bc402a88c7038e10cc216825306220bfc1ed871d07c2256c1d8837d051a391202ac12306c223a443e89bb13c236a440d87890ede283c11c890701fa3a343568054811f00ac4e4405984120d6202ac9db1cfe256a029c47304523b42015c02b00b20e24047805300d21ac402a856304a22b947128f01014d015602c808f00de0152047c02b0d6201641c4802b006a26fc1c481230e522e6455c808e80ab12245cc89be806b03c408d81408057016401588570b9601644b38123173212242108964805701641c4802b1c2e00d410c89bf071203f450c811f1332246c03785d11d6e2b3c0a280a703e606ec7178a8312a100ae0bf80590056122c02a89bf133227346d3806f167a209c4e58a5d14f901560bf802b091601641c489bf133227444e680fd00de2cf436188b70282375c4e58055159616d44e78a5b8bfa280a50cc0fd071204fc7648aa2805701641c481230e522e6450c8e1715720394244806f028606ec30889c3123221944bc89a51176271c2978cad129e00ac5c7461195020404230417f82fe34a22e5c03512cd10860378389157205045408101100d)) (q (ReplayFast.packedGroup 6 0x186630c89af0c2a275a757c95510e620944804ea3882a0dd262dc5b90b3117ae3818c5a85e317ac17886609d1317040ff826a9bff33d448a8dfe935326a47444e3f8b6e348c0ff8e3f0fd13a4e11382c894db148c5364e8d8c5239a2744c97d10d2299a739c60d0db937fe4878a6690b3158c18d88591bfd334e66986c3136d39b612381f0967b0e0459e4e6b82be22e2714ce2901162f02734c00b010a08947864e6782721fb272ac71912ee07e41a8462188d61882728c583165d1eb635a85bf061a1eb2569c38f0bb22b4a727c91f090a246a724c5d90d25119e35a86e5084e119a569c06f15a529e61018a789b9b16d42e1899d1b9a235a722c383172905c60a381709c731a8c2c54e17920204e45e087ec9c1323b409c8bc1101537be17589189bd722c41e088f29bc303945084dd19ba222a41e088ea9ba30ef41dd88a69b8b17a41d746218c42163a6e1cb2f184e131428b8eb09b5b14a42fdc60d0bf61f1a6d3c2091b3d314e6298188906720cc5ed4d19820e064a01fc03f0a0d27ce1f489f298e70bac3bf878114be34646394d9f8c1636b26cdc1011d250c461888c389b1f011422f498b8226262c60c4d8b81ee041c40641a7834e361e29e8d6b8a6e2f026a4c4c5029935062da899a9a7f0144027859a979b0d243c5879514be28b459286eb05c617945e6864b0ffb1d943fe4d3b93a2048c4504cdb928a1b3c66d458988ae11744c085bf0b1134d61c08ba09a43350c3f64bcd86921b3c5e68a2c8c8b297c3c58645046e2c12684c14702e51d8e3b1848298e71af463946ed85fa1bb2212c5fd0849295e35e8a56973f1afc5cf4bb98ba22ee23b3c2eb0ecd214e70b885288630bac2184d03870a3b8231ec6bd0c791f9e17587e694af0fc452b49fd88ba27f2009c3c1002527e61c189f893d3002c4f44cf980163c425cfc5b7173d005600a8f1e99df1c1c73649eb870627aa65cc0f7197100d61c1803495c70eec5714bc187822f02573c38715cd04161e9810499db076469f486785d6219a431c2eb10c533ae175854a94670f1c5194b63871a2d8a30fc6271c91135630f8e54807f135401f4b3985da2ce2662c5c5110532be034827a988f0c5c61cc1c308652d2e407881b0f16283c3c48d41085a28445a58ab6983f0c740534a31871e28c2153ca0f0f1210ac216831706060a9a5f4cced19d52f361ce8b8583ce090a5b3c45708ba16120c5c08503152d2e0cc8568967b17645a78b3d049a09f259ec5d9169e37ac0534af58242050a540c069028929be1868d5694a717bc63b4a318436015250dc6410b6638223e5c7cb0436084c11087c88f97232411282170f9527e64f58c4706be03ec07f837706ea0eac1d4811f03de12cc0b149eb82360dda0d3c155034e038a4f4c2291e1d22ce09c80f490ff312c26c8c3905e228c2429ce25169e09ea3a8c45d08ae162c4c046f185c21662376cda511651b3610181fd19f90cce41283331665158e4fc831a88cf00ac44b42af8d9a153c376405581f637ba015c05508ce00ac35889248057119c02a8971005625042b189e71376264443e83410de20abc297852d0a52231c4e9856d0d5a268c4ed875107ca0f744ad83c1120e290450387a7104e1ee2157c6f1068226ec4c8887d13a6268c35689db19561eec4f488e9120e01bc15783dd12b60f0446388530d8229f42d889e117c22ee4562811d08e21f42429c3410f7632ac40d88110f1228a44fb8ab70dba2b3429588528de31ab44ed86f10a4e14bc46380fd13a615b428389a308d211c43a883db07ba256c1d583a914ca05643e8829713791d4621687a30f4e1e2c52e886714fa2e12378c6ad13b632ac47483410f76274c48389a300de27a437882af90ce0abc08a87a7158a297453e89e08de301bc43f83db07ba256c1d583a914861bc41468c090a1e1f440908101043a11c4053807d008d0abe3a8842d10ce0abc46349e98f1a1e2c3c08a29101e2adc36e85830d8121ee06687d08f7729043058e388f73353c6d288b31b1115a60168867019e15a23ccc5c31bed1d4666e87a30f4e274c3c58a5d1346219c08a8ac50d5a278453e89da8e731aa44e445ff80de11b40234569885610b443180b305ae286a2b1c6a908cd132650787890866094c3a8446780aa2722218c3e90f16297c5a584ea854f06f43c8408f8422092c13f4055854e1ac4015808f12520a9c02a890d0f322fa44b786c30682259c21883f11286258435689690ac613244578dcb1042209c52f8a5d0d8216c42da84668ac725bc478851d9d122902264c06f0a3a08742388cee8863259c4b786c312c21ab43b38969101e1b042d885b5198a25aa047c2a70d621e64153802b011e246c49b83e913a21324751408f80561e6404789230bfe2422047c2a700561e6402a808f07d21ce4037856313e6263443c84308ac70fa42b186c30ad1158e03785630f7221ec35689d918d229f44f189df090a2b145ae8af51dad1ee61f4880f10361e2c5078d41085a0abe08a81bb055d1ce61f489a109921c3e356899a857f011c23889a0811f24fc497808f115614bc0e38dcb13e620b4413882b07da0fac507878914ba1f5c2198e79038e24c4495884d0f2229f405b893b179a15ca047c92f0d8603f435689390f72365c23884690992023c39c880b057e23b456182090c162084501870f14be) (q (ReplayFast.packedGroup 6 0x3d6e229844d08122a6a6c0c37f023603c40378aa11dba04ea652c60b14052e463058d80961b1b945c8455d8d62270a1e2c383002e046c652837684d7238c4ee85c50626247c17586c11036283c3c4876f1cd223047ad8a1304d625541198415078a2c341be892d1cca048c178855c9eb7238c35385de9bf70e241248d49995e3af2341c38902363b2475e468194ca399a28ac3db13ba155476f86fd0d021a0c38189df138627741ed8edf0cb2155428a829f1362261443988711d62142c0918121091224ec0538eb907ce0f94054874d09422304237852f038e275475485631bf61f6233ec6170c523a6c2aa8edf0cfa1bf23cdc9b1130a21c4133c79b02db1b241ee83490d72203c40d88110f161e54507826714520d9c1cf8197085a280c36c80d70a3605b46a4479b8d920f7435c86c104ce20b436c8f590f161e8c3cd4f598d921ae43608267105a1b5c36c84c507ba0d241b38dd30f461e541cf819b01ae146c515814c9ba70f7436486d90f3715b4216426787ba0d2435c8a0f0f261e6c6aa842d06ca0e740cb82d70166099c6e98b84949f0e7c52786d69a2b08d468a82889eaf056470b4d19810a34627aac5fd109d2e465c8802b11393d4e1e0817d031d15be36088170e7e204451486050dba15bc33c4f5188de267212ec25d11c53d3e2e18f4d8d5a275274cc139078210546218d431cca3a626d6c6d91b5a1b5a79cca29153207fc77a4ea99e7227542e1882d104e283c52e86c11bee0bac754893b123e071c21683db1c8a227279cc9c313aa14ac56685c313622614438852f09d21b74360860910361f0c3c482530d62247a779c5c303fe3bfc3d28a9914523bd2774c5190d49016e02d896493ff27fc36e4d6b8a7a11a46cb405b999e016c63ecef312d1215e2e282eb03fa18141a8869f1405016e446820312de0bac2e186c110361e2479c8811145236bc4788f4d0ede215c02d8d390056105c72048b78bde36ea02dc139116e170c175834f04c63d3c4b2802b0a7a14dc6b5883f100e24b40428393028a016c01b8c7d1dd13d3e09c8193031a02140aa88069e9b213c30583c111e13d2e03785d105013d2636e860b0db21b1429582eb0b0608340fd86c1108e204407389f69e8f0bac2858555005532662eb8c989753148c5d44f45823a14427a1c40b1c893cd62978f349e83102c08d8e528db71b6c6914f0d88a6112c0ec8aa896a330645a88abc9a7b076422946db8c161b6a592c343151f0bac69e411786d20d940cf811683c72a3c44e40099e1a00b4592839f0dd617940f180d10011322e786802d07e22c4c5168b250dd6033c0f08c8a8cbf00c432f4f3f9d962efc61c83e71e4d30e66b7852b177e299c66c8c389e7b26bc1a84e9f88e211a474f4e4b8466218a5ddc22b03d6169a427ce4b109e1a8c5dd4d018d9e340279dc1f304122a241424f399426250a158c3ab05620ec279bc29f151228ea18aca3714810c0618a830114cd3cd630286dc9e671b142fb86d49e630ea417886fa9e5f13e43494e5187c619b2721c1391109370e1ac835101ca1a8c721466d8d861ad4407881b1022297c5078a2917b61bac2158b2f0cda370a5a5c77f104239441a84a8f8d6a225c63088871e5e2a3c44483e916961b042d886a911421b0c6474b4b87d21ad444a888f10722d2a547c8931e6217441288a8f11313cc663088870d6a225c44186ad1136170c36086a9034e2282797c893090a2262796c53b14053cae2008e409e53369436e852d0f853c9e295842b085a06f466c4f2586862902791caa91cc53c4614888f5059905f61e08db5051a05f2734c1c708652f562df8bd495db16d45764e398c162b0c41688270f121f9471c8350834b0f4c7348085020a06940c941a7902228a440d8789101e109c44a888f107236bc78f888511163c4434f8b111c4e14bc44b89771102007c09c81a710193c4641c888f102228a4407881b0f123c7c4458daf110a2b342bf889506a20d4c0f98203041a30ec0fd8f110d8e1b0c4518f231416211c72d4f2381ca2044514881b141e22544478839019a039c44b8881078204e4406800b010a391c0088291125a0b3c16388890bde0bec72d8d889e23389c36b8f110e313c7e17583430d92284c51a8bcf0dae08340fd87411e23160423a4f0f8b7e1b02786c3f3073a0b7c3754f0b8f023c1e4088c149e0b19b45b54f0185d61b026f9c5c10fca29746f986c09d130c247444efb805622320d3c0f7034d0aee1d882bb075500561248014968f173c5a34ef58c162dba682c3dd1a0911f623e8a029b431b6436e86c91b413bc608d813e98ff1b24360880f103631fc40842a38d921b04501880f10361e54507839d032e10ac16a82a30ac53bbe0d088668ddf174c3774eeb9dba00aa774c20304e139ee2728e7b0c9911d606a880880c30f9417e842a80170f0410e80851942002c23a853d00c2064c05080a6834f0f040d34e478a6e391a772c21d1bb702146ed4ee18ca6216a752c5530ae5376e0338ea49867176410f846f1865307e6ed8c1f04f928ae1ee8bcf14563372755c2511d553b5e55e8a3714693b4610a827c9d831f0c3638d8c9d6b082455b4dbf841a36fa703ce07075128363c58a0c8323064405d818c949329240534eb18aaa143a030c061043a011a6fac0a715fe37d25c5c4f9171526be1a08343124d) (ReplayFast.packedGroup 6 0x21de290867d0aba247c175889d005605c436888770e2225ec2eb899c92f72c7443982850b1e0cac2688f5115fe31342a148778aba247c175817113ba2c7429389d50fdb17f4560467d82e227742ae867d123d14860b889dd0aba247c368889d0fda148433ec1f3043e27542fe89ed109d148619483b507222c7443982d10cfa0b2426c8549051a148476e8231147a12e46578aa88fdb0ca41da889d0722157448f86d1163a149c2f784d70dba1fb433e85490a4208c449d834112f519f619483b503aa33cc160867d18a51fb658e84d702e20ae410f821d042218c443b87ed178224ca5beca9916f9302e25b81ae973b0ffc1d4467d827221cc33e45df93ba17f42bf855d123e238c2dd85df109d2c760b889dd0aba247c1758b9d13aa27bc58e88c1113a270c3548d9713be118c2fe8f0f179b204454c85850d3a280a5a5c06f02892c764e18b9d13aa2acc0b889dd0aba247c1758b0d8bfa14bc560c6dd104e297478741e585d60d0c55e86c9142614b42948d6f101212ac0f2857c84730f841ef8239157929261898e688a2b05c44ee855d123e0bac2e286c1102228a440d8789141e14524f0c06f07220a1239ecdbf0f850cce229844d065e2aa2160c0ef01f2399a117c6ad1e1e27520b8c171133905f609c83cd10e6361c29e85370fda3a6c0428f1082e3157448f8125045e238c101817112d60b0438489df0b860bac360881b0f12284c4aa89b1130a21c44088a291aee23046d78901079a2a6438389e10d8621cc199835501ca1cf42f786170c521b5474d852702b205f40c6473d8aba247c092822f11c605c44b582c10b860bac360881b0f12080c4d8870913be26144388811145235dc4608daf1202284c4aa81390afe21cc5248ac10e790cce09c855d123e238c101857f10e61a8c1a08587127617bc1998825158308b401b8c2094930f345548f2b14910b062ae891f058225541a18125045e238c10182eb0b86371a160c99d113a05c44b58ac110e62c344808b1d05812cde55480a702a23a9a58ec55d123e049411788e30406182c58e4b0d83aa1d345548d30958305c44b588c115820ee41da89df161a240258ec5c3109d2c36092860b0a5e157448f8125045e238c10182eb19063c1a560cb0d158205c44b58873168a100c1938f5d08992c360b8896b10e62b04786889c958308bc47181250b86157448f817112d60bac44e86c1070e206c49d8789022528de1c88f0c939b2bac653422f845e0b0612e89de845f22744e688c1045e24ec2ae891f05820d040b8896b066e04941c881d5181625ec22883cd1ebe2b0448049cd845e24ec2ae891f05820d040b8896b066e0494439852f113a1eec1c8890112f62f3c4aa83b51e1925ee2ae891f05d620b4413878914ba0d4436081f30b620ec414242c18aba247c117893b0682098c092817112d619a417587090e0e277c4f086c30a3a270c480841112f625544e683b5058223024e6c22f1276157448f817112d61c1c4f0870913be0d0409286690a5e267444e878300de17641c88f3a92f70fc45e6441185d6203c5a586c0858325ac19b8873058210440be86290c2e056474d42c182720b043f6815501ee1e6e6c3818c858319a479b8d190c52185c29b8e9a845f22740b8896b070a157448f82eb10e608bc2058bfd080e3bac034899d17ba0dc40a1422f933a21cc0b8896b070a0cdc092857f0aba01bc2ec828515d22a7c76e8449045e25fc6ee80a6845f0b0401e822e8e4b018c705468184923b4233ec07f010a2aa469044119b6a05f4146817905990ec6037899c87430d0c1d0425d8d52270a0b8c3b104ba206c3c48811145227340b8893b1386227458e88e30a2a2404091855d123e26c44c288710cfa230473481c719ba0bfc1ed84c907c2255420889df173a3aa233ec3b104ba206c3c48811145227340b8893b1386227458e88e30a2a24044ce880f0aba247c4c288710d521d344ef8eaf1e3e049228ac9c30aba247c77f8a450ada2c44559425d82e224ec2ae891f05d609721d8c1711276157448f82eb0f4e297412ec6c11386273444e8b1d1e9e238a0b8c55d123e0bac4c28871068209740b887a30f4a1e9c3c5878114ba284455b8df7005a07cc4e185b10d5a22744ce89d50bbe3ad40fd88e312020cb4037827f04660d941b483e7019e2cda12ec427161905c64f089c30d52270c2ae891f1a9e0d044ef825d118239a42978cdd02e21eec7a6417190e226c42ae891f13be1e6c46081c7139a0f941ed889d0a5e25541a083610cd2240433e851502e22e743408ea903e6238c2b18351043a084405587870fda1c94684897a82e3157448f80e5020203cc1a987ed0f0e0a3c392817107611a06480899d13be230444e82fb0cd226c44388b9d1d52238c2b185d900de02a413f84b90596212c250850709ea152212ec89d0f3625544e1855d123e0d044d8898510e2097435689d51d6a28dc03083410c161eec640852d0f7109762ae891f05d6240470b8f6503e60d443c0881104ba087434089cc9c2f24041e08873010a01fc0458e1715fe39927b2c3c101fa21cc7238a1d06420b4431486171d353cfe4088a291036283c79f4c818d8e14a436a46458c0a32021fbc3f70c893d8e01b80ca94d71b3c5354f618d721b241f88ca50b862f344108ac29ebf1b243618955080a27827aecedd1139)))) (q (q (ReplayFast.packedGroup 6 0x227c08a8ef680f701ec648425d8d52097214dc6a90535110610489b8853717a412ec89f10ee135c12e417792da255c2028441138a05dc38282a505360eaa435c86b1eb505c6435817086e721ac1b9452190d61482199c86b06652cde4358b36946f21ac51b49cd90d62732657c86b1b01329e4358f52992f21ac7754c9190d63c8a647c86b1d3d320e4358d3898e321ac6c74c6d90d63c32629c86b1be9307e4358c1e967b21ac59e485190d62142627c86b1db930be4358ecc96eb21ac5ba4b4390d62d0a54dc86b15352ff64358cee96b721ac5ad4bf390d6313a365c86b0d9528864358a2093eb21ac4fa4bbb90d636d25d8c86b1a2d277643589dc969f21ac5a74b4590d63322581c86b19212186435886095ff21ac5d8445f90d6117a259c86b09652ac64358ab0896b21ac25a48f590d623d2256c86b09592bde4358b0295d721ac5fe4aa590d62a92572c86b17e52b764358afe955321ac575483190d620c254ac86b15c90c864358320932721ac5a2482590d62bda27ec86b09f918d64358adc8bcf21ac41243b190d62aa2053c86b014d0a6e2f484050536350c7328151136a135c2f3801d02720ec22f3c86b020e01ec053828d07610a6e2f484050bce18d4006829a8c6b21ac00e88610032135c26989928bcf0a3c1d8429b853611e6080889e8537003c53685e9080a1ab47038631056a11e426b850682ef25b420286fd10d625b4202829b138a2a542f38523036226d426b84d31326141c536810902ee03f4226844f15360e52220c9c512da255c1dc83b507631ab431943a5903620443c48a29156e2844448820701ce395214dc96d07620a6c25b83a51ae10a6e1dc83b50c6a12bc1d28983053638cc1c3889e874b0edc1d28bbb14da354437e844115e12eee7a0889e876325b444f886b070e3a8c731892d05360bb41d84081925222ac040893c8b230c2433a43c58b220f12178c59105e104965dd8124985316447984c219e9604925a3cb47024930366ec812497eb3aac0924b5796ae04925f5ce2b02492f9669a812497432e84092408f811e04925f0c5911e1113b627681249783164478146118c2204925dccde7024921464288124976f3aec0924b2d965a04925d3cc0d02492e965d2812496eb3b0c0924b5d985204925aacbb902492d0e681812496773acc0924b1d9d2a04922d3c5a7024916ee2c885ba960f38c40924acf9baa0492562cb0702492b065f0812494b329640924ab3967604922d6c5ad024929a6647812494432d0c0924a1798e204924fdcdb3024927d664b81248c5718ac09249ef9b6e04924f6cacf0249277e6d5812493bb2d5409249d5985e04924e1ccbb024926c65ae8124933b31b409249858b222fd24bdcbeb024925ae5ba812492ab2b14092425584aa049212cc2590249093e12781248b47168c092424b8496049212bc2570249121624281248caf195c092465d8cba049232dc65b02491946328812484a30944092459f8b3e04922e7c5cf024917462e881248bbb16442ee45c98b9204922e6c5cd024912e62c884b88cc3164433042618b2209822d7c5af024916a62d481248b5716ac09245a58b4a049249dc59113dd195632a81248917164424546678b22199a2edc5910bb512262c88488926727d409245c78b8e0492309c6130bd9247e1d98a948eab0d0452082090ea924065208a171c59238e0cc842c91833204534489d937200c42c2487386822a3a435ce8f10d521c63648a0290af037c5d447fd8b72186a33ecceb13f6215a2efc387144115763fe864e8a2b082471c42c1959a14ac5088ab701d2039c7a481fb0a62282a135c6fb0dfa09ac5f283a884d7005c53683aa84bb0404730422f903620443c48a99045d05f63648ba682e301bc0918bf115423b72092c12511c6227458e852702e227742ae891f05d61714360881b1022283c514817d12d600ac189825d12aa2af46aa89df04d624ea12ec55d123e05c44ee82eb024a238c2e286c11036283c0be896b1492230468683db0a2a240444e82c113aa25ec029899c82fb157448f817113ba0bac09288e30b8a1b044088a2910361e2458e852713622614438825d13be215c36e8abd1ade1b644e189010bde180c4aa86c702fa1f0c12988c08a8f1b3c6454373870e112417d8bb1023e04ec5db83728a430f3c58187531db90b062ae891f02e22774175812511c6171436088111532206c3c4889d10e6177c1018113045e277c1a8893b12020d0c4aa83c30ea60b041d8cedd16050b062ae891f024a238c0b889dd05d61714360881b0f12044c49d85df13be22744b5826b0055049609289c280131b3c0044125824a2aca117ca410412180462e4125938604944aa8b1d0a4e2af44138a5d045d049658e852702e2277416089010c0a1b744138a5d02e227742ae891f05d63c3c092422f82e227742ae891f05d608ba160c6d1113a2c740b8855d123e0bac290802b0cfa0ec426b82c11266151c43bc6ad0c610b0658e84d7053e05c443983c102720b0470b8e99194228741308d39014e0624195806917de2f647ab827f09f6124c15e43b18a4219f42ae891f05d62274015896b053e21cc1d8887713da0f041608e171942287478e82d093db22741c4893b0aba247c3688b1d02e2277417589b1130a21c446085471e7e08ba1d8c3b1113925ee1e081391a41) (ReplayFast.packedGroup 6 0x31fa2fdc0950bf5282e04a8a0a90b3025442c42a7812a0a9a4fec0951ae51e4604a87908ddb02543764563812a158a366c0950d991ee604a87b88993025426440c7812a031a4ddc09513f926de04a8a18839702540e5436f812a0dba4d9c0951dd926b604a8aba9353025471b49a5812a39624cac0951c4d24c604a8d76922b025467248d9812a336244ac0951abd224604a8d8c908f02546c4477b812a1dea409c09517a5053604a814c8f3b02543ce47c7812a299a3e1c09519f912ae04a84aa8f5f02543d747a1812a1f1a38fc0950e3d1cd604a87348137025404d4733812a1cca397c0950f851c7604a871c8d9702544234665812a3672272c09511210ff604a83fc89c31e04332446b88d6265a26fcaf30e5d129e36584a5889a114c2048afe89470c841684099866a38d451f8284812b02544d24097846633a204ac4a7094a128c04c8097012a137c35b86b9135224c470a899489bf1ab44d68e07136e138426f89b289c3204c25384a50946026404b8095132a26a444a847109ca23642ec86b1122a13845cb8cef04961e82272c4a7012a026404b84a3094a26a44ca86ad135a170c62a84e10b9a285c27286551375204e66989b310262652669c6ad135a381c4db84df8bfa16fc26f8c549027225425384a50946026404b80951352204c2708c558d622452409c5cd172e285c242895505ea12740908eb889cb381c6698c551681137e27284df10263c0270bc4850a15385655988949c17127c24e84cb0021151e35e85468cbf17f432f4a4f8d92293a652c6c319490fde35e83f682630e4409848e38722238a135c40504d52bce1c38af29beb17646fa4d7d835235f26d9c3911b65032e0ec80ca9a031af46804a6b8d7a29aa0b8c38702e121ae1c2886a992f027c64b4c2d8baa30b2015c70900552d663288b589c0f1aa44d2402b8e0600aa6f6c3b90e120cdc51b4813902619ca5cbc4850b551cee089873b173d138627085751bda26b2270c2eb1bda26b42da84e10fd62e5a700c1510ab204840dc4df5866e20526f6c6ad1349138627084e50b2d2cb670089c48c3b18745964de782b239320d3c2030b6e213a015c2eb00562234175802b034e22844518dd98d52119a0d3c2eb0056376445181e308ce1ab444d81a714f937661758efa8e7b1cf467e4dd58d5a226a6e4c8111452206c3c48dc882ef0ed40bb4dc9840635da622c5fd0b82080c427464787c6191c3368c449b8f0e34611463d8b7a08ec31e4bfd86620e343838bfc974f0cac18e80a68263313c12681311541238e471893294a72e2c5298ba6993702ec14e4c8b99362732512c329078e28920b7c16f073d1e6e0aa879a8c6b0d0c36482eb157a3b5c3c188210f161e5452f8c8a8323064431a818c985310546144b3387822ccc56e8d4285270d0417586c11cde2a3c407881b0f16283c149836685832adc0fd802d05821d026e2c11b15e1370e17a82609b6f17646f648318d861adc2da8ca484d71c1c64d883104d536d63618a028cbf16fc3608a0310221a7454c8a290b0a161c5df865f1121042e007801717961ac40854db383b22a025fecbfd089636ae0ec8aa89b4f0ecc6364d978ba229626c7cc830275361e03482849b0307644ee4ced870633b457583769ae316d42ba8da69a73174469c4d519b9234ba69cc06f16852fd61c48bf516ea01bc2434bbb8c1608242da884e90632eec4184d35852e12d25eec2e104d12e86128838517ba2bac5d04d3185ca1932690c4d1099a128268cc60b0ea920561c888149a2f0bac53d4d098caa1bea653c1570c6d23d647a8aff056605446534d0387b63912579caf303a307444c94cf3871a225a677c4851e891be632a86f8999335746f987a68b53173c2d44cbb8ca217b2648cc711c3530862e584891731016617585b515b2016260cc57505d61b04407881b0fd6283c3c48ae50f220f7c6e7842a9817206c40887891532370a572c3e1037a10b220fc6550b9e0ba637d86f90d1a3afc0db8add05d22b9420f4b9d87620eaa4eac5b10b6a2752579c72f0896101c62748e3974201a4575487795d61142397c3870e571134229833b15d501de02e80770e5e1caa319c39108760dec54d46318c820bac680856998aa29ea26dc3891741133e1c48251184111e61d4828d014d10de67c82b9823e029a15ac3890d06385475e8c83013a39da149c8e30ad1097612780a6815f08ec1a082eb06d230640cf8b6b12ea0b640578af282ef0ccc63681d115fd037e1498e6c81970cd45f7407b82ee25b44ab807b04ba1aa415c80cb0d5a18cc31884af035d032e12e801d13ca278c36185ef0d621ab449086330c620bac26b84db099e134c06f83af07560ad41d884370196280c29d806d09c50ae64b6807b13ca278c361825d0bde1ac435689210c6618c417584af09ae134c0d7801d01be0ebc1d582b90762280c2d8853b1c6a138a06fc0df0a0d06be00b828f027206ba14dcae7139d097635489e313ca227c35886c31cc60f6c6e28c910bd22e7449e86bd096e17bc490834104ba00740d7813901fa240c5978821105a1e2c3c48867148a045467688e484bb17bc06f80e119da239450186ad18cd01ee4b6829b04ba12dc0068479035e14fc083807a88f317bc5ce893d13c611e44f286c3001a302c03d85270daa20843c586b11242398c64883db10ce)) (q (ReplayFast.packedGroup 6 0x12c42258407197a2baa3b4c6b914050bbe1bf8768835306a4177469782c6253c35589c70d921f2c36b882714ba20b450789f91bee1a5a50fc21b070209447128c1f0ba2265a4fcc5bf11671abc4e047cb821627144fc87cb0b6211aa3e5c163129e1aac4e386c9138a042c3e586950d2222cc1b588dd0bb2265a4fcc4f5132d22ce2d886ab138e195459589c88f972714364886512f20cc4190896514060a8c35a8935139226fc20e8e45112d11ae3e589c108d6347a3e5c57f197e265c1968ba2821729cc357810a8c8f1b2436b882d141e25e432383131a1a27246598a6082171f2c4b283c70216225c1c68bb1189e103418f844a8217270408589c50fc727242df8b2a8f97058c4a786c902161b5c4138a5d105a283c4e089c518d21a5e49a89bf112e39141ed86968f570f6c4df8697912e0e0c39480fb1df9042e0b1894f18de1a5c49a810b13921b2425188dd0df30dac32a84a79daa26fa085c9c102c6129c0b486f911ba11e4196821b078e137c5a28a2502162bac2038c9a8df31ad42e18db4894f22ec23c83d306fe129a34bc9c10946237435c85c30d2e36d44e4469792f221940b1894f0cd20a8c4b28671878e2ff444b44a3912e2b4c4cb435b890a30020b1c16312ca0d6c44b43979d2627021adc38d02ed058e4e181630dfa0eec1ad81630df21adc1ed8add080a25941cb88bb0946237410d81c7085a1e9c52e86c10b6216d452889c089471adc2de8c1a874f287c3604397880a1064190841515ba105c09c88b309460e5c112881f1c2a004a1cbc8b302720eec1af8bd9072e0e9c64187e2894728c444b435b82c60eec14f89c50dfa0f6c20c841715ba101420a8965126a1abc4e08c691036283c1ad88bb027201fc459842d085606ec17d83130fc6004c1d387cb058d0d6e4e281630dfa1abc4e085bf13d621944bc8405082a259449a8bd31bed0b3e35a8d890d810ac635a8bda82c729cc167896502c60eec34b84a306b60ebc5808e1f051a0f6c49a86af112e320c15844a382c60b3c25189650a9a0eec34b835b075e2c0414783db15ba1f8c45d8cdd038e14bc3d287a70f5628a452e87d709d21b742b985ef09de27e44e286710d8127e619086908fc703d4609469793862592251c3bb036e0eaa23cc46712c90b3e0b183bb075606dc57f8cf31b4e225a0b1c5230362157c1ad8479059e2b740b1447983620eec251835b059e2b7423c435b8dee0d6a212c5fd0849128e10b8225103e055445d821b11ba07cc35789c1094625943558707138e14bc4e282f3084b109441386d50d2e1a7478787e31bf9128e0d883bb0dea0ea414680a7042e089440f85231412055410d86af094627ae35589c6894722ec05484bb0dea27044328979197e225c4f589351c3637da1adc3bb07561abc52186f314e6058c112881f01c20d6a0b1c3bb0756148c1d4829110b606c414680a70106290c2518163103e041407a8e2709a230d2251c3bb0756148c0d883a90522216c14680a70106128c4e28a730d5e30444b289c110ca25e40aa88bb1c5224d44fc8896894731bc2514e2997a631a21adc63b138207cc10d88dd197e0d6c49a8df708fa203c17987eb173e34221adc35b06ed389e1dd81051a86135c40f822505a1386e297881b1022283c5148cdd1a9e14ac79983e50f8d30461dd8aff054a30441468c4f112d0b3e37d8e1f126a148c1dd809f035e1abc1ed8405074e259416782b19176270470d8cbf0b7e16d415889c5144328844cb4e1b8d72306e360881b141e3372167c3bb020a055403f881f044a0b3c3558c1a97c718945f14e15813e320c44b4e078d5624626e4c4151387119c4e4447d8d7211f46fb476b8ed6270a66cc4f909ea0a7c2bf89c70bb2278434681f30c6e33642ba85b51b3e37244e44b378c1626e214ac3b91d0a151414a8b369b932aa437d4dad871a11442258d8d1b3b0f2c4e34d8d83aa34d650088ba991b0f6c1f8894f076e39946a183a91a6a216a538c34105d629c44ba4c6f8c52185c42d42a386921ae436083dd101e206c0b6878b141e2dcc6aa842d01660a8a500ca01179d0bbe17780a696db0e241428b5b80d23af238bc02d03ea1b342f183a1073a067406887168f0735bc6408c8c85632e9c20c870103620ac22c5cab70f0a281c50a882716da162a2bec52f0f0512ae1758dbf0b020d1c40480d506a511d6175872f18de25dc15ec4ab141615f423a410582720f0407a81911b1a38a440f8225020a02140a88d9d16b60b4416384d3051a0af405f80a696b72a947208b5a9b3b0f0442d885d18862a941634d8d827206340c981551d0d178626285e10f85327e36185698ad2327a0c8c159032136264cb8263197e16f437286af1232225c4df848512aa3d1c28581210abd35de0358aeb17291b6e36486da955f2abc4e486c10b8635ce35689da955f228c4e98aaf1345357e4e48cbf168133f62968ce988ca1ed43974ce5964a246266cc62b137d334e36085c51b62265a63fc7190e39025604a8ec08e7b025439e4c55812a3722133c09504cd0a4e04a829285830254160465f812a197a60cc095183102be04a80ae987302546d64bd3812a3cfa579c0951eb1079604a81e482db02540b643a5812a0e9211cc09504712aee04a8f288be302542f84301812a0c02151c0950545299e04a8c38947f02547934a19812a) (q (ReplayFast.packedGroup 6 0x1544cb8075138217641c7810b139205240a586890d0e0ba20a5c06f0bb236dc574828303e609844dc86591c45052608589c9132e01bc1c780550bb201d44e0803b11f60cdc6fa8a7315d21b44130865919b1042e02a89970bb227042da8575007623ec2338965066e29cc4f081f31b3d01d64cb805500ea27242338965071a031446e85d900de0cdc6fa89e115d21a4c78b8b17195e098203ac0750146027408588dd029224d41c18ee68293270401d88fb047605244b28aa9189e29cc71f82fb071a11420a4c1ff060a29f45638b6a821701d40518997138216d42ba86b700aa17641c7806f02160a041198ee7126a09846fb800f101e1fac2cc859b0c761204702868a821701bc1c78f1701e2375a03ac997138216d42ba86b700aa031446e85d9071e01bc5a780750d260a0c14280a70c7608cc0f98a2314a5031601d88fb138229cc050c1ff166d01d62ec8b1880e72c243ff8ca280ab27044e28055129e01cc49a807511ba042c06289c908f202842018a9b146e225a050c38b089611340508a9a818b271449a810b00ea23742df803b11f618040628965123e10141c586fd089606c454d40c5938a24d401d88fb061a37dc40d8817141e1cfc0628cb10ce9042e4328979077e0ef41d989c7117638a44b240c587b610aa03ac03b11f6219403a80279a6e0c240ff85bf0c0237dc6f9881b1022200c3b78a990cf219d41388d131a36163427880270c9e11943db87fa80eb0c240ff85bf0c022d046f9880f10362044401883507ee1dbc54c867904e232a42c684f109e6009c34e84650f2e2452039c055129e00ec039807507fe0dfc6fc844d1afa031454d833d05ce0dd203ac055129e27144e085bf007623ec3008965165a01d446e8df3100619d431d8e1f138501d64b2807300aa253c4e1841518522f92039c36100aa253c4e289c1007623ec43283bf077a0ecc4e388bb12ca2cb403988dd1b920e044e28be51436272470f8af10dfa0bc44c180e114d901ce2df86011e723bcc23387a5100206f40e18c870cea0b941fe4055938a27042df803b11f6180402a814b061201cc4b2810b1be627243d38803190e32cc33a4073834a24d418485bf0c0221944bc83c9079622ec4e386c9153a34bc03a80730d4615dc2bc8149149e0f6c07a41a58b7e180466481630349052e02a89c5138200ec47d814b126a1ae4787881b1022283c5148d5d02fa06966ce8964829723744df8381112e048c3948ab91e2503d607a8896829305240a58a0a82c71b243b4410b87c61eb207ace45137d01564e289c10b7e00ec47d8601112e01544b28b2d08ce272407a81c714e61b245308cb31a8903d62df8601117603d446e8cc91be626fc49a87a71c8a0f6c64340f581f61aac1c789c706be07cc78b847d0d0624d202ac897138a01544e08a730d6a1b3c37285bf007623ec300817d0aca265c4df80f50ed224d207ac38d13ba048c64b8eda80ab225c4e289c10b7e00ec47d8601139229cc3648769126a3d0c4df403b94e6042c01d8055078e1abc17984df112d0156357810b0bde259402a803b05e6058c4a780f5034a0e5e4cb82878caa173417441a592f227247288d5e81eb086c1c082510b9e0cb413e4055932e0e5c35b8163129e11ac46e85bd1a6a058c4a7803b0d6e0e5c23588dd0b7a042c36486c1102228a436c82870a4e17bc02a80f5034a207c1e2889680ab085c44b838300a9128e1f08d4c88d700ec08585ef02c6086c1c086af05e60cb42ec8b3d05921a3413e80a303de315a1cbc6b702c6253c1e988bb072e27144cb8a01112e16f456988dc872f0f4c45d8163129e042c43289790c060bbe35b8a7b103620445078a2915ca299c1ef8a3e8077058c4a7893500760f4c1e388bb14562592113c3dd0d720d2436487a30f4a1e9c3ca8a2914ba0e7429586d914f637dc2f184c50b6a1f0a01dc93502160a1c01d82270b6a22ca113c66902c6253c4328979044e0a8c4b24227844e0cc435c8163129e36b444b42278662089c08585ef030633cc69242278076058c4a7810b10ca25e4113821b13820bcc46e8cbf0bfa0a8c31e89650ce2272201dc97910ca058c4a7826712ca1ae4085803b050f1abc179403b8076058c4a78897071a3634692403b821617bc2d889f9138a1abc235803b197d042e0b1894f0d56271c364810b12ca1b5c4138a5d050e27144fc8df7126a1ff450f864711b90a1e14384a311b90b3e5b68896850f058c4a786ab138e1b2408589650dae209c52e882d141e20843c5869710ca25e41b582cf15e6272449a86f910b61eac5ae410b872e271419883c70fc62f9c0858697072e271401d8331078e1aac4e38163129e1b2436b8821104e1e543f28a5d050e112c17786af197d0a1e1ed8183044a089c65f8287017602320c1c2d1059202ec0d4403b86620f1c10d838b14660b44692803b0176060c046439782c6253c35589c70d922d7c1cb47e399e6114a1cbc9f90d56271c1e382ef072e2bfc6fb8935094a1abc6dc87e313810e5e4fc82ef078e112c22983db021627e435589c7078e058c4a786c90dae208441387950fca0a1c05d8aa903521f8c1cb428785a20b340f98227050e270462e839c8f9721c44a7469782161f2c4fc86ab138e058c4a786c90dae209c52e869712ca0f1c1778769126a1abc52884a513822bfc6dc87e294a3) (ReplayFast.packedGroup 6 0xbac36088111452206c3c4890704c6264443e8a111392039c61982c113b50ba619682e880cf019c238849d090a274a174c08f00de228a15ac3bf0c16241c1d089e505d60f7c50387810f4e209c40886c10b6a268c451806f084203cc17586c10b620464174839112e20bbc15a813c85df0cb40dd8c97085a029c1ed828d0cae2672174c2e905dd0f7e1d089e505d6264443e8a1306a224c44ad8341104e250452e88a30d820e2408c85b516ea01bc4d143bf8742279442789b90b8623a44d183bf06a20d641a080e51282228c1e2c06f13e90efe5038827077b14bc36e43a18b7e3d521cbcaeb18062fca1c0c60b0db90dfe35889c8867b13bc3358d62862f2fc40918c9715450bbe0a28c97014d0ba61278ae085cf173c12889ee859f1ebc79042b5823a274a143c0f1023633b2135c1f31b6d0796018802f06b1062e01d8919126a272439d8cb31315058e29487c681ab253c05a8467139200ec48c818b11ba0bac0b189c50b8a1b0440d87891cfe270450981f504020c4c507842b07c20d0c6aa8cd5102228a43b7880f19ca2afc432897903ca311c0568e830e822fa43648d6f01aa1d9439b880883cb270401d891910ca25e438e8e5701aa0794741418b82c600ec48c889703160f6c1ee84db1269062e4e2826b1036283c3c4842b14260bec0f9818b126a09441c48d48831721944bc829304ce16fc0c5426b938a0bac43289790d8216fc4cb89c100de070c49a82671d05070e59d811b09d9058e0b189c282df11cc40f416382de058c49a416f8caa00ec48c842710ca25e41ee829304ce16c44e382e9094e2f8a0b1c03b12320bac5a388dd02c623ec5bc878110221b046698cbe82c719542138397094e31ba05ac0b50cd200ec48c894f068621944bc816302de16f46d48a8f101e206c4088795141e1e245148cd51426291473f81f513823a0c3648abd140a131438b84a90a36183c1d087f10ee20a220b7c163016a253c46e816f138216d44cb803b1232253c4e082eb0d82206c3c48f2511f60cb42ec889708ce070c4e4416f932e22ec0b785d5007624644328979112e01bc13589c907c61b3c1438935052610c43bf87a3142610b40f9827f0466159c52b428787122b6c3928283103e37a4126811b1b1d09ae44b806f0baa22ec13583dd126a2db41c48adb0446207c6f4868284d7225c03785d5117600ec48c826b14261dfc503878b0f4e10b40dd82871bd208546fd827f1c9624d2143c145027a0e2408a8867126909ae44b806f0baa00ec48c81f304fe2db4119893510c61f9c3c68a291d0615b455e41c385d621944bc86c110361e2450981f316da24d40d8c3dd052505be4cb8b4f064a0bec01d8919112e320c0378ddd126a0f746aa87a30f4a1e2c3c088670eae28d20b1c0b5007624644a7834305d6058c3d187a50f4e1e543c08a2914ba284c51a86c11b5207cc07288970b6216d446e8997138201bc0d88b4f1bae1a9c1c489c7126a1b2455e83dd02dd06c6037803b1232071c6db827f071208cc49a83dd0fcd058e05a803b1232253c1758163140e1e0441388110d8236a42d885b511ba270473482fb0362071c1858d65085a23ec4e483dd043e0b3c49a41b1929e2b94334886512f2071c21683df0ac61a9c4e38abd0a5614c4376416382c633720d2c5b51831058e01d8919146a039c44b8a13005a07cc572834307c60f741ef89c9126a058c0e183110866237417d83891b6e265a0b1c1f310ca25e43c8873513822f2438a88dd03f2175447d832d16d902d605a816303173a0c4e04163938a253c01d891905d629ec4078a5f1996272405a89c70b72206c3c48a13141e082410188fb11ba058c01d8919129e0d0c54780e5188e0c5c45d8d5507ae24d415a889682c700ec48c894f05d6271453d881b0f12284c10188dd041223ec0fd880f14be332c4e480b5138e0d0c2dc8a8f005a1e2c072886512f2306445d83d70e82033c44b82b5126a0f7443340b5807624644a78343138a16e454782eb14f6206c3c48a13005a20445148a0f101e1e5443289790d9205f455e8a05175e065c2628a1907be02d418983170cca1ccc28c875b18b102d64a78865138a16e401d891906860bac4bc8a7b102228a45028abd098a28641ee893507be0f6c17785271036283c40787950d92065c6b7817d151e1e245098a5f1996272440b873f0ede2afc0dd88bb11f600b407289c5007624644a7834305d621944bc889702c623740fa874101aa034435283a105121dd404d80b5015a165433b416387121a0c37e8b871752062c40f414b8ade2afa0a4c5fb1cb5042e1d883a880eb27ec4df403b8d5e225c01d899680ab361c053403b8296015403a803b11f629cc085896508ce272432a89c10c1617340a488dd03fe0c1479c876b1022209c57d86c0829301d4085803b00aa29cc4b2846713920a1c36881488297015403a803b14e6042c4b2846713921b4465f8997112e0a1c0a4c9bf16aa18ac26986368217225c539807513820154334803b11f60e3408585cf066e238c6d38935129e3d844e4897b1441042e01d88fb00aa29cc4e0860b197e042c49a86b9194a27240a48163129d05261d9826a82170e34539807500aa270401d88fb13ba0cec0ec8c751392031635a8ca480eb225c4cb805500ea13e40a480c511ba042c75e89c88293052406288dc8293)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac4a8881b0f12283c4078a5f12fa21a40228389165223f40f68abf085a0bec701830b05fa0fb400587911396175434041ed83be06ec0f680e506a60d6434f8347040e383425341ed871205141438069014d05ae40d8789141e203c3ca8d6503da05ac51a4287871238ba109c38904f22a9c1ed842d0376050c09f806901ca28d4109895084f31fe413a82a884272bbc20980a683d707ac07141ed8d9e0f8c66f41eb82b62bbc05341718d62119a098c31d1e350296178870080e7018c708404585720e240228a9f189e05c403980a5103e046c0a140a5808a2a7c0988041050d01ce0528c2100e626620b8c131071207ac5748a9b024b10241bd4073814a30842458213153e313c1c48b491bba2ac454d8ae8808b029409883890b6209cc1b881710bb2175c2458045080620ec0f6849909de09e43fc813103e6029410882d307b60ffc09280731396130c30088fc80e731dc4ed89d700e6254a092c7e114be0492169c389170d09e61c48c9483db0e2441d85d70bb204c413982790b62118c638849308d2077c0f6821105a6102c5c342d382e2029409881f306c2098c1ab81d9189e2bac16982f90c76272c35b8575156a1f843f585970b321d8c12043578d6205c405283891696039407e809101962bac1cb84490e160ee4261891b139623f44a8834306ad100e1b88171137d01162458045008226fc6cd8db30932133427f4213823603cc1094371814a12245cc899884270e245508c4f027504c61c4813106e2084c0a1427581e604043fc4213880604c4109838900d209d443b43718806093410983708807084c098886b0712138c54d843506f50dc608f837116c2029a098c40302610e5e1c484511bba2a6a109c213049a0a1c627824907120ae40a1811b02461fe408089be85730e240378069072e2662143cc4f071236cc15c813e84270e243198b7704f607de0378998824b273c4e98ca312a102961c4825110a20294092827a814b0294092c06913b9029642888e304a20e244ee809f014a2f94143821304422ddc20585ca814b27740ec809f168616c40e181f310a2238c0fb82510712136c5bb83790816183c0078211024a18ec33184b1137e1aa40a280e501fa02445f784ef0af2029469d85fd0ce6200454c8a2916dd029648e89d912a623fc5f680a48c1f09441c48b7709b6102c1bc811b13ba076404f885111c6172c02081448b9712d433185a68af321444718d39133d138e1c4827b026201a443b44c3933e05c44e7400b8016023e2b289e2801727144c48875098623942f189d70af2206c40887891452138c6d7869f0d861b24481808f06a20d4c4f28957127a07cc07284150016230c29782ef0db915e62f182eb0a321b02271c8751312178c4eb899f098623944e28daf132a1b6436b8903011e1ed4296893d09c6172c2bc889e8b970bac360880f102212ac1a544e383ca1192261c2630bc60bac1a7898910ea275c2718c370b961b0442784c3103620442fb878914520d440f28977012917ee1e081908bc71ab44e245cb93ae0bac47284e3159229e22cac06f0b962eb424581c28acf0bac360881b0f1224c410681fb0acd164e62a86c08af316c4254806f071227b441d821d042200722bbc30b05fa1c72047c08f138915be4d984c8811f1ab4047890306820d3c4c4887513ae14640d889570aca278c5088351052603940f981fb041a30dc1ed89c50016230c2b3c2ef0569002e09c83c11a860074042800b1c8e26d414882c7075a05445d345658d52271228cc519139d004e1e080ef1a862b7420b841903a6004a28cc5b11276138c29d84ed090a255428581b5138a2e5c50b82f5014e01b424e8471003a047444f44ed84962e5a047c9030d721e0440889cf0d8216c44e2899f113e1ab449d84e3090a2554677806f1692048400e8ba7011d13ae5cb8ac50466134e08a82ba89531ab449d44a78e3226ca23ecdb3076111e6461890311ea255a218c391086111ae44588811c86362a02dc05b115d10c619b844888471ac446e4421871a2e6a201c323189d0fde53a888d0716220a1f0cae91b850efe4078a5f0f161b0c35a83e909d61bac336859305250b0630582c086972a646e041f7870a094471941e98e3226ec0fb834b046a07a2174c53d0a6e26f2160c209109d0aee1758bc282330d044ba8c2506d1019e3688067023225c2033c87d0576241c03383bf03e6080c0fd820d11d20ca415a85b11346278445142b585d61b0450188110d3e1a7454c8a29151e161436e80e709821ec2033c2bb05d6264443e85fd0bee182416085fd13ca0aec48382eb132221f4033411985d6279c4c8887d0576241c08c85fd13ca0bbc033c9c907be2abc36088e90b6216d415a89a300ce0ba43e843df903620443c48a2912610bbe30485f70bfa0bac160c5830d822044514852b0e7a0d1c0738a8e8233279c1758991077e268c32f89e5040623a40f9842713ce0a7c4c8887d058217642da88a300de27b44a0826712b604644e442bb8412182c1df411980de27b41968acf158236dc13f824f05de18a44de811908e22d544e941198fa22184079811901c6029c2118133057625fa177c70d049e01bc3468b8b0b46029c24e8b490232117a160c8a305d61b044088a2910361e24483832d0bb2264443e806f058225041c4828515be07cc49889da8583) (ReplayFast.packedGroup 6 0x23cc422841114be23f409385b50b8623dc6cb88c8824f10443618b411b6a206c40885f70c121e245148351184e12ac2c08ee90e5d00d60db88ed024e241410988ff006a241c1f486c311f60d5c1a084110ece23f201ac21311fe049c48281b711da109c35c88f3108a0f141cb83e707ca00d448187111e1e17f42df86fb1022205c31d8a290e7e1e0c3394035829a23bc01a88f711f60d5c44288fd078a05a410988ff036e23b435c88f3108a0f8c36088731cde203c01681f3183a07ec3c585d900de1d04162823304fe0c945a78c831c01100e78785fd0b7e2f321e2c3db072f23dc10988ff036e23b4479884511f6221447e8357052616fc1f18902806b23ec47e8845036e23b410988ff024e241447988a71c52240c21386b911ee14bc0e3888513e6241c1f186c1074e2afc40883e707ca28a401a83970ace232405488eb00de0f141c78b1514ed0f8e2d885b50b861214677865511922d245f587c8872f00d42b142a987ca2b2a153c7eb0f1627c411f83e50fe50936634881b044f1e2450782a7188e3b2c1f38790829b06dc476824d108a23cc06b81271209035e35c83dd06921e8c3c583670f4e29743d28a290f2a1b24579839f0dae1b640cd80d7044e146c262814c849b0934475839705510a8e36483dd06921ae41518a030c0628621cbc8f7108a23cc0db88ed024e24141cb88c9049a23ac47d83dd085a06ec1e28884872f170c1cb43c582060e3c5a5424d836e23b4093890511e6211413381b10b6a09321cbc6b905721b0201ac5c30d82206c4088a0f14520c4436e8acd0a5600d21bdc5c306eb1b041b8c81b10221e2454c812e86df08ec6d48a2705750d5e35888ea863b161468785750c9d0bf607386ca85e3151c50942d38d8a1b1c397426d804600b413642c5869a257a15cc80f0f1634140b642858cea0a1433942a98d5e23fa143ceb917e10a1605b89ac84f309446424273977e09ca13ac6a9120909ce29582531ade1cba0dbc1b7049b23fc109c6ad11f506de0db821305d6170c360881b0f12204454c8203108a04be1a88dc11afe0d141a381e5025d084e4648015110907de12b85cd172d07ae20a8bc08387174427641b791f62214475838302061ca447e416b890a255428581b50abd059611d82ba826f1ab447f411b835a1492064c32d1b6d02d660686550b9a121c2d740a58b6216f46068c66806b18243e34015802a2e6408d801507122ddc1288c210192048c3948137014a00d455c8461016a302208dc01507122ddc12880c90e5204dc0528aa503760f6c01a8041050a16c435b83a6816b048c35b831715e21bd405a40c9814a00540918389028601bc0348b77049a094405381b709121432052cb8f002900d600a8123008a0e241bc82511842259200ac16b071207ac4e5803508c6029400b824916b63a8c4a880c90aea16d400a885303e63c54556891a802b07ac4e580c9071201144b38035014a09242da8575002a23f45c383db08c6273c18686010b0a1fa43f28a0f100610bc2b8867881930294124801511fa05ac1c48e25170e07ac4e5804512ce2fd44e7830d0b7e09d2052c999006a029422f8471137d029601a81eb02d60e2408d8dc503ee3af45688069014a12bc0b289bf017b03cc07140a5801a20ec23f4059882a0ea41d58a6d014900d61098035139e17644cc403583d6272c10987bd02d619a40e188fd0c0209e42ed806f1d7a032412482730882246c01a84990ff202f402c804681930e240b58b270cd2084c0f582790bb601bc0e188fd0f7a272c75e8ea312a20a1c48d8f1504f6032424c42878686240213cc0450386380c47e896703d6272c10985b104a2136c13ac3db0b4e18ec6a38a6e8387070c128801582d60e245938b5b1d7a389463580150ff1070e0e18a871235070e334821303d6176c03787bd071212640e188bd137e03f46b58eb709fd070e022896703d6272c35b8a7b1036283c699816b12fa21a41c48169034a25444df8af103862f7c5a541f783ee05aa109c2131331016607280ff00b2246a109c16b1d7a01bc1c4821304a23874250421380de122c24e41f79a3a1a0a0f6c389086d05ae0b589cb03d707b44df416b82d622f4022896713a6119c07e81f7123607ac2da85bf13320f1400541eb82d622f4022896713a6119c0fb891b0d6a25f443486c106de25440f588fd05821aa44e841eb81fa07ac65c83c10272047c3fc8ba7010a39c410e8a3b058e391c16241f7808a259c0b889d282d701144b389d302d605c448d416b937e05ac4e581ed8b2a26620b5c04512ce274c35a897d10d20e240f6800b0b7e05ac360825110362e4c15341ed808a259c4e989bf071207b40fb80e5038625441a18cad151e06ec2da8ddd16e907b6022896703ee27d42da816a838707ac08f804512ce0e24072810304ea03f4096891b04922ca445e8ea311fa274c0f6837516ea070c1ed800b0f5a272a0f6c04512ce0e240b580590b622b6c4e541eb87122bc457789d30d6a07ac13a8aa70826029c0348c97028507ae0f680450712050409f806903d6076c78c827883db0e245778cb901fa3b2467c80a71e321fe20b5c9d305d61b040b58951137e0e240f6811b01e62c3c0a080bf03d507b64e982eb0d8205ac4a8881b0f12283c4df83890426047c0f687f904ea018c0a28c971c5e029a0f6c2eb0d82)) (q (ReplayFast.packedGroup 6 0x203c3f584f306921ab42fa857504022472330c20112351676184880f0f163414243cd2900b50c2640784870cc21e2c6828d2906121672330c6b90b7a28045398922890f1ae42de823b101e1fac27983490f160d8467a881b0f12121a2cec23b101e1e2c516859d0c5f1ce44f3459d8692203c3c58b730b3a072c35c85bd04761fac27983db145a206c3b78a010402231c21089248397203c2de823b0692226444b85f50aea3752056c1cb015a02cc13744f388b211742cd43098692203c3c58b7307b613b431d87050df50c1e184830684030d241b0880f0f1633d440d8789146a284c10081f509e50c1e1838e7a8b3b0f7457e44878682121c0fa835081bb050c06e8144890f0d041a88a110402121a057c23b173e080c3f787890f261dbc057876c8a0b00ec48c426d840602be13680ae89db1ae42de823b09da1fac2ce84810c5e291c08a851109da1fac5cf850489db16f4276462f8b7a1ae4317465f9382193e35489d888430f245b1842103e6335a323ca2904e517c613684f3858a1d02243c2c51a950d5e24285ab142e08cc31d8b04863315d432086bd101e205c3f58a5f0e7e35a44f8848709060d5c3df87b30efa17c4339867509e60c622a3c78b0f2a297c2a3416382c6223231fc3091aad0c0e69984a313520c0c38e42d595d6112a0cbc34907ba1b2406b842d1aaa02cc31b839d032e0b542b146378f2a20846e9415f87562cc40af88610cc2029c03e89e88c6729f44088a9910361e242da8209025d0fae2968716877f173450b41e3901e297c3618e0d07d619b20b1cdd903c6225c35a883902c6220c2de86c1103620443c48a990d621ab4443889b05df080c09741639142225c6ea81e31072223c2da8163111237dc1df863282c7058c44f86370c1600d4196860903c616d444b86b51072223c35888870d82049c40d8347068a1e2417781e50f610bbe41c86b5111e078c2da81270686222c30580350c7e2bb41778825110118fe30580350bde16d435a8839111e049c576834303e60bbc44582d10782220231bc1e30b6a2caa0b1c1e30b7237644508163113617f4595463382e2221a2b4c6b50ad1058e3348162843f1ad41f4856882c7087c44f86a711060c4c66286b51072223c450854b16562afc40d88110c0617cc0e481c1141e28a46858163184d087e44f86a71142225c0f186410b72224c631846f0bae00d410f858f0bde2caa311c6230069037e0af80df014d18c635b874a8c1f0054484416d854616e40b643b58bae087c4f0433186620ed422744c7847608cc26386078b8616c47508b971395131e2e18505047608cc4b582dd8d5a265a156c5c31d4212144e5428b84d20a2a155c3b5071a11241fa8c4e8517284c31a81498a520522134c3410af9052650388270efe1e543c583410d860fc455e8a05162614b440940778036004400c846080bb349c50940059b4a0012010c305141e10cc0e08d8308561dbc3c48b7903fa000c5fb8269009e0ff2001c003060a10cc6c1842b1cd207f416e802110521e141a8856d162100860fe877900ed000e6c1830508660704025871d0e5a07f421587350ee6000c02e400598721b1c0a488468007012c0028003004600841ac8785140e1de4413828b1b4a08e203bc2ab055a008426380768beb1afc6cc45cb843e00d2061c69302ae139c70e809f0186169e57482608b3f12b425985428af31344690859f093111c6486890f1092246c48c86ad123a182c238881b1022283c514857888e31ab435c86c1110e11c4489459780c216563dc852d1ce501ae09183871ca633ec18b806b15d513b64078df688e31ac448e85b1097a16d42768b5519de11c4402457980c21b7436b86c70a5a1ee22b8cadd0e01153e58180348a370cc401a450d876a00d227fc52f1ab10c7618e867480f301e439887a0898b14bc26244e3882e0ea2262c1c70fb10fd61da8f2a87470e441d18c4f081a0c8c22543cf879e00d20f3c8bf0b7e079c46285fd0d920f5445482eb14050f5635888ba83cf22fc2138b3f10361e240f383d5079e22a4792803483cf079c45f43a3889a114c2078a9a83cf2cfc40d878903ce231c440870507221aac4548f25006a0ca45e88dab08a5079e26288ab07e21b3c1a486b904c61aac4548631167e203c40d878b0f2a297c3c48b1310c629ac1fa8ccd1a023c942a7863f19120e8c0f3875f17091316022888089870ed41e78958894f00545cc88de890f153c6ad44378382072439a44359c76239a217cd951141107e630888685c30b94378424185c209021f1c9df0caa173c20f8a9b0d190f1655d86d71caa1a7c1038350872f234400a8928861f0c3c59a43578c82120c3df87b306ae2c2433a80b709e21c7c1fc889486af17d430386391ab61cba13ac00f192108ae127827a84272ce41d44035806a23ea0dbc24f102905ae1ad816a806b00d41ab41378cd22a242ec868c806b09d447b8137120e06dc47683410d721ab447f821304561b04439881b102203943c48a2906a2307401a85fd0806314436e4035806a23c44818a890bb22784442422b8b7e240c47e83e31109084e47f86d1036e23b41a0834f006a23c435c81f304560e841a88a8912061e143c087070bb228544088a530d822aa42da89d516ba19546534137826e09d20a6c1c5037e26b209bc1370d8606dc47683410d72) (ReplayFast.packedGroup 6 0x3a2c36a4377870a0dda366cd810d111a0636c8b110dba1b14366835080a3014464e886c834306842a943c5878a369472a868111211ef614682c887d736441a186c9142628d455e83eb14090c561f383e50682158c18a877a8f6f109c1a089af17f602023d9c9951cba0b4a1d9c3b30f6500164db80048f671ecc636833b07611ece22681d118d916de00a89368b4f08a440f45018a021cba057c5b7015d0a0e2d382828f63002c472442b85d616d4360881b141e15d421583a71b9e02cc6de42419a6209042cc40d385d616d43608811145215d440787eb1a7e206c3c48bbb15da0d641a8845703ca0d1406985670e810bf62fe8d7a806b0bf401a415f82be00d21dac3b500690cc6198803485570aac01a407380e600d2261c4c3006904c609880348193032401a47ad90fe00d2082c1050069004e00980348f573b9401a4183830600d230ec61d006905de0bb80348f37308c01a47979b8e00d20d7c1af00691e466f380348f072e9c01a44a5894a00d23bccb3300691dd63cd80348ee7289401a4771988600d23b5cac10069148629080348ecb2b3c01a4763974a00d2199c33300690dce1b9803487eb0fd401a429f853e36823afcca100691d6e60f80348eaf30b401a45eb8bd600d23a9ce3d00691d3651880348e9728ec01a47459d1a00d239ecad30069014e02980348e771d3401a4139827200d239cca330069187e30f80348e6f210c01a4735976600d2399ca4300691cc658080348e5b384c01a471797a200d214ec29d00691c3642e80348df320fc01a46f1941200d2365ca3d00691afe57f80348b43168401a46a5930e00d234bcc4b00691a2657b803486430c8401a4683988200d233bcbd7006919c65c180348c5b2dec01a46298ea600d22f3c5e70069189e54280348c2f2a2c01a4539955600d2254c29f152d01fe03f803480fb01f401a42b3856600d218fc31f0069024614f809085230a4401a4085810a00d2147c28f00690f5e1eb803486530ca401a4299853e0a62165c2cb00690b3616680348117022c01a4089811200d2041c08300691276316803485930b2401a42d185a200d21ecc29f07b1125630b803487a718a401a43cd8c4e00d2161c2c300690f0e1e1803487770eec01a421d843a00d2108c2110069085e10b8034844b089401a4229845200d2195c32b00690cb619680348437086c01a432f865e00d21e3c3cd00690f061e08034874b0f4c01a40df878e00d2047c539032100761ff8be08017227c338808f0952227c3358921001625b4022893d003a125446180df0d6e262443a82ef874a1b0206fc89f0cd62484005896d006a2a2406f83b5133d037e3358921092a230c131898910ea0bbc4eb401d913e17bc24e8921003a00d43578bec803b19dc1c783bb0436308c1af80f1003a0a3c0d78ae3075e0cac06f44a98952271224ec4951186098c4c4887505de1272340c60d1caa0b4a33ccae3006919de33b866b12420bac4e28957092a230c25485651402278a33bc89f0ce3267c33889c48ceb1aac4f146718b3a273a335c6b11389125624a889e8bf72fb45974495892a0e3c1c8834a892b125407e89c48bc7045409088671536331a24ec5e313ad081e1a881f9040e0d4c3648ec7073d12564e284950d62248224ac00b12da07545a5899e869725b40058920851b0a3401a42fd81e228ca171c70507450b3e13d827d00de176a136c2e305ca218a11fc1a31ddd0256136820d0b6a0bac360881114522a642ba8acd012a1b742c28c8116ce33f204ac5b505d61b044088a2904da2b3410681fb03e6346401a816b0682203c3c58b7110361e243f585fd0c120bf43a08127012a0b143d984ab047e120c36382cf0c610bf6469888f09e625cc4c4806f04662a32136c34105d616d4360880f0f162dc41b842558e8a03aa0b5c34105d6203c3c58b7110361dbc3c4823b04da1db2096c2eb111224d4497884d125604b412a81010d5a1aa449c893f0b6a1b045dd816b006a2334177821d1bb622aa12ac12d12562134497893511120bac12a8e5f127e1ab449c85b517761b0401a880f103620443c48a2906960bbc45580fd1ad63c7c49385fb1c110bbe17585b50d8220445148bbb0a5e0bbc79989f70dba14ac0fd820d05f90d2e17586ad127216d43608811145224fc5dd892b109a149c1a58f33157a07ec1068927092a22ac15a89f70a560bf224acd6b0a6e38221a5c2eb0d5a24e42da86c110361e2449f8bbb1256213417788ab1ad614dc7048f3c85df0bac2da83df0d81095609685bd126a36a473c816b90222a6440d8789109a0bba096c935126e24bc444848512aa33bc090859d119a1274405834b025a3ae412a8b970b5e125432e816b0a0d12766cd86ad16921aa429389390b9a24fc101842512790d2e4448937126a24bc2ce88cd109a0bac1a585b10b9a172449e89391e1e080c1b8434b911224dc49a892f0b3a23344aa8121090a0bac24e849f0b4a16ac231846f05ea24e405385c3040613e449e8f0f103620443c4834a858f0b1c01a459d99de121403785d103862d245584421802a237c03588d68613005446f8ae7119d080632084ec839716f435c86c103960c242ce86b90b7a08ec40787eb09e6108445d82010cc31ac445444218476203c3f584f306921e2c5b983db10361dbc21086610cd6080448c466b8476))) (q (q (ReplayFast.packedGroup 6 0xdfe60783ae850b0ca41e7845283470b840d1828486ef018c230433191ae044c49742e99b9601b2152c46304e7149c2978507047f03f403641e3878e01b2033c8a313920dfc492806711d2078c557881b0f12044c6b941eb88e62d520c8c44915020ec2033c9c900ce1aa44f3406786fe249411f806700da272407e819112e20e440ea8b4b134506460f581e306fe249411f806700da098c4c8887d01fa268c3d58d6b04e616fc2da87b1032e256c1e0876505d206444de427383c60dfc492806700da0d044c8887d1cde2a3c151820d03f6256c3a0813910f507ae11f837f124a2eec4e989c90b3a268a0f1c8a303c623a400a894083c707ac1bf8925132221f4557881b10221e2454c81e313b6080c2e18dc106b20d440f2821884e3075407e867715d60dca122c7810c8d08fe0f189da83d72504317837f124a264443e8aaf103620443c48a2904e614bc0f5897111462abc4088a2910361e241bf892512962af40fe895b0d1214343148c4e83d72abc40d8a0f03d60bfc73441eb86fe2494557881b141e0c444088a29132221f43c4825309ca14ac39389b30e3a10b40ce81e70a5e1a020f3c5311a0d001677f8061060a00120f1c6ad139105fe30081ff103620443b78a991d12344c68d8ce30aba09120b0ce7f0e410226213839114ea232a036c8bb0cc207ac0bf808910de22fc03683a11185022603688c302fe22fc59f881b0f1205840f388ad110201141c888ab19c23ad4286817701121b2c627870b051a0a92044c4050e1501b645d86b1115205fc45f8b3f10222a6440d8789107a01b4452886f03c501b659f8811145201b446383b903d61b0c36b85ef066222b41ea88bb0d6222a411f83a905221ccc1d5816107ea146c13882d101061f7c03e80891cd6029a138c331115a0f541dc88bb0d6222a411f8733075619a459f881b0f1205840f9821d06a21f7c3db80e106ed08fe19888ad02c20ec40548b3f101e1e2c1ff88ab00da231c0f586b504e208fc41e86c314be0f6c375826d02fe22fc4088a29116226921eacb3f102205fc45f88bb10361e240f58a291b5e19821dcc331115a01b4463817f117e2cfc4088a2902c20ee42868ac311890cc60f588bb107a22c459f881b0f122044514817f117e01b44638661012f1ad41a18a13140a160c093406d917a058459f880f0f1601b4452809707b6101420588ad11561ae41a4842b16e604544aa88b4812f05fc45f806d114a170c0b08707167e203c3f58d090df615d431d83310d6e29542cc88a9012e22aa198c17f117e2cfc40787eb02c21c1c68486fb0c7618c42408c3f1d5a22e464584f7067601b445288111532206c3c488bb10de324c55a85ef08c61aa434a88c50bba348c5098499115a02fc198406d82c21c1c45d83d507da1adc21588b5187e3ab445c806d014602744e643ed87aa058438386551daa0fb41288d0911561ae4215cb3f101e1e2c0b083db080a102c4568cf111550f5608a850f02c21c1c08a83d5187e22ec2aa8559117222d4036c5d9191e13d458c84a100da029a1eac161066e1c1c59f880f0f160f6c2028aa9081622b445583490d720d94119850f0aaa1bdc1ea83ed091214421f6c161066e173c0ab89ef11710f562ec8f2e84e32cfc4078a5f02c20f6c2028bdb118d0906260846519d21ed43e68da50a65058645d86b102fe22fc13885750b6a1adc45788b111522cfc407881b10221fac3c48a2903d6058456687b31b2239743b087a10f5e1df43fa83d5184e2c4436e83510bfa080c0fd842b012a09021eac83d11622cfc408817f117e28a472e8d910f662a6440d8789101e09c42da83d50da60f8e255812e87ab05fc45f8b3f102228a45668a9904e215d42da88b1113a083e674858483d733844624161967e2044514881b0f1205fc45f82710b6a22c441e8a8f06b22b3434f83471b7e22420afc6830c521ccc1d581eb02be03845b4415b8b7a1adc5088ab7047607d42f840eb9a661f1a003c20f000e03aa041c3a907560a340b0815b014e1bc43c1808305a10c3635b85b902970c340a5427187aa09c44548b3f102228a440d878911761aa435688c51b5e22fa138c3d511522cfc40d878904e205fc45f8ab711560f8c2e188a5116a2c1c45e43e3967e204440d8789153220f4097427191762d3428b88c704e20fb42d883d511522cfc4088a2910361e24407878b116220f42bf82030b7e21bc46183e3118a1b5c34f83530c9622ac1758c0d04660b146df87b28a2f09c41f68b3f102228a445d8b2f0d5223121f6c8bb0b062d32138c3d5115222ec13886a90d5a231445f8517041a22ac1f6864a8a2f0f5445488af167e206c3c48a1104e22044514880f0f160bac458883d02fe0a4c45f83e503f6145c3d9464b914a09440f988c30b9e0cb413e83891101145e3b08dbf04860b121f6cb3f102228a417588b10bfa2ebc56684030dba1b1c2608ce884e30f54454826310de05fe35688ba804707f458f8a4504e2008c0bf41e38b8604ba04dc8111452203c52f86c30d6a078c61383ed13fa026c28b87fb0c961ba218ec8170e7e204454c831c8f9336446c187c6876b0ca41da45398ba201bc0e18cef15610f8e01583cd07c508ae1c883290d960764627828d0456018c29c454f89da3c1463b431f870e0f3c2a78c4f080e0c7c22546d58f022a6451483551b76) (ReplayFast.packedGroup 6 0x7b658d894e83c3029c2ac8570834b271440f821d026303244cb40599382225c2fd808308ce019c213866903c224d40f6813100b2246428286ab0e21016603686690b6a1adc233806712f22194360881b1022283c5148567138e311c0d2894f078601620f6c389042209246fd8e250f0504c61c4881f1bd2018c10e80850262011c0f68c8306561cb448884930bb5078604185750b6a25e44328c691036204454c81e1071e24640d88227129e01b41e08139103e37a4031821d010a28740238d6105d10786634881b06c2020c2da897910ca078448c81b1044e253c03683c10272207c6f48063043a02142158a1d008e09843c1827483c325e44328630810716d44bc88650106271400a893504ae191a041c5b50d6e0784360881b141e020c48c838f04361d34078806d06be2c6c2ff4083810607cc737408388ce019c4bc88650d8206c4408894f1452004c0368567138e0a4c1e683c307b6020a2fdc897138217ec4cb45ff8776253a12bcc691036119c033897910ca06c41138257129d17ee0f0897910ca17ec4e285ff0c8f2464318c74d00da38a44f545ff8bf62714634881b0b7e119c033897910ca06c4113894f00da1dac6f480130782207c042821d085628742ff8c8308ee06240ac870c8bf7109c39e85fb123118be10e80468337066c6444629836a050a082c139020a0e946a18c170756207c2a181510e89078600a893483331b0c1f480b3105a20dc36c8561056102ce1f48a0f0f121e4c5a9842d14222adc43388630166033c016819905ae078463f46198d5e24622fdc3b9137d15f614885ec87470bac364834319a10bbe17586c310121042174c7830e9503f60a0891d17da0bac022893913820ba403681d501f90ba65f682eb138221b44c082ef0a7624ec2ce89ca81fb0e441db80fd12a62d2c3648f2c8283266c1d1806d008a24e448e814106820e4417489d7066e36dc0f9857c85d301bc0228939123a1b944e083910cd20ba42fd8c4f04d20c8c52645fb80de011449c834107222d2c06e80e502021f741a98ae9140e0ca441385fa87470e441d141418722019c0a083a383aa270407e82e39696266a0a0c045127224741d1870713ae0b8c4ec82eb00da14bc30c895314023b5c2d8853b01ca050230cc99b0746011449c891d13821c1c4eb86190282039408080f310e61f7449d81c3139505060378391169605042238c4f022a2054119824f0576289c68b461980da0e8c48e82e313b21c1c4eb82eb072216c430c86c101ca20445a58a29189e3cd41fa42e98ba201bc1c8861901ca31e44088a2900ce0514174865e8c3324742d8804510e624e2110c06f008a24e41c883371bea17646db8ae9046607cc110891d09522adc020877f078f05043c584d2844301bc11087dd01e23b4a138c04511c22044514881b0ede186455e8a010a4e01b44e083c704e1186617586b50d72247403389cb1e8624e2002c5f1000918464cd895513950016436898113b200145038bf70a8e2472002c7a7104e0012303c22d058e35b416845e381be0ca4163451d9cca01b226ac67f0cf6125a12bc01300d902d65dc8257024602d20c9c19300d90ece42382ff0f8d0d8e099897e82770e341d940b9817204ea1abc50d075107f627c8ee283ef186426a89e280eb1474356836312ca147474183570a3a17142de85b100ce1b0c1318919132e271403a800f03ee24d44df848512d629a43088b3907b60fc44a78621191a0ea4036850d03fa09a20fbc1f7137d01d61318075126a225c2a4cab3137d0d5e357851c80eb0d8403a421386ae2e5c1ed82128a3b170c131851d097a151e35889c08a3b170c4e580670b8614744ec86c313361ad42de85b1090a226c3038547156608cc2888837127204543c98bc28a8f2964033451d8b8617c21b1c0670b8616f42f1851d098e0fa42a385491382266c4aa8e17022a15341b1878f106a0ac432745478b86151a29bc53700d9178e03385c30bc6151e2a389ca8be31aa44e045e38b7a170c2a4899b1566226a2a4c0670a8f1ab42138d888a3b019c2e1842712721ab46c4422b8c2e0ca45c082c68133244c115809885bb05a42a4422b8682147416e4099922618a444989970132281c41382e90d6608aa174c1d505d108ae44988d7072218a44cb8099140e209c3bf878b1b9601b44cc83c70bc6364a04cc34106a228444b9885f013225241158547104108ae4b9885f012e1c3a04cc0990d5a0d041b082eb133617c43b583308133143444983610c5e284407287c5013207543ba409991260d841a0835103e614342d882eb0d5a266c2f8833104560e4404c83b08c5f1ab42d8899b0a760cc419b839100e518a642f89730c5224bc1a082eb024e0b72178c34105e228d2314cb41102228a440d878912e6217c3148949012e0b7616e899a8c53224c57389988be325cc42f899b1a82049a2eec5bf14b515762da85bd11c114ce1c3872881ab03544b245178316237227bc39106461122272c2eb0d7a242223bc783043a0b1a043c08708ed13064848471124512861758ce68933016c4684461825a2422215c21d0ebd0426084806c87db0ec41d643d5972e237a107c54d1c2e237a105ca290a56369454c860b07023bd436b853104161a7410743179e860c5a1dcc06f0bb218ac24285391e8e382a18bcd77062d04ae03480dd0255)) (q (ReplayFast.packedGroup 6 0x3540e5834907ba007c48c81b10b72271401589c71456065c04187a30f4a1e543c0820681071b241ee83490c6e35546e9839d105a0a843d440238d6e16f41828abe8027004c00fc6af003d004e00f8013138a1a9c043893500a631e44088a291036283c2dc880f054e25e443289c7189235bc6c88d4f01d5004e0418919010e24d400f846700ce030446e80130046188c196813907821de43a5881e8047007c48c80830d4e004c0438935138e030446e805308ce019c4bc8865137e225c532808f0046007c48c8087126a030446e85d50c42265a011c15b0baa24d401184b904fe09f40318135103e3ac414b801a80471754011823304fe07c4031881e811f1e343c58a290f4636442cb402390c60aec1ed811502de3ac47704013912e265c4df8083003e119c033801314ca008c46e82231755020e043893512320d04233806700a61adc00f857f12f2219403681c7011e237407a881b105a31e436089c5112e16c44df89970106056c04881f30446085455b8cb5103e281c1858c090f4e15542ac8cdd0ef6271c0fb87031716314a048c06f08ce019c03681c7010e24d4029801f0c4236dc13f823309721f9c1ed816f0cb2194c0af826110b6003c758809106c505be76f861310b5057e32c8653014e216c0908eb082b70c945a78339083215640f086850df9020e043893500a61adc07a881b112e21944bc891900da071c04788dd132e01bc36085b118f22714416801f0b96188c19686270c42326411984b90fce0b2416583c3011a271c05480bb0ef6020c21940f590ca25e40298087126a246403681c7011e237400f8a0f0f1239a466e8d4f14222adc17d83e5112e039c07481f302b603d42dc89c50ac6265c3118757015201bc425862709720b2a0adce0f0aed03d604389351bee203c3f5891900da1e2455b8a1101d2039c5078cdd1cd221944bc8053038e023c35b801f0afe1c4c2bd823d0b3218ec74188190fae204451483db038e021c49a846700ce25e4432852f0ef602dc6328572811f16f447c8df707ce0f94264881a810f014c35b801f08ce019c4bc8865084e0d8404788dd0b7a03d40ad839b082a1abc48c80870d8201b40af881b10220f0c50787890e4e28a40b789c6810f1abc20a8139010e0f046f4839917c105be6c88d83006214bc0e38e6919ba1a0436e82ff03ce06741fe415b80a6023c46e85bd0d6e007c4bc8865084e253c06a815b138e1c443608a010cd2203c40d88110f2a1e2451483eb0c31056e353801e81eb023c46e801f0d5e008e18280530b7a1adc4bc886512321b0455f881b038e1e243b78a45068a008a060c0530b7a1adc4bc88650d8223e4737836f10e6203c40d83e707ca033c3c587890ede395c2b7815a816b0f040364053932e007c23380671b6202d4036801f132e014c353846700ce109c334889700261c4406a40b5816a27144cb801f0d5e246435389c712f2219401880f4810f105409c83c1010e350c2d34087882a04e41e087910ee2179c6a1885b103e127404380c10ce1014e4cb801f00a603d646e8897137e2d5467781c302dd020e1a082eb0f461e943c587811bc22e22029c01f0d5e246435389c708ce019c33e8db08027014c0098139103d00c652482450f49007e04189c51382007c233806712f2219407a85b514fa18cc408850500621c0c4e340f58106271405ac46700ce19544df83bf132d023e00a8896806328a454c860b17222dbc1c08d91041600c41204083803e27042138669008e141438889c1003e381c023c5bf05d608bc360401f9382109c02388dd003e2714041806d011e271c62287110a09023e46e8313112e119c03383d7016a004c09c881f1bd2023c042818b1906150442d80f50c3a1c8c40b8da883170a3427140f58e1a216c496861d0c5a28bc49a40b591ba253c70382eb177a39fa041c04711ba007c4e28313197e020c0e386ab1bde2afa041c01f138a011c46e89c1112e119c033897910ca271c1798c451c52246449a83830106253c1dd84151b8a1ccc3cd881e810728144168a0f137e340c686401f808e237465f89c108ce019c00f806d010624642828703138e04c450780f519ba07b41ed80b48263206c41684e90d8103d629781c712f2283c393831119ba0f6c398814718f605cc0148079104e29746fb80b581ea24d203cc52b159a397403c408390ca0bac02cc20306e9007e02388dd197e270444b846700ce25e4432816900b202d400981390106207c1758203003e1b0440d8789020b0d6410c8350816b119c033897910ca109c4a780d50e06271c1518935016a24641758ad91cfd02d607d83a507061e6c05a8bb7103e074c7784059808e23744e0889708ce019c4bc88651b52206c4088a0f145201642828703138e020c4a780d3940a18242fb8cd509461f22041c5050e0624641d280fb002604e4082881f15ba106402f8085044a1cec3a2847a80b336a440d878908ce019c1018e7f01a6253c4e3801302720f0438185eb103e062c6d184150d05011e4e0889712f221942fd85b50aea020c02c89c5065a005449a8df710222a64098838f123206c44a781a502720f0440f8de900c60874042874b1ac2011a0d2c97910ca06c44a78df7102228a4233806700da159c4e382931cde1c0c1e683c307b607cc37182d1189a13642a24131938a020c0d282110261) (q (ReplayFast.packedGroup 6 0xc1c20bc0a700fe25fc4cd440f8ada309a182c0b502a20eaa046c0b70392153427f8573016a149c139899b13961ccc234806f1b36176416586f11561008603f80a68007283c64383050ede000c5ee8020807b0b34164803d011906e608f81b8879713e4348437b85420cca1a5c03305d10d1635c82b9802a24fa0f6c0fb06bd05b6424890f084e11c415c816d032d01f603e84d7099a3d8c168417f9e1e37cc0bf880303d90bde19d822f08a10ba6124822f066505861758f0b02c10a6614683a883d707ac29c41b7836e313a14ac2eb13b21b040f3887906e225bc104832903e60bac36088a11342098c4b7898d10f2278402283911b6e174449f831913c500fe01f81928013297c3ca83f10011079e0f380d510f226344ec892311420a540ae893f00b2005447340598d6a016214ac9231142109c2e185b50b7e239c4d0834b04fb0ee44e8425b94fa305455988de8497080c1bd41ef8e52272a0f3c6b1002506ce4d089d10b3a22820aec3e90525052e2e789ee82370264497411187e62342086c9ff0d81001649c800512d101c628b89c080cb0bdc1a2828300d200ce17982e9014d00662e7825104f90046007870904920ccc179899305d2029c35483d5132d003e3848ef90b9a0044748800f003218ac61540198d52216a007c011001e3be42e687090032264c36f868c803306cc0388ef9022230aa008cef900ca00cc32b8ef909f2029c27a865100320044354810d0aae26fa086c1b30cae3be401984f9014e13d43288019002201c43548513137d01c60da811a803306cc01986571df213e405384f50ca2003c1e5839d0d520434038801902ba14940da80e280e33be42e68651006613e427a8657014e1a9c354814b10b612cc2d58a93049601c20a5c6a910b626fc09081118aae2b12086c10d022233bc4df4033801e1b7c3538ef90b9a1aa401981e7029500ce3848ef90b9a003c1ce81b303fa103c3548695088610fc32b80a70796079c4df8033093e01c47a28121022204fa019c46d09ba00cc24d41b38dc2003e77c800f00cb1214615400f80ca12bc3548ef90e121a9c2e686ab0b56169432b82991b2a07bc1c8825b001e11fc26a81fd0dc6029c28f814b0d0e02940d98ac5137d07be77c85cd0b4a195c6ca8c4f00ca12bc38486a70d52114c343814b892e379424f40a58896113c627839480cb3be42e68709014a0194006829516ae006427a86251d2207f4371840f0cae134424d807109be096c2d540a58d523be438486a70b9a105c0a589ef003613d4312840f0d2a1aac28d8299014a393c1a08934814b13947278bf906a21e0440880a50d81052e2e681ef0b46052c748801a882f3be42e685a51df217343848651003618945ff86e2852b1aa477c81e7890a26fa032c6a91df2173420b829513de004477c84f50b9a1c2431286e30d161aa444b806503cd0a6638484df1b290a562e68709083213e427a80110ca218540a582950d1a0bb414c851a883317343848b5900221894236868b0b46125a20bc6a9103d0d964aa83651c2d10561c881d508a5104e03682d11bbe059a207c5cf17190f562e68f2e814b16c405283d4881b09242d4440b80fe063a202c54d022a2b121fec07f03250fce1ec896f090e31f4175895d10aa170c2c943eb8b8631545a043d98d5204e21ebc23d06650ebe05a828f035e05641d743d18a220d960da8364879305543a943c382b2063202ac1f304121d6c3c1824f00a90876108821d100d06e6209815103710f065a78e48877709d419942bd84ea029a04bc81b10221e24514809683b7334415e416982d2076a0c4c16907b104460b48110811b05a4046410d82d20432036c18900d9063e0c7806c831b063403643a5874a01b20e6c1cd00d9073e0e7806c80ff01fc0364185830a01b20c3c18700d90216042806c81f303e40364107820e01b20ebc1d700d9074e0e9806c83ab075403643b78a7e01b21d9c3b700d90e761e8806c87370f2403640ef81de01b207bc0f700d903ee07d806c8117022c03643998a7a01b20acc15900d905ee0bd806c83030604036415382a601b20a8c15100d905e60bc806c82ab055403643818dca1c2a1b2c6e50abd0d8e372855a868b1b94333433d8dca198a033c70100cd0ce637e806686671bec03343178dfe019a188c65b00cd0c1e20b80668607106403342f3881e019a174c40d00cd0b6e20d806685af107403342cb8aaa019a15dc55900cd0ab632e8066854f101403342a18816019a14bc6f500cd09d632c806684af194c03342498caa019a120c6f300cd08f620a8066845f1c1c03342278e0a019a112c2030da9049e35a8126844719bc19e421989621eb210ac2db060d082e2e2859080570d2401542078d6e316a0fbc45719d107c61c1831683db170431f41e7899a15e20f0c51b08f1070e36186ea80eb2c7403a41a58d6e2bb20c5c21b0bc5060e2de82ac814b029403a416f954a060a0afc50d066504961c3812482b7037c3cb414b8c2a32ea09cc01312c9001e1a18a0f0f120c0c1a983510e861d740168006826b236442340f585220eb2060cacd1a9e0302075c9d70a76052a06ac6a90025030672e8d910765024636786b51a260fcc375408781d2039c5054053809a013c15d884c80570f741b2401f96e20d9416b84368027109c432897900a6021c49a8013129e) (ReplayFast.packedGroup 6 0x244eb822f007223841c8833708a2015e54080328073151c48e82eb17ee1dfc3c0899b0f1620443608da9098e272c26989548013151c48e85f113b219a433e80fd11c1001e2a3891d0012226c2f889d905d6260443680070072066449c89cb002a048c5cc850f11c2060c2a686c11656203c4088a5f145238846138d910bc100e644d80391272124c3348547123a17c44ec82eb130221b42a583130946319c4088b2b157e28a430185f3039236444fe40398cd217c44ec86c30a8e2474009889b130221b40ae821f18ce11d429d40078012226c009823f02be254c003827103de002444d803903a60734053801302be254c003827105b6275c13a81c10be22764364823f02660e2428388e106fa019c176825913960dac5cc82cb0bde12242f68c8e800f002444d8013047e001c06b81ee8073057c4a980091136004c11f803900ae07bc13840578072002444d8013047e07bc003403982be254c004889b002608fc06b89d704e207040ed89cb02462e6428782bb0072141c09e832107a6132c1be84910912015c124868e8073048c5cc8507027a124401c41db8012226c0af895301ae09c44eb82d705b60c8420b41c18012004c1cc81da81af17c44ec815f12a61b242a3891d0012226c175898110da19a4003838911c2152c18984a318ce20445018abf145217cc0e48238800f057c4a980090a8e24742f889d9130221b449c840f07ba035c6aa8007085a20b40e042718be227644c0886d1272103c0cb41db93ae17c44ec815f12a600242a38013123a226c175898110da149c29b8abd1d8a209c52e89cb13361b043158da90aba065c243415f913602d40af81d3039a10aa0afc3af016a002444d8013047e127c21b85371d8a0a440af89d7031f095c24a85ec82bf057c05a800900260ebc24f8537113608fc21b8ec5020e24e421385f10cd21c440ed818f0666238431d84ed0621076e2a3891d11360f6c181830709460514053806911c1057e05a80090a8e004c1d7849f0a6e226c11f84371d8a041c14884270726057c196818f092a0c0c18380210599057e004854700260ebc24f8537016a226c11f84371d8a0a44213839302be063e7628291016a1bc41d687dd02a2060423b415f9272151c48e889b130221b41ed8303060e0a4c053853b127601a42ce837f0279041e11e868281ef02d41d540f5816a05640a88543014e0a3434b400992d2076c4e08009047e226a004c5f113b225a407a80f712a6041c29380090702146c2a3891d03c6064c0c6807f028e057c49c8aeb08920e1c44d415f86861b0c17583f1073e15843ac8832820f17c44ec8547123a260443686351272226c4e58387031d03de4b481db001203d44e085f10702057c07b8107075e1f720afc9c112d2078c21b815f0a6e0f0a0afc51b03c63b141488495035e0b3420c807f07d900264b481db02be254c44d85f113b2151c48e834301ea25a40f1814111c20024547855d00e900262a385f113b224740a088e106860bac4c0886d04e2137c49c828b0c7a002440780750d81057e44d896902be078c2ef8391127223841ad80f5139627044b48547123a0f6c24b88f90a6e0d944cd40f592d2076c4b480f5045e27042a3891d06ae0d4c4a98343151e319c29d893b113611d64e5859d11c10d4e4e0896903c60a9c399849d06a50d5e4b480f5045e078c072835312a6226c138c5f113b2151c48e86c90686275c175898110da05044708c6719d609c4501880f1036204449c86030be61e2451481cb06a2364401681f508e90d4e4b481e3138210dc1538733093e14dc762829106ad03d64b480f503b7075444d40f5913617c44ec8547123a03d44a986c9068625a40f182eb10da05044708353089e113428d838713ae319c49c8ceb10e61da40e5880f103620442f986030f1228a41a88d91005a07d40ed43538be227644e089690a8e24744a981e30282238411f83db054200cc1a9893900fe149c29b8b5100da2dfc30840f592d2078c153873301ea126e0eb81cf08570a6405340f5938225a40f1844f01ea127a1adc9c112d2078c0ea842b089e03d629b83990d7e3b140a880f4856712141ad8bff0a850a3e03f819300da05640aa85430d2e01f424d418f8be227642a3891d130221b476b863501ca301449c40f983aa078c22486bf02a20eb414782b300da063c07c80ef0b3d126e147859e8857078c39981d5093610aa252c44d05e61afa251ce9d19d5127e215849d81ee041c3ee449783c6125c1d8449b931e03e43ee442b816a06340c9815508550d4e1ed85f113b2151c48e86c90686078c019807f0816064c0a380e5073e317c1a9449780fe102c0c9815902aa041c0d787dc892700544704487802a24e223fcae7139506461c881d5031a054454d819088f70a9c28e4479854e0cca236cc790b3a266a234c9931a79119e08f8e52888708bc1c6839b03aa113422982f3132510fe31d84ed049110de1cc808b032510ae04287dc84271734109441d973a05440534075830601d216ac4a5039e075c35f82d48837075c053440f9272260443681cb04cd0c16181830485330c1c14c41c18ada36440e082fb130221b436c86dd0d921b143328953081e1834376440f93ae17bc0e38981016a103c3e1873309760eac20cc0b502b2055476287dd05220214166440f838e226c0dd840f0606))))) (q (q (q (ReplayFast.packedGroup 6 0x17e104860b00bd00e646988410072065c03cc8cf11ae08fc0c18ed9018d017e1a083510b16281c231882704e61b7201cc2eb0b7e3c3c2ee87ed0526206c40886c70d8a14b41f38a0f145204d2015c0b5047e08f43418183086e236a014c13900521ac443c800312460bac125402982721ac40c38139000600e401580030b86012448788490182041c40d8811141e1c9c514802900be034c48540298a5e071c66e852b1e6610cc6c18e5d05fe1f1c0ce8c7b02e600a403c41079b521b044898ab30d3503060ff8b37164101d6559891280bf08fc11e8dd10306041c1d5843702b2245a024c5c305d6080c360884f103620442fb86090f122a645148a3906b237046c88347162200bc22b87a10a5e095201cc5c309420e4c3608049007200ae01588868093206c3c48049022605b44854049921239fc49340398072170c25086c110223ce40c180488073170c25086c1102228a440d8789141e203c3c5852f005a337479980391b0614ac5888a3900ea0f946ff4049847e170c25086c110223ce405a83af1452206c50780c7015201fc0368155028a017c02484550182202a0c3c1390932061c4b741bb8706040c24741998b86257442a808f1219061e46880030b86257442a808f199d060e0e980c6816302c4137417b855a0cca0b4c0030b7e14620afc7211215057603f840b10ae064a095c3910255050621382a70542354c25085dd010104f618883328267044c48c411f870e0b5207ec5bf080617743f684630d3e149c28380e5151d03ae31d806681af09242e78692818f02d4182842a817b086c1c780a3874a07b204fc855011a2432047c2eb010502362fe85bf074207ec10682b4810f1ae41cb40838d8200e440883df145207ec106852b159a282c0438347151d01d635c81bd07ce0e9a01cc5310c120432016c909109a24ac62a402b8b860bac10186c110720dc2010c3af02aa2012002c305053200840c940039136000c2f889d90a8e001401c899b01fa08844e540038006001401580831271000e01680050be227642a380031136050401c80fd031208bc1538b61149600c405340398a8e17c44ec891d0006001444d81410a5e0bac194850d12a6280402e85b103e627844cd402d800a226c00a8547123a25a444d886d130217c44ec8003133600140378263127200b44eb85d90072023c4e5808d140e284455b80e501ce03a403a80ea811b1e9c4138e6919ba0c2c3bd407586820bac0f981f90e2a1d1c08b8233050209fc099832509fa143a01cc9390a8e247403a8a1100722ada03ac5f112d2276401689d71396000c515895310da2604009889b000a098c3c38a070fae1e9c4138cdd1cd21dec1ed80a9011a143c0338121057900e62a3891d000603a407380e512d2226c009800510da26042f889d9133624e401689d71396167419685d91456254c037826303e61c4c01c827f03be027c051830704ea05a403382770a1204745a487dc8073098c0f9871304fe077c1304031860e0eea016c0131136001400185f113b226044368bd308da272a002c5f113b2000c47080051b96209c52e8b411b5201d2002c00511c217c44ec80030a8e24744c0886d000e226c4eb822f005a24e426f803108fe0622018c0050be227642a3891d0006226c0168939070e0a844cd898111c221b400389d7045e0bac28d817708a2254c6278a0104ea1574011402d933600144c08547123a17c44ec800311c221b400389d7045e10fc01c851b004623e41ed8332804708bc1ea834a800b23840018547123a17c44ec898110da25a40028dcb018e20b2002c9810a8e247417585f113b2000c470896910da266c4e5889b0a5e00140918b991566143c0c18da90a9a04c4086881110321e2451487d704a61b6427f84bf05a500162a3896910da260448e85f113b22384001803113ae24e4002843f0b6215740c185a4800f33ac1228810800b0bac3608e6f10e60a4c40d802d03ea039c1f383e50e3215ba001c0bd11362704001800503aa0e1c11f813f0246272a001c8e1000600142f889d9000e25a444d89cb13362acc0118da90ada20445148c268007000c05ec0050107005444d40039136000c4b480070be227642a3891d11c219f44eb822f000a0a844e0823f03aa0e1c2288993023e04fa001c0070a8e24745fc88e1000a17c44ec889b0006206c6d4899b1566272a002c89b1382001c49c8005010600ac0ea8391047e0b8a041c03911c100ae2a3891d0be227644c0886d033225a2002c0051135002615383b3075100162a3891d12720d042f889d9000e0bac4c0886d138208fc0048969000a023c47089cb01ae275c4cd85d900de03ac0e68b4f005604540998c308057001c0048969130217c44ec886d1396035c4eb8547123a08fc2ec806f01d607340e980a704ea2d3c0dd808f0a1e14442a682cb027a0a5c0158527030e05ec04185ef0d1e13bc2b983ab0faa28a414f402b8bb208fc2a3891d05d6141c6cd848d191e1a3c2f482f90466091c01587dd12a6055405e40838a8e24742f889d9000e149c1cc818702f61b7403b882d141e020c73a8952827b2d3c2ec868d078217bc277848d04e61b74411857281d7023c1a082eb171204f408a812110ce2d3c1f2827f03e62adc50387a7104e36442ca40d78be227642a3891d05d619a4186859d01d5002611f800703aa) (ReplayFast.packedGroup 6 0xe44022826303aa01843d880cd01a603ec0a240d384be2462066c23f1695018619b822f0bb200a4228405f8156243201cc52f021900a65858282800b00a4694800480530354002c0050052000c066800b01a6017c45080ab0c16018444480390882221a01cc2490072224a030c4711d6a0d044478839140e1eec3d388270a5a14a403087b880bf00a40018005019a002c06980ab00bd024e00a892e80bf004c049805f10f218cc13e89a080bf017c09840d3911a02ac014826312de000c00280cd001624341cb860b0eaa03460b68960819b000c00280cd008e02ac44340cd800a000c0148047012602ae358813881270054260408784660db2041c153031900161ec800480c7259c2ce8960803f0e241288b27043a133a002c0830052000c00288a10272007c15c800b065a22840438063150629f4407878b0b6a002c4508345131a21e41a08e6f10e607cc10681fb01ce1c6c4d0874900de176413f8233022d021e19688a1068a263443c80bd124606cc53e85b5101e39bc439878b03e608340fd874113420b140378de280c726842ce89d0803f228415c898d10f2007c1268a82803f16fc450898d10f202f411f89231cde21cc0d881f3041a07ec4ac8741075e033440e808500c60afa002c0830052000c07e81390126001444985b5003d00e612885ad1131007e0058039113100162da85b100160cb4002801f020e071c0058249065a098c04a80d30bde17dc304868f09de02d4055882d1056283c3eb8cdd1a9e021c21940ab8a5e1ae46c88b110f421ebc3a787cf01561f6c27f85530342353c1f38a628157364451581c70a5e283c3938cdd1a9e10cc3bd80ab02ea05cc068814e81a713141de882d1056283c3eb8cdd1a9e021e1ed82d9010e158a04ac6b11091007e09882eb0a5e002c2da82490b620d841a080950bde17dc30485830d1e2adc277877f0f0e281c3c587d70f4e209c0298d4f1b2202d400f409586c2002c1248263098a0ef4410882d105602d43c58a0f0fae014c66e83db062a021e03380b7010d00162da800b04c602f404a88490c1e243c0cb800512160e6429b8765122d02562da85b1025e160c098832d049204bc2f7868f09de18242fb82eb06c20d0404a8ab71b221dfc3c38a070f161f5c3d380531a9e02d413380d3003f1ebc42387cf003e3a92097c12f02630054096412f865a025450286dd01a7149c06089510072252204ac36105d62084416878b0f12014c5088ab703e608340fd80950e8202d64b9859d12f902561248beb019a0b14119840d06ee09fa049c13900160cb409a8093111e20e404a808f030d02560c38839111e17bc17586c1101e206c40883710f1228a40f987b309561b2405a888a8127002c09a86090bee098c04a809301a6041e358860e81a7071c0988a0f0866337416c87270a5e37dc5158d4f1022206451487d71b22216405b80ab0ae605d40b980d1029e1f4c2a94093838e04c4507843319ba0b643c4852f0016098c17586c1102228a46c88b1106a207cc069809312e6060449540938f42023c3be80930635034e09887890a5e0bac360881114522c441a881f3101e1fac3c9800b065a2dc4047897300de176413f823312fa13cc1dc4095826a17bc19680bd03060bac360880f103620443c48a991452025436980d3000225cc4958389020d00063f5878b05d61ecc3a1800103e61604255805310be34fc267400186a204bc1ac83470001034e3c582eb06822adc5b88cd101a5025609a85ef017a060c17586c1102228a440d8789065a2af4588835103e6025405a8927129206061c480c8812b04d42f780bd03060bac360881b0f1220445148b1106a207cc55e880f0f1608fc1968263012a25cc4a28deb00de176416880c104fe06145c4409585d61b044088a291622203c3c58b7110361e241a881fb041a27dc3d9874105261d8416283e5012a090a09ac18f030e063c09a852f030204320c7c2eb109e1b040868a03041a204429685290d3a1b140fb8cb683072124307890f0546242c00283990a6e245c12b857c816b02d4168807f018d001611f890b016a001200fc429003d03f604180290006060c09c80fd030f1ac4443418381fa16fc09c81350a5e1fb40c0c6b70d7200542db859d125d04d605e823f121e21243078913054601bc48580c11ba20ebc1cc8537122e140c1e48753096a060431740fd85d603f400940878a9a13fa041c029000604e4358896f121a020c005808712ba215404785b10b6a09244b08a1712cd021e041800b121a223409c8135010d041e03785d91b6e20ec1398ae918e1021e1318087020e1b044b085b502db0ee44b34135801603041cc853712c61be40c74107902228a440d8789101e25bc4ae88551e3e250a069c4ab0f65030605a823f0009020e09c896f013e223411f85fd0b7e098c0438f0f10222a645148a05128602d40c180c7000a10dc195807f0a4e14dc37c8d790e6901d634d8075094100e612483be80530f64014402b862215f2002c183000900a609c86b1030e00a4473800311062104469813911960bac01580830b6216d40b4824911ae285c46f402b91960bac01c80c1119e08f401582090c160b046e6825b10222f1c60540c185d6210446986c911ae096c407881b10221e245148a130f6612ac502402b847a02d428e802a8073232c46683930072)) (q (ReplayFast.packedGroup 6 0xf8201cc0710d522284013800503c601c4354892305d6000c0ea823f00ae239c2e18c1510361dbc01c893f05420dca01cc0710d5200140138923000600e44d0823f00ae239c1758c1510361dbc4088a99040608bc4f1854f0b86203c3c581d5023208cc4e88e17090a09042d74039800601c43548923000a009c11f805711ce080c2e181d503c60bac4c6887900ce24fc081811f13c63c3c56b880f10221e2c54c808307b600cc431886700fe08d406781930e8214d401788b70071020e11f81e303aa10dc09e844f03ba269c04186be823f00140138071047e015c0ea81e30a36113c019807f032614d430f80388207019c49f85c305d6040c4f1816b1e1d040e0ea81e30a36113c019807f12fe268202bc1d503c60e4402b86ca80e3271c44b89190006047c00280270206089c18f84a1040624d41a08071002227145b28f0e80e300141138070823f001401388dd02070e4411382850e2e076401940238492146c011406783c6047a01dc1e30652105201cc027000a078c15382f300661afc03f8412804f000c033803902da29cc0134039804e19ac0138039000a00ec4498003000a00e40138067026a00ec2e18f39102237dc49780ff133100ee11782490046264c19382f3062e06d427e82bb11320e3409f8103007504d601381350ce904ee11785cd03fa0d2a09ac039000a00440a14067804e019c21140ff8542391206ac0611105019e0138c61000a00e4013806701a70e2c049810301fe14e44df40938ba22d2c6278323036d009e09a80d3000600e400280930b86009c491860b0a5e05b40868921110e12841c380d4804f089c00889210c0237cc401820b0c760dec0138908812704d40698039000a000c46580931246182c29786dd104e297409d84a1008a221a09dc003000a3c3c09d89208127034c01c8005110e232c04489190126244a09ac0d30072001400181351246053c0a9890b054e0ba4490816d8b8607fc6f98425100615ac32241538b86248c30586c91a5e1a64501414f81a604d44918003000a232c0a781531241059648c80cd1225054e0a9888682af073c20d415391960754044804509423c3c4088a2902fa242c15383b309ee112419a841c829f034c01c80050277092419b8023122504d60698005044e041a069c003007204d406985c30582011c4f182491342173450b89d081a7034c09a8039000a000c02387b101ae04ec104852f0f76017418483410259035e12488e713420cdc01140d3826a000c01c800501a6170c16082eb029e035c4f1414f8b860b040a1c9a10492008c19d834a81a7034c09a80030072001409d81690582228209dc24905d20bcc4c980231125034e0018047000a1ec401c824905d20bcc4c9802311ae265c11f80d2826b00e400280110006011c2b2412b91ba011449a40d7804e05fa06ac22f049201841eb818881a700e4002822f0b9e092419b80d702ae008c6d984e68127089c037859d01aa00cc0bd8339189e18a405340398072318404940a18896028422940af876e225a050c1d70065024e01c80030126221c5dd88a0812700e46ca4051845e0a9c1d98031089e0ce40d5841a8073014401c80678d62265a030c0670896074422640518072000c028891300c2268430581a680c3235c48989a11a32024a028cef90073000c028860101420184211803880a300e4002800300a204d435580af13c6182c2978e191a4502be117813b015e04ac49f80d3124d02be117843f015e028209ac039000a1ec4097c22f01fb1ac401d40d38a5e1b6a033c2f308d200ca028c005088619aa01cc061000603f4001800500ce034c01c80511242044e117812a80a307fc35b85b500a2044c08bc87506e9044e117811709be00c40c44051844e0dec2b28275022d00e635b80030b6a014408789230c1600e2057c5ef06660bcc0198993079501460968003022602bc3bf87eb00a1034e00280610f6208bc09580050f6208bc4658003119a346406988e68257045c13a837a822f0e1c1508c4f05ee119c05340af84120d0408980af13161dfc3c284390f161c8c2fc816516d6067c10a406780c2000c03380fd8c02097c46580a183fe26e2033c00503aa018400185b500ce248405082a1070e03f416089e281fb089c1ce844c8143159408b4067800a01840ea822f01420a841c380668143001400180fd022e232c0508922822f16d42ba87b7025a346447389d1047617d43bf8112820f1aa428240fd800a08bc069c6a900e1019e22884671325018607e86b100060014030826301a61ec407e810703e6011435b85b30c0201bc2ba803b14e6219449a89bf0a5e3cd44108827105220ac3c587eb0fca1cfc3eb89f1061e019c043c005008a24d41c883db054e10f421d894f02860b3c1a48115010d041e3008df10fca209c79a8a7281fb000c13180d30f62097c35b800500c203f4586892280cf098c3d8800500de0e44001810700ce08cc1678a9b088e2bd2033c6b70b6615d4103859b0c761204241806704461efc2a6871f037e15ca083c2630f6200141c880030aea0ccc19c863b0576081c54d8233059d03f6001826301a61ec412f810e81ab01140ec812a81a7000c002806f072201142ba8337045e17646fa8db700520a0c11981f3089609d434685ef0b6a1adc63b87e10fd6166c240835d00de2b54254406180de) (q (ReplayFast.packedGroup 6 0x1ec41048057137217bc450839d0e1202bc371405782c6001201ac0350f62001401c81d5001e239c1c889d1138e08fc02ac9b1185d00e600281e701a2234201ac7b1005600d43db80030b6a001435a86c11d02206a01ac1d5008a0e1c473839d0e121caa016c93f073a0202015c00503ce34a44b74027889e0eac0a88992801314dc291818c800b00140138009000600e4015802d18c2037c1c6802f0cd6056c1c685c30a5e037c01a86b9084a28040f9835f0d6203c44a7881f054e1cca01ac6b1137e03fc49a402f845e0182016c00918c2009c0048005005a109c1fb802b007201545e788210f161ac40028009004e037c0ad802f0d720d3c282899711ba01bc0698329043600d430b80870892207c1238c4e80ab037c358811f0106253a017c6b1025500b621383f701be08bc02b80d4805700b4015800918c20014013800901be000c01c838d02b603ec05181d503e6085c09f84250a4e1ac40c680e1103d00b60048005025e19aa015c02700120014010c0211106225c0848738804302f4211401d82f20eb2004c039004e00140018009004200ac443802f124200b42e1826300aa242c153850d0e6600742e1852f084a08142fe86d109421b044088817153228a439f8c811e6602ec17e40558bfa1b24500861b00e900be01685c3045e05dc0af8bcf104e29746fb890912360a845ca402d805a07540f185270196246403f823f0066063422486bf035a04fa016c02d1242078c36887ed0d721a6c2508141172900ae2e182eb04061b0440d88110f1228a4015852f129500ae10185c305d61b0440d8789142600ac44580c1065e031a016c1e3045e146c050402b8406170c17586c110361e24509881114522a64368802b0bfa10945ea8cc11902161c29686a306aa00bc0fb402b83c601c411781d5084e255c153868901f21124040823f00f60784011843700560272010c0090006170c01c8263004e00140108887111e20e461d839505d6023c15086c103c6206c3c48a1311160ebc11880c701ae0554197807f03ae12b403e889708d6064a010c0090006170c01c86d1004e00141c384a10d82206c40888170f122a64514873f004214bc0168a011e66057c153850d0e66015403c89210bfa109417e8c81040a02ee48c80bb08c607dc28384bb09e20b74339851f01d502ee0798101100901e6153822f087e0cca02ac2031295008600180390012170c002838709421b044088a29101e1e2c01381e303aa01e4424890f121202ec49085fd1902015410287ed0a4e14b40658919010a08fc0c681470042242c364834907de0a944088a9919c6203c3ca85851a1e1a844dd87af0e5e1e843fa87430eee0c740768289060233dc06d40558b861b0440885fd153201545ea846304e62462065c527032608fc48c40bb80f200140ea802703c6146c117844f006601fc4bf891280f3000c01c80090b8600141c384a10d8220445148a9910361e2410180790bfa2f542128cc10b12161c640852d0d461cbc1aa87b5005e119204ec537136901e600180090b8600141c384a10d82080c40d87890f6e0d4202aca2916f9008e2e1816a801300e401380050006002429780790046221c02e87b11072223c04e8892804700e4013800500060154465802302be0a9c28680ce804700e40018005004e015446580230f6217f40b480450942242419488490a5e109c3648bcf1042209c415891912261fac3f287d7123601bc2ce85751a5a27c40f982cf0466166c2cc84810446142c5da854d029a15ca011c0450652109c1178061122601bc2ec8df51b6e008c14182f5058604da02ac52f00ba1ec402a88d31082235c04ec0230b6a023a02ec2eb0fd90156175852f045e05dc0af80550b6a280202ac05500b901e601c8009000a000c05d8079110e223c41c808e80f30e4404488d31082023a004c039004e00140018009013a08bc3d88079110e220c19480c10206222a060c1e3054e030422440798f62046408181d503c6047c03c81d503c6032a08fc8dd129e0a9c365411983aa078c465891901971b2c11f80cd006610dc27d807f0195040e36482eb0bb9002601c8005004e078c00180bb0012225c443888f10720bac360880f103620443c48a29017e3c7c44580c1086e040a06bc3ab0752056406b4103854e078c23d83a901af0a446b340c183c6126a05fc0e5146a11aa004c039004e0014001839101120e1c46e82eb0d82206c4088789145202fc46a8a05119e07540f1823f086e030429b88db0522002205fc1d503c608bc28d844f006601fc4bf83308177009c00280030b6a05a401188930722235a04ec1e300e202841948882807329cc01c407181420754252405784360ca41c580df0ee6114c153803302de02ec05f818b0bd208aa01cc00300e21aa402b8038803b007436640579246080c2e182eb10f20dd201cc005004e01c43548003114200e40f988e711420ca402b80c9134101561c885cf00aa02741a540c98ba2278202bc92311ce22841c881f3008a24fc19485b513420bac03780c904f6278c1198f0f10e6203c07283c6807301c43548923000a239c01c800305d6009c02b822f13c63c3c40d87891426130c0af82a7019f1b2c041c299189d015e473804507220ca4175842702ee256450987850f0228544088f0f0f62035c63b85ef134201bc6fa81370bb2) (ReplayFast.packedGroup 6 0x20341bc80e1081501ce450800f0006170c03980e5021211ac592888680e7001435a8839001e078c00186b1110e305404b888b07fe1a0c051805480e3003c0f1800500ce07541c38045047e1b3435883810a3611242038aeb081201fc0c9806d0a6e2dfc0b38bb91bbe0a72021c009001e078c002889700ce07541c3801b8702146c2248aeb00fe25fc4cb400980121aa4004801102d2001435a800f03c6225c49a81d5137e00ec48c801b0d82237440786cb0f160f6c43182330086265a01dc6d114e5006e00189350f32206c3c4880f137e225c3b680e5132e07540078005090a01c44a783af007a0322004c01b0012210443288390056217a004c005001e006c010803b112e22844448883110e0024072846b017e052476b40099132225c004889280ab01f421b80910319002600781e3000a00242e881cf03ae09745cb403b800a003c00d81e3084e00ec025c0810096233201dc04d047e07540078021000a0154039843513a20e4401d4055809a08fc0ea800f000a232c044891b007700ec02a838080e7013403988df00562662039c00f03aa078c11f8437000a002401f85270a6e00f431a8077009e1ec43b288cf02960e441278c2e809f001400185bf02510136007800511ba004c025c03b0cd20e0200dc0030b86006c026804b009e21944268a710129006e00d88971142061c00286b50006305440d87891112225c2e18263001e0d3c04b808b017e0e54445889f0a361d9403e80730147075c065409182b2359a039c1e300e6112203ec3990a6e359a00dc005001e078c0ea801b138e274411f807c8037075400185c3001e078c2138005003624d40408937047e17f40048c3d0a4e00fa00dc1d5001e078c002801b047e024435889130012246a048ccab0005022e1a080031022001436185fd0449006e00180050f32206c3b7880f14be1e543c586c303aa170c35a800f03c6022c48c850500f60e341c080a30cd2146c00d81f30892253c1ed80911a020314589408b80061e6440d8789069e04ca00dc00f03c6146c3b2828f076203340c9818d0192022c0ac801a819b003c14780f501ed0316157819b018a179467f40419196246c020891280eb003c00182fb0d7e01d46ba40cb83c60fd420e40c98272078c0c9818d010a055440f40c5801e00145168d011a2a33fa060c329019102ee03f8aea815f0ebc0c98507031a02140aa845e8143000c00286b51e1e205c39f880f14be1fac2df85fd0d86003c2ba8641193e068c661407387fa0ec2009c7b1001e04e446e80350256004c48c873d132d004e4cb81390722003c28d80050026000c2ec806f00e63cec574881f04d2075406e40938b6a2c1a01ac7b1001e271c09c88dd006a225a01ecc0107a2142a01ac51b07220f3c1e685a10e1237b410c803b0e2e0a140ec81a90079003e0028035001e19a40b480030c022caa023c59d123500ae1c8802a808717445cb4035806a003c00286690d560e0407e4035801e000c02180350d52248a021c0471231010653f8b550a72010c04940358006011c007402b83aa0332007c02b0cd6003a015c00f0056010401a80ab000a372c4138a5d0d62027600286b5112e32fc4cb8df7137e07c449a40358156000c0028dcb104e1f9430586b1066e000c44b89970bb227840f98c7701a500ae00786b1001e0104015803500f60e6c2138cbf112e0e3404e8ecf0101027600180050d86182c3b440358d620e6c03d8bcb0716225c78b81d5006a26fa03dc0fb0212225a038ca5f0f1629ac2028b12808329cc007403986c2084a01ac11d027d00ae055800f801e2484015888700060014561882714ba1ad4489807b018a20c460a85b1097a0224020402b801e043c491400f800a00ac001800f0d8600d401c87b080830cdc049806f13c201042544039800608240028dcb105a1e2455b882714ba1ad436180351ae204b401c816300e2220a01cc015005b096c46b400f885e00e4007802c8073000c10480050d6a05a408b400f800a000c10486b5001e1b0440d878914820d04360881b0f120d64072812d0a6621a41ba400f800a000c2d885b50b86003c4d088e700de0cdc1c88093095201046db402d800a079c00182090d6a25b442a8375000616d42e18038805700ac0168886810f38bc0ab402d805600b403d80050006182c35a8919047e021c0ff85c3182a30f44088527153225342c6408783aa232c0448164810711f4218407b800a1b0c001860b0da21ad42608a03110e005425e402d8056248400281e712462434384810680570014001802b0d8600b401ac5c31aa100b6002802b00062b0c104882d0f122adc6b887b1006a00b4441888900e32e844494035800a058c016c00500062b0c413860b04121f943a8882d0f122adc28a81e5025a041400a8840805700d4016889f005a015c0158071000900b600286b50006305440d878916f2079c016807b13c6255c1ce808305360202041c003000a1ad460a881b0f122fda03dc02d03aa00ac00180050d6a305440d878916f2082403d800f0f6e25641aa83b301ca27444e3807d934200261b280091c2d00b600281e707e500ae2178003000a1ad460a881b0f122de40f38023005600b403d829b12ad01ee030895915ce274203ac233024901861ce870909bd00d60308035000a1ec402b8071801e2282030c003006a)))) (q (q (ReplayFast.packedGroup 6 0x46c0f980c0803b16741a780050132268200bcccf0d52002400286b50002003c0018a830a5e013c3588913123621244848921002e098c2e18c15140230f4407881b1032057c2fb86090f161fac52f876f0fae143400c8c9d173e08ec31c84830c9215443df83f90e3e07142b980b70161005e00780010a5e013c35889210a36244c00286b50006022402088cb002e01bc2ec8a0105060fd40af4019800a1ad401c4017800616d40204009912e107c0048d95000a00040018899114220e444983eb011e024c4414009800a058c20f86a9069e001435a800100062224450883906821b0c0478899082202642d885b514be2962000c00500060024000845b08ba25740f380170032243c02482ef11a60d040984019801202aa000c00902721aa400e8009000a000c006800100422cbc0248163104e297401b40178012015a000c009001a00740028003004200ac0b180010b6a005a000c0030092001400481630d861ad4360880f103620443c48a991452309c00c80011081005e0018049000a00dc336801707b6136c420403786c2001435a8003026200b200bc003009218242fb85fd000a203c408866d14be28a41ed809b184e02a454a801680570074004805b06c200141cb816280430024006801d000a1ad409c8003005615d42da86c1101e058c3f58a5f0d62246c0918b99004212041ed8bc50b3500ae0048005003a04e40b180258d622c82010c0050562246c2a68c06803b002409c86a90042000c00e85b50aea002400680050d6a04e43608c3d02c609cc6c288108043000c00e85b50aea002400680050d6a04e42fb86090042016c60a880f0fd634fc02c8e7d0fd6001400183e9193a18e42a8402180120034001801d0b6a001435a8037000a00240b1800d000617f43d885ef003a26ac35a800f0042009405e832d14fa242440783e914be070c31d868d0bb2244a012c00900bd00760028009001a000c00e85c31656002400e805b001a000c09c80491cfa000c30485f70bfa001435a85c30d82206c3b7880f14be1e2c40883e9128e070c1578d110f821cbc154823705be0d3401281e8803b00240068005027200ac0b1801d007a00ec031403d91a223344208b2f016620b201dc005165e2084416878b00a602cc098402b8012003400286b502c6007401580378d82203c40d88110f161e2454c8a2900a60064613402b801a000c2fe87b10bde00142c1802b11a223341f48ab718e6237a015c00d000a26ac00787630c760344015892f077224da015c6b507d22adc41781c2803b0074010c009152204e200ec0090272003c05e80471225003600281e712dd002600489790d5200244bc845700062634358890f003a0034469820303490036004800d008a223a00ec00912f226340068071111d003600286c30006002400e88d3003616d4006833f16cd00360018009000a1b0c00e88d3003616d435a85ef0bfa1ec40068cdb101e2d02006c009003a234c4bc800f03c60034447823f0105007649580050d6a000c4bc845d08b61e64407880906821ac4487401b92f202d444740198a5a14a400286c3000617dc1f1872e802f14b429480050d861ad400185fd0bee34ac10788d6801b078c0e781d70d7e0ec4053828d003a0b32004c009003200346ca8361000a1aec00781e303aa0e1c355852100c2011435489190b762714095894f0d9e1b042b4881b07b61dbc03a8448801b006400280090006003c0f1800d112e20e445080730b6a1ac44418887070a0b541c080170686049a00bc38503c6222c235803d010e0152006c019001e078c002806703aa0e1c0228689003608fc1c086b10a3611242038aeb081201fc0c9806d0a6e059c00680170c0d006e007801903aa019c1c3800503c6006a00cc0191b2a002400180190b6a001435d84270d52219449a803b12321b0401183190025006600280090d76000c2ba800f03c6109c00c802b107222842da80370042220c44383290d82028404b8811113e222c2358a99007a01540e781d7014e0ec414683ad02f21cd201ec32903c6125414882cd00fe042a01bc02b001200644508043030d00ae0048019000a1aec00781e30006075411f85b5009a0084025802b006e0d0447386c107221b2c40783db141a04fa015c23f03aa003c0f180051196246c0158489007a00fa025c00f03c6109c0258004806f001436180030b6a003c0ea81e3047e1aec2ba842706821b04407881b0f161e5452f88090f12014c17880a10f6200dc01f823f03aa078c01580af119d00de007851b0006001436088111452203c52f878b03aa078c11f84370a4e14dc61e8f330bde182401b86cb07b60d9c15780d90a0100de00788cf006e236a026c0090032000c026893f0d621e640118922809b00240018043056e1e640e5880f0fd6327424086b1047e075400781e3000a246c485803d015d010e00286bb001e078c2138003040630544dc80230bfa020201bc291035e0b2439b80850459006600781e3000a000c44b893503aa01343cc82010046072c4e28919129e146c03d838d01f20a3c1d84009801e078c0018009003200446ca81d5070e1aac02286a9123223744e282eb182a206c3b780750892101c20489bf050e265a00cc009001e078c002804300e201cc4418329070a094416a8381126600641738279006e084403e8aeb087a) (ReplayFast.packedGroup 6 0x740618275189d005e004899f0002002c0ea8009003a005c09688d70396252200ec001045e00241c88011066e1144061825700c9006e164828d189d005600a800d000200242448b990012266200cc009008a224a00ac00f0016002400f400d8012224a005c9130013003c00189bf002a00fc001800500021adc006800900d6000421388dd1b5220445148dcb000236a44088a29101e1fac3c586b70b7a280429786d916221a7449a800104762dcc1b4859b05c2067c24183fb0f3e1efa004c0010d6e0034297800900de00ac00c801b001616e4302810c803700041c88045005e0cdc117818900620a0a00cc0010a5e309c4138a5d0722098c63c89190256002c134833704d50036002800d007d005e1d98027005d003600680158006271a006c015001a005c1d98003003a000200bc017001a098c00d80010032000c00ec919129e13845bc4019870e00bc0ea8ae707fe00841b184490372264a00bc001001a098c6d4881b0f1200641d980170cfa1edc5224019800200346d4881b0f12098c21380190037000c00e8918803319a40408bf7008100360068361000604aa006c0010d6e00341d980190f6218142dc801a803300d400c81d500060e440378337004a2ba440f80ef0289003600086b703aa00a43d886050b72003400dc0030f95003600085b90c0a31e4408881714521cfc006800300120e44037801b12f2219414182fb15360654011400d800216e430286b711ba0034139810c80530754014803580062372014c00100320e440378431066e00a200ac00103aa00ac0f18003123223742de80151b521a2440d8811129e1dbc5148343151e00f4072819301760dca00ac0010056000c46e891910ca109c00a8935138a23e41b784ed03960804172819f129e1e7405480ca802b000401581e303aa109c33480130a36006404080150006219448c88dd0b7a23e41b7823b09da36a40e582e5033e18ec40d8819129e1a3c3b787d700f213bc05686e70ae60ebc293881f01de0322013c051045e0a9c22280268047230400040178002242446581cb12150006021803f0002000c2a44015802e00d400a402187fe0ecc28e401d91ba19f44e2401b880213da000c003027200140078003126a000c4e38003132e000400188dd0942006c020801d138a152c407878b0cfa21944bc800703c6008c44b89bf03aa008450b84eb05660ebc15682bb02ba029a00ec003049208bc00e847917ee253c50386c9104e265c36b85ef02750076124801d045e004c28d868c8003000c4df8003112e00044cb401b801e000c09c8005000626fc00d8365006d006e00189bf007e12dc00d80368087000c4cb40378082007e00180368037008c50b8485003e255417a8121067a3ae400d80a6806f00dc4e340418006246201fc003112d00f62938abd129d00ee11f81e306e500e61d18944802300440054037869e0264096400183d6000201ac229000100b62e5800080570ed400040258e4a0002011c5c9000100864fd8000803f25ac000401d8b8e000200dc6ef000100662e98000802f11cc00040158b1e0002009c623000100462ea8000801f1a9c000400d88de0002004c5d700010016357800080071ab4000c001001e000c006800908ae25744bc80050d62243c447804511a6080c0b081a50d990016006800912f2257422e845708b2001435a80031256223c358890f0682004c46980110b6a1b0440787eb19b609946b48ded1311004e2e1879904063a5a008c00d00360022006c0050d6a000c000842703ce058c6e5882714ba003400a8c1500590036006846102e20012006c00503ce27cc00040098002003c0018009001a04e400889350256005c00981610a42271a00bc139008a24645398017129e2b9c4df4017800204e45e7882714ba0272008c00d10ca002400286b50006005c00980110b6a1b040118319006900460068009002e004c4e38341000a04e435a800300222714787881b0f1228e400689bf001223744cb8139001e01bc06084850ba22c8a009c00d10ca00240008005000614bc1f5805d0025005e48c86ab0272003c48c815b071a141400289bf0d6a000400189c7070214bc334851b0026170c5008c3d129e17bc33c881f01e20aac08e80e3087a0ec405c86a4801b00240018017003221540dd890d003a16d435480010006023c006401d8032002400b81bb121a003c088801f12c1006600b80090006000400780450032007401080250a42058446f4025803200842458001000a000c25389d110d20faa010c0050d6a00040018ae702c2108200ec009002e00640018001001e1b3400281610d6a108200cc6b11236009400286b5173201ac2444017802e006400e86a912dd00764b38855069e002400080030332027c047896111a225b42da83b88033005c0968001002e006400286b500063054407878b00a6080c4088a2910361e24498800f02c2143401186a913a226843c5800512aa0d9470b81150a462be443340198012005c354812d000a1ad40018001003216d436088111452372c14a88e680330d040028001001e000c00c850d0e421b3c1f88021003a1d9c20888e680430004007800513a221a4297863480330d04002834f0002003c001802111ce210446f852f011a18d4208811b0f62233c3c58a5f00310086002834f0002003c00e89d104d2)) (q (ReplayFast.packedGroup 3 0x642009c00100121adc0168329002628042978949021a0a9c28685ef00361b2a009c001065200b41c881d503c61b2c019806900fe09ec25c82c68023003c00a8009001a0044089899e8023000400680150012005c005801d0022004c4c289a100021adc29786c1101e206c408878b0f1228a44fb80531b222c4407480e7148a234c1e2401d8012267a009c015001a002c00b8009045e0044009851b1342000400489850d6e00542978a010d82203c40d88110f161e2451489f700a61b6458880e70d8a0d440f9801d0072249c46780011cae13b43fb826d0c990076153850d0f7a0292008c001045e00241c88011066e) (q (ReplayFast.packedGroup 2 0x16e400489a111ae19f463c881b0ede00ec4cb40178032004e007800100220054005800d002631e4407878b00a600040048427134225cc49788d70cfa001c27681cb06de23e43218949033e1e7405480c6802700042dc8009134224bc63c881b10221e2451480131e6a18140be8a110dba252407285270766) (ReplayFast.packedGroup 1 0x800302710006002800f0026004400a8017001a002c0008009134225cc42f800711ad000600081d50542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456845 : (runProg 6 (evenMask 217) (s2456845,get4 s2456845 0) p2456845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h48 h60 h64 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u42 := (R u60 (R u48 (R u44 Z2235 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2456845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,(R u1 Z3 1),(R u1 Z3 1)⟩,Z878,Z1581,Z2766⟩,⟨⟨Z288,(R Z3939 u12 12),Z288,Z288⟩,Z1020,Z1765,Z2890⟩,⟨⟨Z481,Z4012,Z481,Z481⟩,Z1189,(R (R Z2086 u42 42) u43 43),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z687,Z4091,Z687,Z687⟩,Z1422,Z2548,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,Z904,Z1603,Z2791⟩,⟨⟨(R u71 Z327 71),(R Z3958 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1077,(R Z1870 u108 108),(R u57 Z2926 57)⟩,⟨⟨Z526,Z4030,Z526,Z526⟩,Z1212,(R u101 Z2311 101),Z3333⟩,⟨⟨(R u7 Z723 7),(R Z4112 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1472 u30 30),Z2630,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3899,(R u65 Z69 65),(R u65 Z69 65)⟩,Z938,Z1645,Z2811⟩,⟨⟨(R u71 Z366 71),Z3975,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1119,(R u37 Z1910 37),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R Z596 u108 108),Z4049,(R Z596 u108 108),(R Z596 u108 108)⟩,(R u57 Z1239 57),Z2375,Z3412⟩,⟨⟨(R u48 Z768 48),(R Z4134 u42 42),(R u48 Z768 48),(R u48 Z768 48)⟩,Z1534,Z2660,Z3663⟩⟩,⟨⟨⟨Z179,(R Z3916 u36 36),Z179,Z179⟩,Z969,(R u101 (R u65 Z1698 65) 101),Z2855⟩,⟨⟨(R u65 Z424 65),Z3993,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1971 7) 37),(R u122 Z3203 122)⟩,⟨⟨Z644,(R Z4067 u36 36),Z644,Z644⟩,Z1341,(R u48 (R u44 Z2436 44) 48),Z3501⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1556,(R u37 Z2703 37),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1585,Z2770⟩,⟨⟨Z292,(R Z3943 u12 12),Z292,Z292⟩,(R Z1046 u5 5),Z1814,Z2901⟩,⟨⟨Z485,Z4017,Z485,Z485⟩,Z1195,Z2214,Z3305⟩,⟨⟨Z699,Z4095,Z699,Z699⟩,Z1428,(R Z2565 u58 58),Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,Z909,Z1614,Z2795⟩,⟨⟨Z334,Z3962,Z334,Z334⟩,Z1089,(R u37 Z1885 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z541,Z4035,Z541,Z541⟩,Z1219,(R u48 Z2332 48),Z3341⟩,⟨⟨(R u71 Z739 71),(R Z4116 u43 43),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1495 u89 89) u125 125),(R Z2643 u113 113),Z3617⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z945,Z1653,Z2824⟩,⟨⟨(R u71 Z370 71),Z3980,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,Z1931,(R u57 Z3112 57)⟩,⟨⟨Z605,(R Z4053 u36 36),Z605,Z605⟩,(R u57 Z1248 57),(R Z2379 u112 112),Z3427⟩,⟨⟨(R u48 Z778 48),(R Z4139 u42 42),(R u48 Z778 48),(R u48 Z778 48)⟩,Z1538,Z2676,Z3675⟩⟩,⟨⟨⟨Z184,(R Z3923 u43 43),Z184,Z184⟩,(R Z991 u28 28),Z1749,Z2859⟩,⟨⟨Z457,Z3998,Z457,Z457⟩,(R u71 Z1163 71),(R u101 (R u71 Z1997 71) 101),(R Z3232 u64 64)⟩,⟨⟨Z652,Z4073,Z652,Z652⟩,(R Z1365 u28 28),(R u48 Z2444 48),Z3509⟩,⟨Z833,Z1560,(R u101 Z2736 101),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,Z891,Z1590,Z2778⟩,⟨⟨(R Z298 u69 69),(R Z3947 u12 12),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,Z1848,Z2909⟩,⟨⟨Z491,Z4021,Z491,Z491⟩,Z1199,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3316 u112 112) u124 124)⟩,⟨⟨Z703,Z4101,Z703,Z703⟩,Z1437,Z2594,Z3577⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3881,(R u1 Z45 1),(R u1 Z45 1)⟩,Z916,(R (R Z1631 u28 28) u64 64),Z2800⟩,⟨⟨(R u7 Z341 7),Z3966,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1104,(R u101 Z1892 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z577,Z4039,Z577,Z577⟩,Z1223,Z2349,Z3380⟩,⟨⟨(R u71 Z746 71),Z4122,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1499 u89 89) u125 125),Z2647,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3907,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z952,Z1657,Z2833⟩,⟨⟨(R u1 Z392 1),Z3984,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,(R u101 Z1936 101),Z3158⟩,⟨⟨Z628,(R Z4057 u43 43),Z628,Z628⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u48 Z2392 48),Z3452⟩,⟨⟨Z790,(R Z4145 u43 43),Z790,Z790⟩,Z1542,Z2683,Z3756⟩⟩,⟨⟨⟨Z188,Z3929,Z188,Z188⟩,(R Z996 u28 28),Z1753,Z2871⟩,⟨⟨Z469,Z4002,Z469,Z469⟩,(R u71 Z1171 71),(R u48 Z2025 48),(R Z3236 u64 64)⟩,⟨⟨(R Z675 u30 30),Z4078,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1384,(R u48 (R u44 Z2453 44) 48),Z3517⟩,⟨(R (R Z859 u89 89) u113 113),Z1566,Z2754,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,Z897,Z1595,Z2784⟩,⟨⟨(R u7 Z316 7),(R (R Z3952 u12 12) u43 43),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1070 u69 69),(R Z1866 u108 108),(R u57 Z2920 57)⟩,⟨⟨Z520,(R Z4025 u42 42),Z520,Z520⟩,Z1203,(R u37 Z2281 37),Z3322⟩,⟨⟨(R u7 Z710 7),(R (R Z4106 u36 36) u43 43),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1446 u124 124),Z2616,Z3593⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3895 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1639,Z2805⟩,⟨⟨(R u71 Z361 71),Z3970,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1109,(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z586,Z4044,Z586,Z586⟩,Z1227,Z2365,Z3386⟩,⟨⟨Z754,Z4129,Z754,Z754⟩,Z1530,(R u60 Z2652 60),Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3911,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z961,(R u37 (R u1 Z1672 1) 37),Z2841⟩,⟨⟨(R u1 Z402 1),Z3988,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1137 7),(R u101 Z1940 101),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z635,Z4063,Z635,Z635⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2427,Z3479⟩,⟨⟨Z801,Z4156,Z801,Z801⟩,Z1551,Z2692,Z3763⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3935,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1009,Z1758,(R Z2885 u64 64)⟩,⟨⟨Z477,Z4006,Z477,Z477⟩,Z1177,Z2056,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z680,(R Z4085 u42 42),Z680,Z680⟩,(R (R Z1391 u89 89) u123 123),(R u57 Z2497 57),Z3531⟩,⟨Z869,Z1572,Z2760,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3828,(R u1 Z6 1),(R u1 Z6 1)⟩,Z879,Z1582,Z2767⟩,⟨⟨Z289,(R Z3940 u12 12),Z289,Z289⟩,Z1021,(R (R Z1787 u36 36) u43 43),Z2893⟩,⟨⟨Z482,Z4013,Z482,Z482⟩,Z1191,(R u122 Z2160 122),Z3292⟩,⟨⟨Z689,Z4092,Z689,Z689⟩,Z1423,Z2554,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,Z906,Z1604,Z2792⟩,⟨⟨(R u71 Z330 71),(R Z3959 u12 12),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,(R u37 Z1873 37),(R u57 Z2927 57)⟩,⟨⟨Z529,Z4032,Z529,Z529⟩,Z1213,(R u101 Z2317 101),Z3335⟩,⟨⟨(R u7 Z725 7),(R Z4113 u36 36),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1473,Z2639,Z3614⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z940,Z1646,Z2813⟩,⟨⟨(R u71 Z367 71),Z3976,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨⟨(R Z597 u108 108),Z4050,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u57 Z1242 57),(R Z2376 u112 112),Z3415⟩,⟨⟨Z772,(R Z4135 u42 42),Z772,Z772⟩,Z1535,(R u60 Z2662 60),Z3665⟩⟩,⟨⟨⟨Z181,Z3919,Z181,Z181⟩,Z970,Z1712,Z2856⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3994,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1148 7),(R u37 (R u7 Z1973 7) 37),(R Z3208 u125 125)⟩,⟨⟨(R Z647 u69 69),Z4069,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1362 u28 28),(R u48 Z2439 48),Z3505⟩,⟨⟨(R u1 Z817 1),Z4163,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1557,(R u37 Z2710 37),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3835,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1586,Z2771⟩,⟨⟨Z293,(R Z3944 u12 12),Z293,Z293⟩,(R Z1049 u5 5),Z1817,Z2906⟩,⟨⟨Z488,Z4018,Z488,Z488⟩,Z1196,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z700,Z4096,Z700,Z700⟩,Z1431,(R Z2566 u58 58),Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,Z912,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2796⟩,⟨⟨(R u7 Z337 7),Z3963,(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1097 u30 30),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z545,Z4036,Z545,Z545⟩,Z1220,Z2339,Z3352⟩,⟨⟨(R u71 Z740 71),(R Z4117 u43 43),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1496 u89 89) u125 125),(R (R Z2644 u113 113) u123 123),Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z947,Z1654,Z2829⟩,⟨⟨Z386,Z3981,Z386,Z386⟩,Z1125,(R u101 Z1932 101),(R u57 Z3116 57)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R u57 Z1250 57),(R Z2381 u112 112),Z3443⟩,⟨⟨(R Z779 u12 12),(R Z4141 u43 43),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1539,Z2677,Z3701⟩⟩,⟨⟨⟨Z185,(R Z3924 u43 43),Z185,Z185⟩,(R Z992 u28 28),Z1750,Z2862⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3999,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u71 Z1165 71),(R u101 (R u71 Z1999 71) 101),(R Z3233 u64 64)⟩,⟨⟨Z653,Z4074,Z653,Z653⟩,(R Z1366 u28 28),(R u48 (R u44 Z2446 44) 48),Z3510⟩,⟨(R u65 Z840 65),Z1562,(R u101 Z2742 101),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,Z892,Z1591,Z2780⟩,⟨⟨(R u7 Z303 7),(R (R Z3948 u12 12) u36 36),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1060,Z1856,Z2910⟩,⟨⟨Z492,(R Z4022 u36 36),Z492,Z492⟩,Z1200,(R (R Z2222 u105 105) u123 123),Z3317⟩,⟨⟨Z704,Z4102,Z704,Z704⟩,(R Z1442 u124 124),Z2601,Z3579⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,Z917,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2801⟩,⟨⟨(R u7 Z342 7),Z3967,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1105,(R u101 Z1898 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨Z578,Z4040,Z578,Z578⟩,Z1224,(R Z2354 u42 42),Z3382⟩,⟨⟨(R u71 Z748 71),Z4124,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1527,Z2648,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3908,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z954,Z1658,Z2834⟩,⟨⟨(R u1 Z395 1),Z3985,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1129,(R u101 Z1937 101),Z3166⟩,⟨⟨Z629,Z4059,Z629,Z629⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2408 u43 43),Z3456⟩,⟨⟨Z795,(R Z4146 u43 43),Z795,Z795⟩,Z1543,Z2685,Z3757⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,Z1000,Z1754,(R Z2880 u64 64)⟩,⟨⟨Z470,Z4003,Z470,Z470⟩,(R u71 Z1172 71),(R u48 Z2031 48),Z3245⟩,⟨⟨(R Z676 u30 30),(R Z4079 u36 36),(R Z676 u30 30),(R Z676 u30 30)⟩,(R Z1388 u89 89),(R (R u48 Z2459 48) u64 64),Z3519⟩,⟨Z864,Z1568,Z2755,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,Z901,Z1597,Z2786⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3954 u12 12),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1072 u69 69),Z1867,(R u57 Z2922 57)⟩,⟨⟨Z522,(R Z4026 u43 43),Z522,Z522⟩,Z1205,(R u37 Z2285 37),Z3323⟩,⟨⟨(R u7 Z716 7),(R Z4108 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1447,Z2618,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3896 u12 12),(R u65 Z66 65),(R u65 Z66 65)⟩,Z926,Z1641,Z2806⟩,⟨⟨(R u71 Z362 71),(R Z3971 u42 42),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1110,Z1905,(R u57 Z3010 57)⟩,⟨⟨Z593,Z4045,Z593,Z593⟩,Z1228,Z2372,Z3388⟩,⟨⟨Z758,Z4130,Z758,Z758⟩,Z1531,Z2654,Z3645⟩⟩,⟨⟨⟨Z141,Z3912,Z141,Z141⟩,Z964,(R u37 (R u1 Z1677 1) 37),Z2843⟩,⟨⟨Z410,Z3989,Z410,Z410⟩,(R u7 Z1139 7),(R u101 Z1941 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z637,Z4064,Z637,Z637⟩,(R u122 Z1329 122),(R Z2429 u112 112),Z3488⟩,⟨⟨(R Z808 u112 112),Z4157,(R Z808 u112 112),(R Z808 u112 112)⟩,Z1553,(R Z2694 u124 124),Z3764⟩⟩,⟨⟨⟨Z284,Z3936,Z284,Z284⟩,Z1017,Z1759,Z2886⟩,⟨⟨Z478,(R Z4008 u42 42),Z478,Z478⟩,Z1182,(R Z2058 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z682,(R Z4086 u42 42),Z682,Z682⟩,(R Z1392 u123 123),(R u57 Z2503 57),Z3545⟩,⟨Z873,Z1577,Z2762,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R u1 Z7 1),(R u1 Z7 1)⟩,Z880,Z1583,Z2768⟩,⟨⟨Z290,(R Z3941 u12 12),Z290,Z290⟩,Z1022,Z1799,Z2894⟩,⟨⟨Z483,Z4015,Z483,Z483⟩,Z1193,(R u122 Z2163 122),Z3294⟩,⟨⟨Z693,Z4093,Z693,Z693⟩,Z1425,(R Z2562 u58 58),Z3568⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,Z907,Z1605,Z2793⟩,⟨⟨(R u71 Z331 71),Z3960,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1083,(R u37 Z1879 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z535,Z4033,Z535,Z535⟩,Z1215,(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨⟨(R u71 Z733 71),(R Z4114 u42 42),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1481,(R (R Z2641 u113 113) u123 123),Z3615⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z943,Z1649,Z2815⟩,⟨⟨(R u71 Z368 71),Z3978,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u37 Z1913 37),(R u57 Z3110 57)⟩,⟨⟨(R Z598 u108 108),Z4051,(R Z598 u108 108),(R Z598 u108 108)⟩,(R u57 Z1244 57),(R Z2377 u112 112),Z3420⟩,⟨⟨(R u48 Z773 48),(R Z4136 u42 42),(R u48 Z773 48),(R u48 Z773 48)⟩,Z1536,(R u60 Z2665 60),Z3668⟩⟩,⟨⟨⟨Z182,(R Z3921 u42 42),Z182,Z182⟩,Z971,(R (R Z1734 u36 36) u42 42),Z2857⟩,⟨⟨Z440,Z3995,Z440,Z440⟩,(R u7 Z1149 7),(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨⟨(R Z649 u69 69),(R Z4070 u42 42),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1363 u28 28),(R u48 (R u44 Z2440 44) 48),Z3506⟩,⟨⟨(R u1 Z821 1),Z4164,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1558,(R u37 Z2716 37),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,Z1588,Z2773⟩,⟨⟨(R Z295 u69 69),(R Z3945 u12 12),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1051,Z1845,Z2907⟩,⟨⟨Z489,Z4019,Z489,Z489⟩,Z1197,(R (R Z2218 u105 105) u108 108),(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z701,Z4099,Z701,Z701⟩,Z1432,(R Z2567 u58 58),Z3574⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,(R u1 Z43 1),(R u1 Z43 1)⟩,Z914,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2798⟩,⟨⟨(R u7 Z339 7),Z3964,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1098 u30 30),(R u101 Z1890 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z574,Z4037,Z574,Z574⟩,Z1221,(R u48 Z2343 48),Z3353⟩,⟨⟨(R u71 Z742 71),Z4120,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1497 u125 125),(R Z2645 u123 123),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3905,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z948,Z1655,Z2830⟩,⟨⟨Z387,Z3982,Z387,Z387⟩,Z1126,(R u101 Z1933 101),(R u57 Z3117 57)⟩,⟨⟨(R Z621 u5 5),Z4055,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1251 57),Z2382,Z3445⟩,⟨⟨Z785,(R Z4142 u43 43),Z785,Z785⟩,Z1540,Z2679,Z3745⟩⟩,⟨⟨⟨Z186,Z3927,Z186,Z186⟩,(R Z994 u28 28),Z1751,Z2863⟩,⟨⟨(R (R Z466 u12 12) u42 42),Z4000,(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,(R u71 Z1167 71),(R u101 (R u71 Z2000 71) 101),(R Z3234 u64 64)⟩,⟨⟨Z656,Z4075,Z656,Z656⟩,Z1367,(R u48 (R u44 Z2448 44) 48),Z3512⟩,⟨(R u65 Z843 65),Z1563,(R (R Z2748 u113 113) u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z894,Z1592,Z2781⟩,⟨⟨(R u7 Z306 7),(R Z3949 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1064,Z1860,Z2911⟩,⟨⟨Z493,Z4023,Z493,Z493⟩,Z1201,Z2276,Z3319⟩,⟨⟨Z705,(R Z4103 u36 36),Z705,Z705⟩,(R Z1444 u124 124),Z2607,Z3589⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,Z919,Z1634,Z2803⟩,⟨⟨(R u7 Z343 7),(R Z3968 u36 36),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1106,(R u101 Z1899 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z580,(R Z4041 u42 42),Z580,Z580⟩,Z1225,Z2361,Z3384⟩,⟨⟨(R u71 Z749 71),Z4125,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1528,(R u60 Z2649 60),Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3909,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z956,Z1659,Z2837⟩,⟨⟨(R u1 Z396 1),Z3986,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),(R u101 Z1938 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z631,Z4060,Z631,Z631⟩,(R (R Z1312 u28 28) u58 58),Z2420,Z3458⟩,⟨⟨Z796,Z4153,Z796,Z796⟩,Z1545,Z2686,Z3759⟩⟩,⟨⟨⟨Z267,Z3931,Z267,Z267⟩,Z1002,Z1756,(R Z2881 u64 64)⟩,⟨⟨Z472,Z4004,Z472,Z472⟩,(R u71 Z1174 71),Z2049,Z3247⟩,⟨⟨(R Z678 u30 30),(R Z4080 u36 36),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1389 u89 89) u123 123),(R u57 Z2490 57),Z3524⟩,⟨Z866,Z1569,Z2757,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z902,Z1598,Z2788⟩,⟨⟨(R u71 Z320 71),(R Z3955 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1075 u69 69),(R Z1868 u108 108),(R u57 Z2923 57)⟩,⟨⟨Z523,Z4028,Z523,Z523⟩,Z1209,(R u37 Z2291 37),Z3325⟩,⟨⟨(R u7 Z719 7),(R Z4109 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1469 u30 30),Z2619,Z3610⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3897,(R u65 Z67 65),(R u65 Z67 65)⟩,Z932,Z1642,Z2807⟩,⟨⟨(R u71 Z364 71),(R Z3972 u43 43),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1112,(R u37 Z1906 37),(R u57 Z3012 57)⟩,⟨⟨(R Z594 u108 108),Z4046,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1231,Z2373,Z3390⟩,⟨⟨Z761,Z4131,Z761,Z761⟩,Z1532,(R u60 Z2656 60),Z3649⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3913,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z966,(R u37 (R u1 Z1678 1) 37),Z2850⟩,⟨⟨(R u65 Z415 65),(R Z3990 u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1143 7),Z1957,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z638,Z4065,Z638,Z638⟩,(R u122 Z1332 122),(R Z2430 u112 112),Z3491⟩,⟨⟨(R Z809 u112 112),Z4158,(R Z809 u112 112),(R Z809 u112 112)⟩,Z1554,(R Z2697 u124 124),Z3773⟩⟩,⟨⟨⟨Z285,Z3937,Z285,Z285⟩,Z1018,Z1761,Z2887⟩,⟨⟨Z479,(R Z4009 u43 43),Z479,Z479⟩,Z1184,(R Z2059 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z683,(R Z4087 u43 43),Z683,Z683⟩,(R (R Z1393 u89 89) u123 123),Z2511,Z3551⟩,⟨Z875,Z1579,Z2764,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z881,Z1584,Z2769⟩,⟨⟨Z291,(R Z3942 u12 12),Z291,Z291⟩,Z1023,Z1813,Z2895⟩,⟨⟨Z484,Z4016,Z484,Z484⟩,Z1194,(R (R Z2165 u105 105) u108 108),Z3299⟩,⟨⟨Z694,Z4094,Z694,Z694⟩,Z1426,(R Z2563 u58 58),Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,Z908,Z1606,Z2794⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3961,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1088,(R u37 Z1880 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z538,Z4034,Z538,Z538⟩,Z1217,Z2329,Z3339⟩,⟨⟨(R u71 Z736 71),(R Z4115 u42 42),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1487,(R (R Z2642 u113 113) u123 123),Z3616⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z944,Z1652,Z2817⟩,⟨⟨(R u71 Z369 71),Z3979,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R u37 Z1915 37),(R u57 Z3111 57)⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,(R u57 Z1245 57),(R Z2378 u112 112),Z3424⟩,⟨⟨(R u48 Z774 48),(R Z4138 u42 42),(R u48 Z774 48),(R u48 Z774 48)⟩,Z1537,Z2674,Z3670⟩⟩,⟨⟨⟨Z183,(R Z3922 u42 42),Z183,Z183⟩,Z977,(R (R Z1736 u36 36) u42 42),Z2858⟩,⟨⟨Z446,Z3997,Z446,Z446⟩,(R u71 Z1161 71),(R u101 (R u71 Z1988 71) 101),Z3231⟩,⟨⟨(R Z651 u69 69),(R Z4071 u43 43),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1364 u28 28),(R u48 (R u44 Z2442 44) 48),Z3508⟩,⟨⟨(R u1 Z823 1),Z4167,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1559,(R u101 Z2729 101),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,Z887,Z1589,Z2776⟩,⟨⟨(R Z296 u69 69),(R Z3946 u12 12),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,Z1847,Z2908⟩,⟨⟨Z490,Z4020,Z490,Z490⟩,Z1198,(R (R (R Z2219 u105 105) u108 108) u123 123),(R (R Z3315 u112 112) u124 124)⟩,⟨⟨Z702,Z4100,Z702,Z702⟩,Z1434,(R Z2590 u113 113),Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,(R (R Z1630 u30 30) u64 64),Z2799⟩,⟨⟨(R u7 Z340 7),Z3965,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1102 u30 30),(R u101 Z1891 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z575,(R Z4038 u36 36),Z575,Z575⟩,Z1222,(R u48 Z2345 48),Z3373⟩,⟨⟨(R u71 Z745 71),Z4121,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2646 u113 113) u123 123),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3906,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z950,Z1656,Z2832⟩,⟨⟨(R u1 Z389 1),Z3983,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,(R u101 Z1934 101),(R u57 Z3118 57)⟩,⟨⟨(R Z625 u5 5),(R Z4056 u42 42),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1288,(R u48 Z2385 48),Z3449⟩,⟨⟨Z787,(R Z4143 u43 43),Z787,Z787⟩,Z1541,Z2680,Z3752⟩⟩,⟨⟨⟨Z187,Z3928,Z187,Z187⟩,(R Z995 u28 28),Z1752,Z2865⟩,⟨⟨Z467,Z4001,Z467,Z467⟩,(R u71 Z1169 71),Z2011,(R Z3235 u64 64)⟩,⟨⟨Z659,Z4077,Z659,Z659⟩,Z1375,(R u48 Z2450 48),Z3515⟩,⟨(R u65 Z849 65),Z1564,Z2753,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,Z895,Z1594,Z2783⟩,⟨⟨(R u7 Z315 7),(R (R Z3951 u12 12) u42 42),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1067,(R Z1865 u108 108),(R u57 Z2919 57)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4024,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,Z1202,(R u37 Z2278 37),Z3321⟩,⟨⟨(R u7 Z707 7),(R (R Z4105 u36 36) u42 42),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1445 u124 124),Z2615,Z3591⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,Z922,Z1638,Z2804⟩,⟨⟨(R u7 Z344 7),Z3969,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1108,(R u101 Z1901 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z583,(R Z4042 u43 43),Z583,Z583⟩,Z1226,Z2362,Z3385⟩,⟨⟨(R u71 Z751 71),Z4128,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1529,Z2651,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3910,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z958,(R u37 (R u1 Z1666 1) 37),Z2839⟩,⟨⟨(R u1 Z398 1),(R Z3987 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),(R u101 Z1939 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z632,Z4061,Z632,Z632⟩,(R (R Z1313 u30 30) u58 58),Z2421,Z3469⟩,⟨⟨Z798,Z4154,Z798,Z798⟩,Z1546,Z2689,Z3762⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3932,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1004,Z1757,(R Z2884 u64 64)⟩,⟨⟨Z473,(R Z4005 u36 36),Z473,Z473⟩,(R u71 Z1175 71),Z2053,Z3257⟩,⟨⟨Z679,Z4083,Z679,Z679⟩,(R (R Z1390 u89 89) u123 123),(R u57 Z2493 57),Z3525⟩,⟨Z868,Z1571,Z2758,Z3821⟩⟩⟩,⟨⟨⟨⟨Z35,Z3868,Z35,Z35⟩,Z903,Z1600,Z2790⟩,⟨⟨(R u71 Z321 71),(R Z3956 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1076,(R Z1869 u108 108),(R u57 Z2925 57)⟩,⟨⟨Z525,Z4029,Z525,Z525⟩,Z1210,(R u101 Z2304 101),Z3328⟩,⟨⟨(R u7 Z722 7),(R Z4110 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1470 u30 30),Z2626,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z935,Z1643,Z2808⟩,⟨⟨(R u71 Z365 71),Z3974,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1115,(R u37 Z1908 37),(R u57 Z3014 57)⟩,⟨⟨(R Z595 u108 108),Z4048,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1233,Z2374,Z3401⟩,⟨⟨(R u48 Z762 48),(R (R Z4132 u42 42) u43 43),(R u48 Z762 48),(R u48 Z762 48)⟩,Z1533,(R u60 Z2658 60),Z3651⟩⟩,⟨⟨⟨Z178,(R Z3915 u36 36),Z178,Z178⟩,Z968,(R u101 (R u65 Z1692 65) 101),Z2853⟩,⟨⟨(R u65 Z418 65),(R Z3991 u43 43),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1962 7) 37),(R u122 Z3202 122)⟩,⟨⟨Z641,Z4066,Z641,Z641⟩,(R Z1335 u89 89),(R Z2432 u112 112),Z3500⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,Z1555,Z2700,Z3774⟩⟩,⟨⟨⟨Z287,Z3938,Z287,Z287⟩,Z1019,Z1763,Z2888⟩,⟨⟨Z480,Z4011,Z480,Z480⟩,Z1187,(R Z2061 u112 112),(R Z3262 u123 123)⟩,⟨⟨Z685,(R Z4088 u43 43),Z685,Z685⟩,Z1421,Z2541,Z3563⟩,⟨Z877,Z1580,Z2765,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456845 ok2456845)
