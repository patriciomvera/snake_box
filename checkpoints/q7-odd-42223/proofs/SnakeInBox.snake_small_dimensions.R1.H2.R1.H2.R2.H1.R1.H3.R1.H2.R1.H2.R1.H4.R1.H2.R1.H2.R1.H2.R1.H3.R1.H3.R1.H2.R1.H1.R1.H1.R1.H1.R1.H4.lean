import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478316 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 102265050841116) (lf 286725) (lf 286725)) (lf 8412490009117514285188) (lf 630851) (lf 1024085)) (node (node (lf 1187975) (lf 13087719478) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 999917878962077846) (lf 3227913)) (node (node (lf 84023517438318590189256710) (lf 16107044943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772715033) (lf 140202833862871) (lf 3375425)) (node (lf 1318945) (lf 69823216705567) (lf 7449960491) (lf 3359103))) (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 5436448837) (lf 141304224522429)) (node (node (lf 10805715085) (lf 116560715481146) (lf 10805715085) (lf 10805715085)) (lf 35737416605713) (lf 1777877) (lf 3375385)) (node (node (lf 84628054144109948558278664) (lf 131955757547606) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 33539064504365) (lf 123710025212121) (lf 3342667)) (node (lf 106113677910173) (lf 35738356260897) (lf 139104396091627) (lf 12214255623))) (node (node (node (lf 581639) (lf 100067101294636) (lf 581639) (lf 581639)) (lf 8560081976655523119240) (lf 1695943) (lf 17249067261)) (node (node (lf 15944596496389) (lf 126456722931776) (lf 15944596496389) (lf 15944596496389)) (lf 8855301943827497287824) (lf 53332555767885) (lf 3375401)) (node (node (lf 120407060603027) (lf 139654083887216) (lf 120407060603027) (lf 120407060603027)) (lf 139101174472891) (lf 1612349146718330950) (lf 3440993)) (node (lf 2886000675) (lf 565315) (lf 1957999) (lf 15301640199))) (node (node (node (lf 24740957921293) (lf 105565196386356) (lf 24740957921293) (lf 24740957921293)) (lf 129205167038635) (lf 121510599237829) (lf 9482770506746634698944)) (node (node (lf 117108257235077) (lf 16107044931) (lf 117108257235077) (lf 117108257235077)) (lf 12148056213) (lf 121510330736797) (lf 3522869)) (node (lf 2080595991) (lf 7084401006900703232156) (lf 15638257893) (lf 3309935)) (node (lf 55528894341157) (lf 12027664488512300269574) (lf 9372022478413690945710) (lf 10201096216)))) (node (node (node (node (lf 9518817198302440767492) (lf 10469629980) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 876611) (lf 696373)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 53332287348761) (lf 3162383)) (node (node (lf 100615985504407) (lf 17046683727) (lf 100615985504407) (lf 100615985504407)) (lf 35737953443865) (lf 140202699579551) (lf 3506497)) (node (lf 53328528793625) (lf 106115691372703) (lf 62129722712165) (lf 3473791))) (node (node (node (lf 10000343173) (lf 13087604776) (lf 10000343173) (lf 10000343173)) (lf 57727649128487) (lf 14027432133) (lf 139104060407996)) (node (node (lf 14027071633) (lf 126456320278586) (lf 14027071633) (lf 14027071633)) (lf 62126769446953) (lf 15101272217) (lf 3490073)) (node (node (lf 84628054252200188107194376) (lf 126458870415456) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 68723570860061) (lf 141302345474209) (lf 3391829)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 139104396091621) (lf 12885426183))) (node (node (node (lf 1630343) (lf 13087637548) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 62128917192781) (lf 17249067249)) (node (node (lf 46730922074117) (lf 1695811) (lf 46730922074117) (lf 46730922074117)) (lf 1482915) (lf 68725987057693) (lf 3162411)) (node (lf 85837127663781805736280084) (lf 139100906021037) (lf 130857454854342) (lf 3391845)) (node (lf 1368227) (lf 1613893) (lf 69826572574823) (lf 16107233392))) (node (node (node (lf 9887797121270329483268) (lf 13893009460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538393350181) (lf 120960776315028) (lf 3227907)) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (lf 11437260579666835849238) (lf 8265136760400524181660) (lf 3473719)) (node (lf 6375596055) (lf 35738356244535) (lf 1908967) (lf 3482023)) (node (lf 99517413499043) (lf 14564253893) (lf 62129722499121) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 123155772080156) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 1794253) (lf 2097368)) (node (node (lf 927837191354318982) (lf 131953610063926) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 14564384981) (lf 3293455)) (node (node (lf 7896026205551422750854) (lf 125358553464916) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1414164371881811994) (lf 53332690051161) (lf 3195205)) (node (lf 53328528777241) (lf 140200551866543) (lf 62129722662989) (lf 10201653272))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 57727649128457) (lf 15906480325) (lf 210015244632126)) (node (node (lf 1234000593027235859) (lf 12885450816) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318524526761) (lf 14967087323) (lf 3277083)) (node (node (lf 972865490711134344) (lf 126459138850916) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738221912093) (lf 1876069) (lf 3539287)) (node (lf 123708011454617) (lf 141300197744817) (lf 139104396091565) (lf 1695751))) (node (node (node (lf 9740061023700435124228) (lf 123156845821996) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 58827831877675) (lf 15101206733) (lf 17249050849)) (node (node (lf 117108257235091) (lf 14362001475) (lf 117108257235091) (lf 117108257235091)) (lf 1499283) (lf 139103053766869) (lf 3326251)) (node (lf 121506572181645) (lf 139101174472885) (lf 130857387475110) (lf 3506535)) (node (lf 55528088969251) (lf 14295867589) (lf 110620845065368920025317422) (lf 17046757502))) (node (node (node (lf 112711552966797) (lf 125356405981236) (lf 112711552966797) (lf 112711552966797)) (lf 97318390243469) (lf 1761367) (lf 3326211)) (node (node (lf 17044108140563) (lf 14362001487) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579666835849238) (lf 1826911) (lf 3391803)) (node (lf 12819112095) (lf 35738356211743) (lf 16175145189) (lf 3187075)) (node (lf 125905692598437) (lf 15637979273) (lf 13577312605488510795824) (lf 126454038577176)))) (node (node (node (node (lf 1597603) (lf 138548935098396) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 1794243) (lf 2072701)) (node (node (lf 3288473609) (lf 12482797626) (lf 3288473609) (lf 3288473609)) (lf 62126769446959) (lf 14564384921) (lf 3358995)) (node (node (lf 48930482233367) (lf 139652204838996) (lf 48930482233367) (lf 48930482233367)) (lf 35738222026805) (lf 12986944728738600517712) (lf 3162443)) (node (lf 53328528744465) (lf 7084410014100092207262) (lf 62129722466349) (lf 11275395112))) (node (node (node (lf 13221798021) (lf 131952670539816) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678565896) (lf 647239) (lf 140754603065566)) (node (node (lf 1269907) (lf 116561118134336) (lf 1269907) (lf 1269907)) (lf 106114751766673) (lf 1810525) (lf 3391779)) (node (node (lf 32437539397651) (lf 131956831289446) (lf 32437539397651) (lf 32437539397651)) (lf 68723570745373) (lf 129757943210148) (lf 3318163)) (node (lf 8265006124671624741008) (lf 1153027620231151792) (lf 139104127393965) (lf 14362001415))) (node (node (node (lf 11342585993) (lf 138550008840236) (lf 11342585993) (lf 11342585993)) (lf 10994736881380318601250) (lf 8855446076609906966672) (lf 141304224555201)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 1482805) (lf 123709890928797) (lf 3309873)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 62129454243881) (lf 3391851)) (node (lf 55528357437477) (lf 15369543813) (lf 140203907735727) (lf 98966247473176))) (node (node (node (lf 647185) (lf 139650057355316) (lf 647185) (lf 647185)) (lf 8707709976289488486540) (lf 1540279456911376406) (lf 3547567)) (node (node (lf 47830836387863) (lf 15301640271) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 53332690001951) (lf 3178813)) (node (lf 14966579355) (lf 34638576148527) (lf 1974505) (lf 3416479)) (node (lf 99517413499013) (lf 1044953874094915720) (lf 132507057856721) (lf 92369446043676))))) (node (node (node (node (node (lf 286739) (lf 105563585773596) (lf 286739) (lf 286739)) (lf 1368103) (lf 745549) (lf 1024053)) (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 1777753) (lf 3178765)) (node (node (lf 84023517546408279781031942) (lf 16107823216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35737953542185) (lf 140202699612375) (lf 3408193)) (node (lf 18144022470681) (lf 106115691405487) (lf 1630363545496281130) (lf 3383707))) (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 6241787981) (lf 140754468831452)) (node (node (lf 11879456909) (lf 117660227125306) (lf 11879456909) (lf 11879456909)) (lf 62126769446957) (lf 14564368537) (lf 3408153)) (node (node (lf 84628054252200188107210772) (lf 138552827412566) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 33539064504349) (lf 141302345490653) (lf 3178833)) (node (lf 106113677910169) (lf 35738356228145) (lf 132507057873069) (lf 12214919222))) (node (node (node (lf 1122439) (lf 102266124582956) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 1827023) (lf 141304359002353)) (node (node (lf 29139004497941) (lf 131954281152576) (lf 29139004497941) (lf 29139004497941)) (lf 8855301943827363070096) (lf 68725987057749) (lf 3408169)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665325) (lf 1612349146718330918) (lf 3490145)) (node (lf 1306066984232058915) (lf 581699) (lf 62129856929895) (lf 15301927012))) (node (node (node (lf 24740957888517) (lf 12080144436) (lf 24740957888517) (lf 24740957888517)) (lf 1053944579064422562) (lf 121510599237781) (lf 3162371)) (node (node (lf 117110136316053) (lf 16107724912) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 139103053717661) (lf 3359031)) (node (lf 4228112411) (lf 9298023808194401632412) (lf 15638257893) (lf 3375473)) (node (lf 95119098552483) (lf 12027736546106338197510) (lf 1974385) (lf 13087473688)))) (node (node (node (node (lf 1106053) (lf 13892812828) (lf 1106053) (lf 1106053)) (lf 56628003282983) (lf 12175328519692063703106) (lf 17248887001)) (node (node (lf 1433735) (lf 123157516910646) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 53332287332377) (lf 3211535)) (node (node (lf 118209782161559) (lf 17047347326) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 8265145767599913156766) (lf 3522881)) (node (lf 53330676293663) (lf 140200686117047) (lf 68727060930667) (lf 3506559))) (node (node (node (lf 11074084997) (lf 11274936360) (lf 11074084997) (lf 11074084997)) (lf 57728185999399) (lf 14832771277) (lf 1153060608667254972)) (node (node (lf 7674638256168252833928) (lf 131953878499386) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 1777817) (lf 3522841)) (node (node (lf 720660063086346376) (lf 131956428636256) (lf 720660063086346376) (lf 720660063086346376)) (lf 35738221977645) (lf 9445746397716005191888) (lf 3359063)) (node (lf 106113677893777) (lf 11806208975238779502624) (lf 132507057823949) (lf 12886007872))) (node (node (node (lf 1122313) (lf 13892943916) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 62128917192721) (lf 17249067233)) (node (node (lf 46732801155093) (lf 1695939) (lf 46732801155093) (lf 46732801155093)) (lf 1482899) (lf 51132995575837) (lf 3195179)) (node (lf 85837127663781805736230924) (lf 139100906021021) (lf 130857454854310) (lf 3359079)) (node (lf 1351717) (lf 46734412128261) (lf 62129856897071) (lf 16912449543))) (node (node (node (lf 95118293082253) (lf 116560312827956) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651620) (lf 118761551593620) (lf 3252619)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973103861798) (lf 9298167940976811344028) (lf 3506487)) (node (lf 6375858207) (lf 35738356244527) (lf 15638257833) (lf 3506545)) (node (lf 125906229436579) (lf 15637995717) (lf 62129454063665) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 125354795368476) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 1925325) (lf 1900760)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 119311441764505) (lf 3326223)) (node (node (lf 1253401) (lf 126458065109076) (lf 1253401) (lf 1253401)) (lf 1414164371814563866) (lf 53332690051153) (lf 3227973)) (node (lf 35736342732817) (lf 140200551866527) (lf 62129722662957) (lf 10469212167))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 89462576903014139050622984) (lf 15906611405) (lf 210015244501054)) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 14832853147) (lf 3326235)) (node (node (lf 972865490711117960) (lf 131956697071716) (lf 972865490711117960) (lf 972865490711117960)) (lf 68723839311917) (lf 13134568226422339960868) (lf 3211615)) (node (lf 7084274890716363292816) (lf 141300197728433) (lf 132507057627309) (lf 1695879))) (node (node (node (lf 10268778629) (lf 125355869110316) (lf 10268778629) (lf 10268778629)) (lf 32438747488291) (lf 16174948557) (lf 17249050817)) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (lf 1532067) (lf 121510733455517) (lf 3391789)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 1908841) (lf 3539303)) (node (lf 55528357404707) (lf 15369609413) (lf 110621361578709332567638062) (lf 85772107743256))) (node (node (node (lf 139271) (lf 126455917625396) (lf 139271) (lf 139271)) (lf 130304812884133) (lf 52232641372183) (lf 3350935)) (node (node (lf 30238247673875) (lf 14362992726) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036613654) (lf 53332690034775) (lf 3473723)) (node (lf 14966595743) (lf 69823350956087) (lf 1908965) (lf 3219847)) (node (lf 99517145063557) (lf 1044953874766020804) (lf 13577312605488242360368) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1925315) (lf 1711436585126035516)) (node (node (lf 5435957257) (lf 13087752250) (lf 5435957257) (lf 5435957257)) (lf 35737416605737) (lf 14564384921) (lf 3211543)) (node (node (lf 48929945346057) (lf 123159664394326) (lf 48929945346057) (lf 48929945346057)) (lf 35738222026797) (lf 12986944728738600517664) (lf 3195211)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 68726792429613) (lf 11543830572))) (node (node (node (lf 73735) (lf 138549740404776) (lf 73735) (lf 73735)) (lf 97318121808009) (lf 778319) (lf 140754603065534)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (lf 106114751733905) (lf 53332555817045) (lf 3227943)) (node (node (lf 50031738724379) (lf 138553901154406) (lf 50031738724379) (lf 50031738724379)) (lf 95509714816837451367415836) (lf 127558718357668) (lf 3342687)) (node (lf 8265006124671490523280) (lf 1153027620231151776) (lf 8855504637150434525356) (lf 14362402902))) (node (node (node (lf 11342651529) (lf 139649520484396) (lf 11342651529) (lf 11342651529)) (lf 102816082665643) (lf 1744981) (lf 17248952545)) (node (node (lf 99516339658901) (lf 15302418532) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 139103322218701) (lf 3375413)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 62129454227497) (lf 3457387)) (node (lf 29139809902597) (lf 125908377182341) (lf 140203773485287) (lf 100065759117336))) (node (node (node (lf 647199) (lf 102266795671606) (lf 647199) (lf 647199)) (lf 8707709974640019669132) (lf 122060287959238) (lf 3383707)) (node (node (lf 47832447000599) (lf 15302516836) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 69825498701855) (lf 3195197)) (node (lf 12819095703) (lf 34638576148511) (lf 16175145129) (lf 3473789)) (node (lf 125906229502117) (lf 1044953874766020744) (lf 9445818464107210014928) (lf 94568469331996))))) (node (node (node (node (node (lf 548883) (lf 10469531676) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 745551) (lf 827477)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 53332287348821) (lf 3195149)) (node (node (lf 100615582834835) (lf 16912449615) (lf 100615582834835) (lf 100615582834835)) (lf 35737953542169) (lf 122610245099679) (lf 3440961)) (node (lf 35736342749213) (lf 106115691405471) (lf 16040960235) (lf 3408255))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 57727112241189) (lf 5436448781) (lf 140754468831420)) (node (node (lf 14026940553) (lf 123157785346106) (lf 14026940553) (lf 14026940553)) (lf 62125695672337) (lf 1843417) (lf 3424537)) (node (node (lf 84628054252196339615170568) (lf 139652339056726) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 68723570860085) (lf 123709890961569) (lf 3211601)) (node (lf 123708011454623) (lf 96716463925156082222497824) (lf 139104127639781) (lf 12482723847))) (node (node (node (lf 1237127) (lf 105564659515436) (lf 1237127) (lf 1237127)) (lf 1044931881915957384) (lf 1958095) (lf 141304359002337)) (node (node (lf 46731190542357) (lf 138551351017536) (lf 46731190542357) (lf 46731190542357)) (lf 1499317) (lf 53332555767837) (lf 3424553)) (node (lf 981886983952621714) (lf 103916399665309) (lf 1612345848116068390) (lf 3514795)) (node (lf 11208532131) (lf 1614019) (lf 69826572574827) (lf 15436144742))) (node (node (node (lf 42334217805837) (lf 13087703092) (lf 42334217805837) (lf 42334217805837)) (lf 1417261) (lf 119311307415701) (lf 3187075)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 1499191) (lf 139103053652125) (lf 3408183)) (node (lf 6375596059) (lf 9298023808193998979228) (lf 128108608659625) (lf 3441009)) (node (lf 99517145063587) (lf 15503909063) (lf 62129856946257) (lf 10201194520)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 1695949) (lf 17181769944)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 123709622509781) (lf 3244303)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 34638576050203) (lf 9371954918371161129118) (lf 3547567)) (node (lf 18143888220177) (lf 140200686117039) (lf 59930565189677) (lf 3539327))) (node (node (node (lf 13221568645) (lf 13892911144) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 15906513101) (lf 2089087)) (node (node (lf 1812111379) (lf 138550948364346) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 6376104027) (lf 3195163)) (node (node (lf 972865490711134356) (lf 138553498501216) (lf 972865490711134356) (lf 972865490711134356)) (lf 35738221977629) (lf 9445746397716005191840) (lf 3424599)) (node (lf 123708011454621) (lf 11806208975238511067168) (lf 132507057823917) (lf 1105987))) (node (node (node (lf 22541666164741) (lf 116559775957036) (lf 22541666164741) (lf 22541666164741)) (lf 58827026571307) (lf 12396644407632502292496) (lf 17249067201)) (node (node (lf 46731190509573) (lf 14227767363) (lf 46731190509573) (lf 46731190509573)) (lf 1532087) (lf 68725718556701) (lf 3260715)) (node (lf 88521223348365) (lf 106115557138605) (lf 127558852591782) (lf 3424615)) (node (lf 24741763391523) (lf 11953868503918561476612) (lf 69826572574767) (lf 16912539772))) (node (node (node (lf 95118293049477) (lf 117659824472116) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307602444) (lf 120960574849172) (lf 3285391)) (node (node (lf 7822122132367603810436) (lf 14227767375) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1396149973103861782) (lf 9298167940976811278492) (lf 3522871)) (node (lf 10805829787) (lf 69823350956091) (lf 15638257833) (lf 3252619)) (node (lf 99517413531813) (lf 14564253833) (lf 13577312605488510992464) (lf 123155503644696)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 1794255) (lf 17181769944)) (node (node (lf 5435957261) (lf 139650191573046) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 15101272279) (lf 3457297)) (node (node (lf 18143619768341) (lf 131955623329876) (lf 18143619768341) (lf 18143619768341)) (lf 855787295844155546) (lf 53332689952801) (lf 3227975)) (node (lf 53330676293661) (lf 140200551833775) (lf 68727060930637) (lf 10470088732))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582308) (lf 1695823) (lf 1720444884026638398)) (node (node (lf 1220755) (lf 12885549120) (lf 1220755) (lf 1220755)) (lf 106114751783081) (lf 14967070875) (lf 3391773)) (node (node (lf 1269787) (lf 138553766936676) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 130307766132901) (lf 3277151)) (node (lf 8265006124671624773784) (lf 141300197728417) (lf 139104127590605) (lf 14227767303))) (node (node (node (lf 11342520453) (lf 126455380754476) (lf 11342520453) (lf 11342520453)) (lf 58827831861283) (lf 132506252353741) (lf 141304224686305)) (node (node (lf 117108525670547) (lf 15033172035) (lf 117108525670547) (lf 117108525670547)) (lf 1532051) (lf 139103053766813) (lf 3457325)) (node (lf 8117288054694580748428) (lf 139101174472877) (lf 62129454243941) (lf 3211625)) (node (lf 29140078370853) (lf 15369674949) (lf 140203907735787) (lf 92369177608216))) (node (node (node (lf 253969) (lf 131953475846196) (lf 253969) (lf 253969)) (lf 6936768500368374268044) (lf 1540282755513507910) (lf 3449251)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 69825498701915) (lf 3506491)) (node (lf 10671579287) (lf 69823350956079) (lf 15638241449) (lf 3375485)) (node (lf 125906229469349) (lf 972891882010476680) (lf 13577312604388730732592) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 94569274638376) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 1925339) (lf 141304224653533)) (node (node (lf 5436219409) (lf 12482895930) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 15101272277) (lf 3227927)) (node (node (lf 18143619751945) (lf 125358687682646) (lf 18143619751945) (lf 18143619751945)) (lf 35738222026781) (lf 12986944728738332016672) (lf 3244363)) (node (lf 53330676293649) (lf 9371806279240076607646) (lf 59930162339885) (lf 12080021511))) (node (node (node (lf 188423) (lf 139649252048936) (lf 188423) (lf 188423)) (lf 792726454291169416) (lf 909391) (lf 140754602934462)) (node (node (lf 15944596496403) (lf 123158187999296) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827497320616) (lf 68725987057755) (lf 3260711)) (node (node (lf 50029859659795) (lf 139653412798566) (lf 50029859659795) (lf 50029859659795)) (lf 95509714830349899516968988) (lf 1062977070777794724) (lf 3375457)) (node (lf 1335331) (lf 1153027620096835744) (lf 9298240007368015970476) (lf 15033171975))) (node (node (node (lf 6198790635083801870468) (lf 100067638165556) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 6241820693) (lf 17248952513)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 12685058213) (lf 139103322218653) (lf 3391797)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 1621357445551800420) (lf 3260783)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 8855513644349823500462) (lf 102264782405656))) (node (node (node (lf 647215) (lf 105565330604086) (lf 647215) (lf 647215)) (lf 8707709976289488437388) (lf 122060287959190) (lf 3178761)) (node (node (lf 47832446984211) (lf 15435874383) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558569) (lf 105784551419033653416149022) (lf 3277117)) (node (lf 14966579351) (lf 69823216705591) (lf 1908905) (lf 3506557)) (node (lf 125905692565637) (lf 1044953874766004360) (lf 9445818463007429755056) (lf 98966515908636))))) (node (node (node (node (node (lf 548899) (lf 13087506460) (lf 548899) (lf 548899)) (lf 56627600613411) (lf 876623) (lf 827445)) (node (node (lf 1695889) (lf 116560447045686) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 48934106603545) (lf 3244301)) (node (node (lf 118207768879251) (lf 16913129596) (lf 118207768879251) (lf 118207768879251)) (lf 31339638497305) (lf 140202699612319) (lf 3473729)) (node (lf 35736342749209) (lf 106115691372719) (lf 1941613) (lf 3441023))) (node (node (node (lf 4630618117) (lf 11274838056) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 5167947789) (lf 140754468700348)) (node (node (lf 11879587985) (lf 125356808634426) (lf 11879587985) (lf 11879587985)) (lf 35737416572945) (lf 15101272217) (lf 3473689)) (node (node (lf 84628054252200188107210760) (lf 125359358771296) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 33539064438813) (lf 141302345474257) (lf 3375445)) (node (lf 88521223381137) (lf 11806208975238779568176) (lf 139104127639725) (lf 12483354682))) (node (node (node (lf 1368199) (lf 11543273516) (lf 1368199) (lf 1368199)) (lf 1044931881915941000) (lf 1712209) (lf 141304359002305)) (node (node (lf 29138736029701) (lf 139650862661696) (lf 29138736029701) (lf 29138736029701)) (lf 1532085) (lf 53332555702301) (lf 3457321)) (node (lf 1286173) (lf 139100906021045) (lf 13208364209916567142438) (lf 3539297)) (node (lf 1351843) (lf 1630403) (lf 62129856929839) (lf 16107044871))) (node (node (node (lf 9887797112474236461060) (lf 12080242740) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 24741897609229) (lf 120960776315076) (lf 3195139)) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 9298167940976811344076) (lf 3424567)) (node (lf 4228112407) (lf 1564735) (lf 16175145191) (lf 3457393)) (node (lf 125905424130211) (lf 8486466157489704943750) (lf 62129856716849) (lf 13892780056)))) (node (node (node (node (lf 1597573) (lf 117658213859356) (lf 1597573) (lf 1597573)) (lf 30239724199971) (lf 1679555) (lf 2097384)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 14564384981) (lf 3260687)) (node (node (lf 6715326495144419672198) (lf 123159530176596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1414164371881812010) (lf 1843297) (lf 3178821)) (node (lf 35736342732825) (lf 140200686117023) (lf 68727060930661) (lf 10200743943))) (node (node (node (lf 10000375941) (lf 116559507521576) (lf 10000375941) (lf 10000375941)) (lf 26940786647049) (lf 14832738501) (lf 210015244632158)) (node (node (lf 1812127763) (lf 139650460008506) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 6376087579) (lf 3244315)) (node (node (lf 972861642219094152) (lf 139653010145376) (lf 972861642219094152) (lf 972861642219094152)) (lf 68723839311925) (lf 9445746396616225063072) (lf 3490135)) (node (lf 106113677861009) (lf 11806208974138999439392) (lf 139104396091597) (lf 1597575))) (node (node (node (lf 22541666230281) (lf 117659287601196) (lf 22541666230281) (lf 22541666230281)) (lf 32438613270563) (lf 12396716465226540220432) (lf 17249050865)) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (lf 1499299) (lf 139103322218715) (lf 3309867)) (node (lf 121506840682645) (lf 106115557138589) (lf 1071984270166769830) (lf 3457383)) (node (lf 29139809902627) (lf 11953940561512599404548) (lf 69826438324271) (lf 17046683655))) (node (node (node (lf 112710479093893) (lf 123157382692916) (lf 112710479093893) (lf 112710479093893)) (lf 130303739125901) (lf 990910679573102740) (lf 3293443)) (node (node (lf 1237015) (lf 14228774996) (lf 1237015) (lf 1237015)) (lf 1396146674501730326) (lf 9298167940976408625308) (lf 3359035)) (node (lf 10805829783) (lf 35738356211759) (lf 16175145189) (lf 3449251)) (node (lf 95119098552453) (lf 14564237449) (lf 13577312605488510992432) (lf 125354526933016)))) (node (node (node (node (lf 1597587) (lf 131951865233436) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1925327) (lf 17181769944)) (node (node (lf 2214731785) (lf 105565599039546) (lf 2214731785) (lf 2214731785)) (lf 35737416622121) (lf 1777879) (lf 3490065)) (node (node (lf 13745439023113) (lf 138552693194836) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 53332555800609) (lf 3342663)) (node (lf 35736342700049) (lf 140200551833759) (lf 68727060930605) (lf 11274616839))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582280) (lf 663631) (lf 141304358887647)) (node (node (lf 10403111059) (lf 13893107776) (lf 10403111059) (lf 10403111059)) (lf 97318390276241) (lf 122060556427418) (lf 3522845)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810909) (lf 129757943210180) (lf 3293535)) (node (lf 8265006124671624773776) (lf 869299194305052832) (lf 139104127590573) (lf 14228185172))) (node (node (node (lf 92919001391241) (lf 131952938975276) (lf 92919001391241) (lf 92919001391241)) (lf 10994736874783114616866) (lf 16175079633) (lf 141304224686273)) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (lf 837769598329962642) (lf 139103322218709) (lf 3178801)) (node (lf 8117414157133615939732) (lf 139101174472861) (lf 57731273498665) (lf 3359083)) (node (lf 24741763391493) (lf 14295801989) (lf 140203907735783) (lf 94568200896536))) (node (node (node (lf 385041) (lf 138550545711156) (lf 385041) (lf 385041)) (lf 8707709976289488486564) (lf 1540282755513507862) (lf 3482023)) (node (node (lf 30238650343447) (lf 15034081376) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558581) (lf 69825498701911) (lf 3522875)) (node (lf 12819095707) (lf 69823350956063) (lf 15638241449) (lf 3391869)) (node (lf 125905424130181) (lf 1044949476048404616) (lf 132507192107241) (lf 139648178307096)))) (node (node (node (node (lf 872488965) (lf 98967321215016) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 1053962173398220994) (lf 141304224653501)) (node (node (lf 82209907429036952849055752) (lf 13893058618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 15101272277) (lf 3277079)) (node (node (lf 48930482233353) (lf 126458199326806) (lf 48930482233353) (lf 48930482233353)) (lf 68723839311931) (lf 12986944727638820388896) (lf 3260747)) (node (lf 88521357631641) (lf 1581121) (lf 132507057873125) (lf 12080701492))) (node (node (node (lf 319495) (lf 98967589650476) (lf 319495) (lf 319495)) (lf 1044931881915957412) (lf 1712335) (lf 140203706269886)) (node (node (lf 46730922074131) (lf 125357211287616) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 53332555816989) (lf 3309863)) (node (node (lf 10404368998033204142098) (lf 138554572243056) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187765) (lf 1892455) (lf 3408225)) (node (lf 2885984291) (lf 1597507) (lf 9298226494919463764140) (lf 15033491552))) (node (node (node (lf 1155085) (lf 102266661453876) (lf 1155085) (lf 1155085)) (lf 129204227498147) (lf 12544200349672429617172) (lf 17248821441)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 12685058197) (lf 139103053717709) (lf 3473717)) (node (lf 1302559) (lf 139100905906333) (lf 132506789404901) (lf 3285391)) (node (lf 55528088969221) (lf 1630279) (lf 9372026984762365821102) (lf 105563317338136))) (node (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 118761685827734) (lf 3211529)) (node (node (lf 47832447049751) (lf 15436734566) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558553) (lf 140202833862875) (lf 3350935)) (node (lf 14966841503) (lf 69823216705583) (lf 1925227) (lf 3539325)) (node (lf 125906229436549) (lf 647245) (lf 1024101) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251617b82ff0fb1 0x13ce25f84f30a35 0x131e22484c70a3d 0x3fe07f84f908ed) (w 0x251e07d848908f1 0x6a4a4c20d0a85 0x1dc436b441b8836 0x1de436e46d78d12)) (q (w 0x252e1a886248dbb 0x102c334876d0e39 0x2141cc494d8012 0x1de4394494f8106) (w 0x254633c870a8e53 0x24334c66b0cd1 0x1a409c86870cd7 0x199c3b9868a8d0f))) (q (q (w 0x4dc4a9c00900fe 0x52c0a480630272 0x255e3b7870492ab 0x1b8a4acc57b0c1d) (w 0x2576380895b8f06 0x8341d2895f85d6 0x1d2a4b0c2fd0536 0x128c30849638f06)) (q (w 0x1dde3bc877692cb 0x7ec29c49678e06 0x19cc34945ad8b5a 0x25a638b869380fe) (w 0x14434487710cf9 0x19e4370496b80fe 0x25b63c187008dc3 0x1e1c4b7c76f0e59)))) (q (q (q (w 0x1b9e3b786e692e3 0x19e43c649738f0e 0x25de0c783ae92eb 0x11da4bcc4f70a35) (w 0x43a33dc67b0e56 0x152a4bdc175016e 0x1dbc3c3497d8aca 0xc241d6497f8e9a)) (q (w 0x260e3c187809303 0x146a4c2c1950755 0x1bb24c3c4c5032a 0x1dbc3a646ed8cf2) (w 0x1c2c4ba86328e9b 0x1e064b687808e17 0x260c3b1496d8c62 0x26262f7862f12eb))) (q (q (w 0x1d0a4c5c4a30c25 0x263638487438e8a 0x1584307498f8a36 0x264e26b84689323) (w 0x264a4cac4e30c4d 0x15bc3064993893e 0x266626c8468932f 0x102c34587730e35)) (q (w 0x172c2e1899b80fe 0x1b8c3c186a08b87 0x1d8a371c1230b97 0x1244308499d8f06) (w 0x26864ad86c0933f 0x25824d1c9830e79 0x1e041d549a586d2 0x26a62b0860c934f))))) (q (q (q (q (w 0x1af24d5c96d074d 0x12ac30b46bd8ebe 0x243c3258918935b 0x26c6071812e935f) (w 0x26ce430865310ed 0x4c24d8c4ab1361 0x1b320d8c4a70362 0x185a253c6b10ebe)) (q (w 0x1e9c00d46cd8ae6 0x23bc048489b9136 0x194c30b49b58f6e 0x26e63288616936f) (w 0x233c00d49bb894a 0x15f43278616919f 0x185a4dfc4a1137b 0x1dcc36546178afa))) (q (q (w 0x1b7438146cb8d36 0x15cc30949c185b6 0x27162db86249387 0x1b4a4e3c4830c25) (w 0x1dcc35646d38ef2 0x270a4e4c69b0d5b 0x12ac30949cb8956 0x19d633a8740939b)) (q (w 0xfec1fc842907b9 0x273e2d886248853 0x12ac4e8c57d0c25 0x2756255812e93a7) (w 0x2423a4c7790e91 0x1da436a49d7856a 0x1ade33c86b68dab 0xfea4dbc4ab136d)))) (q (q (q (w 0x2424ecc43f0882 0xbd24edc28d02e2 0x2424eec219070e 0xf1c1fc4385870a) (w 0xe2c31d49df878a 0xfe41e884588717 0xf5429d49e187f6 0x2796329860e93c7)) (q (w 0x15f44f3c4a10c25 0x27864f0842893d3 0x24424f5c3e508fd 0x11624f6c6070c12) (w 0x27641fc83fb07a6 0x27c62eb863a93df 0x188a4f9c4a91371 0x6ca217c431085e))) (q (q (w 0x6ce295852f02e6 0x14e2295c7790d69 0x27d60fd86b58b6e 0x20ec4fbc6530c21) (w 0x21ac302887093f3 0xcbc42c49fb93da 0x180c48b49fd8656 0x4ba500c60913ff)) (q (w 0xcbc3fa4a0381ba 0x281e320860c940b 0x1d2a501c4a31405 0x130c28f474b933a) (w 0xe341c78090933b 0x282e4c187749413 0x283619583191085 0x138c507c3570c4d)))))) (q (q (q (q (q (w 0x284e25286129423 0x15e43064a158afa 0x28662be89ac942f 0x18ca50dc34b0c4d) (w 0xe0c1c24a1d89ee 0xe1633987208707 0x374339c4e308d1 0x28861be88c6943f)) (q (w 0x1914511c5010c79 0x289e18d88ac944b 0x189a514c9c1075d 0x1c6c2054a2b8c82) (w 0x28b62be89e48e37 0x14da517c6470c49 0xdf41764a3187aa 0xcb417b8a289467))) (q (q (w 0x5e425a850c946b 0x26404b83ac82f3 0x6d404181ba8133 0x17242ac8948836b) (w 0xab422585f48377 0x28de3b98666896b 0x28e62e484f70c69 0x1c6633287190815)) (q (w 0x28ee053828f0121 0x14da51ec0e108d5 0xdcc1d34a3f8b3e 0x7dc1ed853a9483) (w 0xf542b1853a9487 0x291e1a88626948b 0x242517c351145d 0x90a524c173014e)))) (q (q (q (w 0x1132525c57503ee 0x1fc34486650e46 0x19963c1872a889b 0x11b2395c49f08dd) (w 0x19743074a4d89a2 0x83411a4a4f8ade 0xfc1774a518aae 0x8341754a53807a)) (q (w 0xf942b1854c94ab 0xd24130827a94af 0x296e4ab86a494b3 0x1aa252ec3d90a75) (w 0xde417546a98e8a 0x19b438f4a5f8412 0xc6c1d3466d8816 0x75e0eb82388e3f))) (q (q (w 0x14e2530c5b90c55 0x12a430845658aca 0x299625286cc94c7 0x183a533c49b0c21) (w 0x19445314a698aea 0x29b6255861094d7 0x48a537c4970c21 0x21e2538c48b0336)) (q (w 0x42c23f4a738c12 0x29de0c783a894eb 0x29da38ec71d0815 0xf7c2a64a77863a) (w 0x255e4ab86c494f3 0x24ba53dc239075a 0x193c4ac4a7d8ca2 0x2a064c6851e94ff))))) (q (q (q (q (w 0x8e2362c76f0d89 0x15cc29b4a8392ae 0x2a1e3028936950b 0x1842544c9510755) (w 0x19dc3634a8b8ca2 0x1b1e2b98a868cef 0x1832546c4a50c21 0x1b9c52a4a8f8ad2)) (q (w 0x12843064a918e0a 0x12842334a938aa6 0x1a2e345807e952b 0x184254bc305118d) (w 0x19e43554a99893e 0x1a963b786a48cf3 0x1842355c56f0a71 0x1fa3b7c49f0cbe))) (q (q (w 0xacc04846d78dae 0x163c49b4a9b8572 0x2a7e07d82ec953b 0x15ec2ba8a9d1281) (w 0x2a861018236953b 0x254a551c4950c21 0x2a82552c0f701e6 0x2a861fd854f0096)) (q (w 0x2a9e2bc84a50c29 0xe94554c95d153d 0xfe2555c2ff06d2 0x2ab6255857d00b6) (w 0x1caa557c34f05c5 0x134425b472b89b2 0x49c52d83ae9563 0x18442bc86609567)))) (q (q (q (w 0x25741d44ab58c26 0x102a55cca9f156f 0x19d439647218e42 0x11dc396c51b0ceb) (w 0x152255dc0fb0322 0x1db43404abd8bae 0x1c4e3b687128d03 0x198e3b886630011)) (q (w 0x11f255fc1f70a71 0x2b0e0778ac189e2 0x11f2562c7a70121 0x10442754ac781de) (w 0x15c429b44eb89de 0x166c2cb893289df 0x2b2608581308ae3 0xe561ca83970121))) (q (q (w 0x20d21cbc2bb13ad 0x2424ebc1e103aa 0x11ea1c3c389070e 0x11042a743898962) (w 0x41c23e4acb888a 0xf761e283dc820f 0x229445784f71145 0x2b3e0ee8852959b)) (q (w 0x1c3a347c75f0d1d 0xf942404ad18e32 0x2b5610182ea95a7 0x18ea56bc1f10a79) (w 0x161431c4ad98b0a 0x2b1644f8ac495b7 0x95a56ec4b10c79 0x11ea001c13f0006))))))) (q (q (q (q (q (q (w 0xe143684adf89e2 0x1aba1c2c2570816 0x102e09f80090cd2 0x1bba334c0a713b5) (w 0x1c3437b46d18f06 0x1bde13182748ddf 0xbba333c6670011 0x170431f470d81f6)) (q (w 0x2451b869a93b7 0x1a3c03f469b8202 0x28de07d84768d1f 0x150a570c3e50a91) (w 0x1144bd4ae38b92 0x5e6221817892f7 0xf9a2f0c4450bc1 0x110c28543e7878e))) (q (q (w 0x177e22285de8a17 0x882286c4430a19 0x11c10f4221808e 0x177622285dc843f) (w 0x442087c045021d 0x10fc22c4111808a 0x176021805c88b3 0x28ea524c4431491)) (q (w 0x196c5534a3b888a 0x40601e8100954f 0xf82081c03d0205 0x1041f143e18082) (w 0x14601d805087c7 0x13f21e6c3c10799 0x10f42e844fd8876 0xf3e1e083ce8ba3)))) (q (q (q (w 0x174a227c437089d 0xfc10945d3887a 0x84601f82108427 0x27aa52cc5a714b1) (w 0x121c51b4ae5892e 0x25ae01d896a95cf 0x2692214c9df0851 0xf455249a58636)) (q (w 0x277e4ef89e0954b 0x224aac32712a9 0x19bc00446718ce2 0x19be346807e8013) (w 0x1fa344c68900fd 0x1a5c04f407f8d22 0x27e34a809e8d1b 0x70a058c6990161))) (q (q (w 0x1d642c141c38d72 0x1a563ad85828d23 0x2c22c1c7570b05 0x1e0c2c140b18f06) (w 0x1a5e3b4874e8b07 0x27a34cc7690ecd 0x1da434a409f8ed2 0x1ae63a2872e8d2b)) (q (w 0x1bc2346c7450d19 0x1de40e146f18ef2 0x1a463bc86908387 0x1a22364c7710d91) (w 0x1dcc34246898ee2 0x1bee3b986fa8d0b 0x199a388c7730e21 0x1dcc38d46678ee6))))) (q (q (q (q (w 0x1c563b687148e37 0x1aea34ec76d0d39 0x1d7c3ae46bb8eda 0x1cde39c87368e5f) (w 0x1fa004c7390011 0x1bfc359407f8e72 0x19c637f86708d67 0x6a1e2c3c50035)) (q (w 0xefc00d440f881e 0xf1e1e3801a877f 0x6a20cc4190035 0x212400d46ff9196) (w 0x1d16414801a8e73 0x6a3a7c8eb0035 0x201c00d475791b6 0x1d6e46f801a8eb3))) (q (q (w 0x6a3aec8d30035 0x22cc00d475f90ca 0x1da6440801a8ecf 0x6a3b6c7e30035) (w 0x235c00d477191ce 0x6e471801a8ee7 0x107a00bc017083d 0x6420f400f801e)) (q (w 0x107e3d7841e8033 0xf8a1f0c3c307c1 0x10e41f043c38786 0xf0e21c83c287c3) (w 0xf9a1f1c7b30dfd 0x1eb41df43e78882 0xf1e02483c6877f 0x1ce220fc7b3083d)))) (q (q (q (w 0x1e643a246ff8f36 0x1d163e8874e8e73 0x1d623a7c7c30ead 0x1f143ad47578f2a) (w 0x1d6e3dd875c8eb3 0x1d7a3aec7b7119d 0x1eac3b3475f8f3e 0x1da63d187688ecf)) (q (w 0x1dc23b6c7910ed9 0x1efc3b947718f9a 0x6e3e4801a8ee7 0x11b23bcc9ef13bd) (w 0x5c3ae446d878a 0x974130800f0f07 0x1ef44a9425d91de 0x4423cac8d511ea))) (q (q (w 0x254a05bc175016e 0x15223cdc82b104e 0x82417545db8bb6 0xb2c164875c8f5b) (w 0x1ece0778ae48f5f 0x190448c87b79466 0x1f8e24b890c8f7f 0xc9c0c7829b1556)) (q (w 0x20a604182be900f 0x189a146c28d073a 0x21aa1cec3510ca6 0x164c2fa48498f5e) (w 0x159c3f787f310cb 0x18344d484470aa6 0x1832440c6510a5e 0xbaa459c64f0ace)))))) (q (q (q (q (q (w 0x92c18748cb840a 0xcc442148cf954a 0xf0455248d3863a 0x131428f845f086e) (w 0x237455248d7818a 0x1944306856911fa 0x3dc07988d70f2a 0x256c4d287ad1196)) (q (w 0x1d0c38187290e02 0x13c02681230e12 0xebc38286a50252 0x1e560c780c50536) (w 0x227444c87ad1549 0x1c044ad87951196 0x48c094804f009a 0xa6c1d787050d4a))) (q (q (w 0x233a46bc0c5031e 0x239448288ad1196 0x1c04368895b11ae 0x4a4027804d0246) (w 0xa6c1d787050d4a 0x8d2465c18f018a 0x19040e6860d0aa6 0x226444e88af154a)) (q (w 0xdcc1b782e7115a 0x13436288cb06d2 0x1a940918129009e 0x63c14d83af0e0a) (w 0x3bc4f542e7818a 0x2954091884f10aa 0x1c144ad86a5153e 0x210c1b48a770e02)))) (q (q (q (w 0x232e062818f05ce 0x18c422585811335 0x146c18784fb09ea 0x65426387f70a3e) (w 0x1fb43f98641098a 0x15a444088b30c1a 0x1d0c52a87ad0fe2 0x256c36889830d32)) (q (w 0xe9c38087070e12 0x1e3c3f2829b06d2 0x1f5c3fa87dd0fc2 0x219441c48cb9196) (w 0x1b3422b8553106a 0x20cc328852f0c1a 0x18404d814b098a 0x181441a44578542))) (q (q (w 0x20cc32886cd10cb 0x235e031814b098a 0x233c4b5820f05d5 0x4a407b845711ae) (w 0x14ac35286990246 0x1c14383895b0da2 0x3140c787010e06 0x1f5441d836914ee)) (q (w 0x2074411882b104e 0x1edc40d420f9196 0x20542b4860d0c82 0x256c54f8a55101e) (w 0xa6c1b483a70e02 0x20043e987f91032 0x2002107c20f0ff6 0x115e46987fb0636))))) (q (q (q (q (w 0x232e17e82ff0fa9 0x15cc11c81d91261 0x24a2467c5530ad2 0x1834328891b13d6) (w 0xbb4077811b119e 0x250a469c4870916 0x183446bc64b0f6e 0x248c496893b0ad2)) (q (w 0x2694245848711a6 0x1b14380895b06d2 0xa6c0c783af0e0a 0x22a40ec8a5091a7) (w 0x18343668569114e 0x234c45688a50ca2 0x122c1d787050d8a 0x1fda46dc29b031e))) (q (q (w 0x15a430686410f6e 0x22043f684850fd6 0x256c34c8a550fe2 0xda41d387010e0e) (w 0xa6c46d87f50fba 0x18342b4885491b7 0x256c32888df94aa 0x29dc245870110a2)) (q (w 0x216442187d706d2 0xa8c2fa48db91b6 0x20d422388390b26 0x1b3429785530af2) (w 0x20cc34c86510c1a 0xda453b848b0e0e 0x207441187d51076 0x2052471c8cb11b6)))) (q (q (q (w 0x256c3068a550ad2 0xe9c40887010ca2 0x206414d83690916 0x1fec40087d30ff2) (w 0x115c465820f11c6 0x238e302888c841f 0x2b0428d48e78d9a 0x239c328888b098a)) (q (w 0x25e2475c0ef1112 0x19044458895098a 0x23ac47389df8ca2 0x1c1435280c50246) (w 0x63c1d787090e86 0x239a475c3090536 0x23ac245888b0ca2 0x224c41087db0ffe))) (q (q (w 0x212422b820f1082 0x225c4fb88ac841f 0x4942e58a3291d7 0x8dc10688ce93c3) (w 0x181445f48cf8aa6 0x2ba6302893493df 0x256c52a8ae51181 0x278409480ef0d42)) (q (w 0x8145524aeb86fa 0x2bbe17587ad15db 0x2bc6027804d12b6 0x147c1e4844707f9) (w 0x2bce393873d08be 0x2bcc4ad8af11465 0x22ea57ac37d0096 0x27864f08aeb01f6)))))))) (q (q (q (q (q (q (q (w 0x2bd4575c57313dd 0x314262819113c2 0x22d440188c7117a 0x194c32886411162) (w 0x19dc467861295ef 0x2ba2353c1290d4e 0x1a9c57a8af98ae6 0x24fc2628191053e)) (q (w 0x197c32e8943125a 0x241446280c50c9a 0x184457b881911ca 0x92c4a946a791d6) (w 0x814030895491d7 0xbac3d68af58296 0x1a84351895b0a56 0x1fd44fb87de95ef))) (q (q (w 0x21644fb884495f7 0x27e64fc882495fb 0x2bfe32986511179 0x2bfc462865f1259) (w 0xc04353848b0c22 0x224c4fb887c8d4f 0x2bec57e89f90d4e 0x4fa107c849041e)) (q (w 0x12bc20546a78d5e 0xc3c1888633049e 0x23c41b48af08817 0x48c07d88a311a2) (w 0x1c0438286a50252 0xc04062818f075e 0x66c55549f98536 0x27e44008811101e)))) (q (q (q (w 0x115c24184a5092e 0x291c43649f98536 0x291c4374afb9176 0xe7442f4afd917a) (w 0x200a580c897115a 0x18f2581c7fd148e 0x2bdc4638b0586ce 0x2aec09184f109ee)) (q (w 0x22d445e84c50322 0x31418087a91162 0x18f443c4b0781f6 0x189c54f835106ce) (w 0x13c427b86a112b6 0x13140c88abb0246 0x2bf607d80c515fa 0x2c1a584c4f71575))) (q (q (w 0x129424b8afb15fa 0x2c0418084831606 0xde457a82ee95f7 0x1a8c57b895b0a56) (w 0x64407d81230d42 0x125c4968923098a 0x239448280c5094a 0xc0424188190f96)) (q (w 0x2c2445d4af59602 0x13144638afd892e 0x194c57f86411006 0x2bd62418af515f6) (w 0x200c40c86531605 0x2bd65808af5064e 0x2bb257dc4f10a35 0x27e457a4aed8412))))) (q (q (q (q (w 0x3343354b039092 0x1fcc225866f12aa 0x8143fb86390bae 0xbac27884f701fa) (w 0x3fc28f851b05da 0x1fb43f584c5032a 0x1f8424184a5092e 0x14ac33287e50f1e)) (q (w 0x1eb438487430e06 0x1c044ad8a550fe2 0xda4193829b074e 0x5a427a899a819b) (w 0x147c28d82510896 0x654519830f098e 0x1fb43fb87f3098a 0x33432886410c9e))) (q (q (w 0x256c36887430f5a 0xda41d387010e12 0x1f84241829b1196 0x33619387e50f1e) (w 0x1f4c066839d0fbd 0x2c0c3fa87dd0fb2 0xc3a07ec20f1092 0xd9c344866304a6)) (q (w 0x22541e7863d0e1e 0x13c427b84250c0a 0x147c28d814b08be 0x13144ef80f501f2) (w 0x129424b888b1112 0x4a4091804d009e 0x14ac39486a50e86 0x1c0c38287090da2)))) (q (q (q (w 0xa6c0c783af0e02 0x1e8443f84830612 0x3fe19380c51106 0x3fc129c39d10f9) (w 0x224c3ed887b0ffe 0x83c42480fd10ba 0x1a9407d8a7081fb 0x125c3828851109e)) (q (w 0x210c1b48a77094a 0x109618087fb018a 0x2104212839d1089 0x3f442c883f0fae) (w 0x20c207ec20f1092 0x1c044ad8a9f092e 0x1f54465836914ee 0x175c1ce88248baf))) (q (q (w 0x208c41087f91076 0x3f610780fd103e 0x189a107c0190f05 0x295448689130f7e) (w 0x29dc380895b153e 0x245c406836906b6 0x1e0e450886b0fd2 0x1efe46a88f515dd)) (q (w 0x117c21b83c115dd 0x13c3df84c50a3e 0x3140948123009a 0x24a43db892e8f7f) (w 0x19043df848b1236 0x1d0c38187290ca2 0x256c54f8a550e12 0x29dc38286a50e02)))))) (q (q (q (q (q (w 0x2bba424c18f06d2 0x4a4091804d009e 0x122c46b892c92ab 0x235e491893b12aa) (w 0x184442488e5120a 0x256c3528a9f14aa 0x63c53b87010e0a 0x277e1b488cb018a)) (q (w 0x2c0e00c80170ead 0x28cc40787b31029 0x1c044ad8a9f14aa 0x205c0cd82a9075a) (w 0x193c583c8111036 0xd6c31386510c82 0xda44ef87fd1032 0x5c44d49df9196))) (q (q (w 0xf941fa4b098032 0xf240258447159a 0x4a428f851b1152 0x1a943a181bb08be) (w 0x1c1438489630e52 0xaa41d687010e06 0x22ac24584c506e6 0x190432788a5115e)) (q (w 0x63c1ad86270ca2 0x2004456885f018a 0x4024efc8cb13be 0x160412b84f70d96) (w 0x8241028139026e 0xc4418786310c66 0x1b444c18a3305d6 0xaa4520870112b6)))) (q (q (q (w 0x193c3f687f70fe6 0xc7431386510c82 0x1f643e9836906b6 0x9944ef87f50fba) (w 0x1b2e46587831196 0x1604102813b0709 0xbac1888631050e 0x246448a84c7061e)) (q (w 0x1b444c18743121e 0x1944320864f12b6 0x29dc31387010e12 0xda41ad831d031e) (w 0x23344768917101a 0x1e0e13288a110d6 0x277e24184a50f7d 0x277a585c49710d9))) (q (q (w 0x256c39486a50e86 0x1c0438187050e12 0x277e1b4818f14ee 0x1ff4586c35b0c4d) (w 0x1d0c3df49df93be 0x1c244ad87290d4a 0x2c3e38087030e0a 0x2c461b4818f14ee)) (q (w 0x256c54f8497101d 0x66c15483ad0e02 0x193c5888811102e 0x120c1b489df0ca2) (w 0x146c24b8acc93bf 0xaa41d687090e86 0x22bc45584c506e6 0x1944320864f114a))))) (q (q (q (q (w 0x217c0c7835b0c4e 0x277e24189df1002 0x2a7c589c4971245 0xea4380895b162b) (w 0x22b418e818f06d2 0x120c3c189df1032 0x277e165876c8f07 0x1e0c3ec8b178592)) (q (w 0x28ca365c8cb0d96 0x1e0e1be830115de 0x2bfc262848315f9 0x2bbe3298641118e) (w 0x1c7a07ec2e501f9 0x256c52a471f8536 0xc44378870295fb 0x2c6614d831b074e))) (q (q (w 0x564369805f04d9 0x2c641d381350e06 0xeb258dc29b0636 0x215c58ec19b0552) (w 0x13f258fc71f10a2 0x13c0cb809f0896 0x1cbc34787330ba2 0x4fc02f86b10d5a)) (q (w 0x4d4257825102b2 0xa6c18d8b19061e 0x215204fc43d028e 0x82404f884f15ca) (w 0x18cc07780f301ee 0x28cc52982eb0c62 0x5661b48a55153e 0x55c4bd81790901)))) (q (q (q (w 0x122c1f289550176 0x242449e88e90336 0x56448c8925125e 0x260c3528a9f14aa) (w 0x1c14383895b0da2 0xb941b48b1f0e02 0x1ecc451472f86ba 0x22a44aaca9f05da)) (q (w 0x1c044ad89630376 0x66c1b98b21875a 0x229445788ab0536 0x1ecc4394b239086) (w 0x2aac4b08a3310da 0xa6c18d819b12b6 0x20fc43788790e02 0x2c8c1b4872f163e))) (q (q (w 0x184432886410c9e 0x76458d472f9196 0x18ac4d485870fde 0x4fc4e481008c57) (w 0x5a427b84f5015e 0x1fdc51986331632 0x1fb431586410203 0x1a6452a87f11102)) (q (w 0x1c04383895b1306 0xc6c1b4835d074e 0x1f5c3ee87d90536 0x18ae465872f028e) (w 0x1cbe00b80190dfd 0x18cc07980f7013d 0x2a7c5198a530c62 0x27e1b487ad14aa))))))) (q (q (q (q (q (q (w 0x564440c4971249 0x256c3688983153e 0x193c58f87010e0e 0xda431386510c82) (w 0x27262b3860e82b3 0x1c044ad8a9f1615 0xd7441f871f1617 0xda431588cb02b2)) (q (w 0x190408087ec82b3 0x256c4c186270ca2 0x1f6438f835d0e02 0x232c1b481590fae) (w 0xd743134101828e 0x22ac0cd8b2082b3 0x190432788a5115e 0x18ae14d81590ca2))) (q (q (w 0x18ac1b98a2b115d 0x210c3ee885f06ba 0x3f607e88cb0202 0x2bc2080c8050815) (w 0x18342b488cf11ba 0x295438286c50536 0xda438f870112b6 0x18ac4fc88068c57)) (q (w 0x3cc07b843d0202 0x115c5198a530c62 0x1c044c186d112b6 0x2482315c3690e3e) (w 0x17e42fa89410a02 0x161c297852d088e 0x122c3ca452d8aa6 0x15a448988151252)))) (q (q (q (w 0xa6c22b860d0a5a 0x295454f87070d32 0xda438f870112b6 0x2032296c62b0c46) (w 0x14b629689f9100e 0x1094380895b11bd 0x14b43fd884d14ee 0x2a3c3f8452d86d2)) (q (w 0x1c7c380895b14aa 0x1f5c3f487d3019a 0x3f400e88cb0a5a 0x2b94489452d86d2) (w 0x3dc0808849121a 0x28cc52980ef01e6 0x2a7c4c186d108ae 0x2c7c380895b14aa))) (q (q (w 0x4061b4864f0ca2 0x40440d88491231 0x109446d41018c82 0x4043fd884d1622) (w 0x2532080c65108ae 0xc3c263820504a2 0x1d0c09c813b05d6 0x1c2458c895b0da2)) (q (w 0x1c7c46d81950e02 0x1f4c3f687f3019a 0x1fa43f0878f0fca 0x194432781010fae) (w 0x7446583690a5a 0xb9a066c45701fa 0x22843ee89f911b6 0x115c06688011086))))) (q (q (q (q (w 0x29bc43640cd9196 0x256c54f862706ba 0x232c1b4871f0e02 0x3dc431840a8203) (w 0x28cc529835d01e6 0x1c1c18d8147013e 0x1c044c186d112b6 0x120204fc3690e3e)) (q (w 0x25ec0bc83e51102 0x24f41ae80e502ae 0x190404f8879124a 0x2a7c52a81010ca2) (w 0xb9438f870112b6 0x27e1b4801d1196 0x3940ae803105c5 0x27c41f810186ba))) (q (q (w 0x27c08087d8813f 0x27c080885e813f 0x29da04fc0fd019a 0x189c1ad87fd1616) (w 0xda404f88cb0c22 0x243678256819b 0x3cc03b82050b02 0x1e0c175830f0c62)) (q (w 0x256c36889831466 0x246418e8a770e02 0x1ed446688ed101a 0x2124583400986d2) (w 0x232c365801d0012 0x1904328836904ca 0x1de04f80cd0c9e 0x2bc10284f70d35)))) (q (q (q (w 0xbac188863302d2 0x256c36889831466 0x1fcc1548a410e02 0x190432787ed0fee) (w 0xc7400e86270ca2 0x1e3c3e9835b0d96 0xda403b87d90fc2 0xeb203bc09f1196)) (q (w 0x122c1b982a9161e 0x193c45288af1156 0xd6c31386510c82 0x22843ee885f031e) (w 0x27c46580771002 0x194423e891a80ef 0x24845728938819b 0x406224899a81fb))) (q (q (w 0x24742ad85f5096a 0xaa42e2847d11a2 0x10f42c385b701fa 0x10962b4854a82f3) (w 0x33427a81790c51 0x1a64318863309e2 0x193c38087071306 0x5e65728928819b)) (q (w 0x295454f852d9236 0x14be1b48a3301de 0x66c1d682a901f9 0x3dc10480cd0a5e) (w 0x28cc1758a5301de 0x295454f864f0ca2 0x15a455040cd86d2 0x17d42e0844707ca)))))) (q (q (q (q (q (w 0x1b1434c855b0bde 0x16dc3828707126e 0xaa431483ad0b0e 0x24bc49e89410336) (w 0x2a7c52a80cd124a 0x193c320865106d2 0x243c58e8914819b 0x156c1e7845e81fb)) (q (w 0x8cc11a811f023a 0x95c0008205037e 0x100c25684af0626 0x3ec1e184788003) (w 0x1c5c00084fd090e 0x1a4c38786cf0e6a 0x65c344807f0d1e 0x17242e283ad030e))) (q (q (w 0x1ef449582a90b9a 0x48a000c43d06d2 0x2b609f80ad01e6 0x34c0ab897b08f9) (w 0x160412b81bd0036 0x1b3c35880ad0626 0x24843e3807f0d1e 0xa9c14b82a910ea)) (q (w 0x13dc27d84f5075a 0x13c4000819b0916 0xb943188633087a 0x2502000c369028e) (w 0x3f4000892f163a 0x1aa435c87010f0e 0x1b9c37887290cee 0x1b9437486eb12b6)))) (q (q (q (w 0x3bc519400186d2 0x99400080cc8807 0x193c320865106be 0xb2416587728003) (w 0x152c48f40cd90de 0x260c31885c1092e 0xb2c00d44ad8e02 0x12b2297c8750592)) (q (w 0x295444082eb0406 0x14bc15483ad153e 0x256c066819b06d2 0x14bc15483ad0e02) (w 0x430580cd0336 0x193c320865106d2 0x1e0c02781288003 0x1c04382895b0d4a))) (q (q (w 0x66c24582a9075a 0x21ac437887910ea 0x2ec072886310ce 0x400e806d02ba) (w 0x189c32886410c9e 0x61b4835f1196 0x33603680e502b9 0xd7c00087d9162e)) (q (w 0xdcc1548b208003 0x229445788ab0336 0x189c32886410c9e 0x1dc1af80010fba) (w 0x1dc2000c8cb013e 0x55c05c80778592 0x2e60698076813f 0xd640668359013e))))) (q (q (q (q (w 0x2a7c52a88d6895b 0x1c04382895b0d4a 0x20640c780c514ee 0x241447288cb095a) (w 0x1844256c3690fea 0x18cc27b8b128a5f 0x174a2fcc6e70f0e 0x150c0a080170afe)) (q (w 0x1c40de83c30ee2 0x57433587610e2e 0x1fc349866f02ae 0x2fc06482270462) (w 0x29c409384f90176 0x2c4c07d8ae7128e 0xa9c14b82a90bf2 0x1f2c48b819b075a))) (q (q (w 0x1fd4483890511ca 0x1ba434b848306d2 0x1c0437586b90d52 0x1d842e8407192b6) (w 0xc4c143858100fe 0x129449641418c62 0x14bc58a835900e2 0x245c1b487f51196)) (q (w 0x1832038c359019a 0x8c62b480cd892e 0x295449182879276 0x29dc380895b153e) (w 0x232c25680711032 0x1c61b487f5122e 0x1d620580750f05 0x80c0258a570851)))) (q (q (q (w 0x11fc07782e9024e 0x24ec491856907ca 0x66c2458a9f14aa 0x256c38286a5122e) (w 0xba61b4871f0e02 0x4fc27e86b30e75 0x18cc07980f7095e 0x192c4a18a331632)) (q (w 0x2a7c4c182e9125a 0xda438f870112b6 0x28cc079807485d3 0x1bc22c83fa80eb) (w 0x49c0aa80830096 0x11fc077897b021e 0x66c245856907ca 0x250c3258649125a))) (q (q (w 0x3400e80e500ea 0x245c1728a8f05d2 0xc6c48288e50f96 0x1c1435289830da2) (w 0x2a7c52a893b1246 0xda438f870112b6 0x248c24b81470fea 0x1c7c380895b153e)) (q (w 0xb9a006c7f506d2 0x3440c89f911a6 0x21dc03888590636 0x448b87f5115a) (w 0x18243f440019196 0x4fc2538256801b 0x8241028581095e 0x18cc31880f301ee))))))))) (q (q (q (q (q (q (q (q (w 0x28cc175830f0622 0x1c044ad86d11306 0x193c304891901fa 0xd7c31386510c82) (w 0x9941b48319028e 0x22ca037c8cb001a 0x204440b8071892a 0x203c40a819b0552)) (q (w 0x295453b83a9074e 0x1b744ad8703153e 0x244a07ec3690db6 0x2452a86411322) (w 0x1c044f681db12b6 0x20340618a7705b6 0x3403780fd0c12 0xda418c88cb04ca))) (q (q (w 0x214403888568013 0x213c42a819b0552 0x295438f83a9074e 0x1b744ad8703153e) (w 0x2642037c3690db6 0x1d448989190c82 0x260c06180c714aa 0xb6c4f6895b0da2)) (q (w 0x213438f81d50e02 0x18243da88cd11da 0xda4004800d00de 0x2282004c8cb0632) (w 0x1852004c0090c12 0x24500406f892a 0xd5431340018002 0xe7400687d88013)))) (q (q (q (w 0x25cc31840718fbe 0x1d610485cd05d6 0x66419e86fb0d15 0x147a063c1910312) (w 0x1a3c336844b0982 0x18c427d84f50b8a 0x1b9c3a187870c66 0x1ecc46040fd8dd6)) (q (w 0x2a7c52a8a331176 0x1ea437e80fd02ab 0x1d424588b51162 0x172446042e78602) (w 0x2bcc3c385690c62 0x13c3c1895b0dce 0x13144f0804b009a 0xcf4174c0c515de))) (q (q (w 0x22c43d480c705ce 0x1d457f848b116a 0x1904463864f1186 0xa063c3010ca6) (w 0x18cc31884af0b02 0x1bc43c38311061e 0x554001c6e50dce 0x1a3c03f86b10d9e)) (q (w 0x1ea40c881890332 0xb9e1808075116a 0x18cc0b284af0159 0x1aa43c386b10622) (w 0x1bac37380fd0de2 0x1ea40aa848b0dca 0xc0403a88b51162 0x230c06382e705d2))))) (q (q (q (q (w 0x22c445a848b118e 0x194c57f86410c9e 0x2c3432988b90602 0x26cc00440ad84ca) (w 0x190451040c790c2 0x31c58680ad0ca6 0xf942b48548815b 0x172445d88c1018f)) (q (w 0x18cc31884f70b82 0x231c0aa86e70f0e 0x2bfc320864f1186 0x1d9a07ec3010ca6) (w 0x55600c8017001e 0xd740b2caf50c21 0x22e407e82e78c4e 0x2182174c861108a))) (q (q (w 0xb9e45c884505ce 0x1d7a174c0ad05d1 0x102e00c8017001e 0x20fc313835702c9) (w 0x3f4174839d10d6 0x190446342e9815a 0xb9e17384a78ca6 0xd5c4358165107d)) (q (w 0x129c31382e7073a 0x2b605682e906fa 0x1d3a0b2c6091171 0x3c39742e7802e) (w 0xc040c887be85d3 0xba2256c48b0a1e 0x14be42588570b5e 0xb6c50780c31019)))) (q (q (q (w 0x2442683210dba 0xa74030826c8643 0x93c55282ec8ba3 0x9b4135806100c6) (w 0x30c16d86df0daa 0xa7c4e489148ba7 0x295448987ad0ba6 0x20340ea83210dca)) (q (w 0x182446688ed109a 0xc5c1aa83570b0e 0x3f40b286270c46 0x2a9405840fd8602) (w 0x18c186824f0cd6 0xde4337826d04d6 0x16a44fd40b186f6 0x1744058829f122a))) (q (q (w 0xb6c36d86df0daa 0xd5c0ea880d0186 0x23b445c8009109a 0x161c30487b5119a) (w 0x129c3138623062e 0x2b416c80fd06fa 0x2600080710602 0x171427d844b1335)) (q (w 0x1b9c27a87870c62 0x12b4263851b0a3e 0x122c35087270e7a 0x13140c8830100ea) (w 0x48c578812880e3 0x644262807115ee 0x122c1808327018a 0x13c0cc8128815b)))))) (q (q (q (q (q (w 0x13d427d899a8163 0x95c09f831281fb 0x1fc34786cf0d62 0xc360078b0884af) (w 0x2445086091601 0xcf400140098002 0x1a3c37c86cf0d62 0x18cc27d868900fe)) (q (w 0x1aa403887870162 0x122c375895b0dce 0xe180837d00ea 0x28cc49187b31275) (w 0xc038ca9f14aa 0xc0448288e50f96 0x250c1be865d127e 0x231432f892d0c9a))) (q (q (w 0xcf624b86128643 0x11242fa83578aa6 0x171449180fd0b32 0x2c4319863109ee) (w 0x1b9c34c86a90f0e 0x23943e586e90dd6 0xc84038829f120a 0x1d432f892d0916)) (q (w 0x250c1be865d127e 0x1c646283010c9a 0x27c190c03102b9 0x2ec06282e31032) (w 0x20621bcc9b300e2 0xde41a78071018a 0x1c646286091366 0xc54f8b130c21)))) (q (q (q (w 0xc0448288e50f96 0xa341dd400386fa 0x2b440c834f077a 0x1f2c172800304ca) (w 0x231443b890511ca 0x178c456837d0c5a 0x2b62bc860e8007 0x2a344968003127e)) (q (w 0x5740188aae8007 0x31440c834f013e 0x39405c409f8176 0x28c42c8af502ba) (w 0xef41dd8a090572 0x250c30887cd120e 0x231443b809f0006 0xd3c57a88588007))) (q (q (w 0x21dc3088003069a 0x125c3664003918a 0x28e2bc80cc813f 0x2e633787150785) (w 0x22b403886090005 0x400489170fea 0xe2e486308003 0x125c004c5690c25)) (q (w 0xa362e2871a80e3 0x1f6a1bcc0710fe1 0x18143f743c3858a 0x16661e187d8895b) (w 0xa2e9c5610d69 0xdb41d385f98f02 0x12ec26087208c57 0x18bc4b884748cdb))))) (q (q (q (q (w 0x1ad62b9860e8cef 0x1662365c56f0c1d 0x71429c45998c12 0xa442ef821f0b0a) (w 0x1b3e1f28a570a92 0x15242a682910bbd 0x190436788e28dab 0x222236fc5690c9e)) (q (w 0x223c36f86f9943a 0xeb438089830006 0x222c44a819b06da 0xc2415486410ca2) (w 0x1bf6162886e8dbf 0xc2432883ad0336 0xdb431887810e2f 0x190443c88730b92))) (q (q (w 0x15cc19e472f8552 0x1c4162872e8e6b 0x13dc38587168e5f 0x21bc43c886d06da) (w 0x14e238bc6410ca2 0xb1438b473b8ac2 0x166415486df0e5e 0x1c5e39a89ee8dbf)) (q (w 0x1b7c43e82c51365 0x229a36fc6530002 0x1994350472f8c0a 0x29c43cac4770ec3) (w 0x1d0c28d47a98916 0x21ec162885e8f5b 0x21d236fc0010dbe 0x1b7c3dfc891058a)))) (q (q (q (w 0x1da236fc0010c9e 0x221400c800f002e 0x1ffc07f88e68f8f 0x189c1ad835d1082) (w 0x63c40840ff90ba 0x16142ee47cb8336 0x21263028812900f 0x2872205c8690815)) (q (w 0x1ad44fd488186da 0x16462c885f49163 0x233e2da85a50815 0x166407f82c51161) (w 0x16662b9872e81ff 0x217207fc0ff0c1e 0x2bac307425384a6 0x3fc16282528e5f))) (q (q (w 0x94e2b989fa81ff 0x1b7c00080ff1161 0x1b7e2bc88c281ff 0x234e1ba83770cdd) (w 0x18d246bc1d51451 0x230246dc7011306 0x75456748df80e2 0x251e0078b0291cf)) (q (w 0x5524a6c5691271 0x1c643414155916e 0x9b4135806704a2 0x3fe30480fe93c3) (w 0x27e648680711225 0x2432507cad10799 0x260c4408a2180e2 0x18ac1d789130e02))))))) (q (q (q (q (q (q (w 0x245418c82a90336 0x193c45c890f1232 0xc1c32986510c82 0x2a861b68a7694a7) (w 0x22c2107c00f041d 0x221c162886b14a6 0x407f88a10fd2 0x294e2d2862881ff)) (q (w 0x26224bac9750bdd 0x13ba4c4c5590b92 0xe0431944ef87a6 0x17142c485ee8703) (w 0x17cc28a86348b13 0x14742f38634959f 0x2bae2e4862e95a3 0x21da577c0091275))) (q (q (w 0x2bce48b8af18c12 0x24ec57ac4a50011 0x131c343814a95ef 0x2be430746878292) (w 0x224c1628af295f3 0x2c0632e80ac95e7 0x600080ff15e5 0x1ce207fc36d0005)) (q (w 0x2bce0078019002e 0x2192581c609105d 0x2c264188b078e6a 0x2c0c585c2c5103d) (w 0x2c3e32780ac961b 0x4fc10986bd0d61 0x3dc14481c1095e 0x3fc319863101e6)))) (q (q (q (w 0x28cc175830f0622 0x1c044ad86d11306 0x1ea235ec3690752 0xb8a588c0fb09ee) (w 0x2c560728b1383f2 0x207416482cb0e72 0x1fe41ae86bd0636 0x160404a80fc962f)) (q (w 0x52c263851f0512 0xbac18786330c62 0x1b444c1852b0e86 0x1c04381870912b6) (w 0xc7406284c514ee 0x2560cd848b06d2 0x3f651985cb14e1 0x152a263c5b70c51))) (q (q (w 0x25458b4b198b82 0x232c0cd8609103e 0x2094419883d1072 0x194c32886410c9e) (w 0x1f5441387971056 0x2c5e304881e812b 0xe7458b4b1b905e 0x2bca1cec82f104a)) (q (w 0x175c3084af3905a 0x189c58d835d0ff2 0x2c344108095073a 0x4411882f1076) (w 0xdfc2e686308003 0x17bc224828c812b 0x13ec1c0428d8bea 0xaac225868c86ff))))) (q (q (q (q (w 0x10ec31742ab809e 0x6641554381887a 0x61c0b481228557 0xe76354812882d3) (w 0x5022ebc5630d9d 0x10ec28e468d94aa 0x16dc49946a9886e 0xd6c1ae87fa8d9f)) (q (w 0x108c210845e961b 0x10dc21e85f28843 0xd441ae8802962f 0xf401d81269637) (w 0x2c7e25d851a963b 0x1db2590c36d0e3d 0xea2591c0d301ca 0x2c9e18e8b25832a))) (q (q (w 0x17d4146844b0d15 0x13c0cb8128851b 0x2cae072889a9653 0x2cb614f82a91089) (w 0x2cbe42b85a910a5 0x21c2367c5b10d9d 0xb9a598c8750b52 0x23ec2d78019001e)) (q (w 0x5c00d42e79266 0x2cce4818019001e 0x2cca59ac5a90b6a 0x4a2599c5b10b72) (w 0xb9a0c6c04f031a 0x16a431142e7966a 0x83e477820e966f 0xdb41548319074d)))) (q (q (q (w 0x2cee0cd83a89673 0x6400780170ee1 0xdec1764b3d920e 0x1340ef823886f7) (w 0xbac57682ec83bf 0x734102823495db 0x2d0609f8310967f 0x19ac0ebc04d03ad)) (q (w 0x295c4914b43967e 0xdf41758a9f0406 0x2d1e151881c968b 0x23e446c87c11335) (w 0x236616587688f83 0x2d2621b843b0a31 0x204406980e50ee5 0x62407b81269697))) (q (q (w 0xa9c0cb83ae969b 0x173e2e78630969f 0x21825a8c37d0c61 0x2caa192c31f064a) (w 0x2cae17182cb0592 0xe9a5a9c21d0a95 0xdea5aac29706ea 0x34c3ae437b81ee)) (q (w 0xae45044b5781ca 0xa504c3bb077a 0x2d6e52a8b5992e6 0x15a44394b5d86fa) (w 0x2d86326860e96bf 0xdf450e8973153d 0x112c22485c296c7 0x5222e1c5f50bde)))))) (q (q (q (q (q (w 0x26720c1c1370306 0x17d6245844b0332 0x2676180830910f9 0x29924bbc2a912ed) (w 0x3943b44b658c96 0xb2c37f4b678ffe 0x7ec0ff86fe96d3 0xb8c5b5c2cb0592)) (q (w 0x2dbe32f8a6496db 0x284a5b8c6b90dd5 0xd345044b738ae6 0x1524148821e9413) (w 0xc045b14b758a9a 0x2de627b862e96ef 0x7a45bdc2cb1135 0x210c4008b2b03f2))) (q (q (w 0xcbc199833510be 0x1a943a04b2b862e 0x2df601b889a8e83 0x1cb6245872d15cd) (w 0x1b025bfc50108f5 0x764528ca5115fa 0x3e407a89529703 0xb3c16883c481eb)) (q (w 0x13406081289707 0x82c4b483e08183 0x1a2a4b4c5430a82 0x52c0b180690d0a) (w 0x1a5c38341638292 0x8341b983ad0a86 0x2e1e1b982ec970b 0x2b9a5c4c65b142d)))) (q (q (q (w 0x1dc25b8ca9f16e2 0x11ea5c5c2d505a6 0xc6443b4b8d8922 0x1a643834b8f858a) (w 0x2a260c08a889723 0x217a595c31f1655 0xf125c9c32f063e 0x2b3451b4b9587b6)) (q (w 0x7d41714a379146 0x2e660ff889a972f 0x11aa5cdc3d508d5 0x2a0c1d74b9d8942) (w 0xb2c1648b949507 0x1e9c2508b9588d6 0x8de4ab82368f4f 0x227c2d285b50619))) (q (q (w 0x180c4568a4d150a 0x1e9e1ea87a710be 0x22bc4abc6410c21 0x25844214a4d86e6) (w 0x22a4312831706b6 0x258632788b30b42 0x256c52a80091151 0x22ac15483ad0e02)) (q (w 0x654526896105fa 0x27dc44b4961914a 0x21ec4e8882312c2 0x138c1868801058a) (w 0x12841e8846909a2 0x264c303885f113e 0x1e9c45385ff115a 0x1284308430d973a))))) (q (q (q (q (w 0x25864ba8b788f4f 0x15cc30089bb1159 0xc344508605114e 0xb245cc82e29327) (w 0x18ea526c3510596 0x16644504a858c82 0x19043074599861a 0x180445688af1733)) (q (w 0xaa42e48b84973f 0x25741d64b858ab2 0x2e145cf4ba194aa 0x2294184819b0b32) (w 0x229c52688971326 0x22b4304885f0c0a 0x2e1618688a10c02 0x3ec396845d0f51))) (q (q (w 0x8c4451472d8336 0x190431e84f10e5a 0xc244c988a5115e 0x18144538a4d112e) (w 0x1804456860910be 0x1cb618688a110f6 0xeb4380895b12a9 0x264c45283090336)) (q (w 0x229c52688970552 0x22b4304885f0c0a 0x22a418688a10c02 0xdcc3964955970a) (w 0x2e14454895506ce 0x293444b82c510f6 0x182442f8605114e 0xc344508601115a)))) (q (q (q (w 0x193c307472d8fba 0x264e2d4862492ab 0x22b439689551155 0x166418688a10c02) (w 0x14e22ccc599139a 0x15d453482e30c3e 0x1664411872d83ea 0x1814456885f114e)) (q (w 0xc3445086010c12 0xb245be853a861b 0x7d42ccc30d016a 0x14f42328612949b) (w 0xc140cd8a2896fb 0x226c15180d10fba 0x7c40f38843141a 0x79e05d81cb006a))) (q (q (w 0x187454ac3d51529 0x22ac0f38b7d170b 0x19443278897114a 0x182445688a10ca6) (w 0xc34526885f0c06 0x29360c8812283cf 0x22820f3c1e70c1d 0x79c453860513ce)) (q (w 0x7ac29d41e78afa 0x228442f88a708ca 0xc3430086030bfe 0x11944aa88ac88cb) (w 0x26ec51b4b7d8c26 0x279444b4a378d72 0x1bac1768373173f 0x3ec4e388af146e)))))))) (q (q (q (q (q (q (q (w 0x48a51bcb991146 0x22a25d1c4770ec2 0x2d4e2e085c916a6 0x2ca41ba804d01e9) (w 0x254433c83ad0252 0x2e8c5a9862f0f1a 0x2b3444b819b0552 0x183c3288653114a)) (q (w 0x28dc43d8b99115e 0x2ec3d28899113a 0x6f40f38823061a 0x228c5be88ab138e) (w 0x208c1848b9e837b 0xcf40de41e783ce 0x119430941bd83ce 0x217a0dec1bd115a))) (q (q (w 0x228430481e78592 0x6f60de87dd1316 0x79a232cb910bdd 0x6f42b988a70c0e) (w 0x35c074889a837b 0x14ea0f3c1bd061a 0x2d444d83db006a 0x182445081bd061a)) (q (w 0x15cc42f8607114e 0x2d642f8607114e 0xc342b982e10b31 0x79c4508605114e) (w 0x2a4452040b5816a 0x2a320dec2a906e6 0xa6c5c041e78ca2 0x166614985dc861b)))) (q (q (q (w 0x25923d2c49f0c29 0x194c53748238ca2 0x226e1c685dc9133 0x27da44ec74b0a81) (w 0x66c4c048ab8942 0x271e2508a8e9303 0xbb251bc5930bdd 0x2d4e1d68acd92ba)) (q (w 0x183a5bec56b0c1d 0x7145ba4b818afa 0x2e7e2bc89ac838b 0x2cec5d2c67b0e01) (w 0xa3c2f04ba78912 0x402147c5fd0bf6 0xf5c51e41018896 0x17f61eb84668bc3))) (q (q (w 0x4ba5d4c7870c5d 0x2eae070846b005a 0x1d4c5d6c6ed14a9 0x1a2c37d833a975f) (w 0xdd414c83ac8677 0x2ec60f8873a8df7 0x2de25d9c37305d5 0x16dc5d84bb58b92)) (q (w 0x1a2434180669763 0x1a0e24b83e680cf 0x1bac5dbc6b908ed 0x2eee3c38a1c9773) (w 0x43a5dec5e70c61 0x11fc23d817d0166 0x1b8e37182ec977f 0xe9a5e0ca9b0771))))) (q (q (q (q (w 0x19343084bc38666 0xaa418483ae978b 0x38c5ca4bc78336 0x2b8e2aa8ae29793) (w 0x2f2e2aa85c90a81 0x274233ac67508e9 0x15ac2a74bcd892e 0xa401a8242979f)) (q (w 0x2f4e2bc89e697a3 0x2f562e685c51335 0xdd61ba83771335 0x6ac0d083871781) (w 0x2f5e2508a169783 0x259228cc6750a31 0xbf40de46758c9a 0x2f662b08612837b))) (q (q (w 0x298a5edc5750c25 0x19244ac4bdd8c96 0x2f86324860e97bf 0x11ba5f1c9830005) (w 0x17244ba4be581ba 0x32433349758006 0x192c30a4667817e 0x2fa6073899897cf)) (q (w 0x11a45f5c4b10a19 0x2e3423f8bbf02fa 0x268c28d4bed8922 0x19e43c64bef8c66) (w 0x2fc60cd8a1d024e 0x11a25f3c4a517cd 0x1852291cbbf0a46 0xb245bd4bf38cb6)))) (q (q (q (w 0x2af62b38abc96f7 0x254a087c17d021d 0x18524a9c209040a 0x192c3084bf58cbe) (w 0x13e43ca812697ef 0x1e0459d41898312 0x1e563258b8089f3 0x2fd25fcc55512e9)) (q (w 0xeba5fdc57d094a 0x12442344bfd8336 0x30063808b3a97ff 0x1472601c6790249) (w 0x18e204bc09b012e 0x226e2588add1136 0x6ae0d581a10121 0x301627285af0c51))) (q (q (w 0x27c22afc55f0b59 0x42409845ad8c86 0x198c38783cc93e3 0x42608482f48cc7) (w 0xaec15a83870122 0xaee1eb846a856b 0xe1e00c801705ad 0x301e52a8a9f0fe1)) (q (w 0xe9a604c3270621 0x184a605c2a90606 0xcbc6054c0d8ad6 0x202e40589469817) (w 0x251e10d856b0a99 0x303e10d856b0a95 0x22fc608c5ff1189 0xcdc19688c49827)))))) (q (q (q (q (q (w 0x21c42ff8876866f 0x27a452589fa982b 0xb3c2a683c707da 0x15ac30982c505a2) (w 0xb3c1e34a4b8436 0x20cc2428830982f 0xbe443e4c19905e 0xbdc4104c1b8606)) (q (w 0x1f7a60ecc1b104a 0x1f5260fc303060e 0x307e60f8825060a 0x2d02610c4ff0c79) (w 0x16c1234b418d62 0x120c4e84c238afa 0x21041518890984b 0x30a64a2885c984f))) (q (q (w 0x1f7a615c9e9110d 0x1faa616c86105f6 0x30be3f487ed090a 0x30c624584871235) (w 0x30c448784891219 0x121c45d4c2f985e 0x30bc5fa88b90fbe 0x15542a14bf58906)) (q (w 0xbce1be82f29867 0x17246198bb70ea1 0x18044434bb789ee 0x2aea61bc893186b) (w 0x110c31c4abb898a 0xc143b34c39888a 0x30f61688c3b8ebe 0xc146144c3f842a)))) (q (q (q (w 0x30a4616887c9853 0xb8a61fcc3f185b 0x18044494c4186b2 0x30de1628c369887) (w 0x18044624c4585fe 0x27a462288b9188f 0x8fc320864d187e 0x15f414a824700aa)) (q (w 0x31262528660988b 0x21e4625c2c51129 0x3136463830505fe 0x27a4627c6011231) (w 0x311462686531286 0x18044774c459702 0x21aa626c6130942 0x27a43018c518c02))) (q (q (w 0x30d617d8c3498a7 0xb443b84c5598a2 0x21dc17d8893042a 0x7241658770842b) (w 0x8562be89e5042a 0x1b5407d8bb70eb1 0x106c3ad874f0ed2 0x724165853b0ee6)) (q (w 0x178c0238203058a 0x180448741c98c5a 0x3166300890c98af 0xfbc0e4c3ed0391) (w 0x183c3098bcd0cbe 0x15411f821518a6 0x30942be8295048e 0xc144364c53988a))))) (q (q (q (q (w 0x15f4330860e98b7 0x316e62d88ba98bb 0x31762be8a1318b9 0x31263098c490c1d) (w 0x18b42f1861918b9 0x317e182816498bb 0x8fc1238055187d 0x30fe2be8c53052a)) (q (w 0x129461f8bcd0391 0x8fc622861307de 0x15f414a824700aa 0xb1444841c9984a) (w 0xc1417f87be984b 0x1efe329864f1186 0x180461fc2c51125 0x314e300892c988b))) (q (q (w 0x2fba630c2c5110d 0x245c40684f70992 0x314443b4c63921e 0x30de18282ff186e) (w 0x319645c865d1229 0x319210ac2151189 0x183c633c9e90c02 0x1efc61b82150afa)) (q (w 0x7244f48055047e 0x15f43078295048e 0x193432e89408393 0x1efe3008942842b) (w 0x2a5c43c4c379232 0x18044f487e8952f 0x31ae5e687ea98d3 0x2e043278c690fe9)))) (q (q (q (w 0x16dc29e4c6d8392 0x1a5c61987ef18df 0x1fdc2e48a390f12 0x1fd2624c7f31892) (w 0x31ce3208c718c02 0x1f7c15187d71892 0xb2c4a24c498fe6 0x86c10b87db0eda)) (q (w 0x1f7c1d18c490fe2 0x31b402a823f0406 0x91c1f78bcd0fd6 0x12843f4857d052a) (w 0x7244e884a50fda 0x85c3298c70842f 0x7244e884a10fd2 0xee20e4c57d0c1e))) (q (q (w 0x7d43ec42178682 0x1fa430286090fde 0x2ba21d1c1c913d2 0x224c17d887703ea) (w 0x17fc4884945922e 0x31b618288b89893 0x31d644382fb10d5 0x31de46382ff1129)) (q (w 0x24b2613c2ff184d 0xb2c3b34aff95fe 0x7cc0f2865318f3 0x224a4a2c45b128a) (w 0x251417f8c270c9e 0x7b45c083a30c02 0x35c1e24c278392 0x6a63dc46908ce))))))) (q (q (q (q (q (q (w 0x312263ec7670cba 0x245a63fc6130942 0x27a4640c8b90ca6 0x7d45c0857d18fe) (w 0x30aa63fcc270392 0xe8c6138c7f05fe 0x31fe2ff8870984f 0x128461a4c838c06)) (q (w 0x194c17d889313a2 0xe8c6138b81185a 0x27442508c54986b 0x2e046148c351366) (w 0x21b2613c3a3184e 0x27a46284c29979a 0x78c168875e986b 0x26cc151883f03de))) (q (q (w 0x2f3462d4c51986a 0x3216300887698ab 0x21ac62888750c9e 0x19744904c5193d2) (w 0x193c4624c879176 0x194c49f4c899186 0x251a644cc890cba 0x184c10d824507da)) (q (w 0x182464043ed8afa 0x180c4a3c30513d2 0x2e041d181c918a2 0x180448841c9984e) (w 0x2132628c5ff0747 0x216a645c8b90546 0x309a646c8590c82 0x24520e4c1c9058a)))) (q (q (q (w 0x2eea613c9170c9e 0x19044a04bbb92de 0x180449a4c8f927e 0xbfc5e688889923) (w 0x32561648b569927 0xb14615c6011855 0x24aa64bcc6905fe 0x30fa64cc92d0c9e)) (q (w 0x193c6124c9b85fe 0x326e64b82ff1936 0x326c3f9864f0fe9 0x17fc4994c97992e) (w 0x325c6338c889937 0x325e0fa8c4898cf 0x1ffa64ec4b90c4d 0x327e25c84c502b2))) (q (q (w 0x319e2be8c670c1d 0x2d9c650c1f305c5 0xd7416582c90ed2 0xb1c05a4ca38ffe) (w 0x2fbc653c36d194b 0xbfc4498ca3098a 0x13dc300819b090e 0x1d3c06988129953)) (q (w 0x22041b689a69957 0x269e18b8347016a 0x31da654c2c51951 0x31de1cf8ca9058a) (w 0x222a654c605124d 0x27442528cad858a 0x32c62fc83aa995f 0x31de17f8c77195d))))) (q (q (q (q (w 0x31dc30786411889 0x2472622c2ff0afa 0x18044914c778bfe 0x31141628c92995f) (w 0x324e2ff8916988b 0x27a46304cb39222 0x224a622c2ff188a 0x15f443e8cb593ca)) (q (w 0x1e1c1be8a1c996f 0x2b9c163896f016a 0x1d9a65cc92309ee 0xb8c16582c901ca) (w 0x13dc55d8b1b1006 0x251465c89e51176 0x2fd464084a515fe 0x32dc4f4860f13a2))) (q (q (w 0x25166228bcd0afa 0x1dca55dc0e51941 0x2bfe1658abb0592 0x325a65bc6011289) (w 0x6446314c9793d2 0x2aba631c80d121e 0x2fd44868c63192a 0x2d41be8bfb13d2)) (q (w 0x32dc62e8c97058e 0x31146338bcd0afa 0x251461589450c32 0x15f45b08c4e928b) (w 0x30ae30088b897eb 0x251462289e917ea 0x313e5cc88c497eb 0x27944a14c5d918e)))) (q (q (q (w 0x25145fa8c5d16c2 0x249a4a2cc450afa 0xb144a24bf58bfe 0x31161638b2a928b) (w 0x27a43078c730fd1 0x277a62ec9450afa 0x318e17181e503e6 0x2fe2633c94518d1)) (q (w 0x6543e94bf98b1e 0x1db2634c35d134e 0xb24165853b006e 0x1f7a639c1f518c6) (w 0x1fa2634c35118d2 0x1fbc4f48c958c0a 0x26ec3f68c6918e6 0x31743fb8c670fea))) (q (q (w 0x25143f581c90afa 0x10b422c4945979a 0x1f644f4800c98bb 0x180c3ec400d928a) (w 0x8460e0821098cf 0x2582634c6070fdd 0x19da4b0c5550b92 0x18244874a7994f2)) (q (w 0x2302639c86f13d2 0x31ca64bc873060a 0x284e4a2857d1426 0x21da636cc6d10d5) (w 0x251e2be89e5128e 0x251a639ca0110d5 0x344a28c730c02 0x2e042be89e513d2)))))) (q (q (w 0x32de5e6875a928f 0x32e61b6819b0755 0x21c262fc9e918bd 0x80c1f78c3318de) (w 0x30f211fc23f048e 0x20fc11f81ef03c6 0x32e464b831b0b92 0x25441f688750d2e)) (q (w 0x2204327878d0f12 0x316c62f886110ee 0x15f43008bcd0c26 0x8fe16680b483c7) (w 0x2c6453c41e383c6 0x2478436 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,1720444884228038718),(4,1892568),(6,92918933561368),(7,1053962173398220933),(11,1053962173398220947),(12,1053962173398220963),(13,1080952980809744496),(40,1188972292932182020),(46,756688309946753156),(51,1582216129874555527191914881269764),(55,140753059455191),(56,1892567),(58,38387564016179101569507369),(59,1135006621698654332),(63,14942214005766452543494),(74,1720444884227678255),(75,12986944728738331500553),(76,11806208975238510813193),(79,17181745367),(81,17181843671),(86,2097393),(88,693275741697817789794676277265),(90,1523770),(91,117659959255191),(92,30830486412029406969200646),(96,693273020434064477219677478917),(99,15973802199),(102,17181769943),(122,14456936645532034035208933836733857796),(126,21103462037286547594430476937372811284),(127,14093884491596093202491),(128,18777495616067495222860172620810403846),(129,10256777044239291965458),(131,999917878961709203),(132,855784545655709849),(135,1004402782663532690),(136,963870386419851410),(160,4259869748675968034267925013380245883357102086),(170,1053962173263904832),(172,1153060607593193629),(177,212522434585259103273066868442397856799337966311882756),(178,116561117970485),(180,693275137234948523123475161108),(188,1008924524098142304),(193,703177749821822150881258446868),(196,240186967199380982620976496648),(198,693273020434064475570141560849),(213,7600927848764735201414),(216,1013416029299327112),(217,5192853998051396058752934149816464),(218,1008911880453062808),(221,13208440776058034642985),(222,38387564200831634429632553),(225,1878024136908111907),(226,70126220825223338998948005),(228,92918933561393),(235,732891937394506636878170759173),(239,732891939054749633958316810245),(241,2865907125278722027541863193327184526923137049),(243,2072801),(263,1053962173800874068),(264,10846928735012747804711),(265,10847144907794660253730),(266,141300197212272),(267,9445872482560639459504),(271,819750800968704162),(272,1035927981531652258),(280,17181761751),(283,97020134199069293020495880),(287,1499194),(291,574474000446768701528051744855),(297,15638102196),(299,234972378682401629920674220171352545369729375154601990),(302,65894279507321682803384404),(323,1153060057501368422),(326,33615953909756450349072306871418365109981552033798),(327,633902075796053851399440351440),(341,129661463554701342867070988),(346,510089633608678640147733094534),(349,118761551200389),(371,9335119983066211024996),(372,8634058124478226202668),(377,11437553315291882373142),(390,255046175868089589565036535849),(400,66497856797758229383905413),(402,864790092890742843),(411,1135012663307706397),(413,168793015203114983392636570997504100925446),(414,1900759),(427,1761385),(442,21103644591356310488466182758950109190),(444,118207701368856),(445,11437247068867953680409),(447,1720444883153936415),(448,25636626511),(449,7600927858112328761478),(450,2150158270771006118235230364327970),(451,70730204155725629992911028),(452,995415928669397190),(453,1153061708312879287),(458,9408767324130752200838),(459,7600927850414539522182),(462,129660541032845124864999432),(465,125358553669732),(479,89070240825411),(481,99516003303448),(482,887298196832829572),(483,109412279795844),(486,1459212463857246212),(487,1459221259950268420),(494,1026937276964839556),(496,21878194247),(497,113810326306948),(499,126458200121478),(513,11437661439066603192375),(517,1053962173263806516),(519,923326993851793540),(524,986377388634980484),(525,1058434982672908420),(527,128657491853447),(528,12544182333624384331796),(530,15973802150),(532,70126110225840184721735812),(535,140754468577477),(550,237708971168674583382570696710),(551,1513271052884082704),(555,837764099160416317),(556,1080987069898653840),(562,11843318662559813140528),(566,66498779121444518171295876),(595,141304223744064),(598,125354526810136),(602,111225344855152483302383633),(611,1139536614571606189),(629,1135030266232471708),(631,132506990715085),(633,106389051204313617468227613),(636,115758226189219107797663769),(638,12913153249393756520478),(645,1008928926708973726),(646,1144037465621479582),(652,29319919527920164951162950),(657,5213136408561742125424598364635288),(661,3416349),(662,1008888786748964950),(663,76473302901278404743397420),(687,1085494519158710445),(690,1062976521021759652),(696,1080989263283986477),(705,1860047126492176426),(708,111225861386506195044180016),(712,111225344837136434384707632),(716,1080995317913796799),(726,1148557009375518910),(737,4103490942106170490968169530094585216715964422),(741,2547993),(743,1720444883825049647),(744,742796666782169733297973993489),(745,1139537714687090852),(747,76775645023141755612479656),(749,1148547113166889158),(750,1080995317913796782),(751,1144046262788374702),(752,118761551241349),(762,106390084321065884673318929),(764,1445725306958438462),(766,120960776315013),(779,17181638825),(789,314470925933212749247818432560),(817,207996898736464502577602543620),(818,3383639),(819,118780098020886115820675078),(820,927846538478362758),(821,14647012050793696116740),(822,123314344747336099095494722),(823,14610172612439680614406),(824,15089733908562725355524),(825,1139529467276009620),(826,140202028310681),(827,4685968442364189663302),(828,3547417),(829,1860038329056813078),(832,3252489),(833,126458401448070),(834,3219725),(835,144818663312169507141646626205061297288722112259039369118408032260),(836,14351918195407746891782),(837,14462598659850004201478),(838,2341888177456319063237720373449563555328912622882142683142),(839,14794640053176776130566),(840,1878061525001658410),(841,15089787958356128956422),(842,1914090322020622378),(843,3481959),(844,3481969),(845,1744450644276205706123557501714436),(846,3252503),(850,3449113),(851,14610226646838981910546),(852,1585320401054588960),(853,132506990715044),(854,3219739),(857,3350811),(858,2097381),(859,3547421),(860,3514711),(861,3252519),(862,172882219059782396251894012411631622127641),(866,3449129),(867,139653614125141),(868,3186987),(869,17181843685),(870,17181745368),(871,1139541009463378020),(872,3383611),(873,3416365),(874,9372026982013452738758),(875,11252865191024542220294),(878,3416373),(879,128105990455360),(880,3547445),(881,217896187330714006963292913684),(883,3449143),(886,3547447),(887,3547451),(888,3416379),(891,4746549368930806831902675183091852),(892,115460311799385591552393270),(893,96718751551107551981854752),(894,123157584019508),(895,774708206148550700),(901,176480139853886),(902,11437373169657520111641),(904,3219781),(905,3252549),(906,3252551),(907,118210385584192),(908,14352044320389790793794),(909,14499618272979467206722),(910,14610298737421724516418),(911,96716463925155532466659369),(912,15053020595190753755202),(916,3416405),(917,1013427027301343380),(918,1139536611954204820),(919,140750373953600),(922,1876183),(923,3318111),(924,756693807639068712),(925,129757876101284),(928,2892057),(929,3514721),(930,1144003375592931454),(932,3416421),(933,3023207),(934,3449191),(935,1026909785281298532),(939,729668911339962396),(940,1035916984536039526),(941,963859390498111574),(942,954852191243370580),(943,810737003167514676),(944,2810137),(947,864780198695960640),(948,819744202422255670),(950,729666712316706840),(951,15101239489),(952,1134996176338190460),(953,1008895386771816544),(955,3416445),(956,4868352776762445137904354366390404),(960,3137857),(961,51510160895823749418672850371321397252),(970,17114603689),(973,3407558715987607596069618431606788),(978,140753059455189),(979,2097365),(980,1967626490578870498490043366293524),(982,15827743316089871466528),(983,116560380330068),(985,15503908887),(987,93700274384239557685477431),(991,139654889193557),(992,564532698138107373520033136656),(995,1053962173263822902),(997,1008892082800304153),(1009,119311239397460),(1027,1080995318115123374),(1029,1053962173263609884),(1041,139103322153113),(1044,8855234388183685071007),(1060,125354795245596),(1074,125355600551976),(1088,14093884482798926438459),(1100,16980304065),(1101,633902377990606257510298640577),(1102,1661888742619406406),(1109,16980287681),(1112,17181606068),(1113,139104396042456),(1125,756688304644497463),(1127,9335119980317432512564),(1129,119688341966159519812812806),(1131,1318505193968989868863704763990036),(1132,819754648856461366),(1133,1445725306757038142),(1135,118210385723456),(1137,125356540076086),(1139,1026915276597567525),(1141,106179065807071620372715647736749119029252),(1186,99517144956985),(1187,106114214723641),(1188,13208364209916567019561),(1189,1153060608667033781),(1190,131957032616038),(1191,864796144299327633),(1192,3547457),(1193,12961311734122568021084135179107221508),(1194,16980517096),(1195,17114833112),(1196,17181843625),(1197,3383607),(1198,2629943),(1199,1445689569004937254),(1200,314470926117851349313292787760),(1201,3383655),(1202,17181614233),(1203,3121473),(1204,59485184133954048180597458016432947206),(1205,23575750763100529028571140),(1206,176480139984958),(1207,3449175),(1208,3137879),(1209,3137847),(1210,38387564223371075928965168),(1211,792315779695394465558586171417),(1212,106390158035981836896362528),(1213,100065961246871),(1214,1071983720276500646),(1215,3137895),(1216,96717644530288697490612249),(1217,3383679),(1218,96717644530288698295975965),(1219,106389051217824416216391709),(1220,38387564223370525569056809),(1221,15571001497),(1222,2892097),(1223,11843246596168608317472),(1224,17181761765),(1225,1153060609002873020),(1226,1153060607123488925),(1227,140753663467736),(1228,1013428677709635732),(1229,2150158270771006118235229424582662),(1230,864791187838803993),(1231,17181630677),(1232,2548009),(1233,3137889),(1234,31132238197548901095252000),(1235,5131917625767301738456255799099424),(1236,140752992379096),(1237,38387453349228757064810544),(1238,17181769881),(1239,1157541660923265108),(1240,959366236701114504),(1241,1157524068602740788),(1242,954858789118541908),(1243,139103791751321),(1244,139103792013528),(1245,16980443361),(1246,139104395919529),(1247,139104395894953),(1248,11843079942089057009684),(1249,1876184),(1250,1153060608197230765),(1251,17181761749),(1252,17181843687),(1253,1876121),(1254,1900697),(1255,1153060609002537133),(1256,1769641),(1257,1384601),(1258,84122707067016),(1259,1026913077574344741),(1260,127557846032520),(1261,140202632265839),(1262,869295345141883030),(1263,815240603197538328),(1264,224496517633718386492145986908729745885438107503951876),(1265,127558718496932),(1266,16980443329),(1267,1900757),(1268,1745065),(1269,127008090284182),(1270,15302557749),(1271,125357211164736),(1272,7969817686545936883848),(1273,139103792013465),(1274,1139538264442970285),(1275,16980312257),(1276,116555078352980),(1277,15302557876),(1278,1135001668459929653),(1279,138552692867125),(1280,16913170485),(1281,959353042561581192),(1282,9297843596031196307480),(1283,140204712984792),(1284,633902376736042985972070350982),(1285,3137917),(1286,837764093053476917),(1287,262470492258846274375257702404),(1288,1153060607123529885),(1289,92918933880889),(1290,1843369),(1291,17181843672),(1292,17181253785),(1293,1153060607593242781),(1294,1720444883154165822),(1295,1139529467276009625),(1296,127007820791892),(1297,1153061707440644286),(1298,1148557008301646014),(1299,9297996750854388424749),(1300,160950341060667708600922406932),(1301,140204712886460),(1302,16980123817),(1303,1148557009039663285),(1304,129757943210197),(1305,11437553315291949621270),(1306,160948829792690201276721635348),(1307,111225344864159682825420845),(1308,115457101755155197662519358),(1309,1076457628526428294),(1310,972894630654976133),(1311,1085496718383685828),(1312,96718751334932021089067056),(1313,1044961021926908037),(1314,127008962683044),(1315,1153060607593291957),(1316,1004400035360940166),(1317,15503646889),(1318,693275741697817783197606526996),(1319,16175112385),(1320,255046175757382102974789394468),(1321,1139539913710731452),(1322,11437445230550160171049),(1323,127008962699430),(1324,9335110950025413558412),(1325,2629913),(1326,127558718095493),(1327,11437247068867953811497),(1328,9445872497405053075629),(1329,17181712537),(1330,17181745377),(1331,17181630617),(1332,17181745321),(1333,16980385945),(1334,2097305),(1335,2097367),(1336,693275741587177865995402526740),(1337,139650057355349),(1338,972895730301067417),(1339,96716463925155532466528281),(1341,2109531549725297279084583215955976),(1342,1157564759190519904),(1343,16980517033),(1344,11843246595068828188704),(1345,2109531549120834369277268628602888),(1346,140204713033918),(1347,139653278580821),(1348,15975605483110767493168),(1349,16980386008),(1350,2097377),(1351,17181761752),(1352,11843273600171770306601),(1353,17181614185),(1354,15369732309),(1355,9371810779537410039833),(1356,17181712597),(1357,7600927850414807957638),(1358,9371995421074818834541),(1359,11437373172956122243097),(1360,96718751334931471333040153),(1361,17181712599),(1362,1582191373794443236556237485244420),(1363,1974497),(1364,11843201542577732378649),(1365,215421214094099937019488895001),(1366,108864805871769),(1367,869294244891959444),(1368,1139532766214004890),(1369,1785012995462407642489164067422216),(1370,1144052858851360960),(1371,11474167581912007639072),(1372,215421214167891417464180047897),(1373,846776247090651269),(1374,140203907670214),(1375,1062977070777573509),(1376,118761685434463),(1377,118761684983831),(1378,837765198806908986),(1379,122060287959063),(1380,7969961814378463568008),(1381,127558852665510),(1382,1445689569004937238),(1383,63478101039934802937515626723245686817),(1384,63477776521381144031128456706700746784),(1385,1040453574210543766),(1386,1396207697866981431),(1387,8707908163811694452905),(1388,1153061708246114494),(1389,1153061708246114526),(1390,1153061707172241598),(1391,118761685827679),(1392,130857454854359),(1393,13208440776058035019814),(1394,15503909014),(1395,12617996332616766644249),(1396,138553766936661),(1397,1720444884228038750),(1398,51509167028041400507472871286997385220),(1399,138552961630310),(1400,138550545711189),(1401,1053962173263708200),(1402,1892577),(1403,138553565610086),(1404,140754400804949),(1405,12987512183940916641824),(1406,15237474509734327803945),(1407,8264988121268969775200),(1408,1974465),(1409,116559507267624),(1410,140754602934335),(1411,118208774971432),(1412,92364748791848),(1413,100616588656680),(1414,1139514621720625180),(1415,2072817),(1416,2576106206328656323490112312909844),(1417,846776247359012997),(1418,846776247359086725),(1419,1657386792259280944),(1420,127558852329583),(1421,1139514621720789020),(1422,10330573028833030774791),(1423,106389051217826065685323808),(1424,96718751334931471333171241),(1425,6678451024144356253720),(1426,96717644530288698296041501),(1427,96717644530288698228932637),(1428,693273020766173429488393814033),(1429,102262970523709),(1430,864785694038827049),(1431,9335119948974236925996),(1432,9335119953372283437108),(1433,9335119983066211524720),(1434,9335119983066950090864),(1435,1153060609002873052),(1436,792320012706673067485225721897),(1437,96717644530288698296041497),(1438,1135035763589218428),(1439,732891937394538163725098360867),(1440,8113741295008457996234248828452882),(1441,4427100833512065807639236971725778815597821958),(1442,51512696575883124135019456332206366745),(1443,6346436628220253446184),(1444,1585320401323098191),(1445,8264956585624875040796),(1446,693275741697817797491660365832),(1447,96716463916146682937679889),(1448,1720444884026351671),(1449,19647332217234682997374998),(1450,96718751334932021089001513),(1451,7822234727856383107156),(1452,1400689310684733502),(1453,38387564200829984893755433),(1454,38387564200828335626313769),(1455,128105185067060),(1456,17114661057),(1457,38386973832960382882734105),(1458,17114636513),(1459,55012803243485373355442204),(1460,815246101426765868),(1461,125906229436460),(1462,1031427680908771372),(1463,15369773249),(1464,28412966877252668013076505),(1465,1876193),(1466,8560329690579020873890),(1467,38386973832960382815510553),(1468,1720444884026662999),(1469,102266729168954),(1470,17181761705),(1471,1148541614534877382),(1472,2097321),(1473,108314177355908),(1474,1157564208361808085),(1475,11437553318590484504598),(1476,16175079640),(1477,138551015538812),(1478,122060220833990),(1479,9297983240055506313275),(1480,3023169),(1481,837768495126552637),(1482,8449581680388622942342),(1483,1031427680908943508),(1484,17114833128),(1485,125908578640020),(1486,14295793812),(1487,17181843609),(1488,255035295425005571312217038880),(1489,232759326963668701521337565204),(1490,1445707163338727446),(1491,1967626490578132615218497205772310),(1492,230905965559902),(1493,972894627769270405),(1494,15975344272682709868585),(1495,13245226149773696229417),(1496,1139537714687090857),(1497,11437553318590484504614),(1498,14093884491596093464663),(1499,2576145825246207174060566898851862),(1500,1400671167065022486),(1501,1544804497686716478),(1502,14093884491594616782897),(1503,7969961822626277163157),(1504,5192806948168620801635177609797766),(1505,96718677547956825762431021),(1506,17114529985),(1507,96718234970215894344867865),(1508,8449581680388622983302),(1509,13208440776058035019846),(1510,1761449),(1511,1071983718196125862),(1512,1044928033423794309),(1513,1974485),(1514,21103786620220644551435978661649580038),(1515,17181843669),(1516,15504023768),(1517,15369699497),(1518,17114603673),(1519,17114734761),(1520,17114734824),(1521,1860056472676524094),(1522,8117540287062857719961),(1523,17114661089),(1524,1013428677709832349),(1525,1144037465621504158),(1526,76775054655265005635027096),(1527,38386973864503724363726880),(1528,21103462044720837143538590079263096840),(1529,132506722246872),(1530,125359358976096),(1531,17114603736),(1532,38388006967746293205024816),(1533,15101075625),(1534,96717644530287598515912729),(1535,120960709206164),(1536,124522938381425169314283545),(1537,130869466852455905547681800),(1538,1139543210634739869),(1539,767592343199765657278906556457),(1540,11584834533905108541466),(1541,96718677764131257546350633),(1542,15503917225),(1543,130857387352233),(1544,138551350829120),(1545,138553767493696),(1546,138553767395380),(1547,109413689081988),(1548,8265105231901643972648),(1549,864791187838902313),(1550,864791195288018997),(1551,864783497632882741),(1552,1153061707440677054),(1553,96768365985945),(1554,131953542955062),(1555,1157541660789178452),(1556,98967388602420),(1557,116561118470208),(1558,7084369478402896764953),(1559,1008923978503487577),(1560,1008923970248548377),(1562,98967388921908),(1563,139654889898110),(1564,17181958351),(1565,58035080899032148666163225),(1567,138550612820022),(1568,815246651317002388),(1569,138550679609398),(1570,99514191454269),(1571,138551350698048),(1572,125358553669716),(1573,139650124464182),(1574,15570952317),(1575,1148545461214216256),(1576,15302557821),(1577,138553498271829),(1578,7084360465151898886169),(1579,123159530414176),(1580,117661972275286),(1582,1080994217730908304),(1584,116560379936822),(1585,6936791016166279774232),(1586,1157541659983642688),(1587,98966248071192),(1588,125354526547992),(1589,92918933798936),(1590,7822284277342989131801),(1592,138548666343448),(1593,138552693653588),(1594,7822239241346715426841),(1595,125358687887446),(1596,864790645130166336),(1597,66498890031610684440100996),(1598,9482356117299551666240),(1599,125356406186036),(1600,1157541660788949056),(1601,15302295677),(1602,138550545391668),(1603,1157542759495286848),(1604,141295566585920),(1605,7822284272946888998961),(1606,1157519670690938924),(1607,1157557054086283376),(1608,138553766740053),(1609,138552693006420),(1610,116558433919000),(1611,8486367063997740949529),(1612,1157548257858945120),(1613,131956697178224),(1614,140754468438109),(1615,633901771387635373739038384182),(1616,846776247090577541),(1617,9334872255946358702108),(1618,1482810),(1619,99514325671999),(1620,125359358738517),(1621,68915450169053607925415964),(1622,123157449801782),(1623,138552827101269),(1624,314470925933212750347397103648),(1625,138553767657556),(1626,1044941228636864566),(1627,761197407266439254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478316,get4 s2478316 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478316 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251c4f4860918d9 0x31b21f6c945001a 0x344f489470c0a 0xf641fb4a79928a) (w 0x2e0c1fb4c3380aa 0x14ea5c1cc330f3e 0x111c5c1823b07de 0x2de43c587430a3a)) (q (w 0x91c64b83e70b92 0x193c43a8a7910e2 0x13dc30088770c26 0x78c245857d08e2) (w 0x7245c089e918da 0xfb4430819b0f3e 0x345098945128e 0x344a2894718aa))) (q (q (w 0x18044f288768393 0x27a443541e38afa 0x25140e48c2d03c6 0x180465a41e3801a) (w 0xbec2be89e918ea 0x25140e48c2d03c6 0x251461a41c9801a 0x8ee3a585ee83c7)) (q (w 0x78e4a281e310ed 0x2e043268c4718d9 0x78c18289e9128a 0x27a40e48c37001a) (w 0x183c3208a9683c7 0x340e481e313ca 0x200a006c57d128a 0x5fc28541c98652)))) (q (q (q (w 0x91e31d863903c7 0xbd2194c89d0bd9 0x13a217ac045008e 0x1614311862506ba) (w 0xa4c2ee8413083a 0x22f21f6c63d0c72 0x6aa1f7c88b05fe 0x6ae1de83b9071a)) (q (w 0x227640980e51955 0x1fd43ec832f0fbd 0x251e3bb861a928b 0x284e3ff82ff1005) (w 0x3253cc0370a75 0x18044174b838226 0x2794250883b185b 0x181c41a85730c26))) (q (q (w 0xc1e1838113183e 0x116c129c2530c25 0x15cc63f89b2983f 0x307c43589e70c22) (w 0x2e0c183881f0612 0x18044d988b0983f 0xc2460f84a110d6 0xc1e5c18307103e)) (q (w 0x22c63a687870005 0x2dc260fc5a50c49 0xc244bb4b7189ee 0xb2455d874492ef) (w 0x1c141d64c338596 0x6400b8744986b 0x165c4a34c379216 0x15c0888130928f))))) (q (q (q (q (w 0x161c30d40838106 0x2fce2bd8bf28223 0xbaa61eca5b0245 0x12245264ab7956e) (w 0x181c43c4a4d81f6 0x15ee2bd861498ab 0x273a059c0b30261 0xaa411a49cf8c9e)) (q (w 0xd444c94c5b8ab2 0x242c0078c3698bf 0xf9e02483e6986f 0x2dea341c0490d05) (w 0x212c1744b7b858e 0x1b3e3678b2e85d3 0x2cca597c5a51669 0x36c5914b338b4e))) (q (q (w 0x2cd60738b569647 0x2e3a297cb330a5d 0x16ac2774b57863e 0x2ca61848b2889df) (w 0x2a8a5a7c309169d 0x1e5c3cd4b8f8c96 0x2c4617f8b108f37 0x2822637c2230001)) (q (w 0xf043314c758c9a 0x1de64ec87788cc7 0x2e8207ec2ff01f9 0xf407a4ba185fa) (w 0x2d4e17b8b5281eb 0x1b8a4a9c03f12a5 0x10dc08042fb85f6 0x1b8e21e8bd48203)))) (q (q (q (w 0x226a1a9c3531781 0x13dc5d3489b883a 0x2bb61808aec974f 0x170a5a1c3011685) (w 0x21416145c3962e 0xc0c59c42bd857a 0x1af617f86bc8587 0x2fca59cc143096d)) (q (w 0x168c59e4bc18952 0x80c58c45a38b66 0x49c2e582f08b67 0x155c5d785449633) (w 0x7e43b84baf841a 0x172c1764bd583d2 0x16ac2cf8b3c8b97 0x24546138a168b3f))) (q (q (w 0x2fce3858b3a8b57 0x31fe49b83731119 0x1a7e347869f0205 0x1f1a64bc5a10c49) (w 0x189460284d50b42 0x32d612d82749957 0x49a65cc2d50ed1 0x236265dc199009e)) (q (w 0xb245b348d98592 0x7fc4714b6785c6 0x51c1658b6711b2 0x32fe26e8626997b) (w 0x2d9c46c80391739 0x32f444382cb01ce 0xdf41754cbd828e 0x24dc32489329983)))))) (q (q (q (q (q (w 0x2254325888a9987 0x231c32588bc998b 0x18942198626998f 0x28a2665c6411993) (w 0x24d2666c0c3031e 0x334643b8ccf8c0e 0x334e40f86031075 0x20d441c8555106d)) (q (w 0x155c2ad893899ab 0x24c42ac893299af 0x222a66accd519ae 0xc43946f98df2) (w 0x169c00c4cd790ea 0x31dc4914cd98b72 0xe9c50287d898ef 0x181c4374a058336))) (q (q (w 0x28141d64cdb924e 0x3376303891c940b 0xaa44954cdf90da 0xaa440f4ce19066) (w 0x127c5fb4ce390ea 0xfd42b483e699cb 0x180c49f4ce787fa 0x33ae303883499d3)) (q (w 0x260c50e4ced903e 0x20d42ff883a99df 0x33ce301887299e3 0x21e267ac5ff117d) (w 0x2b3c1d64cf78c06 0x18ca3b2c7050eca 0x260c5c38ac39586 0xf7c56f4acf92b6)))) (q (q (q (w 0x258c4c18bcb15d6 0x33e6302891695bf 0x306c43082fd10b9 0x25b64b68c0a9837) (w 0xff6252856907f9 0x1fba605c5ff1069 0x248a67dc9110196 0x19045c04cfd979a)) (q (w 0x242c320863899ff 0x32fa680c4450886 0x27a44774d038ca2 0x341e30388fa9a0b) (w 0x22fa601c0fb1805 0x135400c4d098c0e 0x17fc47d4d0b89ca 0x343e0c78aaa9a1b))) (q (q (w 0x2eca688c3670c7d 0x11142a442f785ee 0x16c4ec4bb38882 0x34163008d049a27) (w 0x29522d1c5ff0b45 0x2ccc2d14d1585f2 0x16fa2d1c903082a 0x14c420b840d12aa)) (q (w 0x168e48185a30af2 0x31322dfc9e711dd 0x23ec173859f0ade 0x240c20a84170b46) (w 0x168e16288688b3f 0x25560f481f907c5 0x2ff268bc20d05e1 0xcb45924d198536))))) (q (q (q (q (w 0x346e1b48b26964b 0x344268ec2c710d1 0x241a221c443088a 0x15bc2fd864f189a) (w 0x167c481843f088a 0x15e42fd4c4d9a1a 0x111462689070c9e 0x167e2cf8903087e)) (q (w 0x23da2fdcc391215 0x202c68187870eca 0xc5c19689070dce 0x6f42e486031a2a) (w 0x105420b840d0ab2 0xdcc2cf83030552 0x10562b48bb2881b 0x10362fd840d11fe))) (q (q (w 0x2eca20bc5690c1d 0x105c47f49038ac2 0x30e65c885f29767 0xd2431285b71a0d) (w 0x34461b6823e989b 0x10362068d15910a 0x347e181832b1355 0x18ac626cc4d0169)) (q (w 0x212c4b689070606 0x167c15485c91a3e 0x348418c8c4c9a43 0x25b44838d1f1096) (w 0xaa45d985c9081a 0x180c483440d8b3e 0x103620685fa92db 0x18442b984a113f5)))) (q (q (q (w 0x103445b82d913ca 0xf6402e440d92da 0x23ba4b6c3f313b2 0x168a4ecc4a10c12) (w 0x36c55745a3881a 0x31365bb8ca49767 0x184424b88f30bf6 0x168c442840d10d2)) (q (w 0x103647b8a6d0fce 0x181447d45a39532 0x168c477840d14ca 0x168e5548980881b) (w 0x165c2f7874b1291 0x17ee2e48559053e 0x1f9c3a5c0df05c5 0x212c180834d12aa))) (q (q (w 0x154447f85fb16ba 0xb2c44f821f07c6 0x23c22282c70592 0x241c111859f0882) (w 0x1034326890b0ca6 0xb14442408f85ca 0x2a441d3408f811e 0x31140de890b0886)) (q (w 0xbf4686890311fe 0x22dc15482c5110a 0x1d9210fc59f011e 0x2d7465243e38f0e) (w 0x221417e841511fe 0x242c2cf808f116e 0x103410f89070c82 0x128c5e4408f858a))))))) (q (q (q (q (q (q (w 0x184c2b98d06843f 0x1036255808f10d2 0x105604789d910d1 0x10fc20a857312d9) (w 0x10341118441010e 0x21e04788691a0e 0x2b8a047c4f708ed 0xaa41d3440d841a)) (q (w 0x86c2b58aca882b 0x20b221fc087105a 0x15465e68443810e 0x25aa2fdcd050885) (w 0xab41d747658046 0x3404483482d833a 0x15f4221484b8bf6 0x194c1a0862490d3))) (q (q (w 0x22dc17b8d1c8683 0x2792477c8851096 0x23ee2fd890710d2 0xeb2481c65314d1) (w 0x1544479490b9872 0x15f42558d128aa3 0x25c451c48f38886 0x255627b837315ce)) (q (w 0x146c18b84b90c51 0x1e2c4a887430752 0x17ec4838a390f1a 0x12140cd800d09ee) (w 0x154447987e70886 0x167c42588fb116e 0x1f9c4aa8d1492db 0x23ec45b855111e6)))) (q (q (q (w 0x150a4b8c59f1096 0x40435d86950422 0x17ac07c84bb0cde 0x11dc28e851b013a) (w 0x1d0c34b83ad0df6 0x1e242c389510d72 0x28e44b6878d0f16 0x10d4242895512e2)) (q (w 0x13dc04388c90f62 0x66c221800d0b92 0x212c2a888f30fce 0x16fc47d88b70b3e) (w 0x2ee2043c4430afa 0xbcc44f410189ee 0x80c2a8810111de 0x110c2208445179e))) (q (q (w 0x21c47f843f110a 0x262a108c8fb1096 0x3ec10844358ad6 0x10fc44285510912) (w 0x1f9a043c08711fe 0x241a043c08711e6 0x23dc43485fb1376 0xc641d44087810e)) (q (w 0x137c405421186da 0x2cf221fc4e309a2 0x245c40c84e109a6 0x40e34e81028883) (w 0x1472221c49715a5 0x2442211c51b0846 0x279a222c84d098e 0x193c40b44d38ad2))))) (q (q (q (q (w 0x167e5ff891c8aa3 0x11922dfc0091225 0x1cd449844658b82 0x17ee269891e8bd7) (w 0x265234aca530da9 0xa4237469d8696 0x200c19180b48d77 0x202c2d387fa8647)) (q (w 0x33243128d03099e 0xcbc40147b18c4e 0x51219bc3371032 0x5160a9815d0966) (w 0x57626a85a7186d 0x2d418c83251189 0x2460438090864b 0xe521c1c0870705))) (q (q (w 0x21c3344395810e 0x6604380188967 0x5a334c0871535 0x21c0074017810e) (w 0x1f9e0438c74801f 0xd4a425c0871411 0x21c1c34353810e 0xad604382b4870f)) (q (w 0x33620d5c0870355 0x21c1cb4869810e 0x21e0438d0a872f 0x2072087c10f08f5) (w 0x14da442c9d711ce 0x137c0aa489f88c2 0x23261af89c4916f 0x239e48b884d101a)))) (q (q (q (w 0x245a477c2a317f9 0x24b2479c9190c82 0x250a47bc6410c96 0x24ba47bc8f714fa) (w 0x243247dc65f0c9a 0x23ec66348ff979a 0x13542d38af291f7 0x169c26a820e920f)) (q (w 0x15f441e49558c4e 0x25c62b48be692db 0x262e022804908fd 0xf124ddc643166d) (w 0x16d431149d787ae 0x641e245b589be 0x282620f89d9802e 0x5c00780190ee5))) (q (q (w 0x5c00c875a94a7 0xb4460b4a7d801e 0x137c2688c369537 0x2cf626a86269597) (w 0x56c0b780a10371 0x10fc22040a182ae 0x190c313416f88b6 0xc4c12482748883)) (q (w 0x135427287c69773 0x22e41978916979f 0xcb418c880097cf 0xb6419243238646) (w 0x305e3228638864b 0x2261cc57f1335 0x57442d4c758956 0x189c66486251036)))))) (q (q (q (q (q (w 0x331e26a8c3682bb 0x33266cc4ab12ad 0x8742a640cd8afa 0x276e4ed85f0843b) (w 0x294a5f2c4e317c9 0x2072680c8510b4e 0x1892483c7f9120e 0x643a74d058692)) (q (w 0x242683c00f002e 0x9120d1c1af0346 0x28f210dc21b056a 0xc24418424587b6) (w 0x39c33942b59176 0x18442b3866087b7 0x7e43a245678c26 0xa6c46b467383d2))) (q (q (w 0x2c9c3c0888091af 0x2e4c1928876947b 0x342e0c5851a9727 0x283442f831b107d) (w 0x21dc199883e9a1b 0x1b43ae49fd93fa 0x234c14b83ac9a27 0x22044004d158cde)) (q (w 0x10e405c4801901e 0x347627b84748173 0x64c3374d1f8172 0xa9c4694185830a) (w 0xa6c0ca87fa8327 0xeba690c3a70752 0x7e43b94d238536 0xcac14d83a69a4b)))) (q (q (q (w 0x55e26a81569a4f 0x34a6693832d0ff5 0x20fc695c3310ff9 0x217a690cd211a52) (w 0x65459383a90646 0x1aae2d486aa9a53 0x842696c0970471 0x168466347818f02)) (q (w 0x34be26a8a52998f 0x18aa698c35f139d 0x1d72699c92b19c2 0x1ff269ac1e503e6) (w 0x348a69bc31d0632 0x25fc31a4d238656 0x29d654d8a749a73 0x18a254dc4f5163d))) (q (q (w 0x213a58fc4e306be 0xa746964d3b9642 0xea40c983ae853b 0x21b20c2cb55030a) (w 0x349a0c9c85f1102 0xc0c19581d51382 0x22de26888b69383 0x244a696c0bb05b5)) (q (w 0x18aa69ec8730c12 0x12ac1294d3f8552 0x29d65d58a7484a7 0x181c4094bab8216) (w 0x247c69f89209a83 0x351630389329a87 0x28743c689510586 0x2d41b683191a86))))) (q (q (q (q (w 0x27341818573059a 0x20fa6a1c9650c9e 0x34dc4c24d478692 0x164c41f8b1f0ffa) (w 0x1e344c489510b0e 0xb3405a819306da 0x21d427b857310e2 0x350c439886d19c6)) (q (w 0x15a44b2864f139a 0x94c4e684ab1756 0x27342b98cea930b 0x19824c2c985103e) (w 0x25944c28b1f97a6 0x594430425384a6 0x21842b98d08930b 0x94e12984ab0c26))) (q (q (w 0x25925d5c4ab1569 0x12144c34b1f963e 0x94e16282529a87 0x21bc2b98607124d) (w 0xb1412984ab0c26 0xbd4166839a84a7 0x94a17ac0890116 0x4c2129c4ab13a2)) (q (w 0x154c3094131836e 0xe6e3038936836f 0x94c4e688790ae6 0x25b44e64253858a) (w 0x21ea6a5c2231a93 0x1da26a6c37306da 0x7ac39c4d4f83fe 0x16dc6824d5183fe)))) (q (q (q (w 0x35561b98a549aa7 0x15326abc5350c49 0x50c0ab41c5838a 0x2f0e14d8bc282af) (w 0x1d7438f81f91099 0xb8c16382c91142 0x1ce26acc35d0596 0x7ac6a74d5b83f2)) (q (w 0xf401f82f09a9f 0x34844e78ce29abb 0x21344e789149abf 0xea414d82a9062e) (w 0x27d26b0c195075a 0x32644c949f58ac6 0x33026b1c6191256 0x7143554d6592ba))) (q (q (w 0x1aae1f285630bae 0xbaa04dc09b0a3d 0x3bc1764d678512 0xbb26b5cad31ad3) (w 0x256c6b54ac7958e 0x10a401c83f89ad7 0x35be27b8d429adb 0x1fc5de86d9055d)) (q (w 0xb2c6a7407f813a 0x1b6606d835d05c6 0x1b645dec60910b9 0x193c4c946d99886) (w 0x1b6612986d89327 0x310e3278cab0c4d 0x1b6612986d911c5 0xaa43c6831b1511)))))))) (q (q (q (q (q (q (q (w 0x224431988410266 0x2d46a681f90056 0xb8c16388d91886 0x223a471c0db06ba) (w 0x1b643ff4a8980e2 0x18d236cc253110e 0x32ae2e486e70f0e 0x1b40fe8a59001d)) (q (w 0xd2c26384d509ca 0x32ae6558a5483fb 0x18d43c486970375 0x21ca0ddc3730b92) (w 0x35c60dd8d4f80e2 0x189426a85a10815 0x35ce3278c050c4e 0x187462e80a90641))) (q (q (w 0x14c29b8ce70a76 0x15844d480d907b2 0xb54169875e8153 0xd2c1638d730152) (w 0x6ec4398d7113f6 0x18241638d7310ea 0x36636c84ab0696 0x4b2190cae510e5)) (q (w 0x121468f43d981b6 0x6741ec832110da 0xb0c1d681810316 0x1e2c35c89510552) (w 0x3bc52a8a5f1aba 0x18cc3c686ed1466 0x20fa0c5c2fd06e6 0x21d2190c35d06be)))) (q (q (q (w 0x1d621ecc8731166 0x4bc164802b18ea 0xf6406d82e30596 0x3bc0c586090642) (w 0x1bb45908a3314aa 0x2d4319878d12a2 0xbf41b984ab01b2 0x1b9c1f140d98db2)) (q (w 0xdcc52a85c90ab2 0x214a097c2a905fa 0x35520c5c933139e 0xb1c4368d4f05fa) (w 0xf645ac8d4e87b3 0xb1c6b9886d10ea 0x13dc36c83730696 0x2b1a1ecc60901b2))) (q (q (w 0xf8e17e84f106e6 0xb2423d802b078d 0x1e2e06d82e30266 0x21c44cd855b0b21) (w 0x17143c5879d10c6 0xc840c0819d0a2a 0x1e1c59083ad0c62 0x256c37386990e02)) (q (w 0x41c39a83e30dd2 0x13ec27a843b09e2 0xbf41b980750552 0x2448f4075816a) (w 0x13dc17e8b5d00ea 0x273c43a4075816a 0x215a1f1c321107e 0xb24327801b03f2))))) (q (q (q (q (w 0xf8c06d82e30c22 0x256c3808b210642 0xbf41b98107158e 0x164632786108a2b) (w 0x2d403a85151242 0x13c427b860907b2 0x1d636c84ab01b2 0x36648986ab13f5)) (q (w 0xdcc17e82c71956 0xb4c16a875c87b3 0xf644fd834b0152 0x94c2f18cab1226) (w 0xb1c17e83730956 0x27ea054c6d900ea 0x2a448a83d99326 0x2a603a82c70696))) (q (q (w 0x366163812f01b1 0x189426a85a1041d 0x2454097c6271992 0x13dc48680d9184e) (w 0x1b64129834b0152 0x3562054c0750c32 0x2454161886b01b6 0x1bb452a89131166)) (q (w 0x36617e837312a2 0xdcc1618d6b0e01 0x2574563451585fa 0x317617e80db1ab2) (w 0xbf45ae85151225 0x243462e886b0b56 0x1e34319888109e2 0x1d405480b501b2)))) (q (q (q (w 0x1b641b984ab0c32 0x33044b9863280eb 0x1d603a8baa8153 0x205a06cc0711029) (w 0x205228ac1bb0b22 0x206228ac5150012 0x12ac28a8c5d8c02 0x145603a880d0db2)) (q (w 0x2c4a655c64f132d 0x2d6c06c4b1381be 0xdcc308864f102e 0x2ad427b880f05fa) (w 0x12ac36c80750a2a 0x172446d83ac80eb 0xc7465240d98552 0x18d43c689510756))) (q (q (w 0x14560ca82a90b92 0x145436cc5911121 0x1454004888e8a2b 0x236e1638d4c8a2b) (w 0x2ad4304885d0a2a 0x25a228ac2530956 0x242c380844b12c6 0xaa427b84fb075a)) (q (w 0xc5444ce78b92 0x35341d587011306 0xaa416380b5063a 0x2174308864f1122) (w 0x222455a81950c12 0x94c443851509ee 0x21d228ac0750956 0x6ec0548a89994a)))))) (q (q (q (q (q (w 0x6ee17e8373041a 0x654154870b0759 0x24e2385c2fd06e6 0x16440dd870b0012) (w 0x2bf42df41bb8c12 0xdcc0dd8d610e02 0x359459341bb85fa 0x2d6c43a82c7016a)) (q (w 0x16fe17e8373041a 0x1c044ad84f1158d 0xbf41b982a9075a 0x15a448f470b832a) (w 0x253427b86130e16 0x18242c885bf0c26 0x2b4c48945bf8376 0x256c5c38a5501de))) (q (q (w 0xbf41b98d610e02 0x13c427b85bf121a 0x1d428a8ab50376 0x1ecc5c340758956) (w 0x145603a8b028377 0xc6c15181810755 0x20e440e813312a2 0x193c0fc802b0f1a)) (q (w 0xb2430887390c66 0xd7417182cb016a 0x145440f80db058e 0x94c41083730956) (w 0x18c228ac0750ff2 0x2e4414645bf8dc6 0xc6c2c982a30756 0x2440fc827f103a)))) (q (q (q (w 0x20e441a898b0e72 0x69c6a882c90aa6 0x2d43278181033e 0x18443c582e30c26) (w 0x207c06d82c706ba 0x13dc41881071606 0x145427884f509f6 0x1e5c413882b0956)) (q (w 0x1fe4129882106e6 0x41e2558ab500ea 0x67e262819517dd 0xdcc0cf8b071831) (w 0x17e459341a7905e 0x69c27b8b0884ff 0x1d44108107105e 0x15842a5407584a6))) (q (q (w 0x322450b41078b82 0x40417641a79186 0x145603a8164851b 0x17e651c8bad0f19) (w 0x1cd4460840d117d 0x18cc3c486970ad2 0x1a5c4a4470b8c26 0x172451c85590f12)) (q (w 0x1c2c45d80091182 0x1842385c25310fa 0xf7c2a3478b9912 0x1e2407786970902) (w 0x17245ac800305e6 0x225c46f84f1041a 0x22ec30982c70aa6 0x21843c5870b09ee))))) (q (q (q (q (w 0x94c43e84ab0a2a 0x2eac30c8075104a 0x1b542d2873a85e7 0x218228ac561038a) (w 0x22e416385478c12 0x21f4179837d112e 0x21ea03ac07504a6 0x210a179cd4d164e)) (q (w 0x27aa385c859063e 0x100c23e47b39ad2 0x9141698cb88807 0x210e2b98a30848b) (w 0x223a43dc003165e 0x13c4558887b17b2 0x260c1888633026a 0x353417987010da2))) (q (q (w 0x181c4468245016a 0x4d650f87ff065a 0x1d5c019803914b1 0x2ffc235843f05aa) (w 0x3843ab403385a6 0x1fec169803301a2 0xd5c2a24033943e 0x18cc2788b8d07be)) (q (w 0x1ba437386970f0e 0x9161b9820d14aa 0x205a179c373159d 0xcc45980b50586) (w 0x1c046938b25102a 0x4d41b9824505e6 0x1d42558a1f04a6 0xeb41a48d5e8067)))) (q (q (q (w 0x34a43fe81951a42 0x1ecc43941358ffa 0x4d4380895b15fa 0x94c019885d06e6) (w 0xce03a84ab143e 0xb2c01c82c90789 0x2ffc235862105c6 0x9164c580e30c22)) (q (w 0x94c1228c1b0065 0x1be2019c0750956 0xd5e59287011306 0xd5e1ab8a1f0ffd) (w 0xd2437cc9cf1121 0x348c1d788410552 0x2234655889090f7 0x222427b860715d6))) (q (q (w 0xcb443d87011306 0x28a243dcd4d032a 0x72c30e846f0176 0x26a44f18a3107aa) (w 0xaa4303888d0ac2 0x21ec44788b31122 0x287c3ff8195065a 0x1d4255825306ae)) (q (w 0x17843ab43578066 0x247243dc2d305aa 0x18c4101891f020e 0x260c17b8a55143a) (w 0x41e303837312b6 0x41c3808b2510f5 0x205217bc373143e 0x13dc45980a9041a))))))) (q (q (q (q (q (q (w 0x2c94161880f102e 0x2d450f81070e02 0x12ac1ab837305ee 0x1c02083c03300ea) (w 0x287c09a82c399de 0xb1c436885d06e6 0x28f447187fe85ef 0xd5e444885d09ee)) (q (w 0x256c27b87011a75 0x2a61068a550152 0x2c8243dcc75123d 0x28f43c687fb12a2) (w 0x2a6054887b1102 0xb8c16581f90eb5 0x21b4071835b0592 0xb2c0fc875690f7))) (q (q (w 0x38c1ad82c905c6 0x2a443d8a3d0ffa 0x2d46a68357143e 0x12ac129810705ee) (w 0x1b62054c03300ea 0xc744a883ab0552 0x22043ff878d032a 0x13dc05a8d4d11c6)) (q (w 0xbf460d8889058e 0x12ac12980330152 0x2c9417987008067 0x287c12287f9103e) (w 0xb0c59240a986e6 0x20841b98a1f0ff2 0x28f450f87f8820f 0x41c40f82c7016a)))) (q (q (q (w 0x1d425580a91062 0x94c019882106e6 0xa8c2c888388153 0xb8c1658d5a820f) (w 0x41c40e82c906b6 0x1fe40ca831d0756 0x22043c68951143e 0x9141638831016a)) (q (w 0x2a460e881f01c6 0x94c019882106e6 0x12ac55a80750956 0x2a658f80748067) (w 0x256c4c18ac305d9 0x15bc5ad88c2820f 0xb0e39d85391182 0x11ac30383d5117d))) (q (q (w 0x1d4122886105e7 0xb0a17bc0330956 0x72c0ea88450b6e 0x1b6c30382db117e) (w 0x1d9c1698323020e 0xbdc05d80d101c2 0x306c4308a1f10fa 0x94c2558075048a)) (q (w 0x1d9a083c033104a 0x91616985e105aa 0x34407082d30ecd 0xdf412288968587) (w 0x94c43e84ab020e 0x265a083c0750066 0x11ba122c8c31912 0x15841ea8a310c3a))))) (q (q (q (q (w 0x9145ad88c11352 0x307430c882510fa 0x17e40d342459a12 0x69e45d86191182) (w 0xb6c45f81cb1489 0x28743c686e10c0e 0x3843b382d30646 0x69c12280bb01a2)) (q (w 0x287c45d882510fa 0xbcc03a40e1983a 0x225c16180330956 0x1d408380e106fa) (w 0xcc129887d0956 0x28e44bf840c81c3 0x23041ea88bf0f16 0xdf4071846b0c32))) (q (q (w 0x94c43e82c7112e 0x22ec070886118ea 0xcc41284ab020e 0xb8a019c0a900ea) (w 0x1d65a582cb1a4a 0x2a617e837316b5 0x38630c8c990c21 0x38405480091251)) (q (w 0x20cc129888b0956 0x12ac55a8033117a 0xd741658b668067 0xcc41d440e18ffe) (w 0x32d20d3c195020f 0x274401942458562 0xd2c0ab42b18956 0x10f421d863482af)))) (q (q (q (w 0x20fc0d387fc8587 0xbde4c68d4285e7 0xb2c3ae8d350e95 0x27428f43238592) (w 0x1fa04ec19d075a 0x1fe1d6851f0506 0x203a1abc4fb1a15 0x164c4ba45e1979a)) (q (w 0x247c5f189208bf3 0x18765938a3d0e02 0x325a36cc5a5157d 0x1b6e30c892b1932) (w 0x34ba370c2a30c55 0xd2c31386db1992 0xac430489188db7 0x1e2e1068c5a8e97))) (q (q (w 0x21ee25183d517c9 0x65451a80bb1735 0x181c49b887b1036 0xaa4251889503aa) (w 0x16dc42141d5907a 0x216c30389371167 0x2f5a0eac8c703aa 0x7544a088df8c9e)) (q (w 0xac4497874b1a96 0x37c3a241d584a6 0x3bc4ea40cf819e 0x1d2e380895b05da) (w 0x7e4015885b0e3e 0x22bc16483690e8a 0xbf406d82c705c6 0xac3a548e38596)))))) (q (q (q (q (q (w 0xb241b48745164e 0xbf417182c7115e 0x1d2e471881b0596 0x1d12471cc751279) (w 0x1d2c06f894d8592 0x2694471474b8596 0x206c42d88af032a 0x1d2c1ae835b068e)) (q (w 0x24bc0ea88791a92 0x94c1588895118e 0x94e06d8c4083ab 0x94e12982cb0ce5) (w 0xac40ea86031285 0x7560ea8baa8563 0x83c12e85a704f1 0x18c213cc4e509aa))) (q (q (w 0x5c418a407f80fe 0x56c035826f0372 0x1db20b8c14302ae 0x7f616981fd05aa) (w 0x18a2137c9d10fa9 0x303a18ac4e50b72 0x2f6c3f746738b82 0x216e27d86e28e97)) (q (w 0xeb42df84fb15a1 0x1304224851e91c7 0xabe36b82ae8893 0x12e426285510c4d) (w 0x169c13082768aa3 0x186464c86da84c3 0x243c50e89f88daf 0x244c3558cfa8db7)))) (q (q (q (w 0x20bc4e08ba10c0e 0x25f4489497f910e 0x27ec4d580030b82 0x2434101897f12fb) (w 0xb344438a9f156e 0x260c4ad8c8b0336 0xcac48788ef0e02 0x1fa416c8c6d109a)) (q (w 0x1b6a4bfc1d50c12 0xcac47787011306 0x18ac48782d918da 0xcac645897f016a) (w 0x1fa416c8c6d109a 0x221a4bfc1d50c12 0x26ae1b9836d047e 0x339a4bfc60912fe))) (q (q (w 0x3ec51049c18ab2 0xaa45d08b531226 0x221c3f4819b105e 0x1724560863493ab) (w 0x260c0dd84971226 0x2d4c38080ef12b6 0x6ee487819b075a 0x7c426a825d04ed)) (q (w 0x99448884450b6e 0x9e416a8d1283e3 0x1ac0dc425d85a6 0x1ae0a1815702b6) (w 0x244c2e48d391795 0x1ac5df83df07ca 0x50c25b84f10a0a 0x97431485a7041e))))) (q (q (q (q (w 0x6ec14a849703e2 0xc543f482d918da 0x25fc16689d5110e 0x50e0ea8609121e) (w 0x24340abc0fb0519 0xb344438143185e 0x7543f482d918da 0x1b6a0a1c609121e)) (q (w 0x844380898301fe 0x243c0cd82d918da 0x7742e9891082b7 0x56c05a41bb8396) (w 0x18240ea87e90286 0x25f20a1c6091356 0xb344438ab70406 0x213464588d7105e))) (q (q (w 0x260c19680c30336 0x31b44068b250e02 0x270406c41f185b2 0x1ed40dd891304bb) (w 0x2ec448941bb91da 0x6ec41789fb0006 0x260c36e82db03e2 0x31b459287010e06)) (q (w 0xcb4061819b05b2 0xb3444341bb901a 0x1fa40ddc1bb06e6 0x170406341f1921e) (w 0x244c48689830c62 0x2c9c13f8a3d0e02 0x20340f880b506da 0x1fa416c8c6d0286)))) (q (q (q (w 0x50e304890f03aa 0x56a0ddc34b0375 0x50c0dd80b506da 0x182448781d50fd2) (w 0x4be1a5812e8287 0x213446b8959105d 0x30c0cd89cf02b7 0x6ee097880d065a)) (q (w 0xcb40dd834902b5 0x66c097880d0186 0x27c4f6412f921e 0x1c044c18a1d121a) (w 0x4bc05a836d0422 0x66c0a18c27122a 0x18243f4890f18da 0x4be16c81d50c32))) (q (q (w 0x28020a1c04d0251 0x216c319412f825e 0x4bc0b2415b8c62 0x7fc0f589de825f) (w 0x1fc42b08a5c82cb 0xb2c16480a90eda 0x1f640b282c50fb6 0x1f520b2c12f03aa)) (q (w 0x7543ec81650e5a 0x2eec68e4165825e 0x6ee1ef83e50fd6 0xf7402e80a507e5) (w 0x28f463541f18852 0x59425642118fa6 0xde43f5416583aa 0x6540cf84f71382))))))))) (q (q (q (q (q (q (q (q (w 0x1f940f58b230fa6 0x9e60ea87ed0f1e 0x175c3328d1d0fd5 0x14ec1e4845f0e4e) (w 0x1fc42b0851507be 0x178c16287db0152 0x1f6413c82230176 0x12b40ea87ed025e)) (q (w 0x2c8a13cc16503aa 0x13dc635427f8592 0x1f5413f87d3033e 0x1fb43ec816504f2) (w 0x2dd20b2c12f03aa 0x1cd4256419f8592 0x5960ea8165185e 0x67a13cc3730785))) (q (q (w 0x2a43f885690376 0x1fb413c82c50fb6 0x88c0ea812f0fb2 0xd7413f8c62833f) (w 0x145c06c83788377 0x1f540cf8c2f0a22 0x59426287d30376 0x1fb409787d904f2)) (q (w 0x264c256416583aa 0x28f405187ea833f 0xd741a387d3016a 0x193c13c87ed033e) (w 0x4bc3ec81650fe6 0x343ea416583aa 0x9e617e83c2833f 0x75409787d902ca)))) (q (q (q (w 0x5960ea8165033e 0x13dc4e08d4f10d9 0x21bc433879d17de 0x8fc42e427f90ea) (w 0x9fc11fc37306da 0xc24437819b0916 0xa360978d7302ca 0xf7c1f28d1d10d9)) (q (w 0x242c289863485b7 0x8d4101854f0b82 0xb6c34a88710ab6 0x1b1412e887316be) (w 0x1c0438286651306 0x122c433879d1302 0x88c67183090336 0xa3411f84b910ea))) (q (q (w 0x594097886f1ae6 0x66c245827e851b 0x9fe184812f10de 0x1ff426283d9047e) (w 0x594097886f051a 0x260c0518192851b 0xdb438f83798e02 0xc241a58321016a)) (q (w 0xa6c0b144458c9e 0x2d545a78027084e 0x52c22f83af0752 0x1a9429587290e0a) (w 0x9e06283090d46 0x117c3898427079d 0x1adc39481850296 0x1d1c39f860512a2))))) (q (q (q (q (w 0x304051886d1ade 0x1ff406284c5004e 0x219c3ce864f088a 0xc5c184819b0916) (w 0x2d7c2e08ae0804f 0xdb4001863119ae 0x58e43a80b50326 0xdcc46980af0205)) (q (w 0x29c413f814906ae 0x314262818d1ade 0x1d0c0b1834b0ffa 0x1c244c1852b0d4a) (w 0xebc38087030e0a 0xa3418b802719c6 0x219c3ce82230612 0x4bc437819b0916))) (q (q (w 0x135459c402782ca 0xeb415688e28207 0x1b6416a875e830b 0x233c31484e50816) (w 0x1bec151833a831b 0xa360cd8b3b075a 0x146c16ac4f71851 0x11160cd848b0677)) (q (w 0xa34256c4fb17dd 0xeb415681630616 0x1cf43a3898312a2 0x219c3ce8619088a) (w 0x21d4183819b0916 0x40c0c64445828e 0x353a081c57505a6 0x20fc68682a30c56)))) (q (q (q (w 0x207c08180b5098e 0x21b42788875060e 0x1a52081c86f09ee 0x18d42e4887305b6) (w 0xeb438086651306 0x131c081883f0546 0x21d4183819b0916 0x27ec40f857d10de)) (q (w 0x207c1ec84450972 0x4bc4378165004e 0x11166b78c28831b 0x27ec2ba85b715ad) (w 0x1ca4179845f0792 0x11143a3873f12a2 0x6343fe80c5098a 0x9c40f83070916))) (q (q (w 0x8fc097886f02ca 0xde41d4418d825e 0xbce0cd800d0c9e 0x21cc4c186730c61) (w 0x1af4315870110ba 0x21d418382a311de 0xd2c19080b505e6 0xc5c40f819b028e)) (q (w 0x11144c683a885e7 0x66c17987fd060e 0x8fc179c317103e 0x7544378027031a) (w 0x1a22013c165025e 0x1c94391871b0b9e 0xd5c03f418d889e 0x6360ad818c80ff)))))) (q (q (q (q (q (w 0x824119811705e1 0xc1e37c8840822f 0xd5e40e89cf1071 0x6321bcc30715da) (w 0xb0c22f84210782 0x15720c6c48b163a 0x81433387550c0a 0x108611c8233041a)) (q (w 0x2084222c2a9060d 0x14160cd84ac889f 0xf401d803f1631 0x1ca4352818c8077) (w 0x1c0438187051306 0x636245851f1536 0x14464c981fb10ad 0x95a28bc7410251))) (q (q (w 0x17140ad855d800e 0x13d421d85cd0892 0x17363188bef09f6 0xde4003840904ad) (w 0xb141838cc10512 0x95e0f68b68800f 0x173e16482e303e6 0x32405f85cd000e)) (q (w 0x2c740c680bb018a 0x260c35287430c62 0x1c14384895b0da2 0x13ec27a843b0e02) (w 0x1a422e9c48b17de 0x1fc390878504aa 0x17a4349879b104e 0xa6415484490bce)))) (q (q (q (w 0x2fbc27d84f50876 0x215a14cc51f075a 0x1b3c4c9851104ee 0xf842a285570316) (w 0x1e1c0a083130492 0x1ba437386f10d2e 0x10ec1bc89530dca 0x50638a84f709f6)) (q (w 0x62e42389cf11c1 0x1a3c358813f0281 0x13d421d82971a2a 0x113c14a8aa109f6) (w 0xd5c0c5819b075a 0x174c5f782990283 0xb1405f80c9016a 0xc4a124c48b0336))) (q (q (w 0x1e6c09f8cc10382 0x1a3c15486b11042 0x260c3188283000e 0x92439e895b0da2) (w 0x32405f82c50b9e 0x13ec27a843b0176 0x2a841d6848b17de 0x1e05a819b0ba6)) (q (w 0x117a124c64f0145 0x1ca414c8129004a 0x1e343c280f30cf2 0xaa4410807f01fa) (w 0xeb42458bef0876 0x260c34642778336 0x4a4350895b0da2 0x3cc09f8141009a))))) (q (q (q (q (w 0x13d4245844f01fa 0xa5c34786b11542 0x13ec21d819b075a 0x66c2e9848b17de) (w 0x18c44b98cc08283 0x208415782830502 0x10ec16282770282 0x174c1d68bef09f6)) (q (w 0x66c1638007016a 0x125c24041418916 0x2aec16583c70eb6 0x3bc13bc2c90bc2) (w 0x5041628ca301fa 0x122c5f784f709e2 0x2d40cd85d31542 0x1420a0c2c7000e))) (q (q (w 0x1112140c0250552 0xb1414082af0f06 0x941e0866f0d02 0x18c4094845f0506) (w 0x256c4c186790e52 0x50439e87470e7e 0x2fbc27d843b000e 0x66c2e983ad0916)) (q (w 0x1e82003c2c7016a 0x122c003803b058a 0x2a041d640078336 0x1082012c2ad0896) (w 0x1c1436283070316 0xd5c02782a7075a 0x1cc05d82c50b9e 0x1ce245819b004a)))) (q (q (q (w 0x1a943a1809b0251 0x27204dc7050e12 0x1cc04d80990a2e 0x1e0cd848b000e) (w 0x1ce0b2802708ba 0x1ce204cc0e50035 0x954335801d0596 0x1ac4377813f0626)) (q (w 0x266c347866f0f1a 0x3dc07982c902b6 0x2084413882b01fa 0xeb437d82a90f2e) (w 0x142ae409d8336 0x25458e85bf0b8a 0x1a94161837f0c62 0x1c0438286d11306))) (q (q (w 0xb142e7809d0283 0x2ee204ec19b0916 0x1ac40f486ef027e 0x56c34787390f1a) (w 0x3dc07980d301ca 0x209c415814d01fa 0x1e5c41087f9103a 0xefa07bc30b0002)) (q (w 0x53640280d301ca 0x80c11e803504ad 0x1bb40948cc10096 0x5340ad878d0cf2) (w 0x3dc1648ca30076 0x1bec14a82a9058a 0x66c2458619075a 0x66c245809d0282))))))) (q (q (q (q (q (q (w 0x18a430286ce806b 0x12ec0398ca5006a 0x1c25c84c50982 0xd60ea8165004e) (w 0x1ce31484b71665 0x9dc41b84431061 0x117409180b101de 0x287407f863309e2)) (q (w 0x1c0438289830d4a 0x66c24582ad075a 0x193c42b409d898a 0x5cc0b6862700e6) (w 0x18642e780010372 0x1a9461a40738616 0x2c60cd80b1054e 0x154432780d30131))) (q (q (w 0x1cc16484b90c4e 0xd40498ca5013a 0x9c0ea80070972 0x1e0138ca702ca) (w 0xd64488c430ffd 0x23844c986050f81 0x2a6c57684010812 0x1b143a182c3022e)) (q (w 0x1c14384895b1306 0x32414d83ad0e02 0x1ce24585050336 0x2664688ae511b9) (w 0x3bc07d820d0842 0x1cc0278cbb0466 0x1c1436286a50076 0x66c245829b075a)))) (q (q (q (w 0x1ce1618aec8077 0x66c24584ad0319 0x9b204ec7090e86 0x9428f80670bca) (w 0x1c0c36980c908ba 0xa8c38286a5163a 0xea438487430892 0x19e245819b0636)) (q (w 0x1b8c34780051681 0x1af46518820800b 0x112403380050162 0xdfc16186d1012a) (w 0x2c7438089830c62 0x1d0c54d87050d4a 0x122c18d83a90e12 0x2f3446840058336))) (q (q (w 0xec3358067904e 0x2fc09f845d0d5e 0x2c7450e837f0192 0x1d0c54d87050d4a) (w 0x260c188848b0e12 0xc3c4ad8cc10382 0x1c043688005006a 0xee0cd831b0752)) (q (w 0x26c05880670cd9 0x4fc35886b30d1e 0xa24128803b01e6 0x28cc660830f0622) (w 0x1b444ad8005006a 0x18c450e837f0586 0x1a9458e87011306 0x1c243a18a9b0e0a))))) (q (q (q (q (w 0x66c245831b0752 0x1616380b5058a 0x69c01ac09b0139 0x122c00280c5098a) (w 0x9c0038ca70336 0x2e0c410400582ca 0x25ac01e8120800f 0x18c03083c102b6)) (q (w 0x2540a5845f0892 0x14ac39486a50e86 0x1c0c38287091306 0x12b415183ab0e02) (w 0xc74245819b098a 0x18e16280068077 0x14033c2ff0612 0x29ba002c165004e))) (q (q (w 0xd1c30c80010c42 0x205c370881481ef 0xd7407b8a7f1496 0xd1c05a8317161a) (w 0x19b4064809a81ef 0x1ac4359866b0d1e 0x704128813f0d5e 0x3cc18783110512)) (q (w 0x3dc3ff8a331982 0xdfc40086311536 0x256c36889830e86 0x122c1d487010e12) (w 0x2d41b683170336 0x20144048b0d068e 0x32c204dc35d0f26 0x292c40b88150546)))) (q (q (q (w 0xc2450987f914fe 0xc5c0cd8b0d0136 0xd1c05a836d06ba 0x122c01a8a7681ef) (w 0x1314062836d0336 0x486006881c822f 0xad441c86210145 0x341a386190002)) (q (w 0x45c18481210076 0x2fbc21d84f509ee 0xdb407b80c5098a 0xd6c1a381b5016a) (w 0x122c0cd800506ba 0x16013816503aa 0x32a201dc2c900e9 0x3de054892913ea))) (q (q (w 0x254c17889a10465 0x32405f811d022a 0xd7401d8850822b 0x30f41d6403b9022) (w 0x3ec106852c823b 0x486093823301de 0x484027804d15d9 0x1c144ad86a50d8a)) (q (w 0x235447a83ad0e02 0x11e43b081248243 0x2bb20a0c0fb024b 0x11e402687310dda) (w 0x1aac48d80fb0282 0x235447a851507be 0x1b5c2f1888b1066 0x1b5c05489291952)))))) (q (q (q (q (q (w 0x4840cb8187022a 0x20cc14d888b1022 0x1c820a0c8f511aa 0x117c34984af0796) (w 0x297c3c183110c66 0x1b444c187290afe 0x1c043818a5312b6 0x1c7c25c84d509ca)) (q (w 0x50445280010636 0x6040cb8187022a 0x235447a86190242 0x20cc14d88110f7a) (w 0x256c17641159116 0x8cc10681788243 0x1b1409080ef0236 0x249a0a0c7010e0a))) (q (q (w 0x8e4494855b0d56 0x48436b86c10152 0x1c7c08c811f016a 0x4546178141075a) (w 0x222c419829b1022 0x5940ea803b058a 0x32b201dc005004e 0xc2401d411586e6)) (q (w 0xd7408a8aff1066 0x1401381651022 0x4660a08c2e8077 0x24ac64c80a31235) (w 0x46408e80f701f6 0x338207bc619075a 0xd6c07b811f939e 0x3de41980c5031e)))) (q (q (q (w 0x46459480c115d9 0x1c044ad88d511ea 0x63c06287050d4a 0x2144198829b074a) (w 0x63c162888b01ee 0x15ac12140f79066 0xbac00182031252 0x2a84380895b1306)) (q (w 0x29fc076892b0052 0x7b42e788a50596 0x51c428835b058e 0x1afa014c2c51116) (w 0x4ec10984fd0e6e 0x2541888633049e 0xdec1878d0f01fe 0x88c16388a51982))) (q (q (w 0x1c044c186d112b6 0x24ac198818f0752 0x256162888b14fe 0x2541518a7f1255) (w 0xfba04ac0f70052 0x45404a80f7858a 0x59401380050076 0x3943b8400583aa)) (q (w 0xc24006881e804f 0x25606481428077 0x25408cc2a700e5 0x260c4a886791302) (w 0x122c39e874712b6 0x125c55a41218336 0x50e01e869e8283 0x1fd4184800d1075))))) (q (q (q (q (w 0x2dc40a0892282cb 0xb1c1628d4d1126 0x1fd40978c8502ca 0x116c002860103aa) (w 0x26020a0c62d073e 0x122c058822f013a 0xee01d87d882cb 0x18b40ea830904f1)) (q (w 0x2bc34d416d873e 0x28cc188837f040a 0x256c368898305d6 0xc745938a3d0e02) (w 0x2c8c3b687d3003a 0x1e3c17182cb0592 0x26443f841738fc2 0x31bc5d087ef0c42))) (q (q (w 0x6d414d81d9032a 0xd6c1ae87d70fa6 0x1fd416287db02e6 0xe7c31681d508b6) (w 0x329c30081410396 0x5ce0b682c7016a 0x1baa013c0271031 0x12e43c18165073a)) (q (w 0x6d40768c6f003a 0xe7c31681d508b6 0x2ec05886010282 0x66c24581210d52) (w 0x1d6c24b847e8243 0x3bc09080e5078e 0x2d9c0a680fd1622 0xb8c16582c90176)))) (q (q (q (w 0x45c65381410396 0x5b40b982c5016a 0x2d0c35340fd858e 0x216418880f3044a) (w 0x4641ac8a331982 0x256c47288191126 0xdfc38286c50da2 0xc5c59d87011306)) (q (w 0xd740da809a81e7 0x25454d80f30137 0x1c243528743163a 0x3f418b8b3b0e0a) (w 0x66c2458117058a 0x75422d816d02e6 0x18040a0839f0c5a 0x3ce16380b5194e))) (q (q (w 0xe7c31681d5033d 0xbfc03140fd81e6 0x842031c0f301fa 0x3f63fa87d50376) (w 0xb2c17182c9004d 0x224c5b88cfc8233 0x26a090c83b058a 0x3f4090811708b6)) (q (w 0x18c1cf862d03aa 0x329c16380b501e6 0x17843fc409b8c02 0x48416280e116e2) (w 0x3f408b81410396 0x329c16380b501e6 0xe7c31681d50c02 0x32dc39c414d80c6)))))))) (q (q (q (q (q (q (w 0x3845b8814d01ca 0xb1417182cb0592 0x3f408b81210136 0xb1c05a80f300c6) (w 0x72c1cf862d03aa 0x18e65386010282 0x21c434825f04f5 0x4a2043c15109aa)) (q (w 0x6143c686790eca 0x9404e86fb0892 0x117a04dc19b0916 0x19e439481290502) (w 0x13d404d87470e7e 0x1a2433e83ad17de 0x66c012809d0df6 0x9a41d6409b8916))) (q (q (w 0xd2079c19b1676 0x27201ac48b0336 0x31426281350162 0x88c245839f028e) (w 0x2fc078811c813b 0x12d433685bf0ce2 0x21c40e8855b0b12 0x25431486950b0e)) (q (w 0x12e425d84c105b6 0x19944c186a50d32 0x1c04382870704fe 0x9744c0887316be) (w 0x1e746b9887519c6 0x122c0cd886710c6 0x8fc04e87fd0446 0x7543ec803b0282)))) (q (q (q (w 0x116c097860110ee 0x2c6031862d073e 0x64c0b1864f013d 0x3cc43887011306) (w 0x2c4190834b03b2 0xec3ec809d0ffa 0x18c3008877047e 0x75422d812f0282)) (q (w 0x26a04ec39f0c5a 0x314262809b895a 0x66c43388630f3a 0x135403540b18916) (w 0xa540af82610816 0x21dc1cf83ad051a 0x1f640cd88670f3a 0x1ae18587fd0076))) (q (q (w 0x1ac38487430675 0x122c0cd81cb004a 0x21d405887fd062a 0x27440f82f307b2) (w 0x7543ec803b047e 0x4bc03188770282 0x1804316839f08b6 0x169c0b8840a80d7)) (q (w 0xc5403584b90c52 0xf6443a80b10ffa 0x21dc11f809d05e6 0x7543ec803b0c02) (w 0xe7c22d812f0282 0x1fa035c0630c5a 0x1bd437887430f0a 0x199c09f81bf0626))))) (q (q (q (q (w 0x2fc37d868b0d5a 0x2fbc27a84fb004a 0x173203fc48b0336 0x1c2436889830e86) (w 0x66c012807f0e02 0x2d422e80bf0916 0x218c3ce80bb00d6 0xf6443a80b110ce)) (q (w 0x21dc11f809d05e6 0x7543ec803b0c02 0x116c097883f0282 0x1ae031862d073e) (w 0x12b401a80250519 0x27ea01ac48b0336 0xc2c01a84b9098e 0x21d405888670f3a))) (q (q (w 0x8fc04e82f307b2 0x1f6401d860110ee 0x4bc41f814103aa 0x18c316839f08b6) (w 0x66c04d403580d6 0x3e4614407f8916 0x48c094802312d6 0xab40ad878d0cf2)) (q (w 0x218c3ce83ad0df6 0x8e40f819b10ce 0x8c380898302c5 0xd403f84bb0982) (w 0x219c431879d00d6 0xf6443a803b0916 0x2740a0823f05e6 0x75430088770fb2)))) (q (q (q (w 0x18b41cf845b025e 0x1e740ad402380c6 0x112454d898310c6 0x3cc38087090e86) (w 0xbcc1ec88750046 0x50443b823f013a 0x66c245803b0c02 0x116c09780630fb2)) (q (w 0xd61cf862d03aa 0x19b443881d30ce1 0x17c428e85c50206 0x218c3ce80350896) (w 0xa8c05887fd10ce 0xcec25c87070d32 0x8c07987090e86 0x207c17983d910ea))) (q (q (w 0x50443b823f013a 0x66c245803b0c02 0x18c3ec80c9017e 0x18b40ea845b025e) (w 0x161c3144035873e 0x56c16a809680d7 0x12e403580350252 0x1d0c54d84490676)) (q (w 0x1c1438489830d4a 0x21d401180f30e02 0x27440f82f307b2 0x180443b8141047e) (w 0x122c0cd88630f3a 0x4bc031803b0fb2 0xe7c31681d508b6 0x8c08a886e8047)))))) (q (q (q (q (w 0x18b41cf845b025e 0x18e1a38c52806b 0x314a035c1eb0a71 0xe7c22d8023000a) (w 0x256c3db407f8c5a 0x2e84380891b1252 0x47c18e8a771a1e 0xc2411188110f96)) (q (w 0x3bc572891a812f 0x1c044ad8a33153e 0x21c6378181075a 0x24ac67080a91252) (w 0x25c0a38d311696 0x1fb41848223016a 0xb14445803503aa 0x4bc437807f0396))) (q (q (w 0x2144316839f08b6 0xb1c0118601125a 0xe7c22d812f10de 0x72c17180230c5a) (w 0x116c097886f00fe 0x21e011862d073e 0x260c66085b30c61 0x1c7c380809792b6)) (q (w 0x24a42b082c7016a 0x18044968d630152 0xd40ea87ed0612 0x4bc43782c51116) (w 0x249c316839f08b6 0x8c03f808703b2 0x21e1ad8c5280ff 0x343c4d280ef0a59)))) (q (q (q (w 0x256c162888b1466 0x20443e583a50e02 0x24b41a3835d016a 0x214414d83170c02) (w 0xc2401a807f010e 0x1fb422d812f10de 0x8c1cf862d03aa 0x1804014892c80ff)) (q (w 0xb1403a8b831a9a 0x7543f682c9058e 0x21bc03f883310a2 0xe7c22d812f0046) (w 0x80c66040298c5a 0x1c042b5895b17a2 0xa8c31583a91252 0xb2c53f80ed1256))) (q (q (w 0x1f2c22b888b016a 0x2bfc16282e3058e 0xe7c3f680f704ca 0x20443e5810680eb) (w 0x140e580748137 0xa401a8601125a 0x116c097886f03aa 0x1fc419862d073e)) (w 0x18c45240298046 0x3586da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,1720444884228038718),(2,5152358504695070872769140565221412),(3,819686471887028249),(4,1892568),(6,11342643257),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1080952980809744496),(17,1008876142029611073),(18,2292152473388800892540878122647569),(19,76169005086741383913373724),(20,1008909679147524161),(25,9371954901325375021183),(26,554654266023120519001109176383),(29,810731500172943412),(40,1188972292932182020),(46,756688309946753156),(51,99510164856857),(53,1062977070777671843),(55,140753059455191),(56,1892567),(57,63476924660163584491142427643201323012),(59,1135006621698654332),(63,1008876141224140841),(65,534854781218009700555769921681),(67,8264992624868865081429),(71,12618144956902229598230),(72,95668115996806),(74,693273021504043192437245681669),(75,1022608598670229508854118809655),(76,82470217891907),(77,6490925717457783418627029664636953),(79,17181745367),(80,4543804502870635766708869174321300),(81,17181843671),(84,4685981958109330333737),(86,2097393),(89,7969714099905545527432),(90,1523770),(91,117659959255191),(92,3763455571901072670726),(96,693273020434064477219677478917),(99,15973802199),(102,17181630633),(103,9371761230047717007486),(108,2576145825245948775514051157762080),(112,9334872255946023157788),(122,1764762774112797123438590556241924),(127,14093884491596093202491),(128,11474446824332237398038),(132,855784545655709849),(135,65289927250954462520598674),(136,1711498158918041660),(138,8264956566379864531007),(140,9298005789396368850972),(142,1785012996066870552296478654775316),(146,217903743633599932210637602824),(151,9371954912322101698613),(152,4543794599349214674518097890771080),(161,212949262803023434589264822288),(162,465521675725584822268471689356),(170,1053962173263904832),(171,314466089676631048810945503257),(172,1153060607593193629),(174,77380624540839779907239964),(180,693275137234948523123475161108),(183,1053963823134769180),(193,703177749821822150881258446868),(196,240186967199380982620976496648),(209,869290396399902854),(213,77380661164111953040482438),(216,1013416029299327112),(217,5192853998051396058752934149816464),(218,1008911880453062808),(219,1769577),(221,9334867745748857061400),(222,38387564200831634429632553),(225,1878024136908111907),(226,8560329690579020873893),(228,7084252354570109820987),(234,139653010686105),(235,732891937394506636878170759173),(239,732891939054749633958316810245),(241,1008928926708973759),(243,2072801),(248,4706083593994918269281531493286020),(254,76473007541679302886227992),(263,1053962173800874068),(266,141300197212272),(267,9445872482560639459504),(269,574474000815766656490729963654),(270,1044962120432017571),(271,1031441424804159622),(272,1035927981531652258),(280,17181761751),(283,97020134199069293020495880),(285,13245271212161739063344),(290,56826413392396192471875724),(291,9445881514501187780822),(292,16980517079),(297,9371761236095299428478),(311,118757456674840),(323,1153060057501368422),(327,633902075796053851399440351440),(334,479166756170136186004127616116083961135121),(341,129661463554701342867070988),(344,1144037463540572213),(346,7896071247040891789337),(349,118761551200389),(350,1080969475564863656),(371,9335119983066211024996),(372,1053962173263740972),(378,139650863128711),(379,97019876115810490356604957),(381,217896187293811511616619069460),(390,255046175868089589565036535849),(394,1139523418284466333),(400,1139514620110077996),(401,7822266263499940503636),(402,1135012671696379957),(404,34156213174255431560331334),(411,1135012669683114037),(414,1900759),(416,139104060186811),(425,77378373722802569438535814),(442,21103644591356310488466182758950109190),(445,11437247068867953680409),(448,25636626511),(449,869299743993495686),(450,2150158270771006118235230364327970),(451,8634058123377506697396),(452,995415928669397190),(453,1153061708312879287),(458,1148522920622030982),(459,869292046204256390),(461,139653278580789),(465,125358553669732),(481,99516003303448),(482,887298196832829572),(483,109412279795844),(486,1459212463857246212),(487,1459221259950268420),(493,1139529467276206237),(494,1026937276964839556),(497,9334863235549139206188),(499,15436792007),(502,5192928284428276736202445264945333),(510,1040455222940958856),(513,767589927709886165942012411959),(517,1053962173263806516),(518,108203546837467422882455593),(519,923326993851793540),(522,96718234826099057001693225),(523,2097383),(524,986377388634980484),(525,1058434982672908420),(527,128657491853447),(529,12986944728738331992096),(530,15973802150),(532,70126110225840184721735812),(535,140754468577477),(538,127007888580761),(543,1139539363417989148),(544,1148557009375428796),(545,127008492937366),(548,106389641527145573804253216),(550,237708971168674583382570696710),(555,837764099160416317),(556,1080987069898653840),(562,11843886117762129264688),(566,66498779121444518171295876),(595,141304223744064),(601,105015240040582),(602,111225344855152483302383633),(617,1892565),(629,1135030266232471708),(631,16175112397),(633,106389051204313617468227613),(636,115758226189219107797663769),(638,12913153249393756520478),(645,1008928926708973726),(646,1144037465621479582),(652,29319919527920164951162950),(657,5213136408561742125424598364635288),(661,3416349),(663,9335119983066211024940),(675,105565196558400),(687,1085494519158710445),(690,1062976521021759652),(691,9372081023559176749248),(696,1080989263283986477),(701,140753663361193),(705,1860047126492176426),(708,111225861386506195044180016),(712,16980517080),(716,1080995317913796799),(719,8412706206637498335318),(721,1967609152768379904525398819807257),(725,972894076066988116),(726,1148557009375518910),(730,1153060608197435597),(737,500914421643819640010762882085025894088710),(741,1265545583910117398),(743,846776247090577452),(744,742796666782169733297973993489),(747,76775645023141755612479656),(749,1148547113166889158),(750,1080995317913796782),(751,1144046262788374702),(757,126458266435684),(762,106390084321065884673318929),(764,314470925970277396721267245101),(765,117662039195734),(766,120960776315013),(779,17181638825),(782,39881505357633039859188360173580648477),(789,314470925933212749247818432560),(817,25390246427773483714920452),(818,3383639),(820,869292046472691846),(826,140202028310681),(827,4685968442364189663302),(828,3547417),(829,1860038329056813078),(833,15436816583),(834,3219725),(835,144818663312169507141646626205061297288722112259039369118408032260),(836,14351918195407746891782),(843,3481959),(844,3481969),(846,1153060607123480733),(850,3449113),(852,1585320401054588960),(853,76776124638487672060821672),(858,2097381),(859,3547421),(860,3514711),(861,8117540287062857556101),(866,3449129),(867,139653614125141),(868,3186987),(869,17181843685),(870,17181745368),(872,3383611),(873,3416365),(874,9372026982013452738758),(878,3416373),(879,128105990455360),(883,3449143),(886,3547447),(888,3416379),(891,4746549368930806831902675183091852),(894,123157584019508),(895,774708206148550700),(901,9297996777242667491372),(902,11437373169657520111641),(904,3219781),(905,3252549),(907,118210385584192),(908,14352044320389790793794),(909,14499618272979467206722),(910,14610298737421724516418),(911,96716463925155532466659369),(916,3416405),(917,1013427027301343380),(919,140750373953600),(922,1876183),(924,756693807639068712),(925,129757876101284),(929,3514721),(930,1144003375592931454),(932,3416421),(933,972870438445940760),(934,3449191),(935,1026909785281298532),(939,729668911339962396),(940,1035916984536039526),(941,963859390498111574),(942,954852191243370580),(943,810737003167514676),(947,864780198695960640),(948,819744202422255670),(950,729666712316706840),(951,15101239489),(952,1134996176338190460),(953,1008895386771816544),(955,3416445),(956,594281344819634411846419677316),(960,115759332993861880834859040),(965,732894659211671279964430606372),(970,17114603689),(978,140753059455189),(979,2097365),(980,1967626490578870498490043366293524),(982,15827743316089871466528),(983,116560380330068),(984,9445872500152690114588),(985,93700274388791536025796663),(991,139654889193557),(992,564532698138107373520033136656),(995,1053962173263822902),(997,1008892082800304153),(1009,119311239397460),(1011,9408708771837367287942),(1027,1080995318115123374),(1029,1053962173263609884),(1041,139103322153113),(1044,8855234388183685071007),(1046,96718234970215894344990737),(1057,15839568085),(1060,125354795245596),(1061,77380661164108104548483206),(1074,125355600551976),(1085,1139536614101590169),(1088,14093884482798926438459),(1090,1026915284315185189),(1100,16980304065),(1101,77380661375804228291485889),(1102,8412530538214551486492),(1103,8707908163813372534997),(1109,16980287681),(1112,1616862092798517310),(1113,139103590588589),(1115,9335106465120168443968),(1124,1153060608197107869),(1125,756688304644497463),(1131,160950341060667706951990509588),(1132,100067705913398),(1133,819754646507102271),(1135,16980517077),(1139,77379702018953322516807708),(1141,106179065807071620372715647736749119029252),(1143,792315780876008606474164346905),(1145,1157541660923494484),(1147,141295700901984),(1149,141295700672576),(1151,116559574646868),(1153,139103590424745),(1155,626469296887594293143093444636),(1186,9298023803244316696600),(1187,15385147569555768836141),(1188,13208364209916567019561),(1189,1153060608667033781),(1190,1144013820953395326),(1191,864796144299327633),(1192,3547457),(1193,1582191373794258791636246970105860),(1194,5192923327831383181441316425015380),(1195,17114833112),(1197,3383607),(1198,2629943),(1199,1445689569004937254),(1200,314470926117851349313292787760),(1201,3383655),(1202,17181614233),(1203,3121473),(1204,59485184133954048180597458016432947206),(1205,23575750763100529028571140),(1206,139653614125096),(1207,3449175),(1208,17114652897),(1210,38387564223371075928965168),(1211,96718234826097956214775833),(1212,106390158035981836896362528),(1213,100065961246871),(1216,96717644530288697490612249),(1217,3383679),(1218,116561118920768),(1219,106389051217824416216391709),(1220,38387564223370525569056809),(1221,14497276039),(1222,2892097),(1223,11843246596168608317472),(1224,17181761765),(1226,1153060607123488925),(1227,140753663467736),(1228,1013428677709635732),(1230,864791187838803993),(1231,17181630677),(1233,3137889),(1235,5131917625767301738456255799099424),(1236,140752992379096),(1238,17181769881),(1239,1157541660923265108),(1240,959366236701114504),(1241,1157524068602740788),(1242,954858789118541908),(1243,139103791751321),(1244,139103792013528),(1245,1148557009375502556),(1246,139104395919529),(1247,139104395894953),(1249,1876184),(1250,1153060608197230765),(1251,17181761749),(1252,17181843687),(1253,1876121),(1254,1900697),(1255,139104395690157),(1256,1769641),(1257,1384601),(1259,959375033398083718),(1260,8634058123378244501636),(1261,911200946126250429721539641392),(1262,869295345141883030),(1264,224496517633718386492145986908729745885438107503951876),(1265,127558718496932),(1266,16980443329),(1267,1900757),(1268,1745065),(1269,127008090284182),(1270,15302557749),(1271,125357211164736),(1272,7969817686545936883848),(1273,139103792013465),(1274,1139537714687156397),(1275,16980312257),(1277,15302557876),(1278,1135006073687121981),(1279,138552692867125),(1280,16913170485),(1281,959353042561581192),(1282,6490995049355604497063292279652400),(1283,140204712984792),(1284,1053962173263945860),(1285,3137917),(1286,837764093053476917),(1287,262470492258846274375257702404),(1288,1153060607123529885),(1290,1843369),(1292,17181253785),(1293,1153060607593242781),(1294,1720444883154165822),(1297,1153061707440644286),(1298,1148557008301646014),(1299,9297996750854388424749),(1301,140204712886460),(1302,16980123817),(1303,1148557009039663285),(1304,129757943210197),(1305,11437553315291949621270),(1307,111225344864159682825420845),(1308,115457101755155197662519358),(1309,1076457628526428294),(1311,1085496718383685828),(1312,96718751334932021089067056),(1313,1044961021926908037),(1314,127008962683044),(1315,1153060607593291957),(1316,1004400035360940166),(1318,693275741660924309344107044884),(1319,16175112385),(1320,255046175757382102974789394468),(1321,1053965472738410592),(1322,11437445230550160171049),(1323,127008962699430),(1325,2629913),(1326,127558718095493),(1328,9445872497405053075629),(1329,17181712537),(1330,17181745377),(1331,17181630617),(1332,17181745321),(1333,16980385945),(1334,2097305),(1335,2097367),(1337,139650057355349),(1338,7969961830872681488534),(1340,1044961018638409861),(1341,2109531549725297279084583215955976),(1342,1053962173935091798),(1345,2109531549120834369277268628602888),(1346,140204713033918),(1347,139653278580821),(1348,131948912001076),(1349,16980386008),(1350,2097377),(1351,17181761752),(1352,11843273600171770306601),(1353,17181614185),(1354,15369732309),(1355,9371810779537410039833),(1356,17181712597),(1358,9371995421074818834541),(1359,11437373172956122243097),(1360,96718751334931471333040153),(1361,17181712599),(1362,1582191373794443236556237485244420),(1363,1974497),(1364,11843201542577732378649),(1365,215421214094099937019488895001),(1366,108864805871769),(1367,869294244891959444),(1369,1785012995462407642489164067422216),(1370,1144052858851360960),(1372,215421214167891417464180047897),(1373,846776247090651269),(1374,140203907670214),(1378,837765198806908986),(1379,93699942347398209253867575),(1380,7969961814378463568008),(1381,9372085528807870210174),(1382,1445689569004937238),(1386,1396207697866981431),(1388,1153061708246114494),(1389,1153061708246114526),(1390,1153061707172241598),(1391,124829560836994051271876709),(1393,13208440776058035019814),(1395,12617996332616766644249),(1396,138553766936661),(1397,1720444884228038750),(1398,6287740115727710018373574700695556),(1399,138552961630310),(1400,138550545711189),(1401,1053962173263708200),(1402,1892577),(1403,138553565610086),(1404,140754400804949),(1405,12987512183940916641824),(1406,15237474509734327803945),(1408,1974465),(1410,140754602934335),(1413,100616588656680),(1414,1139514621720625180),(1415,2072817),(1417,846776247359053957),(1418,846776247359086725),(1419,1657386792259280944),(1421,1139514621720789020),(1424,96718751334931471333171241),(1429,102262970523709),(1430,864785694038827049),(1431,1139541013222342768),(1432,9335119953372283437108),(1433,1139541012483776624),(1434,815240603533221972),(1435,1153060609002873052),(1437,96717644530288698296041497),(1438,1153060607526142109),(1439,732891937394538163725098360867),(1442,51512696575883124135019456332206366745),(1443,6346436628220253446184),(1444,1585320401323098191),(1446,693275741697817797491660365832),(1448,1720444884026351671),(1451,1135007715773882427),(1454,38387564200828335626313769),(1455,128105185067060),(1456,17114661057),(1457,38386973832960382882734105),(1458,17114636513),(1461,125906229436460),(1462,1031427680908771372),(1463,15369773249),(1465,1876193),(1466,8560329690579020873890),(1467,38386973832960382815510553),(1468,1720444884026662999),(1469,12147785786),(1470,17181761705),(1471,1148541614534877382),(1472,2097321),(1473,11341864985),(1474,1157564208361808085),(1476,16175079640),(1477,138551015538812),(1478,122060220833990),(1479,17114603735),(1481,9298023806544730660925),(1482,8449581680388622942342),(1483,1031427680908943508),(1484,17114833128),(1485,125908578640020),(1486,14295793812),(1487,17181843609),(1488,31132238211059700178690080),(1489,232759326963668701521337565204),(1490,1445707163338727446),(1491,2576106206327918440218564139098134),(1492,230905965559902),(1495,31133566412665653113053225),(1497,869294244891959449),(1498,14093884491596093464663),(1499,2576145825246207174060566898851862),(1502,100067638419510),(1503,7969961822626277163157),(1504,132506252026009),(1505,96718677547956825762406441),(1506,17114529985),(1507,96718234970215894344867865),(1508,8449581680388622983302),(1509,13208440776058035019846),(1510,1761449),(1511,9335106465118087782454),(1512,1044928033423794309),(1513,1974485),(1514,9297974259800998035580),(1515,17181843669),(1516,15504023768),(1517,15369699497),(1518,17114603673),(1519,17114734761),(1520,17114734824),(1521,1860056472676524094),(1523,9298113881829370470453),(1524,1013428677709832349),(1525,1144037465621504158),(1526,76775054655265005635027096),(1527,38386973864503724363726880),(1528,21103462044720837143538590079263096840),(1529,314466089897892898503926415385),(1530,125359358976096),(1531,17114603736),(1532,38388006967746293205024816),(1533,15101075625),(1534,96717644530287598515912729),(1535,120960709206164),(1536,124522938381425169314283545),(1537,1072082673599156540547327492104),(1538,1139543210634739869),(1539,767592343199765657278906556457),(1540,11584834533905108541466),(1541,125355600879656),(1542,15503917225),(1544,138551350829120),(1545,138553767493696),(1546,138553767395380),(1547,1148557009174143198),(1551,1153060608600219836),(1552,1153061707440677054),(1553,96768365985945),(1554,131953542955062),(1556,98967388602420),(1557,116561118470208),(1558,116559507857448),(1559,1008923978503487577),(1560,1008923970248548377),(1561,9371792765691542872190),(1563,1144042962843959422),(1564,4766589109642071602924424840478726),(1565,58035080899032148666163225),(1567,138550612820022),(1569,9335137972173537517622),(1570,99514191454269),(1571,138551350698048),(1572,125358553669716),(1573,139650124464182),(1574,54708579247453688683634713),(1575,1148545461214216256),(1576,15302557821),(1578,139650057355365),(1579,123159530414176),(1580,117661972275286),(1581,732894659211671279963491057700),(1582,138548934778908),(1583,9445872508951535820981),(1584,116560379936822),(1586,1157541659983642688),(1587,98966248071192),(1588,125354526547992),(1592,138548666343448),(1593,138552693653588),(1594,1892505),(1595,138553767673942),(1596,864790645130166336),(1597,66498890031610684440100996),(1598,9482356117299551666240),(1599,9371972910221762240575),(1600,1157541660788949056),(1601,15302295677),(1603,1157542759495286848),(1604,141295566585920),(1605,7822284272946888998961),(1606,1157519670690938924),(1607,1157557054086283376),(1608,138553766740053),(1609,138552693006420),(1610,116558433919000),(1613,131956697178224),(1614,140754468438109),(1615,633901771387635373739038384182),(1616,846776247090577541),(1618,1482810),(1620,125359358738517),(1621,139104396026072),(1622,123157449801782),(1623,138552827101269),(1624,314470925933212750347397103648),(1625,138553767657556),(1630,846776797651771446),(1631,1153060607928795293),(1632,11437553315291949621286),(1633,1157550457016418404),(1634,1157525168248848438),(1635,628950013407461923093472321662),(1636,140754468577468),(1637,140204712763580),(1638,160950341060667708600922382361),(1639,138553766936629),(1640,138553767395452),(1641,138550546071592),(1642,1080990369708310633),(1643,115461271246279345634263092),(1644,17114833049),(1645,125359359426656),(1646,125358687567925),(1647,125358688338006),(1648,8855446054062535483441),(1649,8855247895676850700337),(1650,17114603733),(1652,138554572144693),(1653,125355600289832),(1654,125356406538280),(1656,138553767297064),(1657,126455917813862),(1658,125357211492416),(1659,139650057355389),(1660,138552693194853),(1662,138549807513686),(1663,17114833065),(1664,76473302856242410617045036),(1665,139103321948317),(1666,1153060608666984621),(1667,1053967671761666148),(1668,125357210992693),(1671,215421214094099937019488870425),(1672,100613837299775),(1675,93695551328666912121233430),(1676,792310943992116007042155880473),(1677,96717644530287048760156189),(1685,6641530463815530348589),(1686,11363865418738669363236),(1689,39881383549284934556411373321651183672),(1691,810733699196231739),(1694,126458065748070),(1695,314470925933212749247818432553),(1696,125354794983452),(1697,106389051217823866460577821),(1698,131956697071669),(1699,9334903784443023360044),(1702,837769594772398143),(1703,118209580417076),(1704,8449424029661579591720),(1705,1153060608197222573),(1707,9445872504553489268901),(1715,11437481259347179135023),(1718,70126110225840184721973384),(1721,9335137972173403299892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478316 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc0a584cb0e35 0x4ec27e825104ce 0xdec6048a9f061e 0x14ac3198cad018a) (w 0x1c0c4ad86d11306 0x235447a809b0e02 0xd40438851062e 0x1403f8833001a)) (q (w 0x1fb41ae87cb1022 0x24b41a388a503aa 0x116c097886f0c02 0x8c014862d073e) (w 0x7e40f48738800b 0x7cc37f4023903a 0x8e01181ed03ca 0x21d2014c1f51aa1))) (q (q (w 0x270c4384035954e 0x1d62ff888c80c7 0x1fe0f581ff0035 0x18143008b731269) (w 0x26e2548bda810f 0x28da04ec4a917b1 0x15c09940b18546 0x3c61ee83f480af)) (q (w 0xc24079c6011075 0xdb418e8cb081ef 0x21e043800481fb 0x24c2081c601127d) (w 0x180449d41078bfe 0x24ec0548892822f 0x113208fc83b127e 0x96c1604121809e)))) (q (q (q (w 0x48209ac27d04f6 0xaa462d82390416 0x34c01341218ab2 0x10ec33b40279032) (w 0x4fe4788439087a 0x286a0a0c4cf0815 0x169c0a0414d89ba 0x20fc68286271992)) (q (w 0x1f6c05487f08283 0x133c40541518fe6 0x1ec20afc5a702b7 0x194418b832d0656) (w 0x534695814082c7 0x136c5304141862e 0x189c0af862482cb 0x205c69f881482bf))) (q (q (w 0x194453187ee82db 0x21c0f3800482e3 0x24c469f8932800b 0x189c2678af2810f) (w 0xd2468281650b4e 0x22141518ccc82cb 0x5340b287f9103a 0x5ce1ae8d0282cb)) (q (w 0x4760c780c50239 0x5e60c780c50245 0x351a0c2c5870bdd 0xb1446c4187868e) (w 0x6361cf8b928317 0x2e220c9c34f1979 0x10405c4197892a 0x1e4ce80068173))))) (q (q (q (q (w 0x343a0cfc35f0629 0x10cc48341a7863a 0x6fe2ab89488373 0x29e20e8c2fd0f15) (w 0xcb466641d383ee 0x7ae19588d683cb 0x187207cc0f90311 0x454497418986da)) (q (w 0x7ce17f85a2822b 0x4820fbc48917e1 0x195c62f41218612 0x79618281e4840b) (w 0x3e20f5c30303d5 0x67401240f98912 0x48621b8120804b 0x2732105c02305c5))) (q (q (w 0x27433042118aa6 0x172c0bc42139322 0xc1440f422585fe 0x2bc0a1422f8612) (w 0x2a4459040af82c2 0x10401f85448287 0x10632d8a98807f 0x24c20b0c5731221)) (q (w 0x1fba119c5ff15ea 0x35c3b642398ae6 0x27a43ea423f81d2 0x14fc02081508487) (w 0x2f642ff87ee84ab 0x95624f82550fe2 0x95e29f8bd302a1 0x17fc3f9855f0fdd)))) (q (q (q (w 0x29045e182a90fae 0x1fac50e878d12a2 0x95c3f885670922 0x186462282550fda) (w 0xbf41b9862d073e 0xd6c4e742558fb6 0x14fc46f815084af 0x1fc212ac2550fea)) (q (w 0x1d2a12ac25509a6 0x128412a87d50bfe 0x2f34006818884b7 0x1f4c3ee8a150fda) (w 0x1fd44de81bb058e 0x1f542508c0d04b6 0xb1400287e904aa 0x2a455389148313))) (q (q (w 0x221c316839f03aa 0x244c04e8c488377 0x18b41cf81d50376 0x2745358916813b) (w 0x276316839f03aa 0xd6c4268c8b0bf1 0x244c2aa85ff122e 0x26c60689151222)) (q (w 0x27441783231782 0x221c1b981d50952 0x624162862d073e 0x2fe4446409b800a) (w 0x326c04ec1bd0552 0x1e8c5e441bb858a 0x1f245e441bd837a 0xb1446d81bb037a)))))) (q (q (q (q (q (w 0x62404d8c450946 0x14a401681328377 0x6f63e28b94805b 0x1040dd82330426) (w 0x1864251862d073e 0xcc0c4809b01c6 0x88c0c4862d073e 0x24fc0548af68377)) (q (w 0xcc0208a6b1126 0x18b41cf82230376 0xce0c4809b058a 0xb2c4b2802d0e9d) (w 0x17fc234846b0592 0x298a016c0e30946 0x11a402d81330a52 0x2f6c3cc8bc88083))) (q (q (w 0xe7c0ea84a3005a 0x10441d402d8c5a 0x75425180e314d6 0xe7c04d8033005a) (w 0x1f72016c1890c5a 0x1fa2019c31f058e 0x265a020c0050942 0xb343ee409b8cb6)) (q (w 0x1f4a0c4c3031a7e 0xcb43ee87d703fa 0x1fc20ddc3190656 0x32ac3f9818917b2) (w 0x210a0c4cc690376 0x32ac0a841bb8b4a 0x1fd40c48c6917b2 0x9bc3ec804118ce)))) (q (q (q (w 0x21aa020c02d0082 0x6260168151800a 0xe7c1588a6b13fd 0x24420fec0050c5a) (w 0x7f40c4421396e6 0x208c0ea41898082 0x17fc43b839f0c5a 0x62430181fd90e2)) (q (w 0x7f2119c02d0082 0xb402081890c0e 0x8cc0b8893484ab 0x954316839f0562) (w 0xb4020818903fa 0xe7c5b981d4805b 0x2b542a541718c5a 0x256c4c186310b82))) (q (q (w 0xdcc2b08a410e02 0x1040b8802c8313 0x7041428384805b 0xe601c83c48083) (w 0x5c61b980fb03ed 0x7de17182c91669 0x2fa440b41fd86b2 0xd642e7423390ea)) (q (w 0xdcc07d8ba684ab 0x21b442e886f04b7 0x17f406a83c484bb 0x13644cc825f88ce) (w 0x7cc11382f084c3 0x31ea0b8c1710202 0xb4c13042278bfa 0x99e14d8a8284c3))))) (q (q (q (q (w 0x982134cbd510b1 0x97c234426f8f9a 0x9de38083a884bf 0x3de18480f7105d) (w 0x9e600282c710d5 0x9ee1cf82ff000d 0x9de57e818f04ed 0x127c5c6852300dd)) (q (w 0x9be137833680df 0x792133c1d904cd 0x7aa0f0c2a303c2 0x1448a41eb8186) (w 0x9fe002890e84fb 0x3ec380895b1465 0x20c43fc88211542 0xa0e6a288748503))) (q (q (w 0xa16316812f10d5 0x26a146c4f91101 0xa6c0d3409b893e 0x246c40888511116) (w 0x19440b18140852f 0x245405488868283 0x2aec3d741639226 0xc1401d429986ba)) (q (w 0x76453d403b8226 0x40454f42a78536 0x55e1b98156855b 0xa3207ec2a301f9) (w 0x14659428d86da 0x12945458b73055f 0xc240068cf08587 0x24fa16ac02d0226)))) (q (q (q (w 0x17fc42942db9936 0x204c2ff881885e7 0x9945f483628607 0xc1e16384a5073e) (w 0x3fc2ff80091261 0xb455087011306 0x214c1ac88128617 0xc2e252830b0bfe)) (q (w 0x1c044c180ff15dd 0x21641ac88191542 0xb416a84a50616 0xb6c18382c7016a) (w 0x2a5216dcb73154e 0x72c090430789b2 0x17cc2c385950a7a 0x1b142e485590bde))) (q (q (w 0x48638386990e0a 0xf5452282730a6d 0x335c1bb812084e7 0x1c044c1827310e6) (w 0xe7c3fe836512ee 0x21dc3ce8317005a 0x178c671881f07aa 0x30542b9850f060e)) (q (w 0xd450a82c305b6 0x18aa01ac2c305b6 0xd2090cd3f168e 0xb0e500803583ce) (w 0xd416dc603199d 0xc4e30180348617 0x156434c81850a79 0x24ec38381cb0b92))))))) (q (q (q (q (q (q (w 0x2064139897703ca 0xc5c016839f06ca 0xc1c15483d505b2 0xb0c01a83131076) (w 0x2a9c674830b0ae6 0x35020c2ca15006a 0x2214139c2a903ca 0xc5c1a4834b02ca)) (q (w 0x181c4984165860a 0x5b2090c1210587 0xaa404381dd03ca 0x33ac043c5e3060a) (w 0x59405a812106be 0xb401a8305062e 0x12940c28651151e 0x12940c286510c2e))) (q (q (w 0x4860c2865114ca 0x48401a8aa71a89 0xd60c2865114ca 0x224a090c39f1569) (w 0x18b41b98c7f0bfe 0x3de07b802c82cb 0x4820b6c005122d 0x18b401a82af0942)) (q (w 0x48425080f6830b 0x318207bc0350c5a 0x2434487828504b6 0xc5c016839f000a) (w 0x61439a82af806a 0x15cc4f340f781ee 0x3de07b8185060b 0x342be833d055d)))) (q (q (q (w 0x279c016811301ee 0x20ba07bc0f70afa 0x144864185800a 0xabe1a380b5051a) (w 0xb418480f7062e 0x542183c03504fe 0xc2e316839f025e 0xc1e01a8185060e)) (q (w 0x20744d382a31071 0x20cc1ad819b17a6 0xe7c184822f056a 0xc1c07b8035005a) (w 0xc4e01a8cda856b 0x21d451c858906e9 0x154c2bc8b5f053a 0x13dc431879d10ce))) (q (q (w 0x14ca14ec29b03b2 0x156c2c98589141e 0xa74306864f10ea 0x1d0c06084f30846) (w 0x1d2435286c50d32 0x1c1438387091306 0xa6c1d787010e06 0xd2c0c387fd03b2)) (q (w 0xa3424484f7016a 0x21b4438886710c6 0x116c07b8317103e 0xc4c016819b056a) (w 0x30618384a1058a 0xa7642781eb101d 0x9cc42b81eb102d 0x9ce1a4834b110a))))) (q (q (q (q (w 0x9cc05a828d19bd 0x9ce016819b062e 0xad407b857919d6 0xc5606082c50626) (w 0xd2c40e81e10ff1 0x20e414680b50692 0x193c1398831106a 0xc4c06083150c1a)) (q (w 0x3dc18b802d058a 0x30615a83070942 0x17ea0f0c2971065 0xa0442788890286) (w 0x2d46a681e1051a 0xb41a3835b06ba 0xc1c07b8035062e 0x7ac3ff4143856a))) (q (q (w 0xd2c14e825b1082 0x7860cd83170692 0x78405a828d19b9 0x20820f0c02d062e) (w 0xc4c0f0883104b6 0xb4060814304ba 0xad407b8035062e 0x50e3108a948183)) (q (w 0x128406085730c1a 0xc2a060c0f7060e 0x2744250827f055e 0x3407b8035062e) (w 0x30601681130182 0x15e42b48d331251 0xc5c41983090c26 0xd1c05a80c1092e)))) (q (q (q (w 0x78601a802d01ee 0x1fe441c80fd106d 0xc245f940fd903a 0xfac5c684f101fa) (w 0x15a4310800108ce 0xc5c30986110af2 0xd6c06084970c32 0x44c1ae81b50f96)) (q (w 0xdb41cf8035005a 0x78407b8347016a 0x58e002816281fb 0x243c0a1c143013d) (w 0x3f400280350626 0xb0a0f0c0c101ee 0x18cc278847b07ca 0x1c044c180ff1a9e))) (q (q (w 0x2d41b682831676 0xb401d8317059a 0x1414288df03c2 0x3f41cf8035092e) (w 0x119a0f0c0f70182 0x267c19e862107d6 0xa140a181e117da 0x18b41cf80fd000a)) (q (w 0x3dc01a802d0226 0x300201ac0c1092e 0x21cc43a837317c6 0x274401a40f790ba) (w 0x2caa01ac0c1092e 0x244c628818904f2 0x2a9c13e82a90152 0x20bc016827b05b2)))))) (q (q (q (q (q (w 0x9fa060c005110e 0x3ec0608c2f02e2 0x2434417888706e6 0x5b4162827b000a) (w 0x41a060c02d0226 0x326c04ec165013a 0x47a07ec11f1816 0x3a402e4143988a)) (q (w 0xfe41f980a51736 0x50c07e857307aa 0x2a9c06084a107ce 0x2bd40168113058a) (w 0x18b406084a10242 0x30450081508183 0x50e0608c8281fb 0x29402e85270d75))) (q (q (w 0x29940a8c3f907e6 0x50c0b2c57307aa 0x1294016811307ce 0x12e454a416d81fa) (w 0x1c0c3bb81718c36 0x15a41ea85370b0e 0xe9c3018ce28313 0x5b40a18d110312)) (q (w 0x3f455380c1045e 0x9843fe4143805a 0xcbc59583350f3e 0x3f425280c10286) (w 0x1cac36e8d2c8287 0x7941d388190e06 0xf9c52281cb1a22 0x15cc1ea8a6502a2)))) (q (q (q (w 0x12941178607126a 0x24fc15480c110ee 0xb408980fd154e 0xc920b6c1431076) (w 0x50c43b816d04de 0x3f425280c1073e 0x320c25281648287 0x50c57a83e7023e)) (q (w 0x30408980fd154e 0x18b409040fd805a 0x30407e830b0942 0x17401589e28183) (w 0xf541fc83f3014a 0x142ff821280bb 0x8cc1b98276814b 0x302c04e89391122))) (q (q (w 0xb5416c8497058a 0x2a9c06080a50e6a 0x30424b8009005a 0x275a04ecc83188a) (w 0x544037821d021a 0x15a44e383e513d6 0x272037c4971316 0x125c09080c10e6a)) (q (w 0x28204ec62d0182 0x2efc4bd817d17d6 0x2861f289eb08f6 0x245c03782c5023d) (w 0xb40898197000a 0xe7c55a809d0182 0x1be06084970c5a 0x21dc0608735199d))))) (q (q (q (q (w 0x2822037c09d00de 0x2762fe846707a2 0x2132052c1e700dd 0xaa414d827d139e) (w 0x2434443837303e6 0x9fc18582c5000a 0x1bc0c280a5006a 0x256c3d940c1805a)) (q (w 0xaa44c0870101fb 0x243c44385ab06e6 0xc2430c800502c6 0x92424b802d030a) (w 0x306052806f0182 0x30416280050509 0x222a060c0a5073e 0x172086c9290152))) (q (q (w 0xeb202ec4a10ae6 0x454670888b1552 0x456316827b1236 0x224444784f701b1) (w 0x2aa448f40d99112 0x2a615480a91302 0x122407d81011a2d 0x36405489211272)) (q (w 0x2943e5811511b6 0xf6c01682c504f6 0x237c06084a100de 0x55a054c0c100de) (w 0x20cc41888210912 0x36426980a881b3 0x29401682c504f6 0xc48f40a98182)))) (q (q (q (w 0x26043808983143a 0x336c141802d0552 0x1746888ced0203 0xb4054811307ce) (w 0x29403780c111be 0x217208ac0c109a6 0x18b41b98c7f0c0e 0x3641f3805d0202)) (q (w 0x4542c880a5045e 0x128401681130152 0x1284004806f0182 0xb0c66b40098182) (w 0x2604380898301fe 0xb3405a82830552 0x92468882c519b6 0xb4052806f0012))) (q (q (w 0x2a606084a11386 0xb3405a87810005 0xb14117881f1a22 0x20cc41b88390336) (w 0x29401680710152 0x2a6004806f0492 0x4d206cc10d1255 0x17c2c388550396)) (q (w 0xaac25a82a714f6 0x77c0398093009e 0x1a6446e888f1262 0x256c4c18be30d8a) (w 0x1c0438287070e12 0x33541cf82a91302 0x22445d7893880e7 0x13c420140ff9266)))))))) (q (q (q (q (q (q (q (w 0x260c5f18633111e 0x260405a870112b6 0x236c07f82a900e6 0x3641ef827b006a) (w 0x44c3168bed07ca 0xf6c3e582490152 0x1bc06084a10012 0x2439a802d014a)) (q (w 0x1ffc0ee81e48203 0x1cc1b98c7f10ba 0x1ce0cd862d0552 0x3fe448837301fd) (w 0x2d469b808701ed 0x119c27180ff00e6 0x40439a833d07d6 0x924250803501b2))) (q (q (w 0xf941ef827b00de 0x30431680a917da 0x240168113014a 0x20d44588bca806b) (w 0xdcc39a8839106e 0xf7c1f280351042 0x2412480a917da 0x18b403780a50182)) (q (w 0xc2a004c02d0226 0x244f48a15058a 0x1be50a8008806b 0x1bc13f8c2f0559) (w 0x221c486837301f6 0xb40898009001a 0x22002c035000a 0x245e6800513d2)))) (q (q (q (w 0x260578148800b 0x1db2016c48912f1 0x56a01ac0110016 0xcb443b406f8b42) (w 0x1fd4019894480e7 0xccc5134033873e 0xcd403940878e16 0x33240a6806e80e7)) (q (w 0x1be32a86250c4e 0x28a052c24f061d 0x192c51140a38c92 0x2be162887e8153) (w 0x3462060c00d1079 0x192c54640d98612 0x3fe2bc8be081ef 0x228a080c49516fd))) (q (q (w 0x28e051886d058e 0x2a22086c4c50291 0x2b6420540a38146 0x4563208ccb0c4a) (w 0x1ff4477898d130d 0x140c08a834b030e 0x21bc320863d09e2 0xd9c3008877144a)) (q (w 0x28c652886d10be 0x248c054892c8147 0x21b4512886e8153 0x122c05a80a9058e) (w 0x28e30083670146 0x21dc0518369187d 0x92444840a98c02 0x16143e3411f858a))))) (q (q (q (q (w 0xd6c66581218c4a 0x1d1c4a888ef1082 0x327c27885030a36 0x66c3208a850c7a) (w 0x8d209aca251116 0x4d20a1c55b03b2 0x13a208fc11f058a 0x4d65128cc915ba)) (q (w 0x47a004c00902f1 0x21d208fc36706d2 0xc8464e414d8492 0x21c466a80b10a36) (w 0x27c11886990e86 0x338c5fe87070e12 0x5462f1819b1852 0x19e435b882d0011))) (q (q (w 0x13144c3874712a2 0x13c40a887fd018a 0x1904542863d0b82 0x66c1b4886706d6) (w 0x28c08f886f029a 0x261b380a9144a 0x2443682c51111 0x24b2004c0a306d2)) (q (w 0x222a054c923171e 0x30ba08fca250dfa 0x122c054811f1516 0x28c1b480090906) (w 0x18041b3845b0226 0x28e16388ac8013 0x1804449860106d2 0x2a63008877058a)))) (q (q (q (w 0x190430286cb1119 0x32fa08fc0fb1122 0xd1c037414d86ba 0x1ffc40b8369016a) (w 0x63c0628ba280df 0x534278806f02a3 0xd9c24386450c7a 0x175430282e680df)) (q (w 0x110431d862509aa 0x32920a6c35d0c86 0x534448815786d2 0x834177414d86ce) (w 0x20545ef87f902b7 0x1cc406286ed0ffe 0x18f427884771746 0x121c1b386430b5a))) (q (q (w 0x31427887a882c7 0x24ac64788170c7a 0x1bc0a687cb02c6 0x47c1b380050c02) (w 0x16145e7406f858a 0x47e1ae81590c4a 0x6ca090ccc90241 0x44c2ee8085094a)) (q (w 0x10b41fe80858bc6 0x1f1c21784db0c46 0x536320811f073e 0x1614311852112ad) (w 0x121c094804b029a 0x47c3ff80c5031e 0x25c4042414d8c82 0x188c2c287c7085a)))))) (q (q (q (q (q (w 0x30e2042c641023e 0x1f1c03080650276 0x12e426d814b0292 0x314441852b010a) (w 0xd6c420811f0ffe 0x532032c6410242 0x2d41b580650d46 0xe7c6108121068e)) (q (w 0x2bc0b3803d00de 0x47c3ff818f0c7a 0x3ec3208367150a 0x21041ad89c4807b) (w 0x1d1c446895111de 0xf44458d430c0a 0x18f4278811f0ffe 0xd9c07d8641150a))) (q (q (w 0x5443ff403d80de 0xb1c05a8369023e 0xd9c31e863b09e2 0xb14320803d090e) (w 0x1ff41a58d02807b 0x2b9c398867902f2 0x121c322863d09e2 0x135408a406581f6)) (q (w 0x3143fe834b1436 0x190431e84f10f52 0x217c032886f01f6 0x2a401e836706d2) (w 0x161420540658012 0x1be3208ccb0c4a 0xf422d8b6513f5 0x188a042c0090152)))) (q (q (q (w 0x1b0a057c5af09ca 0x81c12782350386 0x24c2ab81d901ea 0x141c31180911662) (w 0x74057840b09aa 0xb4442f875f06d6 0xa6c439834b059e 0x16b42ec85d51ae6)) (q (w 0x219c3cf887507c6 0x190431e8a8510c6 0x3d2049c81f06ce 0x161c1b589e1039a) (w 0x189c311885f0642 0x12e425d844b1436 0x254211851b0a3a 0x1c2436986a50e86))) (q (q (w 0xaa41d787030e0a 0x218c43384870126 0xd9c320863d09e2 0x33fc40f886f0336) (w 0xf4032885d010a 0x24e0a380090152 0x102c26a8b3713f5 0x116c43a85d5015e)) (q (w 0xeba04aca850c82 0x24c04a82a9174a 0x190431e84f1090e 0x207c437819b06ce) (w 0x2a401e808519fe 0x13bc4fd40938012 0x116c3118add09d2 0x12c4313409586ce))))) (q (q (q (q (w 0x16c42d783610816 0xe7c2ea82cd012a 0xd9c320863d150a 0xf4032885d010a) (w 0x19604980090152 0x25667182f717f9 0x33fc04987fd00ca 0x18f4278808510de)) (q (w 0x2a401e83670c82 0xda444940098012 0x21dc00480a316ae 0x7e4070403d8c02) (w 0xda4162818b1082 0xf40a38ca50636 0xda43ff40658012 0xb1c16280b5063a))) (q (q (w 0x452032c00900ca 0xc5c042c641167a 0x1941b3803d0012 0x190409a86268127) (w 0x116c032886d0126 0xf4004831706ce 0x2a6225851e8147 0x2e8c27886410c79)) (q (w 0x314166885d01f6 0x24c69b87fd10be 0xf4051848700ca 0x261b380090742) (w 0x1824004803b00ce 0xc6c18e815c8013 0x25b4307403d862e 0x240ab889480cb)))) (q (q (q (w 0x1453982c5000a 0x19c54b40098012 0x28e18480c08127 0xa1a060cb6515d1) (w 0xf7c5b28935175e 0x20ec32588930202 0x256c54f8cfc81c3 0x2441d83a90e02)) (q (w 0x304496819b1126 0x8dc1d240f58c02 0x4560048a548203 0xbc41018a5715d1) (w 0x125c1f2847f01de 0x45449d8a9f1246 0x3d41d4870112b6 0x224c060892d0336))) (q (q (w 0x3d616286010012 0x2bc208fc60910dd 0x3d607a81218c02 0x2c343fd8ccb02bd) (w 0x79c07a41358c8a 0x1d641e38abc8293 0x5c00c852f061a 0x1684579800f05ce)) (q (w 0x11043128bdf09aa 0x178c3218c43015e 0x27c53e414d86ba 0x2dec0cd82a31556) (w 0x2f3c52982e9001e 0x18944648b2f0b4a 0x56426a835d1992 0x1c2427887ac82a3))))))) (q (q (q (q (q (q (w 0x16141d4815d8c72 0x249c683819b0916 0x3324312800902a2 0x56426a84b906ba) (w 0x18e406381e282a3 0xc342c28939150a 0x20e459988570b76 0x23ba063c5311122)) (q (w 0x66c245858502ba 0x12e44198af30372 0x222c186892882bb 0x1d0c245851a82bf) (w 0x57c0cd8bfd0e12 0x5fc278850b0462 0x16ec2c28a850c72 0xaa4298800904ca))) (q (q (w 0x18e42458afa82c7 0x1a643a185ef0b82 0x66c5fe87070e12 0xaa42ad81631a02) (w 0x5445c080c702ba 0x332425c84d50b0e 0x5341ae81590c4a 0x524320800901ea)) (q (w 0xfb2063c2c501ea 0x332427484b10ad2 0x13c41f6414d8c4e 0x425c851b0ad2) (w 0x1d0c0a6834719fe 0x3fc30783a90e12 0x6d407a861908b6 0x1f2c245839f0226)))) (q (q (q (w 0x31c32080091022 0x2e62063c0f50292 0x3d44fd81498ae6 0xea063c45b018e) (w 0x31c01dc27b058a 0x3d607d8224818f 0x1824436414d8012 0x3d6618800901ea)) (q (w 0xd6c3128cc91a01 0x263c1d4415190a2 0x58e1548ba082bb 0x18040798893127e) (w 0x249a0b2c009031e 0x546419815102be 0x140c0a884c502b9 0x19041f6809f09e2))) (q (q (w 0x63c004845b02ca 0x2f3407f80f7018e 0x46c4ad8d1682a3 0x8341d281010e02) (w 0x20cc4958ce10ab2 0x2f340a8848b1116 0x3dc063818f0012 0x13c40ae410181fe)) (q (w 0x131408dc64107da 0x40449481170916 0x31c0c7800908b6 0x29ba080c0ff01ee) (w 0x48609081518c82 0x53448d41018202 0xea20a6cc311116 0x224c4918a4d14b6))))) (q (q (q (q (w 0x131408d815d831e 0x30c4300845b029a 0x31407b80ff0202 0x46e00480c7031e) (w 0x40408d80f51779 0x1c407ac0f7018e 0x57432084168203 0x3140048601029a)) (q (w 0x3dc08080f5018e 0x484080c2c501eb 0x17044b185408237 0x47431c870108e6) (w 0x338c2ac84f1074a 0x21cc43a881f012a 0x33fc08f864110da 0x24618860115e2))) (q (q (w 0x3dc07f81010236 0xaf208ec0c7031e 0x111c05585370b6e 0x17c1e489fb0096) (w 0x52c22f81290a3e 0x14ac39486a50e86 0x1c0c3828709072a 0x13c41d285690c7a)) (q (w 0x21b404a8ce3023a 0x47c26286090f3e 0x404578864119fe 0x46c61880ff0c02) (w 0x44c07b81b501ea 0x51c004845b073e 0xec06380c5031e 0x2b432787be8097)))) (q (q (q (w 0x250a02fc04b000a 0x12c002860103ce 0x186c54e860e812b 0xe7c30c84c30cc2) (w 0x2ae002804b125e 0x160a063c35d1865 0xf3c2c6824d0b8e 0x1a14388871b00d2)) (q (w 0x7c028896b0cfe 0x5a4012845f095e 0x4340a589870252 0x23a448480c5098a) (w 0x14ac38080050096 0x1c1435287030e52 0xea438487430892 0x7e245819b0012))) (q (q (w 0x7c40d80c714e5 0x1ddc11180ab1286 0x250400483a90e06 0x254497819b00be) (w 0x2a1a00fc0050096 0x2a7c49e89250d56 0x1c044ad8895022a 0x20f40cd80090752)) (q (w 0x250c04a892f003e 0xb14002804b0c02 0x28c025800514e6 0x7e00281130096) (w 0x3f2012c1ed0231 0x2e84380893b092e 0x384496819b075a 0x20ec15488930012)))))) (q (q (q (q (q (w 0x2604496404b927e 0x2a7c4ad87010182 0x20ec154804b1246 0x21c05a831d004a) (w 0xc5c0048893058e 0x180407f893f003e 0x256c5634025858a 0x281404887010a12)) (q (w 0x8841208295056e 0x7bc0368055048a 0x15f424b89eb1716 0xbec07780fb1246) (w 0x66c24582cd1126 0x2408980f7125a 0x21dc06587cd062e 0x634039881905a6))) (q (q (w 0x12a028c01f13fa 0x66c17d404b859a 0x224c07b80fb125a 0x248c24382cd10ee) (w 0x21dc06580510096 0x3fc012818d0c02 0xbea012c01f0012 0xb1c042404b81f6)) (q (w 0x15667f802480a3 0x1ba02fc1510049 0x17c2858639058e 0x135468180510726) (w 0x7c18b86410c4e 0x168442b4051804a 0x1d3a02fcb330a5e 0xba4007855b13ea)))) (q (q (q (w 0x17bc1f682c90596 0x18e42e0806f0b0a 0x1a643a1851b09e2 0xaa41d687070e12) (w 0x66c245805f0bc6 0x2d418d81b91a02 0x154004845b00a2 0x18942c384b91996)) (q (w 0x189c26a8d03028e 0x9400f83170c82 0x2d7c5cc40518c12 0x18e41c888070a7e) (w 0x20fc2588add139e 0x1ff40a0833109d2 0x189c665845b058e 0x7c18b86410c4a))) (q (q (w 0x18e202fc051004a 0x156c25883ad08ca 0x204c40587cb0552 0x169c09a87f9102e) (w 0xc6c18e89cf138a 0x2405a84571a6e 0x161c3138ccb00aa 0x7c18b86410c4a)) (q (w 0x17a012c051004a 0x9601d80250c12 0x189201dc0050f7d 0x193c6028159198e) (w 0x249424b80a080a3 0x22540b18a9f127a 0x1d1202ac39f0226 0x15202fc0e501a6))))) (q (q (q (q (w 0xeb4380895b02e6 0xc5c0288c8f0552 0xf447b819b0012 0xc7440d80c7107a) (w 0xb1c457831f1286 0xb140028025003e 0x24c002802514e6 0x261cf8005004a)) (q (w 0x223200fcacd0751 0x339441940258c0e 0x31ca028c82f007b 0x339462840558012) (w 0x1a6325860f0aea 0x240348ce5122d 0x1a44f4890e80d3 0x14600480510012))) (q (q (w 0x1a64178a9f11fd 0x290c16582c90eb5 0x2e52036c575067a 0x1b43cc88310922) (w 0x17fc2cf406d81ce 0x20d2037c61b0972 0x1bc2cd857117be 0x1a40738a9f00da)) (q (w 0x1c04381895b0eee 0x55c0cd83330752 0x27a441d40698012 0x1a60048069122e) (w 0x17fc54f806d10a5 0x2cac1d4870112b6 0x1a44268859058e 0x1a60cd800902ae)))) (q (q (q (w 0x1b647789470e05 0x2a5425c860310ea 0x1be248860d0c92 0x25aa039c60310d9) (w 0x49c35482a10042 0x19e43a18bfd0246 0x66c3bf877d12a2 0x19245eb40218912)) (q (w 0x13c428989da810b 0xdbc010408788ee 0x21a010c0fb06e2 0x1c1c30d86650d32) (w 0x23bc2cb82a30e02 0x180c010808510ea 0x1bc03980fb0912 0x207a010c3670aea))) (q (q (w 0x19242bd406f8c06 0x1bc0108c8280e7 0x165c0b8402180aa 0x21b4248807310ea) (w 0x256c3018a9f103e 0xea438187770e02 0x8402a8c830336 0x15d45218b8a8043)) (q (w 0xda405a8ccf00ab 0xb5a039c009122e 0x11ac06a89e3038e 0x15d4248805507aa) (w 0x15455c892280ab 0x2448b89fd0336 0x20ec43b8073199e 0x14403489fd0042))))))))) (q (q (q (q (q (q (q (q (w 0x2164301883e8043 0x8602880690042 0x2444389e91041 0xa6441740218042) (w 0x29a2028c15909c6 0x181c48840558c82 0x144417886b00aa 0x15600480210c82)) (q (w 0x2aac1518bd710e9 0x21bc0cd80cd10da 0x1904028881f01ee 0x3dc49340698012) (w 0x19045eb40738c0e 0x2aac1518d44810f 0x1cc0cd808719be 0x1a46758641019a))) (q (q (w 0x138c34e80b5152a 0x84320805100aa 0x265443540558012 0x281a034c3170656) (w 0x2444385750942 0x154410885d004a 0x84320805100d2 0x66c55c40258012)) (q (w 0x1e942488851109e 0x21343208575140e 0x181c42940558012 0x283405a836900aa) (w 0x210440e883f0d3a 0x19040288025109a 0x21aa010c0090042 0x8400482c50c06)))) (q (q (q (w 0x964f48009122e 0x9441d86031615 0x27a442640218042 0x2454a882e804b) (w 0x20bc40f84e319d6 0x84320805119fe 0x279c48a40218012 0x1462be800917be)) (q (w 0x27a40048795121d 0x244f4880c80ab 0x1b4004802480d3 0x245a012c3350992) (w 0x94004807393d2 0x84028805500d2 0x1a84278867a804b 0x12e0258123160a))) (q (q (w 0x1462d4889f1375 0x12a012ccff0049 0x1284366404b81f6 0x1a6264806c80ab) (w 0x2e044174087922a 0x21c47940938012 0xcc40498649135e 0x18b4004884d101a)) (q (w 0xcc403440878042 0x21e3d3808680d3 0x20ec41980691071 0x192401287f9103a) (w 0x8404386410c96 0x7e1b4801e8043 0x24440cd89af14d1 0x256c38085ff0752))))) (q (q (q (q (w 0xda45e6890d153e 0x311405a8c610012 0x24316886b058e 0x2441789170c06) (w 0x21e1328254804b 0x1ba049c9e90049 0x1be049883b058e 0xbac2ca858b0081)) (q (w 0x10609d84c90c36 0x24c41d87351815 0x1c0459d803c812b 0x20841b48a9f12b6) (w 0x1bc05a831f004a 0x24c04a88311076 0x960498cd3058a 0xd7c0cf89550c49))) (q (q (w 0x1be67f8024807b 0x2bca00fc0fb003d 0x189431385a709a2 0x20ba049c6411996) (w 0x8401280091166 0xd6c40f8ceb00de 0x94037882f0126 0x242010c0090042)) (q (w 0x18e44a7817b0526 0x11f44c582c71446 0x2952037c48d0a02 0x194c422409186d2) (w 0xa7c0a14093800a 0x104420e85ba812b 0x28e30388608143 0x28a055c55313cd)))) (q (q (q (w 0xc1445f40a385c2 0x243fb40a38146 0x2932060c0051232 0x13fc60b40c7818a) (w 0x65419883ae819b 0x3342cc8c2081ab 0x3863008770819b 0x186a07ac95f0829)) (q (w 0x183a07bc5970672 0x87c45f40fd8dbe 0x1eac30085ff1172 0x255c53581d48203) (w 0x404462410d8956 0x18046444101821a 0x4345e988b8821b 0x267441241159186))) (q (q (w 0x3a415d41199706 0x3f208ec4910237 0x4bc46340fd822a 0x47e229828e822b) (w 0x31c350895b05dd 0x1444cb40c781f6 0x15408a40518ade 0x1562f1850f0cc2)) (q (w 0x169405188b708dd 0x15cc1ea8a3113c6 0x18b425081148147 0x109c29941218a1e) (w 0x119a091c59d04da 0x640078017078a 0xcbc3e64017883e 0x276200cc7ab0f3e)))))) (q (q (q (q (q (w 0x23aa093c3d707a2 0xc4418781370272 0x3de26480f68253 0x278a097c64b12c9) (w 0x3401041358ae6 0x4e641b87f1026f 0x1fc209dc64d0c79 0x39c06d89130012)) (q (w 0x50e30089128283 0x1fc40028cd91279 0x41a0a5c8c10012 0x19043d34107843e) (w 0x45e3298116829b 0x18040a8c76f1225 0x576302891282b3 0x2e720afc0e905c5))) (q (q (w 0x1d6407482e30072 0x58e16482cb0f8a 0x5720b2cbc51279 0x1ad4498415d82c6) (w 0x58c489811702ba 0x17fc5278930822f 0x57608b83511276 0xd4449d85ff0bd5)) (q (w 0x2f120b1c91f022e 0x180448981678942 0x5a608b83511276 0x45c1a881591275) (w 0x13dc0c88bee82b3 0x20540ac89290992 0x22a41be8163069e 0x24f4162888f067e)))) (q (q (q (w 0xd4449d87f102d2 0x5444944169822e 0x1fc40b48489090e 0x282c50e415182c6) (w 0xdf40ac892901ee 0xcfc45482c5111e 0xd4449d834f102a 0x24e408b834d10aa)) (q (w 0x12ac0b2816302ba 0x24ec0a5811782a2 0x5340a1c9130286 0x45c4608005127a) (w 0x24f467281428297 0x54608b88c1000a 0x205425c814117fd 0x21449c806900da))) (q (q (w 0x24a40cd8aab123e 0xc7c0a1829b02a2 0x4e4454814b1276 0x1fc417f8005127a) (w 0xb1444781171182 0x23040a081bc80d3 0x2052036c143022e 0x17fc498806d0082)) (q (w 0x247c04284911272 0x1ddc603830f0622 0x1c04381895b0da2 0xda447e88dd1676) (w 0x52c49d831f0286 0x1449e81391152 0x45c46087f105fe 0x10603482c5111e))))) (q (q (q (q (w 0x24e2034c64b00dd 0x256c380841517ae 0x192c034891f153e 0x4e417f80411252) (w 0xb1444783690fe2 0xc7c0a18005127a 0x52c49d81171182 0x41c0a140419152)) (q (w 0x52c49d80410f8a 0x128c30a4041858e 0x1b60208cf280d3 0x2592037c6031275) (w 0x22ac03741078ca6 0x24ea037c04110e6 0x1449e806d12ae 0x1b6250806f1182))) (q (q (w 0xef41dd82b90705 0x1040368d3c80df 0x1b624c8ac88083 0x45e50389b70561) (w 0x68a09cc641048d 0x16c085806d13ba 0x33620e80cc80db 0x11fa0a0c00b0315)) (q (w 0x50e0248045091e 0x1e8c16286030f3d 0x15cc3e1414b8f9a 0xb143cf860702a3) (w 0x1d143d1814b1732 0x566009800b0022 0x1e8c0ac862d05e9 0x2c304875c82b3)))) (q (q (q (w 0x5043cf80130022 0x50445581588283 0x191c52341418296 0x50407d808e8297) (w 0x10c2bc83fa811f 0x115425281598092 0x12ac004803482bb 0x2bc3e641638eba)) (q (w 0x1f0c06385ff0eae 0x125c18083d30f76 0x56401a875d07ee 0x15e45cf8bd708a6) (w 0x10c009800b0022 0x2af4020820d0c92 0x2f7c3cc81410092 0x2c008815d0ee6))) (q (q (w 0x15e408f40af8026 0x1463e853f0826 0x4c00580af0fa2 0x1f1208fc0110bc6) (w 0x2c63e811f1392 0x1400885e30026 0x1f12057c0af0fa2 0x11c2a985590a9e)) (q (w 0x1ae4047411f8092 0x1dcc3dd80350ea2 0x120c24b84ab0a86 0xf4c1fb83f908a2) (w 0x10c009800b0022 0x1f443e485c9023e 0x11c2a78041041a 0x2bc20985df0092))))))) (q (q (q (q (q (q (w 0x1f32047c1410116 0x330456283410bfe 0x1bb404580890102 0x5041068ae30ea6) (w 0x26c42558428823f 0xbe4180879f0f22 0x11404787c3023e 0x1f240a080430016)) (q (w 0x11c2a780410fa2 0x2bc20985df0092 0xd043e640478116 0x47c0a8408f958a) (w 0x47e3e881410602 0x1d340a8c4f71751 0x1f0c2408ae30f76 0x1dcc28685730956))) (q (q (w 0x83408f87910362 0x2c02280110b92 0x22402480430026 0x1f1208fc1410fa2) (w 0x1044023811f0ad2 0x26d2023c0af0f92 0x224040860502ce 0x14da023c0470116)) (q (w 0x11c3e1857307a6 0x47e2558bc4808f 0x22c31f82c70731 0x142c002874505ca) (w 0x4400587670112 0x3d20acc1410026 0x4e431f801906ce 0x1d9c002874505fa)))) (q (q (q (w 0x2c00880890a16 0x119a00cc1410026 0xf4425083f50856 0x1240218009136a) (w 0x3d604580890102 0x83420881590031 0x660a085690082 0x6209cc6050eb9)) (q (w 0x1de42b485dd08fe 0x2040248043008a 0x1e4425584130116 0x2c3b387c901ea) (w 0x1e445ee80130022 0x1d9c002874501ea 0x4c0058011008e 0x2f743c84019815e))) (q (q (w 0x1d7400280090e8a 0x11e00980110016 0x3d60238bfb0f55 0x1d9c0028ce50e89) (w 0x2c00880f50ede 0x3d600c87990026 0x2c2be84970ef1 0x2bc04080490086)) (q (w 0x56600c879901ea 0x1f443008b63011d 0x1d7401a800d16c2 0x15f43bc84a10956) (w 0x12402181590f76 0x50404580890102 0x1dcc00c8799015e 0x4c005801101ea))))) (q (q (q (q (w 0x1de42508162806b 0x10c009800b0022 0x82047c0810092 0x1d140a082e504f6) (w 0x4c0058011000a 0x128c5018130815f 0x2240408043008a 0x2bc4e9879081eb)) (q (w 0x643cc80350ece 0x66009800b0022 0xd63ae86050f85 0xfd41fb84a10ae6) (w 0x10c009800b0022 0x6421684310092 0x4c64c880408033 0x1020acc53f07cd))) (q (q (w 0x1534020415d8a92 0x5962a5804082c7 0x1020b4c5630081 0x15b4020416d8ad2) (w 0x5ce1f2804082e3 0x1020bcc9a90081 0x175c020417b94ae 0x5fe2ed804082fb)) (q (w 0x1020c2cb450081 0x2dd402041878e76 0x6365ec80408313 0x1020cbcb7d0081) (w 0x1c4020419f938e 0x6ce36a804080e3 0x226a0dcc53f0d05 0x303402041bd8a7e)))) (q (q (q (w 0x73621280408387 0x1020eac4350081 0x71402041dd8436 0x7865478040838b) (w 0x201a04bc0970081 0x159402041e38a7e 0x7ae63a804083cf 0x1020f7c4430081)) (q (w 0x14fc06640419392 0x145fb8744819b 0x2c00980110ece 0x1d6a103cbc503e7) (w 0x1d4c3768aa30e1a 0x1db4180865f081a 0x2c02280430362 0x50410680130022))) (q (q (w 0x86e5b781f28427 0x84c0b6819f03e1 0x81c3a2821b0e9e 0x4439c80190092) (w 0x10c0d8800b0026 0x6c60f9865f008a 0x440d88aa70035 0x2fec0d8c0130016)) (q (w 0x1db4097874483e3 0x1d9c0578005008e 0x440d8822303e2 0x11e25280130016) (w 0x4c00580110069 0xcfc05a40358d6a 0x11642b980f0825f 0x1db432484ab011e)))))) (q (q (q (q (q (w 0x4400280090e8a 0x12402180130016 0x2244da80470032 0x38200cc0810116) (w 0x643b3808f8ca6 0x26d4009800b0022 0xd4040808b0112 0x192400287448033)) (q (w 0x2c008801b18fa 0x19d407a40358026 0x443a28019008e 0x1dc2078c0130016) (w 0x1d3c3a286410bfe 0x12400c80f100ba 0x3c600580130022 0x1e9a07ac3691741))) (q (q (w 0x1d3a078c01901e2 0x12402e81b18c0e 0x2c00980110032 0x1a42b981b083e3) (w 0x4c008801903e2 0x2edc00d40698016 0x15e407d84890e9e 0x26c430a876d00ba)) (q (w 0x10c02280690ebe 0x1d6c02387730092 0x3c400c84a10286 0x4439c8141041a) (w 0x2b8a022c00b0026 0x15cc3c4874f0d2e 0x19742e487790c5e 0x10c1068045006a)))) (q (q (q (w 0x50439c80810092 0x50c3ad84f70942 0x1d9c02387730032 0x4400580f1000a) (w 0x19743bc40358026 0x1d9c01a816d033e 0x6425080f1000a 0x10c009800b0022)) (q (w 0x6602380810092 0x1d9c4e680af0ed9 0x88c009800b0022 0x18044da40358032) (w 0x22c044808113d2 0x6401a89e50ee2 0x15f400980110016 0x43c23f400b8032))) (q (q (w 0x30c0b7846c8023 0x4e005841b0176 0xe2c2fb85730b75 0x103c20d83550c1e) (w 0x2c32086231456 0x1d7425080168033 0xb5c00c87670012 0x2c20784190836)) (q (w 0x11b416f8a2a8033 0x52c3b380090eba 0x4200cc00b0032 0x1743a740358922) (w 0x1d1401282230bfe 0x1d740898619000a 0x1ce2021c3c70012 0x44c0218309001a))))) (q (q (q (q (w 0xbfc0c58c3a8087 0x95c00d4045873e 0x69c14d82a90dfe 0x6401a843f0eb6) (w 0xb1c1628b7b0316 0x1d74089841b078e 0x8402187710012 0x2c02280050e8a)) (q (w 0x1f2c241804a8037 0x1a7467289570eb6 0xf1c1728387006a 0x44c20784190836) (w 0x11400287450c82 0x1dc400d875f0026 0x2c02180090eba 0x138c0758b9c8027))) (q (q (w 0x4c3b482cd0032 0xf1400287450036 0x1d7402187710226 0x6ca009c00b0012) (w 0x14ea00cc65d0c16 0xc9c094401b82d2 0x10e0058a48806b 0x12ca022c00b1475)) (q (w 0x2c20740478016 0x12e005841a8093 0xf12034c00b0831 0x2c33440818016) (w 0x22e00587e68113 0xd4a057c00b1095 0x2c0d540eb8016 0x43e005839681e3)))) (q (q (q (w 0x772094c00b043d 0x2c0d141418016 0x5be00582268287 0xe20cfc00b04bd) (w 0x2c09340398016 0x1be005806e824f 0x1c2005c00b00d9 0x43a036c49715be)) (q (w 0x188a084c3b10212 0x29401a41a38b4a 0x2960b6860e806b 0x32a448741a78ca6) (w 0x15cc4f241ab8942 0x194c308892d0356 0x29b43f641ab925a 0x1447b890f0012))) (q (q (w 0x4da0d8c1ab117a 0x1e9c0d841378446 0x6ac45e800511ee 0x6c60ac805c8357) (w 0x1cd40ac89d100b9 0x7762508113031a 0x12840f8c16d0c25 0x6ac0ee8bf483e7)) (q (w 0x81e2b98b6083bb 0x7760d581dd18ad 0x270c0ee84ab0fd9 0x165c14f897483bb) (w 0x2fd40d542138ab2 0xbf420a41ab83ba 0xb2401c846a83bb 0xb2c07184a305c6)))))))) (q (q (q (q (q (q (w 0x5c402d81408437 0x15e0d780568283 0x4210ec173177d 0x460b98189002a) (w 0x342210fc587030d 0x231c09082218146 0x209208ac1150356 0xdf404b412193a2)) (q (w 0x89608a8c10812f 0x4541128055117d 0x250a02ac1ab01fa 0x1b341cd41158bfe) (w 0x30da112c0050942 0x137c2688461147e 0x89e6558b370ade 0x15415882250181))) (q (q (w 0xe6c5c28842844b 0x30411285e30cc2 0x89602a80050562 0x3041128bd31281) (w 0x15602a80050562 0x302112c1730711 0x322c48a422f93ce 0x10e421e85408463)) (q (w 0x8de00488ec8467 0x22d40cd887b0fc9 0x152120c6a91422 0x1f92122c6530c82) (w 0x904404819112ca 0x143c122860711f2 0x91454942418d52 0x258c11989050a1e)))) (q (q (q (w 0x9061208904848f 0x90612082470e79 0x91e002876f1169 0x16d40d180cd002d) (w 0x135c328849f0136 0x33630388f88137 0x6ac12389090136 0x45a04dc9050482)) (q (w 0x68e2be84ab13e6 0x23b2120c9e51169 0x33204dc09b0c12 0x91424488f1013e) (w 0x27e04d89050356 0x26e4066c5730199 0x120c48287e5013e 0x1445a409f8136))) (q (q (w 0x2414535809e848f 0x92406681168493 0x26c2418905013e 0x197c12389088137) (w 0x163c194409f8c96 0x26e301809a822f 0x23c40d584c30a31 0x128c24d84a911da)) (q (w 0x10ec21c84370906 0x24244c183808493 0x22d45a4864d0e7a 0x27c0d580090986) (w 0x9564f388ec849b 0x6aa126c48b0499 0x194402a4257894a 0x1565cc89e50c1e))))) (q (q (q (q (w 0x63412dc5ff11f1 0x152124c09b0492 0x26c124890502da 0x336066860e80ab) (w 0x95404f824d0355 0x33404f8245120a 0x26c0b680550fca 0x27e1548b1680ab)) (q (w 0x58a066c2370fc9 0x12740d5424582e6 0x93632c81aa8493 0x6aa12ac64b0355) (w 0x6b40d5425d8ca2 0x97e24a81aa835b 0x6aa130c65f0355 0x196c0d5426d8952))) (q (q (w 0x9ce29081aa84df 0x6aa13bc4d90355 0x133c0d542798a4a 0x6960d281aa84fb) (w 0x142a0d5c50f09d5 0x143c0da427f8a1e 0xa062878458836b 0x13a2141c50f09cd)) (q (w 0x143c27642858a1e 0xa362878660850f 0x4da028c64f00a1 0xccc06c41378226) (w 0x146028822681b3 0x62113c2fd0619 0x5b400840198c9a 0xd619380348023)))) (q (q (q (w 0x281c3f284a1046d 0x140b68909139a 0x11aa11bc1a7116a 0x49e0b9817f024e) (w 0x184413682490199 0x93430840cd84ba 0x3360668257116a 0x219c0288205048d)) (q (w 0x14632782370136 0x23e42ab89bf1055 0x20aa028c23700a2 0x144480855913d2) (w 0x4fc4844051846e 0x23b424285531732 0x14647880cd00a2 0x10ec21c848508e9))) (q (q (w 0x242400282408137 0x22ac476413f9732 0x8cc3a886b90136 0x23c411b80cd00a2) (w 0x26c04f88b48137 0x1d8c58789011056 0x8dc028823312c6 0x1442be813e80a3)) (q (w 0x24243208a6f00a3 0x226445a409b800a 0x1842028c0510136 0x10dc08b409b84be) (w 0x144482843d0872 0x3361248610813f 0x155c04f8bd31201 0x20ac038873511f2)))))) (q (q (q (q (q (w 0x240208bc4a113a2 0x184c5e98553013e 0x27e25081f10942 0x1f040c689e90361) (w 0x1e40898117013e 0x10141ff807d00f6 0x96a03cc4a1080e 0x241403c87e50252)) (q (w 0x15602a886700a2 0x23b402886011209 0x2abc40b405180aa 0x1db202ac0bb018a) (w 0x2407280d30592 0xb243b3407981b6 0x34c072807900f7 0x1f6300885880f3))) (q (q (w 0x2a92046c08d1051 0x14438e409f80a2 0x45e02886888177 0x2bb209fc0510e31) (w 0x1444b4417380a2 0x6c6028895282ff 0x1b3201ac0510069 0x1c4c05d405184ae)) (q (w 0x180c64040bb879a 0x20320f8c39f0d6a 0xcac196884d007a 0x2f9c32088b917ce) (w 0x81645c80051232 0x1d72119c4f70fc5 0x90658982378596 0x1ad46284247869a)))) (q (q (q (w 0xd6c1648240849b 0x8cc5f74241922e 0x1bda119c48306fa 0x22e045838d008e) (w 0x98c09b82c104e9 0x22c14988b9129e 0x8cc48c863d0c72 0xb8c443802f0c22)) (q (w 0xb1c45081f9058a 0x6441ad86270972 0x8dc164803d101a 0x9f425885b10592) (w 0x169c107835b0c4e 0x245c12087e90b72 0x15cc628402f849a 0x189201ec60f122e))) (q (q (w 0xbc01e808b86b6 0xf625587e8805f 0xda417e8a910829 0x95c308420f863e) (w 0xd9c09e83108467 0x1c3c542813f022e 0x92c33183cd0b82 0x14cc058824f04a2)) (q (w 0x1d2434c826b0246 0x13c02686d10da6 0x99c38087030e0e 0xa8c2c9819b17fa) (w 0xc242ad81d90636 0x22843da88cd0466 0x2454017884d058e 0x246409b882f1222))))) (q (q (w 0x324c53687e9000a 0x95c30a404d9222 0xdf44ba81cc809f 0xa2c48c82c5110e) (w 0x29c02282bf150a 0x164c1dc83bb011a 0x22e4628891706a2 0xbc426829f009a)) (w 0x24545c0882f0ab6 0x11616388a11222 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336053757865033852),(1,1720444884228038718),(2,1040449),(3,864791187838910489),(4,5704785945),(5,968380035039043737),(6,11342643257),(7,128657491853445),(8,7969961813829244616806),(9,729663412841750553),(11,8634067138275356352716),(12,9482680415509814976614),(13,125907236061286),(15,215421214094099937569714470937),(16,1148453642865803289),(17,815242252061605928),(18,9408974420435855015961),(19,9297974253752610160668),(20,1031423831544315944),(22,106390158035981836828803097),(23,1153038064987512916),(25,1134990673343651864),(26,6368840042372337305821100747309060),(28,108312969625746),(29,139654888857665),(30,119311239381016),(31,196819561537543),(32,17181843558),(33,122607426191521),(34,77380107919428923791155284),(35,12819243169),(36,112710814679172),(37,129203489095812),(39,17181769824),(40,17181745248),(42,594269556206238944409361260565),(43,7969862727489610219665),(46,1031441425945133208),(47,9371761230047985442942),(49,118759336214580),(50,140754535039016),(51,99510164856857),(52,120407396073604),(53,1062977070777671843),(54,1860104852127752293),(55,9445602263834016719008),(56,1761382),(57,138549807513684),(58,125356540403766),(59,1135006621698654332),(60,864790644794761301),(61,864790644056424512),(62,138550008520748),(63,8855468579212129091696),(64,108312768168068),(65,534854781218009700555769921681),(66,17114734805),(67,815246651652546708),(68,106114751766686),(69,1153060608666935469),(71,9482495737685032861781),(72,93695551342179360338010153),(73,1157564203998896172),(74,89464680070537568997154854),(75,124830150736473895249313847),(76,82470217891907),(77,17181630560),(78,1053963273715253461),(79,163424709612943488351884935172),(80,1080994217999425708),(81,9335083944373252522048),(82,2097254),(84,106389641527147773028466705),(85,1745001),(86,2097393),(87,9445881489759290106016),(89,7969714099905545527432),(90,1523770),(91,117659959255191),(92,459406197741830160),(93,32039855012065095621033988),(96,139652205051969),(99,240186664894139115863856619545),(102,17181614176),(103,9371761230047717007486),(106,96717644530285398955761693),(108,96718677692073662367473689),(112,1134996176338190421),(117,9445602261084298027165),(120,9445881489759759892637),(121,138549740085288),(122,31132238197548901296578592),(123,14020088508101597437981),(124,3579060194255640403976),(126,12885819456),(127,2089201),(128,105565264224320),(129,138554572144725),(131,139102516682905),(132,77680605177708426292412569),(134,141294761058368),(135,106114751733918),(136,1711498158918041660),(138,139654889193573),(139,1751925545827958790),(140,864791188308697113),(141,118761551470725),(142,118211795656837),(143,17114341529),(144,118760141226024),(145,7221280614359363798183568682098724),(146,217903743633599932210637602824),(147,631419545776834900559358230630),(148,125908377051289),(151,106115557138490),(152,17181745254),(154,15369674916),(155,140199074471961),(156,954852191243370597),(157,140202632290494),(160,869295344739098726),(161,106114550341785),(162,465521675725584822268471689356),(164,17114833125),(165,1148557007965921461),(166,17114833109),(168,1891581669866741847),(170,1053962173263904832),(171,99510164906039),(172,14362927207),(173,11437445227251558064150),(174,130857454583910),(175,959370086870974597),(176,128107332534356),(177,127556637737062),(178,130857454321766),(179,17114505409),(180,15638241382),(182,1908838),(183,990910679572979874),(184,15637749862),(185,767542773920603397479995670532),(188,140752858054758),(189,125908511146086),(190,76775645014126857561636966),(191,7261375016351812522025246433345542),(193,703177749821822150881258446868),(194,51512696570900536258698218554595401753),(195,129757741351014),(196,8560181062994285052006),(197,12147785782),(198,15369699430),(201,869294795788623926),(203,17181253734),(207,990910679572824221),(209,139099563565109),(210,106113677910112),(211,16980123750),(213,1135028616360591457),(214,106113677893728),(216,163424709428498568361369796612),(217,9372026982013452468326),(218,864779649611399265),(219,1769577),(220,14564253799),(221,139103993372885),(222,77380661375799280354730087),(223,13208364209366676987945),(225,14496899174),(226,8560181062994285076582),(228,7084252354570109820987),(232,89464680079549716725309476),(233,1044961018973954181),(234,117109331009638),(235,732891937394506636878170759173),(238,96718234826099057001685033),(239,732891939054749633958316810245),(240,17181638758),(241,1080995318114664551),(242,2398315446753187569689),(243,1062975417483559014),(245,1253478),(247,122060220317798),(248,1031440875853086773),(249,1744998),(251,846776246755106900),(254,815246651317002324),(258,954868679756455989),(259,17114636481),(261,6936791004621004177448),(263,37783101291024319775170601),(264,1253481),(265,38388006967746290587639849),(266,141300197212272),(267,9445872482560639459504),(269,117110606307481),(270,7969961813828170850406),(271,125905088127078),(272,9335025395927418929205),(274,995415928669397094),(275,31133566390147654909009961),(279,139653547229249),(280,8855392024066247000113),(281,2097248),(284,128103306002456),(285,13245271212161739063344),(287,7859128216003466666008),(289,117108189233176),(290,127557778587750),(291,64080189698034449329102932),(292,14564368480),(297,9371761236095299428478),(298,17249067104),(299,1777760),(302,17249050720),(303,14564384864),(304,17248559200),(308,9297974255401676275756),(310,14563876960),(311,17248952416),(313,122610379333728),(315,121510330343520),(316,121510598811744),(317,100059920670745),(318,139103053766752),(319,1004422578033639521),(320,1080978823225409633),(321,9298154428528259072097),(322,8154442781860312612961),(323,9298154428527721807969),(326,9482770506746634436705),(341,129661463554701342867070988),(365,16913301557),(377,125355869315116),(385,138553767198748),(386,1876181),(414,1900759),(465,125358553669732),(481,99516003303448),(483,109412279795844),(486,1459212463857246212),(493,1139529467276206237),(595,141304223744064),(602,111225344855152483302383633),(661,3416349),(675,105565196558400),(696,1080989263283986477),(737,500914421643819640010762882085025894088710),(744,742796666782169733297973993489),(751,1144046262788374702),(762,106390084321065884673318929),(817,25390246427773483714920452),(826,140202028310681),(827,4685968442364189663302),(835,144818663312169507141646626205061297288722112259039369118408032260),(844,3481969),(858,2097381),(866,3449129),(867,139653614125141),(868,3186987),(870,17181745368),(873,3416365),(883,3449143),(886,3547447),(888,3416379),(907,118210385584192),(911,96716463925155532466659369),(919,140750373953600),(922,1876183),(924,756693807639068712),(929,3514721),(930,1144003375592931454),(932,3416421),(935,1026909785281298532),(939,729668911339962396),(941,963859390498111574),(947,864780198695960640),(950,729666712316706840),(952,1134996176338190460),(955,3416445),(979,2097365),(991,139654889193557),(1009,119311239397460),(1060,125354795245596),(1074,125355600551976),(1102,8412530538214551486492),(1109,16980287681),(1112,1616862092798517310),(1115,9335106465120168443968),(1125,756688304644497463),(1139,77379702018953322516807708),(1145,1157541660923494484),(1147,141295700901984),(1149,141295700672576),(1153,139103590424745),(1189,1153060608667033781),(1190,1144013820953395326),(1195,17114833112),(1197,3383607),(1198,2629943),(1200,314470926117851349313292787760),(1201,3383655),(1202,17181614233),(1203,3121473),(1207,3449175),(1210,38387564223371075928965168),(1217,3383679),(1218,116561118920768),(1220,38387564223370525569056809),(1231,17181630677),(1233,3137889),(1238,17181769881),(1239,1157541660923265108),(1241,1157524068602740788),(1249,1876184),(1250,1153060608197230765),(1253,1876121),(1254,1900697),(1256,1769641),(1257,1384601),(1266,16980443329),(1267,1900757),(1268,1745065),(1270,15302557749),(1271,125357211164736),(1272,7969817686545936883848),(1275,16980312257),(1277,15302557876),(1279,138552692867125),(1280,16913170485),(1292,17181253785),(1301,140204712886460),(1302,16980123817),(1303,1148557009039663285),(1305,11437553315291949621270),(1307,111225344864159682825420845),(1315,1153060607593291957),(1320,255046175757382102974789394468),(1326,127558718095493),(1331,17181630617),(1334,2097305),(1335,2097367),(1338,7969961830872681488534),(1352,11843273600171770306601),(1354,15369732309),(1359,11437373172956122243097),(1366,108864805871769),(1367,869294244891959444),(1369,1785012995462407642489164067422216),(1381,9372085528807870210174),(1382,1445689569004937238),(1389,1153061708246114526),(1390,1153061707172241598),(1391,124829560836994051271876709),(1393,13208440776058035019814),(1395,12617996332616766644249),(1397,1720444884228038750),(1401,1053962173263708200),(1404,140754400804949),(1408,1974465),(1417,846776247359053957),(1418,846776247359086725),(1421,1139514621720789020),(1430,864785694038827049),(1434,815240603533221972),(1438,1153060607526142109),(1439,732891937394538163725098360867),(1446,693275741697817797491660365832),(1448,1720444884026351671),(1454,38387564200828335626313769),(1456,17114661057),(1457,38386973832960382882734105),(1461,125906229436460),(1462,1031427680908771372),(1467,38386973832960382815510553),(1468,1720444884026662999),(1469,12147785786),(1472,2097321),(1478,122060220833990),(1483,1031427680908943508),(1484,17114833128),(1486,14295793812),(1489,232759326963668701521337565204),(1497,869294244891959449),(1498,14093884491596093464663),(1506,17114529985),(1507,96718234970215894344867865),(1509,13208440776058035019846),(1510,1761449),(1512,1044928033423794309),(1513,1974485),(1514,9297974259800998035580),(1517,15369699497),(1527,38386973864503724363726880),(1537,1072082673599156540547327492104),(1541,125355600879656),(1544,138551350829120),(1545,138553767493696),(1551,1153060608600219836),(1553,96768365985945),(1554,131953542955062),(1557,116561118470208),(1558,116559507857448),(1567,138550612820022),(1570,99514191454269),(1571,138551350698048),(1573,139650124464182),(1574,54708579247453688683634713),(1575,1148545461214216256),(1576,15302557821),(1578,139650057355365),(1580,117661972275286),(1582,138548934778908),(1586,1157541659983642688),(1592,138548666343448),(1595,138553767673942),(1596,864790645130166336),(1600,1157541660788949056),(1601,15302295677),(1603,1157542759495286848),(1604,141295566585920),(1606,1157519670690938924),(1607,1157557054086283376),(1608,138553766740053),(1610,116558433919000),(1616,846776247090577541),(1618,1482810),(1623,138552827101269),(1625,138553767657556),(1633,1157550457016418404),(1634,1157525168248848438),(1636,140754468577468),(1637,140204712763580),(1639,138553766936629),(1640,138553767395452),(1644,17114833049),(1656,138553767297064),(1658,125357211492416),(1659,139650057355389),(1660,138552693194853),(1662,138549807513686),(1677,96717644530287048760156189),(1705,1153060608197222573),(1707,9445872504553489268901),(1715,11437481259347179135023),(1718,70126110225840184721973384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478316 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7641808a5102d9 0x183c017884d053e 0xb143088887007a 0x2e0441789151222) (w 0x1ad4056804506ce 0x2444ae871e805f 0x2282022c2fd06d2 0xbba026c31f058e)) (q (w 0x7bc486408d85fa 0x1efa048c0ef01f6 0x1fdc00488c70ca6 0x196111806513a6) (w 0x19603289e91231 0x67a053c16902c9 0x206a056c2490592 0x66c0ca87f704a6))) (q (q (w 0xb2c589894c8163 0xda456681dc827b 0x1d14082889505fa 0x4b409980ef00a6) (w 0x3114032883d019e 0x1844137894111ee 0x4f41a188af04da 0x14e05881810592)) (q (w 0x63c40d82770159 0x2c402987f70182 0x246436389e480a7 0x2aba056c9430f4e) (w 0xb2c02f874503fe 0x1974020405f8592 0x2c60c987fe8083 0xb2c3ab81f902bd)))) (q (q (q (w 0x1b60368774820b 0x78a082c2c90209 0x16c11e412d8526 0x27c408741098212) (w 0x8640a1805b1846 0x42650c84ab0212 0x1a40248287002d 0x5646b640178096)) (q (w 0x15f44f489cb0956 0x4240a0805b0016 0xdf409783b68017 0x124c53a410986ce) (w 0x24c646410b8216 0x984027409390b2 0x43e1308610809f 0x24c35a412f84ae))) (q (q (w 0x1814426413d8c32 0x214c30c80930f4e 0x1f603e8093827a 0x21644f3857305e5) (w 0x1f603e884d0126 0x6cc0e28585030d 0x674054409382ba 0x4f61b78d668153)) (q (w 0x18e431d838f04fd 0x50601789fa827f 0x20920a1cb011229 0x128404e41818346) (w 0x63e2a98b60813b 0x320a0ceca2d0605 0x27dc43b86130ae6 0xd9c10b80b4833f))))) (q (q (q (q (w 0x17bc0018b51052a 0x8ec0df41b38b92 0x186c4b381dc837f 0x18e2ff8062838b) (w 0x21e4031895710ed 0x18e0cf8861000a 0x2184004886b0942 0x18c25089fb040e)) (q (w 0x1f642558062833f 0x1814435419f833e 0x26ca0e6c0630942 0x21e4002860f0c02) (w 0x18c250886b033e 0x18e0e688710ae6 0x2be2049c1690125 0x9c40a9419f8c02))) (q (q (w 0x67c01741cd85c6 0x1240348282833f 0x73607381cc83bb 0x5e0748463002d) (w 0x62c0f1cb770eb5 0x8c0fc87450eda 0xb24132801705c6 0x73406681ef8596)) (q (w 0x5dc0cf821b133e 0x1bc1dd8089016a 0x1be1a680af077a 0x7e45bd813b03dd) (w 0x6940d0801705c6 0x22415980470086 0xd34165821b0592 0x1a414380cc8087)))) (q (q (q (w 0xb2417181f90092 0x1842023c34d0596 0x1db2023c04708c6 0x8c0fc874503c6) (w 0x64c0fb80f1016a 0x11c0d680eb058e 0x86c165899f0086 0xd34164826508b6)) (q (w 0x7e40ee402380de 0x6b4165814f05c6 0x1842021c34d0592 0x8c02181ab04f2) (w 0x2c540ee402380de 0xd3416481ab0596 0xb8c0fb80168087 0x1d3a00bc2cb08b6))) (q (q (w 0x7ec5ea80478bfe 0x10c165801703f2 0xd34164802304c2 0x1db40098766802f) (w 0x31da011c21b0596 0x10e0cd82ff003e 0x8a024c1010fbd 0x7a40fc801705ba)) (q (w 0x1be03a889280d3 0x1d63fa80431125 0x7f2021c04300dd 0x5c608406f88b6) (w 0x22409a88be8113 0x92044c01700d2 0x4a4605402580ce 0x20ec01287d500cf)))))) (q (q (q (q (q (w 0x1f52012c08913d2 0x1a403740218042 0x223410781f280df 0x7ca057c5ff058a) (w 0x654162889301ea 0xaa405a80af1032 0x330c2ff8c8e815f 0x2be3248005015e)) (q (w 0xda4107821f0389 0xcc3fa87f30786 0x192425c80af0252 0x1a404482c7016a) (w 0x49a019c06f004a 0x2be0b6821d044a 0xb144468043041e 0xc7c2ff84a1026a))) (q (q (w 0x3d405740438226 0x206418e889300ea 0xaa408982c50942 0x10c25089c30336) (w 0x61c3bb81108087 0xda468d8a910e06 0x12e46128075863e 0x330a057c2c7016a)) (q (w 0x323c40b80af0bfe 0x1bc01983090086 0x192416380b5004a 0x96044800500d2) (w 0xce4f38609122d 0x15f401982c500c5 0x20c06880568067 0xf441fd8281035e)))) (q (q (q (w 0x12842be8aad00b6 0x24d44f48cf88087 0x20c059805680d3 0xf4c1fd8281035e) (w 0x15f42558aad00b6 0x2b9c4b7815080af 0x1cc037c4f70b92 0x250c03480570fea)) (q (w 0x1974130864d1912 0x5640198893073e 0x156c0df403388e2 0x24940bd893680af) (w 0x1ce00487ee80d3 0x244400481eb0fdd 0x20e10681f3041a 0x154c0418b61117d))) (q (q (w 0x226012807c8107 0x1fcc00481f31229 0x2bc10681ea815f 0x156c07f818f01fa) (w 0x492041c20d0106 0x2be07d80cb090e 0x2ce2a9818f189d 0x154c30984a11855)) (q (w 0x2ce2a98b610166 0x190403180ab1401 0x32e10680830262 0x954068c25702f1) (w 0x834098808281d7 0x12ac0048c7081e3 0x66c0488ab281eb 0x3d43f488f3009a))))) (q (q (q (q (w 0x154c24184ab13ce 0x3c432086370c26 0x8a411580cb01d6 0x20c0b2862d045a) (w 0x2cc10682030aa6 0x13dc2428676809b 0x1410887f68107 0x1342f18b0101fa)) (q (w 0x2ce4e589368123 0x1344a087f70ab6 0x1244c240cb8122 0x1fba075c0cb000a) (w 0x154c13089ad01a2 0x5f404187ea81a3 0xb9404983df0fd2 0x20e05385c1139a))) (q (q (w 0x34404189cd0fdd 0x80c111855b01d6 0x244106804d0aa6 0x27343f940838196) (w 0x2ac04885530106 0x24dc00288be8107 0x250400280fc8123 0x231c0f980c08157)) (q (w 0x28cc16388968197 0x18c23c87310dda 0x279c45c80af090e 0x140bd88bb01f6) (w 0x24404983df0196 0xb9411185e30ab6 0x8b411585530406 0x20c089820d009a)))) (q (q (q (w 0x24c11780fc8127 0x20c089804d0aa6 0x2be10681f28127 0x18240f840cb93da) (w 0x32e05780930196 0x9142e08b791219 0x154c4888919014e 0x3ae5a88ca481a3)) (q (w 0x184c24b89e5195d 0x2e2078c5530126 0x3e45d181250332 0x82407880fb09ee) (w 0x984041822d0456 0x24c30984830c1e 0x1343df820d0aa6 0x2e6049855313ca))) (q (q (w 0x3444868c030f19 0x2e4632855b092e 0x134116822b0406 0x984057839f0106) (w 0x24c30984830c1e 0x246205cc20d0aa6 0x17c49b40d1989a 0x2d8c10a881b0ab6)) (q (w 0x98406880c5194a 0x8542ad8068818b 0x156c24b8c8680d3 0x154165807e81a3) (w 0x17d40c240559266 0xbb407780990362 0x3ac5a6878d0dda 0x25c2e086a10e7a))))))) (q (q (q (q (q (q (w 0x9844f2822d014e 0xdf405f80c90906 0x154652820300d2 0x13405780c501a2) (w 0x154c30786130456 0x83402080b9073e 0x20c04980cb00c6 0x15624b891c8083)) (q (w 0x34402a80410fc5 0x183c30980b9018a 0xe7c05780cb00c6 0x154c02680830126) (w 0x13ec0bf40418456 0x15642e4844b09ee 0x1563018062809b 0x18643668a95004a))) (q (q (w 0x3dc03e80050fee 0xaa41d787030eee 0x12843ef8335032a 0x9612186010fd2) (w 0x1fca034c6010fd1 0x1fdc0348025010a 0x2972012c7df000a 0x27da034c1ff02d2)) (q (w 0xa7c51b407f84ae 0x2161ad807c8107 0x8e430884a11929 0x143ef40938c1e) (w 0x25e32086530fee 0x332414240938126 0x33c1714099948e 0x2e6017886a815f)))) (q (q (q (w 0x43a05fc8b115c5 0x272c49940c584da 0x32e4e2807c8193 0x3463f980090219) (w 0x10a075c9e90285 0x3445c0404382b2 0x1fca068c0eb0226 0x34606880eb93a6)) (q (w 0x230c055813701d5 0x6f404c40d181a2 0x3ae3238a4706a2 0x1f2077c1031229) (w 0xd6403e40f1869a 0x3e60f6807c81eb 0x1f2081c1f900f9 0x16dc03e410d83d2))) (q (q (w 0x49613282008223 0x16f2093c5a700f9 0x994596413584ca 0x53e6a9807c8277) (w 0x8c2043c08700f9 0x2c4c03e415184ca 0x5de123807c82cb 0x1f2082c10500f9)) (q (w 0x22c03e405380a6 0x28613280a08117 0x31a00bc01700f9 0x18e203ec301041a) (w 0x12c456e8131025a 0x332c31282850142 0x30445c412d9456 0x5ee086803882f3))))) (q (q (q (q (w 0x1fdc492801f1989 0x72200fc00500a6 0x87c0484053863e 0x1e1c2ff861b0006) (w 0x2a7c37286e70eee 0x12445d887d06fa 0x984162801f118e 0x7e18280908007)) (q (w 0x1f6a0bec2610bfe 0x4640244007800e 0xbf4032883c830b 0x9840c28005198a) (w 0x98412e8c10830f 0x61e1628186831f 0x64e0b482570c25 0x331410785ff0122))) (q (q (w 0x144a18065107a 0x9bc13080ab04ba 0x97c0084195858a 0x200c45c84cd0006) (w 0xb8c18b80f502fa 0x2d7412e88c50202 0x61c162887d104a 0x654463826f0156)) (q (w 0x63c048401184c2 0x9840ca801116d6 0x13345e680028023 0x14c401817d1172) (w 0x231400880f9010e 0x9740c381950202 0xe13782610156 0x5e406b80e900f5)))) (q (q (q (w 0x231408080030c02 0xea008c25d04c2 0x253201dc01104ba 0xec48c80d701d2) (w 0x32940018011000a 0x1cc45f40038466 0xc12a82328023 0xee04484688007)) (q (w 0x1db2029c4a102dd 0x232c00340138026 0x21401d4007873e 0x38c10d89650946) (w 0x224029403b8006 0x1ce3d382c90006 0x332c2688127001d 0x214320808b1456))) (q (q (w 0xb2c01d801300e6 0x46c3a2400f8592 0x3c00282c90596 0x47445d400f8942) (w 0x1d9c0c2887d16c6 0x2d446382cb058a 0xb2400780030092 0x2fbc27b875a8077)) (q (w 0x120c24884c906fa 0x5bc3a287710316 0x414074823f0322 0x7dc165821b05c6) (w 0xb2401d80f1002e 0xb1c22d8003016a 0xb2c0238268802f 0x5c5b58103021a)))))) (q (q (q (q (q (w 0xb8a01dc8ab002f 0xb2401180e90206 0x5e01d8017010a 0xb8a011c2c900a5) (w 0x22da01dc2cb02f6 0x3c320808b024e 0xec5ce4047802e 0x2243668c128077)) (q (w 0xec2318bc5008e 0x5c00780030046 0x23141828cf4802f 0x5c078800f010a) (w 0x5e0428c46801f 0xb8a011c57314b9 0x5e00788b9002e 0xb2400b810318f1))) (q (q (w 0xee165820a802f 0x11e2988c5111e5 0x14e002800f005e 0x1ce09b89d30fd1) (w 0x14e00b860500a5 0x20bc09b803d17b5 0x1400789191222 0x20d201ec053002e)) (q (w 0x1ee02989cb13a6 0x963fa80250fa5 0x1ec3ea800d0022 0x2401d808501ea) (w 0x14c00b8003007a 0x20342648074801b 0x940048887122e 0xb8a012c223000e)))) (q (q (q (w 0x3c001802501ea 0x2d4162800d002e 0x1904065400d858e 0x3c060800d010a) (w 0x44488400d802e 0x445b5800c8023 0x245a006c053001e 0x32008c887041e)) (q (w 0x3c1d140179396 0x960298017126a 0xb2416581650e9d 0xec04280248077) (w 0x36029800d002e 0xb2c3a7800f0271 0xb24171810316da 0x1e2006c00d01e2))) (q (q (w 0x3b41648b35011e 0x5e089800d001e 0x9645c8005008d 0x941cf8c511901) (w 0x2442012c00f0a62 0x40c00780250046 0x8a012c2cb002e 0x194c648403b8206)) (q (w 0x9401d8009117e 0x9200bc2cb002e 0x31c200bc0170c0a 0x3c06f87e9012e) (w 0x1fa2012c017001a 0xf6007803b98e2 0xf40bb82cb01c1 0x5c00786530592))))) (q (q (q (q (w 0xb240674025804a 0x14006800f0182 0x11e4e58934807b 0x190430080538c0a) (w 0x5c0128049007a 0x7ac008882e80eb 0x3bc172807513a6 0xf4320800f0c92)) (q (w 0xec00b80250092 0x94024803d0c82 0x466528017001e 0x314200bc0051895) (w 0x245a01dc9cb001e 0xee007803b00a6 0x194c32080170091 0xee08980110076))) (q (q (w 0x21f444380090fb5 0x4401d8025058a 0x29b43f74011801e 0xee0088a6c804b) (w 0x247441a807d1119 0x29bc0b68573113a 0x14e302802e807b 0xf203ac00f0022)) (q (w 0xc172860f0afa 0x3c008802f001a 0x2232001c0750592 0xb14170818b0046) (w 0xe00680750006 0x44307803b0471 0x3c00880530006 0x3606888388007)))) (q (q (q (w 0x245a007cb0101f9 0x18a008c7f50012 0x15e44e640238006 0x3fc5e980c08077) (w 0x3e2f1800f0076 0x206c09b89d30fa5 0x317201dc803000a 0x27a401ec80d0c32)) (q (w 0x1d4481881880eb 0x1d8a03ac19d0076 0x1d401d407995be 0x1d630380628077) (w 0xf60b489e70079 0x203a03dc1b90c25 0x272c409407d8e6a 0x13dc03e40858bfe))) (q (q (w 0xec3fc829f1312 0x180c03180030b2e 0x17fc409800f102e 0x24182880c8077) (w 0xec40d864d1006 0x17fc40980850fa6 0x206c00288028077 0xec12a826100fb)) (q (w 0x17fc35a88128077 0x17fc409803d0076 0x194c320807c8077 0x29401ec03b1032) (w 0x200c075807480fb 0x204c3e9880d0012 0x3c2b984ab0942 0x20644ab8b9900fa)))))))) (q (q (q (q (q (q (q (w 0x20644ab82570076 0x22ac40c407d8076 0x206c00288030076 0xf435a403b80fa) (w 0xee01d880d1092 0x2ca01ec2610135 0x14d4057407d8bfe 0x189404c80a10592)) (q (w 0xd4425389e50436 0x3c1cf807d1286 0x4aa03ec1470006 0xac0a9814502ea) (w 0x17c0e381250062 0xb1c0d480db1766 0x1f401d834f0596 0x17e0018065018a))) (q (q (w 0x2b203ec6530229 0x246203ec07d0bfe 0x250c2b9860113ce 0x1f449b86b50ca6) (w 0x12fc0c1825880fb 0x2ec3648117017a 0x7042c0870f0cc6 0x9ac2e883cd0512)) (q (w 0x48c29980950106 0x7642ad859303be 0x1b4c29583310012 0x1c1436287030e92) (w 0xc2406a87070d32 0x23a43e7801f053e 0x30400789410006 0x231c032883d0226)))) (q (q (q (w 0x12841ed401f80fa 0xc1449b85ff1286 0x231c060801f0076 0x33200fc11300fa) (w 0x44c060811504ba 0x23ec119407d803e 0x1f600f807d010b 0x24dc04283050181)) (q (w 0x7e089801f00fa 0x1f600f89cb0fed 0x24dc0f58157044d 0x17c080801700fa) (w 0x20f4001801f0fee 0x7e62a801780ca 0x33da02fc1bb1595 0x7c0594017802e))) (q (q (w 0x30402f8a9480cb 0x7c49b894300ca 0x231c25380ac803f 0x5e00b8943003e) (w 0x132423780dd0075 0x3c021401f8972 0x2e5e681d50016 0xc5c301821b00c5)) (q (w 0xc02a40438c36 0xf5400f40558b2e 0x1a6402685ec80bf 0x10c3ba877b12c6) (w 0x17243dc805500be 0x10a026c18d0ab2 0x1e143bb805500be 0x24740c6804d15d6))))) (q (q (q (q (w 0x1360028c871062 0x1dd44c18bb503e5 0x2732021c043002e 0x3740d4813307e2) (w 0x17c264803a80bf 0x154021401f803e 0x5c02680c9003e 0x1864007828d0016)) (q (w 0x3c39a8932803f 0xed408482128087 0x18c10d80030766 0x42c41a888d0c06) (w 0xcf4021816d1396 0xa340058017003e 0x2e2ff8619001e 0x2c2ff89cb1221))) (q (q (w 0x18542ff81608017 0x2e00589650016 0x180c13089650171 0x272c67a400b8016) (w 0x12ac0058017000a 0x4cc1da8a188017 0x38c1a8883b00b6 0x44c03180490436)) (q (w 0x33f200fc4a3000a 0x25940ea800b0066 0x128c4fb800b1076 0xcc0c088c48067) (w 0x2c00b8005003e 0x20bc0d180b8803f 0x1400f89171902 0x29b200fc00b002e)))) (q (q (q (w 0x2c00b80051902 0x231405180908067 0x11a021c017000a 0x2c3038043020e) (w 0x30fa021c0330946 0x164c0f985c900ae 0xd4449f8003053e 0x44c00280490436)) (q (w 0x4a449a4047801e 0x12410d8351008e 0x7c019804300c6 0x5c00281130016) (w 0x18044fb89348017 0x24200fc00b1396 0x7e255801f1396 0x2e00f86050015))) (q (q (w 0x1f5200fc37d017d 0x14004801719b2 0x10e1a88033904a 0x3ca023c11f0015) (w 0x17460540438086 0x1360f9847102b2 0x1cd407b806d1069 0x5c0268831007a)) (q (w 0x20ec01d804702ce 0x10c4178351069e 0xf6007800d0006 0x1e01082c5000d) (w 0xf44128005002e 0x86021882f00ce 0x5c010814d1075 0x20bc01e8825000a)))))) (q (q (q (q (q (w 0x1441240218086 0x18943208653002e 0x342c385971076 0x22ac412403d801e) (w 0x1ce2021c017000a 0xb2c164802902be 0x10c41d8c0b0042 0x2092021c1670053)) (q (w 0x86c0148043000e 0xa661680078042 0xc152897502d9 0x10e2a9800f001a) (w 0x1a643c281b302d9 0x10c01a86f30de2 0x3c0068797104e 0xdf43298021007a))) (q (q (w 0xb1c05a80030aa6 0x1ce400e80e50076 0xb8c165882113ca 0xa441d8021058a) (w 0x1c432882e801b 0x746ab860e803b 0xa441d8653001a 0x2bca006c2c90042)) (q (w 0x7613e827315b6 0x2bcc2c28a6f027d 0x52c00e812d167a 0xa441d8a2f1996) (w 0x3400b8bc50c9a 0x1c001800f0042 0x3cc003882f0066 0xea003c007105e)))) (q (q (q (w 0xe8c49a400d81ce 0xa6c09d88c2803b 0x243407d88868043 0x4600888c48053) (w 0x502019c4d50075 0x1400b8cb30c82 0x140398016806b 0x10e4e587e8807b)) (q (w 0x20bc01a870301b2 0x125c0144047807a 0xc2402081b705de 0x80c0534029910e) (w 0x27c1b8808d0b86 0x75c2e0813d02e6 0xa42f784b5167e 0x12f41cf8151110e))) (q (q (w 0xc242cb87770c36 0x1c044ad87b5119a 0x1c1c34c87050d8a 0x11c4e587e9178e) (w 0xccc01e882f006a 0x21ac162800f122a 0x52401a40298c06 0x140148017122e)) (q (w 0x10647988e68053 0x12e424180a90d0d 0x2d40ed81cf0d9a 0x30c29587430c46) (w 0x1c24088814f03ca 0x245c47980410e06 0x1ed40cd8603178e 0x8140028035119a))))) (q (q (q (q (w 0xe7c014800310d6 0x245401e882f0552 0xa601a8043001e 0x1401489af00a1) (w 0xd1401d4029806a 0xf63208016806b 0x14020c14d002d 0xa2021c0090052)) (q (w 0x270a023c009152a 0x11c004802908c6 0x245ce8028808f 0x2401483d5008e) (w 0x10e0218603199e 0x2a023c0291171 0x50c023400b8cea 0x14613d8118809b))) (q (q (w 0x20a02ac0291901 0xfc0bf40578ab6 0x16e3268016807f 0x5a02fc647002d) (w 0x18b42ef401784aa 0x19e270803a80cb 0xea036c0d30075 0x138c01d4073869e)) (q (w 0x20e0d4803a80fb 0xea042c0e50075 0x51c0da403b82a6 0x2260a380ec810f) (w 0x1aa045c1470509 0x62414880650b0a 0x5a4007816302ba 0x307c019815480cb)))) (q (q (q (w 0xce58d86271992 0x23142ff89c3117d 0x1ae12b823304ba 0x21f403787171175) (w 0xb1403580fd0092 0x1ac253872e80d7 0x256c0ad406b988e 0x1b43b3408d8d82)) (q (w 0x7fc4f7406d810a 0xb8c16582c90ece 0x2240198134810b 0x6240ae80150b0a) (w 0x40400781e107d2 0xdc21881690006 0x129c2c28134802b 0xc007806502ba))) (q (q (w 0xfa40c6403382d2 0x6c21880150066 0x1ac22d81690a72 0x22ea00ac9ef010a) (w 0x80c0388257018e 0x1b4165808917a2 0x540b881c30592 0x214035810108b6)) (q (w 0xb84024805110fa 0x64a00ac2c5010a 0x200dc9ef00d6 0x187c0f340018c42) (w 0x4c2019c19703ea 0x23141a380330002 0x40422d80870c02 0x6c03589ef002a))))))) (q (q (q (q (q (q (w 0x458d8c468003 0x11a000c547002a 0x11a00ac001060a 0x6e30880010942) (w 0x12840514033894e 0x209403c8056806f 0x128400188bb13a2 0x3f42e48001008e)) (q (w 0x164c01089608093 0x3f400780490242 0x97445f80030066 0x402384a10036) (w 0xdc000804703e6 0x11a00dc001008e 0x6c43080010442 0x600080470942))) (q (q (w 0x4462801519e9 0xfcc02c82808003 0x24014401587f2 0x8602180628037) (w 0xb2c00984a10235 0x2402381130592 0x1da009c021073e 0x274c3f740218596)) (q (w 0x1140f540298026 0x229c01488350067 0xb1416387ef111a 0x22fa014c0030026) (w 0x8d201bc02900fe 0x247410680fb011a 0x154c180849702da 0x4ac05b803a808b)))) (q (q (q (w 0x1143f78a670106 0xac0188835053e 0x1d3c1718ca10396 0x27944fb888d113a) (w 0xc16282cb0592 0x194c1a8800f1266 0x22a015c029117e 0x252a018ca471992)) (q (w 0x22ac45f403b8ca6 0xec05080310052 0x194c1a88003001e 0xac01b8029117e) (w 0xc6050808a8057 0x27a400ec02b0039 0x172402d8610806f 0x12840f985590bde))) (q (q (w 0x3dc3bd86990746 0xa7c2b88029117e 0x24cc0018037106a 0xae0158935001e) (w 0xb8c16480391739 0x1cc00e82cb001a 0x4bc01488bf0056 0x21c2006c029117e)) (q (w 0x244200ec00d0c12 0x194c308801d0942 0x21c40218024803b 0x22fc002803d001a) (w 0xb6c438401d803a 0x1e9a006c01d001a 0x5c119401d80b6 0x96302800c802f))))) (q (q (q (q (w 0x17fc0064029808e 0xde03a800c8057 0xce44980330169 0x1c1436281d103e5) (w 0xbf4019803501aa 0x86c0ec829b1126 0xc162800f127e 0x46688017001a)) (q (w 0x33c401587f50052 0xcc00988c48067 0x3c49f40138056 0xd600180368067) (w 0x332431280310c4d 0x4c53680928063 0x11a01cc013007a 0x4c00080090082))) (q (q (w 0x27a401440098072 0x180400840098012 0x291c03e80528023 0x3c3d380308027) (w 0xd4400b800d0026 0x4e004803700be 0x17fc30287a7122d 0x2402d800d0026)) (q (w 0x5e02d860e8027 0xc4fd801d0011 0x1e9c02640098026 0x2400280251912) (w 0x328401040138056 0x2794000401d804e 0xb2400e8009000a 0x1400080730afa)))) (q (q (q (w 0x15405c401d8012 0x864fd82d9004a 0x3294003820d003d 0xb14058801d03e6) (w 0x4c0068021006e 0xac00480050002 0x7e02a802e803b 0x8600685ff0041)) (q (w 0x128401b89d1000d 0xaac3f540258042 0xfc1ef8061171a 0x258c278816b1796) (w 0x1dac4b0898912ea 0x164c2e480570ec6 0x4c006855b053e 0x7cc010400d8012))) (q (q (w 0x4c006810e8027 0x4005801d004a 0x842508009000a 0x1600280008013) (w 0x15cc004c0090069 0x362bb80088017 0x22009c3d50011 0x14ec004401d83ea)) (q (w 0x965cb80088043 0x22013c7350011 0x174004402983a6 0xbe4e580088057) (w 0x22018c3050011 0xa4040400980d2 0x1cc01282c90596 0x18240f989fe804b)))))) (q (q (q (q (w 0xf1c00c402980c6 0xb2430982cb0096 0x26004816d014a 0x24008c011008d) (w 0x260f581f30052 0xf43074019834e 0x5b40048019000a 0x740128020800b)) (q (w 0x19c04e4009801a 0xac00a84110826 0x2c00780130942 0x2c03d8a01001b) (w 0x3292009c00500c6 0x1c002821306fa 0x5c00180090162 0x1bc49140038016))) (q (q (w 0x2c400187f5003e 0x340778017058a 0x3c009802700f6 0x2c02780050016) (w 0x27a40154003805e 0x260c5bc8c58800f 0x3bc2e480f70eea 0x9c03d8017000e)) (q (w 0x3c00186030046 0xb2003c0050016 0x248c2e48b791346 0x245c2628027002e) (w 0xcc3fa81910062 0x140058003000e 0x2c4f2812f005e 0x24a000c0010007)))) (w 0x4400080310036 0x1780030062 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h58 h64 h89 h92 h100 h122 h123 h124
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478316 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3964,(R u1 Z6 1),(R u1 Z6 1)⟩,Z913,(R u37 Z1874 37),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨(R u71 Z319 71),Z4037,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R Z2221 u123 123),Z3353⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,Z1402,Z2414,Z3614⟩,⟨Z758,Z1569,(R u37 Z2716 37),Z3880⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u37 Z1906 37),Z3200⟩,⟨⟨(R u71 Z362 71),Z4056,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1196,(R u124 (R u100 Z2263 100) 124),Z3432⟩,⟨⟨Z568,Z4143,Z568,Z568⟩,Z1505,Z2462,Z3670⟩,⟨Z787,Z1609,Z2781,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4000,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1019,(R u101 (R u71 Z1997 71) 101),(R u124 Z3291 124)⟩,⟨⟨Z451,Z4074,Z451,Z451⟩,Z1233,Z2340,Z3508⟩,⟨⟨Z632,Z4164,Z632,Z632⟩,Z1530,(R (R Z2615 u49 49) u59 59),Z3760⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2806,Z3927⟩⟩,⟨⟨⟨Z261,Z4019,Z261,Z261⟩,Z1058,Z2154,Z3314⟩,⟨⟨Z481,Z4095,Z481,Z481⟩,(R u89 Z1322 89),Z2373,Z3570⟩,⟨(R u7 Z716 7),Z1547,(R u124 Z2675 124),Z3824⟩,⟨Z882,(R Z1787 u36 36),Z2858,Z3946⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z922,(R u37 Z1883 37),(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2230,Z3382⟩,⟨⟨Z525,Z4130,Z525,Z525⟩,Z1411,Z2427,Z3618⟩,⟨Z765,Z1585,Z2754,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3986,(R u65 Z63 65),(R u65 Z63 65)⟩,Z977,(R u101 Z1932 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z369 71),Z4060,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1200,(R u124 Z2268 124),Z3437⟩,⟨⟨Z572,Z4148,Z572,Z572⟩,Z1510,Z2477,Z3708⟩,⟨Z796,(R Z1629 u64 64),Z2790,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4004,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,Z2025,(R u124 Z3295 124)⟩,⟨⟨Z455,Z4082,Z455,Z455⟩,(R u121 (R u89 Z1270 89) 121),Z2345,Z3517⟩,⟨Z675,Z1535,(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u89 (R u65 Z851 65) 89),Z1712,Z2811,Z3932⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4024,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1087,(R (R Z2166 u105 105) u122 122),Z3321⟩,⟨⟨Z486,Z4101,Z486,Z486⟩,(R Z1362 u25 25),Z2377,Z3577⟩,⟨(R u7 Z723 7),Z1554,(R u124 (R u100 Z2681 100) 124),Z3830⟩,⟨Z895,(R u100 Z1846 100),Z2875,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3973,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,(R u101 Z1891 101),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4046,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1174 71),(R u124 Z2252 124),Z3388⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,(R (R Z1470 u25 25) u61 61),Z2436,Z3633⟩,⟨Z771,Z1594,Z2765,Z3896⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3991,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R u101 Z1937 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z410 u25 25) u41 41),Z4065,(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1209,(R u101 Z2304 101),Z3446⟩,⟨⟨(R Z597 u92 92),Z4153,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1514,Z2541,Z3724⟩,⟨Z803,Z1641,Z2794,Z3918⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4010,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1032,(R u100 Z2048 100),(R u124 Z3302 124)⟩,⟨⟨Z470,Z4087,Z470,Z470⟩,(R u121 (R u89 Z1277 89) 121),Z2361,Z3525⟩,⟨Z696,Z1539,(R (R Z2646 u113 113) u123 123),Z3791⟩,⟨Z868,(R u100 Z1749 100),Z2829,Z3938⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,Z1114,Z2170,Z3327⟩,⟨⟨Z494,Z4116,Z494,Z494⟩,(R Z1366 u59 59),Z2382,Z3591⟩,⟨(R u71 Z739 71),Z1559,(R u100 Z2685 100),Z3866⟩,⟨Z903,(R u100 Z1860 100),(R Z2883 u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3978,(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u101 Z1898 101),Z3158⟩,⟨⟨(R u7 Z340 7),Z4051,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1191,(R u100 Z2258 100),Z3401⟩,⟨⟨Z553,Z4139,Z553,Z553⟩,Z1501,(R Z2456 u64 64),Z3661⟩,⟨Z776,Z1600,Z2769,Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3995,(R u65 Z71 65),(R u65 Z71 65)⟩,Z996,(R u37 (R u7 Z1971 7) 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u89 (R u65 Z430 65) 89),Z4070,(R u89 (R u65 Z430 65) 89),(R u89 (R u65 Z430 65) 89)⟩,Z1222,Z2329,Z3479⟩,⟨⟨Z605,Z4158,Z605,Z605⟩,Z1520,(R (R Z2589 u113 113) u122 122),Z3756⟩,⟨Z809,(R Z1654 u92 92),Z2799,Z3923⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4015,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1049 u5 5),Z2061,Z3306⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,Z1288,Z2368,Z3550⟩,⟨Z702,Z1543,Z2654,Z3803⟩,⟨Z877,(R u100 Z1754 100),Z2841,Z3942⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4033,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1126,(R (R Z2194 u41 41) u59 59),Z3339⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,Z1396,Z2389,Z3598⟩,⟨(R u71 Z746 71),Z1564,(R u124 (R u100 Z2690 100) 124),Z3875⟩,⟨Z907,(R u100 Z1868 100),Z2897,Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3965,(R u1 Z15 1),(R u1 Z15 1)⟩,Z917,(R u37 Z1875 37),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2223,Z3372⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,Z1405,Z2420,Z3615⟩,⟨Z759,Z1581,(R (R Z2722 u49 49) u61 61),Z3881⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u37 Z1907 37),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z363 71),Z4057,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1197,(R u124 Z2265 124),Z3433⟩,⟨⟨Z569,Z4145,Z569,Z569⟩,Z1506,Z2464,Z3689⟩,⟨Z790,Z1611,Z2783,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4001,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1020 u92 92),(R u101 (R u71 Z1999 71) 101),Z3292⟩,⟨⟨Z452,Z4075,Z452,Z452⟩,Z1234,Z2341,Z3509⟩,⟨⟨Z635,Z4167,Z635,Z635⟩,Z1531,(R (R Z2616 u49 49) u59 59),Z3762⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 (R u1 Z1672 1) 37),Z2807,Z3928⟩⟩,⟨⟨⟨Z264,Z4020,Z264,Z264⟩,(R Z1075 u69 69),Z2156,Z3317⟩,⟨⟨Z482,Z4096,Z482,Z482⟩,(R (R Z1340 u92 92) u122 122),Z2374,Z3572⟩,⟨(R u7 Z719 7),Z1550,(R u100 Z2676 100),Z3826⟩,⟨Z891,(R Z1788 u36 36),Z2859,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z328 71),Z4043,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),Z2236,Z3384⟩,⟨⟨Z529,Z4131,Z529,Z529⟩,Z1447,Z2430,Z3619⟩,⟨Z768,Z1586,Z2755,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z979,(R u101 Z1933 101),(R Z3210 u122 122)⟩,⟨⟨Z386,Z4061,Z386,Z386⟩,Z1201,(R u124 (R u100 Z2269 100) 124),Z3439⟩,⟨⟨(R Z593 u92 92),Z4149,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1511,Z2482,Z3716⟩,⟨Z798,(R Z1630 u64 64),Z2791,Z3910⟩⟩,⟨⟨⟨Z141,Z4007,Z141,Z141⟩,Z1025,Z2031,(R u124 Z3296 124)⟩,⟨⟨Z456,Z4084,Z456,Z456⟩,(R u121 (R u89 Z1271 89) 121),Z2347,Z3519⟩,⟨Z678,Z1536,(R (R Z2642 u113 113) u123 123),Z3784⟩,⟨Z864,Z1730,Z2813,Z3935⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,Z1098,(R (R Z2167 u105 105) u122 122),Z3322⟩,⟨⟨Z487,Z4102,Z487,Z487⟩,(R (R Z1363 u25 25) u59 59),Z2378,Z3578⟩,⟨(R u7 Z725 7),Z1555,(R u124 Z2682 124),Z3831⟩,⟨Z899,(R u100 Z1847 100),Z2878,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u101 Z1892 101),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u71 Z1175 71),Z2253,Z3390⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R (R Z1473 u25 25) u61 61),Z2437,Z3635⟩,⟨Z772,Z1595,Z2766,Z3897⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R u65 Z68 65),(R u65 Z68 65)⟩,Z991,(R u101 Z1939 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4066,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1210,(R u101 Z2311 101),Z3449⟩,⟨⟨(R Z598 u92 92),Z4154,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1515,(R Z2564 u49 49),Z3752⟩,⟨Z805,Z1647,Z2795,Z3920⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4011,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1034,(R u100 Z2049 100),(R u124 Z3303 124)⟩,⟨⟨Z472,Z4088,Z472,Z472⟩,(R u121 (R u89 Z1279 89) 121),Z2362,Z3528⟩,⟨Z699,Z1540,Z2647,Z3792⟩,⟨Z871,(R u100 Z1750 100),Z2830,Z3939⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4029,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1120,Z2188,Z3328⟩,⟨⟨Z496,Z4117,Z496,Z496⟩,(R (R Z1367 u25 25) u59 59),Z2383,Z3594⟩,⟨(R u71 Z740 71),Z1560,(R u124 (R u100 Z2687 100) 124),Z3868⟩,⟨Z904,(R u100 Z1865 100),(R Z2884 u64 64),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z952,(R u101 Z1899 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4052,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1193,(R u124 Z2259 124),Z3424⟩,⟨⟨Z555,Z4140,Z555,Z555⟩,Z1502,(R Z2458 u64 64),Z3663⟩,⟨Z777,Z1603,Z2771,Z3902⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3997,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1008,(R u37 (R u7 Z1973 7) 37),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z440,Z4071,Z440,Z440⟩,Z1225,Z2330,Z3501⟩,⟨⟨Z609,Z4160,Z609,Z609⟩,Z1525,(R (R Z2591 u113 113) u122 122),Z3757⟩,⟨Z810,(R Z1655 u92 92),Z2802,Z3924⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4016,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1051,Z2117,(R u124 Z3307 124)⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,(R Z1309 u25 25),Z2369,Z3563⟩,⟨Z703,Z1544,Z2660,Z3806⟩,⟨Z878,Z1758,Z2843,Z3943⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4034,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1127,(R (R Z2217 u105 105) u123 123),Z3341⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,Z1397,Z2392,Z3599⟩,⟨(R u71 Z748 71),Z1565,(R u124 Z2691 124),Z3877⟩,⟨Z908,(R u100 Z1869 100),Z2906,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3966,(R u1 Z16 1),(R u1 Z16 1)⟩,Z919,(R u37 Z1879 37),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1141 7),Z2224,Z3373⟩,⟨⟨Z522,Z4128,Z522,Z522⟩,Z1406,Z2421,Z3616⟩,⟨Z761,Z1582,(R u101 Z2729 101),Z3882⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,Z974,(R u37 Z1909 37),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z367 71),Z4058,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1198,(R u124 (R u100 Z2266 100) 124),Z3434⟩,⟨⟨Z570,Z4146,Z570,Z570⟩,Z1507,Z2474,Z3690⟩,⟨Z794,Z1627,Z2784,Z3907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4002,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1021 u92 92),(R u101 (R u71 Z2000 71) 101),Z3293⟩,⟨⟨Z453,Z4077,Z453,Z453⟩,(R u121 (R u89 Z1265 89) 121),Z2342,Z3510⟩,⟨(R Z651 u69 69),Z1532,(R (R Z2618 u49 49) u59 59),Z3763⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),Z2808,Z3930⟩⟩,⟨⟨⟨Z267,Z4021,Z267,Z267⟩,Z1076,Z2158,Z3318⟩,⟨⟨Z483,Z4099,Z483,Z483⟩,Z1341,Z2375,Z3574⟩,⟨(R u7 Z720 7),Z1552,Z2677,Z3828⟩,⟨Z892,(R u100 Z1799 100),Z2862,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u101 Z1889 101),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2250,Z3385⟩,⟨⟨Z535,Z4132,Z535,Z535⟩,Z1461,Z2432,Z3620⟩,⟨Z769,Z1588,Z2760,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3989,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 Z1934 101),Z3211⟩,⟨⟨(R u1 Z392 1),Z4063,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1202,(R u37 Z2278 37),Z3443⟩,⟨⟨(R Z595 u92 92),Z4151,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1512,Z2484,Z3719⟩,⟨Z800,(R Z1631 u64 64),Z2792,Z3913⟩⟩,⟨⟨⟨Z155,Z4008,Z155,Z155⟩,Z1027,(R Z2033 u36 36),(R u124 Z3297 124)⟩,⟨⟨Z458,Z4085,Z458,Z458⟩,(R u121 (R u89 Z1274 89) 121),Z2348,Z3522⟩,⟨Z689,Z1537,(R (R Z2644 u113 113) u123 123),Z3787⟩,⟨Z865,(R Z1734 u36 36),Z2815,Z3936⟩⟩,⟨⟨⟨Z290,Z4026,Z290,Z290⟩,Z1102,(R (R Z2168 u105 105) u122 122),Z3324⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,(R (R Z1364 u25 25) u59 59),Z2379,Z3579⟩,⟨(R u71 Z733 71),Z1557,(R u100 Z2683 100),Z3854⟩,⟨Z901,(R u100 Z1853 100),(R Z2880 u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3975,(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,(R u101 Z1895 101),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R u7 Z338 7),Z4049,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,(R u124 Z2255 124),Z3395⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R Z1497 u125 125),Z2444,Z3645⟩,⟨Z774,Z1597,Z2767,Z3898⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3993,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,Z1958,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u89 (R u65 Z421 65) 89),Z4068,(R u89 (R u65 Z421 65) 89),(R u89 (R u65 Z421 65) 89)⟩,Z1213,(R u101 Z2317 101),Z3452⟩,⟨⟨Z599,Z4156,Z599,Z599⟩,Z1516,Z2580,Z3754⟩,⟨Z807,Z1648,Z2796,Z3921⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4012,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1041,Z2051,Z3304⟩,⟨⟨Z473,Z4089,Z473,Z473⟩,(R u121 (R u89 Z1280 89) 121),Z2365,Z3531⟩,⟨Z700,Z1541,Z2648,Z3794⟩,⟨Z875,(R u100 Z1752 100),Z2834,Z3940⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4030,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1123,(R (R Z2191 u41 41) u59 59),Z3333⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,(R (R Z1392 u92 92) u123 123),Z2385,Z3595⟩,⟨(R u71 Z742 71),Z1562,(R u124 Z2688 124),Z3873⟩,⟨Z905,(R u100 Z1866 100),(R Z2885 u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,Z3980,Z35,Z35⟩,Z958,(R u101 Z1901 101),Z3198⟩,⟨⟨(R u7 Z344 7),Z4054,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,(R u100 Z2260 100),Z3425⟩,⟨⟨Z557,Z4141,Z557,Z557⟩,Z1503,(R Z2460 u64 64),Z3665⟩,⟨Z778,Z1605,Z2772,Z3903⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3998,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1017 u92 92),(R u37 (R u7 Z1974 7) 37),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z441,Z4072,Z441,Z441⟩,Z1230,Z2332,Z3503⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,Z1526,(R Z2593 u122 122),Z3758⟩,⟨Z811,(R Z1658 u92 92),Z2803,Z3925⟩⟩,⟨⟨⟨Z188,Z4017,Z188,Z188⟩,Z1054,(R u58 Z2136 58),(R u124 Z3308 124)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,(R u89 Z1319 89),Z2371,Z3564⟩,⟨Z704,Z1545,(R (R Z2668 u36 36) u60 60),Z3822⟩,⟨Z879,Z1763,Z2855,Z3944⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4035,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1128,(R (R Z2219 u105 105) u123 123),Z3351⟩,⟨⟨Z509,Z4122,Z509,Z509⟩,Z1399,Z2404,Z3602⟩,⟨(R u71 Z749 71),Z1566,(R u124 (R u100 Z2693 100) 124),Z3878⟩,⟨Z909,(R u100 Z1870 100),Z2911,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3967,(R u1 Z17 1),(R u1 Z17 1)⟩,Z921,(R u37 Z1880 37),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨(R u71 Z322 71),Z4041,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),Z2227,Z3375⟩,⟨⟨Z523,Z4129,Z523,Z523⟩,Z1408,Z2424,Z3617⟩,⟨Z764,Z1584,Z2753,Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3985,(R u1 Z42 1),(R u1 Z42 1)⟩,Z976,(R u37 Z1912 37),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z368 71),Z4059,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1199,(R u100 Z2267 100),Z3436⟩,⟨⟨Z571,Z4147,Z571,Z571⟩,Z1508,Z2475,Z3707⟩,⟨Z795,(R Z1628 u64 64),Z2788,Z3908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4003,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1022 u92 92),Z2011,Z3294⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,(R u121 (R u89 Z1268 89) 121),Z2344,Z3512⟩,⟨Z652,Z1533,(R Z2619 u59 59),Z3764⟩,⟨(R u89 (R u65 Z845 65) 89),(R u101 (R u65 Z1698 65) 101),Z2810,Z3931⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4023,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1082,(R (R Z2164 u105 105) u122 122),Z3319⟩,⟨⟨Z485,Z4100,Z485,Z485⟩,Z1358,Z2376,Z3575⟩,⟨(R u7 Z722 7),Z1553,(R u124 Z2678 124),Z3829⟩,⟨Z894,Z1817,Z2869,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3972,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R u101 Z1890 101),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z332 71),Z4045,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R u100 Z2251 100),Z3386⟩,⟨⟨Z540,Z4133,Z540,Z540⟩,(R (R Z1469 u25 25) u61 61),Z2435,Z3632⟩,⟨Z770,Z1589,Z2764,Z3895⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3990,(R u65 Z66 65),(R u65 Z66 65)⟩,Z982,(R u101 Z1936 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4064,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1205,(R u37 Z2291 37),Z3445⟩,⟨⟨(R Z596 u92 92),Z4152,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1513,Z2487,Z3722⟩,⟨Z801,(R Z1632 u64 64),Z2793,Z3914⟩⟩,⟨⟨⟨Z158,Z4009,Z158,Z158⟩,Z1028,(R Z2034 u36 36),(R u124 Z3301 124)⟩,⟨⟨Z469,Z4086,Z469,Z469⟩,(R u121 (R u89 Z1276 89) 121),Z2358,Z3524⟩,⟨Z691,Z1538,(R Z2645 u123 123),Z3789⟩,⟨Z866,(R Z1735 u36 36),Z2821,Z3937⟩⟩,⟨⟨⟨Z291,Z4027,Z291,Z291⟩,Z1112,(R Z2169 u122 122),Z3325⟩,⟨⟨Z493,Z4115,Z493,Z493⟩,(R (R Z1365 u25 25) u59 59),Z2381,Z3589⟩,⟨(R u71 Z736 71),Z1558,(R u124 Z2684 124),Z3861⟩,⟨Z902,(R u100 Z1859 100),(R Z2881 u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3976,(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,(R u101 Z1896 101),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R u7 Z339 7),Z4050,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1187,(R u124 (R u100 Z2257 100) 124),Z3397⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,Z1500,Z2448,Z3651⟩,⟨Z775,Z1598,Z2768,Z3899⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3994,(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,(R u37 (R u7 Z1962 7) 37),Z3245⟩,⟨⟨(R u65 Z424 65),Z4069,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨⟨Z602,Z4157,Z602,Z602⟩,Z1519,(R (R Z2588 u113 113) u122 122),Z3755⟩,⟨Z808,(R Z1653 u92 92),Z2797,Z3922⟩⟩,⟨⟨⟨Z184,Z4013,Z184,Z184⟩,(R Z1046 u5 5),(R u100 Z2054 100),Z3305⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,(R u89 Z1282 89),Z2367,Z3545⟩,⟨Z701,Z1542,Z2651,Z3801⟩,⟨Z876,(R u100 Z1753 100),Z2837,Z3941⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4032,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1124,(R (R Z2193 u41 41) u59 59),Z3335⟩,⟨⟨Z499,Z4119,Z499,Z499⟩,Z1395,Z2388,Z3596⟩,⟨(R u71 Z745 71),Z1563,(R u100 Z2689 100),Z3874⟩,⟨Z906,(R u100 Z1867 100),Z2886,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3981,(R u1 Z36 1),(R u1 Z36 1)⟩,Z964,(R u101 (R Z1904 u69 69) 101),Z3199⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,Z1195,(R u124 Z2261 124),Z3427⟩,⟨⟨Z564,Z4142,Z564,Z564⟩,Z1504,(R Z2461 u64 64),Z3666⟩,⟨Z785,Z1606,Z2780,Z3904⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3999,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1988 71) 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z444,Z4073,Z444,Z444⟩,Z1231,Z2333,Z3505⟩,⟨⟨(R Z621 u5 5),Z4163,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1527,Z2594,Z3759⟩,⟨(R u1 Z817 1),Z1659,Z2804,Z3926⟩⟩,⟨⟨⟨Z247,Z4018,Z247,Z247⟩,Z1056,(R Z2139 u41 41),(R u124 Z3309 124)⟩,⟨⟨Z480,Z4094,Z480,Z480⟩,(R u89 Z1320 89),Z2372,Z3568⟩,⟨Z705,Z1546,Z2674,Z3823⟩,⟨Z880,Z1765,Z2856,Z3945⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,(R (R Z2220 u105 105) u123 123),Z3352⟩,⟨⟨Z512,Z4123,Z512,Z512⟩,Z1400,Z2411,Z3613⟩,⟨(R u71 Z751 71),Z1568,Z2700,Z3879⟩,⟨Z910,(R u37 Z1873 37),(R u58 (R u57 Z2951 57) 58),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
