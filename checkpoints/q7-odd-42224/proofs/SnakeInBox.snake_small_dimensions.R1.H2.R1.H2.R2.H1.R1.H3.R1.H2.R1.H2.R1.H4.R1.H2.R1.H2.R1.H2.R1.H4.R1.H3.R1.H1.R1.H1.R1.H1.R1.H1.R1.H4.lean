import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 105564659515436) (lf 141841429446662) (lf 141841429446662)) (lf 132504104607913) (lf 1826911) (lf 140754468700348)) (node (node (lf 9731940489) (lf 14362001475) (lf 9731940489) (lf 9731940489)) (lf 9371806279240076607646) (lf 129757741613220) (lf 3522851)) (node (node (lf 6509830161) (lf 126459138850916) (lf 6509830161) (lf 6509830161)) (lf 8560262142083443753096) (lf 62129722712109) (lf 3490145)) (node (lf 102815948431523) (lf 14497259716) (lf 13577312605488510992464) (lf 12483354682))) (node (node (node (lf 1105927) (lf 13087719478) (lf 1105927) (lf 1105927)) (lf 991287) (lf 8265145767599913156766) (lf 141304358969585)) (node (node (lf 100615985504407) (lf 14228717640) (lf 100615985504407) (lf 100615985504407)) (lf 1153027620096835744) (lf 62129454243881) (lf 3522871)) (node (lf 93469629776035) (lf 6241755205) (lf 139104396091627) (lf 3309933)) (node (lf 6936768500368374268044) (lf 66526963769417) (lf 132506789224625) (lf 15435874311))) (node (node (node (lf 110511187370117) (lf 109963645616186) (lf 110511187370117) (lf 110511187370117)) (lf 139101174472891) (lf 123710025212065) (lf 9482770506747171700960)) (node (node (lf 6107389979) (lf 15302516836) (lf 6107389979) (lf 6107389979)) (lf 125908377247941) (lf 128108608659625) (lf 3342663)) (node (lf 88858040197222780681601030) (lf 778319) (lf 9298240007368016167084) (lf 3506547)) (node (lf 16040468655) (lf 123709622395033) (lf 2089175) (lf 13423018056))) (node (node (node (lf 647199) (lf 13893107776) (lf 647199) (lf 647199)) (lf 96111964126363120197550110) (lf 6913040483) (lf 3227913)) (node (node (lf 4228112407) (lf 16644735096) (lf 4228112407) (lf 4228112407)) (lf 57729796874309) (lf 9150666052579048063176) (lf 3227987)) (node (lf 128104984289417) (lf 132506252353741) (lf 140203907735787) (lf 3506557)) (node (lf 91880723694654925561987088) (lf 6510321755) (lf 8523833435) (lf 11274838056)))) (node (node (node (node (lf 1597573) (lf 14228488236) (lf 1597573) (lf 1597573)) (lf 1499191) (lf 69825498701911) (lf 69826438225983)) (node (node (lf 11879587985) (lf 15302418532) (lf 11879587985) (lf 11879587985)) (lf 106115691421873) (lf 13208364209916567371814) (lf 3309863)) (node (node (lf 123708011454623) (lf 139653278580836) (lf 123708011454623) (lf 123708011454623)) (lf 1679555) (lf 68727060930661) (lf 3424613)) (node (lf 129204361715875) (lf 48934106587207) (lf 132507192107241) (lf 1597575))) (node (node (node (lf 581639) (lf 14228570166) (lf 581639) (lf 581639)) (lf 991273) (lf 1843297) (lf 141304358904001)) (node (node (lf 7896026205551422750854) (lf 126457259802696) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 811075) (lf 66528037642341) (lf 3473723)) (node (lf 95119098552453) (lf 100344827939109294114897932) (lf 139104127639725) (lf 3309935)) (node (lf 8707709976289488437388) (lf 119311441764505) (lf 9445818464107209818288) (lf 16643981319))) (node (node (node (lf 110512261177481) (lf 117660227125306) (lf 110512261177481) (lf 110512261177481)) (lf 1564735) (lf 123709890961569) (lf 3195139)) (node (node (lf 102265185853586) (lf 16107823216) (lf 102265185853586) (lf 102265185853586)) (lf 8412670172895966150788) (lf 136904835915945) (lf 3457353)) (node (lf 100617059377319) (lf 1827023) (lf 9298240007367613317292) (lf 3424633)) (node (lf 12819226791) (lf 9150562459341049888920) (lf 1761463) (lf 14362542166))) (node (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 106115691405471) (lf 6913024035) (lf 3260687)) (node (node (lf 10805829783) (lf 125358687682646) (lf 10805829783) (lf 10805829783)) (lf 99135754527527676485877768) (lf 7449976939) (lf 3424599)) (node (lf 1044931881915957384) (lf 132505178546321) (lf 140203907735727) (lf 3408255)) (node (lf 106114751783085) (lf 8389402717) (lf 2072701) (lf 13892911144)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 34638307581975) (lf 69825364418591) (lf 1720444884026638398)) (node (node (lf 10403111059) (lf 16107724912) (lf 10403111059) (lf 10403111059)) (lf 106115557105825) (lf 1071984270166769830) (lf 3457325)) (node (node (lf 123708011454609) (lf 139653412798566) (lf 123708011454609) (lf 123708011454609)) (lf 1925327) (lf 68727060930605) (lf 3359079)) (node (lf 1053944579064422562) (lf 12617996333166656897046) (lf 141303419363505) (lf 1695879))) (node (node (node (lf 1630343) (lf 126456051843126) (lf 1630343) (lf 1630343)) (lf 1414197357163397146) (lf 12986944728738600517712) (lf 141304224751809)) (node (node (lf 119307817394313) (lf 139651399532616) (lf 119307817394313) (lf 119307817394313)) (lf 55530505183301) (lf 66527500738601) (lf 3277119)) (node (lf 774711505958748292) (lf 14832738501) (lf 139104396091597) (lf 3441009)) (node (lf 7449485359) (lf 136903762043033) (lf 1007699) (lf 17046757502))) (node (node (node (lf 7379454313395251101828) (lf 131953878499386) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 69823350956063) (lf 123709622460577) (lf 3285391)) (node (node (lf 6241394715) (lf 16913129596) (lf 6241394715) (lf 6241394715)) (lf 98531217785703672605851654) (lf 132506789388457) (lf 3244363)) (node (lf 8486322024707295297670) (lf 62127843418185) (lf 69826572574823) (lf 3539321)) (node (lf 1450033) (lf 6376087635) (lf 206716307046488) (lf 16107372656))) (node (node (node (lf 1433759) (lf 138551351017536) (lf 1433759) (lf 1433759)) (lf 140200686117047) (lf 1603338648727339076) (lf 3211543)) (node (node (lf 12819095707) (lf 138552827412566) (lf 12819095707) (lf 12819095707)) (lf 119311039013063) (lf 109412288176133265261609002) (lf 3359067)) (node (lf 32438613270563) (lf 8855378520966094717072) (lf 8855513644349823500462) (lf 3539327)) (node (lf 132504104607919) (lf 139103053766869) (lf 1711436586065690716) (lf 125355600674856)))) (node (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (lf 12282290327) (lf 140202833862875) (lf 1153061708313116862)) (node (node (lf 1252030385236402182) (lf 17046683715) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 1153027620231151792) (lf 57731273498697) (lf 3211569)) (node (node (lf 1306097770826088483) (lf 138555109113976) (lf 1306097770826088483) (lf 1306097770826088483)) (lf 1053962173398220994) (lf 59930162339885) (lf 3506535)) (node (lf 1351139265060642828) (lf 1777753) (lf 132507057856689) (lf 14362402902))) (node (node (node (lf 1188989886728839174) (lf 139650191573046) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 855787295844155546) (lf 12986944728738332016672) (lf 141303956250849)) (node (node (lf 972865490711134344) (lf 14362992726) (lf 972865490711134344) (lf 972865490711134344)) (lf 125907840344261) (lf 62129453998121) (lf 3227973)) (node (lf 56628003282983) (lf 14832738445) (lf 139104127590573) (lf 3539313)) (node (lf 7449600047) (lf 136903762026697) (lf 2040039) (lf 12483493946))) (node (node (node (lf 95117487743109) (lf 12885450816) (lf 95117487743109) (lf 95117487743109)) (lf 69823216705583) (lf 9445746397716005191840) (lf 3416479)) (node (node (lf 4228128799) (lf 15034122336) (lf 4228128799) (lf 4228128799)) (lf 1646665) (lf 136905372803273) (lf 3440973)) (node (lf 97318121824393) (lf 53331750363153) (lf 69826438291503) (lf 3391869)) (node (lf 62125695672361) (lf 14832853147) (lf 8389615723) (lf 94569274638376))) (node (node (node (lf 5435957257) (lf 647235) (lf 5435957257) (lf 5435957257)) (lf 105015911309471) (lf 130307497435301) (lf 3440927)) (node (node (lf 14966841503) (lf 131956428636256) (lf 14966841503) (lf 14966841503)) (lf 7969930299079227113608) (lf 130857723322538) (lf 3375457)) (node (lf 10994736881380318601250) (lf 121510599237829) (lf 1974385) (lf 11275395112)) (node (lf 106114751766673) (lf 139103053717709) (lf 141304224522429) (lf 138549740404776))))) (node (node (node (node (node (lf 1106053) (lf 109962706092076) (lf 1106053) (lf 1106053)) (lf 132503030800529) (lf 53332690034775) (lf 1153060608667254972)) (node (node (lf 10805715081) (lf 14362894422) (lf 10805715081) (lf 10805715081)) (lf 1581121) (lf 1062977070777794724) (lf 3162407)) (node (node (lf 6510092321) (lf 131956697071716) (lf 6510092321) (lf 6510092321)) (lf 647245) (lf 68726792478821) (lf 3514795)) (node (lf 129204227498147) (lf 14765695172) (lf 13577312605488510992432) (lf 12885426183))) (node (node (node (lf 73735) (lf 109963377180726) (lf 73735) (lf 73735)) (lf 8120705079) (lf 9371954918371161129118) (lf 141304358969569)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 565315) (lf 66527500755017) (lf 3359035)) (node (lf 95119098552483) (lf 7315497029) (lf 132507057873069) (lf 3211631)) (node (lf 8707709976289488486564) (lf 123709622509781) (lf 9445818464107210014928) (lf 15436144742))) (node (node (node (lf 110512261111941) (lf 12482895930) (lf 110512261111941) (lf 110512261111941)) (lf 139100906021037) (lf 123710025179345) (lf 9482770506746634698944)) (node (node (lf 102815008776339) (lf 15435874383) (lf 102815008776339) (lf 102815008776339)) (lf 125908377182341) (lf 132506789404873) (lf 3375433)) (node (lf 96218610196643) (lf 909391) (lf 8855504637150434525356) (lf 3252619)) (node (lf 11745452199) (lf 136904298930329) (lf 2089143) (lf 1245263))) (node (node (node (lf 647215) (lf 14228652096) (lf 647215) (lf 647215)) (lf 96114251527134608588390430) (lf 7181475939) (lf 3162383)) (node (node (lf 6375858207) (lf 16913170556) (lf 6375858207) (lf 6375858207)) (lf 57730333745221) (lf 8855486620552901755048) (lf 3277139)) (node (lf 792726454291169416) (lf 132505178579089) (lf 132507192090799) (lf 3539325)) (node (lf 91882494649641645491191848) (lf 8389369947) (lf 8523833403) (lf 13087604776)))) (node (node (node (node (lf 1204359) (lf 117659287601196) (lf 1204359) (lf 1204359)) (lf 4228309031) (lf 53332690001951) (lf 1720444884832075870)) (node (node (lf 14027071633) (lf 15435874371) (lf 14027071633) (lf 14027071633)) (lf 106115691421857) (lf 13208337187768711561254) (lf 3326247)) (node (node (lf 106113677861009) (lf 131956831289446) (lf 106113677861009) (lf 106113677861009)) (lf 1794253) (lf 62129722662989) (lf 3457381)) (node (lf 129205167055019) (lf 52232775721031) (lf 141303419363565) (lf 13422878792))) (node (node (node (lf 1122439) (lf 117659958689846) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 53332690051153) (lf 141304358772929)) (node (node (lf 88520954929289) (lf 131954818023496) (lf 88520954929289) (lf 88520954929289)) (lf 1614019) (lf 62129454227529) (lf 3506491)) (node (lf 125905692598437) (lf 14027432133) (lf 139104396091621) (lf 3342703)) (node (lf 1433647) (lf 123709622509769) (lf 9445818464106941382832) (lf 16644104312))) (node (node (node (lf 110512261243017) (lf 123157785346106) (lf 110512261243017) (lf 110512261243017)) (lf 69823350956091) (lf 141302345474257) (lf 3219847)) (node (node (lf 119857371898002) (lf 16643981391) (lf 119857371898002) (lf 119857371898002)) (lf 1630279) (lf 128108608430249) (lf 3490121)) (node (lf 127005338443943) (lf 1958095) (lf 1957999) (lf 3449251)) (node (lf 16040452263) (lf 1794139) (lf 1144050660230742198) (lf 15033630816))) (node (node (node (lf 1433745) (lf 126456722931776) (lf 1433745) (lf 1433745)) (lf 140200686117051) (lf 1876069) (lf 3293455)) (node (node (lf 12819112095) (lf 126458199326806) (lf 12819112095) (lf 12819112095)) (lf 99135754527527676485861384) (lf 7315742763) (lf 3473751)) (node (lf 1044931881915941000) (lf 132506252353681) (lf 131407411994799) (lf 3441023)) (node (lf 132503030849709) (lf 8389369933) (lf 1711436586065690716) (lf 14228455464)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (lf 1396149973036613654) (lf 105784551419033653416149022) (lf 14093884496544365527102)) (node (node (lf 10335994003) (lf 16643981379) (lf 10335994003) (lf 10335994003)) (lf 141300197728433) (lf 1908841) (lf 3522861)) (node (node (lf 1008911880453079184) (lf 136355548954736) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1794243) (lf 62129722466349) (lf 3408231)) (node (lf 1417261) (lf 12617969311018801217558) (lf 132507191877809) (lf 1736711))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 105016045559979) (lf 106389051217826615441096736) (lf 141304224686305)) (node (node (lf 87971199107208) (lf 1736783) (lf 87971199107208) (lf 87971199107208)) (lf 1459208065542299714) (lf 57731139051561) (lf 3350935)) (node (lf 1026915284114751620) (lf 15906480325) (lf 139104396091565) (lf 3457393)) (node (lf 7449468971) (lf 123709622493385) (lf 811091) (lf 11275534376))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (lf 34638576148527) (lf 141302345375905) (lf 3293443)) (node (node (lf 221197) (lf 17046683727) (lf 221197) (lf 221197)) (lf 7896134315035445444742) (lf 136904835899593) (lf 3260747)) (node (lf 1384489) (lf 62128917192781) (lf 62129856897071) (lf 3187075)) (node (lf 62125695688749) (lf 8255168603) (lf 17249018073) (lf 16644243576))) (node (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200686117039) (lf 1603340847750594628) (lf 3227927)) (node (node (lf 14966579355) (lf 139652339056726) (lf 14966579355) (lf 14966579355)) (lf 128107132035269) (lf 16040960235) (lf 3211615)) (node (lf 58827831877675) (lf 8855446076609906966672) (lf 9372026984762365821102) (lf 1245191)) (node (lf 106114751766697) (lf 123709890928845) (lf 208915598770268) (lf 126455112319016)))) (node (node (node (node (lf 11074117765) (lf 102266795671606) (lf 11074117765) (lf 11074117765)) (lf 104465886920854) (lf 123710025195679) (lf 141304359002353)) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (lf 1153027620231151776) (lf 57731273498665) (lf 3309873)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 1679437) (lf 68726792233005) (lf 3539303)) (node (lf 103915460010125) (lf 53332287348809) (lf 141303419347121) (lf 15033171975))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 103366643761306) (lf 12986944727638820388896) (lf 141303956250817)) (node (node (lf 118757994471560) (lf 15033172047) (lf 118757994471560) (lf 118757994471560)) (lf 125908377215173) (lf 66527500509225) (lf 3342661)) (node (lf 56628540153895) (lf 15906480269) (lf 130307497500845) (lf 3359091)) (node (lf 91277957943850287122169894) (lf 119311307448473) (lf 2040023) (lf 12886147136))) (node (node (node (lf 112159850864772) (lf 13087801408) (lf 112159850864772) (lf 112159850864772)) (lf 69823216705567) (lf 9445746397716005126304) (lf 3547567)) (node (node (lf 6375612447) (lf 15302557796) (lf 6375612447) (lf 6375612447)) (lf 44535120453701) (lf 136905372803241) (lf 3457357)) (node (lf 128104447402121) (lf 62127843385361) (lf 110620845065368920025317422) (lf 3416479)) (node (lf 62126769446957) (lf 122060556427418) (lf 8389615707) (lf 100066832859176))) (node (node (node (lf 5436088337) (lf 1597519) (lf 5436088337) (lf 5436088337)) (lf 140200551866543) (lf 129757943210180) (lf 3522847)) (node (node (lf 8191210140627843104918) (lf 136354475212896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8560226109437932765320) (lf 1941613) (lf 3408225)) (node (lf 96218878664867) (lf 120960776315076) (lf 62129856946225) (lf 12214255623)) (node (lf 132504104607917) (lf 1008927827197329612) (lf 139104127525053) (lf 139649252048936))))) (node (node (node (node (node (lf 1204357) (lf 11543371820) (lf 1204357) (lf 1204357)) (lf 132504104607889) (lf 69825498701915) (lf 139104060407996)) (node (node (lf 11879456905) (lf 15033172035) (lf 11879456905) (lf 11879456905)) (lf 4362592305) (lf 1892455) (lf 3211559)) (node (node (lf 106113677910169) (lf 136354743648356) (lf 106113677910169) (lf 106113677910169)) (lf 12175328519692063703106) (lf 59930565189677) (lf 3375461)) (node (lf 129205167038635) (lf 1761367) (lf 13577312605488242360368) (lf 12886007872))) (node (node (node (lf 188423) (lf 12214460470) (lf 188423) (lf 188423)) (lf 532521) (lf 9371954918370892693662) (lf 141304358969537)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 581699) (lf 66527500754985) (lf 3391803)) (node (lf 125905424130211) (lf 5167947789) (lf 139104127639781) (lf 3244399)) (node (lf 8707655931444491223180) (lf 119311441764553) (lf 9445818464107210014896) (lf 16107044871))) (node (node (node (lf 92919001391241) (lf 13893058618) (lf 92919001391241) (lf 92919001391241)) (lf 139101174472877) (lf 123709890961617) (lf 9482770504547611443392)) (node (node (lf 120407194820755) (lf 15436734566) (lf 120407194820755) (lf 120407194820755)) (lf 7822338331541218279556) (lf 132506789404841) (lf 3408201)) (node (lf 100616656707747) (lf 1712335) (lf 9298240007368015970476) (lf 3375481)) (node (lf 12819226795) (lf 136903761928345) (lf 1892567) (lf 1695896))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106115691405495) (lf 6778806307) (lf 3211535)) (node (node (lf 86441664369572614550798358) (lf 17047388286) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 99135754527527676485877828) (lf 9150666052579047833768) (lf 3359063)) (node (lf 1044931881915957412) (lf 132506252353737) (lf 140203907735783) (lf 3359103)) (node (lf 91882494649641645491159056) (lf 68725987057741) (lf 8255266875) (lf 109962437656616)))) (node (node (node (node (lf 1335431) (lf 123156845821996) (lf 1335431) (lf 1335431)) (lf 4228309015) (lf 69825498701855) (lf 1720444884832075838)) (node (node (lf 14027202705) (lf 15436636262) (lf 14027202705) (lf 14027202705)) (lf 141300197744829) (lf 13208364209916567142438) (lf 3309867)) (node (node (lf 123705863905425) (lf 136354877866086) (lf 123705863905425) (lf 123705863905425)) (lf 1925325) (lf 62129722662957) (lf 3506533)) (node (lf 837765199746654370) (lf 52232641470535) (lf 132507192107217) (lf 647175))) (node (node (node (lf 1237127) (lf 123157516910646) (lf 1237127) (lf 1237127)) (lf 1414197357364863018) (lf 53332690018385) (lf 141304224751857)) (node (node (lf 119307817394327) (lf 136352864600136) (lf 119307817394327) (lf 119307817394327)) (lf 1630403) (lf 62129454227497) (lf 3522875)) (node (lf 125905424130181) (lf 14832771277) (lf 132507057823949) (lf 3375473)) (node (lf 3288719399) (lf 123709622509721) (lf 9445818463007429755056) (lf 16912539772))) (node (node (node (lf 6198790635083801870468) (lf 125356808634426) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 69823350956087) (lf 123709890896033) (lf 3227907)) (node (node (lf 119859250970779) (lf 16644694136) (lf 119859250970779) (lf 119859250970779)) (lf 56630687899719) (lf 136905372803301) (lf 3162443)) (node (lf 127005875314855) (lf 1712209) (lf 62129856929895) (lf 3473785)) (node (lf 16040583343) (lf 6376104027) (lf 2039929) (lf 15302066276))) (node (node (node (lf 1302663) (lf 131954281152576) (lf 1302663) (lf 1302663)) (lf 106115691372719) (lf 13134568226422340206660) (lf 3326223)) (node (node (lf 14966595743) (lf 131955757547606) (lf 14966595743) (lf 14966595743)) (lf 114912455614661) (lf 7449960547) (lf 3490135)) (node (lf 1400875) (lf 8855446076609906966728) (lf 140203773485231) (lf 3473791)) (node (lf 106114751783081) (lf 123709890978005) (lf 208915598884972) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 136350985551916) (lf 873787397950718084) (lf 873787397950718084)) (lf 105015642742935) (lf 105785658223678075989245982) (lf 17114718399)) (node (node (lf 1237015) (lf 16644595832) (lf 1237015) (lf 1237015)) (lf 141300197630113) (lf 62129454243941) (lf 3522863)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 1925315) (lf 68726792429645) (lf 3424615)) (node (lf 1351139265060642858) (lf 12617996333166656798742) (lf 141303419347177) (lf 1736839))) (node (node (node (lf 40134926016521) (lf 136351656640566) (lf 40134926016521) (lf 40134926016521)) (lf 104466222637226) (lf 12986944728738600517664) (lf 141304224686273)) (node (node (lf 118757994471574) (lf 1736911) (lf 118757994471574) (lf 118757994471574)) (lf 1459221259950268482) (lf 66528037642313) (lf 3522881)) (node (lf 1368103) (lf 13758931085) (lf 132507057627309) (lf 3482023)) (node (lf 4228243495) (lf 136904298930389) (lf 203417839222866) (lf 11543969836))) (node (node (node (lf 3020038157) (lf 138550948364346) (lf 3020038157) (lf 3020038157)) (lf 34638576148511) (lf 9445746397716005191888) (lf 3326211)) (node (node (lf 761883) (lf 17047347326) (lf 761883) (lf 761883)) (lf 8486430125394151096454) (lf 136904835899561) (lf 3293515)) (node (lf 92919941079177) (lf 53331750395921) (lf 69826572574767) (lf 3219847)) (node (lf 62125695688745) (lf 104576584825608357357961242) (lf 140754200363224) (lf 16912679036))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 140200686117023) (lf 1603340847951945796) (lf 3277079)) (node (node (lf 12819095703) (lf 125359358771296) (lf 12819095703) (lf 12819095703)) (lf 128107132035209) (lf 15906726059) (lf 3277151)) (node (lf 58827831894059) (lf 6107619411) (lf 9372026984762097385646) (lf 1245319)) (node (lf 97318390276241) (lf 139103322218709) (lf 141304224653533) (lf 131952670539816)))) (node (node (node (node (lf 13221601413) (lf 105565330604086) (lf 13221601413) (lf 13221601413)) (lf 532535) (lf 123710025162911) (lf 141304359002337)) (node (node (lf 100615582834835) (lf 13422420040) (lf 100615582834835) (lf 100615582834835)) (lf 9445602264933595480224) (lf 66528037642343) (lf 3359031)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 6241787981) (lf 110016382146554406048989228) (lf 3441003)) (node (lf 130304812884133) (lf 66526963769431) (lf 132507057660081) (lf 15033491552))) (node (node (node (lf 92918464454789) (lf 12482797626) (lf 92918464454789) (lf 92918464454789)) (lf 104466155389082) (lf 123710025212121) (lf 141303956119745)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 117111478853765) (lf 132506789404901) (lf 3227975)) (node (lf 56628540137507) (lf 663631) (lf 139104127393965) (lf 3391859)) (node (lf 11879702699) (lf 136903762026649) (lf 2039991) (lf 1245251))) (node (node (node (lf 112161729912964) (lf 109964048269376) (lf 112161729912964) (lf 112161729912964)) (lf 69823216672815) (lf 9445746397715736690848) (lf 3178761)) (node (node (lf 4228112411) (lf 15436775526) (lf 4228112411) (lf 4228112411)) (lf 48933166964805) (lf 132506789159081) (lf 3342673)) (node (lf 97318121808009) (lf 62128917192721) (lf 110621361578709332567638062) (lf 3441021)) (node (lf 62125695672337) (lf 1810525) (lf 8389615675) (lf 102265856147496))) (node (node (node (lf 5436219409) (lf 1736771) (lf 5436219409) (lf 5436219409)) (lf 140200551833775) (lf 129757943210148) (lf 3359011)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 8560262138234951729288) (lf 62129722712165) (lf 3440993)) (node (lf 102816082665643) (lf 120960776315076) (lf 62129856716849) (lf 12214919222)) (node (lf 132503030833297) (lf 1135030266232520908) (lf 140754468831452) (lf 100067101294636))))) (node (node (node (node (node (lf 1335429) (lf 13892943916) (lf 1335429) (lf 1335429)) (lf 8855234388183685070992) (lf 53332690034719) (lf 2089087)) (node (node (lf 14026940553) (lf 15033983072) (lf 14026940553) (lf 14026940553)) (lf 1441187619047604256) (lf 13208364209916567371846) (lf 3227943)) (node (node (lf 123705863954585) (lf 138553766936676) (lf 123705863954585) (lf 123705863954585)) (lf 1695949) (lf 68726792478765) (lf 3391845)) (node (lf 102816082649251) (lf 52232775721043) (lf 13577312604388730732592) (lf 1105987))) (node (node (node (lf 319495) (lf 13893025846) (lf 319495) (lf 319495)) (lf 991297) (lf 9371950412022486253726) (lf 141304358904033)) (node (node (lf 7895918115861830975622) (lf 125357748158536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 680003) (lf 57731273269289) (lf 3440955)) (node (lf 125905692565667) (lf 7315628109) (lf 130307900350637) (lf 3285391)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 8892402629997261095088) (lf 16107233392))) (node (node (node (lf 110511187435657) (lf 14228602938) (lf 110511187435657) (lf 110511187435657)) (lf 138551150198956) (lf 141302345474265) (lf 3187075)) (node (node (lf 120409073868947) (lf 16107044943) (lf 120409073868947) (lf 120409073868947)) (lf 8412634141899923931268) (lf 136904835915977) (lf 3424585)) (node (lf 127004935774371) (lf 1695943) (lf 9298226494919463764140) (lf 3408249)) (node (lf 16040452267) (lf 9150593986187843240136) (lf 1892535) (lf 1736856))) (node (node (node (lf 1187975) (lf 123158187999296) (lf 1187975) (lf 1187975)) (lf 106115691405487) (lf 7181492323) (lf 3244303)) (node (node (lf 10805829787) (lf 123159664394326) (lf 10805829787) (lf 10805829787)) (lf 99135754527523827993837576) (lf 1925227) (lf 3408215)) (node (lf 1044928033423917192) (lf 123709085524113) (lf 132507192058031) (lf 3383707)) (node (lf 97318524526761) (lf 6510321741) (lf 8255135803) (lf 11274936360)))) (node (node (node (node (lf 1335443) (lf 125355869110316) (lf 1335443) (lf 1335443)) (lf 3691307031) (lf 69825364451415) (lf 1720444884831944766)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 141300197744817) (lf 13208364209366475784230) (lf 3326251)) (node (node (lf 123708011454617) (lf 138553901154406) (lf 123708011454617) (lf 123708011454617)) (lf 1794255) (lf 68727060930637) (lf 3539301)) (node (lf 1053937981860438178) (lf 12617996333166656897094) (lf 132507192107185) (lf 1105999))) (node (node (node (lf 1368199) (lf 125356540198966) (lf 1368199) (lf 1368199)) (lf 1414197357364863002) (lf 53332689952801) (lf 141304224751841)) (node (node (lf 119307280507017) (lf 138551887888456) (lf 119307280507017) (lf 119307280507017)) (lf 1613893) (lf 66527500738633) (lf 3244351)) (node (lf 125905692565637) (lf 15906513101) (lf 132507057823917) (lf 3408241)) (node (lf 4228259887) (lf 119311441666201) (lf 1007715) (lf 17046683655))) (node (node (node (lf 7379382255801213173892) (lf 126456320278586) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 69823350956079) (lf 141302345474209) (lf 3252619)) (node (node (lf 270363) (lf 16912449615) (lf 270363) (lf 270363)) (lf 98530627489893313900199942) (lf 132506789388489) (lf 3195211)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 69826572574827) (lf 3506553)) (node (lf 8781505959783715651750) (lf 6241869907) (lf 8121032793) (lf 15436284006))) (node (node (node (lf 1433735) (lf 136352327729216) (lf 1433735) (lf 1433735)) (lf 106115691372703) (lf 1603340847951945826) (lf 3490065)) (node (node (lf 10671579287) (lf 136353804124246) (lf 10671579287) (lf 10671579287)) (lf 119310502125765) (lf 7449960491) (lf 3539287)) (node (lf 32438747504683) (lf 8265082710607389065360) (lf 9372026984762366017742) (lf 3506559)) (node (lf 132503030849705) (lf 139103322218715) (lf 208915598884956) (lf 123156577386536)))) (node (node (node (node (lf 11074084997) (lf 138550008840236) (lf 11074084997) (lf 11074084997)) (lf 12819292311) (lf 123710025195735) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 16913031292) (lf 47832447049751) (lf 47832447049751)) (lf 869299194305052832) (lf 66527500755045) (lf 3178801)) (node (node (lf 2886000675) (lf 139654083887216) (lf 2886000675) (lf 2886000675)) (lf 1925339) (lf 68726792429613) (lf 3457383)) (node (lf 1351139264859291660) (lf 999917878962077846) (lf 132507057856721) (lf 14362001415))) (node (node (node (lf 1188972292932182022) (lf 138550679928886) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 104466222637210) (lf 12986944728738600452128) (lf 141304224555201)) (node (node (lf 118757524684936) (lf 14362001487) (lf 118757524684936) (lf 118757524684936)) (lf 117111747322053) (lf 66528037642281) (lf 3547567)) (node (lf 56627600613411) (lf 15906611405) (lf 139104127590605) (lf 3506545)) (node (lf 7449468967) (lf 123709622493337) (lf 2089209) (lf 12215058486))) (node (node (node (lf 5167751181) (lf 139650460008506) (lf 5167751181) (lf 5167751181)) (lf 69823216705591) (lf 8302034753247350751392) (lf 3350935)) (node (node (lf 1302559) (lf 14363033686) (lf 1302559) (lf 1302559)) (lf 8486466157489704943750) (lf 128108474212521) (lf 3342667)) (node (lf 128104447402149) (lf 62128917192777) (lf 69826438324327) (lf 3375485)) (node (lf 26941055115281) (lf 14967087323) (lf 8523849851) (lf 17046896766))) (node (node (node (lf 5435957261) (lf 13423370312) (lf 5435957261) (lf 5435957261)) (lf 105015911309487) (lf 130307766132901) (lf 3326231)) (node (node (lf 14966579351) (lf 126458870415456) (lf 14966579351) (lf 14966579351)) (lf 8560262142083443769540) (lf 16040943787) (lf 3318163)) (node (lf 10994736874783114616866) (lf 1522266157846519874) (lf 9372022478413690945710) (lf 11274616839)) (node (lf 132503030833321) (lf 139103322218701) (lf 141304224653501) (lf 136350717116456)))) (node (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 450601) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 118207768879251) (lf 13893173320) (lf 118207768879251) (lf 118207768879251)) (lf 1153027620231053472) (lf 62129454243913) (lf 3473719)) (node (lf 11476983971) (lf 7315529805) (lf 132507057873125) (lf 3539307)) (node (lf 130304812884109) (lf 66526426882121) (lf 141303419314385) (lf 15301927012))) (node (node (node (lf 92919001325701) (lf 13087752250) (lf 92919001325701) (lf 92919001325701)) (lf 106115557187757) (lf 123710025212113) (lf 141303419248833)) (node (node (lf 3959676955) (lf 15301640271) (lf 3959676955) (lf 3959676955)) (lf 125907571875973) (lf 136904835916005) (lf 3293511)) (node (lf 56628540203047) (lf 647239) (lf 9298240007368016167116) (lf 3424627)) (node (lf 11879702695) (lf 136904298930377) (lf 2089191) (lf 1597592))) (node (node (node (lf 647185) (lf 12885549120) (lf 647185) (lf 647185)) (lf 69823216672799) (lf 9445746396616225063072) (lf 3211529)) (node (node (lf 6375596059) (lf 16107864176) (lf 6375596059) (lf 6375596059)) (lf 48933703852101) (lf 136904835670185) (lf 3195219)) (node (lf 128104984289445) (lf 101553901283135817486237712) (lf 132507192090855) (lf 3473789)) (node (lf 62125695639569) (lf 68725987057755) (lf 8523833451) (lf 105564391079976))) (node (node (node (lf 82209907429036952849055752) (lf 1736899) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 9371810785588751483038) (lf 127558718357668) (lf 3391779)) (node (node (lf 6509830175) (lf 139653010145376) (lf 6509830175) (lf 6509830175)) (lf 8560262142083443769480) (lf 68727060930667) (lf 3473761)) (node (lf 129204361732267) (lf 14765719765) (lf 62129722499121) (lf 12482723847)) (node (lf 106114751733905) (lf 1135028616763703500) (lf 140754468831420) (lf 102266124582956))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4a2bbc34b0aed0b5615682d4958f0d241a28ac6959f09c4314829e959b154423084888d6309c4315829e8cd319a403242618d620982565c14b039d2b26352875b0ed12b1e22b88bc896f12c425b89028d5b1adc35646a38ece1a8a562c4a30ba1255e3b3895683d707f40f580729587060411a4ac18136024a367c3050ab61b3c3aa8722957f1d943a24abd808a02ea55dc3370672069a55cc2290f652ade0398ab5805a00bc10d4a77908a29da559c04b01752ac60c28234955f24dc2f54aad865a0cdc2d44aab893a1742554c52f09052a9e208840f12ed2a9609a8168954718a42b285a4954310c416d838e953f14bc0958482953b01ac034828095370d241a2845c8e4f175c2f746b18d620192334c7270cd12a661968372952f095c4254a9585960bea549c3d9046d2a46425885708122122547c5350b511d6611087b685930aac16446598cb21d62546c09d01652a2e24e84b511512a26198832d05ed2a1e137826d00e52a1611082290fb52a0e54184bb09461fca541c7e5094a22a24d4c1ff13512a0605280b894ff1b943a24a7d808a023a53dc34b068a16aa53cc201053d29de3c0807294eb080c539c04902d129c610a816894df0dd4201838e94db175c30746b98e861ae2535c221103929a625485d094cf012c0b447498e921d2c39846618e861982532c3c509be012c1804a638a6217f2530c1f30531297e4a2875694bb0ce402d4a5b89b618b42ea4a59844e21ca52bc5dd14ab0fa42f746d78dae0c12529c3f107b529461ac82e8949f1c2c2374a4d878a137c02582fc949713641df85d4949317b4523c96d0b0d2916166848a948707e40f48072926307844988064938717ac385c9c30e15290628485ec8ccb19940324a3f840224ba51ec2cd147711842434a39844e246a51bc249053d28d61c182af05cd28ce04f80929463174438389f8945f16cc2374a2d897a11f2515c35708751b463688304945304ac23e4a27848a18c43014a25898211f2511c24903a20a5a510c2010b59287e05581628da713742d64651860a19443694a1d8386047c0c84a05898228124acc10712b1286e30789df0bdd286623785af0bd9285e1f883828dcb1d9c3724a1584ca08da509c10b03fe0a7a358c6690e4e1ac2508c4a90a12174449b85ec941f1354096816681db03b4044c08900e52836160837a941704b4161847e941314842d14a078c7e043c22f495d92ba1a8a502c12508f9280e0f780729403147c23d49ff80820af417e49fd840a07c403946cd86d61172323c6470d9a0c124fdc551081218424fcc46108dd27de1ae858693eb175c2f644ed89d213b4236407985ce01e417249f38bc608b20e0c1cb038205a2229c0e908a527a60be89e893e307240b449ef857611ea4f6c5510b0127ae367830493d309dc11a49e790d214ac436426984ce09a24f2c4090c1d278e0a482770435278626f89d893bf1d943ab49dd84e609d4039497d82d2046c0b5471192fa1c424edc1f7025605aa4ecc3c50ba9275e092816693ab00c44df49d38a7211f24e8c52b08f9273e27d83dd0bf9273619983310bf9272e2b48072932b0f0c4ca42b993560bf417f82b906e5196632c89c98e8e17424e3c5d70a2e17b24e2c5dd0bdd26fe2dc85bb05ad267e4df899e88a7114c089469183321a442f649c38e6a1d7a4e0c2bb08fd26fe17f82fd056e0dca4dec14502c526ee230849708e126e600a89b785560ab417e49b58342068c19d805a84d309a403949b3829226ba4d8c145043526be136821a935b07b40a4816893570d141a382fe926b0f144c946918ebe1cd43484707926a1c1a4d4c1ed00e5269e39789a58eb61c1a4d1c16b02d2046c09949a18a6617fa4cfc2ff05fa0cac164499d933a07cc0fb886c933b20041008812933714e42ff4999877602da43fc87f0029265e1b282fe932b18bc2ea49938c6217524c8c3c5077623824c7c3bb05f91c263a58708907f20fc3c08014931b1874433498b840216924c4c7df021e1fba4c3c20102d1261646c88e50c4623824c1c2010b552606305897f8eca1be24bec7670e5925ee12b860e92f3154c2a6897780ca0c1433287550d9d25d6157838092e70ed44b8c3f506fd1c06381870092df10d437dc7590eb61bea4b6c94b0e5d1c563b2872c8d431d2c38a465b8cb61a824b5c7050ecb1d9c3b249698e2a1d2c3b549678e961d224b2c48912c725143a249618ed61ba63a586e892bf03c41ed473b8b6a17bc39d895d8ece1d5a4adc22710b925660868072927f09c449f49578e7616d24aac10500e51b061008105053d19b6360865780ca195c336495387d210d24a8c11f02a124fe13a820100e6011449f494f8a5e11f24a6c1a9034e04740c8494b8eb61d624a4c36b08b5251e38289458ece1c4234ec7670d39193e268820302d6021c2d6464d8002193c32649438e6a1c2a35ac65b0d6925060858045016524fe0b4816b0236054249ec36b040616aa49dc3050dae195600086570ca924e62ee85ec926f1d6449ac75b0e8d24ce11088229263198c3a986968c97019433286498c961924000492f898a05340b44315862a0052496c13f0aa61222495c35307ce10ea494c3e1080610d2493c927073a0e84451492791ce0e7c4524925873a1f22491c2bb06f524864908901093a240a490c4a9092e242a48fc21d1069) (q (ReplayFast.packedGroup 6 0x25cc423483f908a0fc441f4b4b8662120a5a4c6db0e312bb65768b2e968f0ef43dc483f87f220fa4e8c4d113a12d161dd83809687032c11e4b418d2a1d7259fc2250dc12cf60e1811f031d280e1018a0295e30b3c35e86d08cdb122424381390cda0b3a34fc6d50d3d2a3e2828af086c70dd449d41fd83fa0d8c5474b3b8c162ce638a8580966f293c2f54b3593ea25b64b6858296672cac28b8b3192861d7c2f64b2f8812182a596c5ed12da1602594c47b08fa007c162830d06c22ca2595c51708dd260628881d9149125e64c0843084ab161c2c1835d06a625e2129c25504a6194a594c5ad0b4607c42bb4b278b66122a592c6d108ca193257dc6b716262bec4bb472184ae183228ec51d060a1c82591c7a5111e25da590c33d068210c258fc46508dd25261248a870c1e10044a44b1d91a2004c00480110e652c6e200860e8eab22d43aa4b178a5617f24a8cb1712a12c66299853d16292c5e2958537162b23240098009002200524a8c903118214c4009800912a12c4e12f825d0cc92c46080843a961f187c31b88fe931b26344394b0d867a0d0c2c24b0b867a0d0421c4b098c6e18d447c4b07960a21cc30d886c960b187c31a8916960714e430240db81b2036c3074b0186860d043054aff854e0aa44ab4aef8bc610345774afd8bc6096457dc5550c191b863f486e095f31db436a848695ef1a543b546e18012004c00886e095d309145744af588022bce2a8860a89fb13f4578c46308dd2bbe12d860e95db1c542c14aeb8a4a18123aac0090ea92ba6150829b04de290a49fc861127d2b9e2db85bd10712b9612782510ca52b8e230849b08dd2b864d286c495bf178c12589e495bb13cc2b84adb904e004c00480110e2d2b664d3858295af178c4f244bf897e11f256ac5e315412b4e305896192c20e3a55bc359069e267a550c5510c190b4632986bd05a127ae230848a907f002441f49d581e203e41ed49bf848a14cc3014891801222424cfc405081a25da337c17108d219ba0ebc1d700aa06624a8c0110dd924fe009801100121c0a44dc5e5045913be27780650e52156a44bc4ef00021a340bb48958eca183241fc013002220fa3aac0130ea91bd637a84129123004c008871c911b18c431788668c9705bc32548898b7216ec475420780d2081a443c0ef012202a2441c1f503ce2ada0c0c18102460514090487f813a1e2405989e3008a01ca43bc265047e21ec14b81e91486028443b487b83e60a5a43bc21b0b8e08d40c0814e90b72ac400847e38fc622f2410c89f074222f23f1c39d11711efe3e0839f0f911eb61cb85c505a9011e0238369011d1e563c88abb034e0cd41c14791866e0ccc1c1403d807a023a32ac40508121b5c328867d0caa11944ab47898136030c0494767817602cc1d480a88eb7031c189475580221d023a9c01d00b50ae615c899e8e9709cc49f4743868e275200ac7a700291cd63ce87348e671eb4399471f8eea1c7a38ec7ab0e391c5e3be87168e071e1438147418f2a21fa37bc7990ded1bc63d186f08ddb1e7c37646e38f621b8a370c7790dc11b7e3c586de86331e4418c46b38f1e1aca156c03105591cfe1a389be8e7b00bc4a842d7868e0b5a169c34705a50b561a382d485a30cfc16842cf867e0b3a168c2a505a10b3e15282ce86331e2418c401380260c62004c009063100460088318802b224400a4735910e0052399c89700291c7e3df80148e3b225400a471790420052381c85b00291bde44180148de3223400a46ed91120052371c89b00291b863f180148dbf21dc00a46b390f60052189c31300290ab6156801486130c2400a42ab85560052347c6b30d1d1a2e359868a8cef1acc33b43058dee0c12032c6f700c9000637b80008d7f1bdc35f43778e860dda343c7430d0d19ce3a186728d7b1d0c35e467b8eaa19ea35bc75513d5198e3a986628d071d4c34141bb8d6e06ea08cc6b70231039635b80e48d271adc34946958e961a52363c74b0d8d1a063ad86808cd71d6c33546a58eb61a9203fc70300fd1b6e38186ec8d971c0c36546798e6a19e236cc7350e651b5639a87168d931cd436443d58ece0f52337c7670cdd16d63a085b48d2b1cfc2da46818e7a16d2278c71d09e119fe38f84f087ab1bc41ea43778dc20dda33ec6e306ed19ee36f837686531b6419446798db60ca2182c6d5060906ee34a81ba82331a0408c466f8cfa0462335c67f0231039633d80e48ccf19e4072407f8cde01fa032c66b00c9198e33180648ca7199c03240018ca600024dbc39b1541267e4db899e8d9f0d0c3674ad1873a17424eac2ad13a929d626e8a7493ff0eec4ff49db892e27e2229c08b08a5050626889da8133009c0a04025804a02621bbc2a706ed15761a1855c86bf0cf41af455b8686156a20ac3410829104e1a08412856b0a8c15a42b385460aca01cc023007100de011803685a300a416842cf80520b3a54cc3451531292e31c8a4a81db0d2407649bf855a26fa162c2ab058901460158050809b00ac026404f8056013a1b8c34506e10dbe1a2836e86e70d141b9436d868a0db2053c02d014d02a601680a892a3070c4a8414f805e053a2b8c34b0ae10546017815088470d2421142c785560b1a2b7c34b0add15ce1a585728aeb0d2c2ba44278692109a210c349084110961a4842485af0ab416b42d3855a) (ReplayFast.packedGroup 6 0x172414a885317722524425822110361ee455185d10e9e1c0402980fd086a170c5484053852a214c5d3883b17722524425822110361ee455185d10e8a1b943b28b770e9a1b64422878100a62a540e8820103e607b442887ff00e614342c383570142210402580b2952b212414a8853174e20ec5dc89491096088440d87b9154617443a787010e8e26943a286e51396215414b829f048a187c31a87ff15222144218850d06ae11bc4ed8475069a21042d9884f055e012c1c784cb1529014e424829510a62e9c41d8bb91292212c110881b0f722a8c2e887450dca1d943a887470e9e1c045bb89a50d26272c42a81ff14260a5c30f8635048a215c54888510ffe10c4286834d08de29f42d78053165e15f40cc4b77974e20ec5dc894910960a54429822110361ee455188450f02092454382710216011442b8b7710922a444f285b1072202540594b77814a02ca551c29510a60e841ce8841108e2ec442449cb9292212c5dc8ba710760a5442983e916ee1ee44e582011545272e14a88531292212c3dc8b7707d22ee44e58aa390a214245df85f293972ee45d3883b052a214c4a4884b0f722ddc1f489cb09ba21041d085d10e8e252c2f785d710ae08842e1881a93970a544298aa307d2272c5dfc75d12ce2efc5ca49cb908a1e042f985ef09f6175c42b86290e96169450986c113952efe14a885315a2174442483a110822ec44234aa387d20a5442984c515461d744b38ad1044221242e4881a96ef0a544298bb9174e20ec25784970952210442788510f72080414a8853009624bc5ca4aa38be617bc27d85d71546215a4a4cbb9174e20ec14a88530442206c3dc810f178221545df8bbd129212bc24b84a91082213c428804b125d25260878bbf15662522527ca4f138d25260878bbf177a252414a88530f0221041cf8849014a1eb44d980b9083a011453b49498d62215c2eb829510a621143c08a110ba221443a287470c7e1d944a5829f16ee25225e0cba710760a5442987b90442206c5dc8bc10c6e043c4228781177a0a7c55e8a8697831ee45dfc3b7108d2ef6422878103fe07b40398bbb814202d25d1c3e317452ee63ee82950452214a5dbc3e1080a10c25dac471055e0df25d9c93713e91c1e383846e9763012c1dd80a5016d2ebe05080b8975b02ec07480b6975706bc21d843500fa038c3294ba9836206b42444ba7852a089c4294ba180960bfa5cdc4bd08f52e56110881a971b258c2464b7d83ee16925bcc5d90a0e17b25a9c0fd053d2d4600b804e968f1c2c4fa4a1b8c7a175234fc69f091525e6307897f08690a562de881b16a62e6c5bc8b510b7a206c5a388550bae17ac3ab8765174e1ee44bc884100960f1405d897910821ee44f0863b10a22d1c42a85d71436212c02584df108a1e040858295020a01cc0b4814b109e15445978baa96f32d445a388550b6e215c2eb85ef0f7225e442083c50b6e16f440d87570eca2de45d34b5196fa286e4bc88410f72137c1e28a1a92f31ee45d087dd12f2212c1e18a1b0b6e2e5250dc5bd1036175431e8ba692f32ea42dd8b5109aa10a45a3885510920e6c4238a1b10a216dc1ab83e910ae2a442eb897896a32d1c42a884d171a2d442848851175a211c50dc4290b7a206c5a38a1b10a92d4642685bd103610a45a3885516a221445d6884714370ef42ea85b70c760fa442b8a911076175c1268a1a93bf277c5364bad8b7a206c1d885d50c762e9a5a8cb51175716ec4244b5186ae126423082cd16a22e6a5c6c4db10a216ec4248b8d17352e9e10e883a973716dc42b4ae188da2b8417245db8bb629bc5cd85ee96f3215c5a388550bae2e9c3058bab0baa136c26a8b7910a12eae31e85bb15212e9e5d385d50c7621442a88ba98b72213a5cac4db10a2215c2dd8b9510912e9e26484db109e15444284a558bae29525d2c3df1747176c2f743e587ca143c2f94ba18b7a087c40d4b9f849203f414b49698aa225a25cec94509192e6e4a586e69733102c2018976948f07645234b9787ba0dfa4fcc50913f1291e52385f2972b124c5a38855099213544278a5f10992e4e1ba840f0aa20b345694b9189fe17642f64b8f8aaa153c4bb496f92de17ba37dc6fb0bdd2e365a388550a12124c26484df109e21042308357059a2d425c5c4d5025605925c4c357093e27b25c3c1350919292628484ab14912e164ef89f492d32a844b4848c94bf142451e8a5f13e92e0e24f82cd0aa62d6a5c0c49f059a0ba25bfc5eb0df610c25bec84b168e0fa442a46738ce600925bdc4950aa228ea566c495159928f62a88a3c96f314244264b7787ba17ba557c5af155e17425bac55116692d265a4839496e70d5c21c4b6f954216bc2434b47968e2dbc41d4b71859a12325b7c5bd043a206a5b5c5df16d52db62a88aa10c22177c4cf4b6b8bc225da5b4c38f16cf16cc2434b658702006405b4b6387e20dfa5b0c5e10c152d7e15e838093b313644ec4b5d859a121a5adc7110b092d66286858296af0fc43004b55881210c25a8c55113da1c46388848692f315444bc4b4d890e1c6435086db0ed60e3c2d88b2e968f16e44278b4d0b7616dc54888570b7a206c4248b4710962d445a9c21f0fb92d4624984d509b6137c4268851108211842a882cd0736121c38c86a10db61dac1ca820d13f52d3e0ff82a0968f264c5a38846969b))) (q (ReplayFast.packedGroup 6 0xd0c5c74b9386822e62553c341154d267e1a0899e95e30d0457849f9894227e21b1c5e117250a9e15383629647231c5914a3d892a28f2021c4d700852e6e2de8bc096332fd45ea4b0f8a562e6a4dfc52916312636587898c912318d44df4753919a224216bc3350ea500c601882d685ab00c416a4853852a214a573c1c5039a13e2507c11f029d022e2db808b11c906fe01f8a0f02d606fc0a84a4b922e2fdc515c4db0ba9114e1de8a2a811716dc61d85b708a61fec04587d7145700142dd85bd007e2d9439fcbad0151114e2db8453121216e44888461011616ec4798ae70276126c61d8381055e0af423888b10e0a0b34362c94513d5114e04585b7058630ec1c0408381060142045c5b715ce30f4045891709b62f841de85d5043a2fda15cc04b01760bfc22980b6811716dc3eb8579187a16dc52588ff0f621cfc2dd88f30b72244446a83bd07020dfc15783dd011622c460582cd0736135462086c50d8e252c37e8a2b123a30dc2f9408b89be012c05d82b901160bfa515c4d513260aec43988b102060e6c5154c438a5217fa620c357093e0b9261dc3bd0fad18e626d86390ba9292e5258ae7076a16dc61d8c3f843e1fea61dc5b71875303615d8380949716dc4848a4b076a302a525c5b712e624742dc891108c20ed452589170a1212546064c3d8b6e1fec10f8ae69877135450d8873043a2b9a61cc21d10e530de27d851108fa04ac40c4c3586560dc2619c461093211ba077c23d01de2d0a618c39b185f17244774c2d893e0b345b3c6e5128a2d9c1c94c2b83fe2f0a614c53903512efe2e48bbe95e310242028af0984f0aec26b847a984b0b0c2404c2384922b5a4f6c9ad029207b4611801702c9269e2868c21134e27b2169c03105a5308e035804f135930862868be294c309145304c1f843e20ba60ec49f0aa22a524f5c49913d516460a684910b2205925eec2c707052f6e1ac8438948b12642308a44979f083c24541c983922f6a5a8c2b11275072e20489e50b620e3a0e4c4db0b6e0a1431d82010baa16e42de81c9039616942d5832f06de01ac5ee41cb979e16b460e806b03962d4260ec577061a0dbc5eec08717b92f3e279858d0aee2f3c0358b5183822d440b24c1b8bae182a60cc5a50b560cbc045836e839308040e4816502d2005c027806b127a0dac2bb84f30b5907261008bcf08a20dac14f81c902a2001c027897c982f118409e8171091619ae3358712982b0e4c2dac6db0b6913c62a6817309e11a7e34f82128e231c442c04c1398261f2a5efcbdf0f6d304e1da87c6982317745984c0f8d962e02606c38106fe0abc1ee846d0e1617ca605c38106fe0cc41634b318a122cc45f34c0982ca005c0b44c07825205aa593cb270725301628889f4977f02445df428589be0a143e583bf14362f6e3dd8bd9843a1dd62de87b6850b16f43db821d0f762f643e887750f9a16dc3eb82850b761f245ed86310faa175c2848aed0b721f3a576c4950aa22bb25ecc4df0b7a1edc10e87bb0c762f62601c609086d300608b80989793093c2ac860c8eeb1dd426f85bd0e7e1edc10e87bb0f8e0ee45e485d48087010c5ffc12d02d52ff612b8ad697f7142459a4b478a122d1c5f34bf997f218ec318891497f321b4316887097ef2f5c439862110d92fd631c863d10d92fce485863b10d52fc6432863b11d92f2626f82bb13de248c17e82f7066e01245e44bef90c618c44714bed84ae2b52446c88d11f92fae015802f02d12fa61328298850b0a145f0c5b70fad0a1626f8bdb0b7a1edc5f087d50bae1f1c1dc85b90b761f3c3e48be90ed20a143e58a1b17bd0a164f28b2f050a15443dd863b0fa12fa63e385b90f9e0ee426f87750e7e2f6c2de87b717c21f544d2821d0f7618ec3e88be70f9a0aec4f782f705fa0cbc0438bc897cf14245f14be596261994206860e97c7118424a846e97c318c45efc21d0f752f760b4857f92fa05422bec3dd01fa10d22bdc5d7081215fc597857d0af62dfa2bfc7690ede252c38085eb0afe10c25e8c5090bae2f425edc4df17b317541dc87c697af189431d891697ab219c31d88f897a7218c31d88de97a32f2c2f54bcf8b5a16ac0e58bcd89e615da5e5c5510eae2514230849509112f2650d863b06e52f1e26f8bc5809605aa5e1c04902d52f062e185c9123610244774bbf81de029a0bac6d102ea194a5dec75f0db21d5c3b284950aa227b4216860a9773061c09048958bae15444fa8b350eae0a1444a4b7796ee1f7c10e87da96ef08945a6c21f10392c960818ad38bae2a8e1f4896e952b0b341cd8409169a16bc2d98ad2952318d44c149cb919a149429b88908113039c0444949919a14c4290889090ab176428185ec907b0f8420284348f0302943d6477f86ae10c2029cbb9174e20ec3dc89491096014c423829510a6088440d8aa30f022524425884707ce0f841ee89cb10aa2e9c41d829510a61dfc41e88431522214431a8a951083118c5924781852a214c257849710821e044274a958ba21d1c4d2846f09f617f2548c29510a61dfc41e8843095217443a389a509fa1b44326846508e228fe157838292ab15442444781829a21143c084cb00960eec4d6816903fe25545de47ff813a2662029cbb9174e20ec14a88530442206c3dc8053095e125c2548841109e21440258a3e80a70a5442982211036) (q (ReplayFast.packedGroup 6 0x1f8c41382dd011615443a2876510c2093430685af0fd226543e247e985ba0d24466808b0aa21d144a287e90926137c63484868fc70d24532459b848618121a4c34918e50d2e1668c4086930d241a588d504e231c22a4c35d16210d2e1a482490e8a1d9416e854911720d2c4228ad50b8a23121a5c34b069115262a487c5068e23222a4c34904921d143b288bd15ae21141a5c26518e10d263e2834911aa1d141a388d118e217242e388b9118a208416e8551093a1d944a286e5117a1f8c2048b2f0b5e16c42448391026a025410d4349868e23441a4834b18c50d1e1a388d5060e23342e18c70868f22d463d886105ba15e418386070bd2254432087c5021e152421488cd076e0d14563889f07ba12d4393875d12ce321a1a2c7e9068e0d1426b8c7c8a930b7418388cd1182175c3f482211422166c41388c50b92152426588b9073e227a4a8c8b512a222e45cf8c6692a30c1c46685d705ba2a444a888c5177e28444604bbf8fd213042a48827173f0c1c636495195220b7418388cd12a22aaa548c385060e233463d8a9110c125464a8889f05ba15442eb834506921d143a3876512962cbc45e83b308aa2cfe1ee872692a30b742a88307119a12742eb839f059a2aac3a289450eca30b42468aa1012a04d410882490436209a2cdcb4705b90c1e18385b711a90c1e2dc88c50f8a31ec430859b117a18f4183459b98ea1fa416e8c1d116a227c1de84df0b351fa64a887e88a9325443f4814d0a91076e0ed8511166929ee166838e94cb16f446649ab8a1e0fac2f9495193562e7a464c8d1104318dc6378a7a900f2efc10d462d8b622bca188c7c5060f0f0c53d42dd919220841a5834505ba0c1c430863b0b46136c4d587e8861f02541ca4307904223241878311060e18b426d8b3e8c5b2544460882105ba23241878311068a0c1c1a585a70b4618b431088d111aa1f1459f821d03ee209c4038c650a2e271c462875d08c21c242398c33055e299444f4951919220841a5834505ba13344a885a298df0edc45a4c65829a3202410c8c910420b741a2834b18ca169a634c2cd113d31966328c7911993196466820118e5208663288cd05ba23241a2834b10c22e7c3f484c509ba080446285a90c5218fc31a88d5117a208446887471757252c52a4b9f84522332562c40913ca2e7c21a4a9b87ea0d141a48455076e1f124dfc94b07d217aa16ec9bf119a08a416e47e38b921f8a548c3990fc61f1453dc10f153526fe16e89ab8b7a31ba2c8c5b911890b7646487e90b220b7446681f709b629ec4a8c63b15210b764648591061e26fc5d587e905ba31c429788c109f6320446289510bda174e3ae870913b50b7646485910a5e230418789bf17561fa40fb84fb068a0d2c09a85d30b56124c26284dd118a227c63889510bda11843ab875d128a1c244b389eb08da0b742e849518bae170c46a45d3919216543f485910a5e23042e98221104e053446284970ba2089c4d5863f10c1174e3a3894b1192164418789bf175613ec2e989f511a9174e3148c728b231fa446485d312a22334562859118e526ae1cc8c6918ed166e02589aa8b230c4418386350a8e18a446a863511a218fc2ca859b09f60d1c1a289f50eba259c3e28c7700960bec23c859098ef208411088c5029a209a2c8c63f0f8a0d1c0b5804b104208844628591104d2b164a888cd0ba604d427d88c9068a0d2c5628861040231dc2d588c10926131426e88c5113e11844ed8705128a122c1668c6b844222e4633c5c9104d2b16632895191920d141a584db12a231fc468495186220c1c2f48547152218ec63b45d391920c44183895111a2151c2688c81118a13ec1a3834518d6174c4308ac50c7618a431f8479119a23544fa875d12ce208463382fa8ba731ac2cd84d1044e23342e9816508f20e0445a4c6b98ee21846358c6498fb0aec17b4c6b98ee2a4663e886092a32324187831112a22a446418c6b104d320e5488c8310c12a4664088c508c213ec1a2834b1522124c26e84db113e233423789a50e8e321e11088270b9222e4642c39f0ba131ee63d8c838b7a3192640c4c50a9131fe548886118fe31f44664c7f868a0d2c5488c7298fb16f463dc21d104d31e611487e898ef13441008a7a958b13ec2ca86290c7e18ec46a88cd13ea1d744b38821138222d2410c89f10422b1263ac5bb117131ce113886098e308844134c6f843e209a636c221119931ae10e886098d326ac633c04b0f89319611388cc98c7187c30c4c6183b62b662868c21092a2b6225bc7f5096e244a628cc5117c5317e542821f1069317648289130a12246262dc5d713c93166433886d10ba21cc60e886a8973316425684b9114d316648184b31155315e284847498ab17fc19b860094a3246c47d8627122500d601a8a5098a70fc41fc8ada83ab077c0ea899e98a3154456c4c4f8b560cbc2d24c4d926e271a348c5170d21312e4b385d09893183c0dc860a988f01943944c4584ce062c11a4c3d8786175261dc51f08f930de0be81a097ef13d411a4be18a422b6a5eac5210bfd2f0605287d4975714d42918b1c8c730f0c31c4b9987e217f232acaff0ca921fe005887e95e30a945784549868e0d2c24845418a820c342a446558682195257dcb0115f509565868254965318fc5944b0b96162eaa5a8c2a316a12ade1a08ab6971f) (ReplayFast.packedGroup 6 0x35c43785c70f0a0c3c127886b0b9200c44328409073a039442e804b10c6325443484970ba21d1437287651906025404e80a10722072c2d88af310d9039625182cd04a1035e2e3830f049e17240188113044e1eac48688ef11c2035c456804b01ca027405082190396244c2a88b5f0e3a07d463088148397012c4dc40e58096266206bc7a91126232c1048c310396039406b88529373137443b89ff1371326601f8c0a82271724018830f049e089c486890511de23846358113115a325e0258c9482271eac3d48893119608246188c1d039603944898853012a134429589d108f6049415588450f1202dc0228112992b0aec26b82fc991b21dc0b449d7805602da15fc7ab120a135c17e89d7057d31ce1ca82cd114126e64be89b884a309442e84b49844e241206bc09501ad280e11388ee84a309443a2430f8b7a280a128c6e5061e0942595ca4507360b345a44ae5822e191a56fcc1d11ad2a964058803183a204a53fc09d012528e607083909407278c501886e946b118424d8b2a93fb0aec26782f693c7089c4fe49dd97561da24bcc6950d4d093e1278c8d12f1196632c85ee92f3093c439ca3910e507d6091816303ce07d4039489f922e308440c483d89aa136c47a8a3d11f1093e2de824e8d93307446f46758292058a127c24f0ce3219c334c22711f5191e3248685013109463b28250849f093c323840918e62192323c24f10de171c43583990c8e0254052886510c60eec53f885c8c8f093c43785c710d60e64639886510c60eec42e84a3059a32542e8874504a31b944a2838f0b6216cc307889f0915093e2e38399044e232c44987a9121a23844c883a9115a322c127809501cb0b3420483950dd21dac072424f91c20ea464584090732093c5928918849f23841d48c8b0b8e24344c888ad0f52224c46589dd073208240e580d710a5072e0818409059a178c1258adf12f21dc43b7876d07ce0f8435a86ad0db61c0436a8287045e0e541c786bf017e16cc12740d78206102416687a9119608244f181cb0ee21dbc3b686b50d961b6c38086d5072a29bc1c786bf086a10e418885b307ba0d3406b828704a22b9206bcc1d12260b343d587a91126232c0a9820903a2093c06b8073008a19a42a585570c8d19a61668a95091e124c552424f804a19c433a86b70cd2155c0d6848e8397278c60e891308120b343d587a91126232c0a9820901ca072c1248251049e26c410d8135004a19d433480750d7e01cc37c8789128a1c744f58905025a27420e5c103183a244c20482cd1126232c30786110396177c2f0854b0dde1bac37286b50d921be414386bf086a10e418881d107ba0d34323c6470cba20f424984990b4e14ac482483d806e28d2072c10308120b341ca86ef0dca1be441e86bf086a0c440728251192d039630786110bbe15644bb80d501c9325e127897716d6155c5974a7f89460b342e88a7f072932562518c4a91ab2ad446a821a9897312c3b549dd99122772649c3bd10c532461de88d8991f0d3c2184c8d877a2392645c8ef077a235a507c1c3141d2b963398ae49913089c5014aa382062a8a643c60d0c22175c20488f097b71d142e84a0384521f7a35fc10117b51a2635f868885a30cfc16842c586622c3c29582c5003e28b24eeca03077a218c1de89dc8d9f3124367860a9907012c05b4c81844e21aa63fc227103931f611387ba98f70b9c03c803698f300fc0b14c77844e1f7a63ac3f915d1266e122899a95d300240098ae898e70ea44314c71814a02d2637c14d0435317e62f87f698db054c62f4c6b85860e02097c2c3025e1202634c10b020a01ca633c4210c312df62628b7c8a6b205429a85230ea53196296851f0ea5318e09681250e39274e09589d2977f20d45cfc21d10dd14ee29d85270ea52c461d885d495d3004438f4ac7843a20a254dc0b50176028c548c04500e52a1e310862311f11bb6004801100261bb2394c2430bfd0006000872894cb02342d24a43844a21ba4ebc14513ad25b64b685ec940721bc4fec2250fed27ee4a5872693bb08943f549a98a521d4a4acc52509010bbe1bf82ef070525461fc88c8929f253c48184af1155253e25a84a9114d23560a4807291a3231423f48cd8012004400986f69193004400480130e6912ee25d84b1114d0d7e1af8430918b0b0c16083191183004400982aa917b0b0429d84829173180462a83f10ea522d615e837c913f04d4441c249043521fe095894e85bb0b744d4408985ba022243bc2dd1405218616e8ae880130b74004401185ba004242dc2dd10b5211616e887e904f0b74521482185ba220a009c2dd00251fa616e88768fc70b7454347c585ba27720f5c2dd03d51d2e16e89fc8c5f0b744ac426985ba09a22c8c2dd0e9501ce16e8072868f0fc41fc8752868b021c0468168863b0e9449142bf857e0aaa188c435063a10e2183c90d09b6242a16ec8b5060e23341a388d105ba164431b8c7285bb0c1c4668c6b0f8a0c1c46682dd117a0c441ce8a6911820d1431747c5860e233416e831107321f141dd862f913e12d42e84591868e2a6c4684349934a3082188c349119a16441a488cd18ea0d24466808b05ba0c4445e87e3104e15443a28765068e234459789fb183a16bc126889f0fd2218449a87c486230d24466834711a218bc188834711a20d2446685bb1172)))) (q (q (ReplayFast.packedGroup 6 0x1eac41088530f0227141ee824c8f03076c3e985d70c0e0a0c06b8895076e1eac3ab87630d461d9435a860d1542152c48984d1045e08b4067816d050e07445368149028a18bc420878094db086c0e7816901422a42410c3b7045632ac55681490c5e21143c0ccc31871092e0ed891f03b61f4c44a86070506035c1db8ac70b9223bc10489050302054c45689190f56232c3d48893049632c424c8bc910a609e413b862f1575092e10481db120a06045638153115a24642eb87d30c0e0a0c06b8895076e232c3d48893049617bc1ee8cb108c212642e488ef1792214c3c08bb48497076c3e98ac7041224140c08153115a24642eb86070506035c44a83b70f52224c3ab876514da1004125878110a62b94658478183b61f4c44a86070506035c1db891903021d9453684010496251448288ad0456171c4868c51148a04d4410424b8f561e045014181958e092c0c0424d876e0dfa125c1db0fa6093441a824b10a6092448c86070506035c44a83b70f5632ac5ec8aad99562ab410d812d18c132ae0a28125155930062a8849f090d06061248ac70496214c0ed824d106a1f4c2e389190c0e0a0c06b8895076e1eac628818110422f660a4862f108a330c38e4ac783b6278a4cbc01f0555225647081db8c0e0a0c5ec8cbd158e300465f85b909aa1d0c2de80d70c72265464b8caf09aa16f410e8cad132e32ac2a8849f03b6225465a87fc8e5b15442eb89450d421cb43b585830b0a2bcc27f850f06b62a9a600cc0117b22b1c303828301ae32f42de8971132d31e63b28c4897c314c45f04c01980216f463c4c0197b232fc2dc8cc10c0e0a0c06b8639168e16f46564bc98bae2b9439383dd13ea145442a846117461b443438bc9176b1c145da4bc98d4625143b2822d148a2f246004ae58eae1a8c4a28765045a29145e48ae4998700fc05d4cc18b7a32ba65fc28316ef16f45bb4ac78b7a2b1a65ec3c301ad32660258c9899731f2460e87c0996316f465c470b89361184238870b0bdd30f6014802709152f0628a846c96432f0447849d38982274a55dcabd00e51a2634482ce8bb7076455d41bf825a06fa278c50109e10d7e590835e83970eec0e543df87be176a52fc49f14bd2aee24d8aba9083002c65842a985522102278c5e509e1269e24a89a683eb00340fa49fb848627ea168c02905a12d7e1dd8b5e90ff12f443f4c31874230c23c2c3f50f090cd631e8c3c803b0cd400e4cbb808a058a65cc5c7121932de08b89f2996b13ec5144cb38a661ca2586c2a3055211b238acb010e2a2c325e1c4dd10ee2f0c0a481649787137443b8bc300e532c631780bb016a011404d8072995f08744184cad843a20ca655c21d104531e610e882e932f087441b42bf80960f0448680a5013a00c415f899718f2244a654c34d05f1329e02880b2994b2a8455f8aaa932f13744cb4ca18946129c3fb4c79892a142444a4ba7854a0aa42434821843602744f18ba7030220840948c3898c3027461c4b8d81ca128c1668609171a174262cc551092a2fea628c227121a22b440a8905138e2ee628b870b18652ab64f18ba7156a086c2e3809d01422084556803f008a30e45dc8072955b278c0b1816710ee124c113890d102a2ab448948218436028404e89e3174e06044108c791873089c38e4bcf8a222dd255dc50d18a1174e4e385170ba52ab62888894929b14bc2d646dd95760ce455681c712990d7e32b899f0dba0d7a5b7c1b509112a8e2a585a6858b2c5c1628b0e93f714a40c281a28bc314f430242518bc2101430740d781ae094461c8838837f001c0df425184a2219c06b821d105919c62a889450eca2dba15cc2cd093211843408c150e262f3a0dfc4d5037d094606b82b9103a19c4630822110de0ef42dc85bb0062094415c867113f6035c40e822110de16ec43284090b7221ac1de887110ba0e6c1668aa318b608341ca86e712962cfe59f837e954710243b786db0e020e5404a837f0afa02d24fdc2b90ce2318406b8aa310ca27ec1de85b914b61d0c6508c58954716ec4fdc2b901ae2074110886e8aff27ec3b442b9843a3184652857f0b76035c15c89e115450ae6338857f18c216e406b8ca50b7600c41de864309b60ae4551c82b081220dc2eb882307362a8a652c67118c2035c2bf83bd0b72296c3a185bb194208744188ca3906620ac60e882299430ef4046c04b09be293417f82b7011915fe10e80d7044e20d2046c37300d602342bf83449477125c51d46718ce208744314c9f86860d043084c9d8aa22b6264dc12902461c5a61bc1e7186d32562f5870b08e91dfe204839b0efd323615784fb08e9318606b8b76964b134c4f74ab7886a2adc21d49b987e223124a8c3a10fc90c3e2a8830e90e7184430785e1171d1e161f889508ce3035c414401d803a0b1a06bc5bd01ad18b6605801f0701035e06b8872886f0e74470430f928a1d9424485af15e5035e2de80d684a3278426f82b8849f136c64640d781ae19c2081c62d0721035e06b810310de171c43885d7049e21ac52a83e90eae1d743b0876512ce1c042e4803110ca10241ce8ad115e610c40728863092e21b41a6885d13fa21a2089c5d1157e2bca081c0d7061e093c11385c71232175c48685c9006223bc204810314aa0fa459287570ec20e6c3b28701115a2bcc21b804b12260d3426e82fe81af) (q (ReplayFast.packedGroup 6 0x172447584090d7e019442780e10bae243c31a81e584822fa2070c4090d7e27945978c4904c203fc070843912520c4428e86cf05b613b2032c153165221ac2bc88c30f42295c2f18aef1872243c597865700ca18d4530872b0d3620442ad81e509d205cc0ca4591965221ac4808a9f0fe613445f9883104022ab43d18591109e09943e78ccb02d626b40968c69108a1bc2665c03f008a1bc404e878911a92a7e10f8229106223062de890c8b231f3c594886b120213445f9883104022ab43d188c1153e00fc02286f10fc6027446a8591020a02d254fcb2910d624042688bf3106216f44868cd1121e080452b88c111520e843d184290456193c31489110ec21c043ab87650bba0fa40a08247158a2a362e488ea91832ab43d1804b008626b43788c691519193e26882010c9e012c0a089ad048e31a4150464f89a2080446082470a5e2a7c4a6812b0656193c1b74bf38af208844868bf31995334631a8cd1121a13342de85d51062087c3e787f3126a1642668c7a3044208a441887f30f9e08042688ccf155a1bc45ffc03f17fd2ab60a28aac999f18d4100809d136631a414f89410fc533361d4837e9997133465eccbd0ba933261de85d49653089c5944cc78c3617f24bdc5e312f53316150829b04de0b7235ac25b0d6932fe488818110d513ae08b84eb12752576117895d0bd931e657582c3142e0022594c90d14330604045493d8bae1c9c63c87568b97252c4d28a188b2332f43d182010b22172c2e48cbf078e043c594863f0a3e0a7c13687e30aee24f265fc2010f46282c65f8045015e02c43f189b1053e0a5c10d86f10c6a0554422847d198314bc1234cbf8f4605a44d68219183331a405945918402164431486c114260a7c039810f0162070460c45cb997a172c1d488dc997b1f3c1de88dc926f24dc2f94aaf955e11ba0b3c04b0996059a65ac62110dd31d62f18956946b0fa463a49c3938628d2657c28b042e02d24b9c2a10532042c134496192e6184c2d989608c97178c11789f3017e192a31cc62f0c721364656c7eb192716f4643c21f1051321608582a098e70cb41b744d98c760ef42dd85bd0baa133426c8bc09387145c4e14c5b934a2a743404beb91d623dc588890e9783302c1c0800519092be62de88329497087c41946398b7a20cc10f87f48c5f0a0c317863915f22fe458c8a4b0b762fc2525c283077a16dc5258b1193ba316a046c5b9077a16f40464af9877a114e4f084530ba92a761ba82a716a22f0231cc28317a6237c4f0820109b618e454e8c4f0b560dbc0358345008a25f42dc85bd02a12a7626d863911b22c442a585b711c623944ee8c868c5f18c44f085b90d7618bc46f88a111ba08242db8a5b0402136c31c88e50b760e645f588d911ae102416688c10482211c2f18a9d0a96184c3b7876d0db61b541c78c730b66083c2474a9d989e30642d5829f153a0dba4b9caf90c25230614c82a118d2073460c46bb8c6227841de899308a7114c26a8c0a8d1f0af415b88c085671d743848be282f30acc0bc868f0d750c965b183198632004c004801105560dea0ccc51903320c9423a41038dca1d9408141398aa604e424647218b6e25cc65546e98bc61c82310c6210dd12fd60e284f896ef17744ab46e98f7621b45bb84db19261752333c40b017e0e5437486668c4321b45fa86211957035c3dd4c8580321cfa63ac5110be517662ec85030bd531861b485aa8a3b10241ca43278a9a180215fc5ed0bde0c9c15f851c81bf096c11780df0c1d1d263a485d098af09042ff454d87e231d2143c54d050d31462548c56846708cc0e2818c988f1d0c0264c41934a1d1c3828765128a2dec579838b0ba130e612c822d036618324a3cc21128e28f25b5c30b062e150a308c30b062e151a0d7c60b0c2206bc5b54c0987d219625ecc14503e92536268894c97ab001405489409793060440a86311001286628b8a188e7f1cfc05b49d7805a275a5dac0e9014d2da60868c6901ad2b9616684a309150c86190846c958f0d0c623855c8a5b14b42d6471b8dde1c6c5b445278a4e11f255dc12b12b126a629e89a89173310c45c4413918a104a556c12502c921d65ea88b8854b0a9415188751882222a1d3c3a706fd2a4628b8c328da70da436949cd9192148447c4571939a14dc23d44f789ee071c2b8466f826e19ba29dc53b102929c658085d7119d29b60b889f2949f050c090491f9546182a44ac4af1909210600580030e3d20861138180809b0ee426982bb05fa0bdc043804d002e27023c0c5d714811ad62f180bf045d18be2de88288a0f146c28386d6882714b423d42bf89d20a1e23384868053104c33d86f2804700a401182e884f30f341ba838e84ef145c527424d803a0b1c19981a48497135c4e041db89ba21dc4be418183b61f4c44a86070506035c0c083f5049906060ed891f03b61f4c563818100962464303828301ae22541db80b70b8e0afa0c0c1db123e076c1258ac70fa62254303828301ae0edc2e3890d030224642eb878104ee2e5c2f7427783b61f4c2eb86070506035c44a83b70f561d5c3b186a30eca1ad4550891309a209dc429822f017a033c14381d104f230240b2812514fe30e213cc149042a18bc05a427784f209dc43b862f00e6011453880b88f03076c1258ac70fa62254303828301ae171c48681811232) (ReplayFast.packedGroup 6 0xb61668c7a8057103406d84348043000c38f828306120c4c18a860701ae1d0421483b70f0a0c62006c2cd094615446168095110619c2005c56904e61862001c00b001a000c21c871f004200ac01683bd016d008601087aa80cb121403244f7890a13da023ca25008d059e0b380468f1f121456e42a5890a0a923c5c9d3008d0b161628046837f12140df478796fa011a3bec87f008d1de663780468e7b121450746cf945a011a366cb0f008d12fe25f80468d632b2c02345c7890a2a0a2e2ca05008d052e0a58046828f051c02345678ace011a2afc55f008d15ae2b58046829b053402344e3890a138a2dfc5bf008d16e62e28046898b131402344c18982011a264c4c9008d132e26580468aef171c02344c7898e011a261c4c3008d15d6242873c829f12140a74151890a0542248c491008d15be242856e8acb121449044eb8aca011a272c4850ae900c6242803089c312142bb44bd890a138216ac48505a91296497804685b712f4023427f890a1392037c5b9008d01b610084d10b59019e24982af058e11b42658461008d0086110877d00de019c11585c300da008413f8ab4805f18d44d040218efa16f43d5802104521de2010c0670efa00b4017821b0492170c3d885e30d9a12943a286a3045e03044f98747134a25142e380470b7a1eac2e4879905b632943d3802b0f0e1e3c010820102d2134426e879f0f1626ec5228c33056213aa252c77d0b8e011c016802f0436092403385c30f62178c2de87ab0b921e6416d8ca50f4e17443be85bd0f56171c023802f0056124c25289870ef10b6e015802d07320e7405c810f0f39019e3be806d00ce01bc53b85c3001a0b6c13286b08d9b003442046b18d62035c42046b1801a10e442083b713ad10e6006800300161d0216dcab50ef9011e46e804711ee0b6c408897085b720443e788dd05b624342de85bb0d6210e43678bc08d630b6c48685bd1062087c3f942db91121ac448587cf008e23dc594886b021e18fc3668811140e0dac3d18201053e1f8c16d46cd808e23dc358890b11ba20441f682290fe60b6c594886b008e23dc3e7810f0c7e080414f87a30b8609bc2e487e3084e1b32358c90f008e23dc594886b1182222c3e7810f044220c435889110bae237411487f30b9223ac40880bb009622a4545839f172e1962460c04711ee2ca443587cf021e20441108bbb1061222e594886b0f460b74444c2290fe5213e0ac821a90231f3c023881111ed21161208973053607fc1344811876e237221cc7cf008e23dc21c83c30de313542ea46cf8f9e10e44f046cd821a1b3221cc5cd008e23dc31e8623197d011e3e7804708521bc44188221043e24343f984390da6237221cc8dd11521bc4418821f0fe608744358221121a0ef436783850872243c4c984d517811b3e37888310442222448644398de220c4110890d043a21ac2db89110bae17a4023890b06ae087c3f9843907ba0e6c204877f16fe1be427d85090a221d94480881112f604ac367884e8f4314245348747134a2aba378c5bd121a08a43f9822710d6011c48587a30f4222a40258311006223ac1ce85c31222102442280950432027405082dd11ba05a41d78b5f0926240437885d103ea1d143a388110dca26942868a2f072121163d185bd121a089c43582290fe61e84454804b13663062188c04b014a0c444d98c688f4316f44868047121610e41ee8357074212d42e8874f0e0210c42e1891108122a323a8c2450fd227a4634472b86f202ea369c74301191b3e0f9823f087210a43d181a903460ce41fe817d07b231a450a887b0e7a32ec134469b84ca08d22c8c245188510e63e78439121a2374277c3bd06fd13b62db893501ad10e646e87cf008e242c2768921199a23ac1ce85d10e9a1b643a787010e8a1d94461888b0f4213bc1dd88a9044220c40d785c3122106be1ab8bb70efe10241f384390d7e03fc5c781af0b0913be023890b09da24841ce85d10e8e269448084ef121e0df41578c8108ea13ec2868605048a2042277c047121614241f485f30eba259c568822111d6172441844ed990208a43f988dd008e242c11087cf1062172401888eb073a0ebc4548a8b06ae17443a786cb09da00cc51f82ea89db1e8c1bf80ad0166028404e82dd09da1bc4161838289db04944de40ad98d202b44d943af8776325a1b4c24516050c461d78a8083f30a8414d81f904d10c1e2888a46833709043188600808f011c3f9821f1062011c3f982291961011e0cd8579008e24341838cbc808f011c16dc2211061066e0238831165221ac31d82211219011e02387ce80cb0da403584dd0b562f343694047965221ac100859108d610a43d18065049209c43f1826d04de24445b4804505b622a426e8c2b14ea011c0ed8215033602e415083af0c6a2faa16dcb2910d60194138891104ca213c2f187a30fc601d4124857911861e8416d8493060e0e842e887450d461d941168c3901be13bc30642db965221ac03287a30fc60114138826d16d208040b480e1842a02ca032c5c31222038403288c081c31e8c594886b04021644235804b09ba05ac4be89ad18d20a5c0cd804701c1066e0cd801b026503863d18c6900e6028405940658b2222a425785cd18622ca44358209040215e4461888b0f4217443a287510e8e1d3c35186e50eca1a4c4d2894b0e02))) (q (q (ReplayFast.packedGroup 6 0x27842ea88e7114a022c26d8a5f11f10e9e2e68b19150e060447f438b90c205fe082874a819b23f41d388fb11b219a443380cd101a05fc1f88221045220b43e587ef071623d42fc84a90a1a0e0c15783af08e917e640683f10f36221445d88f9161208042e185fd011223fc27d884b0aee276c38286a316c602b414f82490f3e01d43c243af934a1d1c43f85d08717219c1c588f916122c5a1c5c5770b9200c41d788a50946222c0f2c5c311fd05fe0bf87ca811309040f28265142a0a6c0f6808882ff033433488fd11b20e9c47d817f071308a43f7438785761b32148c55f09f105fe47d884f02fe231434788f50712229425782af0aee26ec2e489a5124e27220bfc8fb02fe08842bb882c82ff213c40688fb02fe2374416417f855e219c2e488e702fe0de41c388c9052217e44c68b091116309c47a838b1842310434d85e31095222e47388a5124e158a1c5c37911ea32646108c410e56178c3e7818b10950a461bc83871192315c2ff884b111632641c5872b016e1f3c148809d029206243f98162911723241bc85c90062239c1d788a5124e170c65788ff142631cc44688f90ac700345ed438b86f2172447382af11ea326439589bb0f9e0a2c148814911d6073c47f85630bc6310447c43878a4a13cc27a85f50bf632640018bad0f9e0b741368149039d05fe2e488e7061a219c1c5838709f6149427a88f508c2308438289a50e8e222c30085c3048223fc42585e302fd222e24e8867131a17dc2e8869b1116212a1c3c49d11ce219c30285fd0482263442585e3070e17443a28747001a26944528c21118523ae038856d0b82319a446ca1304021b0444685a891bb088447d484f90ce23ec42783829193128c24b88a51187309c47a48c18a4a309a454c10b1579213e427838891131314444488d8ac601ca444c635040214842af85a4909f0e0405688890d020b74050884f016522263cf821712811e16536864a8d030a5c2fc829e87172c244e685fc82cf18d453140cd8cd223f446c83a70f96219c44187ef019a1e1412286010c0a2c0c4c6853d1192059c094837f07762f720b3c8fb11061fbc0b38389844220b20b3c2450c0a14f427d8b0303e6222447c88fb0ea2212c2f18a1711ea0abc0bf814d02ce058c01f82c682ff12a42e4846111ce310423640cd90ce220c3f781f3048a0c3429480cd030a27ec0d3812902461cd402d823b012225043e540cd8a52091430283171112220c3f781f311f6088441687cb02fe21ec3cf826f008a03345ec872b15760e240b58163029a08544cc84bc871304a453f873482ff07cc3e7810b02fe068c0d3812914b90e1e4738927184e23d4230838715e61da43b686810daa0e245bd438788c20e1c1c586810e262dea445c5e30eca31d41c38af2911309140174883845223ea43fc39916c519a61d3866890ef09a411b486b842a2502430c841053209b43e7485184821fa2422c79f053d210614d82a1040a1e7a41ec28f05ba1eae050821a801b25142a8849d059a2e1c00644ef814201ca1d3c8d90b9a23f40458181111a0e9c3c284ef0f951d6e3f7821f0a8316f441643a78eb615042fe852511ea0c3418b89cd114a17340c088670b2220341d3806f128e239a3adc5cd0302219c1dc85bd105a087c3f784df13251c7e2928b248a8317340c088670b22203445285bd00de16ec41688e70f960ef466485410a87087c3f745418b9a0604433854314b620f42a088f48a87149426a847b06f2264a2a0c8f906930d24389408d90820232242c5e304b215644b0408d91be02542dd88ed050601bc04587d116ca12146648a1b011a2fe2242c4d509be302a046cb19070a00c4242808d0fa1121620485d7012a22ac166839b0a821d94624860b0aae12122a0c6f912a61f4407e83bd016912161f4839b08122b4c5888a5507be0364080876116461c0464744398dca251459341ff83f21fa408287aa830f061c527419b83fe29f20c7c1930a810056428886d0872063c24289170a7e21140cd8913044208a441987f50d3617242bb871f11da00541ce840901ca150c08e824b1155150e29f819b1226088441987d10ea21e442a1471f801e1c7c50a83128e3f1d6c38f448597ee092424284f50d360c4a422c8f916120fd4300418f831e21b411a824904ca20cc1108485922618e43e8418f90da121427a8007000a2114185853d10c2063a422c4f50a7e0dfc1cc819b122613ec63c838312060abc15e894f0ba21d1c4d2847490631f3c53e826910f514fe1fc83f116291216436883109ea14fc1328485070514fe16183330a7d20c64198799108a20c2430c071038a032c11b484585860e04420c3bd0fa120c627a87910a7d000e0018cc4904f000c422431180060c423a8c0030ea102b600180ac83f3000c0fc464f8006193a408c003199d1a3e001868e8fe7000c4cb47e9800625ca0edc00303b51f8e0018bc2849f000c12741cb8006072a3e7c00318d11f160018a9a85bb000c16e4089800602223d8c00310ed1eb600188608eb7000c3ad47ab8006209a155c00305550c5600183148f4f000c3d647a380061fa23cfc0030fc51e7600187c483d7000c0f5474b80061d2a076c00301d909a6001826880e7000c03947998442244a38fc7911629121619b8a93162910e621c85b7122510e62e18313844220ca184c1470921) (ReplayFast.packedGroup 6 0xf0e1fa8024877f0f0c01243b58c6600921d9c61d00490ebe31e8024874f18ac0124343876a00921a0c62300490cfe31b8024867b0ecc0124335866e2d2a181c55f1411035e30d863301ad0786120863504021fa202fc1e11196017c110857710490af61d085d083cb0efc01241e180de017e0f0885f00be232c0c081e483c3017c46581e103cb16dc46941e18f86078445f805f11960cfc15e8825043e1f9c0f288c716f61c4c35089a50ed6308440283410686306c4678c9f0c62092453042bd80be16f446541e18f86017c46581e11432217a0f0c05f119607843f3821f0b7a20920f0c05f119616ec26a88b703c2231c19a85b7004a234c60e889d0da622ca0f2c4db03c318ec66488b280c7137c4ca84ec80c3136c4c9405f80be0c0c469405f80c211a42d7806316021db43b586d512ce08a411082270fce1f0c412885f03c2231c02f8aab119e18dc01283a7073a227445b8bb11165078631f80250c6a233c4ee8b0080c7018423088bf08d216bc1148221044e1f9c3e1882510be07944678a710ed21db44a586d500be231c268820117fe2ab4359809d0bda26cc27d87cf0b5a0a7c132879f06d6193a02fc06300be0d041a1833f067a127459d8715091a144404c81e10d061a5a0f2c22710be088441287c304521f9c0308461117e11a42d7887900c61e341a1833f03ca231c24e8b010eda1b54323848c83cb274426888110a5604943f9847a80c30d041a18061117e125c0f286a10ed60af446382290442089c3f387c3104a217c10085c311a629c4305863510a20eba15ec061117e125c0f287c30e26269461088050d421dac1a08343067e0cf43888221044e1424412885f119e1d4442185c311a6178c579406180c2089c42f406180c208a43f34061857a231c24e81e5128a1d143e186a10ed60d0403084d7113a0e9c012810f0606234c5388af30c6e209c1d7c5e310850e9e1d08aaa8607170c1814061857a231c030830384422092030c49d03ca1a843b58343067e0cf403081d116b5018643c830300c2017c3c68341155a2ffc359809d1366170c3e788d314e22bcc43985e30492210c1208296857b0d0c19f82290fce134411082270f86209442f82010b862ab44698bff0d662044538876d0daa079424784a3026a299c44e424b8402299a0ffc39f14f5079619f8343090d035e0f28cab0302035c3eb41e581ae31f20dfc60d0c160974553414185e20bb41c040cd847e07fa012c0cd004a1d6a08bc62504e20a7a066c02511061fba012c1bf004a16f447d4025837e1f2c01280cd0bd2173443f81f3022e23d409581cb03ca05040b18165008a13443cf8641053d05060f288ff037e1f2c012887f03e6045c47a812b03961e8c0a688d90496172445284a3111623e4297814083cb170c0df41cb8f9e052450f89b2822f079445281bf0f96150401280cd039622ec3cd85c311fe175c2e887450e8e1a8c4a2894b11b217bc42a83dd0aee11842e482bd11ce0abc5728c5b01aa045c1be8231015a1e8c42542bd837e15040e585d10e8e26944dd41e5804a07cc0df87cb0096079447c84dd05ae25f409487350ffe23620f2c1bf0a8203340e585d10e8e252c3c081e4837f20b446e806f004a20b410e886703e61f2c06682bd11ea04ac2a184d50b76022c5c581bf178e23e40b588e70bae04d42ba88a5093e011416689b512d208fc54b42bd8b6e23fc15e87cb13c222941d3884f11f10e9e0668a5f0b950af60668b47074d072e1cc88d9075e23ec11382210f96219c41685770b92249c018804b039604145d741cb80961ffc0128bd903961cd415e88b511522a6417c43af8f960e641d78669074d0ebe2ea83af09aa23d2334c8d90b9601bc33b88a5093e0b34383806f019a16f4045882d13ea1544334875704162e72383c025019a13ec28488f50256135423e46778f9627843698579074d172e2dd88e68a870094095852f09a211f22a0c4970aed0b5e26e8bc4828307dc0a084d118760114554816505ae146e50e81a4871316bc38385d08087172c3a34025901a03342a1882d0f96150447d886111fe035c475802511ea0e242e9877912821e7a012c7cb0a8620b443080d7101a150447d88ff11d6010c082802511b20eec05a4043901a150447d85430f962184012882d01ae010c40685430f96150447d8861004a20b447f80d711d6146c3f7804b1332236228dc00f000a20342a088fb0a86218401288c302a604c44e088d8804b11ac4168577105a23fc2e488a5105a033445d88850f36239c49380e5081e128c2e8874712962de44fa851b0da21ae428386770e9e1b2c2088745004a0b345b3855911922a9a475c0cd117622143cd8095013a028405288e70aee174c47a8043114a249c25182cd01ca174420787450e8e1d3c5b3894b0d96155c2ac89f50a361b4455386b911930ad403c40438086230e26b838880870e2416e8aad00861cd2446cc4d112921fe113886690c3150c2e1882c8a83150c2a0462f83b22dd22a1c62f11ba150c3e58579074e213e26d8c910ba918be3e588dd0a862034317808b0b76239c06688f90a2227d43ab806f0aa2251410588d90da6229424f8b708c5f0334406822111f618bc47c85110cd3022c2eb89f50eae1d94550806e8c5f088447d821f0fde1f2c10e88670af218ba2fcc5d70c190ebe03780cd0b76)) (q (ReplayFast.packedGroup 6 0x111c489405980b22644070879f051e0114435816281c3038410c80e1028a052409a85c905ce016405685770b8616f448d88ad078e23bc1668c1d01662504489803f02b601cc31a871d1232024c0628a55105a1d5c362890485cf0164149c3bf11b9038641e821b015e058a02cc0ad00b20b7441e80a102b202ca02cc059015a0a5c3cf804501c2058a126c8ed049a23ca02cc57707320a4c2e4805900960eec1e08bc505ae135c0b18493026a0b9c30f85d10e8e252c46f88db11c614241f485f285cf17443a288e5032325140c888ed049b2b34474419188120c3c46f4059851a172414985770b9a02b41cc88f90322027405080af02c605ac09a8149028a124c47584bd00e62b3c31a859f14fa24042e880590e8a1d1c3728945129623ec12682e7114e22c44e3880285cf29141f18908849b2954479419191f20a342e482930b9a15dc2fb8191078e22d419f88f683230edc146821b026a170c4d889b30b920a4c2bb80ad073202cc4a08033007e24040c886810c6a0e0c2b282af0ba21d143a789450d96093445588a7159a22c2126c2eb05ce0d5c191419180e61e24123851b07060b1c126830d0321146e03988ff14ba0c3428d45f7851a170c4d889b311f2172414985cd0aee17dc47b88b50b2a0f1c0b5803f008a01cc3c882c7070623fc480c6f70dbe0f8c37148ff812603141fe48f9851a0a4c2bb88f902ca2ab40b58bff02920114057807308fa11fc2fb82ab11ee1e2466048f9851a02b447c821b02b602ca47cc29311f123f61eb842091f7025459088af059a2b942d9839291f302bc10c816291ef17242e683990b86086c2a18135076e239447188a111be235c2eb8b8d194923d648a891d115e003447848eb916a0f0425e48e7876e02ea46ec3b711c123660b181cb008a2112469c3b711510c8e16688ec863f0c8c18f82e491a304340838072919f32342fe48cb86d609a2464c30b06c2116c07c8426918f0edc32148c387822aca45fc1f1098a052c0b2443583da1f3a03dc07b086922ee3a686d90e9e1c043b281ae916f012c1dd80ba80f701ec21848b5888e043c14f48b381ae32ca42fc33f0006217c08482dd0531229610088a5088e0a62452c44710bd1bd632886f4913b0efc2ea488b888e262a442c4c1022218f4084836500e6159c0a58883892221fe2dc82d2897f07cc26a812b034605942ba84be90ef0ebc0fc40c390ee030c0394879874212bc32c4451888e1142439c4dd06ca0c02433c3c30bf919a63a582890cd11a461f783f70ea9080e084841d004901961018064837b06f427c464b87ee17f21f1c39f081203921eac55116722b520f2c4df03ca175203bc7650d46175c28681d9095a26045998691151e2c7c0cc8b350b6601dc06f8b8f0c9607141f1860907a9218616e829e90bf1e7c0888002838b03043e540eb81d607120f5c1eb0b512156084811100e518e655f860a8bdf0d9417f41c186d60092058c7c7195a15e431c82490bde18ec10084db14261b0414f85d5109601cc05881c1189e0dbc2d5445186d6114442241c5838a01ca320c4dd0c81213e3d885aa909717341df85d5075e26140c0886283f308fc0fc8299022209a2421c7250ab521060878c708c7b111c08881090c7920b661d88d0904b0fb449140818102058a408c6b90da120360c18529034520161f983ed15b51fbe10f87b68f0b2084431405f80be1e120d7c05f035d1f9e02f8a9c857f017c15f464b80be192a283c05f0a0d1f2e02f893a8553017c154426180be09823e1c05f126105d602f81748f37017c5a8478d80be2f923bcc05f16d90a9e02f82a68cdb017c336425380be094a3b5c05f16251d6e02f8976860b017c182465180be194235bc05f0d6d1b5e02f86d68caf017c32b466580be1992331c05f0cc51b4602f86d08ca7017c32947358236053a38ac36108bd081e03882068e23089c4314707844220a2010c93f0022004c00480208da70e2c1108c528d672ae43e9469784521faa341c40915e50e2e1c588408cef154c0e9858487570eac025810f01720a7c05182dc8cd3107c30c46678b560564248464f821e02d2323c3d706f519161b5879c8c870f0c1bf464186ca16b231fc3c30c0118f6039874b0ace16aa31bc3c1021e117a319c495188118ae07f86668c4f17744ae46238bc630e206fc5e301bd1876013864688270c2c209461b8776303209cc4a10271092e26e824a8337042c0cd400b8c52002a2f7c63b13b1172e1dd88b481af18d406b44298852190a2a1c4290c810f1e21483c687fb10a41fe43fb88520fea22ec4290c890dbe214836e86e710a41b9436d88520db2211c429084510862148420884b10a4212402588ba009222bc4570049116e22d802488b31164012445588aa009222fc45f004904360868024822304440124107820e0092084c1090049105e20b802487df0fbc012444f889e00921f6c3ed004911262248024821f043c01243a3874600921d6c3ad00490eae1d5802487830f04012444b88960092221c443004911362268024888b1114012445188a200921b5c36b00490d9e1b3802486cb0d9401244418882009221fc43f0049107620e8024883f107c012441b8836009220cc41900490d861b0802487e70fcc01243f787ee0092276c627004910f621e8024888f18fc01243f5888e00921dbc3b70049) (ReplayFast.packedGroup 6 0xdac22f405980b2056c05082dd043205a2056c26f0f5501662bb80ad0622137401880dd077603bc17c805911520dcc196837a80b315dc188803107760be408783670f3e0164225837a81df1ffc26b84dd0006055c0af8493055e1fcc08a811d049e170c01987ff06220b642bb820902a622dc08587cf0f3e06ac4d981cf0a9615bc18b80ef022e2424474884d0bc60e746258b2e822f11844dd8705134a25143a384870912174404c839d0d1103762bb8003006602b418884dd09ae045c0ab88d711be236c0ac810f05ce0f0406e80a105e60b2418583310b86109c22b41598066000c2bb81590e8a1d1c3b289a513b62f9c28688e310121d4409188470e82170c04e88e51846086a06ec577000600cc056831109ba135c08b8493021e0b9c04e87410246170c06e88e4822f00c400f8129022e235c46f88db101230844d2874702b2072e08788c282b3173421b8a68822f0eec2e5824f11520be4196837281bb00c446b88df11b620242a8850d18421c243198731071216041cc8ca8815b000c0af80330b9a15dc08b80ad01ba0564096801b097a056c2e180a511ca235c1f1810f116a02ec3cf845114f90566001803302be17342bb8741024604942e484bd11ae170c47283e3021e22d4223879f06d605640cd40dd813a072a056c117042e0ba417580ad0b861b8a056c0330aee17241e684930b9a000c08a8123024a12f42bc85c30f5e226440c8909078e02b406e8856815b000c092815f04ca0a7c0568c0a81bb15dc2308033073e0b34141820902a6037438289bb13b60ac4282815b0f96025418740dd88c20b343518945148a121c0db80990d0e1abc392855d0bca05cc116823101ba098a1e6c5c311e50bae17482170aee172408b84930066173400182eb0f2e220437b81150246049440584bd11d2174c47881e11092178c1e68c310ba21d143a3874f0d461d944d287010c461ad44dd89db0562141432a864d0d7e194a1e6c3b707990bae175824e879b043c001815f006617342bb8125097a22d455e879e85d700cc1f1857685d3045c0ad824f006617342bb8c31012a000c09684bd0b8615e409485c905d623cc4848819078e0ba4056862c878f2c1444a891d0e8e269454842e98aee170c001812d121211841668129103222642bc801b02be124c0a9829f04921e7c1328075007a215c1a6830f06460ba42f281730a0a08b461989430d510ba616686d10d6e1984391803705d21b0c21c8b67036e1572191c2b10a322b82187c5e706ea3052175c57700661734001812d097a04a42e4815f09260f8c15e879711d2202c3a287470ba61d944d28b211376276c0f086350562141442485e30c5a19540568a370c1d093e08788e6822f000c4508217049e1b7c0968116849f000c0928116842f02740ad4117806615dc2e488a30006057c24985c31162056c3168095042e0e6405683b7053e040c2eb8c08806716f4175885311c2045c45683bb0006093c63189050aee22dc019810f0292092c4898b5f0e3a170c091891b173620542f18c2112d62bca175c24f022e22b400182eb0fe62d14470415b9366056a175c2650006093c6318905022e22b42bb811d023608d412585c30482244c48d8b471231093e08b88ad00961ffc4704117822e02940e5415b8f9e02ca08bc2d9000615dc10481530396025404e80a105ba0bac1cc80ad015e045c44988ef059a318c4828461093223841db815b0e3a04544be84bd159e246c204851d16561bac36a84870ab218720adc11702b608562e1891a82b7045c0018129102a0bac2bb81cb012a0e64477809d18c6241447083b7059a1ea444980ad01420b7460e851d12261bbc37386ad134a2a4448c863503c20a7c42982490f3e01d402f41178396028417580ad015e08542bb82dd022e0efc1de815b061d085616e863b049e085414f430f99160bae2de82eb01761f3c4d6810f000615dc47782d90b86246c60e88e11226134431642eb8396027416c8003002e16f438e8125181623820e5c9b30f9e02cc0aac00302aa01143cf821a82b71b24472400382b6072c00180b282b3017419c88c8801b17442d789648007000c0ad800d008a056442242e780960f0405c41cb8006052400681ca800700340ad800311b20b7414487aa8397028410a8a1300e5061e204830e82b710d40e5405982b60a7a006c059001a0524019415b975e0b72019c7cf115213bc05a400d80b215dc41e81650b92072c0b18033009600fc02285c30f3e086c14b809d014201cc0ad82e70bd200340c386f6801b08242bb85c9107a05942498163009600fc02285c30f3e086c04a809d03960a5c050807302b6016401982e705d617a400686df030f061c090817b048d00362eb8577073e0f8c2e88659088e1d141ee800d06fe237a175c1ab02a623cc44c88b10dc60b341cf8115030e04842e8885702f61d143a385dd10321b9421c894b0cb20e5404c8939079a1a2c28342e789260a0c17388f3116224741cf833f160e17441ab8c0f0e9d0b9e04a849302062c84340837f11ad040e17388af0c6a0cfc455839d08122aac081874485cf0e7c14785d107c61d1422388f4851f0f8c19f415b907a058c022879f04360284039809d0b7a072c14b85770b92170c01f804b115a23bc48d871d030e04840bd815b123218d419f8c1d1225056e2f4824681c3))))) (q (q (q (ReplayFast.packedGroup 6 0x178c089415b976e1d6a00ac2410029018603083b3067e1f5c074c6c90f7501860ad87d300c21f4436b87590bfa03a43e685370a4a2ba437585c30fae1f1c21c84490f921f042bb8563896a158a375c3990b921bdc3df40e98dd60e6407446eb82b61f4c03087d109521bbc375824505d21d642e88747134a30842bb46f792461f1a377c15b18fa1f4a31fc8210115056e60980e98c861f1a030c6cd0fae1b243dd80e9182601842de87ef0f6503a635986cd0fae1b243dd82010dae0ed458b87d30c7e1d64074829f0dde0196032815a81d31b343eb86c90f7618fc1da86d7112203a2377c7c10d9a1f5c36487bb0dae22441da87d30eb20804174863f04821ee43b987bd053e09243cf80750dde15dc1da86d7162e1f3461987c709f6219a377c7050d46017a074c201051621540a485c901d118fe1da863e8dd71d6442f8ab88d9b1b5c366463f8c7e1f1a366c3b50d9a14c42908ae908321bac22a86ef18261f4a377c6cd0a62148457484190dd6002c3dd82230b861eda375c5310a422ba420c8607076a0dac2c686190116170c3ce86e38fa61edc11187ba8d9b0ed436646d787861f1a366c8670f8d010e02182bc83fb07f417446c983020a0c63e452f8a5e0ba2362c90709aa1fe2336c06f0c7316e447741b18b0e06c42c044678c721742206c4d1145104e6250855106ae0d741a98409081a19b4233899f15e204e214ec2b505c908fe0fd823f05390b163668b1713720b1235ac0b111bd1abe48b81810c411aa61248257053208fc429469b8bae145c2f8463d888e18f42d6845b08361d2a345cc6513de11ec462855f1105049e09382e8855b004c00480110559137e2e685bb0116060443242ff870a00c4141863b075e18945fc891d183a238c45787d5056f0ee426f8a4d00960adc17f88a906e51a262308af715e51a060ec8bce825704ac17442f98a120be22cdc5ab189e0d161b7834500d6021c2c1c97d02a11596288858289e3119c278453f896a0af2205c40b147112fe12b89f287f711a409b895486d31eb4174435f89f6144425f82e881070254041428f8df610c2126c1fb05d1059e1fc8166832308fc17441878e520ba2073c07b18920d7a065c4fb0a1a17fc044c24505d1005642f85c30006054c04482650aee18c434d8a150066201c00a80cb167a0c3418b852515d60fec2e48c270fae1f0414787c8802b000c1328a15100e04d40a980890c6200cc2e185770c6a217c2b283690ba21d143a38945134a1724126801501ce061c3e840e7913e242200ac0890c6a000c1328a15100e04d42e186310aee054c019856510be0da42e88745128a1724126822b05062ac40738191030e14fc00a859a86d3172449240e780061f5a065c36903e604ac10b833904ca28544fd8a93052e039c00880ca8cff0a8c40882b487a71b941ba895707a629ea33ac7e1103e040c3de455d8206101e2e487ec879f0f441e78430880b10145b041b983722dba0dac1b5013106de2308c3d13d6121c0db899f0aba2b1c39184070d6d07162f1822f14da0712327ca6506dd020e05a8083016d18ce41180030fc917de0ee89f68bdf12a423a45e78b762b7a2ecc7590fa5167e18d893e8af7052c0b1456f972a214a28dc033106910d621a88268a0f052c533442b88561602244c3c1021e02ea240c579133a13742d2444b8b661f9a224c3a306fd10e619e8824886f17642f585150dad0f3623f848105b615121e3c3b716c50bae06b8b1685d30bac3fe822105d10cc62c183310b010c3e1c48a1085d70bac187415b829a132c0ad4341888e1902198c07d0f850c4619f863e801718a4005885508b50c3e400822705d10c06200840907860cf41da836508a90bae174822905d61f6217cc5d70af62bb2174c2e90f690bce1f8837a85d320542de87fd05d2087c3ec425d8aa2175c166848d12d2092412e829f03a21cb20efc5d714821d7c36c87570eca2514284855108c231645c48b2f15de077c33642e9902a0ba42db881885d30bcc40a82e909aa137c26d818110020be440483bf000616ec5e042f98b762a92174c81505d216dc40c8bc9061d0ba640a82e905e6205c1808311100216dc40c85d7101233241de85bb0e8618ec40582f91026102402585090aa2125459d834d05fd0c4650c88148603203c179881505d2022c0c0880106020c3e6648808860316ec17c861b10110be631d8625154a2062179c06f10290ba640a83bf0baa0d041d782e885d7000c3da42e99032060440040778f021d5c3b1875d0d261c2403b42d7876e193a164c55702e619fc35689f284c70c041d28030846f111c42a829e80cb1e7c14680648437035c43a421997961e02040c12b0102085e1228c28842b126413b41e787ea112414f4133900e08da074c21b053e2ed408880e9000a003c09981630fc6013a0afc2470531056e137879f05ba29ca019c0330fa504660b8811882ab13740aa415983ee0b5a019c7f7006621bc0abc181042904360868abc82ab012c1e085ee8247030405f875a822f011408680b88207172400188650b7a280a077c1e70ce902be01f8c0680b3000c251895a802f256c001c577006601640258155012a0294001815d015601143cf829f002e048c09285c3015e18b445088d711b6239440484a3111a040a00bc00300b20554057809d002e1fcc1c0874081bb) (q (ReplayFast.packedGroup 6 0x43c2f982c302a607540ef806f114221f43c985d5092616f42dd882911ae04ec12e41df8be6131c2698b4711b507561d785d5021e17cc2eb806f00a2122417a845f004a0f74200857f15e501461d7806f0b76175405884e318d6043c127837f00a20fb40348087084e0092041c0b10106077c2de81d514961fd20eac06f0be6095415b85bd0baa16ec21581d511d110ae2f980b109a6328c0ea821f0fd910a62e6818110ba307426f42b78be617340c0806f056e175412a84d510d1077e04180b10be6173446f85d50856214c0ef87eb0de2132460888da83bf020c2f9842b0b9a214c2ea806f092602c446f879303be236c2698428885717340c088630baa124c05888df019a14444fa875d0e120b3c3f5862f00dd0b3e05888df0de2132461088da810717cc04185cd03022f4c0378a550eae1d9431082ce8853179c45042cf8b76235a041c083058702c42de88330162087c3fa4083810617cc12a806e8273087c41140838b7617a40588429056e17cc09c81d5120601bc1c082c3057622ac1cd82cd059e020c28e435f810e0dca17cc34f0eb50b3e5d586e683ab17cc52a85f30eae1d94310806e8273175c2e6818117e21fb4037813913ba2bca09cc06f094215443cb88810bae07541f485eb0eae1d7c4a286d9027216020eac7971102143c27f81d514aa12842a887570ebe251436c81390b090ade05885f30bae000c046806f0aa209541f482b70a2229543ab87650c4216ec3f388e90ade06441af42b78bae17ac03780b1011a1d5c3af87650db218845c485bb00de02c401882b7114509562a885d70a12118424a825508da1c1438487650eba1cc4305842b0bd50956397849508c214242a885d705460fa42f58bd10eae1d7c3b08bbd004e25143b286d90e020be401584870c162a84202858104aa0b3c21786bd16151cbe28485d7171226fc39745f38fae1fba159c2b30be51f5e11087d69003025405a41a58aea06923fdc5bd00651f5e3eb808b123620e440087fb00062962277c8d1017602d402284ee900308a43f7c08b12350d2e1cd834a8d070d442c241c18222070231dc33f10cd18862eb86828c1b12bc15e452d8766219a26dc5d70a96159c3068249046d07a604483690f9e09b40f4829889b307cc3ec41a998d62d7c1c0862d003a06a21b0c3610a59133610084d113da08da1d1c3a303930fb41bf40b1899a02c40e487b2899b02c42de87ee816317342bc8807016213342bc84d8816302c426d85cd0af2022c0c0862109b318ec66486b48163200426c80b1100320042db85cd0af218840c08c3e900315e440088090c7616f43ed8a2b077a1ad2404c5cd0af2201e50c8620900315e4403863b1001201e4ec85bd0b7620a41de8bc09007040c41544a7894e2d72274c461093630f41668a45090e04dc27482a69003089431045838b0605a23fec7730ef61e0c00187768feb02343fa4183830613e23f3cb2f0dd220aa0d2c05b03490cce199833706f50ba64cd82e8825f04bc17441fb83f60ba2364c6c905d1103620682e8847f08fc17446a98d520ba2057c0af05d1020604082e88327064c5b5415f8326057a1e6c193079903be07782e882b305641744217842e0ba236ec6dd05d107ae0f582e88bc3178417447d990ee0ba20fcc1f905d11f0e45982e88f6b32cc17442078326081a066c0cd05d11ebe41882e88b23164417447518ea20ba2017c02f05d11e1e3c382e88467064c1194611832618423d6cbd905d11eae4a682e88f4722e41744799986e0ba23cac9a905d1149e29382e88f171e2c1744791917a0ba23bec77d05d11d0656182e88e5b2984174472983262cf2392c85b05d11c8e43d82e88df7224417446af8f2a0ba22efc7a305d1151e51382e88a8b064c4d1417b82f60ba20f4c1e905d101760c9805c830b0614174418383060ba229ec1930a89067e0cf82e88a5314a417445398326151a0f9c1f305d104c60c98130831b064c0c641a5834a0ba20d3c1a705d114ce29e82e88347068c17441a983520ba2123c193048d148e29182e8885b14cc17443498a720ba20cec19d05d1090e12182e8825304a417441f783ee0ba2046c349085a02343cc4395875a11621a4c08d12260686113886c811b02342e685b70d5d02361a48bd70d6a16ec47683af08120a0c04687d100de00c40d082b70eae22ac37282cd07360e521a4c3490d6a16ec3e883bd0b9f278421ac6f1178110b6419834980061f42122c2530c56194a0fac02503b71164196837083432fe452a8bd683130d24566414382860624090417d80e204143e2411582fa0ba204cc43510a1019e1ce822104521bec2ae882b0b720e841ce82290df608842ae882310522d7c1cc83a1073a08a437d8221044e1a1c2ae882b1052208c542804b0b9e320c051809f00ce170441c406790460b7438b897d09ae20bc0ed8833022a207c1cc809905d2326c0fa81350aea086456688370e26091440689a50342068c629833b09f6019c1bd40998aa230844d38c9d0e0a0d4c21681d3128a1d943058099080a177c36846fb844224942e487b68d0f207408187de81331af434382cf0132123237bc551093a119a377c0610fa904be09780508dd70fb449f46d7843e1eca0fdc53d048a18d40fd86dd11211b261228591064d0c8e1a783228b6b16d41c7444983b22d62089c49d0812) (ReplayFast.packedGroup 6 0x139630384e489c3181c27045738c0e15ca213c607084d17ce30c85f2883f107c2f943a7874e17ca2b6c56d0be509ee13d85f284eb09d42f9427384e617ca13ec27d0be509ae13585f284e309c42f945698ad217ca2b0c5610be513ae27585f28c2b18542f946178c2e17ca314c6290be5187e30f85f28c4b18942f945c18b8217ca0dbc499036d0b262f282c881cb0e7c0724633861a1b7217dc1f30f5d0a3614682fa899b000c26644a189421a02040c1f3010118be26286668c43000c5ea4449895a1122032c27100c917be28685ee8b7f089c2df41fb861a07ea2f6c3a90701016602c85c6868308041a0421b8162086a1e0c3c1108117ae0fb87aa8bc302c443a4535816214d2017c089005d1036297840c8523148414844b7811a12da2eac4cf17dd12ee0588948886b12ec21a45cf8d6a170e26788628b7f08a411086868b6f28f44b188948b4f149427c41b38366225a2c9c8ad016222aa2b7c7a901621e9220cc4190be514b6113852c8ab71f4c05887d08a5b0604276c5f30b6e1f4a271c8930162223a26fc3f90bc10ece1d985f288270c34209401b8346006c02d44d98b8617ca267c227099d13560fb84c5015d133e41085f30b6e2382264c4ed0be510e621c833d05760d9426789fd1402104c15644c7968217b225cc90500a316dc02843538402111c1a944b38c9e168a244c3b70391010638e80410e7d0bee3cf828906d616b2061cc450185098e13182fa800300042ad43b188f6159c2af88c507da18f41b5859300e60ec411b446d843e114e2bb8834886b12e405888ad09662412215c221106d070e0f881c30b4e0bb424840ed90ce14dc29280ec88531f0420dc221045218ca0bbc3f31419032e116822f02ee0304065441781622e7a1fbc0b10fa50f1e1f688e0878b02c42bc844705ea29421cac4170729002e0058060860b159c2d2400b81620c14470830500160efe11083bd84520ed63f5800310510ec620d895e860b0c141e3806086bf05c40b987ca8017002c2f9806106be0edc3c2435f860a2d8c1af438d90fe0c221afc00b0f0a17ca182c00b0be60c141da838d004214c41af438d801617cc1da852106bf219c3c2435d91a20c661d687c4860b0184182831906be000c114835c86bf148431d870686bb148431d87ea86a7043c1504319860a148431d80b111c10c1618c8304824708b4117816f02450cce0e88b5286330ed4199430580c21d54076c3c3076e0c62005c0b101da0d4c005841f08321d2c4a48061021e2b3c042c22117c1002e04280ed076a002c3228304810b02141e1869086a702142968691198d0cce1fb8a6281db03b419982270c86218a199c0ed0162190c47040ed81621b341db80ec860b18640e0c58d0bf906f638388e0810b0ed405885610a4214b42ff85fd010a11142d4866901d902162b083b5010a18640de81c10f3906f6290852d016203b638888e0810b0ccc21e83b50ac2148418285a9083e06f4039808501da02ec36643338a42331a182c521087e331a17fc1290f310bd60c0886e859f1fdc161c0b10fe90ade1d28c0c84bb1d2c45a42558b9a278a11dc5bf0be5077e23085768277312442141398ff2000c41b40cb860a1a32041c577106d014606582d903be0ef409d8153010602c42f9823b00a216f42dd806f043e328a065c1df077a04ec04180b1019608ec09c88af120e0aec2698b250e86175419982f705fa0d7c1d74139877a264c2de8c1f09a604e211dc5f30b9a060439088708197032c0374215910e08ea065c13b0be6087c10a8551019508560588af8819717cc2e681810276087c06585bd1039032e09d81df010617cc06585bd106d032e1de85cd0c6216f42dd882b01962f8c3828765042a214c2f18b2f0c8508562ed80cc83bf324c09dc0830be617340c080b10fea04ec4718bef10c61fac2dd806f00c6235c4508c1d077e043c42586f111b628f438989a5059e06e60f98089054104ee05887f5010617cc2e68181027621c43ef806f00c610a41de8642827717cc04180b10fea077c10a87f9037201bc09d89e103e616ec45782a111e230740874215877a18c42de85bb0622315430085ff07e2085403785bd01621fd42f987e10eee1f6c3f686e104aa1c7c29487f1031330840c489a70e0a04fc105835d06a61d943bc41df8be60ef405887f50b9a077c4c98089048216f42dd806f10a615442f186bb0fb61fb412b825509a61fc42308c210e0a25143b28c7516f60e343094255877a02c43fa85f30fca3074028421580c610d20efc083077a1fe4001813b0b76173a09dc06f010604ea0dcc7f900de04ec3fc806f01621fd42dd8cc913c223c43628947115d04ee17f85bb11e1020e2f985cd0162020c1e283bd07620efc45088df1916307403740838be617340c082c30106218c2f985cd0302175c09d88690a121e043ab875d0ebe25143b287090db206e44fc806e837317340c0878300de1544230849515e62a8461081b9037f038c198413b8be617340c0878310b2175c09d87df0b7a01bc26a861b103a154426f885d093e0b340ea89f5165a1d5c1ad8351128a1d9414381be83ab13ec288812b08f904ee2f985cd030216f45a6408381060b0c1d7813b08a6075209dc13b01060ebc2ea85f3058617343f589e10de2132445088db18221184429821509b104ee04183af0baa))) (q (q (ReplayFast.packedGroup 6 0x1242049c4c5016216ac10081ef0f6203a44688093004a03dc20e82e701720b4c317409385ea17641db8710802308ec009801100160cdc29c81f7098a00f405880ab02ca052c049844703f2215411b85ab0502111407a80b50bb103c61108804815700f40098337016206742ec835301270bd400cc711044e1baa008c013098a00f400580b10a5e08ec00884790032111c100888505420a7c032c5ab06d60166134824680330bd43888bdf076e0e02008c3370026131428f852f007a002c032816b02ca051c02c8447079a006415580ab002101662628165028e052c0b5823b001616ac02c844d06d60a7c03980f501e20f3400c80930555019628f8013007a0cdc100823b00b302c417a80ab15b6088c49f403d8162016401e801302a631f4019404f926e174201ec0f300b2004c1ee800b040203ec027824900ca00f420087d5014f277c3934065898a05340b2403d8026229402c80f3009e0a2c3cf836b088e00941cc800b04ca00f4032820101f60cdc1ee80b1014e17241e483ed0022091c29140a782a602c401980a7028a047a01ec201007a091c0cf411f8dbe1ccc2518288814f08040a980b10066059424982890fa9013e1008447053e08dc0888109029226bc3f18163009e00142e480a681f7111c08f40f3802603cc223820101f6047e138829f046e11042b485f281f7004c07988a5033a0cdc00580fb0a7211e42bb84d1114a0804223808503ce0a7c266844d05ee172401840fb802603cc452819d00b2054c05880330016147c2bb87d50ba61f32079c0590026054c0588033066e002c2e183ed15d2147c2bb852309b220841b9887080b3004c0a980b10066000c38880f300b2004c0018153016200cc19b800b07da089c438893f09de147c2bb852306e609f2079c013000603ca02cc01300060164079c3b70b85016600984ef0026000c02c80ab87da170a02cc0130292047c0a980b10066040c07987b10aee0e140188155002e0e7c02c833707ba002c05581c10b1603ec26441c1801600942c685f301f7073c27a8289163902ae009814901e603ec3d8800302a602c40198337015605a42c48227039e13d449f411f802603cc081838507ae109c26c40fb822e2352079c0a1020e0cdc00580f3087a03ea079c01300e213ba009c3370016004c08f81c1088e043c1488a8507161fac1f683b70dc205cc29184f5116a0974123859d047a03cc01242918452047a0b9c447021e09c43cf826f06d600941eb81728513175c32c41c19912047e05887f7148602c43fb8013043e043c1e280b1106a047c3cf836b0382070e46e80248383047c138826f021e0f5c21e817398e2109a08fc3c5021e002c19b88b504ba1674050811f087a02d208fc02501f703ec1db83d907fd02163cf826d05120dac27085aa802702c435940098476000631a8009000215dc2fe8085097500060098001098618d4058811f0e96199c2d580730aee0d640e08491029607ea08fc00913aa047c0b941c185da0bc4179411f8c6a1b0408f4173816205042bb8c5e828315dc54240138c6a00240e08012818b00440628ac0802702c40a086b30d1a004c298855f001200041dd832482831a34004800109860bbc08f83bb1741047e2bb80b10bb1004e00486350bf900260b982410002130c0058635016217ec346838707f20fc42dc801300120c0c2d186910dda20fc1a388cd0a961b842f18301073a12c4233401383e20c12004c68d07e20fe40b98089048202c4009818d05220d1c0048011044215dc38b40138282000434683f107f2130c009855f0522047c24882f10701050634683f102e617ec04482410002130c31a868f0abe0a4418181c30282063408f849082e705cc3464359816206f20fdca8518bd05ce31a85e10c0217fc290822118a60e2c2a6401f8a320f9c02b82b10cf1000631a82c50d1a02c40fd8001092610d43fb820102e60c2c50b82c70032007c0b54173816222241a3863509761d4c348832b070500060fd80b10d1a18d41628905115a114c10d824110a6022405886350412087c3fb84c5040222241a380010bb23334477400184ae178c05887a91126002c2bc84090736000437c870502e61a943b486130a96169436684ba82e7095c2f1822f00be033c06a83590865000612b85e30d461d9425f8a6d0c2605cc0b78000864f095c35187650c4612fc53686e902e600020fdc6350d1a0c9c3da86fb011216440fd83f10da62ba2193c2290d1a15c419384288ae318d416286dd0fe10b1600582c50a560b6c2b8855f09651b7631a8889058a1f340018221105d0c9e00583a10c6a12bc30682210e8a1d1c3a786a30eca26943808a8f064e090402985e30c462bfc36e888902ce1b3456d800315d11b7614187fd0bc6002c31a81670d9a1b8429082910bfa05b41ee8231019e2ada366c3f1119e285a193c3270aee1f6a193c63511120c9c31a800318a61802362c003105d1af63e386bb8fd61ad600187068d231314510468d81621a0647082210aee20a2334c0030d2d199e2618c608c9f18d458b464590da002c43843738ba621a217ec63d045221ba024c2fd05ee01241b941bf8aa21d5c3af89450eca1b644968af3037e2a8231ec0510f7504a609487028c33148c0f546078ac216a222ec60708b9150e30385428503181c14044238c0e108a212c6070849) (ReplayFast.packedGroup 6 0xc06111827104fa01642c984e30ade0b3c16187f50006146c31488e10602246428b8a9107d21c1438486e50eba17c42d885dd10a609ac3608a1300e615a42f985c108022f04477839914f50c06111805904fa080431488e1000609c40f0821b02ce014c1808c3309f60c945cc80690216284c02287530ac208ce3b384f9001e08ca1b2c3a911510c06111805911c2126413884610e0a1a8c4a2830107320ea447782cd148a0f4c1918c1704161f2c1af889a860309f4314820100b222a45b184bb064907be13a81ef017109c61388300869f087c26c808b10690ca604a829284e3088c02c815306521fd41ac822302a60ca43fa805904fa0d3c0258c210e121d7451a891911c2264430f88b711520dfc5d687cf01720d1c2b682708653088c13e804b00061184100862909ba092c194830f0b0604d42ba81050ad2169427d8365092e276c382894509160b2c025854513fe1c1a1b2c27d069e18a42b4820109ba169414c804b0a8a00141b282470c222d0a1b2c5fb0b9623821a7c62513c10ca6100862909ba0c3c14f420f928a291437286a308c20b3419183d3041e082c1c985b106be08b202bc057069e0ca2118c19701a608c21acc50d0677019c19743398a2e0fa4027432f892e28c2192c5fd07f20d1c1b78606861f27c42c14017802e208a150c4a90a1a019c1874293826a084a138c5f30b8223f210ec0510a3507f610e851a83f325f43f941db8a660a820e1c08b0fed057e41a80b1106501661808059001609f41d38061021e057c1db863b0786117c19788c3157a0dc20afc05904fa057c1804111821e2af4222843d0221057e0af86b500c1057e1d38061021e014447083b70786116420f8861157a02e2084c5cd044612a425b405989b201642158108822304440cd845b0c420ce402e41098116246202cc4d900b2076c180827d0212023410085cd116a1762084c05903b60c0413e83a70446070c0fc81fd02120b740af41fd80b209f41d38247053507e62e681f303f1070e2e683a70382070c0fcc29f021e17620e1c3a703a20b7420f85f30a962b6411d41c183e607e202cc05904fa02e4088830104ea0b741d381c106d618540e141c184fa02e4138826b03b60c04046811103fa088a02cc27d01720c0413583a70382091c02c420385ba29f4310833b00b9016618086170832076c13e80b9022209c4135822300b202340fec0530bba28443ac83991579016613a82dd01720e9c1b585a903fa186402c8ae883b70a4c180815304fa0c940458033074e1f4c087829f10c207cc10081db021e0e9c14d85f3048e08ec27b823d110e0b5c47041db821e0a7c1008a13075a080c1d581da864b107c180827d074e0c94149c27d060202e4276811105262af2192c861021e13b2180c32506020cde26c87da860308a4180432584122a14180432187e61c5218ac3670c6d0c161f687528603022c180830389b220d2180c08b05fb087c3fb427d84fa0bce11382ec84fb13b413e815300a20bc60198bbe84f70d9413d864085df12a43d042ed89b22074110823485cf13ac3c3427d84fa022c63b87f6854314a4370427d844a0bf211ac63d10dd088e11a827d0f9a0a8411184b8854321a40458b48825b000c13281910e4604b442a42919776099412e403d876e00f20f2c3af03c902a607c80a9058e0df213ec82110d109ee008845484870fbc0878394846f13745af804b0a8908d6111890500a21f32111c7cd0452088436287f083df1d2c6424025804a117a0f3c61708b5070e22d80110b5107060888b4e822b09ec08a41a78b7e31f200dc01b034d067e44584fb13e90586208840f154e195c28a8321086d05761d3810f008a02e414f820105ba07b40b0815d083e17cc3c7847c81cf1d143b2874f0e0200ac0734187869a10bc48f4155873a2d5200fc34f003d05364a784b7120a12ac4564145885604341138870822b045411a41338a0e1f3a096c1490265047e0228268821b000c3ea40218486137c0c38b570a520082083c00b0162246407dc0030855009600880250b520f5c213861681ef08a43fc40f580161f52055c0ad04b900f645a8247021a09a200cc2570245004e123805d04d20dac0cd4011802216342c784f30b12152c01e8013066e0f7400580b10bb200641a988b50492019427580a70156066c022819f02d614e4096805c815702c40e6810f0b1a162c03980f90385029e215857f0bf1024e049875280cb07342708583008a02e2008c03d0022019407887068127088456d406581620cdc00883c70ea501661a9800b04d602e4123836b033e066a00cc019177d004601e80b10bb2147c009803d00b2148c18b801100ca16542cc8597007a004c19b83dd001602c404988b50156029a05cc27504e601ca053c249021e0094086840101f201cc13980f3014e10aa032c0130a46002c05c844704020d4c03288b481e72464456890517721a6a05cc03d012702c404980b5844e29aa02cc0b109ba02cc3718059118502ce26e8365088e260a054c005007e02ec05983ad015102ae1db83fe8127105c41a4059820e113c226884e8023004c262801100b2111c26483f5089e03a446180e9157a02aa02cc0110a46004c262803d001608ec049859d089a0dac222836501560a8402c829e81570e34074809b19860c5204dc0b50136027c03982d30296)) (q (ReplayFast.packedGroup 6 0x3ce3fb88930f52146c0798017030208d40db87d281e7005c00f81890445039e0e3857281ab1d74384801f17ce088a041c3eb0562325203dc42708b500f62b784e3064e214a00fc223003e173400b807b007a174c05b403d80f600f4377407b844600f400f801700f617a42e989c704521d5c3fa87650442020c22385770fb60d4c10084c5048e136c45a88cb0b55020e00b822300af174c02b407b807a007c00b88210c8a08a43fa800b01f61fe201ec01f002e088c2e6803d0bae174c1f4822910f2088441080670ffa01ec04180b78aee1762041c1a7076a106c1dd81970aba1f6a03dc5d714aa1d8438083e90eae1d9401586e5081224f403d82d10ca619cc28e403d8446007c00b85cd104208a403382210fea1ff401e8ab918fa17643ea87bd0aee005431a8497065e014c2e485d109f6146428285e30bfa1f241ee840907c6039a01ec2210452005c01e8083000204e2041c0170446019c01e80830ba21d1c4d28221045226ec15780b7076a2d1420d83e30ab902de111801700ce00f404185d10e8e26944dd82a3055e0cbc28c8a8f0e9e1c043a286a30452208411087fd08562a1431a81e10402014c2f183b5038a195412483830afa0a7a041c221002e088c24b8001010500f60338229002e208411185bf016a02dc3ef803d070a0f8c2e8803110ba1d1c26e804b134a26ec2e182af131d02de11184970079015e2bb80b4807b005c41082210aee207200fc17100ae007c01e80718aee31b201ec913002e175c11185170ade138c0c08cb5138603541f4885311c2087c3e9815f021e0edc148401f8ab601c402b801711c2060465a8913059e08042f4803d002e060465a82230bae238428b856f09c629541f487570eba1d7c3b087650e121c040998593003e02dc13b84c708e60b841718b7f00560f3c21d840901fa040447783770ca60ea40d587c4816f1d9400b822308c6119415486550c9a04ec202407180ae005c28d8033059e244c0c08cb50ab6238410085e900e200f601e835280e3088c230801711c2080428b85e914aa0fa413b87570eba1d8407984930d3a251438487011322012c125858308e6151409a8071055e27fc00280b704c60b2c07e8095069a123c601821280af015c0b8c0510ab5015e10782230ade138c00b8181196a244c05f800b0012090423088530bc6015c24d83f7043e057c0ba85930b9230c44778409059a0c8c2da837501aa14143e58171026e19ac27441758446126c00b846111c2035428c8505022a11c4382866f18ea0a9c6174115855e2d1206ac0170bc6088c57187050e1e1a8c3378693046219340eb816f00be096c3294057841e005c0c08cb5017e090442988e10ab6005c28d8257030232d448982cf0402178c111800908c2002c2b784e3046e164c24c80570a3214140e286a70e121a5423882af07020ea447782cd182e0a9a02bc0170bc6088c23082c918661c1438486a3045e071406a82b100ad04361d7889c817f244c47086350bc101662e788e080870a6c14b862503e61fda00bc01704520d3c00bc10d002e09f402c822307d2010c08a87b303e605d43fa8629017e1774029826b03220a6205fc3e9017d0456086801704fa016411183e902ea04543fa417580ce0bba08ac3e90c52033402985dd017f08ec24b80670cb1010e276827d021a005c02c8223017e010a082c1150f9d02fe02c810d07d208ec08682230a120aca021c2c30fea0b3c28d803311c218a41268043019a214c05f810b0f9e041414585690be605d424984c509ba067427d85a906de0cb4185832b08420ea41be419d88c217741f48b3682eb16942d58c4f033a05641b740bf8c52033442985dd00860934470856f09c60fa414f8249017201d402281c30926131426e84610b2608cc2818515017e1c1405d894107320ea404a88ef059a0ae434f813d089502fe23085dd0d4625145bb822f045a030405f81750eb60ddc09f8a448467177459b41c3861e05ac0ce82e6821b0c0c1148303038608cc13e87f9021a10aa181c1c3046609c648c80510fa908ce00b827d0c3e1b2400b827d0c3e022402881e904662a143d141c391c61f1c0e1827d002e187c0f482331509070e13e861f002e07a4643801704fa070c119c61f03721cb408580b8841f2464058891483ff0ea43168c9902fa02ec16e857b0f9d065e02584cb032e02ea099c4cb116e1f3c0f6813283df13642ec41b78096132c4c888b7032f2eb416e8132802f005c11d4005800a1d9a02ac4f10d420a1a00bc055002e05fe26c875880ab005c276404383de0a640bf829a802f09c413e80590446083c02a8229092e005c3f280430ff1005e0018497002e0e841108339106d005e110801680ab083c111805906b2083c114820f04420cdc02c827d04e2083c3fa82210c3e000c100882902ce015427d8b990bfe2b6c2b085a906de021c034810b0466284a02ac27d00061fd40f0822300b209c4107849700a6106c1d08221103e0a0c3fe846108de1c1438786a30dca251434985c110060b341e9832306be065c11880550b6217940db81fe86031364636420f869e083a10ec21f0605083e02c822306023084384875d146a083c0288918841f070c13e861f0602088c61087050132014c10e808b044612542308945187a09c402c8893115a1704477839b041d0c9664c862d02d5) (ReplayFast.packedGroup 6 0x27c358817b0e2d00a611180170bae29043ab875d0e1228441cf85090c4e00a406084650f363142059c10f003e0644391826706b902a600f810f01f6028e19f81b8804f005c41086ef00ee007c00b82230a12028c11a81f30ff617643ec829500de24e424a8551043231643ab875f004e06b435187650db2037c19840a3802e173403b82230bae176450885c90f7d01de03b82cf04aa028c1db8077059e1fd400f87df131209342238a85014b22d43cf817301b9028e03b87b280f3208400b407780ee0b0c00b80a3016a0bd203bc0a5076e007c3fa81f700ee137402581590ffe07e44394077814a0b0c00b80a305ea1fd403b88210446040c1c282d303be0edc42e84ef0356052403c84c50ace124203cc017044622543a786cb0e8e252c4d28745128a0e7c257878310b20edc2eb82cd01ca121c2ab816112ea01e2052c01701d2028e00f87f503ee01dc1618447014a0edc0878003053e0c840e580d509c615bc28d8593014602cc18280a88147088c223801f019a014c0e580d503ee043c14f8249002e000c1db83210bae118424c80a311de0b34075875701520f742f885030a2a032c400869e819704fc09e80cb054e25e2054c3b701521162075c2cd044612642308017003e1a8c4a289f3148a121c09e81b28147072c22383b7021e0c8400f81f7053e03340018017074614d43a9837f01d61e9c57380a3050103ae00f801701f210fc14081cd03d50356223801f076e043c190800301aa13541638221003e02cc19088050126191c22c40d58442088c24b8461088e007c0668003002e07dc087829f0492014c1db85d710460354401839f112a19643a283dd0eca2c6c22c40d5802e09242eb838500521d5c59f40b38a4602ca014c6a30eca255c06f822f0c1e030401440a5858602943e940b38abe1e1a052c7f5088e007c0fb801700ee175c052833d068202cc13d84fb0a9610045c2860a814b005c3fa844704460b0c00f87bd0f8208842ec81c10f7215dc2e487c9112a0b3407287450d4625143b28623148a28ec3048cb70c3901de3fa800b002e208432287f9020e03d2031c5c30d76015a006c24d011210b40314001803e005c0068003106e208c31a80010e5a012c26e830e801b005c111801f10e2217440e8687085a035c02584dd0812120425281690a96125c09a800d08cd015e3e388e100de015c11188e10586142400b84cf046a007c2eb8461092a1e4c1da81bf14a9015e02b806f11c1015e02b801711c2179c16140638df618d40f086330e5a06e408580eb0035015e3f588e111c6018c450401f80ee08a40a08057002e052c2eb801f00ee088c06a8a851572223450887eb0fda0e8405282d681ab005c0a585d7003e01dc1118a1102820b6400b814b00ee088c06a87bf0ba616e206ac14100ee0e8402b810f00060e7c1cc8175003e15e40a585e9031e005c2eb822314821d7438480d502b6152c09c882b0bde0abc16f8a4903a20d741be829717ea201206ac0570006035411180170296175c00f807714821d74384814102ea0e641d0839f0bd2091c09c882b0bde0abc454835d06fa09a409d80f082eb015c35e80768283050406a80770b9a02da0adc223002e052c2eb801f00ee29043ab87650af204245fd8a230bf1050602b8017029601dc111841b02b6174c0a0415b82b6072a06ac0d50295015e1118077002e015c0a5415b8296007c03b82a10445052e0a580770452056c377813902b605d41da83b702f2000c32187f882f3056c09c801f02ea0ed41db810f05b215e43ed8837067e0f0c22f88d3186a0df20bac017104201dc00f8223103a1a1c2db857682b7088c00f801700ee20842bc81090a1a0e84306835707121d143a3874f0e9a1d944d287010db22c342f784fd0bee06c4158813906ae1ff44cf8b7301b6056a0a5c0770452052c00b8821027205d442e87e51046000c377417580ee05d40bc86ef003e15e400b83b5076e000c08783c10ff20cfc1e18867062a11640c9879f084e081c14f4179802e208443885c307860cf41bf417598fe1f6c0e58758829704e400f80770446143419d814b0aee05c62dc882a8297088c03b801f0a1a005c19d8579021210241ce8a6907121d143a3874d08ce1b943b289a50db215544f2846f0bee16cc1c7840b05a104e611080778272005c111801f00ee175c598806e80ef04e402886ef002e04e400f8223029604e402880770f81052e1ab89a700dd04e600f8017044604e42ed8070827304e43fb8033002e23840c082350bb20edc64c824e827707b40a5818b0ad6073a09cc077115a007c1ab80170a361fdc4708579029a1ea4111850d134e1f4c09c847508de0ac42d785b301fa04ec1f082a882770e6c00b8409003e03cc3bf86f90dca08341c84139802e1fdc4568579029a1ea444987050e1a1c243b287010e6203f41cd81ae81fb005c0c0823503fe23ba079c9e512fe1dfa03bc0f301fa01bc03b40fd802e007c2ed822281e701dc02882850f65035600b85d7003e2cc4111407785b2088c00f850d002e224c3d480f30bae29043b1875d0ebe1a4c38486d901aa07642568077163e11240ca8a8f08ea06642aa817881ab03cc00b85d7003e088c52080d50fee00cc4708017030208d40db85d881e703cc00f81d90446005c64e846c81e723843fb8017030208d407981cb0ddd)))) (q (q (ReplayFast.packedGroup 6 0x14dc00040638582000202cc4790001015e23e800080a7120c000404b8a5e0002020c4d1000100e62958000805f0aec000402789ae000200fc4d3000100761ee89c48037000416d8c3a802f000422382db0a5e09341d885a4801b11ac000c00d0002224c02887bc801b005c00080a9003e003400d88e1004e007411180010036005c5a38058804f238c2ea81e90f8d006e00685bd003a0034000802f12321f4c00b801f000202a404480bf0aa2009c3d482230036126c3a880530bc617244778409165e1a243b4876d134a1b5457184fd07f6142c153402f803a088c0008017001a006c01385d707d2295438587570eba1d8437289450e121c045718515005e22b42e488ef081213a44db402f801a0074000801700361f4c013822307d2175c08a870a803b15dc006401b80021fea006c00d10520004013821f00ad003600080a5001a006c10f8017000202a4028801f003a18c40448b570b222ba400b80010152007c29983f90a8d007611182c3092a005c01384610002060400f82710166175c52a8509037d006e10f800d0002005c0548027003e1fdc0f9801d011202fc10d87d3003622b425e8c1d11de0ea4192401b80021f4c00b80a9001a007c00e8089017e15443fb81f30446264401780530dd21dc43b486ad134a12fc0b68be311521abc27d801a805f00044c8801f002e02a404484df005e22a4134874100822d8c392402f803e005c00080a90112137c04c81f3199a0d1c2fa818506ca006a00ec0010fee1ea4111800d002e009c48c85d714aa1d5c3b087650e021f4c00e88ad093200bc02986e912f6155c0418654805f0004456802712320fa400b85d70152007c0f981910fd2150c01783a9002e0004054801f032207cc3f48017000202a400f81f3064a302c2ca81a8803b000448c8223004e005c52a87d30eae1d94351876107d2175c00684610e761fdc3d48181003e0b6400e805304ae188c56b86e9154208bc12885570cf619f432f86990f1a194406780d30072078c1aa807e803b012c00b80010152007c0f9802703221fa42a184dd049602bc187897d0aea1c7411c80911331003600080a5043e01bc00b80010446007402982570bc600340548027003e1fdc48c8089017e1f4c2dc88ef08122ff43b8876f0d5a1c041178063019a03cc1cd80d116e5018e00b8001036e02a200ec06f002e0004054801f0322003401387f7123207cc00484df0fa606dc07e836d070a007450b87950ea6061410a89410035007600b80010152007c0c8801d058e0bfc17d400d8446005c00080270bae0fa452a87570ec21d94380821f00de1f4c3fb800d00a62ff431c400d802e0004054801f03e6009c0c881b7115a0034017c8ef00430e6c562400d8002005c05481b703fd000603c800110b200343de800304521f82006c0790002088440f4001800200bc013822900c500060178027002e088c2e6801f001a082406f80a3092e03542f48021045220ec3ef8687073a0f8c089886d133a000206ac027002e03541f480670511037e006802f004e005c111801f0006028c2e480df0ea207a4114805301ae1fb42f187f5073a102437b40df8446125c0018027002e03741ce85d10e8e252c52a80f681bb08a42ae40a38aee003600680b48043009c00f8021002d0036114802f004e005c111801f00ce2a1411080df106e003408487f50ba21d1c4d280a301ba26ea051c017004e007c00681090ba21d3436c874f0e021d143b280a281bf2a140138067002e088c2eb83e9181221e424b8133083503761578b450bda328a051c77b0266208c0d781ff105500be00b8759005e03a2010c7c308ba0082017c2230b9a009c00f801700ce08a435980dd0faa00542bb8053005e172405187f481bb009c03380170446175c2a08c0881ab005c4108870819b01bc45640cb845e2b245fe40b38f5201443b940a5906a01443db40a382261f22014c2210ff9009e01387c70052009c02888e080e32a14051842a805308a401480270d7900fe08780030ff20cfc1b440298b86009e00b8027016602a2013c03f00a2043c1db8027003e02cc014807100ee244c12680a5004e007c01f8051016600a4038821f02bd020e28a8082818309a411f4071802e01441118b4700e102ce114802680ef0ebc070403f804e054c10f87750d6500a648c80890621009e00b8027005220843ef402980ee088c01380b300a21fdc2548017021e007c01487f90a120a0c3bb8a850bbe00fc3ee409d813a0b5a059c0270f6500a6044833f07862d5c0ed8602804f009c0148051002e072c17a804b067a007c41080b50ffe13bc5d680ef0f5a04a2054c181046900a600b80e9004e07943e9801f050601dc00b822309521bbc28480290eb21dcc3dc803f92721d5c3af86a30eca1b6457e80df066215442bb4029803e04b43ac402780ee009c0148223007e005c2eb805105ea208442e80b502060e7c508403f802e20844638870805301dc2bc802700a2053400f80170446043c051802918ba1ea428d88ad1232175c3c0875d0e1200fc42982570c4e030404182a908dd00fe00f810f03221c8c4698268805301dc01382230af201440a680a90a12005c2eb8003003e07cc141822108362904508877b0eae1d7c1cf86a30eca1b6440180b300a6037c31183310a9615442a780290492093c16b835d007e) (q (ReplayFast.packedGroup 6 0x267c3ad80ff16e500861008167068a01b200fc1fb037a002400a85d9003e15e42a885430042246445688350bae29541ab849f0eae005c3b281f30d522a82010c0270289007e00485d9002a02340158201003e00bc48c883514aa1d5c3b28021048e214c025812b02961ba41a28aa2804320d400a88ad1232008447783a9006204d43c4809f14660dfc3d383d9084500c6004808d040200ac0b58165008a15d41348ccd022a0ff41ec823c8043002452a87570dca0e6c1668b11041a147200fc0090bb200ac04682010252005416a802f123222b441a85d714aa0fa43ab87610d3a1a8c3b28701004223bc1d4801f10a6095c25f897b045e05b420080bd072e28cc04a81350e3a0a4c090401f801202340158201003e04a400a8ccd031201741a283fd033609a4549402f8856009e004801514aa1d7420d896709460af200fc009009604ac0d1857502c9005e2888b2c802b005400b801f126a01840048015002e16ec018801f126a01343e34015804e23840928014804f00540138003024a1a5a013c069002b005c03081ef0f8e1acc0178017004e018c04680490fa61d6400a8009124a1f2408987b8809305a4013802f01c20e941f883f9055a0122031c03901f9005e00b8063003e079408680f90f8d018e0318083002e043c092866911862a12031c7c7002e0cf40a44017802e014400b87c7001201340ba8030809b01341dc802f003e02c40248a8906f5005e03188e3024a005a031c01700c6020e09288e080c708a400b808300061fac00480170106000c03187ed006200bc1dd84d9073a0fa452a82890ec2124c38082f7069a0552041c069002d018e031817511c1018e00b806300f317245424063800601a200bc7d50d661f4c3e383e900f224942ec820900c6005c04682010ee61f2426c83e90506175c3938b1108121d5c3b0896f127a1d9438080db0202057456240178012127400b407982ea1f1a037cbed001101a6092870680c7009c09580d4801301bc004868080b301e4325404f867e056a009c447040205e41a988b50252004a020c4470182009411f40178a22013a004c04100a215dc00b804100b20edc0518041002e01641db8009016e0bd202cc23b001220d404182fd002e002417a80d300b201a448988ad11261ea4031810901fa03a42dc84e711de026c204839b10a6178c12b8bfd01e61dc43b783e70d5a1c0435f81228107002441a80c305fa0424067805905a60c5c004801700d20104062814701060c240738120818b23bc18b830b0e3a03142128a53017a031c42985e304ae032a061c01707e2333402040098aee0022051c3b30145002605a823b002e010400483b7016f0cfc051c1c901d9002654280170012023402081250b7208843bd881f1056019c41184b50a7e22ec3a2409b8212033c1208041020e181407e83f106f20aac07488a90185018e2bb806280d3035c0c74063802e057c62f815f1509005e00b823a80b30494020402580d2111c1b582050049005e2bb8016808f14445d9404180de02da01ec61f02b500ae020808c803718fc31e4017802e02d40544017802e10ac48c40178bb2005c0158835122600f41db810f18da1fdc084819313ea1d5c3b2801b00b2152c3748853008e04d43c48489115205dc039856b0125011e0848047014613cc031853c80b3049408480cf071a1c74454809a803704ac00d403d802e00ac48985d918da1fdc0848125032622b44fa87610e020fa43bf866c8057005c2ec8c6d150a08843fa8109024a064c41184b513ea1d744b385d1073e05c200dc1090912028c07880e8802f175c2ec8579020606240158835002e006c63687f7027604941008a550eae1d843b28701007a01641fe83d9062e16e433682d316222cbc124854b047a1ca4248405987d2175c666837f070623bc1cc805908122b4c0c3843081f7196c194401782060edc0878185088e03ec00b811f0b720b4c07581310236050424883ed0302163422f40fb876e03ec008837e8037087c00d87f6805717641418c6d150a08843fe813b0056047e1db811e80572a141108125104604ec10085d70506019c52a83e90eae1d843b28701005616e44158b1108122b1435f893d02bb091c11582608037080408180cf0312006c051816502d622fc0a3804505560314039411f821e08041a988b50176047c123400182ba00020c9c1d50001063e16280008317193c0004189882600020bbc177000103b60768000830b10e40004181876200020bdc5a7000101b6036800082f30d840004175856e00020b9c4cd000104be0978000825704ac0004169918200020b0c3490001057e3c5800082b70ba400041598a760002006c00d05390536206800082971e440004127824e00020a4cc0d000105063458000827b1bc4000413b8efa000209cc2eb000102060408000826b318c0004133842e0002096c00d0cfd04a65ff8000824b186c0004115866a0002084c4c10001011e0238000820f1714000410385b6000207ec47b000103ee367800081f3311c00040f7801a0afa07ac5eb000103c62938000809b013400040ef92b20002075cc6b000103a6462800081c30c7400040df984a000206ac9c10001034e4e5800081a300344f340cf94160002066c51f000102ce2928000814711fc000409188ee0002041c125000101fe00682b480f3) (ReplayFast.packedGroup 6 0xd341b5845105ca1e7c0f885a1055e02ac39a8052801b0054015800d0062002400a85d10946106a006c201116a09243a287470eca252c00685f88053043c0148035001212742a880150bae00b43f2839f059a2aac6528745128a30b401ec48d0422158c3ed402d802a00b4018c39f085100b600480030bae12742a8801515561bdc3a287470e9e103c4a2894b0d962e9c5c889ab0da21ae4330807f044200b44114029809e1fd401387f9001200543fa80270fca0b341cf87e10b8e043c1c285d70fd60edc2e880410e8a1d1c3ee86e5128a252c4e2827901ed009e004824d0096111c01580f5000604ac057817906d606940b24019800a1bbc00480270032005401183850f7e011c55540198046006411087b7001200541c287bf0ac61f02011c005004600a401887ed0442200a018c0310d7600dc2e4842b067e090c07640378012043c24e8551050617a42eb8511002e30144b6807d0eae07440e982210eca1ff42fc8af30492038c0ae82968063043c0188035807e01c2018c0790d6a002400185d7009e043c24e82210062092439181911036096412d803515e61da44a5801d199900d600482830ffa19d41d680eb02ee04ac00185510af2005416a8401072e027c38b80350ebe1b6419884fb09fe143c37a83cb15b6060c0a184e4806b2e8c5c889ab0de900c60048551014e0f74666402980521f22017c0090aa2175c288801713ea0d343ab84570eca2bd2014c5c90bb1008e00287f50046009c01480130fd900a63fa80790027002c0158012804f1fd43d9800500561764223801502e622940048085019a0a32011c7f5029a101c54240198fea05343d9400d8a96067a002c019001a0874006802f0032009c0118031001200a4429803d002a22b424f82cd00aa0e6c28d80330fee0d5c44987a911c2001437c86fd0dfe1b9436386d914de2e041a58677025a144c2fb8048800b002401e849f059a01541cd861f06ae15e400a80350e6e19dc01b804d049209d405c82dd008a042c0028057008610c45c9831b06da01740474057812e18aa026c009093e0d5c39b867700aa01342a585f3080210c45b983e107ce03fc3ad404d80121cdc355871900aa121c24685810b5e082c28981228063003400c803080870f841f3875a806f17dc4e78548806b002424f82cd00aa0d5c36586db17020d2c537812d07ce24ac2a480ff006e1974330866304a6074c0b785530cee04fc0dd8738805f00240118027002a00344568357093e006448c83e9005e28d41838034805f0c0448c8015115a00bc4298a57006b1d5c3ae875f0ec2251436386d90e0200d401cc39b006100d600483e906ae127c3d4843b0862152407f8031059a2e041a58403050e04b401b850f0cba06c433140318b8223ba017c26b0322041402140298c3e09041358c570c022a4c069400d803213645428009003200c401e861f004e013404c802f0a7e259c110881b09e2003405c8075001200bc40d853f12ce13c424e83570e9a1b6433b828302a61d14014874f0e021b2c37283a10b8220ac166834b00722e02006c0090742005429f874f0d960a943a286e50c3e170441582cd001a00d45378810801b00243a786cb06ae0e8430f849d0b8220ac16680350019013600c817e809300dc32e86610cc6025c122403994de00dc096865d125603fc331403580121d3436c874f0e021b2c1ab83a1093a0c7c49583330b0d00c601380190bb22a1400a828302a600bc0148009074214fc3a786cb054a1c043a3894b0e8a25141ab849d028a0fa41f28b91174a30242a4843b08621adc2d780ff0de61d6c20a8ba91705009e00c8031122600d426c802718bd00d63e9803180321364189801900462a14013c0090c5200540158201004e166c2b487ce804f002431480150056080414f859b0ac20192011c01903dd007e0048551080a0d5c5c480230b0a19dc289850103ba1de43ad899f01b22dca00cc0190412007c47083bd004d007e004801f0032082400a80270006172401887a9112622b428d88ef1862328460e82cd0812244c05f818b048202241a38853090a00e42a5871b0d5a01243618035009a017c324825b0cc90136004813708d20462024c0090dca251453d85b3094d00e60048167031600e431a8003002a05ec39e80ad0e9616a41b7808700d6042c395818d023a03ba018c009005e0f8c06e402f802a106a013c7d30032002401383e30b921f22013c0150f81007e00f8019001200542e480270f52224c48c88ad11de175c6508c31059a102454a85590aae0fa4569828f07be040407f82f8804f002400a85c9004e22bc1f188f0804f00242e383e9051208a44a84021824e015a00fc009002a0064001815300661f0425182bd0e8e252c52a87d48033007c2ec801918be007c2ec8a850033002400a80270aa200843d48893115a238441a849f183a0d5c01788ef0062214c12b85e300de0f543b8876d0a26140435686d9003207742c2403184820ea4666817d11520d1c622807280430084383402780120054046802b0c6a00e40c582010b5a0cb41a24021801200540108551093a00bc110882300ce207c3bd82bd06ae1d143a7874d0eca1c0436c8405004d00be00481610112137c0f9812b0266037c0d1805b0aea0202010c009002a0234015863500720082013cb890b0a19dc289850103ba))) (q (q (ReplayFast.packedGroup 5 0x34400183f9096615742a58a94801f000400d4005800a003c0008a42801f08a4002c00b0002001403380a9024a00e4456400d8002002c092885c800b001411381fc800b000400288210002002400585d70152049442e84a31811002e29680010f75001e00082ec800b21bc26c800394d60006000808b000201443e3800100060ebc2e685bd068604f436b80a48007002400a8001016216ec65c87d08003000c26c80110006003400288e1001220d408783b7043e1fdc00080ba800700340028011002600cc00380030016231c470400b801e2462001c009002a000c2bc827f11c2027400a8489049e0564097803b00421c72003c0090022004c0018005021e003400a80771226002c1c58017048e099445a80ab04ba07c4102814f0142001c653401780120064005810f0096093445a826d04de1e7c1b5802503d60edc270830d062e0ffc03d4013801a20d410f8005001a00544568011021e20d4009801d002e24642bc87f711c20cfc02c810f002a0edc1e188d306e2117a00bc009093e15442eb801706b60d4447080090f52175c60287570eca2a843b5825f0aa2182c3ae8893076e00bc1f983ed0ea6139c57d83d10d2a11a4324401d906a31b447080090fee013c48c85d70aa20edc01188530dd21da44a5801d06fd008e004812b03e6043c0c88723049209a45508045022e1dc407d81628027001400680111226008c0098c5e8047244c0138c5e802300343e9400f89420022006c00d09b22a140048005001a008c014810f074e0004008826b04ea02e413982dd061e10ac0388059063222a408885fd0166080c04880930886003a008c0110af2043c1d3801514260a7c16e841f03ea0edc1df400f82c605441ed800f019100a60028023001a00445428029005a02e44698706805b002424e8579021e0e9c00a8a13053e074416e841f0be607d42a583990e921592014c153021e0e9c0f9829f0172088446983b480232a1408783a7005602340088a78804700340f7401184020e9c05c836b00da16ac00881e6801b08a40064019821e0eb4638400d8012001400a8023003200342a8849d005200b43f2839f059a2aac3a28945185a00f4338402d801a0054001802d073e24ca016c009000612742a8810f002a2aac3a2874d128a1b645d3802d067e24cc1668363185a30043388287091a11a41248211036a0a7c34281d10d061ada016c009128a15444578837059a30b43388211091900a600280230032003401b8028801b00a43fa800b001a004c3fc400d80121fd4223810f002a00342e387e5073e0b342e882890e8e1d3c1ee894b0d9627d427d82210fb60394200845908b6) (ReplayFast.packedGroup 2 0x89c00480010006127442c800d074214fc3a2874f0e9a1b944a287650d961c0436c8005003e0bca002c00900021f7c00683a1093a04ac110800b00120004006800f000a21c434382cd069629bc14382af025a285c077859e8007089c000800b0012068400780050fbe0034438813901ae049401584a3000e)) (q (ReplayFast.packedGroup 1 0x89c002800b0006231a002c0090002002c00183b7016a00340d3839f10e2128c1bf84d907ba0a22001c001001e000c43782250002003c17880038452) (ReplayFast.packedGroup 0 0x600042e140038002000c007886f02ae00040078bbf0007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h26 h28 h58 h64 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u25 := (R u28 (R u26 (R u10 Z1291 10) 26) 28)
  have u30 := (R u28 (R u26 (R u10 Z1300 10) 26) 28)
  have u18 := (R u28 (R u26 (R u10 Z1302 10) 26) 28)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4002,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,Z1226,Z2382,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4087,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1605,(R (R Z2592 u113 113) u122 122),Z3486⟩,⟨⟨(R u14 Z773 14),Z4153,(R u14 Z773 14),(R u14 Z773 14)⟩,Z1870,Z2757,Z3762⟩,⟨Z1054,(R (R (R Z2167 u74 74) u105 105) u122 122),(R Z2880 u64 64),Z3908⟩⟩,⟨⟨⟨Z88,Z4037,Z88,Z88⟩,(R u28 (R u26 Z1398 26) 28),Z2430,Z3295⟩,⟨⟨Z525,(R Z4105 u42 42),Z525,Z525⟩,(R Z1658 u92 92),Z2654,Z3579⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1910 37),Z2781,Z3816⟩,⟨Z1123,Z2240,Z2904,Z3929⟩⟩,⟨⟨⟨Z182,Z4053,Z182,Z182⟩,Z1530,Z2465,Z3311⟩,⟨⟨(R u14 Z609 14),Z4121,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1755,Z2677,Z3651⟩,⟨Z938,(R u37 (R u7 Z1973 7) 37),Z2801,Z3840⟩,⟨(R u71 Z1165 71),Z2267,(R u123 (R u121 Z3037 121) 123),(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4069,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1574,(R u57 Z2490 57),Z3353⟩,⟨⟨(R u7 Z722 7),(R Z4137 u42 42),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1830,Z2694,Z3701⟩,⟨Z1015,Z2051,Z2834,Z3878⟩,⟨Z1203,(R u14 Z2333 14),(R u57 Z3117 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4008 u42 42),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1341,Z2388,Z3231⟩,⟨⟨(R u71 Z368 71),Z4092,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1634,(R Z2616 u59 59),Z3505⟩,⟨⟨Z794,Z4157,Z794,Z794⟩,(R u101 Z1890 101),Z2764,Z3778⟩,⟨Z1062,Z2172,Z2886,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4041 u42 42),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R u26 Z1409 26) 28),Z2435,Z3299⟩,⟨⟨Z545,Z4109,Z545,Z545⟩,(R u37 (R u1 Z1678 1) 37),Z2658,Z3594⟩,⟨Z902,Z1931,Z2788,Z3824⟩,⟨Z1128,Z2253,Z2909,Z3933⟩⟩,⟨⟨⟨Z186,Z4057,Z186,Z186⟩,Z1553,Z2474,Z3319⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4125,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1763,Z2682,Z3656⟩,⟨Z948,(R u101 (R u71 Z1999 71) 101),Z2805,Z3860⟩,⟨(R u71 Z1172 71),Z2273,(R u123 (R u121 Z3041 121) 123),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4073,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1582,(R u57 Z2503 57),Z3386⟩,⟨⟨(R u71 Z736 71),Z4141,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1843,(R u37 Z2703 37),Z3719⟩,⟨(R Z1021 u92 92),Z2056,Z2841,Z3882⟩,⟨Z1210,(R u14 Z2345 14),Z3158,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1358,Z2401,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4096,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1646,(R Z2643 u113 113),Z3531⟩,⟨⟨Z804,Z4161,Z804,Z804⟩,(R u101 Z1896 101),Z2768,Z3784⟩,⟨(R Z1075 u69 69),(R Z2193 u59 59),Z2894,Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1472 u25 25) u30 30),(R Z2456 u64 64),Z3303⟩,⟨⟨Z590,Z4113,Z590,Z590⟩,Z1724,Z2662,Z3610⟩,⟨(R Z911 u90 90),(R u101 Z1936 101),Z2793,Z3828⟩,⟨(R u7 Z1139 7),Z2259,(R u57 Z2924 57),Z3938⟩⟩,⟨⟨⟨Z190,Z4061,Z190,Z190⟩,Z1563,Z2479,Z3324⟩,⟨⟨(R u14 Z656 14),Z4129,(R u14 Z656 14),(R u14 Z656 14)⟩,Z1788,Z2686,Z3665⟩,⟨Z969,Z2023,Z2811,Z3864⟩,⟨Z1182,(R u37 Z2287 37),(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4077,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1586,(R (R Z2565 u18 18) u58 58),Z3424⟩,⟨⟨(R u71 Z745 71),Z4145,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1849,Z2722,Z3733⟩,⟨Z1028,Z2060,Z2855,Z3886⟩,⟨Z1217,Z2361,(R (R Z3183 u30 30) u58 58),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4016,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u123 Z1387 123),Z2411,(R Z3261 u125 125)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4101,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,(R Z1654 u92 92),Z2650,Z3546⟩,⟨⟨(R (R Z833 u18 18) u25 25),Z4165,(R (R Z833 u18 18) u25 25),(R (R Z833 u18 18) u25 25)⟩,(R u101 (R Z1904 u69 69) 101),Z2772,Z3791⟩,⟨(R (R Z1102 u18 18) u30 30),Z2223,Z2898,Z3924⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z4049,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,(R Z1497 u125 125),(R Z2460 u64 64),Z3307⟩,⟨⟨(R Z597 u92 92),Z4117,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1750,Z2666,Z3635⟩,⟨Z924,(R u101 Z1940 101),Z2797,Z3832⟩,⟨(R u7 Z1149 7),Z2263,(R u123 (R u121 Z3027 121) 123),(R Z3944 u12 12)⟩⟩,⟨⟨⟨Z285,Z4065,Z285,Z285⟩,Z1568,Z2484,Z3331⟩,⟨⟨(R u7 Z713 7),(R Z4133 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1818,Z2690,Z3674⟩,⟨Z1002,Z2029,Z2824,Z3874⟩,⟨Z1195,(R u101 Z2311 101),(R u57 Z3110 57),Z3980⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4081,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1591,Z2586,Z3463⟩,⟨⟨(R u71 Z751 71),Z4149,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1866,(R (R Z2748 u113 113) u125 125),Z3758⟩,⟨(R Z1049 u5 5),Z2154,Z2859,Z3900⟩,⟨Z1222,Z2372,Z3200,Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4005,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1227,Z2383,(R Z3208 u125 125)⟩,⟨⟨(R u71 Z365 71),Z4088,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1606,(R Z2593 u122 122),Z3498⟩,⟨⟨(R u14 Z774 14),Z4154,(R u14 Z774 14),(R u14 Z774 14)⟩,(R u37 Z1873 37),Z2758,Z3763⟩,⟨Z1056,(R (R (R Z2168 u74 74) u105 105) u122 122),(R Z2881 u64 64),Z3909⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4038,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 Z1401 28),Z2432,Z3296⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,(R u37 (R u1 Z1666 1) 37),Z2655,Z3589⟩,⟨Z891,(R u37 Z1911 37),Z2783,Z3820⟩,⟨Z1124,Z2250,Z2906,Z3930⟩⟩,⟨⟨⟨Z183,Z4054,Z183,Z183⟩,Z1535,Z2466,Z3314⟩,⟨⟨Z637,Z4122,Z637,Z637⟩,Z1758,Z2679,Z3652⟩,⟨Z944,(R u37 (R u7 Z1974 7) 37),Z2802,Z3854⟩,⟨(R u71 Z1167 71),Z2268,(R u123 (R u121 Z3038 121) 123),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4070 u42 42),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1578,(R u57 Z2493 57),Z3382⟩,⟨⟨(R u7 Z725 7),(R Z4138 u42 42),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1832,Z2696,Z3703⟩,⟨(R Z1017 u92 92),Z2053,Z2836,Z3879⟩,⟨Z1204,(R u14 Z2339 14),(R u57 Z3118 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u28 Z1346 28),Z2389,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z369 71),Z4093,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1635,(R Z2618 u59 59),Z3506⟩,⟨⟨Z801,Z4158,Z801,Z801⟩,(R u101 Z1891 101),Z2765,Z3780⟩,⟨Z1064,Z2175,Z2887,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1447,Z2437,Z3300⟩,⟨⟨Z577,Z4110,Z577,Z577⟩,(R u101 (R u65 Z1692 65) 101),Z2659,Z3595⟩,⟨Z903,(R u101 Z1932 101),Z2790,Z3825⟩,⟨Z1129,Z2254,Z2910,Z3934⟩⟩,⟨⟨⟨Z187,Z4058,Z187,Z187⟩,Z1557,Z2475,Z3320⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4126,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1765,Z2683,Z3658⟩,⟨Z950,(R u101 (R u71 Z2000 71) 101),Z2806,Z3861⟩,⟨(R u71 Z1174 71),Z2276,(R u123 Z3050 123),(R Z3953 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4074,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1583,Z2541,Z3388⟩,⟨⟨(R u71 Z739 71),Z4142,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1844,(R u37 Z2710 37),Z3721⟩,⟨(R Z1022 u92 92),Z2057,Z2845,Z3883⟩,⟨Z1212,(R u14 Z2349 14),(R (R Z3179 u58 58) u64 64),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1367 u25 25) u59 59),Z2404,(R Z3237 u59 59)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z4097,(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1647,Z2647,Z3534⟩,⟨⟨(R Z808 u78 78),Z4162,(R Z808 u78 78),(R Z808 u78 78)⟩,(R u101 Z1898 101),Z2769,Z3786⟩,⟨Z1076,(R Z2194 u59 59),Z2895,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z141,Z4046,Z141,Z141⟩,Z1475,Z2457,Z3304⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R Z4114 u42 42),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,(R (R Z1734 u2 2) u42 42),Z2663,Z3613⟩,⟨(R Z915 u90 90),(R u101 Z1937 101),Z2794,Z3829⟩,⟨(R u7 Z1145 7),Z2260,(R u57 Z2926 57),(R Z3940 u12 12)⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,Z1564,Z2481,Z3325⟩,⟨⟨(R u14 (R u10 Z657 10) 14),Z4130,(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,Z1813,Z2687,Z3666⟩,⟨Z970,Z2025,Z2813,Z3866⟩,⟨Z1186,(R u37 Z2290 37),(R u123 Z3084 123),(R Z3957 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1588,(R (R Z2566 u18 18) u58 58),Z3425⟩,⟨⟨(R u71 Z746 71),Z4146,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1856,(R u101 Z2729 101),Z3752⟩,⟨Z1032,Z2061,Z2856,(R Z3895 u12 12)⟩,⟨Z1219,Z2366,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4034,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1388 u89 89) u92 92),Z2412,Z3292⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,(R Z1655 u92 92),Z2651,Z3550⟩,⟨⟨(R u65 Z840 65),Z4166,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1905,Z2773,Z3792⟩,⟨Z1119,Z2228,Z2900,Z3925⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,(R (R Z1498 u89 89) u125 125),(R Z2461 u64 64),Z3308⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4118,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1752,Z2667,Z3641⟩,⟨Z926,(R u101 Z1941 101),Z2798,Z3833⟩,⟨Z1151,Z2264,(R u123 (R u121 Z3028 121) 123),(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4066,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1569,Z2485,Z3339⟩,⟨⟨(R u7 Z714 7),(R Z4134 u42 42),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1819,Z2691,Z3675⟩,⟨Z1006,Z2030,Z2829,Z3875⟩,⟨Z1197,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57),Z3982⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4083,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1594,(R (R Z2588 u113 113) u122 122),Z3467⟩,⟨⟨Z754,Z4150,Z754,Z754⟩,Z1867,Z2753,Z3759⟩,⟨Z1050,(R (R Z2164 u105 105) u122 122),Z2863,Z3905⟩,⟨Z1223,(R Z2377 u78 78),Z3204,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4006,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1228,Z2385,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4089,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1611 28),Z2594,Z3500⟩,⟨⟨Z790,Z4155,Z790,Z790⟩,(R u37 (R Z1888 u5 5) 37),Z2760,Z3775⟩,⟨Z1058,Z2170,(R Z2884 u64 64),Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4039,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 (R u26 Z1405 26) 28),Z2433,Z3297⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,(R u37 (R u1 Z1672 1) 37),Z2656,Z3591⟩,⟨Z894,(R u37 Z1912 37),Z2784,Z3821⟩,⟨Z1125,Z2251,Z2907,Z3931⟩⟩,⟨⟨⟨Z184,Z4055,Z184,Z184⟩,Z1541,Z2472,Z3315⟩,⟨⟨Z638,Z4123,Z638,Z638⟩,Z1760,Z2680,Z3653⟩,⟨Z945,(R u101 (R u71 Z1988 71) 101),Z2803,Z3858⟩,⟨(R u71 Z1169 71),Z2269,(R u123 (R u121 Z3039 121) 123),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1580,(R u57 Z2497 57),Z3384⟩,⟨⟨Z728,(R Z4139 u42 42),Z728,Z728⟩,Z1839,Z2698,Z3716⟩,⟨(R Z1018 u92 92),Z2054,Z2837,Z3880⟩,⟨Z1207,Z2343,(R u57 Z3123 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z1347 28),Z2392,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4094,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1636,(R Z2619 u59 59),Z3524⟩,⟨⟨Z802,Z4159,Z802,Z802⟩,(R u101 Z1892 101),Z2766,Z3782⟩,⟨(R Z1070 u69 69),Z2181,Z2888,Z3917⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4043,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1469 u25 25) u30 30),Z2440,Z3301⟩,⟨⟨Z579,Z4111,Z579,Z579⟩,(R u101 (R u65 Z1698 65) 101),Z2660,Z3596⟩,⟨Z906,(R u101 Z1933 101),Z2791,Z3826⟩,⟨(R u7 Z1135 7),Z2256,Z2911,Z3936⟩⟩,⟨⟨⟨Z188,Z4059,Z188,Z188⟩,Z1560,Z2476,Z3321⟩,⟨⟨(R (R Z649 u69 69) u78 78),Z4127,(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,Z1773,Z2684,Z3661⟩,⟨Z952,Z2011,Z2807,Z3862⟩,⟨(R u71 Z1175 71),(R u37 Z2278 37),Z3052,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4075,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1584,(R Z2562 u58 58),Z3390⟩,⟨⟨(R u71 Z740 71),Z4143,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1845,(R u37 Z2712 37),Z3722⟩,⟨Z1023,Z2058,Z2847,Z3884⟩,⟨Z1213,Z2356,(R (R (R Z3180 u30 30) u58 58) u64 64),Z3991⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4014,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1384,Z2408,(R u123 Z3255 123)⟩,⟨⟨Z493,Z4098,Z493,Z493⟩,Z1652,Z2648,Z3543⟩,⟨⟨Z811,Z4163,Z811,Z811⟩,(R u101 Z1899 101),Z2770,Z3787⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z2195 u59 59),Z2896,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z160,Z4047,Z160,Z160⟩,(R (R Z1495 u89 89) u125 125),(R Z2458 u64 64),Z3305⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R Z4115 u42 42),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,(R (R Z1737 u2 2) u42 42),Z2664,Z3619⟩,⟨Z917,(R u101 Z1938 101),Z2795,Z3830⟩,⟨(R u7 Z1146 7),Z2261,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59),(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4063,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1565,Z2482,Z3327⟩,⟨⟨(R u14 (R u10 Z659 10) 14),Z4131,(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1814,Z2688,Z3668⟩,⟨Z999,Z2026,Z2815,Z3868⟩,⟨Z1189,Z2299,(R (R Z3104 u92 92) u122 122),(R Z3958 u12 12)⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,Z1589,(R (R Z2567 u18 18) u58 58),Z3427⟩,⟨⟨(R u71 Z748 71),Z4147,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1863,(R u101 Z2736 101),Z3754⟩,⟨Z1038,(R u57 Z2076 57),Z2857,(R Z3896 u12 12)⟩,⟨Z1220,Z2367,Z3198,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4035,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 (R u26 Z1395 26) 28),Z2415,Z3293⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1656,Z2652,Z3572⟩,⟨⟨(R u65 Z843 65),Z4167,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 Z1907 37),Z2776,Z3805⟩,⟨Z1120,Z2229,Z2901,Z3926⟩⟩,⟨⟨⟨Z179,Z4051,Z179,Z179⟩,(R (R Z1499 u89 89) u125 125),Z2462,Z3309⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,Z1753,Z2674,Z3645⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),Z2799,Z3835⟩,⟨(R u71 Z1158 71),Z2265,(R u123 (R u121 Z3029 121) 123),(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4067,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1571,Z2486,Z3351⟩,⟨⟨(R u7 Z719 7),(R Z4135 u42 42),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1820,Z2692,Z3696⟩,⟨Z1008,Z2031,Z2830,Z3876⟩,⟨Z1198,Z2329,(R u57 Z3112 57),Z3983⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4085 u42 42),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1597,(R (R Z2589 u113 113) u122 122),Z3477⟩,⟨⟨Z758,Z4151,Z758,Z758⟩,Z1868,Z2754,Z3760⟩,⟨Z1051,(R (R Z2165 u74 74) u105 105),Z2869,Z3906⟩,⟨Z1224,(R Z2379 u78 78),(R (R Z3205 u122 122) u125 125),Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4007,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1231,Z2386,Z3211⟩,⟨⟨(R u71 Z367 71),Z4090,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1630 u30 30) u64 64),(R Z2615 u59 59),Z3501⟩,⟨⟨Z791,Z4156,Z791,Z791⟩,(R u101 Z1889 101),Z2762,Z3776⟩,⟨Z1060,Z2171,(R Z2885 u64 64),Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4040,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 (R u26 Z1407 26) 28),Z2434,Z3298⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,(R u37 (R u1 Z1677 1) 37),Z2657,Z3593⟩,⟨Z897,(R u37 Z1913 37),Z2786,Z3823⟩,⟨Z1126,Z2252,Z2908,Z3932⟩⟩,⟨⟨⟨Z185,(R Z4056 u42 42),Z185,Z185⟩,(R (R Z1551 u78 78) u90 90),Z2473,Z3318⟩,⟨⟨Z644,Z4124,Z644,Z644⟩,Z1761,Z2681,Z3654⟩,⟨Z947,(R u101 (R u71 Z1997 71) 101),Z2804,Z3859⟩,⟨(R u71 Z1171 71),Z2270,(R u123 (R u121 Z3040 121) 123),(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4072,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1581,(R u57 Z2499 57),Z3385⟩,⟨⟨(R u71 Z733 71),Z4140,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1842,Z2700,Z3718⟩,⟨(R Z1020 u92 92),Z2055,Z2839,Z3881⟩,⟨Z1209,(R u14 Z2344 14),(R u57 Z3124 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z1349 28),Z2394,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z386,Z4095,Z386,Z386⟩,Z1641,(R Z2620 u59 59),Z3525⟩,⟨⟨Z803,Z4160,Z803,Z803⟩,(R u101 Z1895 101),Z2767,Z3783⟩,⟨(R Z1072 u69 69),(R Z2191 u59 59),Z2889,Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4044,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1470 u25 25) u30 30),Z2444,Z3302⟩,⟨⟨Z581,Z4112,Z581,Z581⟩,Z1712,Z2661,Z3609⟩,⟨Z909,(R u101 Z1934 101),Z2792,Z3827⟩,⟨(R u7 Z1137 7),Z2258,(R u57 Z2923 57),Z3937⟩⟩,⟨⟨⟨Z189,Z4060,Z189,Z189⟩,Z1562,Z2477,Z3322⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z4128,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,Z1787,Z2685,Z3663⟩,⟨Z966,Z2022,Z2808,Z3863⟩,⟨Z1177,(R u37 Z2281 37),(R u28 Z3072 28),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4076,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1585,(R (R Z2563 u18 18) u58 58),Z3397⟩,⟨⟨(R u71 Z742 71),Z4144,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1846,(R u37 Z2716 37),Z3724⟩,⟨Z1025,Z2059,Z2853,Z3885⟩,⟨Z1215,Z2358,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u123 Z1386 123),Z2409,Z3257⟩,⟨⟨Z512,Z4100,Z512,Z512⟩,(R Z1653 u92 92),Z2649,Z3545⟩,⟨⟨(R u1 Z823 1),Z4164,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1901 101),Z2771,Z3789⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z2218 u105 105),Z2897,Z3923⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4048,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R (R Z1496 u89 89) u125 125),(R Z2459 u64 64),Z3306⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4116,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1749,Z2665,Z3620⟩,⟨Z921,(R u101 Z1939 101),Z2796,Z3831⟩,⟨(R u7 Z1148 7),Z2262,(R u123 (R u121 Z3026 121) 123),(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4064,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1566,Z2483,Z3328⟩,⟨⟨Z705,(R Z4132 u42 42),Z705,Z705⟩,Z1817,Z2689,Z3670⟩,⟨Z1000,Z2028,Z2817,Z3873⟩,⟨Z1194,(R u101 Z2304 101),(R u57 Z3106 57),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4080,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1590,Z2580,Z3430⟩,⟨⟨(R u71 Z749 71),Z4148,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1865,(R u101 Z2742 101),Z3756⟩,⟨(R Z1046 u5 5),(R (R Z2086 u9 9) u42 42),Z2858,Z3899⟩,⟨Z1221,Z2369,Z3199,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4036,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 (R u26 Z1396 26) 28),Z2418,Z3294⟩,⟨⟨Z523,Z4104,Z523,Z523⟩,(R Z1657 u92 92),Z2653,Z3577⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),Z2780,Z3809⟩,⟨Z1122,Z2231,Z2902,Z3928⟩⟩,⟨⟨⟨Z181,Z4052,Z181,Z181⟩,Z1528,Z2463,Z3310⟩,⟨⟨(R u14 Z602 14),Z4120,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1754,Z2675,Z3649⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z2800,Z3837⟩,⟨(R u71 Z1161 71),Z2266,(R u123 (R u121 Z3036 121) 123),(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4068,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1572,Z2487,Z3352⟩,⟨⟨(R u7 Z720 7),(R Z4136 u42 42),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1829,Z2693,Z3699⟩,⟨Z1009,Z2034,Z2833,Z3877⟩,⟨Z1201,Z2332,(R u57 Z3116 57),Z3984⟩⟩,⟨⟨⟨Z360,(R Z4086 u42 42),Z360,Z360⟩,Z1603,(R (R Z2591 u113 113) u122 122),Z3479⟩,⟨⟨(R u14 Z762 14),Z4152,(R u14 Z762 14),(R u14 Z762 14)⟩,Z1869,Z2755,Z3761⟩,⟨Z1053,(R (R (R Z2166 u74 74) u105 105) u122 122),Z2875,Z3907⟩,⟨Z1225,(R Z2380 u78 78),(R (R Z3206 u122 122) u125 125),Z4001⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
