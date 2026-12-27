import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s2471451 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 35738356244535) (lf 3359031) (lf 141839281831940)) (node (lf 963870386419851410) (lf 1794259) (lf 1523770) (lf 963870386419851410)) (node (lf 1417381) (lf 123710025212065) (lf 1417381) (lf 1417381)) (node (lf 12282388643) (lf 1126035161941164210) (lf 12282388643) (lf 12282388643))) (node (node (lf 900812294652502148) (lf 96716463925156082222497824) (lf 3195211) (lf 900812294652502148)) (node (lf 120407060603027) (lf 9076798002144061571270) (lf 120407060603027) (lf 120407060603027)) (node (lf 57727112241189) (lf 1612349146718330918) (lf 57727112241189) (lf 57727112241189)) (node (lf 1396146674501730326) (lf 16846250171) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5436219409) (lf 1613957) (lf 3457387) (lf 5436219409)) (node (lf 12819095707) (lf 14564384921) (lf 12819095707) (lf 12819095707)) (node (lf 102816082665643) (lf 15638012073) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115288719529) (lf 2105473) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 10537345173) (lf 876635) (lf 3539327) (lf 10537345173)) (node (lf 11476967587) (lf 1843421) (lf 11476967587) (lf 11476967587)) (node (lf 11745452199) (lf 15906480301) (lf 11745452199) (lf 11745452199)) (node (lf 35738222026781) (lf 3383707) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 10872832132) (lf 34638576148527) (lf 3359035) (lf 10872832132)) (node (lf 84628054252196339615170568) (lf 14832787605) (lf 1572928) (lf 84628054252196339615170568)) (node (lf 30239321546787) (lf 1859747) (lf 30239321546787) (lf 30239321546787)) (node (lf 12685041813) (lf 16577781975) (lf 12685041813) (lf 12685041813))) (node (node (lf 918828891648401540) (lf 141300197744825) (lf 3490135) (lf 918828891648401540)) (node (lf 51129237069845) (lf 9076798002144061472918) (lf 51129237069845) (lf 51129237069845)) (node (lf 89464347826477860678582308) (lf 8781695141208057757862) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1515577) (lf 140754267373756) (lf 1515577) (lf 1515577))) (node (node (lf 7674638256168252833928) (lf 127008023060679) (lf 3252619) (lf 7674638256168252833928)) (node (lf 35736342732825) (lf 14967087323) (lf 35736342732825) (lf 35736342732825)) (node (lf 1053944579064422562) (lf 1630363545496281130) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 864792845495894168) (lf 8657838145) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 10537312389) (lf 15705260236) (lf 109961363914776) (lf 10537312389)) (node (lf 24741763391523) (lf 14832738461) (lf 24741763391523) (lf 24741763391523)) (node (lf 16040583343) (lf 131407344877742) (lf 16040583343) (lf 16040583343)) (node (lf 12953559227) (lf 3293455) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 13221666949) (lf 106115691405487) (lf 3522881) (lf 13221666949)) (node (lf 119307817394313) (lf 120960776290452) (lf 1753174) (lf 119307817394313)) (node (lf 10847144907794660253730) (lf 129757943185604) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 103366442500244) (lf 1693423835615526968) (lf 103366442500244) (lf 103366442500244))) (node (node (lf 1433745) (lf 9445602264933595545760) (lf 3375457) (lf 1433745)) (node (lf 8117414155484147122316) (lf 5973401673) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8560118009301034123428) (lf 1908841) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 31339772715033) (lf 1720445434923302974) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 10403111059) (lf 1646665) (lf 3506553) (lf 10403111059)) (node (lf 53328528744465) (lf 9224371956933029675162) (lf 53328528744465) (lf 53328528744465)) (node (lf 130304007577771) (lf 9224444023324234498218) (lf 130304007577771) (lf 130304007577771)) (node (lf 102816351084699) (lf 17248821441) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 1237015) (lf 15906480325) (lf 105564391079976) (lf 1237015)) (node (lf 11611185315) (lf 140202833862875) (lf 11611185315) (lf 11611185315)) (node (lf 26941055115281) (lf 2023635) (lf 26941055115281) (lf 26941055115281)) (node (lf 12685107357) (lf 3522841) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 40134926082057) (lf 140200551833759) (lf 3211591) (lf 40134926082057)) (node (lf 7969822190145161560200) (lf 1761367) (lf 2080894) (lf 7969822190145161560200)) (node (lf 127005875298467) (lf 129757942939812) (lf 127005875298467) (lf 127005875298467)) (node (lf 1499191) (lf 2056379) (lf 1499191) (lf 1499191))) (node (node (lf 2214731789) (lf 13758963909) (lf 3457383) (lf 2214731789)) (node (lf 10805829787) (lf 6510288921) (lf 10805829787) (lf 10805829787)) (node (lf 32438747504683) (lf 7047028777) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362543129) (lf 9445881521099733975230) (lf 4362543129) (lf 4362543129))) (node (node (lf 10268876947) (lf 99135754527527676485861384) (lf 3359103) (lf 10268876947)) (node (lf 123708011454617) (lf 1567303803656044572) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228259887) (lf 15906726061) (lf 4228259887) (lf 4228259887)) (node (lf 9224227824150619963546) (lf 3252619) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 47832446984211) (lf 1513254010118275088) (lf 102266795671606) (lf 47832446984211)) (node (lf 11611218085) (lf 1843297) (lf 11611218085) (lf 11611218085)) (node (lf 1532083) (lf 2056371) (lf 1532083) (lf 1532083)) (node (lf 1548461) (lf 3522857) (lf 1548461) (lf 1548461))))) (node (node (node (node (lf 1204357) (lf 35738356244511) (lf 3473719) (lf 1204357)) (node (lf 1253401) (lf 1728659) (lf 109964048269376) (lf 1253401)) (node (lf 11611185285) (lf 123710025179297) (lf 11611185285) (lf 11611185285)) (node (lf 12282388627) (lf 17114783975) (lf 12282388627) (lf 12282388627))) (node (node (lf 15944059559941) (lf 96718788228421268288241712) (lf 3178833) (lf 15944059559941)) (node (lf 120409073901723) (lf 8191327264458147414166) (lf 120409073901723) (lf 120409073901723)) (node (lf 57727649128487) (lf 1612345848116068390) (lf 57727649128487) (lf 57727649128487)) (node (lf 9076653869361651925158) (lf 16846119099) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 10805715085) (lf 1630279) (lf 3195245) (lf 10805715085)) (node (lf 14966579355) (lf 15101272265) (lf 14966579355) (lf 14966579355)) (node (lf 102816082649251) (lf 128108541313192) (lf 102816082649251) (lf 102816082649251)) (node (lf 12953526441) (lf 8658083937) (lf 12953526441) (lf 12953526441))) (node (node (lf 10268876933) (lf 181426532859980) (lf 92369177608216) (lf 10268876933)) (node (lf 11476983971) (lf 15101304989) (lf 11476983971) (lf 11476983971)) (node (lf 12819226795) (lf 1957999) (lf 12819226795) (lf 12819226795)) (node (lf 35738221912093) (lf 3162383) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 78582687194285503361908741) (lf 34638576148511) (lf 3522875) (lf 78582687194285503361908741)) (node (lf 84628054252200188107210760) (lf 14161584277) (lf 139650862661696) (lf 84628054252200188107210760)) (node (lf 30239724216359) (lf 15772475619) (lf 30239724216359) (lf 30239724216359)) (node (lf 12013838485) (lf 16577781943) (lf 12013838485) (lf 12013838485))) (node (node (lf 918828892453707908) (lf 141300197695665) (lf 3539287) (lf 918828892453707908)) (node (lf 33537319477269) (lf 1777753) (lf 33537319477269) (lf 33537319477269)) (node (lf 89464347826474012186542088) (lf 9076843046387410583718) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 35737953558569) (lf 137454792966332) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10134659219) (lf 14362935495) (lf 3375481) (lf 10134659219)) (node (lf 53328528777241) (lf 14967070875) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538393350181) (lf 16040960235) (lf 33538393350181) (lf 33538393350181)) (node (lf 1414164371881812010) (lf 17249067233) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 10537312389) (lf 5436448837) (lf 117657945423896) (lf 10537312389)) (node (lf 24741763391493) (lf 1826911) (lf 24741763391493) (lf 24741763391493)) (node (lf 1450033) (lf 139654017663150) (lf 1450033) (lf 1450033)) (node (lf 12685107373) (lf 3195157) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 13221798021) (lf 140200686117051) (lf 3547567) (lf 13221798021)) (node (lf 6789122479188201341064) (lf 118761350267028) (lf 1835104) (lf 6789122479188201341064)) (node (lf 100616656707747) (lf 129757943185572) (lf 100616656707747) (lf 100616656707747)) (node (lf 101167016476820) (lf 2089211) (lf 101167016476820) (lf 101167016476820))) (node (node (lf 1433759) (lf 9445602264933595480224) (lf 3490145) (lf 1433759)) (node (lf 8117414157133615890572) (lf 48934106505241) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8560081976655523119240) (lf 7047274569) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 3825655849) (lf 141304358953151) (lf 3825655849) (lf 3825655849))) (node (node (lf 7748434236364146507923) (lf 57729796874311) (lf 3539321) (lf 7748434236364146507923)) (node (lf 106113677910169) (lf 1810525) (lf 106113677910169) (lf 106113677910169)) (node (lf 6936768500368374268044) (lf 200118431989804) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7010609527555859234970) (lf 141304291655872) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 30238247673875) (lf 15906611405) (lf 1376296) (lf 30238247673875)) (node (lf 1351843) (lf 140202833862871) (lf 1351843) (lf 1351843)) (node (lf 11215908654132681342992) (lf 2023603) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12953559213) (lf 3195163) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 92919001325701) (lf 7084410014100092207262) (lf 3227975) (lf 92919001325701)) (node (lf 1269787) (lf 1540282755513507910) (lf 1269787) (lf 1269787)) (node (lf 819750800968704162) (lf 1892455) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 34638307581975) (lf 17114816747) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 5435957261) (lf 1646789) (lf 3506535) (lf 5435957261)) (node (lf 10805829783) (lf 5973286937) (lf 10805829783) (lf 10805829783)) (node (lf 58827831877675) (lf 1621353597059530792) (lf 58827831877675) (lf 58827831877675)) (node (lf 3825541145) (lf 9445881521099197104318) (lf 3825541145) (lf 3825541145))) (node (node (lf 10268876947) (lf 8560262138234951729288) (lf 3383707) (lf 10268876947)) (node (lf 123708011454609) (lf 15101305051) (lf 123708011454609) (lf 123708011454609)) (node (lf 11879702699) (lf 15906726061) (lf 11879702699) (lf 11879702699)) (node (lf 9224218816401005428890) (lf 3375365) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 47832447049751) (lf 1513262256791060496) (lf 105565330604086) (lf 47832447049751)) (node (lf 11342749829) (lf 106390194929471084095537232) (lf 11342749829) (lf 11342749829)) (node (lf 1466531) (lf 1859795) (lf 1466531) (lf 1466531)) (node (lf 1548445) (lf 3195179) (lf 1548445) (lf 1548445))))) (node (node (node (node (lf 1335429) (lf 69823350956091) (lf 3506487) (lf 1335429)) (node (lf 18143619768329) (lf 14430134419) (lf 117660629778496) (lf 18143619768329)) (node (lf 1351813) (lf 1892579) (lf 1351813) (lf 1351813)) (node (lf 12550824099) (lf 17114783959) (lf 12550824099) (lf 12550824099))) (node (node (lf 42332338626565) (lf 96718788228421268288241696) (lf 3244369) (lf 42332338626565)) (node (lf 120409073868947) (lf 9076798002144061571222) (lf 120409073868947) (lf 120409073868947)) (node (lf 57727112241161) (lf 9076870068535266394310) (lf 57727112241161) (lf 57727112241161)) (node (lf 9076626847213796245654) (lf 140754267504860) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 10805715081) (lf 56630687899719) (lf 3309935) (lf 10805715081)) (node (lf 12819095703) (lf 15101272217) (lf 12819095703) (lf 12819095703)) (node (lf 129205167022243) (lf 7315742763) (lf 129205167022243) (lf 129205167022243)) (node (lf 12953526425) (lf 8658083905) (lf 12953526425) (lf 12953526425))) (node (node (lf 10268876933) (lf 1794253) (lf 100065759117336) (lf 10268876933)) (node (lf 8338730055520019054755) (lf 1810637) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16040452267) (lf 1648386740300103726) (lf 16040452267) (lf 16040452267)) (node (lf 12953559227) (lf 3211535) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 10000343173) (lf 69823216705591) (lf 3375425) (lf 10000343173)) (node (lf 84628054252200188107194376) (lf 14832672917) (lf 117661166649416) (lf 84628054252200188107194376)) (node (lf 56628003282983) (lf 15504007331) (lf 56628003282983) (lf 56628003282983)) (node (lf 12684927125) (lf 16577650871) (lf 12684927125) (lf 12684927125))) (node (node (lf 148437157003280) (lf 141300197695649) (lf 3195229) (lf 148437157003280)) (node (lf 51131384569877) (lf 6510288983) (lf 51131384569877) (lf 51131384569877)) (node (lf 89464347826477860678582280) (lf 9076870068535266164902) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35737953558553) (lf 2089087) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 10403094675) (lf 15436677319) (lf 3424633) (lf 10403094675)) (node (lf 53328528777233) (lf 14698569883) (lf 53328528777233) (lf 53328528777233)) (node (lf 90671650296583557193433100) (lf 15906726059) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1414164371881811994) (lf 17249067201) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1286293) (lf 6241787981) (lf 1245208) (lf 1286293)) (node (lf 11342749859) (lf 69825498701911) (lf 11342749859) (lf 11342749859)) (node (lf 26941189365801) (lf 2056439) (lf 26941189365801) (lf 26941189365801)) (node (lf 12685107357) (lf 3375385) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 22541666164741) (lf 140200686117039) (lf 3195205) (lf 22541666164741)) (node (lf 7969822190145161576596) (lf 120960373522580) (lf 139653010145376) (lf 7969822190145161576596)) (node (lf 127004935774371) (lf 127558517031076) (lf 127004935774371) (lf 127004935774371)) (node (lf 103366039732372) (lf 2056427) (lf 103366039732372) (lf 103366039732372))) (node (node (lf 11678236816) (lf 1613893) (lf 3514795) (lf 11678236816)) (node (lf 2214846491) (lf 5973401625) (lf 2214846491) (lf 2214846491)) (node (lf 8560118005452542083208) (lf 7047274537) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 3825655833) (lf 9445881521099734106334) (lf 3825655833) (lf 3825655833))) (node (node (lf 1220629) (lf 99135754527523827993837576) (lf 3187075) (lf 1220629)) (node (lf 123708011454623) (lf 53332555816989) (lf 123708011454623) (lf 123708011454623)) (node (lf 8707709976289488437388) (lf 200118431744044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224227824150620029098) (lf 3195139) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 30238650343447) (lf 53331750395921) (lf 105564659515436) (lf 30238650343447)) (node (lf 11611218085) (lf 140202699612375) (lf 11611218085) (lf 11611218085)) (node (lf 97318390276241) (lf 2056419) (lf 97318390276241) (lf 97318390276241)) (node (lf 1581245) (lf 3227943) (lf 1581245) (lf 1581245)))) (node (node (node (lf 110512261243017) (lf 9371810785588751483038) (lf 3490121) (lf 110512261243017)) (node (lf 10404368998033204142098) (lf 1540282755513507862) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1035927981531652258) (lf 61029942616103) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1396149973103861798) (lf 17114816731) (lf 1396149973103861798) (lf 1396149973103861798))) (node (node (lf 3288604689) (lf 13490495621) (lf 3539303) (lf 3288604689)) (node (lf 12819112095) (lf 15101272279) (lf 12819112095) (lf 12819112095)) (node (lf 10994520702001000833058) (lf 15638257865) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 12953526455) (lf 9445881518900173848766) (lf 12953526455) (lf 12953526455))) (node (node (lf 10537312403) (lf 745549) (lf 3473791) (lf 10537312403)) (node (lf 8265006124671624741008) (lf 1810651) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11879702695) (lf 1941709) (lf 11879702695) (lf 11879702695)) (node (lf 1548349) (lf 3457285) (lf 1548349) (lf 1548349))) (node (node (lf 819742003801809042) (lf 123159329734856) (lf 117659958689846) (lf 819742003801809042)) (node (lf 1384613) (lf 106390194929471084095537184) (lf 1384613) (lf 1384613)) (node (lf 1466515) (lf 1859763) (lf 1466515) (lf 1466515)) (node (lf 12684992669) (lf 3522861) (lf 12684992669) (lf 12684992669))))) (node (node (node (node (lf 1335443) (lf 69823350956087) (lf 3522871) (lf 1335443)) (node (lf 84628054252200188107210772) (lf 14698569875) (lf 123158187999296) (lf 84628054252200188107210772)) (node (lf 1368103) (lf 1925347) (lf 1368103) (lf 1368103)) (node (lf 12550824083) (lf 17114783927) (lf 12550824083) (lf 12550824083))) (node (node (lf 95118293049477) (lf 96718788228420168508112928) (lf 3359063) (lf 95118293049477)) (node (lf 981871590655615122) (lf 9076770979996205891734) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 26940786647049) (lf 9076870068535266394278) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076653868811560468630) (lf 140754267504828) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 11879587985) (lf 179227241021511) (lf 3482023) (lf 11879587985)) (node (lf 14966579351) (lf 14564270233) (lf 14966579351) (lf 14966579351)) (node (lf 1053937981860438178) (lf 7449960491) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416524441) (lf 70927023611969) (lf 12416524441) (lf 12416524441))) (node (node (lf 1253525) (lf 1925339) (lf 105563317338136) (lf 1253525)) (node (lf 1351717) (lf 1810589) (lf 1351717) (lf 1351717)) (node (lf 16040452263) (lf 140203773485287) (lf 16040452263) (lf 16040452263)) (node (lf 106115557187757) (lf 3244303) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 11074183301) (lf 106115691405495) (lf 3440961) (lf 11074183301)) (node (lf 101715094446217) (lf 120960776290500) (lf 1638472) (lf 101715094446217)) (node (lf 56628540153895) (lf 15906414757) (lf 56628540153895) (lf 56628540153895)) (node (lf 103366442500260) (lf 1144050110474928310) (lf 103366442500260) (lf 103366442500260))) (node (node (lf 1302673) (lf 9445602264933595545776) (lf 3318163) (lf 1302673)) (node (lf 8117414157133615939732) (lf 53332287348761) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 89464347826477860678565896) (lf 9076870067985174806694) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4362543159) (lf 1720445434923434046) (lf 4362543159) (lf 4362543159))) (node (node (lf 14161191059) (lf 15436792007) (lf 3449251) (lf 14161191059)) (node (lf 53330676293661) (lf 16846119067) (lf 53330676293661) (lf 53330676293661)) (node (lf 90673421238059478307602444) (lf 16040943787) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1414163272302936090) (lf 141304358772929) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 1220741) (lf 6241755205) (lf 1277980) (lf 1220741)) (node (lf 11342749859) (lf 123710025195735) (lf 11342749859) (lf 11342749859)) (node (lf 35737416605737) (lf 2023651) (lf 35737416605737) (lf 35737416605737)) (node (lf 1548475) (lf 3490073) (lf 1548475) (lf 1548475)))) (node (node (node (lf 22541666230281) (lf 140200551833775) (lf 3162439) (lf 22541666230281)) (node (lf 7969822186296669536392) (lf 120960776175764) (lf 1884262) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 129757540286628) (lf 127005875314855) (lf 127005875314855)) (node (lf 103366442385556) (lf 2056411) (lf 103366442385556) (lf 103366442385556))) (node (node (lf 1187857) (lf 178125984563269) (lf 3359079) (lf 1187857)) (node (lf 6375596055) (lf 6510288969) (lf 6375596055) (lf 6375596055)) (node (lf 8560118009301034107016) (lf 57731273269289) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362543145) (lf 9445881521099734106302) (lf 4362543145) (lf 4362543145))) (node (node (lf 1243008891927830546) (lf 99135754527527676485877768) (lf 3219847) (lf 1243008891927830546)) (node (lf 106113677861009) (lf 53332555702301) (lf 106113677861009) (lf 106113677861009)) (node (lf 3288719399) (lf 1941739) (lf 3288719399) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 3227907) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 47832447000599) (lf 53331750363153) (lf 1409068) (lf 47832447000599)) (node (lf 95119098552453) (lf 1008928926708973726) (lf 95119098552453) (lf 95119098552453)) (node (lf 1499315) (lf 2056403) (lf 1499315) (lf 1499315)) (node (lf 12684992669) (lf 3375401) (lf 12684992669) (lf 12684992669)))) (node (node (node (lf 900812294115631236) (lf 1581121) (lf 3539273) (lf 900812294115631236)) (node (lf 102814874558611) (lf 1540279456911376406) (lf 102814874558611) (lf 102814874558611)) (node (lf 1384489) (lf 57731273252903) (lf 1384489) (lf 1384489)) (node (lf 1396149973103861782) (lf 17114816699) (lf 1396149973103861782) (lf 1396149973103861782))) (node (node (lf 5436088337) (lf 1679557) (lf 3178857) (lf 5436088337)) (node (lf 10671579287) (lf 14564384969) (lf 10671579287) (lf 10671579287)) (node (lf 10994736881380318601250) (lf 15638257833) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12416639145) (lf 9408965512754617893054) (lf 12416639145) (lf 12416639145))) (node (node (lf 1220755) (lf 876621) (lf 3506559) (lf 1220755)) (node (lf 2886000675) (lf 14832853149) (lf 2886000675) (lf 2886000675)) (node (lf 16040468655) (lf 1941677) (lf 16040468655) (lf 16040468655)) (node (lf 35738222026797) (lf 3547567) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 963857191877664914) (lf 1761491) (lf 1490998) (lf 963857191877664914)) (node (lf 11342749829) (lf 106390194929471083827036192) (lf 11342749829) (lf 11342749829)) (node (lf 12550856883) (lf 1728691) (lf 12550856883) (lf 12550856883)) (node (lf 1564735) (lf 3309873) (lf 1564735) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p2471451 : Prog := (q (q (ReplayFast.packedGroup 6 0x70c263415382a6123a078c0f1033508761d38273075100a605780b1008600a20fec20d033906c60fe835f072e0eaa0d1c2130859058e120832c81cb03cc0ca40c5805a111203ec0c5034603940b1821c802b06c400a4005800a01f20a9c1b102a5000e1d1800280bb05f402e42a7860a115a149c3c7088d09de1e884868423018c07d8192813302640404045808a007a0edc23b0525054e0878152814b08440ed80e1028d000e0528187000e000c133841d054e076a0aec36f0625047608b838b023904de107817f0345047619f832a818f0d5c1d3400d800a00340638011026e0c540ae8305023901fe003807e84b309dc17f41a584ee0962062c1a5018a068a26bc28309420dfc0c9407f830201fa269c4bd0941131e0bd84d687eb12ac14842a782c6051a150c0f309a507ce0ca819303e607220cdc1f701b502ee1bb82948133026405d809682ab0fd41ee401b803600220a9c0770566091414f842b080e06820a4c3b1098e0bf207bc1b107be0fe40cd808a818f0034007813480fb03dc013815502a60d340a4404b854e0a84063804b00f914de20284090539137607a84dc86170c2c1c0453585ba0a42299c39705ba0ea2291c1f50a0d14360c9850d02fa05ec291432b860a0caa298c07105d60a92297c37f052114b615b85088a5709a412084fa89e713cc14a452981fa1452293c2dd04d1149614a830f0755148e12080088a3308ec18a837b052501760fb805d03290a1e143817d0701080e1828496816b080c05a822487af0c2400440b5816a07320cdc19b025904be0c7819702fa05ec28c4129805a0ffc0b940e9884e065200ac0e907ae005409740e981d20424094452183f611ba28fc177037a063a28ec1e1019e089228cc0690011125600c812a891705dc0de819087a30f341e88494890f121c245451189320f2e1e5849289c30f4424944d58912132e1e6849888d30d7c1d543d385f20f4a22dc35f08ed115e11c833d062111561ca8357075511260838071034d111e102814c88870f7420d8246811b005c068808c83bf05bc0ef4133821203a4095413186ee0a42047c133011e04c2220c283051d10e61d182d0886b0ae415b8468854b07641528389049910be1398271052910761d1841d03ad10b61cf81d488530e7c26a432d86fe0a52194c32906de0cb220ec0a50011022619c808887ab0e5c1ea402d885e00b21fac44907e9106e224841a84c7115c131400188ae000220bc4570885105622b842c8827115c20a43eb88ae0faa1f1c45507c5102e22a841687f3104c1fc43fd88260ff2204c43508510fa621a841c8693111c1a4400b888e002a1f3c44708710d262208348805b0fa401643e387c600b21eec3e70059002e1ee800a87b70f6c0054089837602221dfc3a3077d0f561408510879f05ec27043bd803a132a1ddc1650a31079e1e781e680030f540004379821e04aa1b0c41308150d6622d840886970c2407242a986c20d6413442a387420d2c1a683b706e607520ecc2a306e20aa20e9c1d906f2074a0f3c1e7042608ca1b6c3bd06da0eea28dc071054914661a781468a2f027c05745158386065a289c3f1094e08920f5c17903d60652288c2dd05a1143e149837f032914360c9837f052506b60d682010442129c1f843d980ea01cc1ec407f822601fa1f8c077033d0f7e1ef83f087cb0f94016450b83ea019c0c845098792033c113c2270721141e07e81c3031d141608081948a0707840648224864b0cfc189416786560c940b3836a87df0e4c24c412f81d604ba0efc1df0445082608582090339022600c82bb09fe0fbc04445018722021c1f7c451086a0fba277c305067e13ba27fc2bb072113f6087819c89f70b74140829489f307d425f44f783ea0ea227ac30504760cf418a44f3872e08fe11f826889e303fc120831489df03bc18944ed80ca0a4a023c04702be00d21dfc1d705960efa275c20d033d138e11d8310897f0f3425f442186120c4a131c42104c50d1607e819283070834245414f8302060a0a6c2ed076102f60eb81db017a138a09fc14d029e0d1409f44e986f60a42273c395072e09a2272c187030a0022271c163006913860fc80f10329137e1af831289bb07e40c744a587260e92113c4a5044d136e141829289b308ec18a44d781da063a26ac21303ad134e0bd818e89a30a0414844cf870a0a921f9c45707e5014e02f8052899b05f402c819087f7115c1fd40d981b2124a029c28300a5121e1e5848689970d040e380fd026913261ab84ae898f113c21840a78186029a262c06706e60642261c02d04c60f9422b842080ff068c0d280c500fd130617383a8897f0e4c1d34433886a10ca25ec17d00be0642255c05f001111662558458880f0f7c203444f88b61162226c44f089912ee1418008884f05f405fc17b0011014605f805100f90f861f08427053912e617682fc896f03cc0828008896b0654259c05f00de00220c1c183001112c617383aa895f0d7413444ad821e0c82255c45b081912a613f82a080b7016c141829081b701b40ca40d781a6035c01a40d581aa036c01a443788b610da253c40d0803116c20044a5889a113c20743d9800200b41ea845707c90f5e00083d907ad10461ef841089470b741728268894303b407d8008893f0164004446b855a0ae4235449d84760a3a24dc0ed0011) (q (ReplayFast.packedGroup 6 0x8fc1bb800f09ce0b9414a80f30955003e1cb839506ee003c13482e50529079616682cf0701016607e805882230cbc10184e2801b07d40e185070a520cac088842d02fa003400441d982aa0ea20bfc33702fd02ee17380ba81bb0be406e41d785f20bda0e9c2ef0925074616d849283470af424941978602124a0c3c2f3092505d6171849282b70b14249415585c2124a0a5c2c30925050e1ae82a6815b0ac40564137872a13ca07dc379077103861a18249009503561998500818705dc0df819281470cf409b4015802a04b400b83dc81130d8c194406b858e0e2a01ac203070100ae0f884b08043019c07d40078256052c09640038902030c003835f09920c240018008800f001c24084890186035425184e507320d7c264835d05020e040018009018a0f040a082f9073213940ab806b0a460a8425b846d08e608a4116822b01d20cfc0ea81d700aa00ac0a180a3006a0224147827d0041022623f849103b201dc1c18089091d01ae1cc815500d6038428f4157838a142a0a8c27f06860e020a3c2bb091d030e06a80c28283124c27082e10189035613384c88187030c24484a3018a0354114806f0a1103561cc817903a9030e06182650991030e1a684a3014f01bc192406b837a12cc0c84007891212040f283cd0912084c1cf82a3000e068c0e9837306fe06140c383b90012029c165806b085d001e2448213073e001c1b683b902ca0de2003c4890426065c15182cb04d209cc138800708820a5c03680a6800f1224109819703a20a8c1cf80c301aa0c0c119815b028e038406d800681871224109819705960eb40618385055205d40ab40d582a2050406a41e58902079424440d581aa079a1d1c115064d0d561e083c506a90e3e24c82f185e2124a18dc1ef0189059618d8164860b0c1424b436586ca125a186c30d092d03e607c84968717136c24b419b8336125a185c30b092d053e0a7849681ff03fc24b416782ce125a153c2a7092d0e262778496870713d424b4115822a125a08cc119092d0926124849686cf0d9c24b4117822e125a1bcc383092d0d0e1c48496867b0e2c24b432f867a125a194c32f092d0c9e194849685830c9c24b424f8636093a126c31b0499083e18d834283b30c6c1c7419782f20794214417f80320de20b0c3cd09ed054e23684730922054c23f4157873e0edc1dc8007077607540e98187014d001e0038185014e075a0aac20f02fe075200ec2c7003902ee22a816108d208fc05d40fb84fe0b04148405382fa014a06fc05103b102d61c283b6816712f4263800901f601bc0cb407f80fe12ca01ec201035e1044203836107a208940ce81cb016a055c01e812302aa037a013c02701650c9622a852a81db13ec134409f82f603b406d4043830e027c0214305860a0c9216fc20d05bd0da619b8536855f032c03b83e1055d0d961c4827f070205ec008423d852e0a0c11e434582ee06fc1a24323895e0c5a0a2c14503a905d626a8354818b0e641d440bd853a0a6c03d84428133026404b40b1840213f2057c24506660c8a02ec0c506c9010e02180bc806308041d14005806205d400240438162010c057404980ba0022010c0210091086e0fc847682d305a410d4165869e05941b440c381860b2c17b40a78596029a157c2af097110761cc81ef07550c5611d834101fa0c5428c830909650f1e03b82af078d0c361bd830d00210f861f08430878f10741f8433f82f207b406d427b87c6108c13d40b380d602ca16fc44f08020f1c275401180220fd2032c24100ca0a5a0f5c0f503d50a4e20083f081f30cfc07c41f78562116203ec18100f9053e1c584de81ff0e2c0a7400d81fe00320d8c205052506b60f081ac83370c1428e406983ee01a20b0c2df036104460fa819a81e305ec07840e382c2038a07cc30501f1022e224808a81bf037c0884537803204b229ac1af08c9047608e8496884303cc21044ed82f213b2174c2e906ba0eaa031c00900c604140cb44db8476136c27a450f8476136c2874427899a109a02cc17d00b2064a243c307090d14c614085348a3b0cfc18a425b838e096a24fc2dd099110be2178268884f12840cb418f838e046e263811b01f6109c24f411b8236063a24fc49f03210cae19f84968237046c2134211838e07bc0bc84c70656084424f43c78a620ec2149c3c70525004e00980088a370dcc1bf851b033d088e0b781e3044513ce1bb84f28a1305e41954041807a010223cc207040a11e224dc4b70329096e03381930422126a00ec01d04760d0412d44db820a03cc26d800889db07bc0c7404180820bfa22cc24508be102414d409383c605bc284401b8036024a12cc0cd04b100de01b80348527147422c829289bf06fc08b8177061a03b403e430b872a0c2a11cc23904d1130612084ec82070904081831681f303e426f448786ae0c5a0a7c33f060a13c40a7838088af0b9c2374285850a0e02223c309070108f611e8008888b0ce4247435587de1302147c27f06a9004614780110521059e182845502cd0d5615f849c86a708ec14b426d85fa09b417f425f86a6097c1aa442d82ee148a20ec2ed0a6d0f460d7820104450e8e0da83f0815b091414d406980d2009c05840a5814a075a055c0ad01560bf208dc063032d038e071811a865b080428e432b83de06420d6c0c9035901ce03981a08337) (ReplayFast.packedGroup 6 0x108c1f98261068e09e404e8019000e073a020c1b3021e112c20081fd0162135200bc017008203da000c0d1010a00b41f2812d02560ffc0004027804e03c4024404b8366112c20084fd03fe043c0d081fd0162011c1b180cb08ce012c03b8393090a135405a40cb814200540d9844b080213f40ff84510866011c1b18393079a02d41b6846b05d611b406582fd05a6058200ac1b30896100427e820b03fe043c0d081fd0162114c1fc804706c60cd406980d7093206cc0fe827706da0bc40d9820908da0e4c03981f509f213dc10e819704d208cc1ad816b002a11da06bc1ff08ce012c03b82770726092424240d38366112c20080b1021e0684038815b0912036411640a1889606cc200810f03fa1262025c2010305011e023804b014212240ad815500ce04c429880d30a22081c06b40d389920e92050c0db009502361c28498808f02340698047055a0adc155804b021e06cc0d0807101be121424681f50141037e08f827f0982019c0ed8483038a011206bc08d036613f2069c1b3011a13f402382b70556012c1008481091e07bc050c0670a1d023619a840307ce12b203ac00f09920eaa023c10f066a049c03a403387260f340fa8161038a08c411780d701a6011c019407580960cd40d983910792036c244404b821e0cd40d9846d01be012c15c813b02660e4425683c1079210f421d83df080e0fa427e81a100ea1244244848f051e07d4050407580ea043c0cc836902fe0564073816d0032047c23b845b025202340d28055046a0c5c1be81f28267043c19a8127889610dc19040df821e0cd40d981270641012e23681b3023e066409d813304a205fc12680e702aa1244107827f03460494025815d0992074c06f83d482770cd41fb8437095904e615d813382aa1244147848e824f10f42038077034103960bd80e48113100422781fd075e041c04440cd868a03342594101820211da062c27f050612ec12584a10151028605084a2815707a425f839904260f3405582a30a4e0312090c155075504661f88077048a1014204829e806b0de41c9803481b707d40d540c78992077a04ac27f0129025e0d184a8812b068c16f4045812a011404b40bf82ee0dec1b8827f05060a0425b8313062e08fc11d82410012092c107811902420d2a053c00b092102861ca80c68053003c25882e708aa0ba403680a7024e00a411f830f014202fc06d412785ce11540764081874206140a2405b850609fc04040338066085405a805b06d9049613f81a30521048e0a5822a82430d3c1944117861206141c0410b8502068c0e982a500a210e2084c3390376125207dc1f5091503ae0078034819b060422340bd89c20762055c3cd03d2087203fc27f05060dc40bb81bf0942064c033807e802305540a5823d002102a618482a880f7068c0f3407983ca0b42031c15b003a0554009829680b70b240eb405783d20502006c33109920034189831906660c1c11c848e807f0f1424c83c107de087c1bc803d02d20ed201ec3c1078a0fbc07d849880770d9c24c4039820e0cc41b1831d06860af2015c207035e0a4a00ec15b02aa016a005c00b041a081c15683c3003a1202012c203065613c41d18008803b12241cc82ed03d205e40018157075600ac23682d3055e11ba006c20306250006093817301d604cc000400b85da0f0c14c800b035e06cc0da800d049e05340fb847308da019c07e801d03e2120a006c00b035e06cc0da81a9001a11c423382030656016407e806709e2008e1328008801b07d4006806308c5002e17682ad07860eb41e380230862112c1c88331029a118422f84070812067414d800b04860c7c01d803f05a600e412c802480770f0c011844b055a05342308407033a0e4400582ed08be102414d831f075a00ec01e82d305aa11bc0fd8056807b00ec12e83c30046112c156814d08c2101c0ce839105da117c204829b063e10c417d8253048e106c212827880770f0c1568023089605342308407033a0e44176845f08120a6c18f800b086200ec17d8253004900ee1e183c70046112c156814d08c2101c0ce839100160bb422f840905360c7c0cf807b075a0b4c01d803d00af003c1d483d3001a11ca01ec3c303ba0d840fc81f503de120401e81cb08ea04ec09c84c280770b4c156839105360c7c121833105ae00e623781fb08da11cc0b381c709890096123840b087e0cea011c3c3089e0532005c1090216043c08383c303660f1c17682ad06620ce40918121024a0534230845f08ba113c1b083fd081210cc14e8079017a0a6c1218247064e10641b1841307d600040128237007e008c16a8057001600e401d82fe804710541fd84170046098a01fc149007e0bea011c2d900460f6c05580a9039a04fc09e825f0691009613a826d004a0bec066826f00ae0f6a003c12d000e05ca051c1c1022e028a142c17d05090af610182c085530d0426c42a78402144a13ec33309fd09ce0e181f5016504d6198813484e307bc26984ec84cb05ec0c94059838e01620f6c1ed0a2d077e0aa83a483570714031c2a100c505c60d582010162129c0ef4063899a018a0b6c10f003205fc1b4813301d605b40b883d884930e140c383b8845b019c0e2809484570a040e8849c845305dc19e838083e307d428a4161872605820f3c30d06c9003e1cb839506ea08fc1918395072e))) (q (q (ReplayFast.packedGroup 6 0x8201fc0db000900be034815f011d00160028015840600541ae8357007e09a200ac00f005e02fc039400580aa0014007851103be017410184c90082016a002c05d002a001403c801b00fe01f400b804b09120724049804100e9005e00784cb03ea011a00ac23b02220e0c264828109f6062c075400d88b60054006801680ab01fc005815508da020c0a3802b00960214079810500f212ec255801b00aa00e40ee8521091203241e28226810b11fc005802b00fe02042368005039213b400d84910912120401c8041035a00cc0c9402b801e00aa041c1110246050c1ab82688103003c101804102a1002e040847f00161244007820306860a1425b408188fe002c007820309220d0c13f8151050a00b400484b30482058c24384a280ff0404101845b002a0c5c006c45b001e086c01383ab00120a34006407d855611ac21a827f01c200c203cc445003501ae1018317007608fa02cc06700d5008e0338203065613c40e380fd00b2008a02dc05b071e0744140807880f706ec0d9846480ef06e4236405780320acc0458368808f14cc0234041808205ec0be800906fa0904082849f062d01060bd817d001212cc0b1403b80ba00ec02b8041065101d6290803303210126024808d012d012e025853508cd01ce101822880df0914159825480db07442684069875a0daa031c2170931018610c849880bb0de424c405b873a126202bc39b0931015609b852480a7003c063405186fe126a027c00502a5013625d83f4809706e40da847a8093061c24c404789920e9a021c28102b60744148404181c60d4201fc281072e08a201ec37106f6022201cc16f091100d6053847e806701b4237403184fe0afc0ed402f823a0cac10180ff09e2031200fc01f005e016a016c17b088d00ae0fa80bc802301bc00a837d0021009e0be805f0021006e0028472802f040422d8316802b040c23b40118a0a11da006c3cf08ed0016008800d002a001424480a308fe07a41cc8179038613742768017004e1284005804d009e124405283430615005e0e18508802300340028057091100160068399002e11b400a800508de06e40648011037e05e40f7847f003600b40aa851100f6081c248803100aa00aa018c077056a021c14983ec805b006c00681ef02f2087c00a83d3006a03f40cd828b0329005600a846d002f08440064015801a0e6400a849903de006c00b83b3005a12cc08b8281051201d2016c00d02f200aa00bc00d03de05e400b841d09460204259802b81fa065200bc015001a12640f781790056004400a800d004e06fc23f8499070a124403b836f03de005c15c83c902f2001423780c9035203f40ca82a900aa0354247402b873207540b283bf0991009e24c800d0156122200ac3ad001a0e64002846f002a087c0f7801b07a6048401381e308b5009e0068399002a07bc1d6821f002206a4002846f01920f140df847f040e006c1e9812102aa020c112840d099200ac091810b0921006e00681ef07320c6c24f83a6802b00440e18488802309c4006c273091203f400883c9090200142378027002a11fc0d78201065a10342078401089a067c0ce8071020e003423681c7023601641de8067091e064c28682b70036024409a8390801b0014237801508fe0f240d7832d081e11342068359040203f406781e105720a9c1c88491001a073417a809b07a9009e24480fd00221204002846f0932009c23f81bf018612cc0338113061201f4236838d037206c42484027840a0f24002846f03c206bc005832d09221034207840106b2113c226819f033a07341d883af00e2026c175803900a60e4415582b90a36096c236401189120014237848103c2004400b8499078a08140c7846d03720324281840d016606fc23f82a70922068c18a8094802f0e4c1e581d880231224002846f0902078400881c7037e11b423f80c902aa005a00dc17b0312006a008c027002211b2014c3870931009e0ad806709ae055414840118912001423780c9090207840aa801108fe005e00b84990a220554252848108fe08040dc808309920bc409183d50502123c02882bb004e12441538119007a030401f40278346133a00bc201000a11bc06481b903c20f1428182a7081a124414780948023004424c801587260e1c03f80cc80231224002846f037212041d683c5040a140c207844d068a12cc0c6814f015209f4247400583f6005c0e181a9037e11fc0fd806d05ce00141cc833f0942010c0f6400589120b9c00881fb0052005403680f501d2009c034800501720372008c01508da07ec04f806d02ea049424883550022123c01684810062100422584ff066603e4014402d80da07ac0144015838e018400a401789a604ba00ac1fb084d000600a8017066a06cc0008391055600b40aa80670a5e00cc23b8171091100ce03381f9079e018c0ca402d802e122400a8067036602c40b8840108ee10340fc832d017611ba00ac46d066a06cc0008014802f000406d846d03660cd400ac391000f0ae415a81388003112c0d98401016212240508001089600540d9840109fa07fc0194001821e06cc225840103fa1264236804b066a043c22580150366100427e820b03fe06840fe820901621144219845307f20d64023836300e60ae4020836d05d60004087820b07f20bfc1368017005a0f8c1f2805d07fe) (ReplayFast.packedGroup 4 0x95c056829f015e09ac05b8071020e04340d3827b00c6018401b4013809e0012008c3c10246014a005c005008210441ef83f9044207fc02b400788da002400682b90006006c0058004800311b40048003001a0f1406481e3000200140dc801b00720cd4003822680130104004400d80021222004c521001e00cc22b819507560024187829480170cd4049400384360032000c001037a07d40054001802e036c23f801b00f600ac002801b021e047c00983330022087c1e1843500020e440fa845307f211b410784810212000c210817901ce12d2009c48f002300ac00b81f5002206f4005c00b01f5004611d8035051e00c4251805f096e121a006c45b001a009c00883d680170a84259400985060142002c0150016001404080590046092c00984a3000a008c009805d001208fc033829501da0a0c25b835d00d500260028067001e080c14082dd050e03ac01681630011004e10183570075002e01f807f000a002c0aa815b003a020c03280210496004c03c8067009a010c148801f01ca014c0d4848903de148400d83c108f2088c206840f089a0e442478481056200f423e401f80ca0a4404c801f0089004e002815502b6019400e82030656009426483050712004c1884025865600140ad826700da0024012811501de00ba010c00502aa)) (q (ReplayFast.packedGroup 2 0xe000800500060024033800d03c6006c19a81b702de024c29682ad091e00c4248400780020b1c1a94001800201dc006400188da001c000800b028e048c0078511018d002e002800d0012000c0f180c90082001c000801b066a05bc1138011049a123c02480190922091400980290016107c215843d00de) (ReplayFast.packedGroup 0 0x4002800300ce010c0ad801b023e00740aa84c9096e001c274820f0625))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471451 : (runProg 5 (evenMask 217) (s2471451,get4 s2471451 0) p2471451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h56 h58 h60 h120
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u90 := (R (R (R Z4030 u26 26) u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u106 := (R (R (R Z4136 u42 42) u56 56) u120 120)
  have u114 := (R (R (R Z4154 u50 50) u56 56) u120 120)
  have u126 := (R (R (R Z4163 u56 56) u62 62) u120 120)
  have good : Claims4 f s2471451 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1554,Z3572,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z545 u67 67),(R u121 (R u106 Z2096 106) 121),(R (R Z4061 u56 56) u120 120),(R Z545 u67 67)⟩,⟨(R u114 (R u90 Z908 90) 114),Z2465,(R u114 (R u90 Z908 90) 114),(R u114 (R u90 Z908 90) 114)⟩,⟨(R u121 Z1276 121),(R (R u121 Z2945 121) u122 122),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R Z191 u67 67),Z1627,Z3663,(R Z191 u67 67)⟩,⟨Z632,Z2217,Z632,Z632⟩,⟨Z974,(R (R Z2616 u49 49) u59 59),Z974,Z974⟩,⟨(R (R Z1365 u25 25) u59 59),(R u121 Z3149 121),(R (R Z1365 u25 25) u59 59),(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z344 7),(R u114 (R u106 Z1758 106) 114),Z3806,(R u7 Z344 7)⟩,⟨(R u71 Z745 71),(R u106 Z2253 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1051,(R u114 Z2689 114),Z1051,Z1051⟩,⟨Z1425,Z3264,Z1425,Z1425⟩⟩,⟨⟨(R u90 Z478 90),(R u37 Z1885 37),Z3886,(R u90 Z478 90)⟩,⟨(R u65 Z843 65),(R u126 (R u106 Z2367 106) 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1167 71),(R u114 Z2798 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1503,Z3341,Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1564,Z3589,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z570,(R u106 Z2150 106),(R (R Z4075 u56 56) u120 120),Z570⟩,⟨Z919,(R u121 (R u114 Z2523 114) 121),Z919,Z919⟩,⟨(R u90 Z1320 90),(R u121 Z3039 121),(R u90 Z1320 90),(R u90 Z1320 90)⟩⟩,⟨⟨(R Z296 u69 69),Z1639,Z3722,(R Z296 u69 69)⟩,⟨Z659,Z2221,Z659,Z659⟩,⟨Z992,Z2643,Z992,Z992⟩,⟨Z1394,(R u126 (R Z3207 u122 122) 126),Z1394,Z1394⟩⟩,⟨⟨Z386,Z1799,Z3854,Z386⟩,⟨Z770,(R u101 Z2304 101),Z770,Z770⟩,⟨(R Z1075 u69 69),(R (R Z2722 u49 49) u61 61),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1445 u124 124),(R u60 Z3283 60),(R Z1445 u124 124),(R Z1445 u124 124)⟩⟩,⟨⟨(R u90 Z483 90),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3948,(R u90 Z483 90)⟩,⟨Z865,(R u126 Z2375 126),Z865,Z865⟩,⟨(R u71 Z1175 71),(R (R Z2855 u103 103) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z1530 126),Z3388,(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1581,Z3619,(R u65 Z70 65)⟩,⟨Z590,(R (R u106 Z2166 106) u122 122),(R (R Z4143 u56 56) u120 120),Z590⟩,⟨(R Z940 u3 3),(R (R u114 Z2588 114) u122 122),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R u90 Z1337 90) u122 122),(R u60 (R Z3077 u59 59) 60),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z1655,Z3758,(R u71 Z321 71)⟩,⟨Z703,(R u60 Z2231 60),Z703,Z703⟩,⟨Z1018,Z2647,Z1018,Z1018⟩,⟨Z1402,(R (R Z3234 u59 59) u61 61),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z424 65),Z1818,Z3863,(R u65 Z424 65)⟩,⟨Z776,Z2325,Z776,Z776⟩,⟨Z1106,Z2748,Z1106,Z1106⟩,⟨Z1490,(R u126 Z3306 126),Z1490,Z1490⟩⟩,⟨⟨Z493,(R u101 Z1937 101),Z3984,Z493⟩,⟨(R u90 Z895 90),Z2411,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1194,(R u121 Z2937 121),Z1194,Z1194⟩,⟨(R u126 Z1536 126),Z3439,(R u126 Z1536 126),(R u126 Z1536 126)⟩⟩⟩,⟨⟨⟨Z161,Z1598,Z3644,Z161⟩,⟨Z598,Z2170,(R (R Z4164 u56 56) u120 120),Z598⟩,⟨Z958,(R (R u114 Z2593 114) u122 122),Z958,Z958⟩,⟨Z1341,(R u126 (R u121 Z3138 121) 126),Z1341,Z1341⟩⟩,⟨⟨(R u7 Z336 7),(R u114 Z1750 114),Z3789,(R u7 Z336 7)⟩,⟨(R u71 Z733 71),(R u60 Z2242 60),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1025,(R u60 Z2667 60),Z1025,Z1025⟩,⟨(R u60 Z1413 60),Z3260,(R u60 Z1413 60),(R u60 Z1413 60)⟩⟩,⟨⟨(R u90 Z469 90),Z1844,Z3880,(R u90 Z469 90)⟩,⟨Z803,(R (R Z2354 u42 42) u62 62),Z803,Z803⟩,⟨(R u7 Z1137 7),(R u114 Z2786 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1497,Z3322,Z1497,Z1497⟩⟩,⟨⟨Z509,(R (R Z2034 u39 39) u56 56),Z4034,Z509⟩,⟨(R u114 Z903 114),Z2435,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u121 Z2941 121),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z3515,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1556,Z3577,(R u65 Z21 65)⟩,⟨Z546,(R u121 (R u106 Z2100 106) 121),Z4067,Z546⟩,⟨(R u114 Z909 114),Z2468,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u121 Z1277 121),(R u121 Z3036 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z258,Z1628,Z3689,Z258⟩,⟨Z641,Z2218,Z641,Z641⟩,⟨Z977,(R (R Z2618 u49 49) u59 59),Z977,Z977⟩,⟨Z1389,(R u121 Z3150 121),Z1389,Z1389⟩⟩,⟨⟨(R u71 Z362 71),Z1765,Z3811,(R u71 Z362 71)⟩,⟨(R u71 Z746 71),(R u106 Z2260 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1060,(R (R Z2698 u120 120) u124 124),Z1060,Z1060⟩,⟨(R u90 Z1431 90),(R u60 Z3270 60),(R u90 Z1431 90),(R u90 Z1431 90)⟩⟩,⟨⟨(R u90 Z480 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3940,(R u90 Z480 90)⟩,⟨(R u65 Z849 65),(R u126 Z2371 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),Z2806,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1514,Z3382,Z1514,Z1514⟩⟩⟩,⟨⟨⟨Z61,Z1565,Z3596,Z61⟩,⟨Z571,(R u106 Z2152 106),Z4078,Z571⟩,⟨Z922,(R u121 Z2525 121),Z922,Z922⟩,⟨(R u90 Z1322 90),(R u121 Z3040 121),(R u90 Z1322 90),(R u90 Z1322 90)⟩⟩,⟨⟨(R Z298 u69 69),Z1650,Z3724,(R Z298 u69 69)⟩,⟨Z664,Z2223,Z664,Z664⟩,⟨Z994,Z2644,Z994,Z994⟩,⟨Z1399,(R u126 (R Z3209 u122 122) 126),Z1399,Z1399⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3858,(R u65 Z415 65)⟩,⟨Z771,(R u101 Z2317 101),Z771,Z771⟩,⟨Z1087,(R u101 Z2729 101),Z1087,Z1087⟩,⟨(R (R Z1469 u25 25) u61 61),(R u126 Z3293 126),(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩⟩,⟨⟨(R u106 Z484 106),(R u37 Z1906 37),Z3952,(R u106 Z484 106)⟩,⟨Z876,Z2382,Z876,Z876⟩,⟨Z1182,(R (R Z2856 u103 103) u120 120),Z1182,Z1182⟩,⟨(R u90 Z1531 90),Z3413,(R u90 Z1531 90),(R u90 Z1531 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1583,Z3620,(R u65 Z71 65)⟩,⟨Z593,(R (R u106 Z2167 106) u122 122),(R (R Z4149 u56 56) u120 120),Z593⟩,⟨Z945,(R (R u114 Z2589 114) u122 122),Z945,Z945⟩,⟨(R (R u90 Z1338 90) u122 122),(R u126 (R u121 Z3132 121) 126),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩⟩,⟨⟨(R u71 Z330 71),Z1656,Z3762,(R u71 Z330 71)⟩,⟨Z704,Z2232,Z704,Z704⟩,⟨Z1019,(R u60 Z2655 60),Z1019,Z1019⟩,⟨(R u60 Z1403 60),Z3244,(R u60 Z1403 60),(R u60 Z1403 60)⟩⟩,⟨⟨Z436,Z1824,Z3864,Z436⟩,⟨Z790,Z2329,Z790,Z790⟩,⟨Z1123,(R (R (R Z2775 u50 50) u56 56) u62 62),Z1123,Z1123⟩,⟨Z1494,(R (R Z3315 u120 120) u124 124),Z1494,Z1494⟩⟩,⟨⟨Z496,(R u101 Z1939 101),(R (R Z3995 u56 56) u120 120),Z496⟩,⟨(R u114 (R u90 Z899 90) 114),Z2414,(R u114 (R u90 Z899 90) 114),(R u114 (R u90 Z899 90) 114)⟩,⟨(R Z1206 u56 56),(R u121 Z2938 121),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u90 Z1537 90),Z3443,(R u90 Z1537 90),(R u90 Z1537 90)⟩⟩⟩,⟨⟨⟨Z181,Z1600,Z3645,Z181⟩,⟨Z599,(R (R Z2191 u41 41) u59 59),Z599,Z599⟩,⟨(R Z964 u67 67),Z2594,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1358,(R u121 Z3142 121),Z1358,Z1358⟩⟩,⟨⟨(R u7 Z338 7),(R u114 (R u106 Z1752 106) 114),Z3791,(R u7 Z338 7)⟩,⟨(R u71 Z736 71),(R u60 Z2243 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1032,(R (R Z2670 u50 50) u56 56),Z1032,Z1032⟩,⟨(R u60 Z1414 60),Z3261,(R u60 Z1414 60),(R u60 Z1414 60)⟩⟩,⟨⟨(R u106 Z470 106),Z1868,Z3881,(R u106 Z470 106)⟩,⟨Z804,(R u106 Z2356 106),Z804,Z804⟩,⟨(R u71 Z1158 71),(R u126 Z2788 126),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1498,Z3329,Z1498,Z1498⟩⟩,⟨⟨Z512,(R (R Z2035 u39 39) u56 56),Z4035,Z512⟩,⟨(R u90 Z904 90),Z2456,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u121 Z2942 121),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z3519,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1557,Z3578,(R u65 Z22 65)⟩,⟨Z551,(R u121 Z2106 121),Z4071,Z551⟩,⟨(R u114 (R u90 Z910 90) 114),(R u121 (R u114 Z2516 114) 121),(R u114 (R u90 Z910 90) 114),(R u114 (R u90 Z910 90) 114)⟩,⟨(R u121 Z1279 121),(R u121 Z3037 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨Z260,Z1629,Z3691,Z260⟩,⟨Z644,Z2219,Z644,Z644⟩,⟨Z980,Z2641,Z980,Z980⟩,⟨Z1391,(R u126 (R Z3205 u122 122) 126),Z1391,Z1391⟩⟩,⟨⟨(R u71 Z365 71),Z1773,Z3824,(R u71 Z365 71)⟩,⟨(R u71 Z748 71),(R u106 Z2262 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1067,(R u37 Z2710 37),Z1067,Z1067⟩,⟨(R u90 Z1432 90),(R u60 Z3271 60),(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R u106 Z481 106),(R u101 Z1891 101),Z3943,(R u106 Z481 106)⟩,⟨Z859,(R u126 (R u106 Z2372 106) 126),Z859,Z859⟩,⟨(R u71 Z1171 71),(R (R Z2830 u39 39) u56 56),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u90 Z1527 90),Z3384,(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1566,Z3614,(R u65 Z63 65)⟩,⟨Z572,(R u106 Z2161 106),Z4106,Z572⟩,⟨Z924,(R u121 Z2529 121),Z924,Z924⟩,⟨(R u90 Z1331 90),(R u121 Z3041 121),(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1651,Z3743,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z671,(R u60 Z2229 60),Z671,Z671⟩,⟨Z995,Z2645,Z995,Z995⟩,⟨Z1400,Z3211,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1814 u67 67) u97 97) u103 103),Z3860,(R u65 Z418 65)⟩,⟨Z773,(R u101 Z2320 101),Z773,Z773⟩,⟨Z1097,(R u101 Z2736 101),Z1097,Z1097⟩,⟨(R (R Z1470 u25 25) u61 61),(R u126 Z3294 126),(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩⟩,⟨⟨(R u106 (R u90 Z485 90) 106),(R u37 Z1907 37),(R (R Z3956 u56 56) u120 120),(R u106 (R u90 Z485 90) 106)⟩,⟨(R u90 Z892 90),Z2388,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1183,(R u121 Z2935 121),Z1183,Z1183⟩,⟨(R u90 Z1532 90),Z3432,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨Z155,Z1588,Z3633,Z155⟩,⟨Z595,(R (R u106 Z2168 106) u122 122),Z4152,Z595⟩,⟨Z947,(R (R u114 Z2591 114) u122 122),Z947,Z947⟩,⟨(R (R u90 Z1339 90) u122 122),(R u126 (R u121 Z3136 121) 126),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1712,Z3763,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z707 7),(R u60 Z2233 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1020,(R u60 Z2656 60),Z1020,Z1020⟩,⟨(R u60 Z1404 60),Z3258,(R u60 Z1404 60),(R u60 Z1404 60)⟩⟩,⟨⟨Z440,Z1842,Z3866,Z440⟩,⟨Z794,Z2333,Z794,Z794⟩,⟨Z1128,(R (R (R Z2779 u50 50) u56 56) u62 62),Z1128,Z1128⟩,⟨Z1495,Z3319,Z1495,Z1495⟩⟩,⟨⟨Z499,Z2026,Z4002,Z499⟩,⟨(R u90 Z901 90),Z2420,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1220,(R u121 Z2939 121),Z1220,Z1220⟩,⟨(R u126 (R u90 Z1539 90) 126),Z3501,(R u126 (R u90 Z1539 90) 126),(R u126 (R u90 Z1539 90) 126)⟩⟩⟩,⟨⟨⟨Z187,Z1603,Z3658,Z187⟩,⟨(R Z621 u5 5),(R (R Z2193 u41 41) u59 59),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z969 u67 67),Z2601,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1363 u25 25) u59 59),(R u121 Z3143 121),(R (R Z1363 u25 25) u59 59),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z342 7),(R u106 Z1753 106),Z3792,(R u7 Z342 7)⟩,⟨(R u71 Z739 71),(R u106 Z2250 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1044 u5 5),(R u114 Z2676 114),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u90 Z1421 90),Z3262,(R u90 Z1421 90),(R u90 Z1421 90)⟩⟩,⟨⟨(R u90 Z472 90),(R u37 Z1875 37),Z3884,(R u90 Z472 90)⟩,⟨Z809,(R u126 (R u106 Z2361 106) 126),Z809,Z809⟩,⟨(R u71 Z1161 71),(R u126 (R u114 Z2796 114) 126),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1500,Z3334,Z1500,Z1500⟩⟩,⟨⟨(R Z540 u67 67),(R (R Z2058 u103 103) u120 120),Z4042,(R Z540 u67 67)⟩,⟨(R u114 (R u90 Z905 90) 114),Z2458,(R u114 (R u90 Z905 90) 114),(R u114 (R u90 Z905 90) 114)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u121 Z2943 121),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u126 Z1546 126),Z3534,(R u126 Z1546 126),(R u126 Z1546 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1560,Z3579,(R u65 Z31 65)⟩,⟨Z569,(R u121 Z2109 121),Z4072,Z569⟩,⟨Z917,(R u121 (R u114 Z2519 114) 121),Z917,Z917⟩,⟨(R u121 Z1280 121),(R u121 Z3038 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨Z290,Z1632,Z3716,Z290⟩,⟨(R Z647 u69 69),Z2220,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z982,Z2642,Z982,Z982⟩,⟨Z1393,(R u126 (R Z3206 u122 122) 126),Z1393,Z1393⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1788 u3 3) u33 33) u39 39),Z3830,(R u71 Z368 71)⟩,⟨(R u71 Z749 71),(R u106 Z2264 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1072 u69 69),(R u37 Z2716 37),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u90 Z1434 90),Z3274,(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R u101 Z1901 101),Z3945,(R u106 (R u90 Z482 90) 106)⟩,⟨Z864,(R u126 (R u106 Z2374 106) 126),Z864,Z864⟩,⟨(R u71 Z1174 71),Z2843,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1528,Z3385,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1580,Z3616,(R u65 Z69 65)⟩,⟨Z586,(R (R u106 Z2164 106) u122 122),(R (R Z4110 u56 56) u120 120),Z586⟩,⟨Z926,(R u114 Z2586 114),Z926,Z926⟩,⟨(R (R u90 Z1336 90) u122 122),(R Z3050 u124 124),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z1654,Z3756,(R u71 Z320 71)⟩,⟨Z701,Z2230,Z701,Z701⟩,⟨Z996,Z2646,Z996,Z996⟩,⟨(R u60 Z1401 60),(R (R Z3233 u59 59) u61 61),(R u60 Z1401 60),(R u60 Z1401 60)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3861,(R u65 Z422 65)⟩,⟨Z774,(R u101 Z2322 101),Z774,Z774⟩,⟨Z1102,(R u101 Z2742 101),Z1102,Z1102⟩,⟨(R (R Z1472 u25 25) u61 61),Z3300,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩⟩,⟨⟨(R u106 (R u90 Z486 90) 106),(R u37 Z1910 37),(R (R Z3976 u56 56) u120 120),(R u106 (R u90 Z486 90) 106)⟩,⟨(R u114 Z894 114),Z2409,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨Z1193,(R u121 Z2936 121),Z1193,Z1193⟩,⟨(R u126 (R u90 Z1533 90) 126),Z3437,(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩⟩⟩,⟨⟨⟨Z158,Z1597,Z3642,Z158⟩,⟨Z596,(R (R u106 Z2169 106) u122 122),(R (R Z4158 u56 56) u120 120),Z596⟩,⟨Z952,(R (R u114 Z2592 114) u122 122),Z952,Z952⟩,⟨(R (R u90 Z1340 90) u122 122),(R u126 (R u121 Z3137 121) 126),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩⟩,⟨⟨Z334,(R (R (R Z1733 u33 33) u42 42) u50 50),Z3784,Z334⟩,⟨(R u7 Z723 7),(R u60 Z2240 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1022,Z2657,Z1022,Z1022⟩,⟨(R u60 Z1412 60),Z3259,(R u60 Z1412 60),(R u60 Z1412 60)⟩⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z1843,Z3868,(R (R Z463 u26 26) u42 42)⟩,⟨Z801,Z2344,Z801,Z801⟩,⟨(R u7 Z1135 7),(R u126 (R u114 Z2784 114) 126),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1496,Z3321,Z1496,Z1496⟩⟩,⟨⟨Z503,Z2029,(R (R Z4013 u56 56) u120 120),Z503⟩,⟨Z902,(R Z2430 u103 103),Z902,Z902⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u121 Z2940 121),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u90 Z1543 90),Z3508,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z1606,Z3660,(R Z190 u67 67)⟩,⟨Z631,(R (R Z2194 u41 41) u59 59),Z631,Z631⟩,⟨Z970,Z2604,Z970,Z970⟩,⟨(R (R Z1364 u25 25) u59 59),(R u121 Z3144 121),(R (R Z1364 u25 25) u59 59),(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z343 7),(R u114 (R u106 Z1755 106) 114),Z3793,(R u7 Z343 7)⟩,⟨(R u71 Z742 71),(R u106 Z2251 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1049 u5 5),(R u114 Z2677 114),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u90 Z1422 90),Z3263,(R u90 Z1422 90),(R u90 Z1422 90)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R u37 Z1876 37),Z3885,(R u106 (R u90 Z476 90) 106)⟩,⟨(R u1 Z823 1),(R u126 Z2365 126),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z1165 71),(R u126 (R u114 Z2797 114) 126),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1502,Z3339,Z1502,Z1502⟩⟩,⟨⟨(R Z541 u67 67),(R u121 (R u106 Z2093 106) 121),(R (R Z4046 u56 56) u120 120),(R Z541 u67 67)⟩,⟨(R u114 Z906 114),Z2460,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R u121 Z1274 121),(R u121 Z2944 121),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1553,Z3550,Z1553,Z1553⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471451 ok2471451)
